# 2. 스키마와 온톨로지

이 장은 스키마를 Lean의 열거형과 해석 함수로 구성한 이유와, 이 구성이 빌드 단계에서 검출하는 오류를 설명한다.

## 2.1 열거형과 해석 함수

스키마는 맥락 하나의 클래스와 속성을 열거형(`inductive`)으로 선언하고, 그 의미를 함수 필드로 부여한다(명세 P1a). 다음은 `Schema` 구조체의 정의이다.

<!-- src: Leanonia/Schema.lean#schema -->
```lean
structure Schema where
  name : String
  shapeNamespace : String
  Class : Type
  Property : Type
  [classEq : DecidableEq Class]
  [propertyEq : DecidableEq Property]
  classes : List Class
  properties : List Property
  classes_complete : ∀ c : Class, c ∈ classes := by
    intro c; cases c <;> (set_option maxRecDepth 100000 in decide)
  properties_complete : ∀ p : Property, p ∈ properties := by
    intro p; cases p <;> (set_option maxRecDepth 100000 in decide)
  classIri : Class → IRI
  propertyIri : Property → IRI
  className : Class → String := fun c => (classIri c).localName
  propertyName : Property → String := fun p => (propertyIri p).localName
  parents : Class → List Class := fun _ => []
  range : Property → Range Class
  slots : Class → List Property := fun _ => []
  rules : List (Rule Class Property) := []
  defs : List (Definition Class Property) := []
```

`Class`와 `Property`는 사용자가 선언하는 타입이며, `classIri`, `range`, `slots`는 이 타입에서 정의되는 함수이다. 사용자는 각 함수를 생성자마다 `match`의 경우 하나로 작성한다. 따라서 Lean의 `match` 완전성 검사가 누락된 경우를 빌드 오류로 보고한다. 속성 이름의 오기는 존재하지 않는 생성자를 의미하므로 `Unknown constant` 오류가 된다. 이전 프로젝트 lean_hybrid는 IRI를 문자열로 작성하였으므로 이러한 오류를 실행 전에 검출하지 못하였다(명세 P8).

`range`의 값은 `Range Class`이며, `Range.El`이 속성 값의 Lean 타입을 계산한다. 따라서 Lean으로 작성한 데이터에서 값의 타입은 속성에 의존한다. 범위가 개체인 속성에 문자열을 기록하면 타입 오류가 된다.

## 2.2 생성자 목록과 기본 증명

`classes`와 `properties`는 생성자의 목록이다. 검사기와 내보내기는 이 목록을 순회하여 규칙과 어휘를 생성한다. 목록에서 생성자가 누락되면 그 클래스의 규칙이 검사되지 않는다. 이를 방지하기 위해 `classes_complete`와 `properties_complete` 필드는 모든 생성자가 목록에 포함됨을 요구한다.

두 필드의 기본값은 `decide` 전술이므로 사용자는 증명을 작성하지 않는다. 목록이 불완전하면 `decide`가 거짓인 명제를 보고하고 빌드가 실패한다. 열거형에서 목록을 자동으로 생성하는 방법은 매크로가 필요하므로 사용하지 않았다(명세 F15).

## 2.3 맥락마다 별도의 타입

관점마다 별도의 `Schema` 값을 두므로, 관점의 규칙은 그 관점의 `Property` 타입만 사용할 수 있다. 다른 관점의 속성을 참조한 규칙은 타입 오류가 되며, 수용 기준 AC-02가 이 성질을 확인한다. 실행 중의 검사가 필요한 오류는 IRI와 이름의 중복이며, `Schema.problems`가 실행 파일의 시작 시점에 이를 보고한다.
