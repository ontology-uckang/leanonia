# 2. 스키마와 값의 범위

이 장은 클래스와 속성을 Lean의 열거형과 해석 함수로 작성하는 이유와, 이 구성에서 빌드 단계에 검출되는 오류를 설명한다(명세 P1a, P8, F15, AC-02).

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

`Class`와 `Property`는 사용자가 선언하는 타입이며, `classIri`, `range`, `slots`는 이 타입에서 정의되는 함수이다. 사용자는 각 함수를 생성자마다 `match`의 경우 하나로 작성한다. 따라서 Lean의 `match` 완전성 검사가 누락된 경우를 빌드 오류로 보고한다. 속성 이름의 오기는 존재하지 않는 생성자를 의미하므로 `Unknown constant` 오류가 된다. 이전 프로젝트 lean_hybrid는 IRI를 문자열로 작성하고 실행 중에 검사하였으므로, 이러한 오류를 실행 전에 검출하지 못하였다(명세 P3, P8).

`classEq`와 `propertyEq`는 대괄호로 선언한 필드이므로, 사용자가 열거형에 `deriving DecidableEq`를 작성하면 Lean이 값을 채운다. 검사기와 가져오기는 생성자를 서로 비교하므로 이 두 필드가 필요하다. 기본값이 있는 필드(`className`, `parents`, `slots`, `rules`, `defs` 등)는 필요한 경우에만 작성한다.

스키마는 Lean의 값이므로 함수의 인수로 전달할 수 있다. 온톨로지는 기본 맥락의 스키마 하나와 관점마다 스키마 하나를 가지며(`Ontology.lean`의 `Ontology`), 검사기와 내보내기는 모든 맥락에 같은 함수를 적용한다.

## 2.2 값의 범위와 값의 타입

`range`는 속성마다 값의 범위를 지정한다. 다음은 범위와, 범위에서 값의 Lean 타입을 계산하는 함수 `Range.El`이다.

<!-- src: Leanonia/Value.lean#range -->
```lean
inductive Range (C : Type) where
  | string
  | text
  | boolean
  | integer
  | decimal
  | date
  | quantity (units : List IRI)
  | entity (c : C)
  | anyEntity
  deriving Repr

@[reducible] def Range.El {C : Type} (r : Range C) (Ref : Type) : Type :=
  match r with
  | .string => String
  | .text => Text
  | .boolean => Bool
  | .integer => Int
  | .decimal => Decimal
  | .date => Date
  | .quantity _ => Quantity
  | .entity _ => Ref
  | .anyEntity => Ref
```

`Range`는 클래스의 타입 `C`를 인수로 가진다. 따라서 `.entity c`의 `c`는 그 스키마의 생성자이며, 다른 맥락의 클래스를 범위로 지정할 수 없다. 수치는 정확한 십진수 `Decimal`(정수 가수와 소수 자릿수)이며, 부동소수점을 사용하지 않는다(명세 D11).

`Range.El`의 두 번째 인수 `Ref`는 개체를 나타내는 타입이다. 사용자가 작성하는 기록에서는 `IRI`이고, 데이터셋에 저장된 사실에서는 정수 번호 `NodeId`이다(3장). 하나의 범위가 두 단계의 값 타입을 모두 결정한다.

`Records.lean`의 `has`는 값의 타입으로 `(S.range p).El IRI`를 요구한다. 따라서 Lean으로 작성한 데이터에서 값의 타입은 속성에 의존한다. 범위가 개체인 속성에 문자열을 기록하면 `Application type mismatch` 오류가 된다(m1 설계 9절).

`Range.El`은 `@[reducible]`로 표시되어 있다. 스키마와 온톨로지를 `abbrev`로 선언하면 Lean이 타입 검사 중에 정의를 펼치므로, `has .temperature ⟨85.0, degC⟩`의 기대 타입을 `Quantity`로 계산한다. `def`로 선언하면 정의를 펼치지 않으므로 숫자 리터럴에서 `OfNat` 오류가 발생한다(m1 설계 4.1절). 사용자 프로젝트의 `Lab.lean`도 두 선언에 `abbrev`를 사용한다.

단위는 타입에 포함되지 않는다. `.quantity units`의 값은 단위의 종류와 관계없이 `Quantity`(수치와 단위 IRI)이며, 선언하지 않은 단위는 2.4절의 `unit(p)` 규칙이 위반으로 보고한다. 단위는 변환하지 않는다(명세 F20). 가져온 데이터의 값은 빌드에서 검사할 수 없으므로, `Value.lean`의 `Range.decode`가 실행 중에 범위로 해석한다. 해석되지 않는 값의 처리는 3장에서 설명한다.

## 2.3 생성자 목록과 기본 증명

`classes`와 `properties`는 생성자의 목록이다. 어휘 출력, 가져오기의 IRI 대응, 파생 규칙, SHACL 내보내기는 이 목록을 순회한다. 목록에서 생성자가 누락되면 그 클래스의 IRI는 가져오기에서 알 수 없는 어휘가 되고, 그 속성의 파생 규칙은 생성되지 않는다. 이를 방지하기 위해 `classes_complete`와 `properties_complete` 필드는 모든 생성자가 목록에 포함됨을 요구한다.

두 필드의 기본값은 생성자마다 `decide`를 적용하는 증명이므로, 사용자는 증명을 작성하지 않는다. 목록이 불완전하면 기본값을 계산할 수 없으므로 빌드가 실패한다. `maxRecDepth`는 생성자가 많은 열거형에서 `decide`가 재귀 한도에 도달하지 않도록 하는 설정이다. 설계 단계의 측정에서 생성자 300개는 4.8 s, 600개는 약 19 s에 빌드되었다(m1 설계 4.3절). 열거형에서 목록을 자동으로 생성하려면 매크로가 필요하므로 이 방법은 사용하지 않았다(명세 F15).

## 2.4 파생 규칙

스키마의 `slots`와 `range`는 선언이며, 검사기는 이 선언을 규칙으로 변환하여 판정한다. 다음은 속성마다 규칙을 생성하는 `Schema.derivedRules`이다.

<!-- src: Leanonia/Schema.lean#derived-rules -->
```lean
def derivedRules : List (Rule S.Class S.Property) :=
  S.properties.flatMap fun p =>
    let l := S.propertyName p
    let declaring := S.classes.filter (fun c => p ∈ S.slots c)
    let slot : List (Rule S.Class S.Property) :=
      if declaring.isEmpty then []
      else [{ name := s!"slot({l})", target := .classes declaring, path := .prop p,
              test := .stated }]
    let unit : List (Rule S.Class S.Property) :=
      match S.range p with
      | .quantity units =>
        [{ name := s!"unit({l})", target := .subjectsOf p, path := .prop p,
           test := .each (.unitIn units) }]
      | _ => []
    slot ++
    [{ name := s!"consistent({l})", target := .subjectsOf p, path := .prop p, test := .consistent },
     { name := s!"range({l})", target := .subjectsOf p, path := .prop p,
       test := .each (.fits (S.range p)) }] ++
    unit
```

생성되는 규칙은 다음 네 종류이다.

| 규칙 | 대상 | 판정 |
|---|---|---|
| `slot(p)` | `p`를 `slots`에 선언한 클래스와 그 하위 클래스의 개체 | 자리에 값이나 상태 표시가 하나 이상 있다 |
| `consistent(p)` | `p`의 자리를 가진 개체 | 한 자리에 값과 알 수 없음·없음 표시가 함께 있지 않다 |
| `range(p)` | `p`의 자리를 가진 개체 | 채워진 값이 범위에 맞는다 |
| `unit(p)` | 범위가 수량인 `p`의 자리를 가진 개체 | 채워진 값의 단위가 선언한 단위 가운데 하나이다 |

파생 규칙은 사용자가 작성한 규칙과 같은 `Rule` 타입이며, `Schema.allRules`는 두 목록을 연결한 것이다. 따라서 스키마의 범위와 단위 선언은 하나의 규칙 목록을 통해 검사기와 SHACL 내보내기에 함께 전달되며, 두 곳에 규칙을 별도로 작성할 필요가 없다. 두 판정의 일치는 9장의 정리가 보장한다. 규칙 이름은 보고 행의 규칙 열과 SHACL shape의 IRI(`shapeNamespace`와 이름의 연결)에 사용된다. 1장의 `slot(temperature)` 위반이 그 예이다.

`range(p)`와 `unit(p)`는 채워진 값에만 적용한다. 알 수 없음, 없음, 미정 자리는 이 규칙을 만족한다(명세 E1a). 범위에 맞지 않는 가져온 값은 채워진 값으로 모든 값 시험을 거치므로, 그 값을 읽는 규칙마다 위반으로 보고된다. SHACL은 shape마다 독립적으로 판정하므로, 이 처리는 SHACL 내보내기의 판정과 일치하기 위한 것이다(m2 설계 3.5절). 각 시험의 판정은 4장에서 설명한다.

## 2.5 맥락마다 별도의 타입

관점마다 별도의 `Schema` 값을 두므로, 관점의 규칙은 그 관점의 `Property` 타입만 사용할 수 있다. 다른 관점의 속성을 참조한 규칙은 타입 오류가 된다. 수용 기준 AC-02는 `evals/cases/compile_fail/`의 세 사례(없는 클래스 이름, 없는 속성 이름, 다른 관점의 속성을 참조한 규칙)에서 `Unknown constant` 오류를 확인한다.

사용자 프로젝트의 `Lab.lean`에 오류를 하나씩 추가하여 측정한 `lake build`의 오류는 다음과 같다(m10 설계 3.3절).

| 오류 | 출력의 첫 줄 |
|---|---|
| 생성자의 오기(`.temprature`) | ``Unknown constant `Lab.Base.Property.temprature` `` |
| `match`의 누락된 경우 | `Missing cases:` |
| `properties` 목록에서 누락된 생성자 | `could not synthesize default value for field 'properties_complete'` |
| 다른 관점의 속성을 사용한 규칙 | ``Unknown constant `Lab.Chem.Property.temperature` `` |

빌드에서 검출하지 않는 오류는 IRI와 이름의 중복, IRI에 사용할 수 없는 문자를 포함한 이름, 단위 목록이 비어 있는 수량 범위 등이다. `Schema.problems`가 이 오류를 보고하며, `cli`는 시작할 때 모든 맥락의 문제를 확인하여 문제가 있으면 종료 코드 2를 반환한다. IRI의 중복을 `decide`로 증명하는 방법은 IRI 150개에서 재귀 한도에 도달하였으므로 사용하지 않았다(m1 설계 4.3절). 예제는 `#guard ontology.problems == []`로 이 검사를 빌드 단계에서 수행한다.
