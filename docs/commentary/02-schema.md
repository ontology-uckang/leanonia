# 2. 스키마와 값의 범위

이 장은 클래스와 속성을 Lean의 열거형과 해석 함수로 작성하는 이유와, 이 구성에서 빌드 단계에 검출되는 오류를 설명한다. 코어 스키마와 모듈을 합성하는 방법은 2.6절에서 설명한다.

## 2.1 열거형과 해석 함수

스키마는 맥락 하나의 클래스와 속성을 열거형(`inductive`)으로 선언하고, 그 의미를 함수 필드로 부여한다. 다음은 `Schema` 구조체의 정의이다.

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

`Class`와 `Property`는 사용자가 선언하는 타입이며, `classIri`, `range`, `slots`는 이 타입에서 정의되는 함수이다. 사용자는 각 함수를 생성자마다 `match`의 경우 하나로 작성한다. 따라서 Lean의 `match` 완전성 검사가 누락된 경우를 빌드 오류로 보고한다. 속성 이름의 오기는 존재하지 않는 생성자를 의미하므로 `Unknown constant` 오류가 된다. 이전 프로젝트 lean_hybrid는 IRI를 문자열로 작성하고 실행 중에 검사하였으므로, 이러한 오류를 실행 전에 검출하지 못하였다.

`classEq`와 `propertyEq`는 대괄호로 선언한 필드이므로, 사용자가 열거형에 `deriving DecidableEq`를 작성하면 Lean이 값을 채운다. 검사기와 가져오기는 생성자를 서로 비교하므로 이 두 필드가 필요하다. 기본값이 있는 필드(`className`, `parents`, `slots`, `rules`, `defs` 등)는 필요한 경우에만 작성한다.

스키마는 Lean의 값이므로 함수의 인수로 전달할 수 있다. 온톨로지는 기본 맥락의 스키마 하나와 관점마다 스키마 하나를 가지며(`Ontology.lean`의 `Ontology`), 검사기와 내보내기는 모든 맥락에 같은 함수를 적용한다.

## 2.2 값의 범위와 값의 타입

`range`는 속성마다 값의 범위를 지정한다. 다음은 범위와, 범위에서 값의 Lean 타입을 계산하는 함수 `Range.El`이다.

<!-- src: Leanonia/Value.lean#range -->
```lean
inductive Range (C : Type) where
  | string
  | text
  | langString
  | boolean
  | integer
  | decimal
  | date
  | dateTime
  | dateTimeStamp
  | datatypes (allowed : List Datatype)
  | quantity (units : List IRI)
  | entity (c : C)
  | anyEntity
  deriving Repr

@[reducible] def Range.El {C : Type} (r : Range C) (Ref : Type) : Type :=
  match r with
  | .string => String
  | .text => Text
  | .langString => String × String
  | .boolean => Bool
  | .integer => Int
  | .decimal => Decimal
  | .date => Date
  | .dateTime | .dateTimeStamp => DateTime
  | .datatypes allowed => Typed allowed
  | .quantity _ => Quantity
  | .entity _ => Ref
  | .anyEntity => Ref
```

`Range`는 클래스의 타입 `C`를 인수로 가진다. 따라서 `.entity c`의 `c`는 그 스키마의 생성자이며, 다른 맥락의 클래스를 범위로 지정할 수 없다. 수치는 정확한 십진수 `Decimal`(정수 가수와 소수 자릿수)이며, 부동소수점을 사용하지 않는다.

`Range.El`의 두 번째 인수 `Ref`는 개체를 나타내는 타입이다. 사용자가 작성하는 기록에서는 `IRI`이고, 데이터셋에 저장된 사실에서는 정수 번호 `NodeId`이다(3장). 하나의 범위가 두 단계의 값 타입을 모두 결정한다.

문자열과 날짜·시각의 범위는 값의 종류를 다음과 같이 구분한다.

- `string`은 언어 태그가 없는 문자열이고, `langString`은 언어 태그가 있는 문자열이다. `langString`의 값은 문자열과 태그의 쌍(`String × String`)이다.
- `text`는 두 종류의 문자열을 모두 허용하며, 값은 문자열과 선택적인 태그를 가진 `Text`이다.
- `dateTime`과 `dateTimeStamp`의 값은 같은 타입 `DateTime`이다. `dateTimeStamp`는 그 가운데 시간대가 있는 값만 허용한다.
- 시간대의 조건은 타입으로 나타내지 않고 `Range.decode`와 `range(p)` 규칙이 확인한다. `DateTime`의 구조와 비교는 3장에서 설명한다.

`datatypes allowed`는 리터럴의 자료형을 목록으로 지정한다. 자료형은 열거형 `Datatype`의 생성자이며, 값의 타입 `Typed allowed`는 다음과 같이 정의한다.

<!-- src: Leanonia/Value.lean#datatype -->
```lean
inductive Datatype where
  | string | langString | boolean | integer | decimal | date | dateTime | dateTimeStamp
  deriving DecidableEq, Repr

@[reducible] def Datatype.El : Datatype → Type
  | .string => String
  | .langString => String × String
  | .boolean => Bool
  | .integer => Int
  | .decimal => Decimal
  | .date => Date
  | .dateTime | .dateTimeStamp => DateTime

structure Typed (datatypes : List Datatype) where
  datatype : Datatype
  value : datatype.El
  listed : datatype ∈ datatypes := by decide
```

`Typed allowed`의 값은 자료형, 그 자료형의 값, 자료형이 목록에 포함된다는 증명의 세 필드를 가진다. `value`의 타입은 `Datatype.El`이 `datatype` 필드로부터 계산하므로, 자료형과 값의 종류가 다르면 타입 오류가 된다. `listed`의 기본값 `by decide`는 상수로 작성한 값에서 증명을 계산한다. 목록에 없는 자료형의 값은 `could not synthesize default value for field 'listed'` 오류가 되며, 실행 파일이 생성되지 않는다.

자료형을 열거형으로 정한 이유는 값의 타입을 계산하기 위해서이다. `Datatype.El`은 생성자마다 Lean 타입을 정하는 함수이다. 자료형을 IRI로 받으면 목록에 알 수 없는 IRI가 포함될 수 있고, 그 값의 Lean 타입을 정할 수 없다. 또한 `Datatype`에는 수량과 개체의 생성자가 없으므로, 이러한 값을 목록에 포함한 범위는 작성할 수 없다. 수량과 개체는 RDF에서 리터럴이 아닌 노드로 기록되므로 자료형으로 구분할 수 없다. 가져온 리터럴은 `Typed.decode`가 목록의 순서대로 해석하며, 처음 해석된 자료형을 사용한다.

`Records.lean`의 `has`는 값의 타입으로 `(S.range p).El IRI`를 요구한다. 따라서 Lean으로 작성한 데이터에서 값의 타입은 속성에 의존한다. 범위가 개체인 속성에 문자열을 기록하면 `Application type mismatch` 오류가 된다.

`Range.El`은 `@[reducible]`로 표시되어 있다. 스키마와 온톨로지를 `abbrev`로 선언하면 Lean이 타입 검사 중에 정의를 펼치므로, `has .temperature ⟨85.0, degC⟩`의 기대 타입을 `Quantity`로 계산한다. `def`로 선언하면 정의를 펼치지 않으므로 숫자 리터럴에서 `OfNat` 오류가 발생한다. 사용자 프로젝트의 `Lab.lean`도 두 선언에 `abbrev`를 사용한다.

단위는 타입에 포함되지 않는다. `.quantity units`의 값은 단위의 종류와 관계없이 `Quantity`(수치와 단위 IRI)이며, 선언하지 않은 단위는 2.4절의 `unit(p)` 규칙이 위반으로 보고한다. 단위는 변환하지 않는다. 가져온 데이터의 값은 빌드에서 검사할 수 없으므로, `Value.lean`의 `Range.decode`가 실행 중에 범위로 해석한다. 해석되지 않는 값의 처리는 3장에서 설명한다.

## 2.3 생성자 목록과 기본 증명

`classes`와 `properties`는 생성자의 목록이다. 어휘 출력, 가져오기의 IRI 대응, 파생 규칙, SHACL 내보내기는 이 목록을 순회한다. 목록에서 생성자가 누락되면 그 클래스의 IRI는 가져오기에서 알 수 없는 어휘가 되고, 그 속성의 파생 규칙은 생성되지 않는다. 이를 방지하기 위해 `classes_complete`와 `properties_complete` 필드는 모든 생성자가 목록에 포함됨을 요구한다.

두 필드의 기본값은 생성자마다 `decide`를 적용하는 증명이므로, 사용자는 증명을 작성하지 않는다. 목록이 불완전하면 기본값을 계산할 수 없으므로 빌드가 실패한다. `maxRecDepth`는 생성자가 많은 열거형에서 `decide`가 재귀 한도에 도달하지 않도록 하는 설정이다. 설계 단계의 측정에서 생성자 300개는 4.8 s, 600개는 약 19 s에 빌드되었다. 열거형에서 목록을 자동으로 생성하려면 매크로가 필요하므로 이 방법은 사용하지 않았다.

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

`range(p)`와 `unit(p)`는 채워진 값에만 적용한다. 알 수 없음, 없음, 미정 자리는 이 규칙을 만족한다. 범위에 맞지 않는 가져온 값은 채워진 값으로 모든 값 시험을 거치므로, 그 값을 읽는 규칙마다 위반으로 보고된다. SHACL은 shape마다 독립적으로 판정하므로, 이 처리는 SHACL 내보내기의 판정과 일치하기 위한 것이다. 각 시험의 판정은 4장에서 설명한다.

## 2.5 맥락마다 별도의 타입

관점마다 별도의 `Schema` 값을 두므로, 관점의 규칙은 그 관점의 `Property` 타입만 사용할 수 있다. 다른 관점의 속성을 참조한 규칙은 타입 오류가 된다. 없는 클래스 이름, 없는 속성 이름, 다른 관점의 속성을 참조한 규칙은 모두 `Unknown constant` 오류가 된다.

사용자 프로젝트의 `Lab.lean`에 오류를 하나씩 추가하여 측정한 `lake build`의 오류는 다음과 같다.

| 오류 | 출력의 첫 줄 |
|---|---|
| 생성자의 오기(`.temprature`) | ``Unknown constant `Lab.Base.Property.temprature` `` |
| `match`의 누락된 경우 | `Missing cases:` |
| `properties` 목록에서 누락된 생성자 | `could not synthesize default value for field 'properties_complete'` |
| 다른 관점의 속성을 사용한 규칙 | ``Unknown constant `Lab.Chem.Property.temperature` `` |

빌드에서 검출하지 않는 오류는 IRI와 이름의 중복, IRI에 사용할 수 없는 문자를 포함한 이름, 단위 목록이 비어 있는 수량 범위 등이다. `Schema.problems`가 이 오류를 보고하며, `cli`는 시작할 때 모든 맥락의 문제를 확인하여 문제가 있으면 종료 코드 2를 반환한다. IRI의 중복을 `decide`로 증명하는 방법은 IRI 150개에서 재귀 한도에 도달하였으므로 사용하지 않았다. 예제는 `#guard ontology.problems == []`로 이 검사를 빌드 단계에서 수행한다.

## 2.6 모듈의 합성

큰 어휘는 코어 스키마 하나와 모듈 여러 개로 나누어 작성할 수 있다. 모듈은 `Extend.lean`의 `Extension B`로 작성하며, `B`는 코어 스키마이다.

<!-- src: Leanonia/Extend.lean#extension -->
```lean
structure Extension (B : Schema) where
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
  parents : Class → List (B.Class ⊕ Class) := fun _ => []
  range : Property → Range (B.Class ⊕ Class)
  slots : B.Class ⊕ Class → List Property := fun _ => []
  rules : List (Rule (B.Class ⊕ Class) (B.Property ⊕ Property)) := []
  defs : List (Definition (B.Class ⊕ Class) (B.Property ⊕ Property)) := []
```

`Extension`의 필드는 `Schema`의 필드와 같은 이름과 기본값을 가진다. 차이는 상위 클래스, 범위, 자리, 규칙, 정의의 타입이다. 이 필드는 클래스의 타입으로 `B.Class ⊕ Class`를, 속성의 타입으로 `B.Property ⊕ Property`를 사용한다. 따라서 모듈의 규칙은 코어의 속성을 `.inl p`로, 모듈의 속성을 `.inr p`로 참조한다. 코어의 이름을 잘못 작성하면 2.5절과 같이 `Unknown constant` 오류가 된다. 모듈의 클래스는 코어의 클래스를 상위 클래스로 가질 수 있으며, 모듈은 코어의 클래스에 자리를 추가할 수 있다.

`Extension`은 `name`과 `shapeNamespace`를 가지지 않으며, 합성한 스키마는 코어의 이름과 형상 이름공간을 사용한다. 모듈의 이름을 사용하면 맥락 이름과 코어 규칙의 형상 IRI가 합성하는 모듈에 따라 달라지기 때문이다. 다른 이름이 필요하면 `{ B.extend X with name := "..." }`로 지정하며, 이 경우 맥락 이름과 SHACL 파일의 이름이 함께 변경된다.

다음은 코어와 모듈에서 스키마 하나를 만드는 `Schema.extend`이다.

<!-- src: Leanonia/Extend.lean#extend -->
```lean
@[reducible] def Schema.extend (B : Schema) (X : Extension B) : Schema where
  name := B.name
  shapeNamespace := B.shapeNamespace
  Class := B.Class ⊕ X.Class
  Property := B.Property ⊕ X.Property
  classes := B.classes.map .inl ++ X.classes.map .inr
  properties := B.properties.map .inl ++ X.properties.map .inr
  classes_complete := mem_sum B.classes_complete X.classes_complete
  properties_complete := mem_sum B.properties_complete X.properties_complete
  classIri
    | .inl c => B.classIri c
    | .inr c => X.classIri c
  propertyIri
    | .inl p => B.propertyIri p
    | .inr p => X.propertyIri p
  className
    | .inl c => B.className c
    | .inr c => X.className c
  propertyName
    | .inl p => B.propertyName p
    | .inr p => X.propertyName p
  parents
    | .inl c => (B.parents c).map .inl
    | .inr c => X.parents c
  range
    | .inl p => (B.range p).map .inl
    | .inr p => X.range p
  slots c := (match c with
    | .inl c => (B.slots c).map .inl
    | .inr _ => []) ++ (X.slots c).map .inr
  rules := B.rules.map (Rule.map .inl .inl) ++ X.rules
  defs := B.defs.map (Definition.map .inl .inl) ++ X.defs
```

`Schema.extend B X`의 결과는 `Schema` 값이다. 따라서 검사기, 가져오기, SHACL 내보내기, 모든 정리를 변경 없이 적용한다. 클래스의 목록은 두 목록을 `.inl`과 `.inr`로 변환하여 연결한 것이다. `classes_complete`는 `mem_sum`이 두 목록의 완전성 증명으로부터 구성하므로, 사용자는 합성한 스키마의 증명을 작성하지 않는다.

코어의 규칙과 정의는 `Rule.map`과 `Definition.map`으로 새 타입의 값으로 변환한다. `Rule.lean`의 `map` 함수는 대상, 경로, 시험, 조건의 모든 위치에서 클래스와 속성을 변환한다. `ValueTest.map`과 `Test.map`은 중첩 형상(4.7절)의 경로와 시험도 변환하므로 상호 재귀로 정의한다.

파생 규칙은 변환하지 않는다. 합성한 스키마의 `allRules`가 모든 속성의 파생 규칙을 다시 생성하므로, 같은 파생 규칙이 두 번 생성되지 않는다. 모듈이 코어의 클래스에 추가한 자리도 `slot(p)` 규칙을 생성한다. 하위 클래스 관계는 합성한 스키마의 `parents`로 계산한다. 따라서 코어 규칙의 대상 `.classes [c]`는 `c`의 하위 클래스로 선언한 모듈 클래스의 개체를 포함한다.

서로 참조하지 않는 두 모듈은 `Extension.also`로 통합한 뒤 합성한다(`B.extend (X.also Y)`). `also`가 없으면 두 모듈을 `(B.extend X).extend Y`로 합성해야 한다. 이 경우 `Y`의 타입이 `X`에 의존하므로 합성의 순서를 변경할 수 없고, 클래스 타입의 중첩이 깊어진다. 한 모듈이 다른 모듈의 클래스를 참조하면 그 모듈은 `Extension (B.extend X)`로 작성한다.

모듈을 완전한 `Schema`로 작성하고 IRI로 연결하는 방법은 사용하지 않았다. 이 방법에서 모듈의 규칙은 코어의 속성을 타입으로 참조할 수 없으므로, 빌드가 속성 이름의 오기를 검출하지 않는다. 모듈의 클래스를 코어 클래스의 하위 클래스로 선언할 수도 없다.

이름의 중복은 타입으로 검출하지 않는다. 코어와 모듈이 같은 클래스 이름, 속성 이름, 규칙 이름을 사용하면 합성한 스키마의 `Schema.problems`가 보고한다. `LeanoniaTest/Schema.lean`의 `Compose` 시험은 이름이 중복된 모듈에서 문제 다섯 개의 보고를 확인한다.

`Extension.also`, `Schema.extend`, `Range.map`은 `Range.El`과 같이 `@[reducible]`로 표시한다(2.2절). 합성한 스키마에서 `has`의 값 타입 `(S.range p).El IRI`를 계산하려면 Lean이 타입 검사 중에 이 정의를 펼쳐야 한다.
