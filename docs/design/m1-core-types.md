# M1 설계: 핵심 타입과 예제 3개

이 문서는 마일스톤 1의 설계 스케치이다. M1-3 이후의 위임 브리프는 이 문서와 같은 폴더의 `m1-sketch.lean`을 참조한다. 근거 명세 결정은 P1a, D1, D4, D9, D11, SC2, SC3a~h, SC5, E1a, F2-12, F15, F17~F20, F2-10, RK1~RK3이다.

## 1. 범위

M1은 예제를 작성하기 전에 D1 초안의 세부(Range, Rule, Definition, Binding, Action, Value의 생성자와 필드)를 완성한다. 예제를 작성하기 시작한 뒤 예제를 기술하기 위해 핵심 타입을 수정해야 하면 RK3에 해당하므로 구현을 멈추고 보완 인터뷰를 요청한다. 따라서 이 문서의 타입은 M2~M9의 정리와 기능이 요구하는 정보를 모두 포함해야 한다.

M1에서 구현하는 것은 값과 어휘의 타입, 규칙의 구문, 스키마와 온톨로지, 기록(Records), 저장(Dataset)과 추가(append), 현재 상태(view), 액션과 질의의 타입, 어휘 출력이다. 규칙의 의미(Holds), 검사기, 액션의 실행(submit, commit, abort), 분류, 가져오기, SHACL, 질의의 구성 함수는 해당 마일스톤에서 구현한다. G2가 `Leanonia/`의 `sorry`를 금지하므로 M1의 라이브러리에는 이후 마일스톤 함수의 빈 정의를 두지 않는다.

`m1-sketch.lean`은 이 문서의 4절과 7절을 Lean으로 작성한 통합 스케치이다. Lean 4.36.0에서 단독으로 컴파일되며(약 2.4초), `#guard` 검사 24개가 통과하고 `append_extends`는 propext, Classical.choice, Quot.sound만 사용한다. M1-3~M1-8은 이 스케치를 모듈로 나누어 옮기고 남은 함수를 작성한다. 스케치의 선언과 모듈의 대응은 4절의 소제목에 기록하였다.

## 2. arena 결과

두 후보(opus xhigh, 부모 모델)가 같은 브리프로 스케치를 작성하였고, 읽기 전용 교차 판정(opus xhigh)이 채점하였다. 두 스케치는 모두 Lean 4.36.0에서 컴파일되었다.

| 기준 | 후보 A | 후보 B |
|---|---|---|
| 예제 표현력 | 5 | 4 |
| 컴파일 시점 보장 | 4 | 3 |
| 증명 가능성 | 3 | 4 |
| 처음 사용하는 사람의 작성 편의 | 3 | 4 |
| 실행 경로 | 4 | 3 |
| 인터페이스 깊이 | 4 | 3 |

교차 판정은 후보 A를 base로 추천하였다. 이 설계는 저장 방식과 규칙 구조에서 후보 B를 base로 선택하였으므로 판정과 일치하지 않는다. 근거는 다음과 같다.

- 후보 A는 view를 계산할 때마다 IRI에 번호를 다시 부여한다. 기록을 추가하면 관점과 사건에만 나타나는 개체의 번호가 바뀌므로, 두 데이터셋을 비교하는 정리(M5의 보존, M6의 활성 조건)에 번호 대응 보조정리가 필요하다. 후보 B는 추가 시점에 번호를 부여하고 이전 번호를 유지한다.
- 판정이 후보 B의 저장 방식에서 지적한 결함(접두어 축약의 누락 위험, 증명되지 않은 append)은 전체 IRI를 사용하고 번호를 배열 끝에만 추가하면 제거된다. 통합 스케치에서 `append_extends`를 증명하였다.
- 후보 A의 재귀 Shape는 세 예제에 필요하지 않은 표현력을 제공하는 대신 3치 의미, SHACL 내보내기, 국소 검사를 모두 재귀로 만든다. 판정도 SHACL 내보내기, 규칙 IRI, 보고 행, 국소 검사의 네 항목에서 후보 B가 우수하다고 평가하였다. lean_hybrid의 카페인 규칙 다섯 개도 경로, 검사, 조건(`onlyIf`)으로 구성된 평면 구조이다.

후보 A에서 이식한 것은 다음과 같다.

1. 전체 IRI. 접두어 축약을 사용하지 않는다. 접두어는 표시와 Turtle 출력에만 사용한다.
2. 2단계 사건 처리. 제출(submit)은 사건을 미확정으로 추가하고, 확정(commit)과 취소(abort)는 상태만 추가한다. 액션의 기록은 그 사건이 성립시키는 새 개체에 대한 것만 허용하므로 미확정 사건은 현재 상태를 바꾸지 않는다. AC-06의 취소 사례와 SC3e(사건은 확정 또는 취소된다)에 해당한다.
3. 날짜 범위 `Range.date`와 구조체 `Date`. 후보 B의 `literal datatype`은 날짜의 어휘 형식을 검사하지 않으므로 SC5-10과 AC-08에서 pySHACL과 일치하지 않을 수 있다.
4. 파생 규칙의 이름에 IRI의 지역 이름을 사용한다. 후보 B의 이름은 전체 IRI를 포함하여 shape IRI에 `#`이 두 번 나타난다. 이름의 중복은 후보 B의 시작 시 검사로 확인한다.

두 후보와 다르게 정한 것은 다음과 같다.

1. **값의 저장은 D1 초안을 유지한다.** 두 후보는 저장된 값을 타입 없는 RDF 값으로 바꾸었고, 교차 판정은 이것이 D1의 허용 범위 밖이므로 사용자 확인이 필요하다고 지적하였다. 이 설계는 `Graph`의 값을 D1과 같이 속성의 범위에 의존하는 타입으로 저장하고, 범위로 해석되지 않는 가져온 값만 `misfits` 목록에 보관한다. 규칙의 의미는 두 목록을 타입 없는 값으로 투영한 `Graph.cells`로 정의하므로 SHACL과 같은 방식으로 판정한다. 추가 비용은 투영 함수 하나이다.
2. **IRI는 구조체이다.** 두 후보 모두 개체를 값으로 가지는 속성에 문자열(`"Alice"`)을 쓸 수 있었다(판정의 공통 결함 2). `IRI`를 문자열과 다른 타입으로 정의하여 이 오류를 빌드 오류로 만든다. 통합 스케치에서 `has .borrower "Alice"`가 타입 오류로 보고됨을 확인하였다.
3. **비교 기준값은 리터럴이다.** `atLeast (.quantity ⟨80.0, degC⟩)`처럼 단위를 포함한 기준을 쓸 수 있다(판정의 공통 결함 5).
4. **규칙 이름은 SC2 출력 초안의 형식을 따른다.** 파생 규칙은 `slot(temperature)`, `range(temperature)`처럼 종류와 속성 이름으로, 대응 규칙은 `binding(DefectCause ~ Hazard)`처럼 두 클래스 이름으로 표시한다.

후보 B에서 유지한 것은 기록(`Records`)과 저장(`Dataset`)의 분리, 추가 시점의 번호 부여, 개체 단위의 데이터 작성(`node`), 평면 규칙(대상, 경로, 검사, 조건), 일반 규칙으로 표현한 파생 규칙, 기본 맥락의 조건만 읽는 대응 규칙, `abbrev` 스키마(숫자 리터럴의 타입 지정 생략), 시작 시 IRI 중복 검사이다. 두 후보가 수렴한 것은 열거형을 포함하는 `Schema`, 완전성 증명이 있는 생성자 목록, 네 가지 자리 상태, 관점마다 별도의 스키마, 관점에 의존하는 대응 규칙의 클래스 필드, 부정이 없는 정의식이다.

제외한 것은 후보 A의 재귀 Shape와 실행 시 번호 재부여, 후보 B의 접두어 축약, `literal datatype` 범위, `minLength`·`maxLength`·`hasValue` 검사(세 예제와 명세에서 사용하지 않음), 두 후보의 타입 없는 저장이다.

적용한 원칙은 다음과 같다. model-the-domain에 따라 H-RDF의 기록(추가만 하는 목록)과 현재 상태(계산하는 view)를 분리하였다. type-system-discipline에 따라 IRI를 구조체로, 대응 규칙의 클래스를 관점에 의존하는 타입으로 정의하였다. encode-lessons-in-structure에 따라 자리, 범위, 단위 검사를 선언에서 파생하였다. never-block-on-the-human에 따라 사용자 확인이 필요한 변경(타입 없는 저장) 대신 D1을 유지하는 방안을 선택하였다.

### 2.1 검토(interrogate) 결과

통합 스케치를 검토자 두 명(opus xhigh, 부모 모델)이 읽기 전용으로 검토하였다. 질문은 "M2~M9와 예제 3개를 이 핵심 타입의 수정 없이 구현할 수 있는가"이다. 검토자 A는 18건, 검토자 B는 13건을 보고하였다. 다음 항목을 반영하였고, 반영한 뒤 스케치를 다시 컴파일하여 `#guard`로 동작을 확인하였다.

| 반영한 항목 | 제기한 검토자 | 변경 |
|---|---|---|
| 같은 기록을 두 번 추가하면 현재 상태가 바뀐다(RDF는 집합) | A, B | `cells`는 서로 다른 칸만 반환한다. `fillOf?`는 서로 다른 (사건, 값)만 센다 |
| 미정 채우기의 허용 판정 | A, B | 채우는 개체가 성립해야 하고, 허용 클래스를 모두 만족해야 하며(H-RDF 5.5 질의 2), 미정을 가진 모든 자리의 범위를 만족해야 한다. 판정은 미정마다 한 번이며 모든 맥락에 적용한다 |
| IRI 열거(`sh:in`)를 작성할 수 없다 | A, B | `ValueTest.oneOf : List (Value IRI)` |
| 언어 태그를 표현할 수 없다(카페인 원자료에 176개) | A, B | `Literal.langString`, `Range.text`(값은 `Text`, 문자열에서 강제 변환) |
| 비ASCII 지역 이름(`rel:받는이`)이 시작 시 검사에서 거부된다 | A, B | 규칙 이름에 비ASCII 문자를 허용한다 |
| 지역 이름의 충돌과 빈 지역 이름을 해결할 방법이 없다 | A, B | `Schema.className`, `propertyName`(기본값은 지역 이름, 재정의 가능). `uniqueLabel` 제거 |
| `hrdf:Unknown`은 노드이며 식별자를 가진다 | A, B | `Slot.unknown (u : Option Ref)` |
| 단위가 있는 수량 노드의 수치가 잘못되면 단위가 사라진다 | A, B | `Literal.rawQuantity (value : Literal) (unit : Option IRI)` |
| 자리 선언에서 "없음"이 항상 위반이 된다(H-RDF 규칙 2와 불일치) | B | 자리는 `slot(p)`(`Test.stated`, 값 또는 표시가 있음)를 파생한다. 필수 규칙은 `minCount`로 작성한다 |
| 예제의 질의를 실행 파일에 전달할 필드가 없다(AC-12) | A | `Query`, `App.queries` |
| 확정과 취소가 모두 기록된 사건이 확정으로 처리된다 | A, B | 두 상태가 모두 있으면 확정으로 보지 않는다 |
| 지역 함수는 증명에서 참조할 수 없다 | A | `Graph.admits`, `resolveSlot`, `isA`, `fits`를 최상위 정의로 분리 |

반영하지 않은 항목과 근거는 다음과 같다.

- 미정을 "없음"으로 닫는 사건(검토자 A). H-RDF 문서는 이를 "남은 과제"로 기록하고 있으며 명세와 예제에서 사용하지 않는다.
- 타입이 있는 액션 인자와 관점 클래스의 인자(A, B). 인자 이름은 실행 중에 확인한다. 예제는 모든 액션을 `#guard`로 실행하므로 인자 이름의 오기는 빌드에서 발견된다. 액션은 기본 맥락의 클래스만 인자로 받는다.
- `Binding`의 이름 필드(B). 클래스 이름(`className`)을 재정의하면 표시 이름의 충돌을 해결할 수 있다.
- 날짜의 시간대. 시간대가 있는 `xsd:date`는 M3에서 해석되지 않는 리터럴로 가져오며 README에 제한으로 기록한다.

## 3. 데이터 흐름

1. 사용자는 스키마를 열거형과 match로 작성하고(F15), 데이터를 `Records`로 작성한다. 가져오기(M3, M4)와 액션(M5)도 `Records`를 만든다.
2. `Dataset.append`가 유일한 쓰기 함수이다. 새 IRI에 `NodeId`를 부여하여 `names` 배열의 끝에 추가하고, 문장을 저장 형식으로 변환하여 각 목록의 끝에 추가한다. 이전 기록은 변경하지 않는다(D4). `Records.build`는 빈 데이터셋에 대한 `append`이다.
3. `Dataset.view`는 사건과 상태로부터 현재 상태를 계산한다. 성립하지 않는 개체의 사실을 제외하고, 확정된 사건이 허용되는 값으로 채운 미정 자리를 채워진 자리로 바꾼다. 기록은 삭제하지 않는다.
4. 검사(M2), 분류(M7), 질의(M9)는 view를 읽는다. 명세 수준의 정의는 목록으로 작성하고, 실행 속도가 필요한 함수는 실행마다 색인을 만들어 사용하며 명세 수준 정의와의 일치를 증명한다(M2의 색인은 `m2-rules-checker.md` 4.1절).
5. 기록은 로그이고 의미는 집합이다. 같은 문장이나 사건이 두 번 기록되어도 현재 상태와 판정은 바뀌지 않는다.

## 4. 핵심 타입

`m1-sketch.lean`의 `namespace Leanonia` 부분이 M1-3의 기준이다. 필드 이름과 생성자는 스케치와 같게 작성한다. 이 절은 스케치에 나타나지 않는 의미와 결정을 기록한다.

### 4.1 값과 식별자 (`Leanonia/Value.lean`)

- `IRI`는 문자열 필드 하나를 가진 구조체이다. `NodeId`는 실행 중의 번호이다(D9).
- `Decimal`은 정수 가수와 소수 자릿수이다(D11). `OfScientific`은 작성한 소수 자릿수를 유지한다(`65.0`은 가수 650, 자릿수 1). 보고는 작성한 형식으로 출력하고(SC2 초안의 `65.0 >= 60.0`), 비교와 동등 판정은 수치로 한다(`Decimal.eqv`). 구조적 동등(`==`)은 RDF 항의 동등에만 사용한다.
- `Date`에는 유효성 판정, 비교, ISO 8601 문자열 변환을 추가한다. Lean으로 작성한 날짜도 `fits`가 유효성을 검사한다(`⟨2026, 13, 45⟩`는 범위 위반).
- `Text`는 언어 태그가 있을 수 있는 문자열이다. `Range.text`의 값이며 `String`에서 강제 변환되므로 `has .label "카페인 농도"`로 작성한다. `Range.string`은 언어 태그가 없는 문자열(`xsd:string`)만 받는다.
- `Literal.raw`는 가져온 리터럴 가운데 지원하지 않는 자료형이나 잘못된 어휘 형식(`"abc"^^xsd:decimal`, 존재하지 않는 날짜)을 보관한다. `Literal.rawQuantity`는 수치나 단위가 잘못된 수량 노드(`qudt:numericValue`와 `qudt:unit`)를 두 구성 요소로 보관한다. 올바른 수량은 항상 `Literal.quantity`이다.
- `Slot.unknown`은 `hrdf:Unknown` 노드의 IRI를 선택적으로 가진다. Lean으로 작성하는 `unknown .p`는 `none`이다. 패턴에서는 `.unknown _`로 작성한다.
- `Range.El`은 reducible이다. 스키마와 온톨로지를 `abbrev`로 선언하면 `has .affectedUnits 12`, `has .dueDate ⟨2026, 3, 1⟩`, `has .temperature ⟨85.0, degC⟩`처럼 값의 타입을 지정하지 않아도 된다(스케치에서 확인). `def`로 선언하면 숫자 리터럴에서 `OfNat` 오류가 발생하므로 README에 이 규칙을 기록한다.
- `Range.decode`는 값의 종류를 확인한다. 수량의 단위는 단위 규칙이, 개체의 클래스는 `Graph.fits`와 범위 규칙이 판정한다. `decimal` 범위는 `Literal.decimal`만 받는다. RDF 자료형과 `Literal` 생성자의 대응은 M3에서 정한다.

### 4.2 규칙과 정의식 (`Leanonia/Rule.lean`)

- 규칙 하나는 SHACL property shape 하나에 대응한다. 이름 하나, 보고 행의 규칙 열 하나, shape IRI 하나(`shapeNamespace ++ name`)를 가진다.
- `Target.classes cs`는 `cs`의 클래스 또는 하위 클래스로 기록된 개체를 선택한다. 분류된 소속은 포함하지 않는다(F18). `Target.subjectsOf p`는 `p`에 대한 문장을 가진 개체를 선택한다.
- `Test.stated`는 자리 규칙이다. 경로의 칸이 하나 이상(값, 알 수 없음, 없음, 미정 가운데 무엇이든) 있으면 만족하고, 없으면 "slot missing without a marker" 위반이다(H-RDF 규칙 2, D1 가정). 미정 자리는 별도의 미정 목록에 보고한다.
- 필수 규칙은 `Test.minCount n`이다. E1a에 따라 채워진 값과 알 수 없음 표시는 개수에 포함하고, 없음 표시와 표시 없는 누락은 개수에 포함하지 않는다. 미정 자리는 사건이 채울 값으로 해석하여 개수에 포함하고 미정 목록으로 별도 보고한다(`m2-rules-checker.md` 3.2절). `ValueTest`는 채워진 값에만 적용한다.
- `Test.consistent`는 한 자리에 값과 알 수 없음·없음 표시가 함께 있는 경우를 위반으로 판정한다(D1 가정). 값과 미정 표시가 함께 있는 경우(SC5-2)는 M5-2에서 사건 위반(SC5-3, SC5-4)과 함께 별도로 판정한다. AC-08이 SC5-2를 SHACL 대조에서 제외하기 때문이다.
- `ValueTest.oneOf`는 IRI와 리터럴의 목록이다(SHACL `sh:in`). 수량은 RDF에서 값 노드이므로 목록에 넣지 않는다. `Schema.problems`가 M8에서 이를 확인한다.
- 비교(`atLeast` 등)의 의미는 다음과 같다. 수(integer, decimal)와 수는 수치를 비교한다. 수량과 수 기준값은 수량의 수치만 비교한다. 수량과 수량 기준값은 단위가 같을 때만 수치를 비교하고, 단위가 다르면 만족하지 않는다. 날짜와 날짜는 날짜 순서로 비교한다. 그 밖의 조합은 만족하지 않는다. 비교와 단위 검사의 세부는 M8의 SHACL 내보내기 형태(수량은 `qudt:numericValue`와 `qudt:unit` 경로)와 같은 결과가 되도록 M2에서 확정한다.
- `Condition`은 규칙의 적용 조건(`when`)과 대응 규칙의 활성 조건에 사용한다. 조건이 성립하지 않는 개체에는 규칙을 적용하지 않는다(lean_hybrid의 `onlyIf`).
- `ClassExpr`에는 부정이 없으므로 분류는 단조이고 최소 고정점이 존재한다(SC5-7). 정의식의 `some`은 분류된 소속도 사용한다.

### 4.3 스키마 (`Leanonia/Schema.lean`)

- D1의 `iri : Class ⊕ Property → IRI`는 `classIri`와 `propertyIri`로 분리하였다. 처음 사용하는 사람이 `.inl`, `.inr`을 작성하지 않도록 한 이름과 형식의 변경이다. `name`, `shapeNamespace`, `classes`, `properties`, `className`, `propertyName`을 추가하였다.
- 생성자 목록(`classes`, `properties`)의 완전성은 빌드에서 증명한다. 가져오기의 IRI 조회, 어휘 출력, 파생 규칙이 이 목록을 사용한다. 후보 B의 측정에서 생성자 300개는 4.8초, 600개는 약 19초에 빌드되었다.
- `className`과 `propertyName`은 보고와 규칙 이름에 사용하는 이름이며 기본값은 IRI의 지역 이름(마지막 `#` 또는 `/` 뒤)이다. 지역 이름이 비어 있거나 겹치면 사용자가 match로 재정의한다.
- `Schema.supers`는 상위 클래스 폐포이며 순환이 있어도 종료한다.
- API에 속하지 않는 보조 함수(`duplicates`, `isFragmentSafe`)는 `Leanonia.Util` 이름공간에 둔다. `open Leanonia`가 이 이름을 최상위에 노출하지 않는다.
- `Schema.derivedRules`는 속성마다 `slot(p)`(그 속성을 자리로 선언한 클래스가 있을 때, 대상은 그 클래스들, `stated`), `consistent(p)`, `range(p)`(`each (fits (range p))`)를 만들고, 범위가 수량이면 `unit(p)`(`each (unitIn units)`)를 추가한다. `allRules := derivedRules ++ rules`이다.
- `Schema.problems`는 클래스·속성 IRI의 중복, 클래스·속성 이름의 중복과 빈 이름, 규칙 이름의 중복(선언과 파생), 허용되지 않는 문자를 포함한 이름, 단위 목록이 비어 있는 수량 범위를 보고한다. 허용 문자는 영문자, 숫자, `-._()`, 공백이 아닌 비ASCII 문자이다. IRI의 중복은 빌드에서 증명하지 않는다. `decide`는 IRI 150개에서 재귀 한도에 도달하였다(두 후보와 판정의 측정).

### 4.4 맥락, 대응 규칙, 온톨로지 (`Leanonia/Ontology.lean`)

- `Binding.when`은 기본 맥락의 스키마만 사용하므로 활성 상태는 관점의 데이터에 의존하지 않는다(SC3h). 대응 규칙에는 이름 필드가 없고, 표시 이름은 `binding(<왼쪽 클래스 이름> ~ <오른쪽 클래스 이름>)`이다. 대응 규칙은 SHACL로 내보내지 않으므로 IRI가 필요하지 않다(F17).
- `Ontology.contextName`은 맥락의 스키마 `name`이다. 예제는 기본 맥락의 스키마 이름을 `default`로 둔다(SC2 초안의 `3 contexts (default, robot, chem)`).
- `Ontology.single`은 관점이 없는 온톨로지(`Aspect := Empty`)이며 `abbrev`이다. 도서관과 카페인 예제가 사용한다.
- `Ontology.vocabulary`는 (맥락 이름, `class` 또는 `property`, IRI)의 목록이다. 맥락 순서(기본 맥락, `aspects` 순서)와 `classes`, `properties`의 순서를 따른다.
- `Ontology.problems`는 각 맥락의 `Schema.problems`, 맥락 이름·shape 이름공간·관점 그래프 IRI·대응 규칙 표시 이름의 중복을 보고한다. 실행 파일은 시작할 때 이 검사를 수행하고, 문제가 있으면 종료 코드 2로 끝난다. 예제는 `#guard ontology.problems == []`로 빌드에서 확인한다.

### 4.5 기록 (`Leanonia/Records.lean`)

- 작성 함수는 `has`, `unknown`, `absent`, `void`, `node`, `accepts`이다. `Stmt.slot`의 값은 속성의 범위로 타입이 정해지므로 Lean으로 작성한 데이터의 값은 빌드에서 검사된다(P1a).
- `Stmt.raw`는 타입이 정해지지 않은 값이다. 가져오기가 사용하며, 예제는 잘못된 데이터의 사례(lean_hybrid의 `ex2:d_conc_x`처럼 수치가 문자열인 값)를 작성할 때 사용한다. `append`가 범위로 해석하고, 해석되지 않는 값은 `Misfit`으로 저장한다.
- 사건의 `fills` 값은 가져온 데이터와 같이 실행 중에 타입을 검사한다(D1, SC5-4).

### 4.6 저장과 추가 (`Leanonia/Dataset.lean`)

- D1의 `Dataset.facts`와 `aspects`는 `Dataset.graphs : Graphs O`의 `base`와 `aspects`이다. `view`가 같은 형태의 `Graphs O`를 반환하도록 두 필드를 하나의 구조체로 통합한 이름 변경이다.
- D1의 `Graph.types : Entity → List S.Class`와 `values : Entity → (p : S.Property) → List (Slot ...)`는 목록에 저장하고 `Graph.typesOf`와 `Graph.values`로 제공한다(D1 비고). `values`는 속성의 범위로 타입이 정해진 값을 반환하므로 액션이 사용한다. `Graph.cells`는 값을 `encode`로 투영하고 `misfits`를 채워진 값으로 추가한 뒤 중복을 제거한 목록이며 규칙의 의미(M2)가 사용한다.
- `append`는 IRI를 기본 맥락의 항목, `O.aspects` 순서의 관점 항목, 사건, 상태의 순서로 번호를 매긴다. 이미 있는 IRI는 같은 번호를 사용한다. 기록되지 않은 IRI의 번호를 묻는 경우는 없어야 하며, M1-3b에서 `append` 뒤의 `iri`와 `find?`가 기록된 모든 IRI에서 일치함을 증명하거나 `#guard`로 확인한다.
- `Dataset.Extends d d'`는 `names`, 각 맥락의 `types`·`facts`·`misfits`·`accepts`, `events`, `statuses`가 모두 `d`의 목록을 접두어로 가진다는 관계이다. `append_extends : d.Extends (d.append r)`를 증명하였다. AC-06의 고정 문장("사건을 추가한 뒤의 기록은 이전 기록을 접두어로 가진다")이 이 정리를 사용한다.
- 관점 그래프가 함수이므로 관점 그래프를 읽을 때마다 `append`의 변환이 다시 실행된다. 실행 파일의 경로(M2 이후)는 `append` 직후와 view 계산 직후에 관점 그래프를 한 번 계산하여 보관한다.

### 4.7 현재 상태 (`Leanonia/View.lean`)

- `Dataset.isCommitted ev`는 `(ev, committed)`가 기록되어 있고 `(ev, aborted)`가 기록되어 있지 않을 때 참이다. 두 상태가 모두 있으면 M5의 사건 규칙이 위반으로 보고한다.
- `Dataset.live e`는 H-RDF 5.1절의 성립 여부이다. `e`를 성립시키는 사건이 없거나 그 가운데 확정된 사건이 있고, `e`를 종료하는 확정된 사건이 없으면 성립한다.
- `Dataset.fillOf? v`는 `v`를 채우는 확정된 사건의 서로 다른 (사건, 값)이 하나일 때 그 값이다. 둘 이상이면 미정으로 두고 검사기가 SC5-3으로 보고한다.
- `Dataset.admits v x`는 다음을 확인한다. 값이 개체이면 성립하는 개체여야 한다. 모든 맥락에서 `v`의 허용 클래스를 모두 만족해야 한다(H-RDF 5.5 질의 2, SC5-4). `v`를 가진 모든 자리의 범위(종류와 클래스)를 만족해야 한다. `acceptedFill`은 허용된 채움만 반환하고, 허용되지 않으면 미정으로 두어 검사기가 SC5-4로 보고한다.
- `Graph.resolve`는 성립하지 않는 개체의 `types`, `facts`, `misfits`를 제외하고, 미정 자리를 허용된 값으로 채운다.
- 이 정의는 명세 수준의 목록 함수이다. M2의 검사기는 이 정의를 그대로 사용하고, 빠른 계산과 일치 증명은 M5에서 추가한다(`m2-rules-checker.md` 8절).

### 4.8 액션 (`Leanonia/Action.lean`)

- `Action`은 이름, 매개변수(이름과 기본 맥락의 범위), 실행 함수(`Dataset O → Args → Except String (Records O)`)이다. 제출 조건은 작성하지 않으며, M5의 `submit`이 규칙과 대응 규칙에서 국소 검사를 계산한다(F19).
- `Args.iri`, `Args.date`처럼 범위의 종류마다 인자를 읽는 함수를 둔다. 매개변수의 클래스 검사는 `submit`이 `params`로 수행한다.
- M5의 처리 단계는 다음과 같다. `submit`은 인자를 `params`로 검사하고 `run`을 실행한다. 결과 기록에서 사건 IRI는 새 IRI이고, 사건은 새 개체만 성립시키며, 개체 항목과 허용 타입 항목은 그 사건들이 성립시키는 개체와 새 미정에 대한 것이고, 상태는 포함하지 않는지 확인한다. 그다음 사건이 확정된 상태를 가정한 view에서 국소 검사를 수행하고, 통과하면 사건을 미확정으로 추가한다. `commit`은 국소 검사를 다시 수행하고 `(ev, committed)`를 추가한다. `abort`는 미확정 사건에 `(ev, aborted)`를 추가한다. 이 규칙에 따라 액션은 기존 개체에 관점 해석을 추가하거나 종료할 수 없다.

### 4.9 질의와 실행 파일 (`Leanonia/Query.lean`, `Leanonia/Cli.lean`)

- `Query`는 이름, 열 이름, 결과 행을 계산하는 함수(`Dataset O → List (List (Value IRI))`)이다. M9는 패턴 조회(한 맥락 안의 트리플 패턴 연결)와 경로(속성의 나열, 전이 폐포)로 `Query`를 만드는 함수를 추가한다(F2-12).
- `App`은 데이터, 액션 목록, 질의 목록이다. 예제의 `main`은 `def main (args : List String) : IO UInt32 := Leanonia.cli ontology app args`이다.
- M1의 명령은 `vocab` 하나이다. 어휘를 한 줄에 하나씩 `<맥락 이름>\t<class 또는 property>\t<IRI>` 형식으로 출력하고 0을 반환한다. 알 수 없는 명령은 사용법을 표준 오류에 출력하고 2를 반환한다. `check`(M2), 가져오기(M3), 액션 명령(M5), `classify`(M7), `shacl`(M8), `query`(M9)는 해당 마일스톤에서 추가한다.

## 5. 불변 조건의 위치

| 불변 조건 | 위치 |
|---|---|
| 맥락마다 별도의 어휘, 다른 관점의 어휘 금지(AC-02) | 타입. 규칙은 `Rule S.Class S.Property`, 대응 규칙의 클래스는 관점에 의존하는 타입 |
| Lean으로 작성한 값의 타입(P1a) | 타입. `Stmt.slot`과 `has`, `IRI` 구조체 |
| 생성자 목록의 완전성 | 빌드 시 기본 전술 증명 |
| IRI와 이름의 중복 금지 | 실행 시작 시 `Ontology.problems`, 예제의 `#guard` |
| 기록의 추가만 허용(D4) | `append`가 유일한 쓰기 함수, `append_extends` |
| 중복 기록의 무해성 | `cells`와 `fillOf?`의 중복 제거 |
| 활성 상태는 기본 맥락만 읽음(SC3h) | 타입. `Binding.when : Condition B.Class B.Property` |
| 정의식의 단조성(SC5-7) | 타입. `ClassExpr`에 부정이 없음 |
| 가져온 값의 형식, 단위, 사건 값의 타입 | 실행 시 파생 규칙, `Dataset.admits`, 사건 규칙(M2, M5) |

## 6. 이후 마일스톤에 미룬 결정

- M2. 이 항목의 결정은 `m2-rules-checker.md`에 기록하였다. 경로는 채워진 값(개체와 리터럴)을 통해 계속되고 역방향 단계는 리터럴에서도 시작한다(3.3절). 규칙의 판정은 이치이며 미정은 열린 빈자리의 목록으로 별도 보고한다(3.1절, 3.6절). `maxCount`에서 미정의 처리, `check_sound`와 `check_complete`, 형식화된 위반 기록(규칙 참조, 개체 번호, 내용)과 보고 행의 분리, 위반 내용 문구, 비교·단위 검사와 SHACL 내보내기의 일치, `Date.valid`를 포함한 `fits`. 같은 기록을 두 번 추가하면 `types` 행이 중복되므로 규칙 대상은 개체의 중복을 제거하여 계산한다. `Decimal`의 `==`는 기록한 자릿수까지 비교하므로 `5.34`와 `5.340`은 다르다. 크기 비교(`atLeast`, `lessThan`)는 값의 크기로 판정하고, `oneOf`의 동등성은 SHACL `sh:in`의 판정과 일치하도록 정한다.
- M3. RDF 자료형과 `Literal` 생성자의 대응표(잘못된 수량 노드, `xsd:double`과 시간대가 있는 날짜는 `raw`). `Stmt.raw`로 가져온 값은 `append`가 범위로 해석한다. 한 실행의 입력 파일을 모두 읽은 뒤 `hrdf:Void`, `hrdf:Unknown`, `hrdf:accepts`를 전역으로 확인하고 `Records`로 변환한다. 빈 노드의 IRI 표현. 알 수 없는 어휘(SC5-1)와 다른 관점의 어휘(SC5-5)는 `Dataset`에 저장하지 않고 가져오기 진단으로 반환하며 실행 파일이 검사 보고와 통합한다. 세부는 M3 설계(`m3-rdf-import.md`)에서 정하였다.
- M5. 국소 검사가 `inv`와 `plus` 경로를 통해 영향을 받는 대상을 계산하는 방법, 액션 명령의 입력과 출력 형식, 보존 정리의 문장(`commit` 기준), 사건 규칙(채움의 중복, 상태의 중복과 충돌). H-RDF의 RDF 표현(`hrdf:fills`, `hrdf:with`)은 채움 하나를 짝으로 표현하므로 RDF로 가져오고 내보내는 사건은 채움을 하나만 가진다.
- M6. AC-07의 고정 문장은 두 데이터셋의 기본 맥락 view가 같다는 가정으로 작성한다.
- M8. 미정 자리와 표시의 SHACL 표현, 하위 클래스 대상의 내보내기, 일치 정리의 가정(IRI 중복 없음). pySHACL은 현재 상태만 검사하지 않으므로, 사건이 있는 데이터는 현재 상태를 RDF로 내보낸 그래프로 대조하거나 성립 조건을 SHACL Core로 내보낸다.
- M9. `Query`를 만드는 패턴 조회와 경로 함수, CSV 출력 형식.
- M10. 목록 리터럴의 원소가 32개를 초과하면 Lean이 원소에 기대 타입을 전달하지 않으므로 `.hplcRun` 같은 점 표기가 `Unknown constant` 오류를 발생시킨다. README에 이 제한과 우회 방법(타입을 지정한 하위 목록으로 분할, 카페인 예제의 `analyses`, `preparation`, `validation`)을 기록한다.
- 성립하지 않는 개체(종료된 대출)의 자리는 검사하지 않는다. 현재 상태만 검사한다.

## 7. 예제 설계

세 예제는 `Leanonia`만 가져온다. 스키마와 온톨로지는 `abbrev`로 선언하고, IRI는 이름공간 함수(`def lib (s : String) : IRI := ⟨"http://example.org/library#" ++ s⟩`)로 작성한다. 열거형 생성자의 이름은 스케치의 이름을 사용한다.

### 7.1 제조 설비 이상 (`examples/plant/`, 라이브러리 `Plant`, 실행 파일 `plant`)

이름공간은 `plant:` = `http://example.org/plant#`, `mnt:` = `http://example.org/plant/maintenance#`, `qlt:` = `http://example.org/plant/quality#`, `sft:` = `http://example.org/plant/safety#`, `unit:` = `http://qudt.org/vocab/unit/`, 데이터 `ex:` = `http://example.org/plant/data#`이다. shape 이름공간은 `http://example.org/plant/shapes/<맥락 이름>#`, 관점 그래프 IRI는 `http://example.org/plant/graph/<관점 이름>`이다.

| 맥락 | 클래스 | 속성(범위) | 자리 | 선언한 규칙 |
|---|---|---|---|---|
| default | `plant:Equipment`, `plant:Anomaly` | `plant:label`(string), `plant:onEquipment`(entity Equipment), `plant:temperature`(quantity `unit:DEG_C`), `plant:vibration`(quantity `unit:MilliM-PER-SEC`) | Equipment: label. Anomaly: onEquipment, temperature, vibration | `vibration-nonnegative` |
| maintenance | `mnt:Failure` | `mnt:failureMode`(string) | Failure: failureMode | 없음 |
| quality | `qlt:DefectCause` | `qlt:defectType`(string), `qlt:affectedUnits`(integer) | DefectCause: defectType | `affected-units-nonnegative` |
| safety | `sft:Hazard` | `sft:severity`(string) | Hazard: severity | `severity-scale`(low, medium, high) |

- 대응 규칙은 `binding(Failure ~ DefectCause)`(조건 없음)와 `binding(DefectCause ~ Hazard)`(조건: 온도 80.0 ℃ 이상)이다.
- 클래스 이름 `Anomaly`는 명세의 "설비 사건"에 해당한다. H-RDF의 사건(`Event`)과 구분하기 위하여 이 이름을 사용한다.
- 데이터에는 설비 1개와 이상 3개를 둔다. 온도 85.0 ℃(세 관점의 해석이 모두 있음), 80.0 ℃(안전 해석만 있음, 품질–안전 대응 규칙 위반), 79.9 ℃(안전 해석만 있음, 활성 조건 불성립)이며, 진동에 알 수 없음과 없음 표시를 하나씩 사용한다. 두 표시는 `slot(vibration)`을 만족한다.

### 7.2 도서관 대출과 예약 (`examples/library/`, 라이브러리 `Library`, 실행 파일 `library`)

이름공간은 `lib:` = `http://example.org/library#`, 데이터 `ex:` = `http://example.org/library/data#`, shape 이름공간은 `http://example.org/library/shapes#`이다. 온톨로지는 `Ontology.single "library" schema`이다.

| 클래스 | 자리 |
|---|---|
| `lib:Member` | name |
| `lib:Item` | title |
| `lib:Loan` | item, borrower, dueDate |
| `lib:Reservation` | item, reservedBy, recipient |

속성의 범위는 `lib:name`·`lib:title`이 string, `lib:item`이 entity Item, `lib:borrower`·`lib:reservedBy`·`lib:recipient`가 entity Member, `lib:dueDate`가 date이다.

- 선언한 규칙: `loan-limit`(Member, `inv borrower`, maxCount 2), `item-one-loan`(Item, `inv item`, maxCountOf 1 (isA Loan)).
- 데이터: 회원 alice, bob, 자료 book_1, book_2. `loan_1`(alice, book_1)은 반납 사건 `ev_return_1`(확정)이 종료한다. `reservation_1`(bob이 book_1을 예약)은 `ev_reserve_1`(확정)이 성립시키며 수령자 자리가 미정 `next_book_1`이다. `next_book_1`의 허용 타입은 Member이다. `loan_2`(book_1)의 대출자 자리도 같은 미정 `next_book_1`이며, 대출 처리 사건 `ev_handover_2`(확정)가 `next_book_1`을 bob으로 채우고 `loan_2`를 성립시킨다. 따라서 현재 상태에서 두 자리가 모두 bob이다. `reservation_2`(alice가 book_2를 예약)는 `ev_reserve_2`(취소)가 성립시키므로 현재 상태에 없다.
- 액션: `checkout`(인자 event, loan, member, item, due), `handOver`(인자 event, loan, reservation, member, due. 예약의 수령자 미정 자리를 대출자로 가지는 새 대출과, 그 자리를 member로 채우고 대출을 성립시키는 사건을 기록), `return`(인자 event, loan. 대출을 종료하는 사건을 기록). 대출 한도는 액션에 작성하지 않는다. 예제는 세 액션을 `#guard`에서 실행한다.

### 7.3 카페인 HPLC (`examples/caffeine/`, 라이브러리 `Caffeine`, 실행 파일 `caffeine`)

lean_hybrid의 카페인 예시(`LeanHybrid/Caffeine/Ontology.lean`, `Data.lean`, 원자료 `caffeine_kg/kg/caffeine_kg.ttl`)를 사용한다. 이름공간은 `obo:` = `http://purl.obolibrary.org/obo/`, `cfo:` = `https://example.org/caffeine-ontology#`, `afr:` = `http://purl.allotrope.org/ontologies/result#`, `rdfs:` = `http://www.w3.org/2000/01/rdf-schema#`, 데이터 `ex:` = `https://example.org/caffeine-kg/`이다. lean_hybrid의 CURIE `OBI:0000443`은 `obo:OBI_0000443`이다. shape 이름공간은 `https://example.org/caffeine-ontology/shapes#`이다. 온톨로지는 `Ontology.single "caffeine" schema`이다.

클래스 28개(lean_hybrid와 같음):

| 구성 | 클래스 | 상위 클래스 |
|---|---|---|
| 분석 | `obo:OBI_0000443`, `obo:OBI_0001630`, `obo:OBI_0002116`, `cfo:RepeatabilityRun`, `cfo:CaffeineAssay`(정의 클래스) | RepeatabilityRun → OBI_0002116 → OBI_0001630 → OBI_0000443 |
| 측정 자료 | `obo:IAO_0000032`, `cfo:CaffeineConcentration`, `cfo:CaffeineMassFraction`, `cfo:DetectionLimit`, `cfo:QuantificationLimit`, `cfo:ConcentrationPrecision`, `cfo:ConcentrationAccuracy`, `afr:AFR_0002443` | cfo 측정 자료 6개 → IAO_0000032. ConcentrationPrecision은 AFR_0002443도 상위 클래스로 가진다 |
| 그 밖 | `obo:CHEBI_27732`, `obo:OBI_0000275`, `obo:OBI_0000747`, `obo:FOODON_03543416`, `obo:FOODON_03543417`, `cfo:MethodParameter`, `cfo:MethodPerformanceEvaluation`, `obo:OBI_0000603`, `obo:OBI_0000272`, `obo:OBI_0302884`, `obo:OBI_0302885`, `cfo:Dilution`, `obo:OBI_0200000`, `obo:CHEBI_31794`, `obo:CHEBI_15377` | 없음 |

속성 16개(lean_hybrid의 카페인 데이터가 사용하는 술어):

| 속성 | 범위 |
|---|---|
| `rdfs:label` | text(원자료의 이름은 `@ko` 태그를 가진다) |
| `cfo:purpose`, `cfo:analyte` | string |
| `obo:OBI_0000293`(has specified input), `obo:OBI_0000299`(has specified output), `obo:RO_0000052`(inheres in), `obo:BFO_0000050`(part of), `obo:BFO_0000051`(has part), `obo:RO_0001000`(derives from), `obo:IAO_0000136`(is about) | anyEntity |
| `obo:BFO_0000055`(realizes) | entity OBI_0000275 |
| `obo:IAO_0000004`(has measurement value) | quantity, lean_hybrid 규칙 1의 단위 10개(UO_0000273, UO_0000031, UO_0000187, UO_0000186, UO_0000101, UO_0000027, UO_0000018, UO_0000106, cfo:milligram_per_gram, cfo:milliliter_per_minute) |
| `obo:OBI_0001937`(has specified numeric value) | quantity, UO_0000021(g), UO_0000098(mL) |
| `cfo:usesColumn` | entity OBI_0000603 |
| `cfo:followsProtocol` | entity OBI_0000272 |
| `cfo:hasParameter` | entity MethodParameter |

- 자리는 선언하지 않는다. lean_hybrid의 `minCount 1`은 "없음"을 위반으로 판정하는 필수 규칙(E1a)이므로 필수 규칙으로 작성한다. 자리와 필수 규칙을 함께 선언하면 같은 누락이 두 번 보고된다.
- 선언한 규칙(lean_hybrid 규칙 1~5 가운데 범위와 단위 목록으로 파생되지 않는 것): `datum-value-required`(IAO_0000032, IAO_0000004 minCount 1), `datum-single-value`(IAO_0000004 maxCount 1), `datum-about-required`(IAO_0000136 minCount 1), `concentration-nonnegative`(CaffeineConcentration, IAO_0000004 each atLeast 0), `concentration-unit`(each unitIn [mg/L]), `concentration-provenance`(`seq (inv OBI_0000299) (prop OBI_0000293)` minCount 1), `fraction-nonnegative`, `fraction-unit`(mg/g), `fraction-about-coffee`(IAO_0000136 minCountOf 1 (FOODON_03543416 또는 FOODON_03543417)), `decaf-limit`(CaffeineMassFraction, IAO_0000004 each lessThan ⟨1, mg/g⟩, 조건 IAO_0000136이 FOODON_03543417), `parameter-value-required`(MethodParameter, OBI_0001937 minCount 1), `parameter-single-value`(maxCount 1).
- 정의식: CaffeineAssay ≡ OBI_0000443 ⊓ ∃OBI_0000293.CHEBI_27732 ⊓ ∃BFO_0000055.(OBI_0000275 ⊓ ∃RO_0000052.CHEBI_27732).
- 스케치의 카페인 부분은 어휘 전체와 데이터 객체 2개만 포함한다. 예제의 데이터는 lean_hybrid의 정상 데이터 객체 42개를 옮긴다. 잘못된 데이터의 사례(lean_hybrid `caffeine-invalid`)는 별도의 `Records`로 작성하고, 수치가 문자열인 값은 `Stmt.raw`로 작성한다. 잘못된 데이터의 이름공간 `ex2:`는 원자료 `tests/invalid_example.ttl`의 `https://example.org/caffeine-kg-test/`이다.

## 8. 어휘 출력과 AC-01

`lake exe <예제> vocab`은 4.9절의 형식으로 출력한다. 하네스(M1-5)는 `evals/expected/ac01_<예제>.txt`를 이 문서의 7절에서 작성한다. 각 줄은 `<맥락>\t<class 또는 property>\t<IRI>`이며, 실행 파일의 출력이 기대 줄을 모두 포함해야 한다. 기대 줄의 수는 제조 설비 13개, 도서관 11개, 카페인 44개이다.

## 9. 컴파일 실패 사례와 AC-02

`evals/cases/compile_fail/`의 사례는 `Leanonia`만 가져오고 사례 안에 작은 스키마를 정의한다. 예제 모듈에 의존하지 않으므로 예제보다 먼저 통과할 수 있다. 스케치에서 측정한 메시지는 다음과 같다.

| 사례 | Lean의 메시지 |
|---|---|
| 데이터의 없는 클래스 이름 `[.membr]` | `Unknown constant` 오류 두 개. 첫째는 `Leanonia.Schema.Class.membr`, 둘째는 `Library.Class.membr` |
| 데이터의 없는 속성 이름 `has .nme` | 같은 형식으로 `Leanonia.Schema.Property.nme`와 `Library.Property.nme` |
| 다른 관점의 속성을 참조하는 규칙 | `Unknown constant` 오류 하나, `Plant.Quality.Property.severity` |
| 개체 범위에 문자열 `has .borrower "Alice"` | `Application type mismatch`, 기대 타입 `(Library.ontology.base.range Library.Property.borrower).El IRI` |

기대 문자열은 사례 자신의 열거형 이름을 포함하는 메시지(`Unknown constant` 뒤의 사례 열거형 이름)로 정한다. 마지막 사례는 AC-02의 세 사례에 포함되지 않으나 P1a를 확인하므로 M1-3a의 `#guard_msgs`로 둔다.

## 10. M1 작업 분할

라이브러리의 `#guard` 시험은 별도의 Lean 라이브러리 `LeanoniaTest`(폴더 `LeanoniaTest/`, 루트 모듈 `LeanoniaTest.lean`)에 둔다. 기본 빌드 대상에 포함하므로 `lake build`가 시험을 실행하고, leanonia를 의존성으로 추가한 사용자 프로젝트는 이 라이브러리를 빌드하지 않는다. 시험용 스키마는 이 라이브러리 안에 작성하므로 `Leanonia` 이름공간에 시험용 이름이 추가되지 않는다. G2(금지 구문)는 이 폴더를 검사하지 않으므로 작업 검증에서 별도로 확인한다. 예제 데이터를 사용하는 시험(스케치의 예제 부분)은 각 예제 모듈에 둔다.

| 작업 | 내용 | 끝 기준 |
|---|---|---|
| M1-3a | `Value`, `Rule`, `Schema`, `Ontology`, `Records`(4.1~4.5), 시험 라이브러리 `LeanoniaTest` | `lake build`, `#guard`, `#guard_msgs`(없는 이름, 다른 관점의 속성, 값의 타입) |
| M1-3b | `Dataset`, `View`, `Action`, `Query`(4.6~4.8, 4.9의 `Query`), `append_extends` 증명 | `lake build`, `#guard`(번호 부여, Misfit, 성립, 미정 채우기, 중복 기록, 허용 판정), `#print axioms` |
| M1-4 | `App`, `cli`의 `vocab`(`Leanonia/Cli.lean`) | `lake build`, 임시 예제 실행 확인 |
| M1-5 | AC-01·AC-02 하네스, 기대 어휘 3개, 컴파일 실패 사례 | AC-02 통과, AC-01 실패 보고 |
| M1-6 | 도서관 예제 | 빌드, `vocab` |
| M1-7 | 제조 설비 예제 | 빌드, `vocab` |
| M1-8 | 카페인 예제 | AC-01 통과 |
| M1-9 | RK3 판정, Q1 기준선 | decisions.tsv 기록 |
