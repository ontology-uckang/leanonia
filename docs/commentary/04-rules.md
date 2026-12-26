# 4. 규칙의 의미와 검사기의 건전성

이 장은 규칙의 의미를 Lean의 명제로 정의하는 방법과, 검사기의 결과가 그 의미와 일치한다는 증명을 설명한다. 부정, 쌍 비교, 문자열 시험, 경로, 목적어 대상, 중첩 형상과 활성 조건의 의미는 4.3절부터 4.7절까지 설명한다. 규칙을 선언하는 스키마는 2장(`02-schema.md`)에서, 규칙이 판정하는 자리 상태와 데이터셋은 3장(`03-data.md`)에서 설명한다.

## 4.1 생성자로 작성한 규칙

규칙은 대상, 경로, 시험, 조건, 메시지의 다섯 필드를 가진 구조체이며, 각 필드의 값은 열거형의 생성자로 작성한다. 다음은 `Rule.lean`의 시험, 대상, 조건, 규칙의 정의이다.

<!-- src: Leanonia/Rule.lean#rule -->
```lean
inductive Test (C P : Type) where
  | minCount (n : Nat)
  | maxCount (n : Nat)
  | each (t : ValueTest C P)
  | minCountOf (n : Nat) (t : ValueTest C P)
  | maxCountOf (n : Nat) (t : ValueTest C P)
  | stated
  | consistent
  | equals (p : P)
  | disjoint (p : P)
  | lessThan (p : P)
  | lessThanOrEquals (p : P)
  | not (t : Test C P)

end

inductive Target (C P : Type) where
  | classes (cs : List C)
  | subjectsOf (p : P)
  | objectsOf (p : P)

inductive Condition (C P : Type) where
  | always
  | is (c : C)
  | some (path : Path P) (t : ValueTest C P)
  | not (c : Condition C P)
  | and (a b : Condition C P)
  | or (a b : Condition C P)

structure Rule (C P : Type) where
  name : String
  target : Target C P
  path : Path P
  test : Test C P
  when : Condition C P := .always
  message : String := ""
```

규칙을 `Bool`을 반환하는 함수로 작성하지 않은 이유는 같은 규칙 값을 네 구성 요소가 사용하기 때문이다. `Semantics.lean`은 규칙의 의미를 명제로 정의하고, `Check.lean`의 `check`는 규칙을 계산으로 판정한다. `Submit.lean`의 `Rule.reads`는 규칙이 참조하는 속성과 클래스를 계산하고(5장), `Shacl.lean`은 규칙을 SHACL shape로 변환한다(9장). 함수로 작성한 규칙은 실행할 수 있으나, 참조하는 속성을 계산하거나 SHACL로 변환할 수 없다.

시험(`Test`)의 생성자는 SHACL Core의 제약에 대응한다. `minCount`와 `maxCount`는 `sh:minCount`와 `sh:maxCount`에, `minCountOf`와 `maxCountOf`는 `sh:qualifiedMinCount`와 `sh:qualifiedMaxCount`에 해당한다. `each`는 모든 채워진 값에 값 시험(`Rule.lean`의 `ValueTest`)을 적용한다. 값 시험의 생성자 `property path t`는 값 노드에서 경로 `path`로 도달하는 칸에 시험 `t`를 적용한다(4.7절). 따라서 `ValueTest`와 `Test`는 서로를 참조하며, 하나의 `mutual` 블록에서 정의한다. 인용의 `end`는 이 블록의 끝이다. `stated`와 `consistent`는 자리 상태에 대한 시험이며, 사용자가 작성하지 않고 `Schema.lean`의 `Schema.derivedRules`가 생성한다(2장). `equals`, `disjoint`, `lessThan`, `lessThanOrEquals`는 경로의 값과 속성 `p`의 값을 비교하며, 같은 이름의 SHACL 제약(`sh:equals` 등)에 해당한다(4.4절). `not t`는 시험 `t`의 부정이며 `sh:not`에 해당한다(4.3절).

`Target`, `Condition`, `Rule`은 스키마의 클래스 타입 `C`와 속성 타입 `P`를 매개변수로 가진다. 따라서 규칙은 자신이 속한 스키마의 어휘만 사용할 수 있으며, 다른 관점의 속성을 참조한 규칙은 빌드 오류가 된다.

대상(`Target`)은 규칙을 적용할 개체를 정한다. `.classes cs`는 `cs`의 클래스 또는 그 하위 클래스로 기록된 개체이며, SHACL의 `sh:targetClass`와 같은 의미이다. 정의식으로 분류된 소속은 대상에 포함하지 않으며, 그 이유는 7장(`07-classification.md`)에서 설명한다. `.subjectsOf p`는 속성 `p`의 칸(값, 표시, 미정 자리)을 하나 이상 가진 개체이며 `sh:targetSubjectsOf`에 해당한다. `.objectsOf p`는 속성 `p`의 채워진 값으로 기록된 개체이며 `sh:targetObjectsOf`에 해당한다(4.6절).

조건(`Condition`)은 규칙을 적용하는 추가 조건이며, 기본값 `.always`는 모든 대상에 적용함을 의미한다. 조건은 채워진 값만 확인하여 참과 거짓으로 판정한다. 예를 들어 `.some path t`는 경로로 도달하는 채워진 값이 시험 `t`를 통과할 때 성립하며, 미정 자리와 표시는 이 조건을 성립시키지 않는다. 값 시험에 중첩 형상이 있으면 조건의 판정은 미정 자리의 해석에 의존하며, 이 경우는 4.7절에서 설명한다. 6장의 대응 규칙도 같은 `Condition` 타입으로 활성 조건을 작성한다.

## 4.2 시험의 의미와 자리 상태

`Semantics.lean`의 `Test.Reads`는 시험 하나의 의미를 정의한다. 인수 `sure`는 미정 자리의 해석을 정하며, `Test.Holds`와 `Test.Settled`는 각각 `sure`가 `false`와 `true`인 판정이다(4.3절). 첫 인수 `F`는 `Frame` 구조체이며, 유형 판정 함수 `hasType`, IRI 함수 `iri`, 경로의 도달 관계 `reach`를 필드로 가진다. 시험 다음의 `Value NodeId` 인수는 규칙을 적용하는 대상 개체이며, `Graph.Holds`는 개체 `e`에 대하여 `.node e`를 전달한다. 인수 `V`는 개체에서 규칙의 경로로 도달하는 칸(`Cell`)의 집합이며, 칸 하나는 3장의 자리 상태(`Slot`) 하나이다.

<!-- src: Leanonia/Semantics.lean#test-holds -->
```lean
def Test.Reads {C P : Type} (F : Frame C P) (sure : Bool) :
    Test C P → Value NodeId → (Cell → Prop) → Prop
  | .stated, _, V => ∃ c, V c
  | .minCount n, _, V =>
    Count.AtLeast n (fun c => V c ∧ (if sure then Slot.hasValue c else Slot.promisesValue c) = true)
  | .maxCount n, _, V =>
    Count.AtMost n (fun c => V c ∧ (if sure then Slot.promisesValue c else Slot.hasValue c) = true)
  | .each t, _, V =>
    if sure then (∀ x, V (.filled x) → ValueTest.Reads F sure t x) ∧ ∀ v, ¬ V (.void v)
    else ∀ x, V (.filled x) → ValueTest.Reads F sure t x
  | .minCountOf n t, _, V => Count.AtLeast n fun c => V c ∧ match c with
    | .filled x => ValueTest.Reads F sure t x
    | .unknown _ => True
    | .absent => False
    | .void _ => sure = false
  | .maxCountOf n t, _, V => Count.AtMost n fun c => V c ∧ match c with
    | .filled x => ValueTest.Reads F (!sure) t x
    | .void _ => sure = true
    | _ => False
  | .consistent, _, V =>
    ¬ ((if sure then (∃ x, V (.filled x)) ∨ ∃ v, V (.void v) else ∃ x, V (.filled x)) ∧
      ∃ m, V m ∧ Slot.isMarker m = true)
  | .equals p, e, V =>
    (∀ x, V (.filled x) ↔ F.reach (.prop p) e (.filled x)) ∧
      (sure = true → ∀ v, ¬ V (.void v) ∧ ¬ F.reach (.prop p) e (.void v))
  | .disjoint p, e, V =>
    (∀ x, ¬ (V (.filled x) ∧ F.reach (.prop p) e (.filled x))) ∧
      (sure = true → ∀ v, ¬ V (.void v) ∧ ¬ F.reach (.prop p) e (.void v))
  | .lessThan p, e, V =>
    (∀ x y, V (.filled x) → F.reach (.prop p) e (.filled y) → before true x y = true) ∧
      (sure = true → ∀ v, ¬ V (.void v) ∧ ¬ F.reach (.prop p) e (.void v))
  | .lessThanOrEquals p, e, V =>
    (∀ x y, V (.filled x) → F.reach (.prop p) e (.filled y) → before false x y = true) ∧
      (sure = true → ∀ v, ¬ V (.void v) ∧ ¬ F.reach (.prop p) e (.void v))
  | .not t, e, V => ¬ Test.Reads F (!sure) t e V

end

def Test.Holds {C P : Type} (F : Frame C P) : Test C P → Value NodeId → (Cell → Prop) → Prop :=
  Test.Reads F false

def Test.Settled {C P : Type} (F : Frame C P) : Test C P → Value NodeId → (Cell → Prop) → Prop :=
  Test.Reads F true
```

`V`의 타입이 `Cell → Prop`인 이유는 경로의 의미를 귀납적 관계 `Graph.Reach`(`Semantics.lean`)로 정의하기 때문이다. `plus` 경로는 같은 단계를 반복하여 도달하는 모든 칸을 포함하며, 이 집합은 계산하지 않고 명제로 정의한다. 개수는 Mathlib을 사용하지 않으므로 `Semantics.lean`의 `Count.AtLeast`와 `Count.AtMost`로 정의한다. `AtLeast n P`는 `P`를 만족하는 서로 다른 칸 `n`개의 목록이 존재함을 의미한다. `AtMost n P`는 `P`를 만족하는 서로 다른 칸의 목록이 모두 `n`개 이하임을 의미한다.

자리 상태별 판정은 다음 원칙을 따른다. 알 수 없음은 존재하지만 성질을 모르는 값이다. 미정 자리는 사건이 채우기 전의 상태이며, 이후에 채워질 수도 있고 채워지지 않을 수도 있다. 검사기는 두 상태를 데이터에 유리하게 해석하여, 어떻게 확정되더라도 규칙이 성립하지 않는 경우에만 위반을 보고한다. 없음은 값이 없다는 확정된 기록이다. `Holds`에서 각 시험이 칸을 판정하는 기준을 `Slot`의 판정 함수로 나타내면 다음과 같다.

| 함수 | 채워짐 | 알 수 없음 | 없음 | 미정 | 사용하는 시험 |
|---|---|---|---|---|---|
| `promisesValue` | 참 | 참 | 거짓 | 참 | `minCount` |
| `hasValue` | 참 | 참 | 거짓 | 거짓 | `maxCount` |
| `mayMatch t` | `t`의 결과 | 참 | 거짓 | 참 | `minCountOf` |
| `passes t` | `t`의 결과 | 거짓 | 거짓 | 거짓 | `maxCountOf` |
| `isMarker` | 거짓 | 참 | 참 | 거짓 | `consistent` |

`Test.Reads`는 `minCountOf`와 `maxCountOf`의 기준을 함수 대신 칸 상태별 `match`로 작성하며, `Holds`에서 그 결과는 표의 `mayMatch t`, `passes t`와 같다. `Check.lean`의 `Test.judge`는 두 함수로 개수를 계산한다.

미정 자리는 최소 개수에 포함하고 최대 개수에서는 제외한다. 채워지면 값 하나가 되어 최소 개수에 기여하고, 채워지지 않으면 최대 개수에 영향을 미치지 않기 때문이다. 채움을 확정하는 단계에서는 5장의 국소 검사가 최대 개수를 다시 판정한다. 알 수 없음은 값이므로 두 개수에 모두 포함한다. 값 시험에서는 `each`와 `minCountOf`가 알 수 없음을 시험을 통과하는 값으로, `maxCountOf`가 통과하지 않는 값으로 해석한다.

이 정의에서 다음 판정이 성립한다. 필수 규칙(`minCount 1`)은 채워짐, 알 수 없음, 미정에서 성립하고, 없음과 칸이 없는 자리에서는 성립하지 않는다. 미정 자리는 위반이 아니며, `check`가 규칙과 별도로 미정 목록(`pending`)에 보고한다. 범위 규칙(`each (fits r)`)은 `.filled` 칸에만 적용되므로 채워진 값만 판정한다. 필수 규칙의 판정은 `LeanoniaTest/Check.lean`의 `verdicts` 시험이 확인한다(4.3절의 표).

원자 값 시험의 판정은 `Semantics.lean`의 `ValueTest.atom` 하나로 정의한다. `ValueTest.Reads F sure t x`는 원자 시험에서 `F`의 `hasType`과 `iri`로 계산한 `t.atom`의 결과가 참이라는 명제이다. `not`, `and`, `or`는 명제의 부정, 논리곱, 논리합이며, `not`은 `sure`를 교차한다. 원자 시험은 `sure`에 의존하지 않으므로, 원자 시험과 `not`, `and`, `or`로 구성한 값 시험은 `sure`의 두 값에서 같은 판정을 가진다. `property path t`는 값 노드 `x`에서 경로로 도달하는 칸의 집합 `F.reach path x`에 시험 `t`를 같은 `sure`로 적용한다. 따라서 `Test.Reads`와 `ValueTest.Reads`는 하나의 `mutual` 블록에서 정의한다. `ValueTest.Reads`는 인용 구간의 앞에 있으며, 인용의 `end`는 이 블록의 끝이다. `ValueTest.Holds F t x`는 `ValueTest.Reads F false t x`이다. 의미는 그래프에서 만든 `Graph.frame`을 사용하고, `Check.lean`의 `ValueTest.passes`는 색인의 유형 판정 함수로 같은 `ValueTest.atom`을 계산한다. `CheckSound.lean`의 `ValueTest.passes_iff`는 `ValueTest.passes`의 결과가 `Index.frame`에서의 `ValueTest.Reads`와 같음을 증명한다. `Test.judge_eq_none`은 `Test.judge`의 판정이 색인에서 만든 `Index.frame`에서의 `Test.Holds`와 같음을 증명한다. `Index.frame_build`는 그래프에서 만든 색인의 `Index.frame`이 `Graph.frame`과 같음을 증명한다. 따라서 수치 비교, 단위, 범위의 판정은 두 쪽에서 동일하고, 건전성 증명은 경로, 개수, 대상의 계산만 다룬다.

## 4.3 두 판정과 부정

`Test.Reads`의 인수 `sure`는 미정 자리의 해석을 정한다. `Test.Holds`(`sure = false`)는 미정 자리를 데이터에 유리한 값으로 채워질 수 있는 자리로 해석하며, 4.2절의 판정과 같다. `Test.Settled`(`sure = true`)는 미정 자리가 어떻게 채워지거나 채워지지 않아도 시험이 성립하는지를 판정한다. 예를 들어 `Settled`에서 `minCount`는 미정 자리를 세지 않고, `maxCount`는 미정 자리도 센다. `each`와 쌍 비교는 미정 자리가 없다는 조건을 추가로 요구한다. `minCountOf`는 `Settled`에서 미정 자리를 세지 않고, `maxCountOf`는 미정 자리도 센다.

`each`와 `minCountOf`는 채워진 값을 같은 `sure`의 `ValueTest.Reads`로 판정한다. `maxCountOf`는 시험을 통과한 값의 수에 상한을 두므로, 채워진 값을 반대 판정(`!sure`)으로 판정한다. 따라서 `maxCountOf`의 `Holds`는 확정적으로 통과하는 값만 세고, `Settled`는 통과할 수 있는 값을 모두 센다.

`Settled`가 성립하면 `Holds`도 성립한다(`Semantics.lean`의 `Test.reads_mono`). 따라서 시험의 판정은 다음 세 가지이다.

- 위반. `Holds`가 성립하지 않는다. 미정 자리가 어떻게 채워져도 시험이 성립하지 않는다.
- 만족. `Settled`가 성립한다.
- 미정. `Holds`는 성립하고 `Settled`는 성립하지 않는다. 미정 자리의 채움에 따라 결과가 달라진다.

`check`는 `Holds`가 성립하지 않는 경우만 위반으로 보고한다. `Check.lean`의 `Test.verdict`는 검사기의 계산으로 세 판정 가운데 하나를 반환한다.

부정 `not t`는 두 판정을 교차하여 정의한다. `Holds (not t)`는 `¬ Settled t`이고, `Settled (not t)`는 `¬ Holds t`이다(`Test.not_holds_iff`, `Test.not_settled_iff`). 따라서 `not t`의 위반은 `t`의 만족이고, `not t`의 만족은 `t`의 위반이며, `not t`의 미정은 `t`의 미정이다. 이중 부정은 원래 시험과 같은 판정을 가진다.

부정에서 미정이 미정으로 남는 이유는 미정 자리의 해석에 있다. `t`가 미정이면 미정 자리의 채움에 따라 `t`가 성립하는 경우와 성립하지 않는 경우가 모두 있다. 따라서 `not t`도 채움에 따라 성립하거나 성립하지 않으므로, 위반이나 만족으로 확정할 수 없다. `Holds (not t)`를 `¬ Holds t`로 정의하면 `t`가 미정인 자리에서 `not t`가 위반으로 보고된다. 이는 어떻게 확정되어도 규칙이 성립하지 않는 경우에만 위반을 보고한다는 4.2절의 원칙과 일치하지 않는다.

다음 표는 `LeanoniaTest/Check.lean`의 `verdicts` 시험이 확인하는 판정이다. 채워진 자리의 값은 5이다.

| 시험 | 채워짐 | 알 수 없음 | 없음 | 미정 | 칸 없음 |
|---|---|---|---|---|---|
| `minCount 1` | 만족 | 만족 | 위반 | 미정 | 위반 |
| `not (minCount 1)` | 위반 | 위반 | 만족 | 미정 | 만족 |
| `not (not (minCount 1))` | 만족 | 만족 | 위반 | 미정 | 위반 |
| `each (greaterThan 0)` | 만족 | 만족 | 만족 | 미정 | 만족 |
| `not (each (greaterThan 0))` | 위반 | 위반 | 위반 | 미정 | 위반 |

부정은 미정 자리의 해석만 교환하며, 알 수 없음과 없음의 해석은 교환하지 않는다. 예를 들어 `each`는 채워진 값만 시험하므로, 알 수 없음만 있는 자리에서 `each t`는 만족이고 `not (each t)`는 위반이다. 내보내기는 `not t`를 `t`의 `Settled` shape를 감싼 `sh:not`으로 표현한다(9장).

## 4.4 쌍 비교

쌍 비교는 대상 개체에서 규칙의 경로로 도달하는 값과 속성 `p`의 값을 비교한다. 비교는 채워진 값에만 적용하며, 알 수 없음과 없음 표시는 비교에서 제외한다.

- `equals p`는 두 쪽의 채워진 값의 집합이 같다는 시험이다.
- `disjoint p`는 두 쪽에 공통인 채워진 값이 없다는 시험이다.
- `lessThan p`는 경로의 모든 채워진 값이 `p`의 모든 채워진 값보다 작다는 시험이다. `lessThanOrEquals p`는 작거나 같다는 시험이다.

`Settled`는 두 쪽 모두 미정 자리가 없다는 조건을 추가한다. 따라서 한쪽에 미정 자리가 있으면, 채워진 값의 비교가 성립할 때 미정이고 성립하지 않을 때 위반이다.

값의 같음은 `oneOf`와 같은 구조적 같음이다. 정수 `1`과 소수 `1.0`은 다른 값이며, 날짜·시각은 3.5절의 정규화한 값으로 비교한다. 순서는 `Semantics.lean`의 `pairOrder?`가 정하며, 수(`integer`, `decimal`)와 수, 날짜와 날짜, 시간대 유무가 같은 날짜·시각 사이에만 있다. 문자열, 불, 개체, 수량, 종류가 다른 두 값은 순서가 없으므로 `lessThan p`와 `lessThanOrEquals p`를 만족하지 않는다. 예를 들어 값 5와 문자열 "9"의 `lessThan` 비교는 위반이다. 문자열과 IRI에 순서를 정하지 않은 이유는 두 가지이다. 값 시험의 순서와 다른 두 번째 순서가 생기며, SHACL 엔진마다 문자열의 순서가 다를 수 있다.

SHACL의 `sh:equals` 등은 표시 노드를 포함한 모든 값 노드를 비교한다. 따라서 한쪽에 채워진 값과 표시가 함께 있는 데이터는 SHACL 내보내기에서 거부한다(9.4절).

## 4.5 길이와 문자 집합 시험

값 시험 `minLength n`, `maxLength n`, `pattern allowed min max`는 값의 문자열을 검사한다. 리터럴은 렌더링이 기록하는 어휘 형식을, 개체는 IRI 문자열을 검사한다(`Semantics.lean`의 `stringTest`). 이는 SHACL의 `sh:minLength`, `sh:maxLength`, `sh:pattern`과 같은 범위이다. 길이는 문자(유니코드 코드 포인트)의 수이며, "가나다"의 길이는 3이다. 수량은 RDF에서 노드로 기록되므로 세 시험을 만족하지 않는다.

`pattern allowed min max`는 모든 문자가 `allowed`의 구간 가운데 하나에 속하고, 길이가 `min` 이상이며 `max`가 있으면 `max` 이하라는 시험이다. 구간은 `('A', 'Z')`와 같은 문자의 쌍이다. 임의의 정규식을 받지 않는 이유는 leanonia가 정규식 처리기를 구현하지 않기 때문이다. 구간 목록과 길이로 제한한 시험은 의미를 Lean의 정의로 작성할 수 있다. 내보내기는 구간 목록을 `sh:pattern`의 문자 클래스로 변환한다(9장).

## 4.6 경로와 목적어 대상

경로(`Rule.lean`의 `Path`)는 속성(`prop`), 역방향 속성(`inv`), 연결(`seq`), 선택(`alternative`), 1회 이상 반복(`plus`), 0회 이상 반복(`zeroOrMore`)의 여섯 생성자를 가진다. 경로의 의미는 `Semantics.lean`의 귀납적 관계 `Graph.Reach`이다.

<!-- src: Leanonia/Semantics.lean#reach -->
```lean
inductive Reach (g : Graph S) : Path S.Property → Value NodeId → Cell → Prop
  | prop {p : S.Property} {e : NodeId} {c : Cell} :
      c ∈ g.cells e p → Reach g (.prop p) (.node e) c
  | inv {p : S.Property} {v : Value NodeId} {x : NodeId} :
      Slot.filled v ∈ g.cells x p → Reach g (.inv p) v (.filled (.node x))
  | seq {a b : Path S.Property} {v w : Value NodeId} {c : Cell} :
      Reach g a v (.filled w) → Reach g b w c → Reach g (.seq a b) v c
  | seqEnd {a b : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g a v c → c.filled? = none → b.nullable = true → Reach g (.seq a b) v c
  | altLeft {a b : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g a v c → Reach g (.alternative a b) v c
  | altRight {a b : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g b v c → Reach g (.alternative a b) v c
  | plusOne {a : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g a v c → Reach g (.plus a) v c
  | plusMore {a : Path S.Property} {v w : Value NodeId} {c : Cell} :
      Reach g a v (.filled w) → Reach g (.plus a) w c → Reach g (.plus a) v c
  | starZero {a : Path S.Property} {v : Value NodeId} : Reach g (.zeroOrMore a) v (.filled v)
  | starMore {a : Path S.Property} {v : Value NodeId} {c : Cell} :
      Reach g (.plus a) v c → Reach g (.zeroOrMore a) v c
```

`Reach g p v c`는 값 `v`에서 경로 `p`로 칸 `c`에 도달한다는 명제이다. 연결(`seq`)과 반복(`plusMore`)은 중간 단계가 채워진 값(`.filled w`)일 때만 다음 단계로 진행하므로, 경로는 표시와 미정 자리에서 멈춘다. `alternative a b`(`sh:alternativePath`)는 두 경로 가운데 하나가 도달하는 칸에 도달한다. `zeroOrMore a`(`sh:zeroOrMorePath`)는 `plus a`가 도달하는 칸과 시작 값 자신(`starZero`)에 도달한다. 두 규칙은 SHACL의 경로 의미와 같다.

`seqEnd`는 0회로 통과할 수 있는 경로를 위한 규칙이다. `Path.nullable`은 경로가 0회로 통과할 수 있는지를 계산하며, `zeroOrMore`를 포함하지 않는 경로에서는 항상 `false`이다. `seq a b`에서 `a`가 표시나 미정 자리에 도달하고 `b`가 0회로 통과할 수 있으면, `seq a b`도 그 칸에 도달한다. RDF에서 표시는 노드이므로, SHACL의 경로 `ex:site / ex:within*`는 `ex:site`의 표시 노드를 값으로 가진다. `seqEnd`가 없으면 검사기는 이 표시를 경로의 값으로 판정하지 않으므로, 두 판정이 일치하지 않는다. `zeroOrMore`를 포함하지 않는 경로에서는 `starZero`와 `seqEnd`가 적용되지 않는다.

목적어 대상 `.objectsOf p`는 어떤 개체의 속성 `p`에 채워진 값으로 기록된 개체이다(`Semantics.lean`의 `Graph.Targets`). 리터럴, 수량, 표시, 미정 자리는 대상이 아니다. 규칙의 대상은 보고 행에 IRI로 기록되는 개체이며, 리터럴과 표시에는 기록할 개체의 IRI가 없기 때문이다. SHACL의 `sh:targetObjectsOf`는 리터럴과 표시 노드도 대상으로 하므로, 내보내기는 개체가 아닌 노드를 통과시키는 조건을 shape의 본문에 추가한다(9장).

## 4.7 중첩 형상과 활성 조건

값 시험 `property path t`는 값 노드를 대상 개체로 하여 시험 `t`를 적용한다. 값 노드에서 경로 `path`로 도달하는 칸이 `t`를 만족해야 하며, SHACL의 `sh:node`에 해당한다. 다음은 값 시험의 의미 `ValueTest.Reads`이다.

<!-- src: Leanonia/Semantics.lean#value-reads -->
```lean
def ValueTest.Reads {C P : Type} (F : Frame C P) (sure : Bool) :
    ValueTest C P → Value NodeId → Prop
  | .not t, x => ¬ ValueTest.Reads F (!sure) t x
  | .and a b, x => ValueTest.Reads F sure a x ∧ ValueTest.Reads F sure b x
  | .or a b, x => ValueTest.Reads F sure a x ∨ ValueTest.Reads F sure b x
  | .property path t, x => Test.Reads F sure t x (F.reach path x)
  | t, x => t.atom F.hasType F.iri x = true
```

`property path t`는 칸의 집합 `F.reach path x`에 `Test.Reads`를 같은 `sure`로 적용한다. 따라서 바깥 시험의 판정이 안쪽 시험에 그대로 전달된다. `not`만 `sure`를 교차하므로, 4.3절의 부정 규칙은 중첩의 깊이와 관계없이 동일하게 적용된다. `Test.Reads`의 `maxCountOf`는 4.3절과 같이 값 시험을 반대 판정으로 판정한다. 두 함수가 서로를 호출하므로, `Settled`이면 `Holds`라는 정리도 `ValueTest.reads_mono`와 `Test.reads_mono`의 상호 재귀로 증명한다.

`Rule.lean`의 `ValueTest.node`는 경로와 시험의 목록을 `and`로 연결한 보조 정의이다.

<!-- src: Leanonia/Rule.lean#value-node -->
```lean
def ValueTest.node {C P : Type} : List (Path P × Test C P) → ValueTest C P
  | [] => .not (.oneOf [])
  | [(path, test)] => .property path test
  | (path, test) :: rest => .and (.property path test) (ValueTest.node rest)
```

빈 목록은 `not (oneOf [])`이며 모든 값이 통과한다. SHACL에서는 `sh:property` 여러 개를 가진 노드 형상 하나에 해당한다. 목록을 인수로 가지는 생성자를 정의하지 않은 이유는 `ValueTest`가 중첩 귀납 타입이 되기 때문이다. 중첩 귀납 타입에서는 구조 재귀와 증명에 목록에 대한 보조 정리가 필요하다.

값 노드는 채워진 값이다. 표시와 미정 자리는 값 노드가 아니며, 바깥 시험이 4.2절의 기준으로 판정한다. 값 노드의 종류에 따라 경로가 도달하는 칸은 다음과 같다.

| 값 노드 | 정방향 단계 `prop p` | 역방향 단계 `inv p` |
|---|---|---|
| 개체 | 그 개체의 `p` 칸 | 그 개체를 `p`의 채워진 값으로 가진 개체 |
| 리터럴, 수량 | 도달하지 않는다 | 그 값을 `p`의 채워진 값으로 가진 개체 |

리터럴에서 정방향 단계가 도달하지 않는 이유는 `Graph.Reach`의 `prop` 규칙이 `.node e`에서만 출발하기 때문이다(4.6절). 따라서 문자열 값은 `property label (minCount 1)`을 만족하지 않는다. 렌더링에서 수량의 빈 노드는 `qudt:numericValue`와 `qudt:unit`만 가지며, 두 속성은 스키마의 속성으로 사용할 수 없다(9.4절). 따라서 SHACL에서도 수량의 값 노드에서 정방향 경로는 값에 도달하지 않는다.

다음 표는 `LeanoniaTest/Check.lean`의 `Nested` 시험이 확인하는 판정이다. 값 시험은 `property label (minCount 1)`이고, 규칙의 경로는 `part`이다.

| `part`의 칸 | `each` | `not (each)` | `minCountOf 1` | `maxCountOf 0` |
|---|---|---|---|---|
| 라벨이 있는 부품과 라벨이 없는 부품 | 위반 | 만족 | 만족 | 위반 |
| 알 수 없음 | 만족 | 위반 | 만족 | 만족 |
| 없음 | 만족 | 위반 | 위반 | 만족 |
| 미정 | 미정 | 미정 | 미정 | 미정 |
| 문자열 리터럴 | 위반 | 만족 | 위반 | 만족 |
| 수량 | 위반 | 만족 | 위반 | 만족 |
| 칸 없음 | 만족 | 위반 | 위반 | 만족 |
| 라벨이 알 수 없음인 부품 | 만족 | 위반 | 만족 | 위반 |
| 라벨이 미정인 부품 | 미정 | 미정 | 미정 | 미정 |
| 라벨이 있는 부품 | 만족 | 위반 | 만족 | 위반 |

라벨이 미정인 부품의 행은 값 노드 안의 미정 자리가 바깥 규칙의 미정으로 전달됨을 나타낸다. 이 부품은 `Holds`에서 `minCount 1`을 만족하고 `Settled`에서 만족하지 않으므로, 네 시험은 모두 미정이다. 라벨이 알 수 없음인 부품은 `minCount 1`을 확정적으로 만족한다. 따라서 이 부품은 `maxCountOf 0`의 `Holds`에서 세는 값이 되며, 시험은 위반이다.

활성 조건의 의미 `Graph.When`도 인수 `sure`를 가진다. 다음은 조건, 대상, 규칙의 의미이다.

<!-- src: Leanonia/Semantics.lean#when -->
```lean
def When (g : Graph S) (iri : NodeId → IRI) (sure : Bool) :
    Condition S.Class S.Property → NodeId → Prop
  | .always, _ => True
  | .is c, e => g.hasType e c = true
  | .some path t, e => ∃ x, g.Reach path (.node e) (.filled x) ∧ t.Reads (g.frame iri) sure x
  | .not c, e => ¬ g.When iri (!sure) c e
  | .and a b, e => g.When iri sure a e ∧ g.When iri sure b e
  | .or a b, e => g.When iri sure a e ∨ g.When iri sure b e

def Targets (g : Graph S) : Target S.Class S.Property → NodeId → Prop
  | .classes cs, e => ∃ c ∈ cs, g.hasType e c = true
  | .subjectsOf p, e => g.cells e p ≠ []
  | .objectsOf p, e => ∃ s, Slot.filled (.node e) ∈ g.cells s p

def Holds (g : Graph S) (iri : NodeId → IRI) (r : Rule S.Class S.Property) (e : NodeId) : Prop :=
  g.When iri true r.when e → r.test.Holds (g.frame iri) (.node e) (g.Reach r.path (.node e))
```

`some path t`는 값 시험을 조건의 `sure`로 판정하고, `not`은 `sure`를 교차한다. `Graph.Holds`는 "조건이 성립하지 않거나 시험이 성립한다"는 명제이다. 4.3절의 부정과 같이, 이 명제가 위반이 되려면 조건이 `Settled`에서 성립해야 한다. 따라서 `Graph.Holds`는 조건을 `sure = true`로 판정하며, 규칙은 조건이 확정적으로 성립하고 시험이 위반일 때만 위반이다. 값 시험이 원자 시험과 `not`, `and`, `or`로 구성되면 `sure`의 두 값은 같은 판정을 가진다. 따라서 중첩 형상이 없는 조건의 판정은 `sure`가 없는 정의의 판정과 같다.

`Nested` 시험에서 라벨이 미정인 부품을 가진 장치는 `some part (property label (minCount 1))`와 그 부정에서 모두 활성이 아니다. 첫 조건은 `Settled`에서 라벨을 요구하며, 미정 자리는 `Settled`의 `minCount 1`에서 세지 않는다. 부정은 첫 조건이 `Holds`에서 성립하지 않을 것을 요구하며, 미정 자리는 `Holds`의 `minCount 1`에서 센다. 따라서 두 조건의 규칙은 미정 자리가 채워질 때까지 이 장치의 위반을 보고하지 않는다.

조건을 `Holds`로 판정하는 정의는 사용하지 않았다. 이 정의에서 위의 장치는 첫 조건에서 활성이 되며, 규칙의 시험이 위반이면 위반이 보고된다. 미정 라벨이 없음으로 채워지면 조건이 성립하지 않으므로 이 위반은 사라진다. 이는 어떻게 확정되어도 규칙이 성립하지 않는 경우에만 위반을 보고한다는 4.2절의 원칙과 일치하지 않는다. 조건을 항상 `Settled`로 판정하고 `not`에서 교차하지 않는 정의도 같은 이유로 사용하지 않았다. 이 정의에서는 같은 장치가 부정의 조건에서 활성이 된다.

조건의 경로는 4.1절과 같이 채워진 값만 사용한다. 경로가 미정 자리에만 도달하는 개체에서 `some path t`는 두 판정에서 모두 성립하지 않으므로, `not (some path t)`는 활성이다. `Nested` 시험에서 `part` 자리가 미정인 장치가 이 경우이며, 이 처리는 중첩 형상이 없는 조건과 같다.

`Check.lean`의 `ValueTest.passes`와 `Test.passes`는 같은 구조의 상호 재귀 함수이다. `property path t`에서는 색인의 `follow`로 값 노드에서 경로를 추적한다. `CheckSound.lean`의 `ValueTest.passes_iff`와 `Test.passes_iff`는 두 함수의 결과가 `Index.frame`에서의 `Reads`와 같음을 상호 재귀로 증명한다. Lean의 `induction` 전술은 상호 귀납 타입에 적용할 수 없으므로, 두 정리는 첫 명시적 인수에 대한 구조 재귀로 작성한다. `property` 분기가 요구하는 칸 목록의 중복 없음은 `Check.Index.nodup_follow`가 제공한다.

값 노드의 위반은 바깥 규칙의 위반 하나로 보고한다. `each`의 상세는 중첩 시험을 만족하지 않은 값 노드를 나열하며, 값 노드 안의 칸은 보고하지 않는다. 문구는 `Report.lean`의 `ValueTest.show`와 `Test.show`가 작성하며, 두 함수도 상호 재귀이다. `LeanoniaTest/Report.lean`의 `Nested` 시험은 두 단계로 중첩한 규칙의 행을 확인한다. 이 행의 상세는 `value d:p_badsupplier fails (supplier has each value (label has at least 1 value))`이다. 보고의 단위를 바깥 규칙으로 정한 이유는 일치 정리(9장)가 규칙과 개체의 쌍에 대한 정리이기 때문이다. SHACL 엔진도 중첩 형상의 결과를 이름이 있는 바깥 형상의 결과로 보고한다.

미정 목록은 변경하지 않는다. 미정 목록은 규칙과 무관하게 현재 상태의 모든 미정 자리를 나열하므로(4.2절), 값 노드 안의 미정 자리도 이미 포함한다. 이 미정 자리는 그 자리를 가진 개체의 행으로 보고되며, 행에 바깥 규칙과 대상 개체는 기록되지 않는다.

5장의 `Rule.reads`는 중첩 형상의 경로와 시험이 읽는 속성과 클래스를 포함한다. 따라서 국소 검사는 값 노드의 자리를 변경한 단계에서도 바깥 규칙을 다시 판정한다.

## 4.8 데이터셋이 만족하는 조건

`Dataset.Satisfies`는 데이터셋이 온톨로지를 만족한다는 명제이며, 네 조건을 필드로 가진 구조체이다.

<!-- src: Leanonia/Semantics.lean#satisfies -->
```lean
structure Dataset.Satisfies {O : Ontology} (d : Dataset O) : Prop where
  rules : d.RulesHold
  voids : d.VoidsAlone
  events : d.EventsHold
  bindings : d.BindingsHold
```

- `rules`(`Dataset.RulesHold`). 모든 맥락의 모든 규칙(`Schema.allRules`)이 현재 상태(`d.view`)에서 성립한다. 규칙 하나는 대상인 모든 개체에서, 조건이 성립하면 경로로 도달하는 칸이 시험을 만족할 때 성립한다(`Graph.Satisfies`, `Graph.Holds`).
- `voids`(`Dataset.VoidsAlone`). 성립하는 개체의 저장된 자리 하나에 미정 자리와 채워진 값이 함께 기록되지 않는다. 미정 자리가 채워진 뒤의 현재 상태에서는 이 모순이 값 두 개로 나타나므로, 이 조건은 저장된 기록에서 판정한다.
- `events`(`Event.lean`의 `Dataset.EventsHold`). 사건의 확정과 취소, 미정 자리의 채움이 서로 모순되지 않는다(5장).
- `bindings`(`Dataset.BindingsHold`). 모든 대응 규칙이 성립한다(6장).

네 조건을 구조체의 필드로 구분한 이유는 증명이 필요한 부분에 필드 이름으로 접근하기 때문이다. 예를 들어 5장의 `localCheck_sound`는 `hs.bindings`로 대응 규칙 부분만 전달한다. 새 종류의 조건은 필드 하나로 추가하며, 필드 이름으로 접근하는 기존 증명은 변경되지 않는다.

## 4.9 건전성 정리

`Check.lean`의 `check`는 해시 테이블 색인(`Check.Index`)과 너비 우선 탐색으로 위반을 계산한다. 반면 `Dataset.Satisfies`는 계산하지 않는 명제이다. `check_sound`는 두 정의를 연결하며, 검사기가 위반을 보고하지 않으면 데이터셋이 의미를 만족함을 증명한다.

<!-- src: Leanonia/CheckSound.lean#check-sound -->
```lean
theorem check_sound {O : Ontology} (d : Dataset O) :
    (check d).violations = [] → d.Satisfies := by
  intro hv
  refine ⟨fun c r hr e ht => ?_, fun c e p v x hl hvoid hx => ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hn
    obtain ⟨detail, hm⟩ := (mem_check_violations d c r e).2 ⟨hr, ht, hn⟩
    rw [hv] at hm
    cases hm
  · obtain ⟨voids, values, hm⟩ := (mem_check_void d c e p).2
      ((Check.Index.mem_mixedSlots _ _ e p).2 ⟨hl, ⟨v, hvoid⟩, ⟨x, hx⟩⟩)
    rw [hv] at hm
    cases hm
  · apply (d.eventFindings_eq_nil_iff).mp
    match hf : d.eventFindings with
    | [] => rfl
    | f :: _ =>
      have hm := (mem_check_event d f).mpr (by simp [hf])
      rw [hv] at hm
      cases hm
  · apply (bindingFindings_eq_nil_iff d.view d.iri).mp
    simp only [check, List.append_eq_nil_iff] at hv
    exact hv.2
```

증명은 네 필드마다 한 경우이며, 각 경우는 귀류법을 사용한다. 필드가 성립하지 않는 위치(맥락, 규칙, 개체)가 있으면, 소속 보조정리가 그 위치의 위반이 `(check d).violations`에 있음을 보인다. 이는 위반 목록이 비어 있다는 가정과 모순이다. 규칙 부분의 소속 보조정리는 `mem_check_violations`이고, 미정 자리, 사건, 대응 규칙 부분은 각각 `mem_check_void`, `mem_check_event`, `bindingFindings_eq_nil_iff`이다.

정리가 짧은 이유는 계산과 의미의 대응을 `CheckSound.lean`의 보조정리가 세 층으로 증명하기 때문이다.

1. 색인의 조회는 목록의 거르기와 같다. 예를 들어 `Check.Index.hasType_build`는 색인의 유형 판정이 `Graph.hasType`과 같음을 보인다.
2. 경로의 계산은 경로의 의미와 같다. `Check.Index.mem_follow`는 색인이 계산한 칸의 목록과 `Graph.Reach`가 같은 칸을 포함함을 보인다. `plus` 경로는 방문 집합의 불변식과 연료의 충분성으로 증명한다.
3. 개수의 계산은 개수의 의미와 같다. `Check.le_length_filter_iff`는 중복 없는 목록에서 거른 목록의 길이가 `Count.AtLeast`와 동치임을 보인다.

세 층으로부터 `Check.judge_eq_none`이 성립한다. 규칙과 개체 한 쌍에서 `Check.judge`가 위반을 찾지 않는 것은 "개체가 대상이면 규칙이 성립한다"와 동치이다. 5장의 국소 검사는 같은 `Check.judge`를 사용하므로 이 보조정리를 다시 사용한다.

역방향의 `check_complete`도 증명되어 있다. 데이터셋이 의미를 만족하면 검사기는 위반을 보고하지 않는다. 두 정리에 의해 검사기는 위반을 누락하지 않고, 의미를 만족하는 데이터에서 위반을 보고하지 않는다. `check_settled`는 위반과 미정이 모두 없을 때 현재 상태에 미정 자리가 없음을 추가로 보인다. 이 경우의 결론은 미정 자리의 해석과 무관하다.

세 정리는 모든 온톨로지와 데이터셋에 대해 성립하며, 데이터의 형식에 대한 가정이 없다. 정리가 사용하는 `View.lean`의 `Dataset.view`는 확정된 사건의 효과를 목록 검색으로 계산하는 단순한 정의이다. 실행 코드는 `ViewFast.lean`의 색인을 사용하는 `Dataset.viewFast`를 실행한다. 두 정의가 같다는 `@[csimp]` 정리 `view_eq_viewFast`에 의해 컴파일러가 함수를 교체하므로, 정리의 함수와 실행되는 함수는 같다. 세 정리가 표준 공리만 사용하는지는 `#print axioms`로 확인한다.

가져오기의 진단(알 수 없는 어휘, 다른 관점의 어휘)은 데이터셋에 저장되지 않으므로 이 정리의 범위 밖이다. 다른 관점의 어휘는 6장에서, 가져오기의 오류는 8장(`08-import.md`)에서 설명한다.
