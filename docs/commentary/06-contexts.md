# 6. 맥락과 대응 규칙

이 장은 관점마다 별도의 스키마를 두는 이유와, 대응 규칙의 활성 여부를 저장하지 않고 기본 맥락의 사실에서 계산하는 이유를 설명한다. 예시는 제조 설비 예제(`examples/plant/Plant.lean`)를 사용한다.

## 6.1 기본 맥락과 관점 맥락

같은 설비 이상을 정비 부서는 고장(Failure)으로, 품질 부서는 결함 원인(DefectCause)으로, 안전 부서는 위험(Hazard)으로 기록한다. leanonia는 관측 사실을 기본 맥락에, 관점별 해석을 관점 맥락에 분리하여 기록한다. RDF에서 기본 맥락은 기본 그래프이고, 관점 맥락은 관점마다 하나의 이름 있는 그래프이다.

<!-- src: Leanonia/Ontology.lean#ontology -->
```lean
structure Ontology where
  name : String
  base : Schema
  Aspect : Type
  [aspectEq : DecidableEq Aspect]
  aspects : List Aspect
  aspects_complete : ∀ a : Aspect, a ∈ aspects := by intro a; cases a <;> decide
  schema : Aspect → Schema
  graphIri : Aspect → IRI
  bindings : List (Binding base Aspect schema) := []
  prefixes : List (String × String) := []
```

`Ontology`는 기본 스키마 `base`와 관점별 스키마 `schema : Aspect → Schema`를 가진다. 관점의 종류 `Aspect`는 사용자가 열거형으로 선언하며, `graphIri`는 각 관점 맥락의 그래프 IRI이다. `aspects`와 `aspects_complete`는 2장(`02-schema.md`)의 `classes`와 `classes_complete`와 같은 역할을 한다. 검사기는 `Ontology.contexts`(기본 맥락과 `aspects`의 관점 맥락)를 순회하므로, 목록에서 누락된 관점은 검사되지 않는다. `aspects_complete`의 기본 증명은 이러한 누락을 빌드 오류로 보고한다.

관점마다 별도의 `Schema` 값을 두는 이유는 관점 맥락의 데이터 타입이 그 관점의 스키마에 의존하게 하기 위해서이다. 3장(`03-data.md`)의 `Graphs`에서 관점 `a`의 그래프는 `Graph (O.schema a)` 타입이다. 따라서 관점 맥락의 기록과 규칙은 그 관점의 클래스와 속성만 사용할 수 있으며, Lean으로 작성한 데이터에서 다른 관점의 어휘는 타입 오류가 된다. 새 관점은 `Aspect`의 생성자와 그 관점의 스키마로 추가하며, 기존 관점의 스키마는 수정하지 않는다.

기록의 타입이 맥락의 스키마에 의존하므로, 가져온 RDF 데이터에서 다른 맥락의 어휘를 사용한 트리플은 데이터셋에 저장할 수 없다. 가져오기는 이러한 트리플을 저장하지 않고, 보고서는 트리플을 발견한 맥락의 `vocabulary` 위반 행으로 보고한다. 이 행은 가져오기의 진단이며 `Dataset.Satisfies`의 조건이 아니므로, 4장의 `check_sound`는 이 행에 대해 진술하지 않는다. 검사 명령의 종료 코드는 이 행도 포함하여 결정한다.

관점이 없는 온톨로지는 `Ontology.lean`의 `Ontology.single`로 작성한다. 도서관 예제와 카페인 HPLC 예제가 이 형태이다.

## 6.2 대응 규칙의 선언

관점 사이의 관계는 대응 규칙으로 선언한다. 대응 규칙은 조건이 성립하는 기본 맥락의 개체가 한 관점의 클래스와 다른 관점의 클래스에 함께 속하거나 함께 속하지 않아야 함을 의미한다.

<!-- src: Leanonia/Ontology.lean#binding -->
```lean
structure Binding (B : Schema) (A : Type) (schema : A → Schema) where
  left : A
  leftClass : (schema left).Class
  right : A
  rightClass : (schema right).Class
  when : Condition B.Class B.Property := .always
```

`leftClass`의 타입 `(schema left).Class`는 앞의 필드 `left`에 의존한다. 따라서 대응 규칙의 클래스는 지정한 관점의 스키마에 속해야 하며, 다른 관점의 클래스를 지정하면 타입 오류가 된다. 조건 `when`의 타입은 기본 스키마 `B`의 `Condition`이며, 4장의 규칙이 사용하는 것과 같은 타입이다. 따라서 활성 조건은 기본 맥락의 관측 사실만 참조한다.

대응 규칙은 데이터 그래프에 저장하지 않고 `Ontology.bindings`에 Lean 코드로 선언한다. 따라서 대응 규칙의 관점과 클래스는 빌드 단계에서 확인되며, 가져온 데이터는 대응 규칙을 변경할 수 없다.

제조 설비 예제의 `ontology`는 대응 규칙 두 개를 선언한다. 정비의 Failure와 품질의 DefectCause는 항상 대응하고, 품질의 DefectCause와 안전의 Hazard는 온도가 80.0 ℃ 이상일 때 대응한다. 보고서는 대응 규칙을 `Ontology.lean`의 `Binding.name`이 만든 이름 `binding(DefectCause ~ Hazard)`로 표시한다.

## 6.3 활성 여부의 계산

`Semantics.lean`의 `Graphs.Active`와 `Graphs.Binds`가 대응 규칙의 의미를 정의한다.

<!-- src: Leanonia/Semantics.lean#binds -->
```lean
def Active (gs : Graphs O) (iri : NodeId → IRI) (b : Bind O) (e : NodeId) : Prop :=
  (∃ c, gs.base.hasType e c = true) ∧ gs.base.When iri true b.when e

def Binds (gs : Graphs O) (iri : NodeId → IRI) (b : Bind O) (e : NodeId) : Prop :=
  gs.Active iri b e →
    (gs.aspects b.left).hasType e b.leftClass = (gs.aspects b.right).hasType e b.rightClass
```

`Graphs.Active`는 개체가 기본 맥락에 클래스를 하나 이상 가지고, 활성 조건이 기본 맥락에서 성립함을 의미한다. `Graphs.Binds`는 활성인 개체의 두 관점에서의 소속이 같음을 의미한다. 소속은 `Bool` 두 개의 등식이므로 대응 규칙은 대칭이며, 왼쪽 클래스에만 속한 개체와 오른쪽 클래스에만 속한 개체가 모두 위반이다. 소속은 `Graph.hasType`으로 판정하므로 하위 클래스를 포함한다.

`Active`가 `Graph.When`에 전달하는 `true`는 판정 인수 `sure`의 값이다. `sure`는 4장의 `Test.Reads`와 같은 인수이며, `Graph.When`은 `some`의 값 시험에 `sure`를 전달하고 `not`에서 `sure`를 교차한다. 대응 규칙은 "활성이 아니거나 두 소속이 같다"는 명제이며, 4.3절의 부정 규칙에 따라 활성 조건에는 `Settled`가 적용된다. 따라서 대응 규칙은 활성 조건이 확정적으로 성립하고 두 소속이 다를 때만 위반이며, 조건의 판정이 미정이면 활성이 아니다. 4장의 규칙(`Graph.Holds`)과 검사기의 `Check.bindingFailures`도 조건을 `sure = true`로 판정한다. 값 시험이 원자 시험과 `not`, `and`, `or`로 구성되면 `sure`의 두 값은 같은 판정을 가진다.

활성 여부는 저장하지 않고 현재 기본 맥락의 사실에서 계산한다. `Active`의 정의는 기본 그래프 `gs.base`와 IRI 함수 `iri`만 사용한다. 이렇게 정의한 이유는 두 가지이다. 첫째, 활성 여부를 사실로 저장하면 온도가 변경될 때 저장한 활성 여부를 삭제하거나 수정해야 한다. 이는 기록을 삭제하지 않고 추가하는 원칙과 일치하지 않는다. 둘째, 확정된 사건이 기본 맥락의 사실을 변경하면 활성 여부도 함께 변경되며, 국소 검사가 그 단계에서 대응 규칙을 판정한다(5장, `05-events.md`).

`Active`가 기본 그래프와 IRI 함수만 사용하므로, 현재 기본 그래프와 IRI 이름이 같은 두 데이터셋은 모든 대응 규칙과 개체에서 활성 여부가 같다. 이 성질은 `Dataset.Active`의 정의를 전개하면 성립한다. 반면 대응 규칙의 만족 여부는 두 관점의 소속에 의존하므로, 기본 맥락만으로 결정되지 않는다.

기본 맥락의 온도 자리에 따른 `binding(DefectCause ~ Hazard)`의 판정은 다음과 같다.

| 기본 맥락의 온도 | 활성 여부 | 보고 |
|---|---|---|
| 80.0 ℃ 이상의 채워진 값 | 활성 | 두 소속이 다르면 대응 규칙 위반 |
| 80.0 ℃ 미만의 채워진 값 | 비활성 | 없음 |
| 다른 단위의 채워진 값 | 비활성 | `unit(temperature)` 위반 |
| 미정 자리 | 비활성 | 미정 행 |
| 알 수 없음, 없음 | 비활성 | 없음 |

조건은 4장과 같이 채워진 값만 확인한다. 단위가 다른 값은 변환하지 않으므로 조건을 만족하지 않으며, 단위 규칙의 위반으로 보고된다. 미정 자리에서 대응 규칙은 미정이 되지 않는다. 미정 자리는 이미 미정 행으로 보고되며, 채움을 확정할 때 국소 검사가 대응 규칙을 판정하기 때문이다. 5장의 `ev_77`이 이 경우이다.

## 6.4 판정 대상과 보고

판정 대상은 기본 맥락의 현재 상태에 클래스가 있는 개체이다. 관점 그래프에만 기록된 개체는 활성 조건이 참조할 기본 맥락의 사실이 없으므로, 어떤 대응 규칙도 판정하지 않는다.

두 관점의 해석이 다른 것은 활성인 대응 규칙이 있을 때만 위반이다. 이 성질은 구성에 의해 성립한다. 두 관점 그래프를 함께 참조하는 위반은 `Check.lean`의 `Finding.binding`뿐이다. `CheckSound.lean`의 `mem_check_binding`은 이 위반이 `O.bindings`의 대응 규칙에서 `Binds`가 성립하지 않는 경우와 동치임을 보인다. `Binds`가 성립하지 않으면 대응 규칙은 활성이다.

대응 규칙의 위반 행은 맥락 `-`로 보고한다. 대응 규칙은 두 관점 맥락을 함께 참조하므로 한 맥락에 속하지 않기 때문이다. 내용은 개체가 속한 클래스, 속하지 않은 클래스, 활성 조건의 순서이다. 따라서 사용자는 대응 규칙의 Lean 정의를 확인하지 않고도 수정할 해석을 판단할 수 있다. 예를 들어 5장의 `ev_77`을 거부한 행의 내용은 `Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)`이다.

온도 79.9 ℃, 80.0 ℃, 85.0 ℃의 설비 사건을 품질 해석이 있는 경우와 없는 경우로 검사하면, 대응 규칙의 위반은 80.0 ℃ 이상이고 품질 해석이 없는 사건에서만 보고된다.
