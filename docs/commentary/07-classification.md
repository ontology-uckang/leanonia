# 7. 정의식 분류

이 장은 정의식으로 개체를 클래스에 분류하는 의미를 설명한다. 서로를 참조하는 정의식에 최소 고정점을 사용하는 이유와, 분류된 소속을 규칙의 대상에서 제외하는 이유를 다룬다(명세 SC5-7, F18, AC-11, AC-09(2)).

## 7.1 정의식과 순환

정의식(`Definition`)은 클래스 하나와 클래스 식(`ClassExpr`) 하나로 구성되며, 스키마의 `defs` 필드에 기록한다(2장). 클래스 식의 생성자는 클래스 `cls`, 교집합 `and`, 존재 제한 `some path e`의 세 가지이다. 존재 제한은 경로 `path`로 도달한 값 가운데 식 `e`를 만족하는 값이 있다는 조건이다. 정의식은 충분조건이며, 개체가 식을 만족하면 정의된 클래스와 그 상위 클래스에 분류된다.

정의식은 서로를 참조할 수 있다. 제조 설비 예제(`examples/plant/Plant.lean`)에서 `watchedEquipment`는 `escalatedAnomaly`가 발생한 설비이고, `escalatedAnomaly`는 `watchedEquipment`에서 발생한 이상이다. 한 이상이 `escalatedAnomaly`로 기록되면 그 설비가 `watchedEquipment`로 분류되고, 같은 설비의 다른 이상도 `escalatedAnomaly`로 분류된다. 이러한 순환에서는 정의식을 정해진 순서로 한 번씩 적용하여 결과를 얻을 수 없다. 따라서 분류의 의미는 새 소속이 생기지 않을 때까지 정의식을 반복하여 적용한 결과, 즉 고정점으로 정의한다(명세 SC5-7).

## 7.2 분류의 정의

다음은 `Semantics.lean`의 `Graph` 이름공간에 있는 분류의 정의이다.

<!-- src: Leanonia/Semantics.lean#classified -->
```lean
def Matches (g : Graph S) (M : NodeId → S.Class → Prop) :
    ClassExpr S.Class S.Property → Value NodeId → Prop
  | .cls c, .node n => M n c
  | .cls _, .lit _ => False
  | .and a b, v => g.Matches M a v ∧ g.Matches M b v
  | .some path e, v => ∃ x, g.Reach path v (.filled x) ∧ g.Matches M e x

def Derives (g : Graph S) (M : NodeId → S.Class → Prop) (n : NodeId) (k : S.Class) : Prop :=
  g.hasType n k = true ∨
    (g.Entity n ∧ ∃ d ∈ S.defs, S.isSubclass d.cls k = true ∧ g.Matches M d.expr (.node n))

def Closed (g : Graph S) (M : NodeId → S.Class → Prop) : Prop :=
  ∀ n k, g.Derives M n k → M n k

def Classified (g : Graph S) (n : NodeId) (k : S.Class) : Prop :=
  ∀ M, g.Closed M → M n k
```

네 정의의 인수 `M : NodeId → S.Class → Prop`은 "개체 n이 클래스 k에 속한다"는 관계의 후보이다. 각 정의의 역할은 다음과 같다.

- `Matches M e v`는 소속을 `M`으로 판정할 때 값 `v`가 식 `e`를 만족한다는 명제이다. `cls c`는 `M`을 그대로 사용하므로, 정의식은 기록된 소속, 상위 클래스의 소속, 분류된 소속을 구분하지 않는다.
- `Derives M n k`는 `M`에서 한 단계로 얻는 소속이다. n이 k 또는 k의 하위 클래스로 기록되어 있거나(`hasType`), 클래스가 k 또는 k의 하위 클래스인 정의식을 개체 n이 만족하는 경우이다. 개체 조건 `g.Entity n`은 7.4절에서 설명한다.
- `Closed M`은 한 단계를 적용하여도 `M`에 없는 소속이 생기지 않는다는 조건이다.
- `Classified n k`는 닫힌 모든 관계가 (n, k)를 포함한다는 명제이다.

`Classified`는 닫힌 관계 전체의 교집합이다. 교집합도 닫혀 있으므로 `Classified`는 닫힌 관계 가운데 가장 작은 관계이며, 최소성은 정의에 이미 포함되어 있다. `ClassifySound.lean`의 `classified_fixpoint`는 `Classified`가 `Derives`의 고정점임을 증명하고, `classified_least`는 닫힌 모든 관계가 `Classified`를 포함함을 증명한다(m7 설계 3절, 5.2절).

분류의 의미는 실행하지 않는 명제(`Prop`)로 정의하였다. 독자는 분류기의 알고리즘을 읽지 않고 네 정의만으로 어떤 개체가 어떤 클래스에 속하는지 판정할 수 있다. 분류기가 이 의미와 같은 결과를 계산한다는 사실은 7.6절의 정리가 보장한다.

`Matches`는 노드와 리터럴을 모두 포함하는 값(`Value NodeId`)에서 정의된다. 리터럴에서 `cls`는 성립하지 않지만, 리터럴에서 출발하는 역방향 단계(`inv`)는 같은 리터럴을 값으로 가진 개체에 도달한다. 따라서 `some p (some q e)`와 `some (seq p q) e`는 모든 값에서 같은 결과를 가진다(`ClassifySound.lean`의 `matches_some_some`). 사용자는 중첩한 존재 제한과 경로의 나열 가운데 어느 형태를 사용하여도 같은 분류 결과를 얻는다.

존재 제한은 `Graph.Reach`가 채워진 값(`.filled`)에 도달한 경우에만 그 값에서 식을 판정한다. `Graph.Reach`는 4장에서 설명한 규칙의 경로 의미이며, 조건(`Graph.When`)도 같은 정의를 사용한다. 따라서 규칙, 조건, 정의식은 같은 경로에서 같은 값을 얻는다. 알 수 없음, 없음, 미정인 자리는 존재 제한을 만족하지 않으며, 경로도 그 자리에서 진행하지 않는다. 미정 자리는 확정된 사건이 현재 상태(`d.view`)에 값을 기록한 후에 분류에 사용된다(3장, 5장).

## 7.3 최소 고정점을 사용하는 이유

`Derives`는 `M`에 대해 단조이다. 클래스 식에 부정이 없으므로, `M`에 소속을 추가하여도 성립하던 식은 계속 성립한다(`ClassifySound.lean`의 `Matches.mono`). 단조인 연산은 최소 고정점을 가지며, 이 성질은 정의식 목록의 내용과 무관하게 성립한다. 따라서 `Schema.problems`는 정의식에 대한 문제를 보고하지 않는다. 순환하는 정의식과 성립하는 개체가 없는 정의식도 오류가 아니다.

최소 고정점과 최대 고정점은 서로만 지지하는 소속에서 차이가 나타난다. `evals/Statements.lean`의 `ClassifyLevel`은 이 차이를 시험하는 그래프이다. 클래스 `red`는 `item ⊓ ∃link.blue`, `blue`는 `item ⊓ ∃link.red`로 정의되며, 노드 0~6은 모두 `item`이고 노드 2만 `blue`로 기록되어 있다. 링크는 0→1, 1→2, 3→4, 4→3, 5→1, 5→2, 6→6이다.

- 노드 0은 순환을 통해서만 `blue`로 분류된다. 기록된 노드 2에서 노드 1이 `red`가 되고, 노드 1에서 노드 0이 `blue`가 된다.
- 노드 3과 4는 서로를 링크하지만 기록된 시작점이 없으므로 분류되지 않는다. 노드 3을 `red`, 노드 4를 `blue`로 두는 관계는 스스로를 지지하므로, 최대 고정점을 사용하면 두 노드가 분류된다.
- 노드 5는 노드 2로의 링크에 의해 `red`로, 노드 1로의 링크에 의해 `blue`로 분류된다. 독립된 두 정의식에 의한 다중 분류이다.
- 노드 6은 자기 자신만 링크하므로 분류되지 않는다.

최소 고정점의 모든 소속은 기록된 타입에서 시작하는 유한한 횟수의 정의식 적용으로 설명된다. 최대 고정점은 기록된 근거가 없는 순환 전체를 분류하므로, 사용자는 그 소속의 원인을 데이터에서 확인할 수 없다. 명세 SC5-7도 분류가 기록된 타입에서 시작하고 자기 순환만 있는 개체는 분류하지 않는다고 정하였다.

고정 문장 `ac09_classified_least`는 이 그래프에서 노드 0의 분류, 노드 3의 미분류, 노드 3을 포함하는 자기 지지 관계의 존재, 노드 5의 다중 분류를 확인한다. `classified_fixpoint`와 `classified_least`는 정의식을 무시하는 `Derives`에서도 성립하므로, 이 문장이 의미의 결과를 별도로 고정한다(m7 설계 5.3절).

## 7.4 분류하는 개체와 맥락

`Derives`의 정의식 경우는 `g.Entity n`을 요구한다. `Semantics.lean`의 `Graph.Entity`는 그 맥락의 현재 상태에 타입 행이나 칸을 가진 노드이며, `check`가 판정하는 개체와 같다(`ClassifySound.lean`의 `entity_iff_subject`). 이 조건이 없으면 다른 개체의 값으로만 나타나는 IRI도 분류될 수 있다. 예를 들어 `∃(inv onEquipment).anomaly`만으로 구성된 정의식은 타입과 칸이 없는 설비 IRI를 분류한다. 이 조건에 의해 같은 데이터에서 `classify`와 `check`가 세는 개체가 같다(m7 설계 3.3절).

분류는 맥락마다 별도로 수행한다. 정의식은 그 맥락의 `Schema` 값에 포함되며, 클래스와 속성의 타입이 그 스키마의 열거형이다. 따라서 정의식은 다른 맥락의 어휘를 표현할 수 없고, 자기 맥락의 현재 상태만 읽는다. 맥락 사이의 관계는 6장의 대응 규칙이 검사한다.

한 클래스에 정의식이 여러 개 있으면 각 정의식이 충분조건이며, 소속은 각 정의식이 만드는 소속의 합집합이다. 기록된 소속은 정의식을 만족하지 않아도 유지되며 위반이 아니다(`ClassifySound.lean`의 `Classified.recorded`). 정의식의 필요조건은 검사하지 않는다. 필요조건의 검사는 규칙의 역할이며, 명세 F18은 정의식과 규칙을 구분한다.

## 7.5 분류된 소속을 규칙의 대상에서 제외하는 이유

클래스 C를 대상으로 하는 규칙은 데이터에 C 또는 C의 하위 클래스로 기록된 개체에만 적용한다(명세 F18). 정의식으로 분류된 소속은 `classify`의 결과로만 보고한다.

분류기는 현재 상태에 소속을 기록하지 않는다. `Check.lean`의 `check`, `Dataset.Satisfies`(4장), 국소 검사(5장), 대응 규칙(6장)은 현재 상태만 읽으므로 분류된 소속을 사용할 수 없다. 따라서 F18은 별도의 검사 없이 구성에 의해 성립한다(m7 설계 3.6절). 이 범위를 선택한 이유는 두 가지다.

- 규칙의 대상이 SHACL의 `sh:targetClass`와 같은 의미를 가진다. SHACL Core에는 정의식에 의한 분류가 없으므로, 분류된 소속을 대상에 포함하면 내보낸 shape와 검사기가 서로 다른 개체를 판정한다. 9장의 일치 정리는 이 범위에서 성립한다.
- 국소 검사는 한 단계가 변경한 속성과 클래스를 읽는 규칙만 다시 판정한다(`Submit.lean`의 `Rule.reads`). 분류된 소속이 대상이 되면 정의식이 순환을 통해 읽는 속성과 클래스가 모두 그 규칙의 읽기 범위에 포함되어야 하며, 5장의 보존 정리의 증명도 이 범위를 포함하도록 변경해야 한다.

`LeanoniaTest/Check.lean`의 `Inspection`이 이 성질을 시험한다. 규칙 `faulty-inspected`는 정의된 클래스 `faulty`를 대상으로 하며 검사자(`inspector`)를 요구한다. `faulty`로 기록된 `part_1`만 위반으로 보고되며, 정의식으로만 분류된 부품은 검사자가 없어도 보고되지 않는다. 10장의 질의에서도 클래스 원자는 기록된 소속만 판정한다.

## 7.6 분류기와 정리

`Classify.lean`의 `Graph.classify`는 검사기의 색인(`Check.Index`)에서 최소 고정점을 계산한다. 한 단계는 경계(`frontier`)의 개체마다 새로 성립한 정의식의 클래스를 찾고, 그 결과를 한 번에 추가한다. 새 소속을 얻은 개체가 있으면, 다음 경계는 그 소속으로 판정이 변경될 수 있는 개체(`readers`)이다. 경계 단계가 소속을 추가하지 않으면 모든 개체에 대해 전체 단계를 한 번 수행하고, 전체 단계도 소속을 추가하지 않으면 종료한다.

경계 단계를 사용하는 이유는 깊은 순환이다. 매 단계 모든 개체를 다시 판정하면 계산 시간이 순환의 깊이의 제곱에 비례한다(m7 설계 4.2절).

분류기의 정확성은 경계의 선택에 의존하지 않는다. 추가한 소속은 모두 `Classified`이므로 결과는 건전하다. 마지막 전체 단계가 소속을 추가하지 않았으므로 계산한 관계는 닫혀 있고, 따라서 `Classified`를 포함한다. `readers`의 계산에 오류가 있으면 단계 수가 증가할 뿐 결과는 변경되지 않는다. `saturate`는 연료(2 × 개체 수 × 클래스 수 + 1)에 대한 구조적 재귀이며, 연료가 소진되지 않음을 증명하였다(`ClassifySound.lean`의 `saturate_spec`).

`ClassifySound.lean`의 `Graph.mem_instances`는 분류기가 클래스 k에 나열하는 개체가 정확히 `Classified`인 개체임을 증명한다. 고정 문장은 `evals/Statements.lean`의 `ac09_classify`, `ac09_classified_fixpoint`, `ac09_classified_least`이다(AC-09(2)). 수용 기준 AC-11은 `evals/cases/classify/`의 세 사례(순환 없는 정의식, 서로를 참조하는 정의식, 다중 분류)에서 클래스별 개체 목록을 확인한다.
