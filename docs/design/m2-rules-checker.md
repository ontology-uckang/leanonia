# M2 규칙과 검사기 설계

## 1. 범위

M2는 M1의 규칙 타입에 의미를 정의하고, 그 의미와 일치함을 증명한 검사기, 표와 JSON 보고서, 실행 파일의 `check` 명령을 만든다. 명세의 근거는 SC2(보고), SC3d와 E1a(자리 상태의 판정), F18(규칙의 대상), F20(단위), U7(수만 개체), AC-05, AC-09(1)이다.

코드 스케치는 `m2-sketch.lean`이다. M1 라이브러리(`import Leanonia`)와 예제 위에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m2-sketch.lean`으로 확인한다. 증명이 M2-3의 범위인 보조 정리 네 개는 스케치에서 `def <이름>Statement : Prop`로 문장만 정의하고, 그 문장에서 증명되는 정리는 이를 가정으로 받는다. M1 핵심 타입의 필드는 변경하지 않는다.

스케치는 모듈 순서로 작성하였다. 선언과 모듈의 대응은 다음과 같다.

- `Slot.hasValue`부터 `Dataset.Satisfies`까지: `Leanonia/Semantics.lean`
- `Util.group`부터 `check`까지: `Leanonia/Check.lean`
- `Check.judge_eq_noneStatement`부터 `check_settled`까지: `Leanonia/CheckSound.lean`
- `Util.plural`부터 `Report.json`까지: `Leanonia/Report.lean`
- `usage`부터 `cli2`까지: `Leanonia/Cli.lean`. `cli2`는 저장소에서 `cli`를 대체한다.
- `namespace Statements`: `evals/Statements.lean`에 추가할 문장
- 파일 끝의 `PlantBroken`, `Books`, `Slots`: 사용 예. `Slots`는 AC-05 사례의 형식을 보여준다.

## 2. arena 결과

후보 두 개를 서로 다른 설정으로 작성하였다(후보 1은 opus xhigh, 후보 2는 상위 모델 상속). 교차 심사(opus xhigh)는 6개 기준의 합계를 25:25로 평가하고 후보 2를 기준으로 추천하였다. 직접 비교한 결과도 같다.

| 기준 | 후보 1 | 후보 2 |
|---|---|---|
| 의미의 충실도 | 4 | 4 |
| 증명 가능성 | 4 | 4 |
| 보고와 명령 | 4 | 4 |
| 실행 경로(U7) | 5 | 4 |
| 공개 범위와 사용성 | 4 | 4 |
| M1 타입과 이후 마일스톤의 적합성 | 4 | 5 |

후보 2를 기준으로 선택한 이유는 세 가지다. 첫째, 미정 목록이 H-RDF 5.2의 열린 빈자리 질의와 SC2 초안의 미정 행과 같은 형태이다. 둘째, `check_sound`, `check_complete`, `check_settled`가 규칙과 개체 한 쌍의 보조 정리로부터 이미 증명되어 있다. 셋째, `Finding`이 규칙 값을 포함하므로 M5의 국소 검사와 M6의 대응 규칙 위반이 같은 구조에 생성자로 추가된다.

### 2.1 이식과 수정

| 항목 | 출처 | 내용 |
|---|---|---|
| 경로의 의미 | 후보 1 | 역방향 단계가 리터럴에서도 시작한다. SHACL의 `sh:inversePath`와 같으며, `seq (prop isbn) (inv isbn)`과 `maxCount 1`로 유일성 규칙을 작성할 수 있다 |
| 색인 | 후보 1 | 배열 대신 `Util.group`(해시 맵)을 사용한다. 원소 보조 정리 `mem_group`이 표준 공리만으로 증명되어 있고, 리터럴을 역방향 색인의 키로 사용한다 |
| 반복 범위 | 후보 1 | 맥락마다 그 그래프의 주어만 판정한다. 기준은 가장 큰 개체 번호까지 반복하여, 개체가 적은 관점 맥락에서도 전체 개체 수에 비례하였다 |
| 규칙 문구 | 후보 1 | `Rule.message`가 있으면 위반 내용을 `<message> (<근거>)`로 출력한다 |
| 그래프 수준 예시 | 후보 1 | 의미 확인 예시가 `Reach`, `Targets`, `Graph.Holds`를 거치므로, 이 정의를 약하게 하면 고정 문장이 컴파일되지 않는다 |
| `consistent` | 수정 | 기준은 표시가 자리의 유일한 칸이어야 한다고 정의하여 알 수 없는 값 두 개를 위반으로 판정하였다. M1 설계 4.2(D1 가정)대로 채워진 값과 알 수 없음·없음 표시의 공존만 위반으로 판정한다 |
| 정렬 위치 | 수정 | 보고서를 출력할 때 정렬한다. M3의 가져오기 진단 행이 정렬 전에 추가된다 |
| 현재 상태의 계산 | 수정 | 맥락마다 그래프를 한 번 읽는다. 기준의 빠른 현재 상태(`viewFast`와 `@[csimp]`)는 M5로 미룬다(8절) |

### 2.2 기각한 대안

- 규칙마다 세 값(성립, 위반, 미정)으로 판정하는 방식(후보 1). 빈자리 하나가 그 자리를 읽는 규칙마다 미정 행으로 반복되고, 어떤 규칙도 읽지 않는 빈자리는 보고되지 않는다.
- "빈자리를 어떤 값으로 채우면 성립한다"는 정의. 가능한 채움 값의 정의역을 정리에 포함해야 하며, 최댓값과 값 시험이 빈자리마다 미정이 된다.
- 빈자리를 값이 없는 것으로 판정하는 이치 의미. 빈자리를 가진 필수 자리가 위반이 되어 E1a와 일치하지 않는다.
- 의미 정의를 그대로 실행하는 검사기. `Graph.cells`와 `typesOf`가 목록 전체를 탐색하므로 개체와 규칙마다 호출하면 이차 시간이다(후보 1 측정: 8,000개체에서 1,058 ms).

## 3. 의미 (`Leanonia/Semantics.lean`)

### 3.1 원칙

위반은 알 수 없음 표시와 빈자리가 어떤 값이 되더라도 규칙이 성립하지 않을 때만 보고한다. 따라서 빈자리는 사건이 채울 값으로 해석하여 최솟값 조건에 포함하고, 최댓값 조건과 값 시험에서는 제외한다. 알 수 없음은 성질을 모르는 값으로 해석한다. 없음 표시는 값이 없다는 확정된 기록이다.

이 해석에서 `(check d).violations = []`는 "빈자리를 올 값으로 해석하면 모든 규칙이 성립한다"를 의미한다. 이 문장은 빈자리가 범위·단위·비교·최댓값 규칙의 위반을 해소하지 못하고 누락된 자리를 대신하지 못한다는 내용을 포함한다. 위반과 미정이 모두 없으면 빈자리가 없으므로 해석과 무관하게 모든 규칙이 성립한다(`check_settled`).

### 3.2 자리 상태별 판정

규칙의 경로가 도달하는 칸(`Cell := Slot NodeId (Value NodeId)`)의 집합 `V`에 대하여 `Test.Holds`를 정의한다. 개수는 서로 다른 칸의 수이다.

| 시험 | filled | unknown | absent | void |
|---|---|---|---|---|
| `stated` (`slot(p)`) | 포함 | 포함 | 포함 | 포함 |
| `minCount n` | 포함 | 포함 | 제외 | 포함 |
| `maxCount n` | 포함 | 포함 | 제외 | 제외 |
| `each t` | `t`로 판정 | 통과 | 통과 | 통과 |
| `minCountOf n t` | `t`를 통과하면 포함 | 포함 | 제외 | 포함 |
| `maxCountOf n t` | `t`를 통과하면 포함 | 제외 | 제외 | 제외 |
| `consistent` | 채워진 값과 unknown 또는 absent가 함께 있으면 위반 | | | |

E1a의 필수 규칙(`minCount 1`)에서 채워짐과 알 수 없음은 만족, 없음은 위반, 표시 없이 누락된 자리는 위반이다. 빈자리는 만족으로 판정하고 미정 목록에 보고한다. 범위 규칙(`each (fits r)`)은 채워진 값에만 적용된다. 범위에 맞지 않는 값(misfit)은 채워진 값으로 모든 값 시험을 거친다.

`n`개가 필요한 자리에 값 `k`개와 빈자리 `v`개가 있고 `k + v < n`이면 위반이다. M1 설계 4.2의 "개수가 부족하고 미정 자리가 있으면 판정은 미정이다"는 이 판정으로 대체한다. 빈자리가 모두 채워져도 개수가 부족하기 때문이다.

### 3.3 경로

`Graph.Reach g path v c`는 값 `v`에서 경로를 따라 칸 `c`에 도달함을 의미하는 귀납적 관계이다.

- `prop p`는 개체에서만 시작하며 `g.cells e p`의 칸 전체(표시 포함)에 도달한다.
- `inv p`는 어떤 값에서도 시작하며, 그 값을 `p`의 채워진 값으로 가진 개체에 도달한다.
- `seq`와 `plus`는 채워진 값(개체와 리터럴)을 통해서만 계속된다. 표시는 그 경로를 종료하므로 마지막 정방향 단계에서만 도달한다.

M1 설계 6절의 "경로는 채워진 개체 값만 따라가고 역방향 단계는 채워진 개체 값만 반환한다"는 이 정의로 대체한다. 역방향 단계의 리터럴 비교는 `Value`의 구조적 동등성이므로 `5.34`와 `5.340`은 다른 값이다.

### 3.4 대상과 조건

`.classes cs`의 대상은 그 맥락 그래프에 `cs`의 클래스 또는 하위 클래스로 기록된 개체이다(F18). 정의식의 분류 결과는 대상에 포함하지 않는다. `.subjectsOf p`의 대상은 `p`의 칸(값 또는 표시)이 하나 이상 있는 개체이다. 조건(`when`)은 채워진 값만 보는 이치 판정이다. 현재 상태(`d.view`)에 있는 개체만 판정하므로 종료된 관계와 취소된 사건이 시작한 개체는 검사하지 않는다.

### 3.5 값 시험

값 시험은 함수 하나(`ValueTest.test`)로 정의하고 의미와 검사기가 함께 사용한다. 두 쪽은 유형 판정 함수(`hasType`)만 다르다.

| 시험 | 판정 |
|---|---|
| `isA c` | 개체 값이 `c` 또는 하위 클래스로 기록되어 있다. 리터럴은 실패 |
| `fits r` | `r.decode`가 성공하고, 개체 범위는 유형을, 날짜는 `Date.valid`를 확인한다 |
| `unitIn us` | 값에 단위가 있고 목록에 포함된다. 단위가 없는 값은 실패하며 단위를 변환하지 않는다(F20) |
| `atLeast` 등 비교 | 수와 수, 날짜와 날짜만 비교한다. 단위가 없는 경계는 값의 수치와 비교하고, 단위가 있는 경계는 같은 단위의 값과만 비교한다. 비교할 수 없으면 실패 |
| `oneOf vs` | 항의 동일성(`sh:in`)이다. `5.34`와 `5.340`, 정수 `5`와 소수 `5.0`은 다르다 |

수치 비교는 교차 곱셈(`Decimal.cmp`)이므로 `5.34`와 `5.340`의 크기는 같다. `oneOf`만 기록한 자릿수를 구분하며, 이는 SHACL의 `sh:in`(항의 동일성)과 `sh:minInclusive`(값의 비교)의 차이와 같다. M1 `Graph.fits`의 본문은 `Range.fits`를 호출하도록 수정하여 사건의 채움 허용과 범위 규칙이 같은 판정(날짜 유효성 포함)을 사용한다.

misfit 값 하나는 그 값을 읽는 규칙마다 위반으로 보고된다. 카페인 예제의 `ex2:d_conc_x`(문자열 "2.3")는 `range`, `unit`, `concentration-nonnegative`, `concentration-unit`의 위반 4건이 된다. SHACL은 형태마다 독립적으로 판정하므로 AC-08의 pySHACL 대조와 일치하기 위한 결정이다.

### 3.6 미정 목록

미정 목록은 현재 상태에서 채워지지 않은 빈자리 전체이며 규칙과 독립적이다(H-RDF 5.2). 항목은 (맥락, 개체, 속성, 빈자리)이다. 같은 빈자리를 두 자리가 공유하면 자리마다 한 항목이다.

## 4. 검사기 (`Leanonia/Check.lean`)

### 4.1 색인

맥락마다 현재 그래프를 한 번 색인한다. 색인은 사실과 misfit의 행 `(주어, 속성, 칸)`을 주어 키와 채워진 값 키(역방향 단계용)에 각각 저장하고, 기록된 클래스를 상위 클래스까지 닫아 저장한다. 모든 색인은 `Util.group rows keys : Std.HashMap κ (List α)` 하나로 만든다. 보조 정리 `mem_group`(`a ∈ (group rows keys).getD k [] ↔ a ∈ rows ∧ k ∈ keys a`)이 모든 조회를 목록의 거르기와 연결한다.

`subjects`는 유형 행, 사실, misfit의 서로 다른 주어(처음 나타난 순서)이며 판정의 반복 범위이다. `plus`는 방문 집합(`Std.HashSet (Value NodeId)`)을 사용한 너비 우선 탐색이다. 연료는 `holders.size + subjects.length + 1`이며, 마지막 회차를 제외한 회차마다 새 값을 하나 이상 찾고 그 값이 역방향 색인의 키 또는 주어이므로 연료는 한계가 되지 않는다.

### 4.2 판정과 결과

```lean
def Check.judge (idx : Index S) (iri : NodeId → IRI) (r : Rule S.Class S.Property)
    (e : NodeId) : Option Detail
inductive Finding (O : Ontology) where
  | rule (context : Context O.Aspect)
      (rule : Rule (O.schemaOf context).Class (O.schemaOf context).Property)
      (entity : NodeId) (detail : Check.Detail)
structure Pending (O : Ontology) where
  context : Context O.Aspect
  entity : NodeId
  slot : (O.schemaOf context).Property
  void : NodeId
structure Check.Result (O : Ontology) where
  violations : List (Finding O)
  pending : List (Pending O)
  entities : Nat
def check (d : Dataset O) : Check.Result O
```

`Check.judge`는 규칙과 개체 한 쌍의 판정이며 `none`은 위반이 없음을 의미한다. M5의 국소 검사는 액션이 영향을 주는 쌍에 대해서만 이 함수를 호출한다. `Detail`은 관찰한 근거(`noValue`, `markedAbsent`, `tooFew`, `tooMany`, `failing`, `mixed`)만 가지며, 요구한 값은 문구를 만들 때 규칙에서 읽는다. 문자열은 보고서에서만 만든다.

`check`의 순서는 맥락의 선언 순서, 주어, 규칙의 선언 순서이다. 주어마다 한 번 판정하므로 같은 기록을 두 번 추가하여 유형 행이 중복되어도 결과는 한 번이다.

### 4.3 계산량

사실과 misfit의 수를 F, 유형 행을 T, 주어를 N, 맥락당 규칙을 R, 맥락을 C로 표기한다. 색인 생성은 맥락마다 O(T·K + F)이다(K는 클래스 수, 해시 연산은 평균 상수). `prop`과 `inv` 경로의 판정은 시작 개체의 행 수에 비례하므로, 한 단계 경로만 가진 스키마에서 검사 전체는 O(C·R·(N + F))이다. `seq`는 단계별 차수의 곱이고, `plus`는 대상마다 도달 집합에 비례하며 최악 O(N·(N + F))이다. 통합 스케치를 해석기로 측정하면 plant 형태의 데이터에서 개체 2,000개 242 ms, 16,000개 1,955 ms로 선형이었다.

## 5. 정리 (`Leanonia/CheckSound.lean`)

### 5.1 고정 문장

`evals/Statements.lean`에 다음 세 문장을 고정한다. AC-09(1), 그 역, 그리고 미정이 없을 때의 건전성이다.

```lean
theorem ac09_check_sound :
    ∀ (O : Ontology) (d : Dataset O), (check d).violations = [] → d.Satisfies :=
  fun _ d => check_sound d

theorem ac09_check_complete :
    ∀ (O : Ontology) (d : Dataset O), d.Satisfies → (check d).violations = [] :=
  fun _ d => check_complete d

theorem ac09_check_settled :
    ∀ (O : Ontology) (d : Dataset O), (check d).violations = [] → (check d).pending = [] →
      d.Satisfies ∧ ∀ (c : Context O.Aspect) (e : NodeId) (p : (O.schemaOf c).Property)
        (v : NodeId), Slot.void v ∉ (d.view.get c).cells e p :=
  fun _ d => check_settled d
```

세 번째 문장은 빈자리를 올 값으로 해석한 것이 판정에 영향을 주지 않는 경우를 고정한다. 미정이 없으면 현재 상태에 빈자리가 없으므로, 이 문장의 `d.Satisfies`는 빈자리의 해석과 무관하다.

`Dataset.Satisfies`는 모든 맥락의 모든 규칙(`allRules`)이 현재 상태에서 성립함을 의미한다. M6은 대응 규칙의 조건을 `Dataset.Satisfies`에 추가하며, 이때 고정 문장은 변경되지 않고 의미가 강해진다.

### 5.2 의미 확인 예시

`Dataset.Satisfies`를 약하게 변경하면 고정 문장의 의미가 약해지므로, 같은 파일에 E1a의 판정을 증명한 예시를 둔다. 예시는 두 수준이다.

- 시험 수준(`Test.Holds`): `minCount 1`은 filled, unknown, void에서 성립하고 absent와 빈 집합에서 성립하지 않는다. `each t`는 표시와 빈자리에서 성립하고 실패하는 값에서 성립하지 않는다. `maxCount 1`은 값 하나와 빈자리 하나에서 성립한다. 값과 absent, 값과 unknown은 `consistent`를 위반하고, unknown 두 개, unknown과 absent, absent와 빈자리, 값과 빈자리는 위반하지 않는다.
- 그래프 수준(`Graph.Satisfies`, `Targets`, `Reach`를 거침): 손으로 만든 작은 그래프에서 필수 규칙은 absent와 칸 없음에서 성립하지 않고 빈자리에서 성립한다. 범위 규칙은 misfit에서 성립하지 않고 absent에서 성립한다.

### 5.3 증명 계획

1. 색인 조회와 목록 거르기의 일치를 `mem_group`으로 증명한다. 대상은 `cellsAt`(`g.cells`), `holdersOf`(역방향 단계의 칸), `Index.hasType`(`Graph.hasType`)이다.
2. 경로: `Path`에 대한 구조적 귀납으로 `c ∈ idx.follow path v ↔ g.Reach path v c`를 증명한다. `plus`는 너비 우선 탐색의 불변식(방문 집합은 도달 집합에 포함되고, 정지하면 한 단계에 대해 닫혀 있다)과 연료의 충분성(비둘기집 논법, `List.Nodup.length_le_of_subset`)으로 증명한다.
3. 개수: 중복 없는 목록 `l`에서 `n ≤ (l.filter P).length ↔ Count.AtLeast n P`와 대응하는 `AtMost`를 증명한다.
4. 쌍 단위: `Check.judge_eq_none : judge idx iri r e = none ↔ (g.Targets r.target e → g.Holds iri r e)`와 `Check.Index.mem_subjects`(대상은 주어이다)를 증명한다.
5. 반복: `check`의 `flatMap`과 `filterMap`을 전개하여 `mem_check_violations`와 `mem_check_pending`을 증명한다. `check_sound`, `check_complete`, `check_settled`는 스케치에 증명되어 있다.

모든 정리는 표준 공리(propext, Classical.choice, Quot.sound)만 사용한다.

## 6. 보고서와 명령 (`Leanonia/Report.lean`, `Leanonia/Cli.lean`)

### 6.1 표

`lake exe plant check`의 출력 형식이다. 아래는 plant 예제에 잘못된 기록을 추가한 스케치의 실제 출력이다.

```text
checked: 8 entities in 4 contexts (default, maintenance, quality, safety)
violations: 7
  context  entity         rule                   detail
  default  ex:anomaly_90  unit(temperature)      value 92.5 DEG_F fails unit in (DEG_C)
  default  ex:anomaly_90  vibration-nonnegative  value -0.5 MilliM-PER-SEC fails >= 0
  default  ex:anomaly_91  slot(onEquipment)      slot missing without a marker
  default  ex:anomaly_92  range(onEquipment)     value ex:anomaly_85 fails range Equipment
  default  ex:press_2     consistent(label)      absent together with 7
  default  ex:press_2     range(label)           value 7 fails range string
  safety   ex:anomaly_90  severity-scale         value "extreme" fails in ("low", "medium", "high")
pending: 1
  context  entity         void           detail
  default  ex:anomaly_91  ex:reading_91  waiting for an event to fill vibration
```

행은 출력할 때 맥락의 선언 순서, 개체의 전체 IRI, 규칙의 선언 순서, 내용의 순서로 정렬한다. 미정 행은 맥락, 개체, 빈자리, 속성의 순서이다. 개체와 빈자리의 IRI는 `Ontology.prefixes`의 가장 긴 접두어로 축약한다. 열 제목은 행이 있을 때만 출력한다. M3은 첫 줄 앞에 `read:` 줄을 추가한다.

### 6.2 JSON

`check --json`은 같은 행을 다음 형식으로 출력한다. 아래는 6.1절과 같은 검사의 출력에서 위반 7건 중 1건만 표시한 발췌이다. 키의 순서는 고정이며 `Lean.Json`을 사용하지 않는다(`Lean.Json.mkObj`는 키 순서를 보존하지 않으며 예제 실행 파일이 `Lean` 패키지에 의존하게 된다).

```json
{
  "contexts": ["default", "maintenance", "quality", "safety"],
  "entities": 8,
  "violations": [
    {"context": "default", "entity": "http://example.org/plant/data#anomaly_90", "rule": "unit(temperature)", "detail": "value 92.5 DEG_F fails unit in (DEG_C)"}
  ],
  "pending": [
    {"context": "default", "entity": "http://example.org/plant/data#anomaly_91", "void": "http://example.org/plant/data#reading_91", "property": "http://example.org/plant#vibration"}
  ]
}
```

`entity`, `void`, `property`는 전체 IRI이고 `detail`은 사람이 읽는 문장이므로 표와 같은 축약을 사용한다.

### 6.3 내용 문구

| 근거 | 문구 예 |
|---|---|
| `noValue`, `prop` 경로 | `slot missing without a marker` |
| `noValue`, 그 밖의 경로 | `no value along ^OBI_0000299/OBI_0000293` |
| `markedAbsent` | `marked absent, at least 1 value required` |
| `tooFew` | `1 value, at least 2 required`, `0 values matching (type X) or (type Y), at least 1 required` |
| `tooMany` | `3 values, at most 2 allowed` |
| `failing` | `value -0.5 MilliM-PER-SEC fails >= 0` |
| `mixed` | `absent together with 7` |

규칙에 `message`가 있으면 `<message> (<위의 문구>)`로 출력한다.

### 6.4 명령과 종료 코드

| 인수 | 동작 | 종료 코드 |
|---|---|---|
| `vocab` | 어휘 목록(M1) | 0 |
| `check` | `app.data`를 검사하여 표를 출력 | 위반이 있으면 1, 미정만 있거나 없으면 0 |
| `check --json` | 같은 검사를 JSON으로 출력 | 위와 같다 |
| 그 밖의 인수 | 표준 오류에 `usage: <exe> vocab \| <exe> check [--json]` | 2 |
| 온톨로지 문제(`O.problems`) | 인수와 무관하게 문제 목록을 표준 오류에 출력 | 2 |

종료 코드 2는 보고서를 만들기 전에 결정한다. M3은 `check <files>`를 추가하며, 파일을 읽을 수 없거나 구문 오류가 있으면 보고서 전에 2를 반환하고, 가져오기 진단은 보고서의 행으로 추가한다. `LeanoniaTest/Cli.lean`의 사용법 기대 문자열은 M2-3에서 변경한다.

## 7. AC-05 사례의 형식

M2에는 파일 가져오기가 없으므로 사례 하나는 Lean 파일 하나이다. 파일은 작은 스키마와 기록을 정의하고 `def main (args : List String) : IO UInt32 := Leanonia.cli ontology { data := records } args`를 가진다. 하네스는 `lake env lean --run <사례>/Case.lean check --json`을 실행하며, `lean --run`은 `main`의 종료 코드를 반환한다(측정). 기대 결과는 사례 설계와 E1a에서 작성하고 leanonia의 출력을 복사하지 않는다. 비교 단위는 위반의 (context, entity, rule) 목록, 미정의 (context, entity, void, property) 목록, 종료 코드이다. 스케치의 `Slots` 사례가 한 예이다(개체마다 자리 상태 하나, 필수 규칙과 파생 규칙).

## 8. 성능

- `Dataset.append`의 `Interner.add`는 배열에 원소를 추가한 뒤 같은 배열의 크기를 읽으므로, 추가할 때마다 배열이 복사될 수 있다. 두 후보가 `Records.build`의 시간이 데이터가 2배일 때 약 4배로 증가함을 측정하였다. M2-2에서 크기를 먼저 읽도록 수정하고 수정 전후를 측정한다.
- M1의 `Dataset.view`는 사건이 없으면 선형이고, 사건이 있으면 개체마다 사건 목록 전체를 탐색한다(후보 2 측정: 사건 1,000개와 빈자리 1,000개에서 약 80초). 빠른 현재 상태 계산(`viewFast`와 `@[csimp]` 등식)은 사건을 다루는 M5에서 추가한다. 건전성 증명은 `d.view`의 정의만 다루므로 이 추가와 독립적이다.
- `Quantity`, `Literal`, `Value`, `Slot`의 derive 목록에 `Hashable`을 추가한다(역방향 색인과 중복 제거). `Decimal`, `Date`, `IRI`, `NodeId`는 이미 `Hashable`이다.

## 9. 작업 분할

| 작업 | 내용 | 끝 기준 |
|---|---|---|
| M2-1 | AC-05 사례와 기대 결과, `evals/Statements.lean`의 고정 문장과 의미 확인 예시, 하네스의 ac-05·ac-09 검사 | 하네스가 구현 전 실패를 보고 |
| M2-2 | `Semantics.lean`, `Check.lean`, `Hashable` 추가, `Graph.fits`의 수정, `Interner.add`의 수정, 검사 결과의 `#guard` | `lake build`, 시험 |
| M2-3 | `CheckSound.lean`의 보조 정리와 정리 | G3, 표준 공리 |
| M2-4 | `Report.lean`, `cli`의 `check` 명령, `LeanoniaTest/Cli.lean`의 갱신 | AC-05, 예제 실행 파일의 표와 JSON, 종료 코드 |

M2-3과 M2-4는 수정하는 파일이 겹치지 않으므로 worktree에서 병렬로 진행한다. M2-3만 `Leanonia.lean`에 가져오기를 추가하고, `Report.lean`은 `Cli.lean`이 가져온다. 증명이 한 번의 위임으로 완료되지 않으면 색인과 경로의 보조 정리(5.3절 1~2)와 나머지(3~5)로 분할한다.

## 10. 이후 마일스톤에 미룬 결정

- M3. 가져오기 진단 중 위반에 해당하는 것은 `Row`로 변환하여 출력 전에 추가한다. 알 수 없는 어휘(SC5-1)는 기본값에서 위반이 아니므로 별도의 절로 출력하고, 설정으로 위반 처리하면 행으로 추가한다. `oneOf`와 역방향 단계의 항 동일성은 가져오기가 리터럴의 어휘 형식을 보존하는 것을 전제로 한다. M3 설계 11절에서 이 전제는 decimal의 소수 자릿수에만 성립함을 확인하였으며, 비정규 어휘 형식은 M8에서 처리한다.
- M5. 값과 빈자리의 공존(SC5-2), 한 빈자리를 둘 이상의 확정된 사건이 채우는 경우(SC5-3), 받을 수 없는 값으로 채우는 경우(SC5-4)를 `Finding`의 생성자로 추가한다. `viewFast`와 `@[csimp]` 등식을 추가한다. `when`은 현재 값의 이치 판정이므로 채움이 규칙의 적용 여부를 바꿀 수 있다. 보존 정리의 제출 조건은 채워지는 자리를 읽는 값 시험, 최댓값, `when` 규칙을 포함해야 한다.
- M6. 대응 규칙 위반은 `Finding`의 생성자로 추가하고 보고서에서 맥락 `-`로 출력하며 모든 맥락 뒤에 정렬한다.
- M8. 표시와 빈자리는 RDF에서 노드이므로, SHACL로 내보낼 때 표시를 값에서 제외하는 한정 형태를 사용한다. 여러 자리가 공유하는 표시 노드가 경로를 통해 연결되지 않도록 표시마다 새 노드로 내보내거나 일치 정리에 가정을 추가한다. 단위가 없는 값이 `range(p)`와 `unit(p)`를 함께 위반하는 것은 SHACL의 형태별 판정과 같다.
