# M7 정의식 분류 설계

## 1. 범위

M7은 스키마의 정의식(`Schema.defs`)으로 개체를 클래스에 분류하는 기능을 추가한다. 구성은 다음과 같다.

- 의미. 분류는 기록된 타입에서 시작하는 정의식의 최소 고정점이다(SC5-7). 맥락마다 view 그래프에서 `Graph.Classified`로 정의하며, 서로를 참조하는 정의식도 허용한다.
- 분류기. `Graph.classify`는 검사기의 색인(`Check.Index`)에서 경계 단계와 마지막 전체 단계로 고정점을 계산한다. `classify d`는 맥락마다 정의된 클래스의 소속 행을 만든다.
- 정리. 분류기가 계산한 클래스별 개체 목록이 `Graph.Classified`와 같고, `Graph.Classified`가 최소 고정점이며, 두 문장이 공허하지 않음을 증명한다(AC-09의 2부).
- 보고서와 실행 파일. 새 명령 `classify`가 소속을 표와 JSON으로 출력한다. `check`의 출력, 규칙의 대상, `Dataset.Satisfies`, 대응 규칙, 국소 검사는 변경하지 않는다(F18).
- 예제와 하네스. 제조 설비의 기본 맥락에 정의된 클래스 세 개를 추가한다. AC-11의 사례 세 개와 AC-10의 사례 07을 추가한다.

명세의 근거는 F2-2, SC5-7, F18, F2-10, D1, D9, U7, T9, T11, F15, W5이다. 수용 기준은 AC-11, AC-09의 2부(분류의 정확성), AC-10 사례 07, 관문 G3이다. D1의 `Definition`과 `ClassExpr`(생성자 `cls`, `and`, `some`)는 변경하지 않는다.

코드 스케치는 `m7-sketch.lean`이다. M6 종료 시점의 저장소(커밋 `ae35dad`)에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m7-sketch.lean`으로 확인한다. 스케치에는 `sorry`, 경고, 주석이 없다. 출력은 `#print axioms` 10줄뿐이며, 모든 정리가 표준 공리(propext, Classical.choice, Quot.sound) 이내이다. 사용 예의 출력은 `#guard`와 `expect`(출력이 다르면 오류를 발생시키는 `IO` 함수)로 고정하였다. 따라서 출력이 바뀌면 컴파일이 실패한다. 사용 예의 입력 파일과 제안하는 하네스 사례는 `m7-samples/`에 있으며, 스케치는 저장소 루트 기준의 경로로 이 파일을 사용한다.

스케치의 `M7` 이름공간은 라이브러리의 정의를 대체하는 정의(`Report.table`, `Report.json`, `usage`, `cli`)를 포함한다. `M7` 밖의 정의는 새 정의이며 라이브러리의 이름을 사용한다. `Plant7`은 정의식을 추가한 제조 설비 예제의 사본이며, 저장소에서는 `examples/plant/Plant.lean`의 `Plant.Base`를 이 형태로 수정한다. 스케치는 M6이 추가한 이름(`Graph.members`, `Bind`, `Graphs.Active`, `Graphs.Binds`)을 재사용하지 않는다. 선언과 모듈의 대응은 다음과 같다(괄호 안은 작업).

- 9~32행 `Graph.Entity`, `Graph.Matches`, `Graph.Derives`, `Graph.Closed`, `Graph.Classified`: `Leanonia/Semantics.lean`(M7-2).
- 34~97행 `Path.reverse`, `ClassExpr.paths`, `Classification`과 그 함수: 새 모듈 `Leanonia/Classify.lean`(M7-2). 이 모듈은 `Leanonia.Check`를 가져온다.
- 99~135행 `Graph.classify`, `Schema.defined`, `Schema.definitionLabel`, `Membership`, `Classify.Result`, `classify`: `Leanonia/Classify.lean`(M7-2).
- 137~557행 `Matches.mono`부터 `mem_classify`까지의 증명: 새 모듈 `Leanonia/ClassifySound.lean`(M7-3). 이 모듈은 `Leanonia.Classify`와 `Leanonia.CheckSound`를 가져온다.
- 559~637행 `Util.contextList`, `ReadLine.of`, `ReadLine.text`, `ReadLine.json`, `MemberRow`, `ClassifyReport`: `Leanonia/Report.lean`(M7-2). `Report.lean`은 `Leanonia.Classify`를 추가로 가져온다.
- 658~700행 `M7.Report.table`, `M7.Report.json`: 저장소의 `Report.table`, `Report.json`, `addImport`가 읽기 줄과 맥락 목록을 위의 공통 함수로 만들도록 수정한다(M7-2). 출력은 변경되지 않으며, 1380~1409행이 이를 확인한다.
- 639~651행 `classifyCommand`, 702~745행 `M7.usage`, `M7.cli`: `Leanonia/Cli.lean`(M7-2). `cli`에는 `classify`의 두 경우만 추가한다.
- 748~856행 `Plant7`: `examples/plant/Plant.lean`(M7-2). 클래스 세 개, 상위 클래스, 정의식 세 개를 추가하고 어휘 수의 `#guard`를 13에서 16으로 수정한다. 1152~1166행의 분류 출력도 이 파일로 옮긴다. 1193~1197행은 같은 표를 명령으로 확인하는 사용 예이며 옮기지 않는다.
- 858~980행 `Line`, `Inspection`과 1133~1146행의 `#guard`: `LeanoniaTest/Check.lean`(M7-2). 1148행의 카페인 `#guard`는 `examples/caffeine/Caffeine.lean`으로 옮긴다.
- 982~1128행 `Statements`: `evals/Statements.lean`(M7-1).
- 1199~1362행은 하네스 사례의 출력이다. 1364~1378행의 오류 출력은 `LeanoniaTest/Cli.lean`으로 옮긴다(M7-2).
- 1413~1422행 `#print axioms`.

새 모듈은 두 개다. `Classify`는 계산, `ClassifySound`는 증명을 담당하며, M2의 `Check`와 `CheckSound`의 구분과 같다. 계산과 증명을 분리하면 독자가 증명 없이 분류기를 확인할 수 있고, 증명 작업(M7-3)을 별도로 수행할 수 있다.

## 2. arena 결과

후보 두 개가 분류의 계산 방식을 서로 다르게 설계하였다. 후보 1(방향 A, 폐포 우선)은 최소 고정점을 닫힌 관계 전체의 교집합으로 정의하였다. 계산은 검사기의 색인에서 경계 단계와 마지막 전체 단계로 수행하였다. 후보 2(방향 B, 순서 우선)는 같은 성격의 의미를 정의하고, 정의식의 의존 관계로 계산 순서를 만들어 순환마다 별도로 반복하였다.

교차 심사는 6개 기준의 합계를 25:24로 평가하고 후보 1을 기준으로 추천하였다. 주 대화가 심사 결과를 읽기 전에 채점한 합계도 후보 1이 높았다(27:22). 두 스케치는 오류, 경고, `sorry` 없이 컴파일되었으며, 출력한 공리는 모두 표준 공리였다.

| 기준 | 심사(후보 1) | 심사(후보 2) | 주 대화(후보 1) | 주 대화(후보 2) |
|---|---|---|---|---|
| 의미 | 4 | 4 | 5 | 4 |
| 분류기와 증명 | 5 | 5 | 5 | 4 |
| M1~M6과의 적합성 | 4 | 4 | 4 | 4 |
| 공개 범위와 사용성 | 4 | 3 | 4 | 3 |
| 출력과 하네스 | 4 | 4 | 5 | 3 |
| 성능과 이후 마일스톤 | 4 | 4 | 4 | 4 |
| 합계 | 25 | 24 | 27 | 22 |

후보 1을 기준으로 선택한 이유는 다섯 가지다.

1. 보장이 같다. 두 후보 모두 분류기와 의미의 동치를 완전히 증명하였고, 표준 공리만 사용하며, U7 규모의 깊은 순환에서 선형 시간이다.
2. 라이브러리 코드가 약 625줄로 후보 2의 약 970줄보다 약 35% 짧다. 선언은 56개이며 후보 2는 89개이다. 따라서 처음 읽는 독자가 학습할 이름의 수가 감소한다(T9).
3. 완전성을 마지막 전체 단계 하나에서 얻으므로 경계 단계에는 증명이 필요하지 않다.
4. 분류하는 개체의 집합이 `check`의 판정 대상(`Check.Index.subjects`)과 같다.
5. 하네스의 변경이 행 종류 하나(`member`)이며, AC-11과 AC-10 사례 07이 함께 사용한다.

후보 1의 약점은 다섯 가지였다. 의미의 `some`이 경로 끝의 노드만 허용하여, 중간 값이 리터럴일 때 중첩한 `some`과 `seq` 경로의 결과가 일치하지 않았다. 고정 문장은 내부 구조(`Classification.has`)에 대한 것이며 출력한 행과 연결되지 않았다. 행은 성립한 정의식을 표시하지 않았다. 예제는 F2-10의 기본 맥락 구성을 초과하는 어휘(Batch, processedOn)를 추가하였다. F18을 확인하는 시험이 없었다. 2.1절의 이식과 수정으로 보완하였다.

### 2.1 이식과 수정

| 항목 | 출처 | 내용 |
|---|---|---|
| S1 의미의 형식 | 후보 2 | `Matches`를 모든 값에서 정의하고 리터럴 경우를 명시한다. 한 단계 연산자 `Derives`와 `Closed`, `Classified`를 사용하고, 후보 1의 개체 조건 `Graph.Entity`를 `Derives`에 포함한다. 분류기의 `holds`도 값 수준이다(3절, 4절) |
| S2 고정 문장 | 후보 2, 심사 | 클래스별 개체 목록 `Classification.instances`와 의미의 동치, 고정점 방정식과 최소성, 장난감 그래프의 공허하지 않음과 다중 분류를 2부의 세 문장으로 한다(5절) |
| S3 행의 근거 | 후보 2 | 근거 열에 `recorded` 또는 고정점에서 성립한 정의식의 이름을 표시한다(`justifying`, `definitionLabel`). JSON은 `recorded`와 `definitions`를 모두 가진다(6절) |
| S4 예제 | 후보 2 | 제조 설비 기본 맥락의 기존 어휘로 정의된 클래스 세 개를 추가한다. 후보 1의 Batch, processedOn과 클래스 세 개는 제외한다(7절) |
| S5 사례 | 후보 1, 후보 2 | AC-11의 `acyclic`, `mutual`, `multiple`과 AC-10 사례 07을 S4의 어휘로 작성한다. `multiple`은 독립된 정의식 두 개로 두 클래스에 속하는 개체를 포함한다(9절) |
| S6 F18 시험 | 심사 | 정의된 클래스를 대상으로 하는 규칙이 기록된 소속만 판정함을 `LeanoniaTest`의 `#guard`로 확인한다(3.6절) |
| S7 관문의 공백 | 심사 | M7-1부터 M7-3까지 G3, AC-05~AC-07, AC-09가 실패함을 명시한다(9.4절) |
| S8 작업 분할 | 종합 | 작업 세 개이며, 각 작업은 파일 10개 이하와 새 모듈 하나 이하이다(10절) |
| S9 M10의 제한 | 심사 | `classify`의 출력 범위, 긴 `plus` 경로의 시간, 맥락 간 정의식을 README의 제한으로 기록한다(11절) |
| S10 스케치의 기준 | 종합 | M6 종료 시점(`ae35dad`)에서 컴파일하고 M6의 이름을 재사용하지 않는다(1절) |
| S11 성능 | 후보 1, 종합 | 후보 1의 측정을 유지하고, S4의 정의식으로 약 50,000개 개체를 측정한다(8절) |

### 2.2 기각한 대안

- 후보 2의 의존 순서 계획(`dependsOn`, `top`, `order`, `valid`, `covers`, `schedule`, 단계 `once`와 `together`). 경계 단계를 사용하면 순서가 절약하는 계산은 마지막 전체 단계 하나 이하이다. 반면 증명하지 않은 계획과 대체 경로가 추가된다.
- 후보 2의 분류 대상 `Index.nodes`(값으로만 나타나는 노드 포함). `check`가 세지 않는 노드를 분류하며, 참조를 통해 성립하지 않는 노드에 도달할 수 있다(3.3절).
- 후보 2의 출력 형식. 추가된 소속만 출력하는 행, 클래스별로 분류한 기대 파일 형식, 하네스의 카페인 실행 파일이다. 클래스별 개체 목록(AC-11)을 출력하지 않으며, 하네스에 두 번째 형식이 추가된다.
- 후보 2의 전역 `Hashable S.Class` 인스턴스. 모든 스키마의 클래스에 적용되어 이후 마일스톤의 인스턴스와 충돌할 수 있다.
- 후보 1의 제조 설비 어휘 추가(Batch, processedOn, Suspect와 Affected 클래스). F2-10의 기본 맥락 구성을 초과한다.
- `check` 안의 분류 절. AC-04가 표 제목을 비교하며, F18은 규칙의 판정과 분류를 구분한다.
- 매 단계 모든 개체를 다시 판정하는 방식. 순환 깊이의 제곱에 비례하며, 후보 1에서 8,002개 개체에 126 s, 후보 2에서 4,000개 개체에 7.2 s가 소요되었다(8절).
- 상호 귀납 술어로 정의한 소속. 식의 의미를 두 번째 형태로 작성해야 하며, 닫힘과 근거를 별도로 증명해야 한다. 교집합은 두 줄이며 정의에 의해 최소이다.
- 목록 수준의 명세와 `@[csimp]` 등식. 실행 가능한 반복을 명세로 두고 그 정확성과 등식을 별도로 증명해야 한다. 호출자가 얻는 것이 없다.
- 분류된 소속을 view의 타입 행에 기록하는 방식. 규칙과 대응 규칙이 분류된 소속을 읽게 되어 F18과 M6 설계의 S12에 위배된다.
- 후보 1의 `Graph.Supported`. 고정점 방정식의 한 방향과 같은 내용이다. 공허하지 않음의 문장은 자기 지지 조건(`∀ n k, M n k → Derives M n k`)을 문장 안에 직접 작성한다.
- 후보 1의 근거 값 `inferred`. 처음 성립한 정의식은 단계의 순서에 의존하지만, 고정점에서 성립하는 정의식의 목록은 데이터의 함수이다(S3).
- 후보 1의 이름 `Graph.Member`와 `Graph.Meets`. M6의 `Graph.members`와 대소문자만 다르다.

## 3. 분류의 의미 (`Leanonia/Semantics.lean`)

```lean
def Entity (g : Graph S) (n : NodeId) : Prop :=
  (∃ k, (n, k) ∈ g.types) ∨ ∃ p c, c ∈ g.cells n p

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

`Derives M`는 관계 `M`에서 한 단계로 얻는 소속이다. `Closed M`은 `M`이 이 연산에 대해 닫혀 있음을 의미한다. `Classified`는 닫힌 모든 관계의 교집합이며, 교집합도 닫혀 있으므로(`classified_closed`) 가장 작은 닫힌 관계이다. 의미는 실행하지 않는 `Prop`이며, 독자는 알고리즘 없이 다섯 정의로 의미를 확인할 수 있다. 식의 의미는 `Matches` 한 곳에만 있고, 분류기의 `holds`는 이를 계산하는 함수이다.

### 3.1 최소 고정점과 시작점

SC5의 7항은 lean_hybrid D1e와 같이 "기록된 타입에서 시작하여 새 소속이 생기지 않을 때까지 반복하는 최소 고정점"으로 정한다. 시작점은 `Graph.hasType`이며, 기록된 타입과 그 상위 클래스를 포함한다. 정의식이 성립하면 정의된 클래스와 그 모든 상위 클래스에 소속이 추가된다(`S.isSubclass d.cls k`). 예를 들어 분류된 `WatchedEquipment`는 `Equipment`이기도 하다.

`cls c`는 계산 중인 관계 `M`을 읽는다. 따라서 정의식은 기록된 소속, 상위 클래스의 소속, 분류된 소속을 구분하지 않는다. 존재 제한의 대상에 분류된 클래스를 포함한다는 SC5의 7항과 같다.

`ClassExpr`에는 부정이 없으므로 `Derives`는 `M`에 대해 단조이며, 최소 고정점이 존재한다(M1 설계 4.2절). 단조성은 보조정리 `Matches.mono` 하나로 표현되며, 고정점 방정식(`Derives.mono`), 분류기의 건전성(`extend_sound`)에서 사용한다. 자기 순환만 있는 개체는 분류하지 않는다(SC5-7). 최대 고정점은 서로만 지지하는 소속을 포함하므로 사용하지 않는다(5.3절의 노드 3).

### 3.2 경로의 끝

`some path e`는 M2의 `Graph.Reach`가 도달하는 칸을 그대로 사용하며, 경로가 채워진 값에 도달한 경우에만 그 값에서 `e`를 판정한다. 규칙, 조건(`Graph.When`), 정의식이 같은 경로 의미를 공유한다. 미정 자리는 사건이 확정될 때까지 분류에 사용하지 않으며, 이는 조건이 미정 자리에서 성립하지 않는 것과 같다.

| 경로의 끝 | `some`의 판정 | 확인한 예 |
|---|---|---|
| 채워진 노드 | 그 노드에서 `e`를 판정한다 | `acyclic`의 `press_a` |
| 채워진 리터럴 | 리터럴에서 `e`를 판정한다. `cls`는 성립하지 않으며, `inv` 경로는 같은 리터럴을 가진 개체로 계속된다 | `matches_some_some` |
| `unknown` | 성립하지 않으며 경로도 계속되지 않는다 | `acyclic`의 `anomaly_b`, `Line`의 `s3` |
| `absent` | 성립하지 않으며 경로도 계속되지 않는다 | `Line`의 `s5` |
| 채우는 사건이 확정되지 않은 미정 자리 | 성립하지 않는다. `check`는 미정 행을 보고한다 | 사례 07의 `anomaly_75`, `acyclic`의 `anomaly_v`, `Line`의 `s4` |
| 확정된 사건이 채운 미정 자리 | view가 채운 값을 가지므로 그 값에서 판정한다 | 사례 07의 `anomaly_76` |
| 타입이 없는 노드 | 경로는 계속되며, 그 노드에서 `cls`는 성립하지 않는다 | `Line`의 `x7`, `acyclic`의 `sensor_d` |
| 종료된 노드 | view에 그 노드의 타입과 사실이 없다. 어떤 클래스도 성립하지 않고 경로도 계속되지 않는다 | `Line`의 `s10` |

`matches_some_some`(152~160행)은 `some p (some q e)`와 `some (seq p q) e`가 모든 값에서 같음을 공리 없이 증명한다. 노드만 허용하는 의미에서는 중간 값이 리터럴일 때 두 식이 다르다. 예를 들어 `some temperature (some (inv temperature) e)`는 같은 온도를 기록한 다른 개체에 도달하지만, 노드만 허용하면 성립하지 않는다.

종료된 개체는 시작점도 되지 않는다. 사례 07의 `anomaly_77`은 기록된 `EscalatedAnomaly`이지만 확정된 사건이 종료하였다. view에 이 이상의 사실이 없으므로 `press_77`은 `WatchedEquipment`나 `AnomalousEquipment`가 아니다.

### 3.3 개체 조건

`Derives`의 정의식 경우는 `g.Entity n`을 요구한다. 개체는 그 맥락의 view에 타입 행이나 칸이 있는 노드이며, `check`의 판정 대상(`Check.Index.subjects`)과 같다(`entity_iff_subject`, 188~202행). 값으로만 나타나는 노드와 성립하지 않는 노드는 분류하지 않는다. 분류된 소속을 가진 노드는 항상 개체이다(`entity_of_classified`). 따라서 같은 데이터에서 `classify`와 `check`가 출력하는 개체 수가 같다(사례 07에서 10개).

이 조건이 없으면 값으로만 나타나는 노드도 분류될 수 있다. 예를 들어 `∃(inv onEquipment).Anomaly`만으로 된 정의식은 타입과 칸이 없는 설비 IRI를 분류한다. 성립하지 않는 노드도 성립하는 개체의 참조를 통해 분류될 수 있다. 이 조건은 분류 대상을 `check`의 판정 대상과 같게 하여 두 명령의 개체 수가 같은 의미를 가지게 한다.

### 3.4 맥락

각 맥락은 자신의 view 그래프와 자신의 스키마의 `defs`로 별도로 분류한다. `ClassExpr (O.schemaOf c).Class (O.schemaOf c).Property`는 다른 맥락의 어휘를 표현할 수 없고, 관점 그래프는 기본 맥락의 타입을 가지지 않는다. 따라서 정의식은 다른 맥락을 읽을 수 없다. 맥락 간 정의식에는 D1의 변경(RK3)이 필요하며, AC-11과 SC5-7은 이를 요구하지 않는다(11절).

### 3.5 여러 정의식과 기록된 소속

한 클래스에 정의식이 여러 개 있으면 각 정의식이 충분조건이며, 소속은 그 합집합이다. `Inspection` 예(912~980행)의 `Faulty`는 결함이 있는 부품과 `Faulty`인 부품으로 만든 부품의 두 정의식을 가진다.

기록된 소속은 정의식을 만족하지 않아도 유지되며 위반이 아니다(SC5-7). 정의식의 필요조건은 검사하지 않는다. 이를 검사하면 규칙이 되며, F18은 정의식을 규칙과 구분한다. `Schema.problems`는 새 문제를 보고하지 않는다. 모든 정의식 목록은 최소 고정점을 가지며, 성립하지 않는 정의식은 대상이 없는 규칙과 같이 오류가 아니다.

### 3.6 규칙과 분류의 분리 (F18)

분류기는 view에 소속을 기록하지 않는다. `check`, `Dataset.Satisfies`, 대응 규칙, 국소 검사는 분류된 소속을 읽을 수 없으므로 F18은 구성에 의해 성립한다. M6 설계 11절(S12)은 분류가 view에 소속을 추가하는 경우 `Reads`를 확장하도록 계획하였다. 본 설계는 view를 변경하지 않으므로 `Reads`, 국소 검사, 보존 정리는 변경되지 않는다.

`Inspection` 예가 이를 시험한다(S6). 규칙 `faulty-inspected`는 정의된 클래스 `Faulty`를 대상으로 하며 검사자(`inspector`)를 요구한다. `Faulty`로 기록된 `part_1`만 위반으로 보고된다. 정의식으로만 분류된 `part_2`, `part_3`, `part_4`도 검사자가 없지만 보고되지 않는다(972~978행). 자기 순환만 있는 `part_5`는 분류되지 않는다. 사례 07의 `check` 실행은 이 성질을 확인할 수 없다. 제조 설비에는 정의된 클래스를 대상으로 하는 규칙이 없기 때문이다.

## 4. 분류기 (`Leanonia/Classify.lean`)

```lean
structure Classification (S : Schema) where
  index : Check.Index S
  entities : Std.HashSet NodeId
  inferred : Std.HashMap NodeId (List S.Class) := {}

def has (n : NodeId) (c : S.Class) : Bool := r.index.hasType n c || r.inferredAs n c

def holds : ClassExpr S.Class S.Property → Value NodeId → Bool
  | .cls c, .node n => r.has n c
  | .cls _, .lit _ => false
  | .and a b, v => holds a v && holds b v
  | .some path e, v => (r.index.follow path v).any fun
    | .filled x => holds e x
    | _ => false

def saturate : Nat → Bool → List NodeId → Classification S → Classification S
  | 0, _, _, r => r
  | fuel + 1, full, frontier, r =>
    let adds := r.gains frontier
    if adds.isEmpty then
      if full then r else saturate fuel true r.index.subjects r
    else saturate fuel false (Util.dedup (adds.flatMap (r.readers ·.1))) (r.extend adds)

def Graph.classify {S : Schema} (g : Graph S) : Classification S :=
  let index := Check.Index.build g
  Classification.saturate (2 * (index.subjects.length * S.classes.length) + 1) true
    index.subjects { index, entities := Std.HashSet.ofList index.subjects }
```

### 4.1 자료 구조

`Classification`은 검사기의 색인, 개체 집합, 추론한 소속(`inferred`)을 가진다. 색인은 `check`와 같은 `Check.Index.build`로 만든다. `has n c`는 색인의 `hasType`(기록된 타입과 상위 클래스)과 추론한 소속의 합이다. `holds`는 `Matches`를 `has`로 계산하며, 경로는 색인의 `follow`로 계산한다. `S.Class`는 `DecidableEq`만 가지고 `Hashable`은 가지지 않으므로, 추론한 소속은 노드별 클래스 목록으로 저장한다. 한 노드의 클래스 수는 작으므로 목록 탐색의 비용은 작다.

### 4.2 경계 단계와 마지막 전체 단계

- 한 단계는 경계(`frontier`)의 각 개체에 대해 `fresh`를 계산한다. `fresh n`은 n에서 성립한 정의식의 클래스와 그 상위 클래스 중 n이 아직 가지지 않은 클래스이다. 모든 판정은 단계를 시작할 때의 상태로 수행하고, 결과는 `extend`로 한 번에 추가한다.
- 소속을 얻은 개체가 있으면 다음 경계는 그 개체들의 `readers`이다. `readers n`은 n 자신과, 정의식의 경로를 반대 방향으로 하여(`Path.reverse`) n에서 도달하는 개체이다. n의 새 소속으로 판정이 바뀔 수 있는 개체는 이들뿐이다.
- `ClassExpr.paths`는 중첩한 `some`의 경로를 `seq`로 연결하여 포함한다. 따라서 두 단계 떨어진 개체도 경계에 포함된다. n 자신을 포함하는 이유는 n의 다른 정의식이 n의 새 클래스를 읽을 수 있기 때문이다.
- 경계 단계가 아무것도 추가하지 않으면 모든 개체에 대해 전체 단계를 한 번 수행한다. 전체 단계도 추가하지 않으면 종료하고, 추가하면 경계 단계를 다시 시작한다. 첫 단계는 전체 단계이다.

경계 단계가 필요한 이유는 깊은 순환이다. 매 단계 모든 개체를 다시 판정하면 순환의 한 단계마다 전체를 판정하므로 시간이 깊이의 제곱에 비례한다. 경계 단계를 사용하면 후보 1의 교대 사슬에서 개체마다 약 다섯 번, S4의 데이터에서 약 세 번 판정한다(8절).

### 4.3 연료와 종료

`saturate`는 연료에 대한 구조적 재귀이다. `missing`은 아직 성립하지 않은 (개체, 클래스) 쌍의 수이다. 퍼텐셜 `2·missing + (전체 단계이면 0, 경계 단계이면 1)`은 처음에 `2·subjects·classes` 이하이며, 매 호출에서 1 이상 감소한다. 추가가 있는 단계는 쌍을 하나 이상 추가하고(`missing_extend_lt`), 비어 있는 경계 단계는 전체 단계로 전환하기 때문이다.

따라서 연료 `2·subjects·classes + 1`은 소진되지 않는다. `saturate_spec`(445~471행)은 결과가 전체 단계가 비어 있는 상태임을 증명하며, 결과는 연료 부족으로 중단된 상태가 아니다. 연료를 사용하는 이유는 정의를 구조적 재귀로 작성하여 `partial`이나 정지 증명의 별도 정의 없이 증명에서 펼칠 수 있게 하기 위함이다.

### 4.4 증명의 구조

- 건전성. `Invariant`는 색인이 변하지 않고, 개체 집합과 경계가 판정 대상에 포함되며, 추론한 소속이 모두 `Classified`라는 조건이다. 이 조건은 각 단계에서 유지된다(`Invariant.step`). `extend_sound`에서 `holds_iff`는 참인 `holds`를 `Matches (has)`로 바꾸고, `Matches.mono`는 이를 임의의 닫힌 `M`에 대한 `Matches M`으로 확장한다.
- 완전성. 종료할 때 전체 단계가 비어 있으므로(`gains_subjects_eq_nil`) 계산한 관계 자체가 닫혀 있다. `Classified`는 모든 닫힌 관계에 포함되므로 계산한 관계에 포함된다.
- 결과. `Graph.classify_has_iff`(506행)는 `g.classify.has n c = true ↔ g.Classified n c`이다.

경계에는 증명이 필요하지 않다. 증명은 경계가 판정 대상에 포함된다는 사실(`mem_readers`)만 사용한다. 완전성은 마지막 전체 단계에서 얻으므로, `readers`에 오류가 있으면 단계 수가 증가할 뿐 결과는 바뀌지 않는다. `@[csimp]`도 사용하지 않는다. 명세가 실행하지 않는 `Prop`이므로 대체할 목록 수준의 함수가 없으며, 색인을 사용하는 분류기를 명세에 대해 직접 증명한다.

### 4.5 행의 재료

`instances k`는 판정 대상 중 `has n k`인 개체의 목록이다(S2). `classify d`는 이 함수로 행을 만들며, 고정 문장 1도 이 함수에 대한 것이다. `justifying n k`는 고정점에서 성립하고 클래스가 k이거나 k의 하위 클래스인 정의식의 위치 목록이다(S3). 이는 데이터의 함수이며 단계의 순서에 의존하지 않는다.

`classify d`는 맥락마다 `Schema.defined`(정의식이 있는 클래스, 선언 순서)의 각 클래스에 대해 `instances`의 개체마다 `Membership`을 만든다. `recorded`는 색인의 `hasType`이며, `entities`는 모든 맥락의 판정 대상을 합한 집합의 크기이다. `mem_classify`(538~557행)는 정의된 클래스 k에 대해 (c, n, k)의 행이 있는 것과 `Classified n k`가 동치이며, 행의 `recorded`가 view의 `hasType`과 같음을 증명한다.

## 5. 고정 문장 (`evals/Statements.lean`)

```lean
theorem ac09_classify : ∀ (O : Ontology) (d : Dataset O) (c : Context O.Aspect) (n : NodeId)
    (k : (O.schemaOf c).Class),
    n ∈ (d.view.get c).classify.instances k ↔ (d.view.get c).Classified n k

theorem ac09_classified_fixpoint : ∀ (S : Schema) (g : Graph S),
    (∀ n k, g.Derives g.Classified n k ↔ g.Classified n k) ∧
      ∀ M, g.Closed M → ∀ n k, g.Classified n k → M n k

theorem ac09_classified_least :
    ClassifyLevel.graph.Classified ⟨0⟩ .blue ∧ ¬ ClassifyLevel.graph.Classified ⟨3⟩ .red ∧
      (∃ M, (∀ n k, M n k → ClassifyLevel.graph.Derives M n k) ∧ M ⟨3⟩ .red) ∧
      ClassifyLevel.graph.Classified ⟨5⟩ .red ∧ ClassifyLevel.graph.Classified ⟨5⟩ .blue
```

`AC09_PARTS`의 2부는 이 세 이름이다. 공리는 `ac09_classify`와 `ac09_classified_least`가 propext, Classical.choice, Quot.sound이고, `ac09_classified_fixpoint`가 propext이다.

### 5.1 분류의 정확성

`(d.view.get c).classify.instances k`는 보고서가 클래스 k의 행을 만드는 목록이다. 문장은 모든 온톨로지, 데이터셋, 맥락에 대해 이 목록의 원소가 정확히 `Classified`인 개체임을 의미한다. 문장이 내부 구조(`has`)가 아닌 행의 목록에 대한 것이므로, 출력한 행과 의미의 관계가 문장에 직접 포함된다. 행 전체(`Membership`의 필드)에 대한 정리는 라이브러리의 `mem_classify`이다. 고정 문장에는 개체 목록의 형태를 사용하여 문장을 단순하게 유지한다.

### 5.2 최소 고정점

첫 번째 연언은 고정점 방정식이며, `Classified`가 한 단계 연산 `Derives`의 고정점임을 의미한다. 두 번째 연언은 최소성이며, 닫힌 모든 관계가 `Classified`를 포함함을 의미한다. 두 성질로 SC5의 7항("새 소속이 생기지 않을 때까지 반복하는 최소 고정점")을 표현한다.

### 5.3 공허하지 않음

1번과 2번 문장은 `Derives`가 잘못 정의되어도 성립할 수 있다. 예를 들어 정의식을 무시하는 `Derives`에서도 두 문장이 성립한다. 3번 문장은 장난감 그래프에서 의미의 결과를 확인한다.

장난감 스키마는 클래스 `item`, `red`, `blue`와 속성 `link`를 가진다. `red`는 `item ⊓ ∃link.blue`, `blue`는 `item ⊓ ∃link.red`로 정의하며, 두 정의식은 서로를 참조한다. 노드 0~6은 모두 `item`이고 노드 2만 `blue`로 기록되어 있다. 링크는 0→1, 1→2, 3→4, 4→3, 5→1, 5→2, 6→6이다.

- 노드 0은 순환을 통해서만 `blue`이다. 2(기록된 `blue`)에서 1이 `red`가 되고, 1에서 0이 `blue`가 된다. 정의식이나 순환을 무시하는 의미를 배제한다.
- 노드 3은 3과 4의 순환에 있지만 시작점이 없어 `red`가 아니다. 그러나 3을 `red`, 4를 `blue`로 포함하는 관계 `loop`는 자기 지지적이다. 최대 고정점을 의미로 사용했다면 3은 `red`이므로, 최대 고정점을 배제한다.
- 노드 5는 `redDef`(2로의 링크)로 `red`이고 `blueDef`(1로의 링크)로 `blue`이다. 독립된 정의식 두 개에 의한 다중 분류이며, 개체마다 클래스 하나만 부여하는 의미를 배제한다.
- 노드 6은 자기 순환만 있으므로 분류되지 않는다(SC5-7).

3번 문장은 의미가 순환을 포함하여 분류함을 보이고, 1번 문장은 계산한 목록이 이 의미와 같음을 보인다. 사용 예의 `#guard`(1136~1138행)는 같은 그래프에서 분류기의 결과(`blue`는 0, 2, 5, `red`는 1, 5)를 확인한다.

증명은 `ClassifyLevel` 이름공간(985~1108행, 약 120줄)에 있으며 `decide`, `simp`, `omega`를 사용한다. 기존의 `GraphLevel`, `BindingLevel`과 같은 위치이다. 노드 3의 부정은 닫힌 관계 `least`(기록된 소속과 0, 1, 5의 소속)를 만들고 3이 포함되지 않음을 보인다.

## 6. 보고서와 실행 파일 (`Report.lean`, `Cli.lean`)

### 6.1 명령

```
<exe> classify [<file> [--context <graph IRI>]]... [--json]
```

파일 인수는 `check`와 같으며 `CheckArgs.parse`와 `unknownContexts`를 재사용한다. 파일이 없으면 예제의 Lean 기록을 분류한다. 분류는 `check`와 별도의 명령이다. `check`의 표와 JSON, 종료 코드, AC-04가 비교하는 표 제목은 변경되지 않는다.

### 6.2 표

사례 07의 출력은 다음과 같다(1300~1313행).

```
read: 77 quads, 1 context (default)
classified: 10 entities in 4 contexts (default, maintenance, quality, safety)
memberships: 9
  context  class               entity         basis
  default  AnomalousEquipment  ex:press_71    definition(AnomalousEquipment)
  default  AnomalousEquipment  ex:press_72    definition(AnomalousEquipment)
  default  AnomalousEquipment  ex:press_74    definition(AnomalousEquipment)
  default  WatchedEquipment    ex:press_71    definition(WatchedEquipment)
  default  WatchedEquipment    ex:press_72    definition(WatchedEquipment)
  default  EscalatedAnomaly    ex:anomaly_71  recorded
  default  EscalatedAnomaly    ex:anomaly_72  definition(EscalatedAnomaly)
  default  EscalatedAnomaly    ex:anomaly_73  definition(EscalatedAnomaly)
  default  EscalatedAnomaly    ex:anomaly_76  definition(EscalatedAnomaly)
```

- 읽기 줄은 `check`와 같으며 파일을 읽은 경우에만 출력한다. 두 보고서가 같은 함수(`ReadLine.of`, `ReadLine.text`)를 사용한다.
- `classified` 줄은 모든 맥락의 판정 대상 수와 맥락 목록이다. 맥락 목록은 `check`의 `checked` 줄과 같은 `Util.contextList`로 만든다.
- 행은 정의식이 있는 클래스의 모든 소속이며, 기록된 소속과 분류된 소속을 모두 포함한다. 따라서 정의된 클래스마다 완전한 개체 목록을 출력한다(AC-11의 "클래스별 개체 목록").
- 순서는 맥락의 순위(`contextLabel`), 클래스의 선언 순서, 개체 IRI이다. 같은 데이터에서 출력이 항상 같다.

근거 열은 view의 타입 행이 소속을 주면(하위 클래스 포함) `recorded`이다. 그렇지 않으면 고정점에서 성립하고 클래스가 행의 클래스이거나 그 하위 클래스인 정의식의 이름을 쉼표로 연결한다. 정의식의 이름은 `definition(<클래스 이름>)`이며, 한 클래스에 정의식이 여러 개 있으면 `definition(<클래스 이름>, <i>)`이다(i는 1부터). `Inspection`의 `part_4`는 두 정의식이 모두 성립하므로 `definition(Faulty, 1), definition(Faulty, 2)`이다.

근거 열이 처음 성립한 정의식을 표시하지 않는 이유는 최소 고정점에 유일한 유도가 없기 때문이다. 처음 성립한 정의식은 단계의 순서에 따라 달라지지만, 고정점에서 성립하는 정의식의 목록은 데이터의 함수이다.

### 6.3 JSON

`multiple` 사례의 출력은 다음과 같다(1271~1298행). 긴 줄은 생략하였다.

```
{
  "read": {"quads": 21, "contexts": ["default"], "unknownGraphs": 0},
  "contexts": ["default", "maintenance", "quality", "safety"],
  "entities": 5,
  "memberships": [
    {"context": "default", "entity": "http://example.org/plant/data#press_x", "class": "http://example.org/plant#AnomalousEquipment", "recorded": false, "definitions": ["definition(AnomalousEquipment)"]},
    ...
    {"context": "default", "entity": "http://example.org/plant/data#press_y", "class": "http://example.org/plant#WatchedEquipment", "recorded": true, "definitions": ["definition(WatchedEquipment)"]},
    ...
  ]
}
```

JSON은 표의 근거 열을 두 필드로 나누어 가진다. `recorded`는 기록 여부이고, `definitions`는 기록된 행에서도 성립한 정의식의 목록이다. 개체와 클래스는 완전한 IRI이다. 하네스는 맥락, 개체, 클래스만 비교하며 근거는 비교하지 않는다.

### 6.4 종료 코드

데이터를 읽으면 종료 코드는 0이다. 분류에는 위반이 없으므로 1은 사용하지 않는다. 사용법 오류, 알 수 없는 맥락, 읽을 수 없거나 구문 오류가 있는 파일, `O.problems`, `--strict-vocabulary`의 종료 코드는 2이다. `--strict-vocabulary`의 오류 문구는 `--strict-vocabulary belongs to check`이며, 그 다음 줄에 사용법을 출력한다(1364~1366행).

### 6.5 출력하지 않는 내용

- 가져오기 진단과 알 수 없는 어휘. 데이터의 문제는 `check`가 보고하며, `classify`는 읽기 줄의 수량만 출력한다. 클래스 IRI의 오타는 분류 결과를 감소시킬 수 있으므로, README는 `check`를 먼저 실행하도록 안내한다(11절).
- 정의식이 없는 클래스의 분류된 소속. 예를 들어 분류된 `WatchedEquipment`의 상위 클래스 `Equipment`는 출력하지 않는다. 이 소속은 스키마의 상위 클래스 관계가 결정하며, 출력하면 기록된 클래스의 모든 개체가 행이 된다.
- `check`의 절. AC-04가 표 제목을 비교하며, F18은 규칙의 판정과 분류를 구분한다.

### 6.6 공통 함수

`Report.table`, `Report.json`, `addImport`, `ClassifyReport`는 같은 `ReadLine.of`, `ReadLine.text`, `ReadLine.json`, `Util.contextList`를 사용한다. 읽기 줄과 맥락 목록을 한 곳에서 만들므로 두 보고서의 형식이 항상 같다. 스케치의 `M7.Report.table`과 `M7.Report.json`은 이 함수로 작성한 `check` 보고서이다. 1391~1409행은 그 출력이 라이브러리의 출력과 같음을 확인한다. 확인한 보고서는 사례 07(`--strict-vocabulary`의 유무), `acyclic`, 제조 설비의 Lean 기록, 알 수 없는 어휘와 알 수 없는 그래프가 있는 보고서이다.

## 7. 예제

### 7.1 제조 설비 (S4)

```lean
  parents
    | .anomalousEquipment | .watchedEquipment => [.equipment]
    | .escalatedAnomaly => [.anomaly]
    | _ => []
  defs := [
    { cls := .anomalousEquipment,
      expr := .and (.cls .equipment) (.some (.inv .onEquipment) (.cls .anomaly)) },
    { cls := .watchedEquipment,
      expr := .and (.cls .equipment) (.some (.inv .onEquipment) (.cls .escalatedAnomaly)) },
    { cls := .escalatedAnomaly,
      expr := .and (.cls .anomaly) (.some (.prop .onEquipment) (.cls .watchedEquipment)) } ]
```

- `AnomalousEquipment`는 이상이 기록된 설비이며 순환이 없다.
- `WatchedEquipment`와 `EscalatedAnomaly`는 서로를 참조한다(SC5-7). 운영자가 이상 하나를 `EscalatedAnomaly`로 기록하면 그 설비가 `WatchedEquipment`가 되고, 그 설비의 다른 이상이 `EscalatedAnomaly`가 된다. 서로만 지지하는 이상과 설비는 분류되지 않는다.
- 상위 클래스는 두 설비 클래스가 `Equipment`, `EscalatedAnomaly`가 `Anomaly`이다. 분류된 `EscalatedAnomaly`는 `Anomaly`이므로 다른 정의식의 `cls .anomaly`도 만족한다.

F2-10이 정한 기본 맥락의 구성(설비의 온도와 진동)은 변경되지 않는다. 새 클래스는 기존 속성 `onEquipment`만 사용하며 새 속성이 없다. 새 클래스에는 자리가 없으므로 자리에서 만드는 규칙도 추가되지 않는다. `Plant.records`, RDF 파일, CSVW 파일은 변경되지 않는다. `Plant.lean`의 어휘 수 `#guard`는 13에서 16으로 바뀌고, 규칙 이름의 `#guard`는 변경되지 않는다. 스케치는 규칙 이름과 Lean 기록의 `check` 표와 JSON이 정의식 추가 전과 같음을 확인한다(844~854행). AC-01은 어휘의 포함만 확인하므로 `evals/expected/ac01_plant.txt`는 계속 유효하다.

Lean 기록의 분류 결과는 `press_1`의 `AnomalousEquipment` 한 행이다(1152~1166행). Lean 기록에는 `EscalatedAnomaly`로 기록된 이상이 없으므로 순환하는 두 클래스에는 소속이 없다. 순환은 AC-11의 `mutual`, `multiple`과 AC-10 사례 07이 시험한다.

### 7.2 카페인과 도서관

카페인 예제는 기존 정의식 `CaffeineAssay` 하나를 유지하고, `assay_decaf`와 `assay_regular`가 분류됨을 확인하는 `#guard`를 추가한다(1148~1150행). 도서관 예제에는 자연스러운 정의식이 없으므로 추가하지 않는다.

### 7.3 시험용 온톨로지

`Line`(858~910행)은 `Exposed ≡ Station ⊓ ∃next⁺.Hot`이며 경로의 끝 경우를 시험한다(3.2절). 분류 결과는 `s0`, `s1`, `s6`이다. `s6`은 타입이 없는 `x7`을 거쳐 `s2`에 도달한다. `s3`(`unknown`), `s4`(미정 자리), `s5`(`absent`), `s8`(자기 순환), `s9`(종료된 `s10`으로의 경로)는 분류되지 않는다. `Inspection`(912~980행)은 S6의 F18 시험이며 3.6절에 설명하였다.

## 8. 성능

### 8.1 후보 1의 측정

측정 방법. 후보 1이 m7-base의 사본에 대상 두 개를 추가하였다. `M7Core.lean`은 스케치의 분류기이고, `Bench.lean`은 데이터 생성과 시간 측정이다. 사본에서 `lake build bench`로 빌드하여 이 Windows 11 컴퓨터에서 실행하였다. 각 행은 1회 실행이며, 각 단계를 `IO.monoMsNow`로 측정하였다. 같은 알고리즘에 계수기를 추가한 두 번째 측정이 모든 분류 시간과 6% 이내로 일치하였으므로, 컴파일러가 측정 구간 밖으로 계산을 이동하지 않았음을 확인하였다.

스키마는 후보 1의 제조 설비 스키마(Batch, processedOn 포함)에 속성 `feeds`를 추가한 것이다. `realistic L B A X`는 설비 5대의 라인 L개, 배치 B개, 이상 A개를 만든다. 각 배치는 한 라인의 설비 4대에서 처리되며, X번째마다 다음 라인의 첫 설비에서도 처리된다. 전체 단계 열은 매 단계 모든 개체를 판정하는 첫 번째 형태이다. 단위는 ms이다.

| 데이터 | 개체 | 경계 단계 분류 | 단계 / 전체 단계 | 전체 단계만 사용한 분류 | check |
|---|---|---|---|---|---|
| realistic 80 20000 2000 50 | 22,400(사실 82,720) | 216 | 4 / 2 | 171(3단계) | 63 |
| realistic 80 20000 1 50(시작점 하나가 라인 사이로 전파) | 20,401 | 116 | 7 / 2 | 313(6단계) | 56 |
| realistic 200 50000 5000 50 | 56,000(사실 206,800) | 558 | 4 / 2 | 측정하지 않음 | 180 |
| `plus` 정의식 추가, 80 20000 2000 50 | 22,400 | 277 | 4 / 2 | 측정하지 않음 | |
| 교대 사슬, 배치 1,000개, 시작점은 처음에 하나 | 2,002 | 22(역순 21) | 2,003 / 2 | 7,354(역순 11,988) | |
| 같은 사슬, 배치 4,000개 | 8,002 | 84 | 8,003 / 2 | 126,317 | |
| 같은 사슬, 배치 10,000개 | 20,002 | 208 | 20,003 / 2 | 측정하지 않음 | |
| `feeds` 라인 하나(설비 1,000대), `plus` 정의식 | 1,002 | 397 | 4 / 2 | | |
| `feeds` 라인 하나(설비 4,000대) | 4,002 | 6,950 | 4 / 2 | | |

전체 단계만 사용하는 분류는 얕은 데이터에서는 충분하지만 순환의 깊이에 대해 제곱으로 증가한다. 경계 단계는 깊은 사슬에서 선형이며(20,002개 개체에서 판정 100,005회), 얕은 데이터에서는 전체 단계만 사용한 경우의 1.3배 이하이다. 남은 제곱 경우는 매우 긴 사슬의 `plus` 경로이다. M2의 `follow`가 개체마다 폐포를 별도로 계산하기 때문이며, 단계의 방식과 무관하다. 설비 몇 대의 라인에서는 비용이 작다(277 ms의 행).

### 8.2 S4 정의식의 측정 (S11)

측정 방법. 저장소를 `.git` 없이 작업 폴더 밖(scratchpad의 `m7d/repo`)에 복사하고 대상 두 개를 추가하였다. `M7Core.lean`은 스케치의 1~856행(라이브러리 정의, 증명, `Plant7`)이고, `Bench.lean`은 데이터 생성과 시간 측정이다. `lake build bench`(Lake 기본 설정, clang `-O3 -DNDEBUG`)로 빌드하였다. 각 단계는 `IO.monoNanosNow`로 측정하였다. 결과의 요약 값을 두 번째 시각 측정 전에 `IO.Ref`에 기록하여 계산이 측정 구간 안에서 수행되도록 하였다.

데이터는 Lean 기록으로 생성하였다(RDF 가져오기 없음). 설비 5,000대(`label`)와 이상 45,000개(`onEquipment`, `temperature`, `vibration`)로 개체 50,000개, 사실 140,000개이다. 이상 i는 설비 (i·7919) mod 4,000에 기록되므로 설비 4,000대에 이상이 약 11개씩 있고 1,000대에는 없다. 47번째마다의 이상 958개를 `EscalatedAnomaly`로 기록하였다.

분류 결과는 소속 15,752개이다. `AnomalousEquipment` 4,000개, `WatchedEquipment` 958개, `EscalatedAnomaly` 10,794개(기록 958개, 분류 9,836개)이며, 생성 함수가 별도로 계산한 값과 일치하였다. 단계는 4회(전체 단계 2회)이며 판정한 개체는 159,794회이다. 5회 실행의 중앙값과 범위는 다음과 같다. 단위는 ms이다.

| 연산 | 중앙값 | 범위 |
|---|---|---|
| Lean 기록에서 데이터셋 생성 | 27 | 26~31 |
| view | 7 | 7~9 |
| `classify d`(view, 색인, 고정점, 행) | 363 | 361~387 |
| `ClassifyReport.of`와 표(1.2 MB) | 23 | 21~23 |
| `check d` | 285 | 283~297 |

다른 빌드에서 3회 추가로 실행한 결과, `classify d`는 380~391 ms였고 색인 생성(`Check.Index.build`)만은 34~35 ms였다. 따라서 분류 시간의 대부분(약 300 ms)은 단계의 판정이다. 판정 159,794회에 대해 1회당 약 1.9 µs이며, 정의식 세 개의 `holds`(색인의 `follow`와 목록의 `has`)에 해당한다. 이 배분은 단계별 계수기에서 계산한 것이며 프로파일러로 측정한 것은 아니다.

결론은 다음과 같다.

- S4의 정의식은 50,000개 개체에서 약 0.36 s에 분류된다. `check`의 약 1.3배이며 U7의 규모(수천~수만 개)에서 사용하기에 충분하다.
- 분류는 `check`와 별도로 색인을 만든다. 두 명령은 별도로 실행하므로 색인 공유로 절약할 수 있는 시간은 없다.
- 측정값은 가져오기를 제외한 시간이며, 가져오기를 포함한 M3의 측정값과 직접 비교할 수 없다.

## 9. 하네스(M7-1)의 형식

### 9.1 행 종류 `member`

`evals/run.py`에 다음을 추가한다.

```python
EDGE_FIELDS["member"] = 3
REPORT_ROWS["member"] = ("memberships", ("context", "entity", "class"))
```

`printed_rows`는 `classify`의 JSON에서 `member` 행을 읽고, `check`의 JSON에서는 `memberships` 절이 없으므로 행을 읽지 않는다. 보고서 사례의 `expected_rows`는 `violation`과 `pending`만 사용하므로 변경되지 않는다. `edge_runs`, `edge_run_problems`, `edge_case_problems`도 변경하지 않는다. 기대 파일의 형식은 AC-10과 같다.

```
run	classify data.ttl
exit	0
member	default	http://example.org/plant/data#press_a	http://example.org/plant#AnomalousEquipment
member	default	http://example.org/plant/data#press_c	http://example.org/plant#AnomalousEquipment
```

비교는 (맥락, 개체, 클래스)의 다중집합이며 누락된 행과 예상하지 않은 행이 모두 실패이다. 근거 열은 비교하지 않는다. 근거는 표시 형식이며, 클래스별 개체 목록(AC-11)에 포함되지 않기 때문이다.

### 9.2 AC-11

새 검사 `ac_classify`는 `ac_edge`와 같은 형식이다. G1과 `plant` 실행 파일을 요구하고, `evals/cases/classify/`의 `acyclic`, `mutual`, `multiple`에 `edge_case_problems`를 적용한다. `ACS["ac-11"]`을 `Criterion(2, ac_classify)`로 바꾼다. 가중치는 변경하지 않는다.

| 사례 | 정의식 | 기대 행 | 시험하는 내용 |
|---|---|---|---|
| `acyclic` | `AnomalousEquipment` | `press_a`, `press_c` | 순환 없는 정의식. `press_c`는 이상이 없는 기록된 소속이다. `unknown`과 미정 자리(`press_b`), 타입이 없는 개체(`sensor_d`), 종료된 이상(`press_e`)은 분류하지 않는다 |
| `mutual` | 세 정의식 | `press_m`, `press_n`의 `AnomalousEquipment`, `press_m`의 `WatchedEquipment`, `anomaly_m1`, `anomaly_m2`의 `EscalatedAnomaly` | 서로를 참조하는 정의식. 기록된 `anomaly_m1`에서 시작하는 그룹은 분류되고, 시작점이 없는 `press_n`과 `anomaly_n1`은 두 클래스에 분류되지 않는다 |
| `multiple` | 세 정의식 | `press_x`, `press_y`의 두 설비 클래스, `anomaly_x1`, `anomaly_y1`의 `EscalatedAnomaly` | `press_x`는 독립된 정의식 두 개로 두 클래스에 속한다. `press_y`는 기록된 소속 하나와 분류된 소속 하나를 가진다. 이상이 없는 `tank_z`는 분류하지 않는다 |

### 9.3 AC-10 사례 07

`evals/cases/edge/07`에 `m7-samples/edge/07/`의 두 파일을 둔다. 기존 `ac_edge`가 사례 01~10을 순서대로 실행하므로 하네스 코드는 변경하지 않는다. 실행은 두 개이다.

- `classify data.ttl`, 종료 코드 0, `member` 행 9개(6.2절의 표).
- `check data.ttl`, 종료 코드 0, `anomaly_75`의 미정 행 하나.

| 데이터 | 분류 | 시험하는 내용 |
|---|---|---|
| `anomaly_71`(기록된 `EscalatedAnomaly`)에서 시작하는 그룹 | `press_71`, `press_72`의 `WatchedEquipment`, `anomaly_72`, `anomaly_73`의 `EscalatedAnomaly` | 네 단계가 필요한 전파이다. `anomaly_72`는 두 설비에 기록되어 그룹을 연결한다 |
| `press_74`와 `anomaly_74` | 두 클래스에 분류되지 않음 | 시작점이 없는 쌍은 최소 고정점에 포함되지 않는다 |
| `anomaly_75`의 미정 자리, 확정되지 않은 채움 | 분류되지 않음 | 미정 자리는 분류에 사용하지 않으며 `check`가 미정 행을 보고한다 |
| `anomaly_76`의 미정 자리, 확정된 채움 | `EscalatedAnomaly` | view의 채운 값으로 판정한다 |
| `anomaly_77`(기록된 `EscalatedAnomaly`, 확정된 사건이 종료) | `press_77`은 분류되지 않음 | 성립하지 않는 개체는 시작점이 되지 않는다 |

`check` 실행은 분류된 소속이 `check`의 결과를 변경하지 않음을 확인한다. 다만 제조 설비에는 정의된 클래스를 대상으로 하는 규칙이 없으므로 F18 자체는 3.6절의 `#guard`가 확인한다.

### 9.4 `evals/Statements.lean`과 관문 (S7)

- 추가하는 내용은 스케치 982~1128행이다. `ClassifyLevel` 절(장난감 스키마, 그래프, 증명)과 세 문장으로 구성되며, 기존 문장은 변경하지 않는다.
- `AC09_PARTS`의 2부를 `("classification", ("ac09_classify", "ac09_classified_fixpoint", "ac09_classified_least"))`로 바꾼다.
- 새 내용은 M7-2의 정의(`Graph.Classified`, `Graph.Derives`, `Graph.Closed`, `Graph.Entity`, `Classification.instances`)를 사용한다. M7-3의 정리(`Graph.mem_instances`, `Graph.classified_fixpoint`, `Graph.classified_least`)도 사용한다. 따라서 M7-1부터 M7-3이 완료될 때까지 `evals/Statements.lean`이 컴파일되지 않아 G3가 실패한다.
- G3를 요구하는 AC-05, AC-06, AC-07과 AC-09도 같은 기간 실패한다. 이 기준들의 사례는 계속 일치하며, M7-3이 완료되면 다시 통과한다. M6 설계 9.3절과 같은 상황이다.

### 9.5 기대 파일의 작성과 확인

네 사례의 기대 파일은 사례의 설계(각 실행이 만들어야 하는 행)에서 작성하였으며, leanonia의 출력을 복사하지 않았다. 그 후 스케치의 `M7.cli`가 출력한 JSON을 하네스의 `edge_runs`, `printed_rows`, `row_problems`로 비교하는 스크립트로 확인하였다. 스크립트는 `member` 행 종류를 9.1절과 같이 추가하였다. 다섯 실행이 모두 첫 비교에서 일치하였으므로 기대 파일과 스케치 모두 수정하지 않았다. 기대 행을 하나 제거하거나 종료 코드를 바꾸면 비교가 실패함도 확인하였다. 사례의 표와 JSON 출력은 스케치의 `expect`(1199~1362행)가 고정한다.

## 10. 작업 분할 (S8)

| 작업 | 새 모듈 | 변경하는 파일 | 끝 기준 |
|---|---|---|---|
| M7-1 하네스 | 없음 | `evals/run.py`, `evals/Statements.lean`, `classify/acyclic/`, `classify/mutual/`, `classify/multiple/`, `edge/07/`의 `data.ttl`과 `expected.txt`(사례는 `evals/cases/` 아래, 10개) | 하네스가 AC-11과 AC-10 사례 07의 실패(`classify is not a command`)를 보고한다. G3, AC-05~AC-07, AC-09는 9.4절과 같이 실패한다. 다른 결과는 변경되지 않는다 |
| M7-2 분류기와 출력 | `Leanonia/Classify.lean` | `Leanonia/Semantics.lean`, `Leanonia/Classify.lean`, `Leanonia.lean`, `Leanonia/Report.lean`, `Leanonia/Cli.lean`, `examples/plant/Plant.lean`, `examples/caffeine/Caffeine.lean`, `LeanoniaTest/Cli.lean`, `LeanoniaTest/Check.lean`(9개) | AC-11이 통과하고 AC-10 사례 07이 일치한다. `lake build`가 통과한다 |
| M7-3 정리 | `Leanonia/ClassifySound.lean` | `Leanonia/ClassifySound.lean`, `Leanonia.lean`(2개) | G3가 다시 통과하고 AC-09의 2부가 표준 공리만 사용한다. AC-05~AC-07이 다시 통과한다 |

각 작업은 위임 한 번으로 수행하며, 변경하는 파일은 10개 이하이고 새 모듈은 하나 이하이다. 작업별 세부는 다음과 같다.

- M7-1. `m7-samples/`의 사례를 `evals/cases/`로 복사하고, 9.1절의 행 종류와 9.2절의 `ac_classify`를 추가한다. `AC09_PARTS`의 2부와 `evals/Statements.lean`의 내용은 9.4절과 같다.
- M7-2. 1절의 모듈 대응에서 M7-2에 해당하는 선언을 옮긴다. `Report.table`, `Report.json`, `addImport`는 공통 함수를 사용하도록 수정하며 출력은 변경되지 않아야 한다. `LeanoniaTest/Cli.lean`은 사용법 줄을 수정하고 1364~1378행의 오류 출력을 추가한다. `LeanoniaTest/Check.lean`에는 `Line`, `Inspection`과 장난감 그래프의 `#guard`를 추가한다. `LeanoniaTest`는 `evals/Statements.lean`을 가져올 수 없으므로, 장난감 스키마와 그래프를 `LeanoniaTest/Check.lean`에 다시 작성한다(증명은 제외).
- M7-3. 137~557행의 증명을 옮긴다. 증명이 사용하는 기존 보조정리는 `mem_follow`, `hasType_build`, `mem_subjects_of_type`, `mem_subjects_of_cell`, `Graph.hasType_iff`이다. `Ontology.mem_contexts`와 `Util.mem_dedup`도 사용하며, 모두 `CheckSound.lean`이나 `ViewFast.lean`에 있다.

작업은 순서대로 진행한다. M7-2는 분류기와 출력을, M7-3은 증명만을 다루므로 M7-3이 지연되어도 AC-11과 사례 07은 완료된다. README, API 문서, 변경 내역은 M7에서 작성하지 않으며 M10에서 작성한다.

## 11. 이후 마일스톤에 미룬 결정

- M8. SHACL 내보내기는 정의식을 내보내지 않는다. F18에 의해 규칙의 대상은 기록된 타입과 하위 클래스이며, 이는 `sh:targetClass`의 의미와 같다. AC-09의 4부(일치 정리)는 규칙과 자리 상태의 범위이므로 정의식을 포함하지 않는다.
- M9. 질의 함수는 분류 없이 view를 읽는다. 분류된 소속이 필요한 사용자는 `Graph.classify`와 `Classification.has`, 또는 `classify d`를 사용한다. 질의가 분류를 포함하면 `classify`와 결과가 일치해야 하는 두 번째 경로가 생긴다.
- M10. README의 제한 사항에 다음을 기록한다(S9).
  - `classify`는 가져오기 진단과 알 수 없는 어휘를 출력하지 않는다. 데이터의 문제는 `check`가 보고하므로 `check`를 먼저 실행한다.
  - 정의식이 없는 클래스의 분류된 소속(분류된 클래스의 상위 클래스)은 출력하지 않는다.
  - 매우 긴 사슬의 `plus` 경로는 개체 수의 제곱에 비례한다. M2의 `follow`가 개체마다 폐포를 별도로 계산하기 때문이며, 설비 4,000대의 라인 하나에서 7 s이다(8.1절).
  - 정의식은 다른 맥락을 읽을 수 없다(3.4절).
