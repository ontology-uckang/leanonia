# M5 사건과 액션 설계

## 1. 범위

M5는 액션이 기록한 사건을 제출, 확정, 취소하는 연산과, 그 연산이 규칙을 보존한다는 정리를 제공한다. 구성은 다음과 같다.

- 사건 위반. 검사기는 규칙 위반과 함께 값과 미정 자리의 공존(SC5-2), 한 미정 자리에 대한 두 개 이상의 확정된 채움(SC5-3), 미정 자리가 받을 수 없는 채움(SC5-4), 확정과 취소가 모두 기록된 사건을 보고한다. `Dataset.Satisfies`는 규칙, 미정 자리, 사건의 세 필드를 가진 구조체가 된다.
- 연산. `Dataset.apply`가 제출, 확정, 취소의 세 단계를 수행하고 수락, 거부, 오류 중 하나를 반환한다. 수락된 단계는 `Dataset.append`로만 데이터셋을 만든다(SC3e, D4, D5).
- 국소 검사와 보존 정리. 단계가 변경한 현재 상태를 읽는 규칙만 판정하며, 국소 검사를 통과한 단계가 `Dataset.Satisfies`를 보존함을 증명한다(F19).
- 빠른 view. M1의 `Dataset.view`는 계산 시간이 사건 수의 제곱 이상으로 증가하므로, 색인을 사용하는 `Dataset.viewFast`와 `@[csimp]` 등식을 추가한다(U7).
- 명령. 예제 실행 파일에 `run` 명령을 추가한다(F2-3, F2-4). 실행 파일은 상태를 저장하지 않는다(I1, F3).

명세의 근거는 SC3e, F2-3, F2-4, SC5-2, SC5-3, SC5-4, F19, D4, D5, D9, U7, I1, F3, T9, F15, W5이다. 수용 기준은 AC-06, AC-09의 3부(보존), AC-10 사례 02~04, 관문 G3이다.

코드 스케치는 `m5-sketch.lean`이다. M4까지의 라이브러리와 예제 위에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m5-sketch.lean`으로 확인한다. 사용 예의 입력 파일과 제안하는 하네스 사례는 `m5-samples/`에 있다. 스케치에는 `sorry`와 경고가 없다. `#print axioms`는 21개 정리 모두에서 표준 공리(propext, Classical.choice, Quot.sound)만 출력한다.

스케치의 `Leanonia.M5` 이름공간은 라이브러리의 정의를 대체하는 정의와 이를 사용하는 새 정의(`LocalCheck`, `Step`, `Outcome` 등)를 포함한다. 대체하는 정의는 `Finding`, `Result`(저장소의 `Check.Result`), `check`, `report`, `cli` 등이다. `M5` 밖의 정의는 새 정의이다. 저장소에서는 모두 `M5.`을 제외한 이름을 사용한다. `M5.RulesHold`, `M5.VoidsAlone`, `M5.Satisfies`는 저장소에서 `Dataset` 이름공간에 둔다. 선언과 모듈의 대응은 다음과 같다(괄호 안은 작업).

- 9~99행 `Reads`부터 `Reads.touches`까지: `Leanonia/Submit.lean`(새 모듈, M5-4).
- 101~330행 프레임 보조정리(`Graph.Agree`, `Reach.frame`, `Satisfies_frame`, `agree_of_not_touches`): `Leanonia/Preserve.lean`(새 모듈, M5-5).
- 332~457행 `Dataset.committedFills`부터 `eventFindings_eq_nil_iff`까지: `Leanonia/Event.lean`(새 모듈, M5-2).
- 459~554행 `EventIndex`부터 두 등식 명제까지: `Leanonia/ViewFast.lean`(새 모듈, M5-3). 저장소에서는 두 명제를 `@[csimp]` 정리로 작성한다.
- 556~595행 `Slot.void?`와 `Check.Index.mixedSlots`: `Check.lean`. `Check.Index.mem_mixedSlots`: `CheckSound.lean`(M5-2).
- 597~764행(M5-2): `Finding`, `voidFinding`, `voidFindings`, `check`는 `Check.lean`에 둔다. `RulesHold`, `VoidsAlone`, `Satisfies`는 `Semantics.lean`, 정리는 `CheckSound.lean`에 둔다.
- 766~785행: 고정 정리 세 개가 새 의미에서 컴파일됨을 확인한다. `evals/Statements.lean`의 고정 문장은 변경하지 않는다.
- 787~880행: `LocalCheck`, `contextCheck`, `newVoidFindings`, `localCheck`는 `Submit.lean`(M5-4)에 둔다. `contextCheck_rules`부터 `localCheck_sound`까지는 `Preserve.lean`(M5-5)에 둔다.
- 881~1064행 `Step`부터 `apply_extends`까지: `Submit.lean`(M5-4). 이 중 `apply_preserves`는 `Preserve.lean`(M5-5)에 둔다.
- 1066~1103행: `evals/Statements.lean`에 추가할 문장과 의미 확인 예시(M5-1).
- 1105~1170행 `fillReasons`, `rows`, `report`: `Report.lean`(M5-2).
- 1172~1268행 `ChangeRow`부터 `stepReport`까지, 1389~1449행 `runTable`과 `runJson`: `Report.lean`(M5-4).
- 1269~1536행의 나머지(`StepSpec`, `parseRun`, `parseValue`, `toStep`, `runStep`, `usage`, `runCommand`, `cli`): `Cli.lean`(M5-4).
- 1540~1564행 `LibraryP`: 접두어 `lib`, `ex`를 추가한 도서관 온톨로지이다. M5-4에서 `examples/library/Library.lean`의 `Library.ontology`를 이와 같이 수정한다.
- 1566~1815행 `Usage`: 사용 예. 1817~1837행: `#print axioms`.

모듈의 가져오기 관계는 다음과 같다. `Event`는 `View`를, `Semantics`와 `ViewFast`는 `Event`를, `Check`는 `Semantics`와 `ViewFast`를 가져온다. `Submit`은 `Check`와 `Action`을, `Preserve`는 `Submit`과 `CheckSound`를 가져온다. `Report`는 M5-4에서 `Submit`을 추가로 가져온다.

## 2. arena 결과

후보 두 개가 국소 검사를 서로 다른 수준에서 설계하였다. 후보 1(방향 A, 개체 수준)은 단계가 변경한 칸과 타입에서 경로를 역방향으로 탐색하여, 판정이 바뀔 수 있는 (규칙, 개체) 쌍만 판정한다. 후보 2(방향 B, 규칙 수준)는 두 view의 차이와 규칙이 읽는 속성과 클래스를 비교하여 규칙을 선택하고, 선택한 규칙을 새 view의 모든 대상에서 판정한다. 교차 심사는 6개 기준의 합계를 22:24로 평가하고 후보 2를 기준으로 추천하였다. 주 대화의 채점 결과도 후보 2가 높았다(후보 1 24, 후보 2 25.5). 두 스케치는 오류 없이 컴파일되었으며, 후보 2의 `sorry` 두 개는 빠른 view의 등식에만 있었다.

| 기준 | 후보 1 | 후보 2 |
|---|---|---|
| 사건의 의미와 위반 | 4 | 4 |
| 보존 정리 | 4 | 5 |
| 국소 검사 | 4 | 3 |
| M1~M4와의 적합성 | 4 | 4 |
| 공개 범위와 사용성 | 3 | 4 |
| 하네스와 이후 마일스톤 | 3 | 4 |
| 합계 | 22 | 24 |

후보 2를 기준으로 선택한 이유는 다섯 가지다.

1. 보존 정리가 수락된 모든 단계(제출, 확정, 취소)를 다루며 정형성 가정이 없다. `localCheck_sound`는 임의의 두 데이터셋에서 성립한다. 후보 1의 정리는 확정과 취소를 다루었고, 제출에는 모든 번호가 이름을 가진다는 가정(`WellFormed`)이 필요하였다.
2. M1의 view 정의를 변경하지 않는다. H-RDF 5.5절과 같이 미정 자리를 가진 모든 자리의 범위를 확인한다.
3. `Dataset.Satisfies`가 구조체이므로 M6은 필드 하나를 추가한다.
4. 공개 연산이 `Dataset.apply` 하나이고 결과는 세 가지이다. 규칙 선택(`Rule.reads`와 view 차이의 비교)이 짧아 Lean을 처음 사용하는 독자도 읽을 수 있다(T9).
5. 하네스 파일이 있으며 스케치의 출력과 대조되었다. 빠른 view를 별도 작업으로 분리한 다섯 작업으로 구성된다.

후보 2의 약점은 SC5-2의 판정 위치(view), 첫 원인만 출력하는 오류, 두 가지 확정 방법, 속성의 지역 이름만 출력하는 JSON 변경 행이었다. 2.1절의 이식과 수정으로 보완하였다.

### 2.1 이식과 수정

| 항목 | 출처 | 내용 |
|---|---|---|
| S2 SC5-2의 판정 위치 | 후보 1 | 저장된 그래프에서 성립하는 개체의 한 자리가 미정 자리와 값을 함께 가지면 위반이다. 자리마다 `voidWithValue` 하나를 보고한다(4.2절) |
| S3 보고서의 규칙 이름 | 후보 1, 합성 | `void(<속성>)`, `fill-conflict`, `fill-type`, `status-conflict`를 사용한다. `fill-type`의 내용은 후보 1의 `fillReasons`로 모든 원인을 출력한다(4.3절) |
| S4 확정 방법 | 합성 | `--commit`과 `--abort`를 제거한다. 확정과 취소는 `commit <사건>`, `abort <사건>` 단계로만 수행한다(9.1절) |
| S5 JSON 변경 행 | 심사 | `run --json`의 `changes` 행에 속성 IRI를 출력한다. 타입 행은 `rdf:type`의 IRI를 출력한다(9.3절) |
| S6 오류 출력 | 심사 | 오류의 원인을 모두 한 줄씩 표준 오류에 출력한다. 후보 2는 첫 원인만 출력하였다 |
| S7 SC5-4의 판정 대상 | 두 후보 | 확정된 채움만 판정한다. H-RDF 5.5절의 질의와 다르므로 ASSUMED로 기록한다(3절) |
| S8 새 실패만 보고 | 후보 2 | 현재 데이터에 이미 있는 위반은 단계를 막지 않는다. ASSUMED로 기록한다(6.3절) |
| S9 개체 수준 제한 | 후보 1 | 이식하지 않는다(2.2절) |
| S10 빠른 view | 후보 2, 후보 1 | 별도 작업 M5-3으로 수행한다. 스케치는 등식을 명제로 정의하고, 증명 계획은 후보 1이 증명한 보조정리를 사용한다(8절) |
| S11 끝 기준 | 심사 | AC-10은 사례 05~07이 M6과 M7에서 추가되므로 M5에서 통과할 수 없다. 사례별 일치를 끝 기준으로 사용한다(12절) |
| S12 AC-10 대조 개체 | 후보 1 | 사례 03에 취소된 두 번째 채움, 사례 04에 받을 수 있는 채움을 추가한다. 두 개체는 위반을 만들지 않는다(10.2절) |
| S12 사례 02의 대조 개체 | 합성 | 확정된 사건이 채운 혼합 자리(위반)와 종료된 개체의 혼합 자리(위반 없음)를 추가하여 S2의 두 기준을 시험한다 |
| S13 반납의 실행 | 심사 | AC-06은 `ends`를 사용하지 않으므로 `Library.lean`에 반납의 제출과 확정을 `#guard`로 추가한다 |
| S14 예제의 접두어 | 두 후보 | `Library.ontology`에 `lib`과 `ex`를 추가하여 인수를 `ex:alice`로 작성한다. ASSUMED로 기록한다 |
| S15 취소의 국소 검사 | 후보 2 | 취소도 국소 검사를 수행한다. 후보 1의 `view_aborted`는 이식하지 않는다(2.2절) |

### 2.2 기각한 대안

- 후보 1의 개체 수준 제한(`Change`, `Dirty`, `Touch`, `Path.reverse`, `Index.back`, `rule_cover`). 새 실패만 보고하므로 후보 2의 국소 검사도 판정이 바뀐 쌍만 보고한다. 51,010개 개체와 사건 10,000개에서 국소 검사 170 ms 중 판정은 약 70 ms이다. 개체 수준 제한은 이 판정 시간만 감소시키며, 두 view와 두 색인의 계산과 차이 비교(약 100 ms)는 그대로이다. 그 대가로 독자가 학습해야 할 정의와 증명이 약 500행 증가한다(T9).
- 후보 1의 `Graph.admits` 변경(성립하는 자리만 범위를 확인). M1의 정의와 H-RDF 5.5절은 미정 자리를 가진 모든 자리를 확인한다. 후보 1은 미확정 기록이 view를 바꾸지 않도록 이 변경을 사용하였다. 본 설계는 제출할 때 실제로 반환하는 데이터셋도 국소 검사하므로(`kept`, 5.4절) 이 변경이 필요하지 않다.
- SC5-2를 view에서 판정하는 방식(후보 2). 미정 자리가 채워진 뒤에는 모순이 사라지고 두 번째 값으로 나타나므로 발견되지 않는다(4.2절).
- `--commit` 플래그. 확정 방법이 두 가지가 되므로 문법과 시험이 증가한다. 한 실행 안의 확정은 `--then commit <사건>`으로 작성할 수 있다.
- 취소할 때 국소 검사의 생략(후보 1의 `view_aborted`). 51,010개 개체에서 약 130 ms를 절약하지만 취소에 대한 별도의 보존 증명이 필요하다. 국소 검사를 수행하면 하나의 정리가 모든 단계를 다룬다.
- `iri`에 대한 정형성 가정(모든 번호가 이름을 가짐). 가정의 정의, `Records.build`와 `append`가 가정을 유지한다는 증명, 더 긴 고정 문장이 필요하다. 본 설계의 이름 표시(`Changes.names`)는 비교 한 번으로 같은 목적을 달성한다.
- 액션의 기록이 쓰는 속성만으로 규칙을 선택하는 방식. F19의 문구는 "액션이 기록하는 속성과 개체에 관련된 규칙"이다. 그러나 확정은 상태만 기록하고, 채움은 바뀌는 자리의 속성을 기록하지 않으며, 종료는 사라지는 사실을 언급하지 않는다. 확정의 효과를 알려면 view를 계산해야 하며, view의 차이는 액션이 기록한 속성을 모두 포함한다. 따라서 view의 차이로 선택하는 방식을 F19의 해석으로 사용한다.
- 새 실패만 보고하는 방식보다 엄격한 두 거부 규칙. 후보 1의 규칙(영향을 받는 쌍에서 실패가 있으면 거부)과 "현재 실패하며 내용이 바뀐 경우 거부"는 모두 가져온 데이터의 교정 액션을 거부한다. 회원이 대출 한도를 넘은 상태에서 반납하면 내용이 대출 4개에서 3개로 바뀌므로 두 규칙 모두 반납을 거부한다.

## 3. 사건 해석 (`Leanonia/View.lean`, `Leanonia/Event.lean`)

M1의 `isCommitted`, `live`, `fillOf?`, `Graph.isA`, `Graph.fits`, `Graph.admits`, `Dataset.admits`, `acceptedFill`, `Graph.resolve`는 변경하지 않는다. `viewFast`는 같은 `Graph.resolve`를 같은 두 함수로 호출한다. 기록에 따른 해석은 다음과 같다.

| 기록 | 현재 상태 | 보고 |
|---|---|---|
| 같은 상태를 두 번 기록함 | 한 번 기록한 것과 같다 | 없음 |
| 확정과 취소를 모두 기록함 | 사건은 효과가 없다(`isCommitted`가 거짓) | `status-conflict` 위반 |
| 미확정 또는 취소된 사건의 채움, 시작, 종료 | 효과가 없다. 시작한 사건이 모두 미확정이거나 취소된 개체는 성립하지 않는다 | 미정 자리는 미정 목록에 남는다 |
| 한 사건이 같은 개체를 시작하고 종료함 | 개체는 성립하지 않는다 | 없음. 연산은 이러한 기록을 거부한다 |
| 확정 후 취소 | 연산이 거부한다(종료 코드 2). 가져온 데이터에서는 두 상태가 모두 기록된 경우에 해당한다 | `status-conflict` 위반 |
| 확정된 두 사건이 한 미정 자리를 채움(SC5-3) | `fillOf?`가 `none`이므로 자리는 미정으로 남는다 | `fill-conflict` 위반과 미정 행 |
| 미정 자리가 받을 수 없는 확정된 채움(SC5-4) | `acceptedFill`이 `none`이므로 자리는 미정으로 남는다 | `fill-type` 위반과 미정 행 |
| 저장된 한 자리에 값과 미정 자리를 함께 기록함(SC5-2) | 값과 미정 자리가 함께 나타나며, 미정 자리가 채워지면 값이 두 개가 된다 | `void(<속성>)` 위반 |

확정 후 취소는 확정의 효과를 제거하지 않는다. 연산은 상태가 있는 사건의 확정과 취소를 거부하고, 두 상태를 모두 가진 데이터는 `EventsHold.statuses`를 위반한다. 확정된 효과를 되돌리려면 새 사건을 기록한다. 예를 들어 `return`은 대출을 종료하는 사건을 기록한다.

SC5-4는 확정된 채움만 판정한다(S7). 미확정 채움은 제출할 때(사건을 확정한 가정 상태)와 확정할 때 국소 검사가 판정하고, 취소된 채움은 현재 상태에 영향을 미치지 않는다. H-RDF 5.5절의 질의는 미확정과 취소된 사건의 채움도 나열한다. leanonia의 검사는 현재 상태에 대한 판정이므로 확정된 채움으로 제한하며, 이 차이를 decisions.tsv에 ASSUMED로 기록한다.

## 4. 사건 위반과 `Dataset.Satisfies`

### 4.1 사건 조건 (`Event.lean`)

`Dataset.eventFindings`는 확정과 취소가 모두 기록된 사건, 서로 다른 (사건, 값) 채움이 두 개 이상인 미정 자리, 하나뿐인 채움을 `Dataset.admits`가 거부하는 미정 자리를 기록 순서로 나열한다. `Dataset.EventsHold`는 세 조건(`statuses`, `fills`, `accepted`)의 구조체이다. `eventFindings_eq_nil_iff : d.eventFindings = [] ↔ d.EventsHold`는 스케치에 증명되어 있다.

### 4.2 값과 미정 자리의 공존(SC5-2)

`Dataset.VoidsAlone d`는 성립하는 개체가 어느 맥락의 저장된 그래프에서도 한 자리에 미정 자리와 채워진 값을 함께 가지지 않는다는 조건이다. 저장된 자리에서 판정하는 근거는 다음과 같다.

- 값과 미정 자리를 함께 기록한 자리는 기록 자체가 모순이다.
- view에서 판정하면 미정 자리가 채워진 뒤 모순이 사라지고 두 번째 값으로 나타난다. 사례 02의 `anomaly_22`가 이 경우이며, 저장된 자리에서 판정하므로 위반으로 보고된다.
- 기록은 추가만 하므로 저장된 모순은 영구적이다. 값과 `hrdf:Absent`를 함께 기록한 `consistent(p)` 위반도 같은 성격이다.
- 검사기는 현재 상태를 판정하므로 성립하는 개체만 판정한다. 사례 02의 `anomaly_23`은 종료된 개체이므로 보고되지 않는다.

`check`는 맥락마다 저장된 그래프의 `Check.Index`를 만들고, `Check.Index.mixedSlots`로 성립하는 개체의 혼합 자리를 계산한다. M2의 색인 보조정리(`mem_cellsAt`, `mem_voids`, `mem_subjects_of_cell`)를 사용하므로 `mem_mixedSlots`의 증명은 약 30행이다. 자리마다 `voidWithValue c e p voids values`를 하나 보고하며, `voids`와 `values`는 그 자리의 모든 미정 자리와 값이다. SC5-2는 `consistent`와 별도의 위반이므로 G3의 예시("`consistent`는 `.filled x`와 `.void 7`에서 성립한다")는 계속 참이다.

### 4.3 보고 행

| 위반 | 맥락 | 개체 | 규칙 | 내용 |
|---|---|---|---|---|
| SC5-2 | 자리의 맥락 | 자리를 가진 개체 | `void(<속성>)` | `void ex:next_7 together with ex:ann` |
| SC5-3 | `-` | 미정 자리 | `fill-conflict` | `2 committed events fill it: ex:ev_a (ex:ann), ex:ev_b (ex:ben)` |
| SC5-4 | `-` | 미정 자리 | `fill-type` | `ex:ev_k fills it with ex:carl: ex:carl is not in the current state; ex:loan_10 borrower needs Member` |
| 상태 충돌 | `-` | 사건 | `status-conflict` | `committed and aborted` |

`fill-type`의 원인은 세 종류이다. 값이 성립하지 않는 개체이면 `<값> is not in the current state`를 출력한다. 미정 자리의 허용 타입(`hrdf:accepts`)을 만족하지 않으면 `accepts <클래스> only`를 출력한다. 미정 자리를 가진 자리의 범위를 만족하지 않으면 `<개체> <속성> needs <범위>`를 출력한다. 모든 맥락의 원인을 중복 없이 `; `로 연결한다. `Graph.admits`와 같이 성립하지 않는 개체의 자리도 원인에 포함한다.

행은 보고서의 순서(맥락, 개체, 규칙 순위, 내용)로 정렬한다. SC5-2 행의 규칙 순위는 스키마의 모든 규칙 뒤이므로 같은 개체의 규칙 행 다음에 출력된다. 사건 행은 맥락 `-`이므로 모든 맥락 뒤에 출력되며, 알 수 없는 그래프의 어휘 행, M6의 대응 규칙 행과 같은 위치이다. 같은 개체의 사건 행은 `status-conflict`, `fill-conflict`, `fill-type`의 순서이다. JSON은 기존의 네 키(`context`, `entity`, `rule`, `detail`)를 사용하므로 하네스의 `printed_rows`를 변경하지 않는다. `check`의 종료 코드는 변경하지 않는다. 사건 위반이 있으면 1이다.

스케치의 사용 예는 도서관 스키마의 작은 데이터셋에서 네 위반을 출력한다. 다음은 SC5-2와 SC5-4의 출력이다. `loan_11`의 미정 자리는 확정된 사건이 채웠으나 저장된 자리가 모순이므로 보고되고, 종료된 `loan_12`는 보고되지 않는다.

```text
checked: 7 entities in 1 context (default)
violations: 2
  context  entity      rule            detail
  default  ex:loan_11  void(borrower)  void ex:next_11 together with ex:ann
  default  ex:loan_7   void(borrower)  void ex:next_7 together with ex:ann
pending: 1
  context  entity     void       detail
  default  ex:loan_7  ex:next_7  waiting for an event to fill borrower
checked: 7 entities in 1 context (default)
violations: 3
  context  entity      rule       detail
  -        ex:due_9    fill-type  ex:ev_d fills it with "next week": ex:loan_9 dueDate needs date
  -        ex:next_10  fill-type  ex:ev_k fills it with ex:carl: ex:carl is not in the current state; ex:loan_10 borrower needs Member
  -        ex:next_9   fill-type  ex:ev_c fills it with ex:book_7: accepts Member only; ex:loan_9 borrower needs Member
pending: 3
  context  entity      void        detail
  default  ex:loan_10  ex:next_10  waiting for an event to fill borrower
  default  ex:loan_9   ex:due_9    waiting for an event to fill dueDate
  default  ex:loan_9   ex:next_9   waiting for an event to fill borrower
```

### 4.4 의미

```lean
structure Dataset.Satisfies (d : Dataset O) : Prop where
  rules : d.RulesHold
  voids : d.VoidsAlone
  events : d.EventsHold
```

`rules`는 M2의 `Dataset.Satisfies`와 같은 본문(모든 맥락의 모든 규칙이 현재 상태에서 성립함)이다. 구조체를 사용하므로 M6은 필드 하나(`bindings`)를 추가하며, 구조체를 분해하는 증명은 필드 이름으로 접근하므로 변경되지 않는다.

저장소의 `check`는 M2의 규칙 위반, `voidFindings`, `eventFindings`를 차례로 연결한다. 스케치는 라이브러리를 변경할 수 없으므로 M2의 `check`를 호출하고 `Finding.ofCheck`로 변환하였다. 저장소에서는 `Finding`에 생성자 두 개를 추가하므로 이 변환이 필요하지 않다. `mem_check_rule`의 문장은 `.rule` 위반에 대한 M2의 `mem_check_violations`와 같다.

### 4.5 고정 문장이 약해지지 않는 이유

`ac09_check_sound`와 `ac09_check_settled`는 새 `Dataset.Satisfies`를 결론으로 가진다. 새 의미는 이전 의미를 `rules` 필드로 포함하고 두 부분을 추가하므로 두 문장은 강해진다. 스케치의 `rules_part_unchanged : M5.RulesHold d ↔ d.Satisfies`는 `Iff.rfl`로 증명되며, `RulesHold`의 본문이 M2의 의미와 같음을 보인다.

`ac09_check_complete`를 이전 의미로 유지하면 M5 이후 거짓이 된다. 모든 규칙을 만족하지만 한 미정 자리에 확정된 채움이 두 개인 데이터에서 `check`가 위반을 보고하기 때문이다. 새 의미에서 이 문장은 이전과 같이 "`check`가 위반을 찾지 않음"과 "데이터가 의미를 만족함"의 동치를 고정한다. 규칙 부분의 정확성은 `mem_check_rule`이 보장한다. G3의 예시는 `Test.Holds`와 `Graph.Satisfies`에 대한 것이며, M5는 이 둘을 변경하지 않는다.

`evals/Statements.lean`에 의미 확인 예시 네 개를 추가한다. 확정과 취소가 모두 기록된 사건, 한 미정 자리의 확정된 채움 두 개, `Dataset.admits`가 거부하는 채움, 성립하는 개체의 저장된 혼합 자리는 각각 `Dataset.Satisfies`를 거짓으로 만든다. 스케치 1079~1095행에 증명되어 있다.

## 5. 연산 (`Leanonia/Submit.lean`)

### 5.1 단계와 결과

```lean
inductive Step (O : Ontology) where
  | submit (action : Action O) (args : Args)
  | commit (event : IRI)
  | abort (event : IRI)

inductive Outcome (O : Ontology) where
  | accepted (after : Dataset O) (added : Records O) (checked : LocalCheck O)
  | rejected (tried : Dataset O) (added : Records O) (checked : LocalCheck O)
  | error (reasons : List String)

def Dataset.apply (d : Dataset O) : Step O → Outcome O
```

- `accepted`. `after = d.append added`이며 국소 검사의 위반 목록이 비어 있다.
- `rejected`. 기록을 추가하지 않는다. 검사한 데이터셋(`tried`)을 함께 반환하므로 거부 원인은 그 원인이 성립하는 상태에서 출력된다.
- `error`. 입력의 문제이다. `reasons`는 모든 원인을 포함한다(S6).

공개 연산은 `Dataset.apply` 하나이다. view의 차이 계산, 규칙 선택, 구조 검사는 이 함수 뒤에 있다. `localCheck`는 정리가 참조하고 M6이 확장하므로 공개한다.

### 5.2 인수 검사 (`checkArgs`)

액션을 실행하기 전에 인수를 검사하며 문제를 모두 수집한다.

- 모든 이름이 액션의 매개변수이다.
- 같은 이름을 두 번 사용하지 않는다.
- 누락된 매개변수가 없다.
- 각 값이 매개변수의 범위로 해석된다.
- 범위가 `.entity C`인 인수는 현재 상태의 기본 맥락에서 클래스 `C`의 개체를 지정한다.

명령줄은 텍스트를 먼저 값으로 변환하므로(`parseValue`) `Dataset.apply`는 타입이 있는 값만 받는다.

### 5.3 구조 검사 (`structural`)

액션이 반환한 기록을 검사하며 문제를 모두 수집한다. 오류 문구 앞에 액션의 이름을 붙인다.

- 상태를 기록하지 않는다. 상태는 확정과 취소만 기록한다.
- 사건을 하나 이상 기록한다.
- 사건 IRI는 새것이며 서로 다르다.
- 사건이 시작하는 개체는 새것이며 서로 다르다.
- 종료하는 개체는 현재 성립한다.
- 한 사건이 같은 개체를 시작하고 종료하지 않는다.
- 모든 채움은 열린 미정 자리(현재 상태의 미정 자리)를 지정한다.
- 모든 개체 기록은 사건이 시작하는 개체에 대한 것이다.
- `accepts`는 새 미정 자리만 선언한다.
- 새 기록이 가진 미정 자리는 새것이거나 열린 미정 자리이다.

이 검사에 의해 미확정 기록은 현재 상태를 바꾸지 않는다. 새 개체는 시작 사건이 확정될 때 성립하고, 채움은 사건이 확정될 때 적용되기 때문이다.

### 5.4 제출

`submit`은 인수 검사, 액션 실행, 구조 검사 후에 두 국소 검사를 수행한다.

- `condition := localCheck d (pending.append (commitAll r))`. 액션의 사건을 모두 확정한 가정 상태에서 검사한다. 이것이 제출 조건이며, `loan-limit`은 이 상태에서 위반될 수 있다.
- `kept := localCheck d pending`. 실제로 반환하는 데이터셋을 검사하며, 정리는 이 검사를 필요로 한다.

두 검사가 모두 위반을 찾지 않으면 수락한다. 출력하는 규칙은 `condition`의 규칙이다. 구조 검사에 의해 미확정 기록은 현재 상태를 바꾸지 않으므로, `kept`는 IRI를 읽는 규칙만 선택하고 일반적으로 위반을 찾지 않는다. 도서관 예제에는 이러한 규칙이 없고, 제조 설비 예제에는 `oneOf` 규칙이 하나 있다. `kept`를 유지하는 이유는 정리가 가정 상태가 아닌 반환된 데이터셋에 대한 것이기 때문이다.

### 5.5 확정과 취소 (`settle`)

- 사건은 기록되어 있어야 하며 상태가 없어야 한다. 그렇지 않으면 오류(`unknown event`, `already committed`, `already aborted`)이다. 반복된 확정은 입력의 실수이므로 오류로 처리하며, `accepted`는 상태가 추가되었음을 의미한다.
- `localCheck d (d.append [(event, status)])`를 현재 상태에서 다시 수행한다. 제출 후에 상태가 바뀌었을 수 있기 때문이다. 다른 확정이 같은 미정 자리를 채웠거나, 회원이 탈퇴하였거나, 한도에 도달한 경우이다.
- 미확정 사건의 취소는 view를 바꾸지 않으므로 규칙을 선택하지 않는다. 미정 자리와 사건 부분도 계산하며 새 위반은 생기지 않는다(S15).
- 단계 하나는 사건 하나를 확정하거나 취소한다(S4). 사건을 여러 개 기록하는 액션은 사건마다 단계를 사용하며, 중간 상태도 검사한다. 제출 조건은 액션의 사건을 동시에 확정한 상태에서 검사한다. 도서관 예제의 액션은 사건을 하나씩 기록한다(13절).

### 5.6 같은 미정 자리를 채우는 두 미확정 사건

두 제출은 각각 자신의 사건만 확정한 상태에서 검사되므로 모두 수락된다. 첫 확정은 수락되고, 두 번째 확정은 `fill-conflict`와 미정으로 돌아간 자리가 만드는 위반으로 거부된다. 사용자는 두 번째 사건을 취소한다. 스케치 1784행의 실행에서 4단계는 다음 원인으로 거부된다.

```text
reasons: 2
  context  entity          rule           detail
  default  ex:book_1       item-one-loan  2 values matching type Loan, at most 1 allowed
  -        ex:next_book_1  fill-conflict  2 committed events fill it: ex:ev_a (ex:bob), ex:ev_b (ex:carol)
```

## 6. 국소 검사 (`localCheck`)

### 6.1 규칙 선택

`Rule.reads`는 규칙이 읽는 속성, 클래스, IRI 여부를 반환한다. 속성은 대상, 경로의 모든 단계(`inv`, `seq`, `plus` 포함), `when` 조건에서 수집한다. 클래스는 대상, `isA`와 `fits` 값 시험, `is` 조건에서 수집하며 하위 클래스를 고려한다. IRI 여부는 `oneOf` 시험이 있을 때 참이다.

`Graph.changes g g' names`는 맥락마다 두 view의 차이를 계산한다. (주어, 칸) 행이 다른 속성, 타입이 있는 노드가 다른 클래스, 그리고 `d.names != d'.names`이다. `Reads.touches`가 참인 규칙을 선택한다.

차이로 선택하는 이유는 확정의 효과가 기록에 나타나지 않기 때문이다(2.2절). 채움은 그 미정 자리를 가진 모든 맥락의 모든 자리를 바꾸고, 개체의 시작과 종료는 그 개체의 모든 속성과 클래스의 행을 바꾼다. 선택은 개체가 아닌 속성과 클래스 단위이므로, `.inv .borrower`를 읽는 규칙은 어떤 `borrower` 행이 바뀌어도 선택된다. `Rule.reads`는 경로의 모든 속성을 수집하므로 도달 가능성을 계산하지 않으며, `plus` 경로의 길이와 무관하다. 채움이 `when` 조건의 성립 여부를 바꾸면 조건이 읽는 속성이 바뀌므로 규칙이 선택된다.

### 6.2 판정

선택한 규칙은 새 view의 모든 대상에서 `check`와 같은 `Check.Index`와 `Check.judge`로 판정한다. 따라서 `maxCount`, `minCount`(미정 자리는 값을 약속함), `consistent`(미정 자리를 무시함), `each`(채워진 값)는 M2의 의미를 유지한다.

### 6.3 새 실패만 보고(S8)

(규칙, 개체) 쌍의 실패는 같은 쌍이 이전 view에서 실패하지 않았을 때만 위반으로 보고한다. 이 규칙의 결과는 다음과 같다.

- 현재 데이터에 이미 있는 위반은 단계를 막지 않는다. 가져온 데이터에서 회원이 대출 한도를 넘은 상태이면 반납이 수락된다.
- 이미 실패하는 쌍은 단계가 상태를 악화시켜도 다시 보고하지 않는다. 대출 3개를 가진 회원(한도 2)의 네 번째 대출이 이 경우이다.

규칙을 만족하는 데이터에서는 모든 실패가 새 실패이므로 보존 정리는 같다. 정리는 만족하는 상태에서의 보존을 약속하며, 위반이 있는 가져온 데이터에서 교정 액션을 허용하기 위해 이 규칙을 사용한다. 명세에 없는 결정이므로 ASSUMED로 기록한다.

### 6.4 미정 자리와 사건 부분

- SC5-2. `newVoidFindings d d' c`는 `d'`의 저장된 그래프에서 혼합 자리를 계산하고, 같은 (맥락, 개체, 속성)이 `d`에서 혼합 자리가 아닌 것만 보고한다. `d`의 자리는 `d.live`로, `d'`의 자리는 `d'.live`로 판정한다.
- 사건. `d'.eventFindings` 중 `d.eventFindings`에 없는 것을 보고한다.

### 6.5 결과

`LocalCheck`는 판정한 규칙(맥락, 이름)의 목록 `rules`와 위반 목록 `findings`를 가진다. `findings`가 비어 있으면 검사를 통과한다. 명령의 `checked:` 줄은 `rules`를 출력한다. 도서관 데이터에서 대출의 확정은 규칙 23개 중 11개를 선택한다.

## 7. 보존 정리 (`Leanonia/Preserve.lean`)

### 7.1 고정할 문장

M5-1은 `evals/Statements.lean`에 다음 세 문장과 4.5절의 의미 확인 예시 네 개를 추가한다. 스케치는 같은 문장을 `M5.` 이름으로 작성하여 증명하였다(1066~1103행).

```lean
theorem ac09_preservation :
    ∀ (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
      (lc : LocalCheck O),
      d.Satisfies → d.apply step = .accepted d' r lc → d'.Satisfies :=
  fun _ d step d' r lc hs h => apply_preserves d step d' r lc hs h

theorem ac09_local_check :
    ∀ (O : Ontology) (d d' : Dataset O),
      d.Satisfies → (localCheck d d').findings = [] → d'.Satisfies :=
  fun _ d d' hs hf => localCheck_sound d d' hs hf

theorem ac06_prefix :
    ∀ (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
      (lc : LocalCheck O),
      d.apply step = .accepted d' r lc → d' = d.append r ∧ d.Extends d' :=
  fun _ d step d' r lc h => apply_extends d step d' r lc h
```

`Dataset.Extends`(M1)는 `d`의 이름, 두 그래프의 타입, 사실, 불일치, 허용 타입, 사건, 상태가 `d'`의 접두부임을 의미한다. 의미 확인 예시는 다음과 같다.

```lean
example (O : Ontology) (d : Dataset O) (ev : NodeId) (h1 : (ev, Status.committed) ∈ d.statuses)
    (h2 : (ev, Status.aborted) ∈ d.statuses) : ¬ d.Satisfies :=
  fun h => h.events.statuses ev h1 h2

example (O : Ontology) (d : Dataset O) (v : NodeId) (h : 2 ≤ (d.committedFills v).length) :
    ¬ d.Satisfies :=
  fun hs => absurd (hs.events.fills v) (by omega)

example (O : Ontology) (d : Dataset O) (v : NodeId) (x : Value NodeId) (h1 : d.fillOf? v = some x)
    (h2 : d.admits v x = false) : ¬ d.Satisfies :=
  fun hs => by simp [hs.events.accepted v x h1] at h2

example (O : Ontology) (d : Dataset O) (c : Context O.Aspect) (e : NodeId)
    (p : (O.schemaOf c).Property) (v : NodeId) (x : Value NodeId) (hl : d.live e = true)
    (hv : Slot.void v ∈ (d.graphs.get c).cells e p)
    (hx : Slot.filled x ∈ (d.graphs.get c).cells e p) : ¬ d.Satisfies :=
  fun hs => hs.voids c e p v x hl hv hx
```

### 7.2 증명 구조

스케치에 모든 증명이 있다.

1. 프레임 보조정리. 생성자마다 한 경우씩 증명한다. `Reach.frame`은 `prop`, `inv`, `seq`, `plusOne`, `plusMore`의 도출에 대한 귀납이므로 경로의 길이와 무관하다. `ValueTest.test_frame`(모든 값 시험), `When_frame`, `Targets_frame`, `Test.Holds_frame`(모든 `Test` 생성자)을 거쳐 `Holds_frame`과 `Satisfies_frame`을 얻는다. 규칙이 읽는 모든 속성의 칸, 모든 클래스의 `hasType`, IRI를 읽으면 `iri`가 같은 두 그래프에서 규칙의 참값은 같다.
2. `agree_of_not_touches`. 변경과 만나지 않는 규칙은 두 그래프에서 같은 값을 읽는다.
3. `contextCheck_rules`. 선택된 규칙이 새 view의 대상에서 실패하면 그 자리에서 `Check.judge`는 `some`이고, 이전 view에서는 가정에 의해 `none`이다(M2의 `judge_eq_none`). 따라서 그 실패는 위반으로 보고된다. 선택되지 않은 규칙은 프레임 보조정리에 의해 참값을 유지한다.
4. `newVoidFindings_sound`. `d'`의 혼합 자리가 `d`에서도 혼합 자리이면 `d.VoidsAlone`과 모순이고, 그렇지 않으면 보고된다.
5. 사건 부분. `d.eventFindings = []`이므로 `d'`의 사건 위반은 모두 보고되며, 보고가 없으면 `eventFindings_eq_nil_iff`로 `d'.EventsHold`를 얻는다.
6. `iri_eq_of_names`. 개체는 실행 중 번호로 식별되며(D9) `iri`는 `names`에 의존한다. 이름이 같으면 `d.iri = d'.iri`이고, 이름이 다르면 IRI를 읽는 규칙이 모두 선택된다.
7. `localCheck_sound`가 맥락마다 세 부분을 통합한다. `apply_accepted`는 수락된 결과가 `d.append r`이고 국소 검사의 위반이 없음을 보이며, `apply_preserves`가 이로부터 성립한다. `apply_extends`는 `apply_accepted`와 M1의 `append_extends`로 증명된다.

`ac09_local_check`는 임의의 두 데이터셋에서 정형성 가정 없이 성립한다. 이 문장이 공허하지 않음은 스케치 1675행의 `#guard`로 확인한다. 도서관 데이터에서 `check`는 위반을 찾지 않으므로 `check_sound`에 의해 `Satisfies`가 성립한다. 대출의 확정은 규칙 11개를 선택하여 위반 없이 수락되며, view의 `item`, `borrower`, `dueDate` 행이 확정 전후에 다르다. 커널은 `check`의 `HashMap` 코드를 계산할 수 없고 `native_decide`는 사용하지 않으므로 `#guard`로 확인한다.

### 7.3 M6의 확장

`Dataset.Satisfies`에 `bindings : d.BindingsHold`를 추가한다. `localCheck`에는 대응 규칙이 읽는 기본 맥락의 속성과 클래스로 대응 규칙을 선택하고 새 view에서 판정하는 부분을 추가하며, `localCheck_sound`에 그 경우를 추가한다. 고정 문장은 변경되지 않는다. 대응 규칙은 기본 맥락과 관점 맥락을 함께 읽으므로, 두 맥락의 그래프에 대한 프레임 보조정리가 필요하다. 이 보조정리는 M6에서 증명한다.

## 8. 빠른 view (`Leanonia/ViewFast.lean`)

M1의 view는 계산 시간이 사건 수의 제곱 이상으로 증가한다. 이 view를 사용하는 검사는 사건 2,000개에서 5.8 s, 3,000개에서 24.8 s였다(11절). M5는 연산마다 view를 여러 번 계산하므로 빠른 계산이 필요하다.

- `EventIndex.build`는 사건과 상태를 한 번 읽어 해시 집합(시작된 개체, 확정된 사건이 시작한 개체, 종료된 개체, 취소된 사건)과 미정 자리별 확정된 채움을 만든다. `filledVoids`는 기록 순서의 목록이다.
- `VoidIndex.build`는 그래프의 허용 타입, 각 미정 자리를 가진 자리의 범위, 타입을 미정 자리와 개체별로 분류한다.
- `Dataset.acceptedFills`는 채워진 모든 미정 자리의 수락된 채움을 한 번 계산하여 `HashMap`으로 저장한다.
- `Dataset.viewFast`는 모든 맥락에서 `Graph.resolve ix.live accepted.get?`이다. `Dataset.eventFindingsFast`는 같은 색인으로 사건 위반을 계산한다.

등식은 두 개이다. 스케치는 `sorry`를 사용하지 않기 위해 명제로 정의하였다(551~554행). M2의 `<이름>Statement` 관례를 따른다.

```lean
def Dataset.view_eq_viewFastStatement : Prop := @Dataset.view = @Dataset.viewFast
def Dataset.eventFindings_eq_fastStatement : Prop :=
  @Dataset.eventFindings = @Dataset.eventFindingsFast
```

저장소에서는 두 등식을 `@[csimp]` 정리 `Dataset.view_eq_viewFast`와 `Dataset.eventFindings_eq_fast`로 증명한다. 이 정리를 포함한 `ViewFast.lean`을 `Check.lean`이 가져오므로, 이후에 컴파일되는 함수(검사, 국소 검사, 연산, 명령)는 빠른 코드를 실행하고 증명은 명세 수준의 정의를 읽는다. `Util.group`, `Util.dedup`와 그 보조정리는 `ViewFast.lean`이 사용하므로 `Check.lean`과 `CheckSound.lean`에서 `ViewFast.lean`으로 이동한다.

증명 계획(약 150행)은 다음과 같다. 후보 1의 스케치(1690~1866행)는 비슷한 구조의 색인 `Interp`를 사용하며 다음 보조정리를 증명하였다. `Interp.aborted_contains`, `Interp.committed_contains`, `Interp.live_eq`, `Interp.committedFills_eq`이다. M5-3은 이 증명을 출발점으로 사용한다.

1. `EventIndex.live_eq : (EventIndex.build d).live = d.live`. `HashSet.contains_ofList`로 각 집합의 포함을 목록의 포함으로 변환한다. 후보 1의 `Interp.committed_contains`와 `Interp.live_eq`가 같은 방법이다.
2. `Util.group_getD`를 목록에 대한 귀납으로 증명하고, 이로부터 `EventIndex.committedFills_eq : (EventIndex.build d).committedFills v = d.committedFills v`를 얻는다. 후보 1의 `Interp.committedFills_eq`는 `HashMap`에 대한 접기로 같은 등식을 증명하였다.
3. `VoidIndex.admits_eq : (VoidIndex.build g).admits live v x = g.admits live v x`. 색인의 행은 저장된 행의 순서를 바꾼 것이고 `all`은 순서와 무관하므로 `Util.mem_group`으로 증명한다.
4. `Util.dedup_eq_eraseDups`를 접기의 불변식(`foldl_fresh_spec`)으로 증명한다. `filledVoids`가 목록으로 같아진다.
5. `acceptedFills`의 조회가 `acceptedFill`과 같음을 `HashMap.ofList`의 조회 보조정리로 증명한다. 키는 `filledVoids`에서 오므로 서로 다르다.
6. `Graph.resolve`와 `filterMap`의 합동으로 두 등식을 얻는다.

`eventFindingsFast`는 `eventFindings`와 같은 순서로 위반을 나열해야 한다. 목록의 등식이므로 해시 순서로 나열하면 등식이 성립하지 않는다. 스케치의 `eventFindingsFast`는 상태의 기록 순서로 상태 충돌을, `filledVoids`의 기록 순서로 채움 위반을 나열한다.

증명이 완성되기 전의 근거로, 스케치 1757행의 `#guard`는 13개 데이터셋에서 두 view의 모든 속성 행과 클래스 행, 두 사건 위반 목록이 같음을 확인한다. 도서관 데이터의 제출, 확정, 취소, 반납 전후와 네 사건 위반 데이터셋을 포함한다. 저장소에서는 `@[csimp]` 정리가 있으므로 같은 `#guard`가 빠른 코드끼리 비교하게 된다. 따라서 M5-3은 M1 정의로 작성한 기대 행을 `LeanoniaTest/View.lean`에 추가하였다.

측정 중에 확인한 성능 문제가 있다. 미정 자리 색인을 반환되는 클로저가 포착하는 `let`으로 작성하면 컴파일된 코드가 호출마다 색인을 다시 만든다. 사건 10,000개에서 `viewFast`가 3,131 ms, `check`가 4,670 ms였다. 수락된 채움을 데이터(`HashMap`)로 계산하면 4 ms로 감소하였다. `acceptedFills`가 함수를 반환하지 않고 `HashMap`을 반환하는 이유이다.

M5-3의 측정에서 보고 행의 비용도 확인하였다. `fill-conflict` 행은 M1 정의 `committedFills`를 호출하며, 이 정의는 사건마다 상태 기록 전체를 검색한다. 사건 30,005개와 채움 충돌 5개를 포함한 파일에서 검사가 6.4 s였고 그중 보고 단계가 5.3 s였다. 따라서 세 번째 `@[csimp]` 정리 `Dataset.committedFills_eq_fast`를 추가하였고(M5-3b), 같은 파일의 검사는 1.2 s로 감소하였다. 증명에는 2단계의 `EventIndex.committedFills_eq`를 사용한다.

## 9. 명령 (`Leanonia/Cli.lean`, `Leanonia/Report.lean`)

### 9.1 문법

```text
<exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json]

<step> ::= <action> [<name>=<value>]...
         | commit <event IRI>
         | abort <event IRI>
```

- 데이터는 앱의 Lean 데이터이거나 마지막 단계 뒤의 파일이다. 파일은 `check`와 같은 방식으로 가져온다.
- `<name>=<value>`는 매개변수의 범위에 따라 해석한다. 선언된 접두어나 절대 IRI(`entity`, `anyEntity`), `YYYY-MM-DD`, 정수, 소수, `true`와 `false`, 작성한 그대로의 문자열, `"<수> <단위>"` 형식의 수량이다.
- `--then`은 단계를 연결하며 실행은 첫 거부에서 정지한다.
- 실행 파일은 상태를 저장하지 않는다. 이전 실행에서 제출한 사건은 그 사건을 포함한 데이터 파일로 확정한다(`run commit ex:ev_x data.ttl`).
- `cli`는 이름이 `commit` 또는 `abort`인 액션을 가진 앱을 거부한다. 두 이름은 단계의 예약어이다. `check`는 M5의 보고서를 출력하며 `vocab`과 `quads`는 변경하지 않는다.

확정 방법은 `commit` 단계 하나이다(S4). 별도의 최상위 명령(`submit`, `commit`)을 사용하지 않는 이유는 저장소가 없기 때문이다. 제출 후의 확정은 미확정 기록을 작성한 파일이 필요하며, AC-06의 확정 사례가 실행 두 번이 된다. 단계를 연결하면 각 사례가 명령 하나이고, `run commit <사건> <파일>`로 이후의 확정도 수행할 수 있다.

### 9.2 AC-06의 네 실행

다음은 스케치 1765~1777행의 출력이다. 마지막 줄은 `#eval`이 출력하는 종료 코드이다.

확정. `run checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01 --then commit ex:ev_checkout_3`, Lean 데이터.

```text
step 1: checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01
result: accepted
checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), loan-limit, item-one-loan)
events: 1
  event             status   fills  begins     ends
  ex:ev_checkout_3  pending  -      ex:loan_3  -
changes: 0
step 2: commit ex:ev_checkout_3
result: accepted
checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), loan-limit, item-one-loan)
events: 1
  event             status     fills  begins     ends
  ex:ev_checkout_3  committed  -      ex:loan_3  -
changes: 4
  context  entity     slot      before  after
  default  ex:loan_3  type      -       lib:Loan
  default  ex:loan_3  item      -       ex:book_2
  default  ex:loan_3  borrower  -       ex:alice
  default  ex:loan_3  dueDate   -       2026-05-01
run: accepted, 2 steps
0
```

취소. 같은 제출 뒤에 `--then abort ex:ev_checkout_3`.

```text
step 1: checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01
result: accepted
checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), loan-limit, item-one-loan)
events: 1
  event             status   fills  begins     ends
  ex:ev_checkout_3  pending  -      ex:loan_3  -
changes: 0
step 2: abort ex:ev_checkout_3
result: accepted
checked: 0 rules
events: 1
  event             status   fills  begins     ends
  ex:ev_checkout_3  aborted  -      ex:loan_3  -
changes: 0
run: accepted, 2 steps
0
```

대출 한도 초과에 의한 거부. `run checkout event=ex:ev_checkout_5 loan=ex:loan_5 member=ex:alice item=ex:book_2 due=2026-06-01 data.ttl`. `ac06/data.ttl`에서 Alice는 이미 `loan_6`과 `loan_7`을 가진다.

```text
step 1: checkout event=ex:ev_checkout_5 loan=ex:loan_5 member=ex:alice item=ex:book_2 due=2026-06-01
result: rejected
checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), loan-limit, item-one-loan)
events: 1
  event             status    fills  begins     ends
  ex:ev_checkout_5  rejected  -      ex:loan_5  -
reasons: 1
  context  entity    rule        detail
  default  ex:alice  loan-limit  a member may hold at most 2 loans (3 values, at most 2 allowed)
run: rejected at step 1 of 1
1
```

공유된 미정 자리. `run handOver event=ex:ev_handover_2 loan=ex:loan_2 reservation=ex:reservation_1 member=ex:bob due=2026-04-01 --then commit ex:ev_handover_2 data.ttl`. 채움 하나가 예약의 `recipient`와 새 대출의 `borrower`를 함께 변경한다.

```text
step 1: handOver event=ex:ev_handover_2 loan=ex:loan_2 reservation=ex:reservation_1 member=ex:bob due=2026-04-01
result: accepted
checked: 14 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), slot(recipient), consistent(recipient), range(recipient), loan-limit, item-one-loan)
events: 1
  event             status   fills                     begins     ends
  ex:ev_handover_2  pending  ex:next_book_1 := ex:bob  ex:loan_2  -
changes: 0
step 2: commit ex:ev_handover_2
result: accepted
checked: 14 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), slot(recipient), consistent(recipient), range(recipient), loan-limit, item-one-loan)
events: 1
  event             status     fills                     begins     ends
  ex:ev_handover_2  committed  ex:next_book_1 := ex:bob  ex:loan_2  -
changes: 5
  context  entity            slot       before               after
  default  ex:loan_2         type       -                    lib:Loan
  default  ex:loan_2         item       -                    ex:book_1
  default  ex:loan_2         borrower   -                    ex:bob
  default  ex:loan_2         dueDate    -                    2026-04-01
  default  ex:reservation_1  recipient  void ex:next_book_1  ex:bob
run: accepted, 2 steps
0
```

사건 상태 열은 단계 후의 상태(`pending`, `committed`, `aborted`)이다. 거부된 제출의 사건은 기록되지 않으므로 `rejected`로 출력한다. 거부된 확정의 사건은 `pending`으로 남는다. 변경 행은 한 개체의 한 자리를 단계 전후의 view에서 비교한다. 표는 속성의 짧은 이름을 출력하고, `type` 행은 클래스를 나열한다.

반납(`return`)은 AC-06에 포함되지 않으므로 스케치 1781행에서 제출과 확정을 실행한다(S13). 확정 후 `loan_2`의 `type`, `item`, `borrower`, `dueDate`가 view에서 사라지며, 1653행의 `#guard`는 저장된 타입과 사실, 사건과 상태의 기록이 유지됨을 확인한다. M5-4는 같은 확인을 `examples/library/Library.lean`에 추가한다.

### 9.3 JSON

`--json`은 객체 하나를 출력하며 IRI는 항상 절대 IRI이다. 거부된 실행의 출력은 다음과 같다.

```json
{
  "steps": [
  {
    "step": "checkout",
    "arguments": [{"name": "event", "value": "http://example.org/library/data#ev_checkout_5"}, {"name": "loan", "value": "http://example.org/library/data#loan_5"}, {"name": "member", "value": "http://example.org/library/data#alice"}, {"name": "item", "value": "http://example.org/library/data#book_2"}, {"name": "due", "value": "2026-06-01"}],
    "result": "rejected",
    "rules": [{"context": "default", "rule": "slot(item)"}, {"context": "default", "rule": "consistent(item)"}, {"context": "default", "rule": "range(item)"}, {"context": "default", "rule": "slot(borrower)"}, {"context": "default", "rule": "consistent(borrower)"}, {"context": "default", "rule": "range(borrower)"}, {"context": "default", "rule": "slot(dueDate)"}, {"context": "default", "rule": "consistent(dueDate)"}, {"context": "default", "rule": "range(dueDate)"}, {"context": "default", "rule": "loan-limit"}, {"context": "default", "rule": "item-one-loan"}],
    "events": [{"event": "http://example.org/library/data#ev_checkout_5", "status": "rejected", "fills": [], "begins": ["http://example.org/library/data#loan_5"], "ends": []}],
    "changes": [],
    "reasons": [{"context": "default", "entity": "http://example.org/library/data#alice", "rule": "loan-limit", "detail": "a member may hold at most 2 loans (3 values, at most 2 allowed)"}]
  }
  ],
  "result": "rejected"
}
```

형태는 `{"steps": [step], "result"}`이다. `step`의 키는 `step`, `arguments`, `result`, `rules`, `events`, `changes`, `reasons`이다. `arguments`의 행은 `name`, `value`, `rules`의 행은 `context`, `rule`이다. `events`의 행은 `event`, `status`, `fills`, `begins`, `ends`이다. `changes`의 행은 `context`, `entity`, `property`, `before`, `after`이다. `property`는 속성의 절대 IRI이며 타입 행은 `http://www.w3.org/1999/02/22-rdf-syntax-ns#type`이다(S5). `check --json`의 미정 행이 속성 IRI를 출력하는 것과 같은 방식이며, 표의 `slot` 열은 짧은 이름을 유지한다. `reasons`의 행은 `check`의 위반 행과 같은 네 필드이다.

### 9.4 종료 코드와 오류

종료 코드는 모든 단계가 수락되면 0, 단계가 거부되면 1, 입력 오류이면 2이다. 입력 오류는 사용법, 알 수 없는 액션, 인수, 액션 자체의 오류, 기록의 구조 문제, 알 수 없거나 이미 상태가 있는 사건, 읽을 수 없는 파일이다. 오류는 표준 오류에 원인마다 한 줄씩 출력하며 표준 출력에는 아무것도 출력하지 않는다(S6). 문법 오류는 원인 한 줄과 사용법을 출력한다. 스케치 1791~1807행의 출력은 다음과 같다.

```text
missing argument due
argument member: http://example.org/library/data#book_1 is not a Member in the current state
2
checkout: event http://example.org/library/data#ev_reserve_1 already exists
checkout: http://example.org/library/data#loan_2 already exists; an event begins only new entities
2
argument member: "alice" is not an IRI (use a declared prefix or an absolute IRI)
argument due: "May" is not a date (YYYY-MM-DD)
2
unknown action lend; library has checkout, handOver, return
2
event http://example.org/library/data#ev_reserve_2 is already aborted
2
unknown option --commit
usage: ...
2
```

## 10. 하네스(M5-1)의 형식

### 10.1 AC-06

- 사례 폴더 `evals/cases/ac06/`에 `expected.txt`(실행 네 개)와 `data.ttl`(한도 초과와 공유된 미정 자리의 실행이 사용)을 둔다. 확정과 취소의 실행은 Lean 데이터에서 시작한다. 내용은 `m5-samples/ac06/`이다.
- 새 `ac-06` 검사는 G1을 요구한다. 사례 폴더에서 `.lake/build/bin/library(.exe)`를 실행하며, 인수는 `run` 줄을 공백으로 나눈 것에 `--json`을 추가한 것이다.
- 비교 대상은 종료 코드와 다음 행의 다중집합이며, 모두 정확히 일치해야 한다. `step`(단계 번호, 이름, 결과), `event`(단계, 사건 IRI, 상태, 채움, 시작, 종료), `change`(단계, 맥락, 개체, 속성 IRI, 이전, 이후), `reason`(단계, 맥락, 개체, 규칙)이다. 채움은 `void=value`를 `, `로 연결하며 없으면 `-`이다. `change`의 칸은 `, `로 연결하며 미정 자리는 `void <IRI>`, 없음은 `-`이다. `reason`의 내용은 위반 행과 같이 비교하지 않는다.
- `rule` 행(단계, 맥락, 규칙)은 그 단계가 판정한 규칙에 포함되어야 한다. 판정한 규칙의 전체 목록은 규칙 선택의 세부에 의존하므로 포함 관계만 확인한다.
- `#print axioms Statements.ac06_prefix`가 표준 공리만 출력해야 한다.

기대 파일은 사례의 설계(확정, 취소, 한도 초과 거부, 공유된 채움이 만들어야 하는 행)에서 작성하였다. 그 후 스케치의 JSON 출력과 비교하는 스크립트로 확인하였으며, 네 실행이 모두 일치하였다.

### 10.2 AC-10 사례 02~04

`evals/cases/edge/02`, `03`, `04`에 제조 설비 어휘의 `data.ttl`과 `expected.txt`를 둔다. 기존 `ac_edge`가 제조 설비 실행 파일로 실행하므로 하네스 코드는 변경하지 않는다. 세 사례 모두 종료 코드 1이다.

| 사례 | 위반과 미정 행 | 대조 개체(위반 없음) |
|---|---|---|
| 02(SC5-2) | `anomaly_21`의 `void(vibration)`과 미정 행, `anomaly_22`의 `void(vibration)`(미정 자리는 확정된 채움으로 해소됨) | `anomaly_23`: 종료된 개체의 혼합 자리 |
| 03(SC5-3) | `vibration_31`의 `fill-conflict`와 미정 행 | `vibration_33`: 확정된 채움과 취소된 두 번째 채움. 미정 행도 없다 |
| 04(SC5-4) | `equipment_41`(Equipment만 받는데 Anomaly로 채움)과 `vibration_42`(수량 자리를 문자열로 채움)의 `fill-type`, 미정 행 두 개 | `equipment_44`: 받을 수 있는 채움. 미정 행도 없다 |

사례 02의 `consistent(vibration)`은 미정 자리를 무시하므로 위반이 아니다. 대조 개체는 S2와 S12의 판정 기준을 시험한다. 이 기준을 잘못 구현하면 대조 개체가 위반이나 미정 행을 만들어 사례가 실패한다. 세 사례의 기대 파일도 사례의 설계에서 작성하고 스케치의 출력과 비교하여 일치를 확인하였다.

### 10.3 정리와 관문

- `evals/Statements.lean`에 7.1절의 세 문장과 의미 확인 예시 네 개를 추가한다.
- `AC09_PARTS`의 3부를 `("preservation", ("ac09_preservation", "ac09_local_check"))`로 변경한다.
- `Statements.lean`은 M5-5에서 `apply_preserves`가 추가될 때까지 컴파일되지 않는다. 따라서 M2-1과 같이 G3와 AC-09는 M5-1 이후 M5-5가 완료될 때까지 실패한다.
- 도서관 예제의 기록과 RDF 파일은 변경하지 않는다. `library.ttl`과 `library.jsonld`는 계속 `Library.records`로 가져오므로 `LeanoniaTest/Import.lean`은 영향을 받지 않는다. `Library.ontology`에 추가하는 접두어(S14)는 기록이 아니다. 그 결과 도서관 실행 파일의 `check` 표가 짧은 IRI를 출력한다. JSON은 변경되지 않으며 `LeanoniaTest/Cli.lean`은 자체 온톨로지를 사용한다.

## 11. 성능

두 후보가 각각 측정하였다. 단위는 ms이다.

후보 2의 측정. 907660a의 `Leanonia/` 사본과 후보 2 스케치의 1~6절을 포함한 별도의 Lake 프로젝트를 `lake build`로 빌드하고, Windows 11에서 실행 파일로 측정하였다. 데이터는 Lean 기록으로 생성하여 `Records.build`로 만들었다(RDF 가져오기 없음). 회원마다 자료와 대출이 하나씩 있고, 대출을 시작하는 확정 사건, 시작과 종료가 모두 확정된 대출, 대출과 예약이 공유하는 미정 자리(허용 타입 Member)와 그 채움, 대출되지 않은 자료 10개로 구성된다. 연산마다 `IO.monoMsNow`로 한 번 측정하였으며 반복 측정의 차이는 약 10%였다. "이전 검사"는 M1의 view를 사용하는 도서관의 `check`이다.

| 개체 | 사건 | 생성 | 검사 | view | 제출 | 확정 | 취소 | 국소 검사 | 거부된 제출 | 이전 검사 |
|---|---|---|---|---|---|---|---|---|---|---|
| 3,310 | 400 | 1 | 7 | 0 | 16 | 8 | 6 | 8 | 15 | 66 |
| 9,760 | 1,000 | 3 | 19 | 2 | 46 | 23 | 17 | 23 | 46 | 863 |
| 7,510 | 2,000 | 3 | 16 | 2 | 41 | 20 | 17 | 20 | 41 | 5,764 |
| 12,010 | 3,000 | 5 | 26 | 2 | 71 | 35 | 26 | 33 | 69 | 24,759 |
| 13,510 | 10,000 | 10 | 37 | 4 | 103 | 49 | 41 | 47 | 102 | 측정하지 않음 |
| 48,010 | 5,000 | 19 | 110 | 7 | 280 | 148 | 108 | 142 | 293 | 측정하지 않음 |
| 51,010 | 10,000 | 24 | 124 | 10 | 340 | 172 | 133 | 170 | 341 | 측정하지 않음 |
| 60,010 | 30,000 | 38 | 181 | 19 | 515 | 257 | 205 | 251 | 531 | 측정하지 않음 |

51,010개 개체와 사건 10,000개에서 구성 요소의 시간은 view 10 ms, `Check.Index.build` 23 ms, 같은 view에 대한 `Graph.changes` 18 ms, `eventFindings` 7 ms였다. 확정의 국소 검사는 두 view와 두 색인의 계산과 차이 비교에 약 100 ms, 선택한 규칙의 판정에 약 70 ms를 사용하였다.

후보 1의 측정. 별도의 `bench` 프로젝트를 컴파일하여 Windows 11 노트북에서 연산마다 한 번 측정하였다(`IO.monoMsNow`). 개체 n개는 회원 n/5, 자료 2n/5, 대출 n/5, 미정 자리를 가진 예약 n/5이다. 사건 e개는 대출을 시작하는 사건 e/2, 대출을 종료하는 사건 e/4, 미정 자리를 채우는 사건 e/4이며 20번째 사건마다 취소하였다. "view"는 기본 그래프의 타입과 채워진 사실을 계산하는 시간이고, "확정"은 새 대출 하나의 국소 검사이다. 명세는 M1의 정의, 빠른 계산은 색인을 사용한 정의이다.

| 개체 | 사건 | view(명세) | view(빠른) | 검사(명세) | 검사(빠른) | 확정(명세) | 확정(빠른) | 확정 후 전체 검사 |
|---|---|---|---|---|---|---|---|---|
| 2,000 | 200 | 133 | 0 | 265 | 13 | 278 | 2 | 12 |
| 5,000 | 500 | 1,957 | 1 | 3,855 | 26 | 4,014 | 6 | 30 |
| 10,000 | 1,000 | 16,335 | 1 | 36,651 | 55 | 34,289 | 11 | 62 |
| 50,000 | 1,000 | 측정하지 않음 | 9 | 측정하지 않음 | 283 | 측정하지 않음 | 65 | 358 |
| 50,000 | 10,000 | 측정하지 않음 | 12 | 측정하지 않음 | 262 | 측정하지 않음 | 195 | 460 |

후보 1의 두 번째 측정은 첫 측정과 10% 이내에서 일치하였다(50,000개 개체와 사건 10,000개의 확정 후 전체 검사 507 ms). 두 측정 모두 M1의 view가 사건 수에 대해 제곱 이상으로 증가함을 보이며, 빠른 view가 필요하다는 판단의 근거이다. 후보 2의 국소 검사는 측정한 범위에서 전체 검사의 1.1~1.4배이고, 제출은 가정 상태와 실제 상태를 모두 검사하므로 약 2.7배이다. 60,010개 개체와 사건 30,000개에서 제출은 0.5 s이므로 U7(수천~수만 개 개체)의 범위에서 사용할 수 있는 것으로 판단된다.

S2에 의해 `check`는 맥락마다 저장된 그래프의 색인을 하나 더 만들고, 국소 검사는 두 개를 더 만든다. 51,010개 개체에서 색인 하나는 약 23 ms이므로 검사는 약 150 ms, 국소 검사는 약 215 ms로 추정한다. 이 값은 측정하지 않았으며 M5-2와 M5-4에서 측정한다. 증가가 크면 미정 자리를 가진 사실만 색인하도록 `mixedSlots`를 변경하며, `mem_mixedSlots`의 문장은 유지한다.

## 12. 작업 분할

| 작업 | 새 모듈 | 변경하는 파일 | 끝 기준 |
|---|---|---|---|
| M5-1 하네스 | 없음 | `evals/run.py`, `evals/Statements.lean`, `ac06/`의 두 파일, `edge/02~04`의 `data.ttl`과 `expected.txt`(사례는 `evals/cases/` 아래, 10개) | 하네스가 구현 전의 AC-06, AC-09, AC-10 사례 02~04, G3의 실패를 보고한다 |
| M5-2 사건 위반 | `Event.lean` | `Event`, `Semantics`, `Check`, `CheckSound`, `Report`, `Leanonia.lean`, `LeanoniaTest/Check.lean`(7개) | `--only ac-10`에서 사례 02~04가 일치하고 01, 08, 09, 10이 계속 일치한다 |
| M5-3 빠른 view | `ViewFast.lean` | `ViewFast`, `Check`, `CheckSound`, `Leanonia.lean`, `LeanoniaTest/View.lean`(5개) | 두 `@[csimp]` 정리가 표준 공리만 사용하고 `--only ac-04`, `ac-05`가 계속 통과한다 |
| M5-4 연산과 `run` | `Submit.lean` | `Submit`, `Report`, `Cli`, `Leanonia.lean`, `examples/library/Library.lean`, `LeanoniaTest/Action.lean`, `LeanoniaTest/Cli.lean`(7개) | `--only ac-06`에서 네 실행이 일치한다. `ac06_prefix`의 공리 확인은 M5-5가 완료될 때까지 실패한다 |
| M5-5 보존 정리 | `Preserve.lean` | `Preserve`, `Leanonia.lean`(2개) | G3와 AC-06이 통과하고 AC-09의 3부가 표준 공리만 사용한다 |

각 작업은 위임 한 번으로 수행하며, 변경하는 파일은 10개 이하이고 새 모듈은 하나 이하이다. 작업별 세부는 다음과 같다.

- M5-1. `m5-samples/`의 사례를 `evals/cases/`로 복사하고 10절의 검사를 추가한다.
- M5-2. `Semantics.lean`은 `Dataset.RulesHold`(M2의 본문), `Dataset.VoidsAlone`, 구조체 `Dataset.Satisfies`를 정의한다. `Check.lean`은 `Finding`의 두 생성자, `Slot.void?`, `mixedSlots`, `voidFinding`, `voidFindings`, `check`를 추가한다. `CheckSound.lean`은 `mem_mixedSlots`, `mem_check_rule`, `mem_check_void`, `mem_check_event`와 세 정리를 증명한다. `Report.lean`은 새 위반의 행과 `fillReasons`를 추가한다. `LeanoniaTest/Check.lean`의 `dueDates` 사례에 `fill-type` 행을 추가하고, 사건 위반마다 사례를 추가한다.
- M5-3. `Util.group`, `Util.dedup`와 그 보조정리를 `ViewFast.lean`으로 이동하고, `Check.lean`이 `ViewFast.lean`을 가져온다.
- M5-4. `Library.ontology`에 접두어를 추가하고(S14), AC-06의 네 결과와 반납(S13)을 `Dataset.apply`로 실행하는 `#guard`를 `Library.lean`에 추가한다. `Action.lean`과 D1의 타입은 변경하지 않는다.
- M5-5. 스케치의 프레임 보조정리(101~330행), 국소 검사의 정리(821~879행), `apply_preserves`(1053행)를 옮긴다.

M5-2의 끝 기준이 AC-10 전체의 통과가 아닌 이유는 `ac_edge`가 사례 01~10을 모두 요구하고 사례 05~07이 M6과 M7에서 추가되기 때문이다. AC-10 전체는 M7까지 실패한다. 작업은 순서대로 진행한다. M5-3과 M5-4는 모두 `Leanonia.lean`의 모듈 목록을 변경하므로 병렬로 진행하지 않는다. M5-3의 증명이 완성되지 않아도 M5-4와 M5-5는 M1의 view로 동작하며 속도만 감소한다.

## 13. 이후 마일스톤에 미룬 결정

- M6. `Dataset.Satisfies`에 `bindings`를 추가하고, 국소 검사에 대응 규칙의 선택과 판정을 추가한다(7.3절). 기본 맥락과 관점 맥락을 함께 읽는 대응 규칙의 프레임 보조정리를 증명한다. AC-10 사례 05~07은 M6과 M7에서 추가한다.
- M8. SHACL 내보내기와 일치 정리는 `Finding.rule`에 대응한다. SC5-2와 사건 위반은 별도의 생성자이므로 일치 정리의 범위를 생성자로 제한할 수 있다. 이 위반을 SPARQL 제약으로 내보낼지, 내보낸다면 H-RDF 5.5절과 같이 미확정과 취소된 채움을 포함할지(S7)는 M8에서 결정한다.
- M10. README의 제한 사항에 다음을 기록한다.
  - 새 실패만 보고하는 국소 검사(S8)와 확정된 채움에 한정한 SC5-4(S7).
  - 사건마다 하나의 확정 단계(S4). 사건을 여러 개 기록하는 액션은 중간 상태에서 거부될 수 있다.
  - 기록을 저장하지 않는 `run`.
  - 공백을 포함하므로 따옴표가 필요한 수량 인수(`"2.5 MilliM-PER-SEC"`). 하네스의 `run` 줄은 공백으로 나누므로 수량 인수를 시험할 수 없다.
  - 미확정 사건이 이미 채우는 미정 자리에 대한 제출의 수락. 두 번째 확정에서 거부된다.
  - 취소에도 국소 검사를 수행하는 비용(S15). 사건 10,000개와 51,010개 개체에서 133 ms이다.
- 범위 밖. `run`이 추가한 기록을 N-Quads로 출력하여 새 상태를 저장하는 기능은 F2에 없으므로 M5에서 제공하지 않는다.
