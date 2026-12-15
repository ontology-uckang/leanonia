# M6 맥락과 대응 규칙 설계

## 1. 범위

M6은 관점 맥락 사이의 대응 규칙에 의미를 부여하고, 검사기, 보고서, 국소 검사, 보존 정리에 대응 규칙을 추가한다. 구성은 다음과 같다.

- 의미. 대응 규칙은 활성 조건이 성립하는 기본 맥락의 개체가 두 관점 클래스에 함께 속하거나 함께 속하지 않아야 함을 의미한다(SC3g). 활성 여부는 저장하지 않고 현재 기본 맥락의 사실에서 계산한다(SC3h). `Dataset.Satisfies`에 필드 `bindings`를 추가한다.
- 판정과 보고. `check`는 대응 규칙의 위반을 맥락 `-`의 행으로 보고한다. 제조 설비 예제의 `plant check`는 `anomaly_80`(80.0 ℃, Hazard만 있음)의 한 행을 보고하며, 이는 마일스톤 6의 완료 조건이다.
- 다른 맥락의 어휘(SC5-5). 가져오기가 발견한 다른 맥락의 어휘를 `vocabulary` 위반 행으로 보고한다. SC5-6은 구성에 의해 성립한다.
- 국소 검사와 보존 정리. 단계가 변경한 세 그래프로 대응 규칙을 선택하여 판정하고, 국소 검사를 통과한 단계가 대응 규칙을 포함한 `Dataset.Satisfies`를 보존함을 증명한다(F19).

명세의 근거는 SC3f, SC3g, SC3h, SC5-5, SC5-6, SC5-8, F19, F2-5, F2-10, D1, D4, D9, U7, I1, T9, F15, W5이다. 수용 기준은 AC-07, AC-09의 3부(보존), AC-10 사례 05와 06, 관문 G3이다. D1의 `Binding`과 `Ontology.bindings`는 변경하지 않는다. 제조 설비 예제의 대응 규칙 두 개(`examples/plant/Plant.lean` 157~160행)를 그대로 사용한다.

코드 스케치는 `m6-sketch.lean`이다. M5까지의 라이브러리와 예제 위에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m6-sketch.lean`으로 확인한다. 스케치에는 `sorry`, 경고, 주석이 없다. 출력은 `#print axioms` 18줄뿐이며, 모든 정리가 표준 공리(propext, Classical.choice, Quot.sound) 이내이다. 사용 예의 출력은 `#guard`와 `expect`(출력이 다르면 오류를 발생시키는 `IO` 함수)로 고정하였으므로, 출력이 바뀌면 컴파일이 실패한다. 사용 예의 입력 파일과 제안하는 하네스 사례는 `m6-samples/`에 있다.

스케치의 `M6` 이름공간은 라이브러리의 정의를 대체하는 정의를 포함한다. 대체하는 정의는 `Satisfies`, `Finding`, `check`, `LocalCheck`, `localCheck`, `submit`, `settle`, `apply`, `rows`, `addImport`, `stepReport`이다. `M6` 밖의 정의는 새 정의이며 라이브러리의 이름을 사용한다. 저장소에서는 `M6.`을 제외한 이름을 사용하고, `M6.Satisfies`는 `Dataset.Satisfies`가 된다.

스케치에만 있는 연결도 있다. `M6.Finding.old`는 M5의 `Finding`을 감싸는 생성자이며, 저장소에서는 `Finding`에 생성자 `binding` 하나를 추가한다. `M6.Result`, `M6.reportOf`, `check_violations`, `check_pending`, `localCheck_findings`는 스케치가 M5의 정의와 정리를 재사용하기 위한 것이며 저장소에 옮기지 않는다. `submit`, `settle`, `apply`, `apply_accepted`, `apply_extends`(263~336행)는 `M6.localCheck`를 호출하기 위해 복사한 것이며, 저장소에서는 본문을 변경하지 않는다. 선언과 모듈의 대응은 다음과 같다(괄호 안은 작업).

- 8행 `Bind`, 20~36행 `Graphs.Active`, `Graphs.Binds`, `Dataset.Active`, `Dataset.BindingsHold`: `Leanonia/Semantics.lean`(M6-3).
- 10~18행 `Schema.mem_supers_self`, `Schema.isSubclass_self`: `CheckSound.lean`(M6-3). 두 정리는 `Graph.typed_iff`의 증명에서만 사용한다.
- 38~47행 `Graph.members`, `Check.bindingFailures`: `Check.lean`(M6-3).
- 49~107행 `Graph.members_contains`, `Graph.typed_iff`, `Check.mem_bindingFailures`, `Check.not_mem_bindingFailures`: `CheckSound.lean`(M6-3). 이 보조정리가 사용하는 `Graph.hasType_iff`를 `Preserve.lean`에서 `CheckSound.lean`으로 이동한다. `Preserve.lean`은 `CheckSound.lean`을 가져오므로 기존 사용처는 변경되지 않는다.
- 116~120행 `Satisfies`: `Semantics.lean`의 `Dataset.Satisfies`에 필드 `bindings`를 추가한다(M6-3).
- 122~124행 `Finding`: `Check.lean`의 `Finding`에 생성자 `binding`을 추가한다(M6-3).
- 131~146행 `bindingFindings`, `check`: `Check.lean`(M6-3). 저장소의 `check`는 5.2절의 형태로 작성한다.
- 154~199행 `bindingFindings_eq_nil_iff`, `mem_check_binding`, `check_sound`, `check_complete`, `check_settled`: `CheckSound.lean`(M6-3).
- 205~217행 `Binding.baseReads`, `Reads.ofClass`, `Binding.touched`: `Submit.lean`(M6-4).
- 226~256행 `LocalCheck`, `bindingCheck`, `localCheck`: `Submit.lean`. M6-3은 모든 대응 규칙을 선택하는 형태, M6-4는 `Binding.touched`로 선택하는 형태를 작성한다(7.5절).
- 342~369행 `Graphs.Binds_frame`, `Binding.agree_of_not_touched`: `Preserve.lean`(M6-4).
- 378~428행 `bindingCheck_sound`, `localCheck_preserves_rules_voids_events`, `localCheck_sound`, `apply_preserves`: `Preserve.lean`(M6-3). `bindingCheck_sound`의 선택되지 않은 경우는 M6-4에서 추가한다.
- 434~440행 `Condition.show`, 449~490행 `rows`, 540~551행 `stepReport`: `Report.lean`(M6-3). `rows`의 대응 규칙 경우는 저장소의 `rows`에 사건 경우와 함께 추가한다(5.4절).
- 496~538행 `addImport`: `Report.lean`(M6-2).
- 555~791행 `Statements`: `evals/Statements.lean`(M6-1). 558~587행은 기존 고정 문장 여섯 개가 새 정의에서 컴파일됨을 확인하는 사본이며, 저장소의 문장은 변경하지 않는다. 589~789행을 추가한다.
- 793~1031행 `Usage`: 사용 예. 867~885행의 표와 JSON은 `LeanoniaTest/Report.lean`의 `plantReport`가 고정한다(S3). 818~851행의 기록과 991~1015행의 `#guard`는 `examples/plant/Plant.lean`으로 옮긴다(991~1007행은 M6-3, 1009~1015행은 M6-4). 898~981행은 하네스 사례의 출력이다. 1033~1050행: `#print axioms`.

새 모듈은 없으며 모듈의 가져오기 관계도 변경하지 않는다. 각 내용은 그 역할을 이미 수행하는 모듈에 추가한다. 의미는 `Semantics`, 판정은 `Check`, 판정의 정리는 `CheckSound`, 선택은 `Submit`, 프레임 보조정리와 보존 정리는 `Preserve`, 보고 행은 `Report`에 둔다.

## 2. arena 결과

후보 두 개가 대응 규칙의 판정 방식을 서로 다르게 설계하였다. 후보 1(방향 A, 직접 판정)은 대응 규칙의 의미를 술어 하나(`Graphs.Binds`)로 정의하고, 이를 직접 판정하는 함수와 세 그래프에 대한 프레임 보조정리를 작성하였다. 후보 2(방향 B, 재사용)는 대응 규칙을 합성 스키마(`bindingSchema`)의 그래프에 대한 규칙 두 개로 변환하여, M2의 판정과 M5의 선택 및 프레임 보조정리를 그대로 사용하였다.

교차 심사는 6개 기준의 합계를 27:22로 평가하고 후보 1을 기준으로 추천하였다. 주 대화가 심사 결과를 읽기 전에 채점한 합계도 후보 1이 높았다(28:23). 두 스케치는 오류, 경고, `sorry` 없이 컴파일되었으며, 출력한 공리는 모두 표준 공리였다.

| 기준 | 심사(후보 1) | 심사(후보 2) | 주 대화(후보 1) | 주 대화(후보 2) |
|---|---|---|---|---|
| 대응 규칙의 의미 | 5 | 4 | 5 | 4 |
| SC5-5와 SC5-6 | 4 | 4 | 4 | 4 |
| 국소 검사와 보존 정리 | 5 | 4 | 5 | 4 |
| M1~M5와의 적합성 | 5 | 3 | 5 | 4 |
| 공개 범위와 사용성 | 4 | 3 | 5 | 3 |
| 하네스, 성능, 이후 마일스톤 | 4 | 4 | 4 | 4 |
| 합계 | 27 | 22 | 28 | 23 |

후보 1을 기준으로 선택한 이유는 다섯 가지다.

1. 의미가 SC3g의 문구("기본 맥락의 개체")를 그대로 따른다. 활성 여부는 기본 view의 클래스와 `Graph.When`으로 정의하고, 판정 대상은 기본 view에 클래스가 있는 개체이다.
2. 프레임 보조정리가 기본 맥락의 조건과 두 관점의 소속에 대한 것이며, M5 설계 7.3절이 계획한 확장과 같다.
3. 새 모듈과 소속의 두 번째 표현이 없다. M5의 `Reads`, `Graph.Agree`, `Graph.When_frame`, `Graph.agree_of_not_touches`를 그래프마다 재사용한다.
4. 대응 규칙을 선택하지 않는 확정은 51,003개 개체에서 M5보다 약 41 ms 증가한다. 후보 2는 모든 단계에서 활성 여부를 계산하므로 확정이 약 44% 증가한다.
5. 단계의 결과가 사용 예에서 고정되어 있어, 결과가 바뀌면 스케치가 컴파일되지 않는다.

후보 1의 약점은 고정 문장이 약해지지 않는다는 논증이 문장으로만 제시된 점, AC-07 하네스가 AC-07에 없는 미정 행과 실행 파일을 비교한 점, 스케치의 `check`가 view를 다시 계산한 점이었다. 2.1절의 이식과 수정으로 보완하였다.

### 2.1 이식과 수정

| 항목 | 출처 | 내용 |
|---|---|---|
| S1 약해지지 않음의 형식화 | 후보 2 | M5의 세 필드에 대한 예시 두 개를 `evals/Statements.lean`에 추가한다. 라이브러리는 국소 검사의 M5 부분을 정리 `localCheck_preserves_rules_voids_events` 하나로 유지한다(4.3절) |
| S2 AC-07 하네스 | 후보 2, 심사 | 규칙이 `binding(DefectCause ~ Hazard)`인 위반 행의 다중집합만 정확히 비교하며, 종료 코드와 미정 행은 비교하지 않는다(9.1절) |
| S3 시험 파일 | 후보 2, 심사 | `LeanoniaTest/Check.lean` 18행과 `LeanoniaTest/Report.lean` 448~460행에 `anomaly_80` 행을 추가하고, M6-3의 파일 목록에 포함한다(10절) |
| S4 작업 분할 | 후보 2 | SC5-5를 대응 규칙보다 먼저 별도 작업(M6-2)으로 수행한다. 대응 규칙은 모두 판정하는 단계(M6-3)와 선택하는 단계(M6-4)로 나눈다(10절) |
| S5 단계 시나리오 | 후보 1 | 단계의 결과를 하네스의 실행 파일이 아닌 `Plant.lean`의 `#guard`로 고정한다(7.6절) |
| S6 AC-07 데이터 | 후보 1, 후보 2 | 후보 1의 사례에 185.0 DEG_F의 Hazard와 안전 그래프에만 기록된 Hazard를 추가한다(9.1절) |
| S7 맥락 `-`의 순위 | 심사 | 대응 규칙의 행을 `rows`의 사건 행과 같은 `match`에서 만든다. 맥락 `-`의 모든 순위가 한 곳에 있다(5.4절) |
| S8 `inLeft : Bool` | 후보 1 | `Finding.binding`은 왼쪽 클래스의 소속을 `Bool` 필드 하나로 가진다. 후보 2의 `Side` 타입은 사용하지 않는다(5.4절) |
| S9 M10의 제한 | 심사 | `not` 조건, `run`의 가져오기 진단, 실행 보고서의 규칙 목록 비교를 README의 제한으로 기록한다(11절) |
| S10 AC-07 문장의 수준 | 심사 | 노드 번호와 IRI 이름의 수준에서 문장을 유지한다(4.2절) |
| S11 성능 | 후보 1 | `check`는 이미 계산한 view에서 대응 규칙을 판정하고, 국소 검사는 대응 규칙을 선택한 경우에만 기본 맥락의 색인을 만든다(8절) |
| S12 M7의 주의 | 심사 | 대응 규칙의 소속은 관점 그래프의 타입 행만 읽는다. M7의 분류가 소속을 추가하면 규칙과 대응 규칙의 `Reads`를 함께 확장한다(11절) |

### 2.2 기각한 대안

- 후보 2의 대응 규칙 그래프(`Class := Empty`인 `bindingSchema`, `Side`, `Binding.rule`, `Binding.graph`, 연결 보조정리). 검사기 안에서만 사용하는 소속의 두 번째 표현이며, 처음 읽는 독자가 학습할 이름이 증가한다(T9). 선택이 모든 단계에서 활성 여부를 계산하므로 확정이 약 44% 증가한다. 정확한 선택(60 ℃의 Hazard는 대응 규칙을 선택하지 않음)의 이점은 이 비용보다 작다.
- 관점 그래프에만 있는 개체의 판정(후보 2). SC3g의 "기본 맥락의 개체"보다 범위가 크다(3.2절).
- 다른 관점의 어휘만 위반으로 보고하는 SC5-5와 규칙 이름 `foreign-vocabulary`(후보 2). 관점 그래프의 기본 맥락 어휘는 선언된 어휘인데 알 수 없는 어휘로 보고된다. 새 규칙 이름은 하네스와 독자가 학습할 행의 종류를 증가시킨다.
- `Graph.satisfies_of_no_new_failure`(후보 2). M5의 `contextCheck_rules`와 같은 논증을 다시 진술한다.
- AC-07 문장의 가정 `d.names = d'.names`(후보 2). 이름 표는 `d.iri`보다 구현 세부에 가깝다.
- AC-07 하네스에서 미정 행과 실행 파일을 비교하는 방식(후보 1). AC-07의 검사 방법에 없는 항목이며, 단계의 결과는 S5의 `#guard`가 고정한다.
- 후보 1 스케치의 `check`가 view를 다시 계산하는 방식. 51,003개 개체에서 약 90 ms가 증가한다(8절).
- 국소 검사가 대응 규칙을 선택하지 않은 경우에도 기본 맥락의 색인 두 개를 만드는 방식(후보 1 스케치). 두 색인은 51,003개 개체에서 약 65 ms이다.
- 3값 활성 여부(미정인 대응 규칙). `Binds`에 미정 경우, 미정 행의 종류, `check_settled`의 조건이 추가된다. 미정 자리의 행이 이미 같은 상태를 보고하므로 얻는 것이 없다(3.5절).
- 모든 노드 번호, 또는 어느 그래프에서든 타입이 있는 개체의 판정. 기본 맥락의 기록이 없는 개체를 기본 맥락의 조건으로 판정하게 되며, SC3g의 범위를 초과한다.
- 조건의 클래스만 포함하는 `baseReads`. 개체의 시작과 종료는 판정 대상을 바꾸지만 조건이 읽는 행을 바꾸지 않을 수 있으므로 `Binds_frame`이 성립하지 않는다(7.1절).
- `--strict-vocabulary`에서만 SC5-5를 위반으로 보고하는 방식. SC5-5는 조건 없이 위반으로 정하고 있다.

## 3. 대응 규칙의 의미 (`Leanonia/Semantics.lean`)

```lean
abbrev Bind (O : Ontology) := Binding O.base O.Aspect O.schema

def Graphs.Active (gs : Graphs O) (iri : NodeId → IRI) (b : Bind O) (e : NodeId) : Prop :=
  (∃ c, gs.base.hasType e c = true) ∧ gs.base.When iri b.when e

def Graphs.Binds (gs : Graphs O) (iri : NodeId → IRI) (b : Bind O) (e : NodeId) : Prop :=
  gs.Active iri b e →
    (gs.aspects b.left).hasType e b.leftClass = (gs.aspects b.right).hasType e b.rightClass

def Dataset.Active (d : Dataset O) (b : Bind O) (e : NodeId) : Prop :=
  d.view.Active d.iri b e

def Dataset.BindingsHold (d : Dataset O) : Prop :=
  ∀ b ∈ O.bindings, ∀ e, d.view.Binds d.iri b e
```

### 3.1 활성 조건

활성 조건은 M2의 `Graph.When`으로 현재 기본 view에서 판정한다. `Graph.When`은 M2 설계 3.4절의 2값 의미이며, 조건은 채워진 값만 확인한다. 활성 여부는 기록하지 않으므로, 확정된 사건이 기본 맥락의 사실을 바꾸면 활성 여부도 함께 바뀐다(SC3h). 조건이 `.always`인 대응 규칙은 기본 맥락의 모든 개체에서 활성이다. 조건은 경로(`inv`, `seq`, `plus`)를 사용할 수 있으며, 규칙의 `when`과 같은 의미를 가진다.

### 3.2 판정하는 개체

판정 대상은 기본 view에 클래스가 하나 이상 있는 개체이다. view는 성립하는 개체만 포함하므로 시작되지 않았거나 종료된 개체는 판정하지 않는다. 관점 그래프에만 기록된 개체는 기본 맥락의 개체가 아니므로 어떤 대응 규칙도 판정하지 않는다. SC3g는 대응 규칙을 "기본 맥락의 개체"에 대한 조건으로 정하며, 기본 맥락의 기록이 없는 개체에는 활성 조건이 읽을 사실이 없다. 이러한 개체를 위반으로 보고하려면 대응 규칙의 의미 밖에 새 규칙이 필요하다.

### 3.3 대칭과 하위 클래스

`Binds`는 두 `Bool`의 동치이므로 대칭이다. 왼쪽 클래스에만 속한 개체와 오른쪽 클래스에만 속한 개체가 모두 위반이다(SC3g). 소속은 `Graph.hasType`으로 판정하므로 하위 클래스도 포함한다. 스케치의 `BindingLevel` 예시(756~761행)에서 오른쪽 클래스의 하위 클래스 `ySub`에 속한 개체는 대응 규칙을 만족하고, 오른쪽에만 속한 개체는 위반이다.

### 3.4 자리 상태와 활성 여부

제조 설비의 `binding(DefectCause ~ Hazard)`(조건 `temperature >= 80.0 DEG_C`)에서 기본 맥락의 온도 자리에 따른 판정은 다음과 같다. 스케치의 `BindingLevel` 예시(735~754행)가 기록 없음을 제외한 각 경우를 증명한다. 기록 없음의 경우는 `Graphs.Active`의 첫 조건(기본 맥락의 클래스)에 의해 판정 대상에서 제외된다.

| 기본 맥락의 온도 | 활성 여부 | 보고 |
|---|---|---|
| 80.0 DEG_C 이상의 채워진 값 | 활성 | 두 소속이 다르면 대응 규칙 위반 |
| 80.0 DEG_C 미만의 채워진 값(79.9) | 비활성 | 없음 |
| 다른 단위의 값(185.0 DEG_F) | 비활성. 단위를 변환하지 않는다(SC5-8) | `unit(temperature)` 위반 |
| 미정 자리 | 비활성 | 기본 맥락의 미정 행. 채움을 확정할 때 국소 검사가 대응 규칙을 판정한다 |
| `unknown` | 비활성 | 없음 |
| `absent` | 비활성 | 없음 |
| 기본 맥락의 기록 없음 | 판정 대상이 아니다 | 없음 |

### 3.5 대응 규칙은 미정이 되지 않는다

온도가 미정 자리인 개체에서 대응 규칙은 비활성이며 미정 행을 추가하지 않는다. 미정 자리는 이미 `waiting for an event to fill temperature` 행으로 보고된다. 채움이 확정되면 국소 검사가 대응 규칙을 판정하고, 채움이 대응 규칙을 활성화하여 위반이 생기면 단계를 거부한다(7.6절의 `ev_77`). 3값 활성 여부를 사용하면 같은 미정 자리에 대해 미정 행이 두 개가 되고, `Binds`, 보고 행, `check_settled`에 미정 경우가 추가된다. 사용자가 얻는 정보는 같으므로 2값 의미를 사용한다.

## 4. `Dataset.Satisfies`와 고정 문장

### 4.1 의미

```lean
structure Dataset.Satisfies (d : Dataset O) : Prop where
  rules : d.RulesHold
  voids : d.VoidsAlone
  events : d.EventsHold
  bindings : d.BindingsHold
```

M5 설계 7.3절의 계획과 같이 필드 하나를 추가한다. 필드 이름으로 접근하는 증명은 변경되지 않는다. 구조체를 만드는 증명(`check_sound`, `localCheck_sound`)은 네 번째 필드를 추가로 증명한다. 다른 맥락의 어휘(SC5-5)는 필드가 아니다. 그 이유는 6.3절에 설명한다.

### 4.2 AC-07의 문장

```lean
theorem ac07_activation :
    ∀ (O : Ontology) (d d' : Dataset O), d.view.base = d'.view.base → d.iri = d'.iri →
      ∀ (b : Binding O.base O.Aspect O.schema) (e : NodeId), d.Active b e ↔ d'.Active b e :=
  fun _ d d' hbase hiri _ _ => by simp only [Dataset.Active, Graphs.Active, hbase, hiri]
```

EVAL의 "기본 맥락이 같은 두 데이터셋"은 현재 기본 그래프와 IRI 이름이 같은 두 데이터셋으로 해석한다. 조건은 `oneOf` 시험으로 IRI를 비교할 수 있으므로 이름도 같아야 한다. 문장은 `Dataset.view`, `Dataset.iri`, `Dataset.Active`만 사용하며 색인과 검사기를 언급하지 않는다.

증명은 정의를 전개하는 것이므로, 문장이 공허하지 않음은 의미 확인 예시로 보인다.

- `active_iff`와 `not_active_unless_filled`(707~733행)는 `Active`가 "같은 단위로 채워진 80 이상의 값"과 동치임을 보인다. 3.4절의 각 경우가 이 두 정리에서 성립한다.
- `withY`와 `withoutY`(763~787행)는 기본 view와 `iri`가 같고 두 데이터셋에서 모두 활성이지만, 하나만 `BindingsHold`를 만족한다. 활성 여부는 기본 맥락만의 함수이며 만족 여부는 그렇지 않다.
- `Generic` 절의 두 예시(594~608행)는 활성인 대응 규칙에서 한쪽 클래스에만 속한 개체가 `Satisfies`를 거짓으로 만듦을 보인다. 왼쪽과 오른쪽 경우가 각각 하나이다.

문장은 다른 고정 문장과 같이 노드 번호와 IRI 이름의 수준에서 작성한다(S10). 고정 문장은 모두 `d.view`에 대해 진술한다(M1 설계 6절). 번호 매김이 다르고 IRI로 같은 사실을 가진 두 데이터셋에 대한 문장은 `Graph.When`의 이름 변경 보조정리가 필요하다. 이 보조정리는 `inv`, `seq`, `plus` 경로의 도달 관계를 번호 변경에 대해 증명해야 하므로 M6에서 작성하지 않는다.

### 4.3 기존 고정 문장이 약해지지 않는 이유(S1)

기존 고정 문장 여섯 개의 본문은 변경하지 않는다. 스케치 558~587행은 같은 문장을 `M6.` 이름으로 작성하여 컴파일됨을 확인한다.

`ac09_check_sound`, `ac09_check_complete`, `ac09_check_settled`는 양쪽에 같은 조건이 추가된다. `violations = []`는 대응 규칙의 위반이 없음도 의미하고, `Satisfies`는 `BindingsHold`도 요구한다. 따라서 세 문장은 명세의 더 많은 부분을 보장한다.

`ac09_preservation`과 `ac09_local_check`에서는 새 조건이 가정과 결론을 함께 강화한다. 문장만으로는 M5의 보장이 유지되는지 알 수 없으므로, `evals/Statements.lean`의 `BindingLevel` 절에 다음 두 예시를 추가한다(스케치 612~620행).

```lean
example (O : Ontology) (d : Dataset O) (h : O.bindings = []) :
    d.Satisfies ↔ d.RulesHold ∧ d.VoidsAlone ∧ d.EventsHold :=
  ⟨fun hs => ⟨hs.rules, hs.voids, hs.events⟩,
   fun hs => ⟨hs.1, hs.2.1, hs.2.2, fun b hb => absurd hb (by simp [h])⟩⟩

example (O : Ontology) (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (hs : d.RulesHold ∧ d.VoidsAlone ∧ d.EventsHold)
    (h : d.apply step = .accepted d' r lc) : d'.RulesHold ∧ d'.VoidsAlone ∧ d'.EventsHold :=
  localCheck_preserves_rules_voids_events d d' hs (apply_accepted d step d' r lc h).2
```

첫 예시는 대응 규칙이 없는 온톨로지(도서관, 카페인 HPLC)에서 모든 고정 문장이 M5의 문장과 같음을 보인다. 두 번째 예시는 데이터가 대응 규칙을 위반하더라도 수락된 단계가 M5의 세 필드를 보존함을 보인다. 가정에 `BindingsHold`가 없으므로 M5의 보장은 대응 규칙과 무관하게 유지된다.

두 번째 예시가 사용하는 라이브러리 정리는 다음과 같다(스케치 411~416행).

```lean
theorem localCheck_preserves_rules_voids_events (d d' : Dataset O)
    (hs : d.RulesHold ∧ d.VoidsAlone ∧ d.EventsHold) (hf : (localCheck d d').findings = []) :
    d'.RulesHold ∧ d'.VoidsAlone ∧ d'.EventsHold
```

저장소에서는 M5의 `localCheck_sound`의 증명이 이 정리의 증명이 된다. M5의 증명은 `hs.rules`, `hs.voids`, `hs.events`만 사용하므로, 이를 `hs.1`, `hs.2.1`, `hs.2.2`로 수정하고 `hf`의 분해에 대응 규칙 부분을 추가한다. M5 증명의 사본은 만들지 않는다. 스케치는 라이브러리를 변경할 수 없으므로 M5의 `localCheck_sound`를 호출하여 같은 정리를 얻는다.

## 5. 판정과 보고 행 (`Check.lean`, `CheckSound.lean`, `Report.lean`)

### 5.1 판정

```lean
def Graph.members (g : Graph S) (c : S.Class) : Std.HashSet NodeId :=
  Std.HashSet.ofList (g.types.filterMap fun (n, k) => if S.isSubclass k c then some n else none)

def Check.bindingFailures (base : Check.Index O.base) (gs : Graphs O) (iri : NodeId → IRI)
    (b : Bind O) : List (NodeId × Bool) :=
  let left := (gs.aspects b.left).members b.leftClass
  let right := (gs.aspects b.right).members b.rightClass
  (Util.dedup (gs.base.types.map (·.1))).filterMap fun e =>
    let inLeft := left.contains e
    if inLeft != right.contains e && base.when iri b.when e then some (e, inLeft) else none
```

`Graph.members`는 클래스와 그 하위 클래스에 속한 노드의 집합이다. `bindingFailures`는 기본 view에 타입이 있는 개체마다 두 소속을 비교하고, 다를 때만 기본 맥락 색인의 `when`으로 조건을 판정한다. 결과의 `Bool`은 왼쪽 클래스의 소속이며 보고 행의 내용에 사용한다.

정확성은 소속 보조정리로 보인다.

```lean
theorem Check.mem_bindingFailures (gs : Graphs O) (iri : NodeId → IRI) (b : Bind O)
    (e : NodeId) (l : Bool) :
    (e, l) ∈ Check.bindingFailures (Check.Index.build gs.base) gs iri b ↔
      ¬ gs.Binds iri b e ∧ l = (gs.aspects b.left).hasType e b.leftClass
```

증명은 `Graph.members_contains`(집합의 소속은 `hasType`과 같음), `Graph.typed_iff`(기본 view의 타입 목록에 있음은 클래스가 있음과 같음), M2의 `Check.Index.when_build`를 사용한다. 의미는 `Prop`이며 실행되지 않으므로 `@[csimp]` 등식은 필요하지 않다. 소속 집합은 판정 함수 안에서 만든다. `hasType`으로 직접 판정하면 계산 시간이 개체 수의 제곱으로 증가한다(8절).

### 5.2 `check`의 형태

```lean
def bindingFindings (gs : Graphs O) (iri : NodeId → IRI) : List (Finding O) :=
  let base := Check.Index.build gs.base
  O.bindings.flatMap fun b =>
    (Check.bindingFailures base gs iri b).map fun (e, l) => .binding b e l
```

저장소의 `check`는 이미 계산한 view에서 대응 규칙을 판정한다. `violations`는 규칙 위반, `voidFindings`, 사건 위반, `bindingFindings view d.iri`의 순서로 연결한다. 스케치의 `M6.check`(136~146행)는 M5 `check`의 본문을 복사하여 같은 view를 사용하며, `check_violations`가 `rfl`로 M5의 `check`와 연결한다. 기본 맥락의 색인은 맥락별 판정의 색인과 별도로 하나 더 만든다. 51,003개 개체에서 약 37 ms이다.

### 5.3 정리

- `bindingFindings_eq_nil_iff`. 대응 규칙의 위반이 없음은 `∀ b ∈ O.bindings, ∀ e, gs.Binds iri b e`와 동치이다.
- `mem_check_binding`. `Finding.binding b e l`이 `check`의 위반에 있음은 `b ∈ O.bindings`, `¬ d.view.Binds d.iri b e`, `l`이 왼쪽 소속임과 동치이다.
- `check_sound`는 M5의 세 필드와 `bindingFindings_eq_nil_iff`로 네 번째 필드를 증명한다. `check_complete`는 반대 방향이다. `check_settled`는 미정 부분이 변경되지 않는다.

저장소의 `check_complete`는 위반 목록의 첫 원소에 대한 `match`에 `.binding b e l :: _` 경우를 추가한다. 이 경우는 `mem_check_binding`으로 `¬ Binds`를 얻고 `hs.bindings`와 모순을 보인다. `mem_check_violations`, `mem_check_void`, `mem_check_event`의 `simp`는 `bindingFindings`의 원소가 `binding` 생성자이므로 다른 생성자와 같지 않다는 단계를 추가로 사용한다.

### 5.4 보고 행 (S7, S8)

대응 규칙의 행은 다음과 같다.

- 맥락은 `-`(`contextLabel O none`)이다. 대응 규칙은 두 관점 맥락을 함께 읽으므로 한 맥락에 속하지 않는다(M2 설계 10절).
- 개체는 IRI, 규칙은 `Binding.name`(`binding(DefectCause ~ Hazard)`)이다.
- 규칙 순위는 3에 `O.bindings`에서 대응 규칙 이름의 위치를 더한 값이다. 사건 행(순위 0~2) 뒤에 대응 규칙이 선언 순서로 나타난다.

대응 규칙의 경우는 저장소 `rows`의 사건 경우와 같은 `match`에 추가한다(S7). 맥락 `-`의 모든 순위가 한 `match`에 있으므로, 사건 행의 순위를 변경할 때 대응 규칙의 순위도 같은 위치에서 확인할 수 있다. 별도의 `bindingRow`는 만들지 않는다. 저장소 `rows`의 지역 함수 `eventRow`는 사건과 대응 규칙의 행을 모두 만들게 되므로 `dashRow`로 이름을 바꾼다. 스케치의 `M6.rows`(449~490행)가 이 형태이다.

`Finding.binding b entity inLeft`의 `inLeft`는 개체가 속한 쪽을 결정한다(S8). 내용은 개체가 가진 클래스, 가지지 않은 클래스, 대응 규칙을 활성화한 조건의 순서이다. 조건이 `.always`이면 조건 부분을 출력하지 않는다. 조건은 `Condition.show`(434~440행)로 출력하며, `Report.lean`의 `Path.show`와 `ValueTest.show`를 사용한다.

```
Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
DefectCause in quality but no Hazard in safety (when temperature >= 80.0 DEG_C)
DefectCause in quality but no Failure in maintenance
```

사용자는 대응 규칙의 Lean 정의를 알지 못해도 이 내용으로 수정할 해석을 판단할 수 있다. 제조 설비 예제의 `plant check`는 다음을 출력한다(스케치 867~885행).

```
checked: 4 entities in 4 contexts (default, maintenance, quality, safety)
violations: 1
  context  entity         rule                           detail
  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
pending: 0
```

### 5.5 순서, JSON, 종료 코드

- 순서. 기존의 순서(맥락 순위, 개체 IRI, 규칙 순위, 내용)를 따른다. 맥락 `-`는 모든 맥락 뒤에 있다. 가져오기 모드에서는 `addImport`가 기존 순위를 1 증가시키는 M3의 규칙을 유지한다.
- JSON. 대응 규칙의 행은 다른 위반 행과 같은 네 키(`context`, `entity`, `rule`, `detail`)를 가진다. 하네스는 (맥락, 개체, 규칙)으로 행을 대조하므로 새 키를 추가하지 않는다.
- 종료 코드. 변경하지 않는다. `check`는 위반 행이 있으면 1, `run`은 단계가 거부되면 1, 사용법과 읽기 오류는 2이다.
- 실행 보고서. `LocalCheck`에 판정한 대응 규칙의 이름 목록 `bindings : List String`을 추가한다. `stepReport`는 이 이름을 규칙 뒤에 맥락 `-`로 출력하며, `checked:` 줄의 개수에 포함한다. `rules`의 타입을 변경하지 않으므로 `rules`를 사용하는 코드는 그대로 동작한다.

```
step 1: commit ex:ev_77
result: rejected
checked: 5 rules (default: slot(temperature), consistent(temperature), range(temperature), unit(temperature); -: binding(DefectCause ~ Hazard))
events: 1
  event     status   fills                        begins  ends
  ex:ev_77  pending  ex:reading_77 := 85.0 DEG_C  -       -
reasons: 1
  context  entity         rule                           detail
  -        ex:anomaly_77  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
run: rejected at step 1 of 1
```

도서관 온톨로지는 대응 규칙이 없으므로 AC-06의 출력은 변경되지 않는다. AC-06의 하네스는 기대한 `rule` 행이 출력에 포함되는지만 확인하므로, 맥락 `-`의 항목이 추가되어도 결과는 같다.

## 6. SC5-5와 SC5-6

### 6.1 다른 맥락의 어휘 (`addImport`)

기록은 맥락마다 타입을 가지므로 다른 맥락의 어휘를 사용한 트리플은 `Dataset`에 저장할 수 없다. M3의 가져오기는 이러한 트리플을 저장하지 않고 소유 맥락과 함께 `Issue.foreign position iri owner`로 반환한다(M3 설계 4.7절). M6은 이 진단을 보고서의 위반 행으로 변환한다.

```lean
    | .foreign position iri owner =>
      unless flagged.contains (contextRank, dg.entity, position, iri) do
        flagged := flagged.insert (contextRank, dg.entity, position, iri)
        rows := rows.push (row dg.entity "vocabulary"
          s!"{position.name} {short iri}, declared in {O.contextName owner}")
```

- 행의 맥락은 트리플을 발견한 그래프의 맥락이고, 규칙은 `vocabulary`, 내용은 `<위치> <IRI>, declared in <소유 맥락>`이다.
- (맥락, 개체, 위치, IRI)마다 한 행을 보고한다. `--strict-vocabulary`의 알 수 없는 어휘 행과 같은 규칙이다.
- `--strict-vocabulary`와 무관하게 위반이다. SC5-5는 조건 없이 위반으로 정한다.
- 규칙 이름은 기존의 `vocabulary`를 사용한다. `vocabulary`는 "이 그래프의 어휘 문제"를 의미하며, 알 수 없는 어휘와 다른 맥락의 어휘는 내용으로 구분된다.

이 변환은 관점 그래프의 기본 맥락 어휘와 기본 그래프의 관점 어휘도 위반으로 보고한다. SC5-5의 문구는 "관점 맥락에 다른 관점의 어휘"이므로 이 범위는 문구보다 크다. SC3f가 관측 사실과 관점별 해석을 분리하고, M3 설계(306행)가 `Issue.foreign` 전체의 변환을 계획하였으므로 확장 해석을 사용한다. decisions.tsv에 ASSUMED로 기록한다. 범위를 제한하려면 `owner`에 대한 조건 하나를 추가한다.

AC-10 사례 05의 출력은 다음과 같다(스케치 921~937행).

```
violations: 4
  context      entity         rule        detail
  default      ex:press_51    vocabulary  predicate http://example.org/plant/safety#severity, declared in safety
  maintenance  ex:anomaly_51  vocabulary  predicate plant:label, declared in default
  quality      ex:anomaly_51  vocabulary  predicate http://example.org/plant/safety#severity, declared in safety
  safety       ex:anomaly_51  vocabulary  type http://example.org/plant/quality#DefectCause, declared in quality
pending: 0
unknown vocabulary: 1
  context  iri                                         used as    uses  first entity
  quality  http://example.org/plant/quality#inspector  predicate  1     ex:anomaly_51
```

### 6.2 알 수 없는 어휘 절

M6 이후 알 수 없는 어휘 절은 어느 맥락에도 선언되지 않은 IRI(`Issue.unknown`)와 알 수 없는 그래프만 포함한다. M3는 다른 맥락의 IRI를 이 절에 `predicate, declared in default`와 같이 출력하였으나, M6에서는 이 출력이 위반 행으로 이동한다. `--strict-vocabulary`는 M3의 의미를 유지하여 알 수 없는 IRI와 알 수 없는 그래프를 위반으로 보고한다. 따라서 사례 05의 `--strict-vocabulary` 실행은 `qlt:inspector`의 행 하나가 추가된 위반 5개를 보고한다.

### 6.3 `check_sound`의 범위

`check_sound`는 데이터셋에 대한 문장이다. 다른 맥락의 어휘는 데이터셋에 도달하지 않으므로 SC5-5는 `Dataset.Satisfies`의 필드가 아니며, `check_sound`는 SC5-5의 행에 대해 진술하지 않는다. SC5-5의 행은 가져오기 진단에서 만드는 보고서 수준의 행이며, M3의 `import` 행과 같은 위치에 있다. 종료 코드는 이 행도 포함하여 결정한다.

### 6.4 SC5-6

SC5-6은 구성에 의해 성립한다. 두 관점 그래프를 함께 읽는 위반은 `Finding.binding`뿐이다. `mem_check_binding`에 의해 모든 `binding` 위반은 `O.bindings`의 대응 규칙을 가지며, 그 대응 규칙은 개체에서 `Binds`가 성립하지 않으므로 활성이다. 따라서 활성인 대응 규칙이 없으면 두 관점의 해석이 달라도 위반이 아니다.

AC-10 사례 06은 이를 데이터로 확인한다. `anomaly_61`(64.0 ℃, Hazard만 있음)과 `anomaly_62`(70.0 ℃, 세 해석이 모두 있음)는 행이 없다. `anomaly_63`(88.0 ℃, Failure와 DefectCause만 있음)은 `binding(DefectCause ~ Hazard)`가 활성이므로 한 행을 보고하며, 이 행은 대칭 경우(DefectCause만 있음)도 확인한다.

## 7. 국소 검사와 보존 정리 (`Submit.lean`, `Preserve.lean`)

### 7.1 세 그래프에 대한 선택

대응 규칙은 세 그래프를 읽는다. 조건과 판정 대상은 기본 view를, 두 소속은 각 관점 view를 읽는다. 선택은 그래프마다 M5의 `Graph.changes`와 `Reads.touches`를 사용한다.

```lean
def Binding.baseReads (b : Bind O) : Reads O.base :=
  { properties := b.when.propList, classes := O.base.classes, iris := b.when.readsIris }

def Reads.ofClass (c : S.Class) : Reads S :=
  { properties := [], classes := [c], iris := false }

def Binding.touched (b : Bind O) (base : Changes O.base) (before after : Graphs O)
    (names : Bool) : Bool :=
  b.baseReads.touches base ||
    (Reads.ofClass b.leftClass).touches
      ((before.aspects b.left).changes (after.aspects b.left) names) ||
    (Reads.ofClass b.rightClass).touches
      ((before.aspects b.right).changes (after.aspects b.right) names)
```

- `baseReads`의 속성은 조건의 `Condition.propList`이다. 규칙과 같이 `inv`, `seq`, `plus` 경로의 모든 속성을 수집한다.
- `baseReads`는 기본 맥락의 모든 클래스를 포함한다. 판정 대상은 "기본 view에 클래스가 있는 개체"이므로, 개체의 시작과 종료는 조건이 읽는 행을 바꾸지 않고도 판정 대상을 바꾼다. 클래스를 제외하면 프레임 보조정리가 성립하지 않는다.
- 모든 클래스를 포함하는 비용은 작다. 개체를 시작하거나 종료하는 단계는 기본 맥락의 타입 행을 바꾼다. 제조 설비 데이터에서 이러한 단계는 관점의 타입 행도 바꾸므로, 클래스를 포함하지 않아도 대응 규칙이 선택된다.
- `Reads.touches`는 바뀐 클래스가 읽는 클래스의 하위 클래스인지 확인한다. 따라서 하위 클래스의 행이 바뀌어도 대응 규칙이 선택된다.

선택은 속성과 클래스 단위이다. 기본 맥락의 온도 행이 바뀌면 바뀐 개체의 온도와 무관하게 `binding(DefectCause ~ Hazard)`가 선택된다. 선택한 대응 규칙은 기본 맥락의 모든 개체에서 판정하며, M5의 규칙과 같은 방식이다.

### 7.2 새 실패만 보고

```lean
def bindingCheck (before after : Graphs O) (iri iri' : NodeId → IRI) (names : Bool) :
    List String × List (Finding O) :=
  let changed := before.base.changes after.base names
  let selected := O.bindings.filter (·.touched changed before after names)
  if selected.isEmpty then ([], []) else
    let idx := Check.Index.build before.base
    let idx' := Check.Index.build after.base
    (selected.map Binding.name, selected.flatMap fun b =>
      let old := Std.HashSet.ofList ((Check.bindingFailures idx before iri b).map (·.1))
      (Check.bindingFailures idx' after iri' b).filterMap fun (e, l) =>
        if old.contains e then none else some (.binding b e l))
```

선택한 대응 규칙은 새 view에서 판정하고, 같은 개체가 이전 view에서 실패하지 않은 경우만 보고한다(M5 S8). 가져온 데이터에 이미 있는 대응 규칙 위반은 단계를 막지 않으며, 대응 규칙을 만족하는 데이터에서는 모든 실패가 새 실패이다. 대응 규칙을 하나도 선택하지 않으면 기본 맥락의 색인을 만들지 않는다(S11).

저장소의 `localCheck`는 M5의 본문에 `bindingCheck before after d.iri d'.iri names`를 추가한다. `before`와 `after`는 M5의 `localCheck`가 이미 계산한 두 view이다. 결과의 첫 성분은 `LocalCheck.bindings`, 두 번째 성분은 `findings`의 끝에 추가한다. 스케치의 `M6.localCheck`(243~256행)는 M5 본문을 복사한 이 형태이며, `localCheck_findings`가 `rfl`로 M5의 `localCheck`와 연결한다.

### 7.3 프레임 보조정리

```lean
theorem Graphs.Binds_frame {gs gs' : Graphs O} {iri iri' : NodeId → IRI} {b : Bind O}
    (hbase : Graph.Agree gs.base gs'.base iri iri' b.baseReads)
    (hleft : Graph.Agree (gs.aspects b.left) (gs'.aspects b.left) iri iri'
      (Reads.ofClass b.leftClass))
    (hright : Graph.Agree (gs.aspects b.right) (gs'.aspects b.right) iri iri'
      (Reads.ofClass b.rightClass))
    (e : NodeId) : gs.Binds iri b e ↔ gs'.Binds iri' b e
```

기본 맥락의 모든 클래스에 대한 `Agree.types`가 판정 대상을, `Graph.When_frame`이 조건을, 두 관점의 `Agree.types`가 소속을 보존한다. 증명은 약 10행이다. `Binding.agree_of_not_touched`는 `touched`가 거짓이면 세 그래프에서 `Agree`가 성립함을 M5의 `agree_of_not_touches` 세 번으로 보인다.

### 7.4 건전성의 증명 구조

1. `bindingCheck_sound`. `O.bindings`의 대응 규칙마다 선택 여부로 경우를 나눈다. 선택된 대응 규칙이 새 view의 개체에서 실패하면, 가정에 의해 이전 view에서는 실패하지 않으므로(`not_mem_bindingFailures`) 그 실패는 보고된다. 이는 결과가 비어 있다는 가정과 모순이다. 선택되지 않은 대응 규칙은 `agree_of_not_touched`와 `Binds_frame`으로 참값을 유지한다.
2. `localCheck_preserves_rules_voids_events`. M5 부분의 보존이다(4.3절).
3. `localCheck_sound`. 2와 1을 통합한다. 이름이 같으면 `iri`가 같다는 M5의 `iri_eq_of_names`를 1의 가정으로 사용한다.
4. `apply_preserves`. 문장과 증명이 M5와 같다. `apply_accepted`는 수락된 결과가 `d.append r`이고 국소 검사의 위반이 없음을 보인다.

`localCheck_sound`, `apply_preserves`, `apply_extends`의 문장은 변경하지 않는다.

### 7.5 두 단계의 구현(M6-3, M6-4)

M6-3의 `bindingCheck`는 모든 대응 규칙을 선택한다(`selected := O.bindings`). 이 형태에서 `bindingCheck_sound`는 선택된 경우만 가지므로 `touched`와 프레임 보조정리 없이 증명된다. 이 경우에는 `hnames` 가정을 사용하지 않으므로, M6-3의 `bindingCheck_sound`는 이 가정 없이 작성한다. 따라서 M6-3이 완료되면 대응 규칙을 포함한 보존 정리가 성립하고 빌드가 유지된다.

M6-4는 `baseReads`, `Reads.ofClass`, `touched`, `bindingCheck`의 선택, `Binds_frame`, `agree_of_not_touched`를 추가한다. `bindingCheck_sound`에는 선택되지 않은 경우와 `hnames` 가정을 추가한다. `localCheck_sound`의 문장은 두 단계에서 같다. 이 순서에서는 어느 작업도 완료되지 않은 증명에 의존하지 않는다.

### 7.6 정리가 공허하지 않음

`Plant.lean`에 Lean 기록 `steps`(스케치 818~849행)를 추가하고, 단계의 결과를 `#guard`로 고정한다(S5).

- `press_9`.
- `anomaly_77`. 온도가 미정 자리 `reading_77`이고 Hazard만 있다.
- `anomaly_91`. 91.0 ℃, 세 해석이 모두 있으며 `ev_91`이 시작한다.
- `anomaly_92`. 92.0 ℃, Hazard만 있으며 `ev_92`가 시작한다.
- `anomaly_93`. 93.0 ℃, 세 해석이 모두 있으며 안전 맥락의 위험도가 미정 자리 `severity_93`이다.
- 사건 `ev_77`(`reading_77`을 85.0 DEG_C로 채움), `ev_91`, `ev_92`, `ev_93`(`severity_93`을 `"medium"`으로 채움). 모두 미확정이다.

초기 데이터의 `check`는 위반이 없고 미정 행 두 개를 보고하므로(983~989행), `check_sound`에 의해 `Satisfies`가 성립한다. 각 사건을 확정한 결과는 다음과 같다.

| 단계 | 결과 | 사유 | 판정한 대응 규칙 | 스케치 |
|---|---|---|---|---|
| `commit ex:ev_77` | 거부 | `anomaly_77`의 `binding(DefectCause ~ Hazard)` | `binding(DefectCause ~ Hazard)` | 991, 1009행 |
| `commit ex:ev_91` | 수락 | 없음 | 두 대응 규칙 | 998행 |
| `commit ex:ev_92` | 거부 | `anomaly_92`의 `binding(DefectCause ~ Hazard)` | 두 대응 규칙 | 1002행 |
| `commit ex:ev_93` | 수락 | 없음 | 없음 | 1013행 |

`ev_77`은 사건이 기본 맥락의 사실을 바꾸어 대응 규칙을 활성화하는 F19의 경우이다. `ev_91`과 `ev_92`는 기본 맥락의 타입 행을 바꾸므로 두 대응 규칙이 모두 선택된다. `ev_93`은 안전 맥락의 위험도 행만 바꾸므로 어떤 대응 규칙도 선택되지 않는다. M6-3은 앞의 세 결과의 `#guard`를, M6-4는 판정한 대응 규칙 이름의 `#guard`(`ev_77`과 `ev_93`)를 추가한다. 커널은 `HashMap` 코드를 계산할 수 없고 `native_decide`는 사용하지 않으므로 `#guard`로 확인한다.

## 8. 성능

후보 1이 측정하였다(S11). 단위는 ms이다.

측정 방법. 후보 1의 스케치와 실행 파일 `M6Main.lean`을 `lake env lean -c`로 C 코드로 변환하고, 도구 모음의 clang `-O3`로 컴파일하여 M5까지의 기존 목적 파일과 연결하였다. 데이터는 Lean 기록으로 생성하였다(RDF 가져오기 없음). 프레스 1,001대와 이상 50,000개(추가 이상 2개를 포함하여 51,003개 개체)이며, 온도는 60.0~99.9 ℃이다. 1/3은 세 해석을 모두 가지고, 80 ℃ 미만의 짝수 번째 이상은 Hazard만 가진다. 1,000번째마다 Hazard를 하나 두어 대응 규칙 위반이 17개이다. 확정된 사건이 미정 자리를 채우며, 미확정 사건 3개를 추가하였다. 각 연산은 입력을 만든 뒤 `IO.monoMsNow`로 측정하였고, 값은 3회 측정의 중앙값이다.

| 51,003개 개체 | 사건 10,003개 | 사건 30,003개 |
|---|---|---|
| M5 `check` | 410 | 421 |
| 대응 규칙의 판정만(`bindingFindings`, 기본 맥락 색인 포함) | 101 | 106 |
| 후보 1 스케치의 `check`(view를 다시 계산) | 637 | 663 |
| 제안 형태의 `check`(같은 view에서 판정) | 544 | 549 |
| M5 `localCheck`, 온도를 채우는 확정 | 599 | 629 |
| 후보 1 스케치의 `localCheck`, 같은 확정(대응 규칙 선택) | 888 | 933 |
| 제안 형태, 같은 확정 | 782 | 819 |
| M5 `localCheck`, 위험도를 채우는 확정 | 585 | 613 |
| 후보 1 스케치의 `localCheck`, 같은 확정(선택 없음) | 833 | 890 |
| 제안 형태, 같은 확정 | 626 | 658 |

제안 형태는 `check`가 이미 계산한 view에서 대응 규칙을 판정하고, 국소 검사가 두 view를 재사용하며 대응 규칙을 선택한 경우에만 기본 맥락의 색인을 만드는 형태이다. 본 설계의 스케치(`M6.check`, `M6.localCheck`)는 이 형태와 같은 계산을 수행한다. 사건이 없는 51,003개 개체에서 구성 요소의 시간은 다음과 같다.

| 구성 요소 | 시간 |
|---|---|
| view | 30 |
| 기본 맥락의 `Check.Index.build` | 37 |
| 소속 집합 4개 | 23 |
| 두 대응 규칙의 판정 | 37 |
| 기본 맥락의 `Graph.changes` | 20 |
| 관점 세 개의 `Graph.changes` | 36 |
| 기본 맥락의 색인 두 개 | 65 |

`Graphs.Binds`를 그대로 계산하는 판정(`Graph.hasType`이 타입 목록을 탐색)은 개체 수의 제곱으로 증가한다.

| 개체 | 직접 판정 | `Check.bindingFailures` |
|---|---|---|
| 2,043 | 1,100 | 1 |
| 5,103 | 7,600 | 3 |
| 10,203 | 32,000 | 6 |
| 20,403 | 134,000 | 16 |

결론은 다음과 같다.

- `check`는 M5보다 약 33% 증가한다(410 ms에서 544 ms). 대응 규칙을 선택하지 않는 확정은 약 41 ms, 선택하는 확정은 약 180 ms 증가한다.
- 대응 규칙의 판정에는 소속 집합이 필요하며, 판정 함수 안에서 만든다. 의미는 실행하지 않는 `Prop`이므로 `@[csimp]` 등식과 새 색인 타입은 필요하지 않다.
- M5의 맥락별 색인과 변경을 대응 규칙과 공유하면 약 100 ms를 더 절약할 수 있다. 그러나 `contextCheck`가 색인을 반환하도록 M5 코드를 변경해야 하므로 수행하지 않는다.
- 측정값은 가져오기를 제외한 검사기의 시간이다. 가져오기를 포함한 M5의 측정값과 직접 비교할 수 없다.

## 9. 하네스(M6-1)의 형식

### 9.1 AC-07

사례 폴더 `evals/cases/ac07/`에 `m6-samples/ac07/`의 `data.trig`와 `expected.txt`를 둔다. `expected.txt`는 `run` 줄과 탭으로 구분한 `violation` 줄(맥락, 개체 IRI, 규칙)만 가지며 `exit` 줄은 없다.

```
run	check data.trig
violation	-	http://example.org/plant/data#a80_hazard	binding(DefectCause ~ Hazard)
violation	-	http://example.org/plant/data#a85_hazard	binding(DefectCause ~ Hazard)
```

새 `ac-07` 검사(예: `ac_bindings`)는 G1을 요구하며 다음 순서로 판정한다.

1. `expected.txt`를 읽는다. `edge_runs`는 모든 실행에 `exit` 줄을 요구하므로, `run`과 `violation` 줄만 받는 별도의 읽기 함수를 사용한다.
2. 실행마다 사례 폴더에서 `plant <인수> --json`을 실행한다. 종료 코드는 0 또는 1이어야 하고, `printed_rows`가 출력을 보고서로 해석할 수 있어야 한다.
3. 출력의 위반 행 중 규칙이 `binding(DefectCause ~ Hazard)`인 행의 다중집합을 기대 행과 `row_problems`로 비교한다. 누락된 행과 예상하지 않은 행이 모두 실패이다.
4. `evals/Statements.lean`의 사본에 `#print axioms Statements.ac07_activation`을 추가하여 컴파일하고, 표준 공리만 사용하는지 확인한다. `prefix_problems`와 같은 방식이다.

종료 코드와 미정 행은 비교하지 않는다. 이 사례의 종료 코드는 1이지만, 그 원인은 AC-07 밖의 행(`unit(temperature)`, `binding(Failure ~ DefectCause)`)이다. 미정 행(`void_hazard`)도 AC-07의 검사 방법에 없다. AC-07의 가중치 3은 변경하지 않는다.

사례 데이터(S6)는 다음과 같다. 프레스 `press_7`의 이상 10개와 안전 그래프에만 있는 Hazard 하나이며, 정비 그래프는 없다.

| 개체 | 기본 맥락의 온도 | 관점 해석 | 품질과 안전의 대응 규칙 행 |
|---|---|---|---|
| `a79_hazard`, `a79_both` | 79.9 DEG_C | Hazard, 또는 DefectCause와 Hazard | 없음 |
| `a80_hazard` | 80.0 DEG_C | Hazard | 있음 |
| `a80_both` | 80.0 DEG_C | DefectCause, Hazard | 없음 |
| `a85_hazard` | 85.0 DEG_C | Hazard | 있음 |
| `a85_both` | 85.0 DEG_C | DefectCause, Hazard | 없음 |
| `void_hazard` | 미정 자리 `reading_void` | Hazard | 없음(미정 행) |
| `unknown_hazard`, `absent_hazard` | `unknown`, `absent` | Hazard | 없음 |
| `fahrenheit_hazard` | 185.0 DEG_F | Hazard | 없음(`unit(temperature)` 위반) |
| `unrecorded_hazard` | 기록 없음 | Hazard(안전 그래프만) | 없음(판정 대상이 아님) |

앞의 여섯 개체가 EVAL의 여섯 경우이다. 대칭 경우(Hazard 없는 DefectCause)는 이 사례에 포함하지 않는다. EVAL은 위반이 "80.0 ℃ 이상이고 품질 해석이 없는 사건에서만" 보고된다고 정하므로, 대칭 경우를 포함하면 이 문구와 일치하지 않는다. 대칭 경우는 AC-10 사례 06이 확인한다. 정비 그래프가 없으므로 `*_both`는 `binding(Failure ~ DefectCause)`를 위반하며, 이 행은 비교에서 제외된다.

### 9.2 AC-10 사례 05와 06

`evals/cases/edge/05`와 `06`에 `m6-samples/edge/`의 `data.trig`와 `expected.txt`를 둔다. 기존 `ac_edge`가 사례 01~10을 순서대로 실행하므로 하네스 코드는 변경하지 않는다.

| 사례 | 실행 | 종료 코드 | 기대 행 |
|---|---|---|---|
| 05(SC5-5) | `check data.trig` | 1 | `vocabulary` 위반 4개(6.1절)와 알 수 없는 어휘 `qlt:inspector` 하나 |
| 05(SC5-5) | `check data.trig --strict-vocabulary` | 1 | `vocabulary` 위반 5개. 알 수 없는 어휘 절은 출력하지 않는다 |
| 06(SC5-6) | `check data.trig` | 1 | `anomaly_63`의 `binding(DefectCause ~ Hazard)` 하나(6.4절) |

사례 05의 `anomaly_51`은 85.0 ℃에서 세 해석을 모두 가지므로 두 대응 규칙이 성립하며, 이 사례는 SC5-5의 행만 시험한다. 사례 07은 M7에서 추가하므로 AC-10 전체는 M7까지 실패한다.

### 9.3 `evals/Statements.lean`과 관문

- 추가하는 내용은 스케치 589~789행에서 `M6.`을 제외한 것이다. `ac07_activation`, `Generic` 절의 예시 두 개, `BindingLevel` 절(S1의 예시 두 개, 작은 온톨로지와 의미 확인 예시)로 구성된다. 기존 문장 여섯 개는 변경하지 않는다.
- `AC09_PARTS`는 변경하지 않는다. 3부는 계속 `ac09_preservation`과 `ac09_local_check`이며, 두 문장의 의미가 대응 규칙을 포함하게 된다.
- 새 내용은 `Dataset.Active`, `Dataset.BindingsHold`, `localCheck_preserves_rules_voids_events`를 사용하므로 M6-3이 완료될 때까지 컴파일되지 않는다. 따라서 G3와 AC-09는 M6-1 이후 M6-3이 완료될 때까지 실패한다. AC-07의 공리 확인도 같은 기간 실패한다.

### 9.4 기대 파일의 작성과 확인

세 사례의 기대 파일은 사례의 설계(각 실행이 만들어야 하는 행)에서 작성하였다. 그 후 스케치의 JSON 출력을 하네스의 `edge_runs`, `printed_rows`, `row_problems`로 비교하는 스크립트로 확인하였으며, 네 실행이 모두 일치하였다. 기대 행을 하나 제거하거나 종료 코드를 바꾸면 비교가 실패함도 확인하였다.

기존 사례에 대해서는 스케치의 보고서와 M5의 보고서를 JSON으로 비교하였다. AC-10 사례 01(두 모드), 02, 03, 04, 08, 10과 AC-04의 보고서 사례 세 개에서 출력이 같았다. 다른 맥락의 어휘와 대응 규칙 위반이 없는 사례이기 때문이다. 제조 설비 예제의 `line3.trig`와 `line3.jsonld`는 `anomaly_80`의 행이 추가되지만, 하네스는 이 파일에 대해 `quads`만 실행한다.

## 10. 작업 분할

| 작업 | 새 모듈 | 변경하는 파일 | 끝 기준 |
|---|---|---|---|
| M6-1 하네스 | 없음 | `evals/run.py`, `evals/Statements.lean`, `ac07/`, `edge/05/`, `edge/06/`의 `data.trig`와 `expected.txt`(사례는 `evals/cases/` 아래, 8개) | 하네스가 구현 전의 AC-07, AC-10 사례 05와 06의 실패를 보고한다. G3와 AC-09는 새 내용이 컴파일되지 않아 실패한다. 다른 결과는 변경되지 않는다 |
| M6-2 다른 맥락의 어휘 | 없음 | `Leanonia/Report.lean`, `LeanoniaTest/Report.lean`, `LeanoniaTest/Cli.lean`(3개) | `--only ac-10`에서 사례 05가 일치하고 01~04, 08~10이 계속 일치한다 |
| M6-3 대응 규칙 | 없음 | `Leanonia/`의 `Semantics`, `Check`, `CheckSound`, `Submit`, `Preserve`, `Report`, 예제의 `Plant.lean`, `LeanoniaTest/`의 `Check.lean`과 `Report.lean`(9개) | AC-07이 통과하고 G3가 다시 통과한다. AC-10 사례 06이 일치하고, AC-09의 1부와 3부가 표준 공리만 사용한다 |
| M6-4 선택과 프레임 보조정리 | 없음 | `Submit`, `Preserve`, `examples/plant/Plant.lean`(3개) | 판정한 대응 규칙 이름의 `#guard`가 통과한다. 온도의 채움은 `binding(DefectCause ~ Hazard)`만, 위험도의 채움은 대응 규칙을 판정하지 않는다. AC-07과 AC-09가 계속 통과한다 |

각 작업은 위임 한 번으로 수행하며, 변경하는 파일은 10개 이하이고 새 모듈은 없다. 작업별 세부는 다음과 같다.

- M6-1. `m6-samples/`의 사례를 `evals/cases/`로 복사하고 9.1절의 검사를 `"ac-07"`의 `not_implemented` 대신 등록한다. `evals/Statements.lean`에 9.3절의 내용을 추가한다.
- M6-2. `addImport`의 `foreign` 경우를 6.1절과 같이 수정하고, 알 수 없는 어휘 절에서 다른 맥락의 IRI를 제외한다(스케치 496~538행). `LeanoniaTest/Report.lean`의 `hazardReport`(약 262~300행)와 `LeanoniaTest/Cli.lean`(약 451~512행)은 다른 맥락의 술어를 알 수 없는 어휘로 기대하므로 위반 행으로 수정한다. SC5-5의 확장 해석을 decisions.tsv에 ASSUMED로 기록한다.
- M6-3. 1절의 모듈 대응에서 M6-3에 해당하는 선언을 옮긴다. `Graph.hasType_iff`를 `CheckSound.lean`으로 이동하고, `check_complete`와 `mem_check_*`를 5.3절과 같이 수정한다. `bindingCheck`는 모든 대응 규칙을 선택하는 형태로 작성한다(7.5절). `rows`에 대응 규칙의 경우를 추가하고 `eventRow`를 `dashRow`로 바꾼다. `Plant.lean`에 `check`가 `anomaly_80`의 행만 보고하는 `#guard`와 `steps`, 7.6절의 앞의 세 `#guard`를 추가한다. `LeanoniaTest/Check.lean` 18행과 `LeanoniaTest/Report.lean` 448~460행에 `anomaly_80`의 행을 추가한다(S3).
- M6-4. `baseReads`, `Reads.ofClass`, `touched`(스케치 205~217행)와 `bindingCheck`의 선택(231~241행)을 옮긴다. `Binds_frame`, `agree_of_not_touched`(342~369행)와 `bindingCheck_sound`의 나머지 경우(378~409행)도 옮긴다. `Plant.lean`에 판정한 대응 규칙 이름의 `#guard` 두 개를 추가한다.

작업은 순서대로 진행한다. M6-2와 M6-3은 모두 `Report.lean`과 `LeanoniaTest/Report.lean`을 수정한다. M6-2는 대응 규칙과 무관하므로, M6-3이 지연되어도 SC5-5는 완료된다. M6-3은 9개 파일과 `CheckSound.lean`의 `Finding` 경우 분석을 수정한다. 예상보다 많은 증명이 실패하면 "의미와 `check`"와 "국소 검사와 보존 정리"로 나눈다.

## 11. 이후 마일스톤에 미룬 결정

- M7(S12). 대응 규칙의 소속은 관점 그래프의 타입 행만 읽는다(`Reads.ofClass`, `Binds_frame`). M7의 분류가 view에 소속을 추가하면, 규칙과 대응 규칙의 `Reads`가 모두 정의식이 읽는 행을 포함해야 한다. M7의 설계는 `Reads`를 한 번 확장하여 두 경우에 함께 사용한다. AC-10 사례 07도 M7에서 추가한다.
- M8. SHACL 내보내기와 일치 정리는 `Finding.rule`에 대응한다. 대응 규칙의 위반은 별도의 생성자이므로 생성자로 제외할 수 있다. 다른 맥락의 어휘 행은 `Finding`이 아닌 보고서 수준의 행이며, AC-08은 대응 규칙과 SC5-5의 행을 모두 대조에서 제외한다.
- M10. README의 제한 사항에 다음을 기록한다(S9).
  - `not`을 포함한 조건은 미정 자리나 `unknown`에서 활성이다. `Graph.When`은 2값 의미이다(M2 설계 3.4절). 제조 설비의 대응 규칙은 `not`을 사용하지 않는다.
  - `run`은 가져오기 진단을 보고하지 않는다. `run`의 입력에 있는 다른 맥락의 어휘는 행 없이 제외된다.
  - 하네스는 실행 보고서의 규칙 목록을 누락된 항목만 비교하므로, 단계가 대응 규칙을 선택하지 않았음은 확인하지 않는다. 이는 M6-4의 `Plant.lean` `#guard`가 확인한다.
  - 대응 규칙은 미정 상태를 가지지 않는다(3.5절). 기본 맥락의 타입 행을 바꾸는 단계는 모든 대응 규칙을 선택한다(7.1절).
