# 1. 전체 구조

이 장은 하나의 스키마에서 leanonia가 생성하는 결과와, 그 결과의 일치를 보장하는 정리를 설명한다(명세 P1, P1a, F1). 각 구성 요소의 세부는 2장부터 설명한다.

## 1.1 해결하려는 불일치

지식 그래프를 운영하는 조직은 데이터가 만족해야 하는 조건을 여러 곳에 기록한다. SHACL 규칙, 액션의 제출 조건, 응용 코드의 검사가 그 예이다. 세 기록은 별도로 수정되므로 시간이 지나면 내용이 일치하지 않는 경우가 생긴다.

leanonia에서는 조건을 Lean으로 작성한 스키마 하나에만 기록한다. 라이브러리가 이 스키마에서 검사기, 제출 조건, SHACL 내보내기를 생성하고, 생성된 결과의 판정이 같다는 것을 정리로 증명한다(명세 P1).

스키마의 클래스와 속성은 사용자가 선언한 열거형이며, 그 의미는 라이브러리의 함수가 부여한다(명세 P1a). 검사기, 분류, 내보내기와 그 정리는 임의의 스키마에 대하여 한 번 작성되어 있다. 따라서 사용자는 새 온톨로지를 작성할 때 증명을 작성하지 않으며, 라이브러리의 정리는 그 온톨로지에도 성립한다.

## 1.2 사용자 프로젝트

사용자는 자기 Lake 프로젝트에 leanonia를 의존성으로 추가하고 스키마를 작성한다(명세 F1). `evals/cases/consumer/`는 README의 첫 사용 흐름대로 작성한 프로젝트이며, 주요 파일은 다음과 같다.

| 파일 | 내용 |
|---|---|
| `lakefile.toml` | leanonia를 경로 의존성으로 가져오고, 라이브러리 `Lab`과 실행 파일 `lab`을 선언한다 |
| `Lab.lean` | 기본 맥락의 스키마(클래스 `run`, 속성 `label`과 `temperature`, 규칙 `temperature-max`), 관점 `chem`의 스키마, 두 스키마를 포함하는 온톨로지 |
| `Main.lean` | 실행 파일의 `main` 함수 |
| `data.trig` | 검사할 데이터 |

다음은 `Main.lean`의 전체 내용이다.

<!-- src: evals/cases/consumer/Main.lean -->
```lean
import Leanonia
import Lab

def main (args : List String) : IO UInt32 := Leanonia.cli Lab.ontology Lab.app args
```

`Cli.lean`의 `Leanonia.cli`는 온톨로지와 `App`(Lean으로 작성한 데이터, 액션, 질의)을 받아 명령줄 프로그램을 구성한다. 사용자가 작성하는 실행 파일의 코드는 이 한 줄이다. 검사기는 사용자 프로젝트에서 스키마와 함께 컴파일되므로, 실행 파일은 실행 중에 스키마를 파일에서 읽지 않는다. 스키마의 오기와 누락된 `match`의 경우는 `lake build`가 보고하며, 이러한 오류가 있으면 실행 파일이 생성되지 않는다(2장).

`cli`가 제공하는 명령은 `vocab`, `check`, `classify`, `query`, `quads`, `shacl`, `run`이다. `check`는 위반이 없으면 0, 위반이 있으면 1을 반환하며, 미정 자리만 있는 경우에도 0을 반환한다. 사용법 오류, 구문 오류, 온톨로지 자체의 문제가 있으면 모든 명령이 2를 반환한다. 명령별 인수와 출력은 README의 `Commands and exit codes` 절에 있다.

`data.trig`에는 세 가지 문제가 포함되어 있다. `ex:run_2`의 온도는 오기 `lab:temprature`로 기록되어 있다. `ex:run_3`의 온도 160.0 ℃는 규칙 `temperature-max`의 상한 150.0 ℃를 초과한다. `ex:product_1`은 사건이 채울 미정 자리이다. `lake exe lab check data.trig`의 기대 결과(`expected.txt`)는 다음과 같다.

- 오기는 스키마에 없는 IRI이므로 알 수 없는 어휘로 보고된다.
- 그 결과 `ex:run_2`에는 온도 자리가 없으며, 표시 없이 누락된 자리로 판정되어 `slot(temperature)` 위반이 된다.
- `ex:run_3`은 `temperature-max` 위반이다.
- `ex:product_1`은 위반과 별도로 미정 목록에 보고된다.
- 위반이 있으므로 종료 코드는 1이다.

평가 하네스의 `ac-13`은 이 프로젝트를 빌드하고 실행하여 출력을 `expected.txt`와 대조한다(AC-13).

## 1.3 스키마에서 생성되는 결과

다음 표는 스키마 하나에서 생성되는 결과와 각 결과가 사용하는 스키마의 필드를 나타낸다. 필드의 의미는 2장에서 설명한다.

| 결과 | 사용하는 필드 | 정의 | 명령 | 장 |
|---|---|---|---|---|
| 어휘 목록 | `classes`, `properties`, `classIri`, `propertyIri` | `Ontology.lean`의 `Ontology.vocabulary` | `vocab` | 2 |
| 파생 규칙 | `properties`, `slots`, `range` | `Schema.lean`의 `Schema.derivedRules` | 검사와 내보내기가 사용 | 2 |
| 가져오기의 어휘 대응 | `classes`, `properties`, `classIri`, `propertyIri`, `range` | `Import.lean`의 `Import.records` | `check <파일>` | 8 |
| 검사기 | `rules`, 파생 규칙, 온톨로지의 `bindings` | `Check.lean`의 `check` | `check` | 4, 6 |
| 분류 | `defs`, `parents` | `Classify.lean`의 `classify` | `classify` | 7 |
| 액션의 제출 조건 | `rules`, 파생 규칙, 온톨로지의 `bindings` | `Submit.lean`의 `localCheck` | `run` | 5 |
| SHACL 내보내기 | `rules`, 파생 규칙, `shapeNamespace` | `Shacl.lean`의 `Shacl.exportRule` | `shacl` | 9 |
| 질의 | `App`에 작성한 질의가 스키마의 속성을 사용 | `Query.lean` | `query` | 10 |

모든 결과는 같은 `Schema` 값을 읽는다. 예를 들어 속성 하나를 추가하면 어휘 목록, 파생 규칙, 가져오기의 대응, SHACL 내보내기가 다음 빌드에서 함께 변경된다. 사용자가 수정하는 파일은 스키마를 작성한 파일 하나이다.

## 1.4 데이터의 흐름

데이터는 다음 순서로 처리된다(m1 설계 3절).

1. 기록의 작성. Lean으로 작성한 데이터, 가져온 파일, 액션의 결과는 모두 같은 타입 `Records`의 값이 된다(3장, 5장, 8장).
2. 추가. `Dataset.append`가 기록을 데이터셋의 끝에 추가한다. 데이터셋을 변경하는 함수는 이 함수 하나이며, 이전 기록은 변경하지 않는다(3장).
3. 현재 상태의 계산. `View.lean`의 `Dataset.view`가 사건과 상태로부터 현재 상태를 계산한다. 계산 결과는 저장하지 않는다(3장).
4. 판정. 검사, 분류, 질의는 현재 상태를 읽는다(4장, 7장, 10장).

기록은 추가한 순서대로 저장되는 로그이고, 판정은 기록을 집합으로 해석한다. 따라서 같은 문장이나 사건이 두 번 기록되어도 판정은 변경되지 않는다.

## 1.5 일치를 보장하는 정리

검사, 분류, 질의의 정리는 계산 함수와 명세 수준의 정의가 같은 판정을 내린다는 진술이다. 명세 수준의 정의는 판정의 의미를 Lean의 명제로 작성한 것이며, 실행 속도를 고려하지 않고 읽기 쉽게 작성하였다. 계산 함수는 실행마다 색인을 만들어 빠르게 판정한다. 따라서 사용자는 계산 함수의 코드를 읽지 않고 명제의 정의만 확인하면 된다. SHACL 일치 정리는 같은 방법으로 내보낸 SHACL의 판정과 검사기의 판정을 비교한다.

| 정리 | 위치 | 내용 | 기준 |
|---|---|---|---|
| `check_sound`, `check_complete` | `CheckSound.lean` | 검사 결과에 위반이 없는 것은 데이터셋이 규칙의 의미 `Dataset.Satisfies`를 만족하는 것과 동치이다 | AC-09(1) |
| `Graph.mem_instances`, `Graph.classified_fixpoint`, `Graph.classified_least` | `ClassifySound.lean` | 분류 결과는 정의식의 최소 고정점 `Graph.Classified`와 같다 | AC-09(2) |
| `localCheck_sound`, `apply_preserves` | `Preserve.lean` | 규칙을 만족하는 데이터셋에 국소 검사를 통과한 기록을 추가한 결과도 규칙을 만족한다 | AC-09(3) |
| `Shacl.shacl_agreement` | `ShaclAgree.lean` | 내보낸 SHACL을 Lean으로 작성한 SHACL 의미 모형에서 판정한 위반은 검사기가 보고한 규칙 위반과 같다 | AC-09(4) |
| `Dataset.append_extends`, `apply_extends` | `Dataset.lean`, `Submit.lean` | 기록을 추가한 뒤의 데이터셋은 이전 데이터셋을 접두어로 가진다 | AC-06 |
| `Query.mem_run` | `QuerySound.lean` | 질의의 결과 행은 질의의 의미 `Query.Answers`를 만족하는 행과 같다 | 명세 F2-12 |

SHACL 일치 정리는 스키마와 데이터가 내보내기의 전제 조건을 만족할 때 성립한다. 전제 조건은 `Schema.problems`, `Shacl.problems`, `Shacl.dataProblems`가 모두 빈 목록이라는 것이다. `shacl` 명령은 이 조건을 확인하고, 만족하지 않으면 내보내기를 거부한다(9장). 대응 규칙과 미정 목록은 SHACL로 내보내지 않으므로 이 정리의 범위에 포함되지 않는다(명세 F17).

AC-09의 네 정리는 `evals/Statements.lean`에 고정한 문장으로 다시 진술되어 있다. 평가 하네스는 이 파일을 컴파일하여 정리의 문장이 약해지지 않았는지 확인한다. 또한 `#print axioms`로 각 정리가 표준 공리(propext, Classical.choice, Quot.sound)만 사용하는지 확인한다(명세 T11, AC-09).
