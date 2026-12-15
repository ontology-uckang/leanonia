# M10 문서, 사용자 프로젝트, 최종 점검 설계

## 1. 범위

M10은 첫 버전의 문서와 마무리 점검을 수행한다. 구성은 다음과 같다.

- README. 영문 README 하나에 설치, 예제 실행, 첫 사용 흐름, 명령과 종료 코드, API, 입력 형식, SHACL 내보내기의 범위, 정리, 제한 사항, 가정한 동작, 평가, 라이선스를 기록한다.
- 사용자 프로젝트. `evals/cases/consumer/`는 README의 첫 사용 흐름대로 작성한 Lake 프로젝트이며, leanonia를 경로 의존성으로 가져온다.
- API 문서. `docs/api/`에 영문 문서 9개를 작성한다.
- 설계 해설. `docs/commentary/`에 한국어 해설 11개 파일을 작성하고, 코드 인용을 앵커로 원본과 연결한다(W7).
- 변경 내역. `CHANGELOG.md`에 0.1.0의 내용을 기록한다.
- 하네스. `ac-13`이 README의 절 제목, 사용자 프로젝트의 빌드와 실행, 해설과 README의 코드 인용을 검사한다.
- 최종 점검. 경계 상황 10개를 명세 SC5와, 고정 정리 4개를 EVAL AC-09의 문장과 대조한다.

명세의 근거는 F1, F2-11, P10, W5, W7, U8, T9, LG5, M3, N1, I1, N8, SC5, T11이다. 수용 기준은 AC-13, AC-09와 AC-10의 최종 판정이다(명세의 마일스톤 표 10행). 핵심 타입(D1)과 라이브러리의 계산은 변경하지 않는다. 라이브러리의 Lean 파일은 해설의 앵커 줄만 추가한다.

표본은 `m10-samples/`에 있다. 측정은 저장소 커밋 `7ebb544`의 사본(`.git` 제외)에서 수행하였으며, 이 시점에 M9는 병합되지 않았다.

- `README.md`. README의 전체 초안이다. 측정한 출력과 오류 메시지를 포함한다.
- `consumer/`. 사용자 프로젝트의 7개 파일이며, 사본에서 빌드하고 실행하였다.
- `ac13.py`. `evals/run.py`에 추가할 코드이다. 표준 라이브러리만 사용하며 주석이 없다.
- `api-outline.md`. API 문서 9개의 절 구성과 README의 연결 대상이다.
- `commentary/plan.md`. 해설의 장 목록과 앵커 목록이다.
- `commentary/02-schema.md`. 해설 한 장의 표본이며, 앵커 하나를 인용한다.
- `CHANGELOG.md`. 변경 내역의 초안이다.

설계는 arena 없이 위임 한 번으로 작성하였다. M10은 새 계산이나 증명을 포함하지 않으며, 결정은 문서의 형식과 검사 방법에 한정된다.

## 2. README의 구성 (결정 1)

### 2.1 절과 내용

README는 다음 순서의 2단계 제목으로 구성한다. 굵게 표시한 다섯 제목은 AC-13이 검사하는 제목이다.

| 순서 | 제목 | 내용 | 출처 |
|---|---|---|---|
| 1 | `# leanonia` | P10의 첫 문장, 한 문단의 소개, 버전과 라이선스 | P1, P10 |
| 2 | **`## Installation`** | elan, Lean 4.36.0, 의존성의 Git 형식과 경로 형식, 첫 빌드 시간 | F1(1), 4절의 측정 |
| 3 | `## Run the examples` | 예제 3개의 명령과 측정한 출력 | F2-10 |
| 4 | **`## First use`** | 첫 사용 흐름 7단계 | F1, 3절 |
| 5 | `## Commands and exit codes` | 명령 7개와 종료 코드 0, 1, 2의 표 | 각 설계의 명령 절 |
| 6 | **`## API`** | `import Leanonia`와 API 문서 9개의 표 | 5절 |
| 7 | **`## Input formats`** | 형식과 확장자, H-RDF 어휘, QUDT 값 노드, 자료형, 가져오기의 차이 | F16, F20, M3·M4 설계 |
| 8 | **`## SHACL export scope`** | 내보내는 항목과 제외하는 항목, 정리의 범위, 거부하는 규칙, 입력 파일에서의 차이 10개 | F17, M8 설계 19절 |
| 9 | `## Theorems` | 고정 정리 4개와 확인 명령 | AC-09, T11 |
| 10 | `## Limitations` | 설계 문서의 제한 사항 | 2.3절 |
| 11 | `## Assumed behaviour` | `evals/QUESTIONS.md`의 Q1~Q6과 적용한 추천안 | 2.4절 |
| 12 | `## Evaluation` | 평가 명령, Python 3.12, 대조 도구의 가상 환경 | T10 |
| 13 | `## Deployment, secrets, and environment variables` | 배포, 비밀 값, 환경 변수가 없음 | I1, N8, N1 |
| 14 | `## Documentation` | `docs/api/`, `docs/commentary/`, `docs/design/` | W5, W7 |
| 15 | `## License` | Apache-2.0 | LG5 |

첫 문장은 "leanonia is an ontology library with proofs, for knowledge graph engineers who are new to Lean."이다. P10은 대상 중심의 문장을 선택하였고, 이 문장은 `CLAUDE.md`의 첫 문장과 같은 내용이다.

### 2.2 AC-13의 제목 규칙

`ac-13`은 README의 줄에서 줄 끝 공백을 제거한 뒤, `## Installation`, `## First use`, `## API`, `## Input formats`, `## SHACL export scope`의 다섯 줄이 있는지 확인한다. 제목의 단계는 2단계로 한정하고 순서는 검사하지 않는다.

정확히 일치하는 줄을 요구한 이유는 다음과 같다. EVAL은 "제목으로 확인한다"고 기록하였다. 부분 문자열 비교는 `## API reference`나 `### API`도 허용하며, 이 경우 다른 절이 같은 제목을 사용해도 통과한다. 순서는 EVAL에 없으므로 검사하지 않는다. 다섯 제목은 `README_SECTIONS` 상수 하나에 두었으며, 제목을 변경하면 이 상수도 수정한다.

### 2.3 제한 사항

제한 사항은 각 설계 문서가 M10에 전달한 항목을 수집하여 영역별로 분류하였다. 표본의 `## Limitations`가 그 결과이다.

| 영역 | 출처 |
|---|---|
| 스키마와 빌드 | 명세 F12, M1 설계 6절(목록 리터럴 32개), M7 설계 11절(정의식은 자기 맥락만 사용) |
| 검사 | 명세 F12, M1 설계 6절(현재 상태만 검사), M6 설계 11절(`not` 조건, 대응 규칙의 미정 상태 없음) |
| 사건과 액션 | M5 설계 13절, M6 설계 11절(`run`의 진단, 유형 변경 단계의 대응 규칙 선택) |
| 분류와 질의 | M7 설계 11절, M9 설계 13절 |
| 가져오기 | M3 설계 11절, M4 설계 12절 |
| SHACL | M8 설계 19.1~19.2절(입력 파일에서의 차이 10개, 거부하는 규칙) |

가져오기의 제한 가운데 형식과 직접 관련된 항목(시간대가 있는 날짜, RDF 1.2, 상대 IRI, 원격 컨텍스트, 표준과 다른 처리 4가지)은 `## Input formats`에 기록하였다. SHACL의 제한은 `## SHACL export scope`에 기록하였다. 따라서 `## Limitations`에는 두 절에 포함되지 않은 항목만 둔다.

### 2.4 가정한 동작

`evals/QUESTIONS.md`의 Q1~Q6은 모두 추천안 1로 진행 중이며, decisions.tsv에 `ASSUMED`로 기록되어 있다. README의 `## Assumed behaviour`는 이 여섯 항목을 사용자의 관점에서 설명한다. 질문의 번호와 결정 기록의 번호는 사용하지 않는다. `.gitignore`가 `evals/QUESTIONS.md`와 `decisions.tsv`를 제외하므로, 공개 저장소의 README는 두 파일에 연결할 수 없다.

### 2.5 M9 이후 다시 측정할 내용

표본의 출력은 M9 이전의 저장소에서 측정하였다. M10-2는 M9 종료 후 다음 내용을 다시 측정하여 README를 수정한다.

- `## Run the examples`의 제조 설비 출력. M9-2가 `partOf`, `line_3`, `site_1`을 추가하므로 쿼드 수와 개체 수가 변경된다.
- `query` 명령의 예와 사용법 줄. 표본의 `query` 행은 M9 설계 8절의 형식으로 작성하였으며 측정하지 않았다.
- 깨끗한 빌드 시간(표본 21 s)과 Git 의존성의 첫 빌드 시간(표본 17 s).

## 3. 첫 사용 흐름 (결정 2)

### 3.1 단계

F1의 네 단계를 README의 7단계로 구성하였다.

| README 단계 | 내용 | F1 |
|---|---|---|
| 1. Create a Lake project | `lake new lab exe.toml` | (1) |
| 2. Add leanonia | `lakefile.toml`에 `[[require]]`와 `Lab` 라이브러리 추가 | (1) |
| 3. Write the schema | 제조 설비 예제를 복사하여 기본 맥락과 관점 하나를 작성 | (2) |
| 4. Build and read the errors | 측정한 오류 메시지 4개 | (3) |
| 5. Write the main function | `Leanonia.cli`를 호출하는 한 줄 | (4) |
| 6. Write a data file | 오기 하나와 미정 자리 하나를 포함한 TriG | (4) |
| 7. Check the data | `lake exe lab check data.trig`와 측정한 출력 | (4) |

3단계의 `Lab.lean`, 5단계의 `Main.lean`, 6단계의 `data.trig`는 사용자 프로젝트의 파일을 그대로 인용한다. 각 코드 블록 앞에 `<!-- src: evals/cases/consumer/Lab.lean -->` 형식의 줄을 두며, `ac-13`이 파일 전체와 대조한다(7.2절). 따라서 README의 흐름과 시험하는 프로젝트가 서로 달라지면 `ac-13`이 실패한다.

`lake new`가 만드는 `Main.lean`은 5단계에서 교체한다. `lake new`는 `.gitignore`(`/.lake`), `README.md`, `.github/`도 만들며, README는 이 파일을 언급하지 않는다.

### 3.2 의존성 형식

두 형식을 모두 측정하였다.

| 형식 | `[[require]]` | 첫 빌드 | 비고 |
|---|---|---|---|
| Git | `git = "https://github.com/<owner>/leanonia"`, `rev = "v0.1.0"` | 17.4 s | 측정은 사본 저장소의 로컬 경로와 태그 `v0.1.0`으로 수행하였다. 매니페스트에 `type = git`, `inputRev = v0.1.0`이 기록되었다 |
| 경로 | `path = "../leanonia"` | 2.2 s | leanonia가 이미 빌드된 경우이다. 사용자 프로젝트는 경로 형식을 사용한다 |

README의 `## Installation`은 Git 형식을 먼저 제시한다. 사용자 대부분은 leanonia를 복제하지 않고 의존성으로 가져오기 때문이다. 경로 형식은 leanonia를 함께 수정하는 사용자를 위해 기록한다. 두 형식 모두 사용자 프로젝트의 `lean-toolchain`이 `leanprover/lean4:v4.36.0`이어야 한다.

### 3.3 측정한 오류 메시지

`Lab.lean`에 오류를 하나씩 추가하여 `lake build`의 출력을 측정하였다. README에는 다음 네 경우를 기록하였다.

| 경우 | 출력의 첫 줄 |
|---|---|
| 생성자의 오기(`.temprature`) | `error: Lab.lean:35:6: Unknown constant `Lab.Base.Property.temprature`` |
| `match`의 누락된 경우 | `error: Lab.lean:30:2: Missing cases:` |
| `properties` 목록에서 누락된 생성자 | `error: Lab.lean:21:23: could not synthesize default value for field 'properties_complete' ...` |
| 다른 관점의 속성을 사용한 규칙 | `error: Lab.lean:70:76: Unknown constant `Lab.Chem.Property.temperature`` |

첫 번째 경우에 Lean은 이름을 추론한 근거를 `Note:` 줄로 추가 출력한다. 세 번째 경우에는 `decide`가 거짓으로 판정한 명제가 두 번째 오류로 출력된다. 줄과 열의 번호는 표본 `Lab.lean`의 위치이며, M10-2는 README의 `Lab.lean`을 변경하면 다시 측정한다.

### 3.4 실행 파일의 이름 (ASSUMED)

사용자 프로젝트의 실행 파일은 `lab`이며, 데이터는 `lake exe lab check data.trig`로 검사한다. `Main.lean`은 예제와 같은 한 줄 `def main (args : List String) : IO UInt32 := Leanonia.cli Lab.ontology Lab.app args`이다.

F1(4)는 `lake exe check data.trig`로 기록하였다. 이 형식을 그대로 따르면 실행 파일의 이름이 `check`가 되고, `main`은 `"check" :: args`를 `cli`에 전달해야 한다. 이 경우 `classify`, `shacl`, `run`, `query`를 사용하려면 실행 파일이 하나 더 필요하다. 예제 3개는 프로젝트 이름의 실행 파일 하나로 모든 명령을 제공하므로, 첫 사용 흐름도 같은 형식을 사용하였다. F1의 "leanonia는 실행 파일을 만드는 함수를 제공한다"는 `Leanonia.cli`가 충족한다. 이 결정은 10절의 열린 항목 1이다.

## 4. 사용자 프로젝트 (결정 3)

### 4.1 파일

`evals/cases/consumer/`는 하네스 작업(M10-1)이 작성한다. 파일은 표본 `m10-samples/consumer/`와 같다.

| 파일 | 내용 |
|---|---|
| `lakefile.toml` | 패키지 `lab`, `[[require]] name = "leanonia"`, `path = "../../.."`, 라이브러리 `Lab`, 실행 파일 `lab` |
| `lean-toolchain` | `leanprover/lean4:v4.36.0` |
| `lake-manifest.json` | Lake가 생성한 매니페스트. 경로 의존성 하나 |
| `Lab.lean` | 기본 맥락(`run`, `label`, `temperature`, 규칙 `temperature-max`)과 관점 `chem`(`reaction`, `product`) |
| `Main.lean` | `Leanonia.cli`를 호출하는 한 줄 |
| `data.trig` | 오기 `lab:temprature`, 범위를 초과한 온도, 사건을 기다리는 미정 자리 |
| `expected.txt` | AC-10과 같은 형식의 기대 결과 |

`expected.txt`는 사례의 설계에서 작성하였다. 오기로 인해 `run_2`의 `slot(temperature)`가 위반되고, 160.0 ℃는 `temperature-max`를 위반하며, 미정 자리 하나가 보류되고, 알 수 없는 술어 하나가 보고된다. 종료 코드는 1이다. 실행 결과는 이 기대와 일치하였다.

### 4.2 측정

| 측정 | 결과 |
|---|---|
| 첫 빌드(사용자 프로젝트의 `.lake` 없음, leanonia 빌드 완료) | 2.2 s, 작업 96개. `Lab`, `Main`, `lab:exe`만 빌드 |
| 다시 빌드 | 0.2 s |
| 저장소 루트의 `lake clean` 후 `lake build` | 21.3 s, 작업 150개 |
| 위의 루트 빌드 후 사용자 프로젝트의 `.lake`를 유지한 빌드 | 0.2 s |
| 위의 루트 빌드 후 사용자 프로젝트의 `.lake`를 삭제한 빌드 | 2.1 s |
| `lake exe lab check data.trig --json` | 0.4 s, 종료 코드 1 |
| 사용자 프로젝트 빌드 후 루트의 `lake build` | 다시 빌드한 모듈 없음 |

Lake는 경로 의존성의 빌드 결과를 루트의 `.lake/build`에서 재사용한다. 사용자 프로젝트를 빌드하는 동안 루트 `.lake` 아래의 파일은 변경되지 않았다. 빌드가 생성하는 파일은 사용자 프로젝트의 `lake-manifest.json`과 `.lake/`(`.lake/build/bin/lab.exe` 등)이다.

### 4.3 저장소의 처리

`lake-manifest.json`은 커밋한다. 경로 의존성의 매니페스트에는 커밋 해시가 없으며, 다시 빌드한 뒤에도 내용이 같았다. 커밋하지 않으면 매 평가마다 파일이 생성되어 `git status`에 추적되지 않은 파일로 나타난다.

`.lake/`는 첫 커밋(`5b43cd4`)의 `.gitignore`에 이미 `/evals/cases/consumer/.lake/`로 포함되어 있다. 측정 사본에서 사용자 프로젝트를 빌드하고 `ac-13`을 실행한 뒤 `git status --short --ignored`는 무시된 두 경로(`evals/cases/consumer/.lake/`, `evals/last.json`)만 출력하였다.

사용자 프로젝트는 저장소 안의 위치에서 빌드한다. 임시 폴더에 복사하면 `path = "../../.."`가 저장소 루트를 의미하지 않는다. 경로를 하네스가 다시 작성하는 방법은 README의 흐름과 시험하는 파일이 달라지므로 사용하지 않았다.

### 4.4 시간 예산

`ac-13`의 사용자 프로젝트 사례는 G1 이후에 실행되므로 leanonia를 다시 빌드하지 않는다. 사례의 시간은 빌드 0.2~2.2 s와 실행 0.4 s이다. 측정 사본의 전체 평가는 34.1 s이었으며, 대조 도구의 가상 환경이 없어 G4, ac-03, ac-08은 실행되지 않았다. 저장소의 마지막 전체 평가는 62 s이었다. 두 값 모두 예산 900 s의 10% 미만이다.

## 5. API 문서 (결정 4)

API 문서는 `docs/api/`에 영문으로 작성한다(W5). 파일은 사용자의 작업 단위로 구분한다. 각 파일의 절 구성과 근거 자료는 `m10-samples/api-outline.md`에 있다.

| 파일 | 제목 | 주요 이름 |
|---|---|---|
| `schema.md` | Write a schema | `Schema`, `Range`, `Rule`, `Test`, `ValueTest`, `Path`, `Condition`, `Definition`, `Ontology`, `Binding` |
| `data.md` | Lean data and datasets | `Records`, `Event`, `Status`, `Dataset.append`, `Dataset.view` |
| `checker.md` | Check data | `check`, `Finding`, `Dataset.Satisfies`, 표와 JSON 보고 |
| `actions.md` | Actions and events | `Action`, `Args`, `Step`, `Dataset.apply`, `localCheck`, `run` 명령 |
| `classification.md` | Classify by definitions | `Graph.Classified`, `classify`, `classify` 명령 |
| `shacl.md` | Export SHACL | `shacl` 명령, 규칙 형식별 shape, `Shacl.shacl_agreement` |
| `queries.md` | Query data | `Query`, `Query.run`, `Query.csv`, `query` 명령 |
| `commands.md` | The command line | `App`, `cli`, 명령 7개, 파일 인수 |
| `theorems.md` | Theorems | 고정 정리 4개와 그 밖의 정리 |

README는 개요와 첫 사용 흐름을 제시하고, 이름별 설명은 API 문서에 둔다. README에 모든 필드를 기록하면 README가 첫 사용자에게 지나치게 길어진다. 각 문서는 다루는 이름을 절의 순서대로 나열하고, 이름마다 정의한 모듈을 기록한다. 사용자는 `Leanonia`만 가져오므로 모듈 이름은 원본을 읽는 독자를 위한 정보이다. `schema.md`만 사용 방법으로 시작한다. 다른 문서는 참조 자료이다.

README의 절과 API 문서의 연결은 다음과 같다. 연결이 없는 절은 `## Installation`과 `## Limitations`이다.

| README 절 | 연결하는 문서 |
|---|---|
| `## First use` | `schema.md`(필드), `commands.md`(`check`의 선택 인수) |
| `## Run the examples` | `commands.md` |
| `## API` | 9개 모두 |
| `## Input formats` | `data.md` |
| `## SHACL export scope` | `shacl.md` |
| `## Theorems` | `theorems.md` |

API 문서의 Lean 예시는 모두 컴파일되어야 한다. M10-3은 문서의 예시를 임시 파일 하나에 수집하여 `lake env lean`으로 확인한다. `queries.md`와 `commands.md`는 M9가 병합된 코드에서 작성한다.

## 6. 설계 해설 (결정 5)

### 6.1 위치와 장

해설은 `docs/commentary/`에 한국어로 작성한다. 파일은 목차 `README.md`와 장 10개이다. 장의 목록, 각 장이 설명하는 질문, 명세의 근거, 참고하는 설계 문서는 `m10-samples/commentary/plan.md` 2절에 있다.

| 장 | 파일 | 인용 |
|---|---|---|
| 1 | `01-overview.md` | `evals/cases/consumer/Main.lean`(파일 전체) |
| 2 | `02-schema.md` | `schema`, `range`, `derived-rules` |
| 3 | `03-data.md` | `slot`, `dataset`, `append`, `append-extends` |
| 4 | `04-rules.md` | `rule`, `test-holds`, `satisfies`, `check-sound` |
| 5 | `05-events.md` | `local-check` |
| 6 | `06-contexts.md` | `ontology`, `binding`, `binds` |
| 7 | `07-classification.md` | `classified` |
| 8 | `08-import.md` | `evals/cases/consumer/data.trig`(파일 전체) |
| 9 | `09-shacl.md` | `shacl-agreement` |
| 10 | `10-queries.md` | `query` |

해설은 설계 문서와 독자가 다르다. 설계 문서는 구현 작업을 위한 기록이며 arena의 경과와 기각한 대안을 포함한다. 해설은 완성된 코드를 읽는 독자(U8, T9)에게 선언의 이유를 설명한다. 따라서 해설은 설계 문서의 절을 근거로 인용하되, 그 내용을 반복하지 않는다.

### 6.2 앵커

앵커는 18개이며, 앵커를 추가하는 원본 파일은 10개이다. 파일, 앵커 이름, 감싸는 선언은 `plan.md` 3절의 표에 있다.

| 원본 파일 | 앵커 | 작업 |
|---|---|---|
| `Leanonia/Value.lean` | `range`, `slot` | M10-4 |
| `Leanonia/Schema.lean` | `schema`, `derived-rules` | M10-4 |
| `Leanonia/Dataset.lean` | `dataset`, `append`, `append-extends` | M10-4 |
| `Leanonia/Rule.lean` | `rule` | M10-5 |
| `Leanonia/Semantics.lean` | `test-holds`, `satisfies`, `binds` | M10-5 |
| `Leanonia/CheckSound.lean` | `check-sound` | M10-5 |
| `Leanonia/Preserve.lean` | `local-check` | M10-5 |
| `Leanonia/Ontology.lean` | `binding`, `ontology` | M10-5 |
| `Leanonia/Semantics.lean` | `classified` | M10-6 |
| `Leanonia/ShaclAgree.lean` | `shacl-agreement` | M10-6 |
| `Leanonia/Query.lean` | `query` | M10-6 |

작업별로 앵커를 추가하는 원본 파일은 M10-4가 3개, M10-5가 5개, M10-6이 3개이다. `Semantics.lean`은 M10-5와 M10-6에서 모두 수정한다. 라이브러리 모듈 가운데 정의와 정리의 문장이 있는 모듈만 선택하였다. 계산 모듈(`Check`, `Classify`, `Shacl`, `Import`)의 함수는 길이가 길어 인용하지 않고, 해설에서 이름과 위치만 언급한다.

### 6.3 인용 형식

W7의 형식을 따른다. 코드 블록 직전 줄에 `<!-- src: <파일>#<앵커> -->`를 두고, 원본에는 `-- ANCHOR: <앵커>`와 `-- ANCHOR_END: <앵커>`를 둔다. 경로는 저장소 루트 기준이다. 인용 블록은 두 앵커 줄 사이의 줄과 같아야 하며, 다른 앵커 줄은 인용에 포함하지 않는다. 앵커는 선언의 앞줄과 뒷줄에 두고 증명의 중간에는 두지 않는다.

`#<앵커>`가 없는 `<!-- src: <파일> -->`는 파일 전체를 인용한다. 이 형식은 W7을 확장한 것이며(ASSUMED), 사용자 프로젝트의 파일에만 사용한다. 사용자 프로젝트의 파일에 앵커 줄을 두면 README가 인용하는 `Lab.lean`과 사용자가 복사하는 코드에 앵커 줄이 포함되기 때문이다.

### 6.4 앵커와 주석 검사

`new-comments.ps1`은 Lean 파일에서 `--`로 시작하는 새 줄을 모두 출력하므로 앵커 줄도 출력한다. CLAUDE.md는 앵커 줄을 주석으로 간주하지 않는다. 따라서 M10-4~M10-6의 커밋 전 검사에서 주 대화는 `ANCHOR`를 포함한 줄을 제외한 나머지가 없는지 확인한다. 이 처리는 10절의 열린 항목 3이다.

### 6.5 표본

`m10-samples/commentary/02-schema.md`는 2장의 일부이며 `Leanonia/Schema.lean#schema`를 인용한다. 측정 사본의 `Schema.lean`에 `structure Schema` 전체를 감싸는 앵커를 추가하고 이 장을 `docs/commentary/`에 복사하여 `ac-13`을 실행하였다(7.4절). 앵커를 추가하면 `Schema.lean`과 이를 가져오는 모듈이 다시 컴파일되었다. `Value.lean`의 앵커는 라이브러리 전체를 다시 컴파일한다.

## 7. 하네스 ac-13 (결정 6)

### 7.1 사례

`ac_documents`는 G1이 통과한 경우에만 실행하며, 다음 사례의 결과를 `case_summary`로 보고한다.

| 사례 | 검사 |
|---|---|
| `README` | `README.md`가 있고, 2.2절의 다섯 제목이 있으며, README의 코드 인용이 원본과 일치한다 |
| `consumer` | `lakefile.toml`이 있고, `lake build`가 성공하며, `lake exe lab`의 실행 결과가 `expected.txt`와 일치한다 |
| `commentary` | `docs/commentary/*.md`에 코드 인용이 하나 이상 있다 |
| `docs/commentary/<장>.md` | 장마다 하나의 사례이며, 장의 코드 인용이 모두 원본과 일치한다 |

요약 줄에는 해설 파일의 수와 인용의 수를 추가한다. `commentary` 사례는 해설이 없거나 인용이 없는 상태를 실패로 처리하기 위해 두었다. 이 사례가 없으면 해설 폴더가 없을 때 `ac-13`이 README와 사용자 프로젝트만으로 통과한다.

사용자 프로젝트의 실행 결과는 AC-10의 함수(`edge_case_problems`, `edge_run_problems`)로 대조한다. 두 함수는 제조 설비 실행 파일을 고정하여 사용하므로, 실행할 명령을 인수로 받도록 변경하였다. 기본값은 기존의 제조 설비 실행 파일이므로 AC-10의 동작은 변경되지 않는다.

### 7.2 대조 규칙

- 인용 줄은 `<!-- src: ([^#\s]+)(?:#(\S+))? -->`와 일치하는 줄이다. 줄 앞뒤의 공백은 무시한다.
- 인용 블록은 인용 줄의 다음 줄에서 시작하는 펜스 코드 블록이다. 다음 줄이 펜스가 아니거나 닫는 펜스가 없으면 오류이다.
- 앵커 줄은 `\s*-- ANCHOR(_END)?: (\S+)\s*`와 전체가 일치하는 줄이다.
- 두 쪽의 줄에서 줄 끝 공백만 제거하고, 줄의 목록 전체를 비교한다. 빈 줄과 들여쓰기는 정규화하지 않는다.
- 원본 파일은 한 번만 읽고 앵커 구간을 계산한다. 그 파일의 앵커가 짝을 이루지 않으면, 그 파일을 인용하는 모든 인용에서 오류를 보고한다.

오류 메시지는 다음과 같다. 메시지 앞에는 인용 줄의 번호와 `<파일>#<앵커>`가 붙는다.

| 경우 | 메시지 |
|---|---|
| 인용 뒤에 코드 블록이 없음 | `no fenced code block right after the src line` |
| 원본 파일이 없음 | `<파일> is missing` |
| 앵커가 없음 | `no ANCHOR <앵커>` |
| 시작 줄이 없는 `ANCHOR_END` | `line <n>: ANCHOR_END <앵커> has no ANCHOR before it` |
| 같은 앵커가 두 번 시작됨 | `line <n>: ANCHOR <앵커> appears twice` |
| 끝 줄이 없는 `ANCHOR` | `line <n>: ANCHOR <앵커> has no ANCHOR_END` |
| 내용이 다름 | `quote line <i> is '<인용>', source has '<원본>'` |
| README의 제목이 없음 | `no section heading ## <제목>` |

### 7.3 `evals/run.py`의 변경

M10-1은 `m10-samples/ac13.py`를 다음과 같이 적용한다.

1. 상수 7개(`README`, `README_SECTIONS`, `CONSUMER`, `CONSUMER_EXE`, `COMMENTARY`, `SOURCE_QUOTE`, `ANCHOR`)를 `SHACL_FILES` 정의 뒤에 추가한다.
2. `edge_run_problems`와 `edge_case_problems`를 표본의 정의로 교체한다. 변경은 `command` 인수뿐이다.
3. 나머지 함수 8개를 `ACS` 앞에 추가한다.
4. `"ac-13": Criterion(2, not_implemented)`를 `Criterion(2, ac_documents)`로 변경한다.

새로 가져오는 모듈은 없다. 표본은 측정 사본의 `run.py`에 이 순서로 적용하였으며, 적용 후 `--only ac-10 --only ac-11`의 결과(10개 중 10개, 3개 중 3개)는 변경되지 않았다.

### 7.4 측정

측정 사본에서 `python -I -X utf8 evals/run.py --only ac-13`을 실행한 결과는 다음과 같다.

| 상태 | 결과 |
|---|---|
| 사용자 프로젝트만 있음(M10-1 종료 상태) | `FAIL 1 of 3 cases match; 0 commentary files, 0 quotes`. `README.md is missing`, `docs/commentary has no quoted code block`. 0.78 s |
| 표본 README, 표본 장, `Schema.lean`의 앵커 추가 | `pass 4 of 4 cases match; 1 commentary files, 1 quotes`. 앵커로 인한 다시 컴파일을 포함하여 21.3 s |
| README의 `## API`를 `## API reference`로 변경, README의 `Lab.lean` 인용 한 줄 변경, `expected.txt`의 종료 코드 변경, 장의 인용 한 줄 변경과 다른 한 줄의 줄 끝 공백 추가 | `FAIL 1 of 4`. 네 경우의 메시지가 각각 보고되고, 줄 끝 공백은 보고되지 않음 |
| 장의 앵커 이름을 `schemas`로 변경 | `FAIL 3 of 4`. `no ANCHOR schemas` |
| `ANCHOR_END: schema`를 삭제하고 `ANCHOR_END: other`를 추가 | `FAIL 3 of 4`. 짝이 없는 두 줄과 내용의 차이가 보고됨 |
| 원래 상태로 복원 | `pass 4 of 4` |
| 사용자 프로젝트의 `.lake` 삭제 | `pass 4 of 4` |

같은 사본에서 전체 평가를 실행하였다. `ac-13`을 포함한 기준이 통과하였고, 실패한 기준은 가상 환경이 필요한 G4, ac-03, ac-08과 M9의 ac-12뿐이었다. 경과 시간은 34.1 s이었다.

## 8. 변경 내역 (결정 7)

`CHANGELOG.md`는 저장소 루트에 영문으로 작성한다. 형식은 Keep a Changelog를 참고하되 외부 링크는 두지 않는다. 버전 제목은 `## 0.1.0 - YYYY-MM-DD`이며, 그 위에 `## Unreleased`를 둔다. 0.1.0은 `### Added`만 가지며, 사용자가 사용할 수 있는 기능을 마일스톤 순서로 기록한다. 내부 모듈의 이름과 작업 번호는 기록하지 않는다.

0.x에서는 부 버전이 API를 변경할 수 있다. 이러한 변경은 `### Changed`나 `### Removed`에 기록한다는 문장을 파일의 첫 문단에 둔다. 날짜는 M10-7이 완료되는 날로 기록한다(ASSUMED). 공개 전에 내용이 변경되면 `## Unreleased`에 기록하고 0.1.1로 공개한다.

## 9. 최종 점검 (결정 8)

### 9.1 경계 상황 10개

M10-7은 사례마다 명세 SC5의 문장, 사례의 데이터, `expected.txt`, 실제 출력을 비교한다. 하네스는 기대와 출력의 일치만 확인하므로, 이 점검은 기대 결과가 명세의 처리를 충분히 포함하는지 확인한다.

| SC5 | 사례 | 실행 | 점검 사항 |
|---|---|---|---|
| 1 | `edge/01` | `check`, `check --strict-vocabulary` | 알 수 없는 어휘가 별도 절로 보고되고 검사가 계속되며, 선택 인수로 위반이 된다 |
| 2 | `edge/02` | `check` | 값과 미정 표시가 함께 있는 자리가 위반이다 |
| 3 | `edge/03` | `check` | 한 미정 자리를 확정된 사건 둘이 채우면 위반이다 |
| 4 | `edge/04` | `check` | 받을 수 없는 타입의 채움이 위반이다 |
| 5 | `edge/05` | `check`, `check --strict-vocabulary` | 관점 맥락에 있는 다른 관점의 어휘가 위반이다 |
| 6 | `edge/06` | `check` | 대응 규칙이 없는 해석의 차이는 위반이 아니고, 대응 규칙이 있을 때만 위반이다 |
| 7 | `edge/07` | `classify`, `check` | 순환하는 정의식이 고정점까지 분류되고, 자기 순환만 있는 개체는 분류되지 않는다 |
| 8 | `edge/08` | `check` | 단위가 다른 수치는 변환하지 않고 위반이다 |
| 9 | `edge/09` | `check` 5회 | 구문 오류마다 파일 이름과 줄 번호를 보고하고 종료 코드 2이며, 위반 목록을 출력하지 않는다 |
| 10 | `edge/10` | `check` | 형식이 다른 리터럴이 위반이다 |

SC5-6과 SC5-7은 문장에 두 경우가 포함되어 있다. 점검은 두 경우가 모두 데이터와 기대 결과에 있는지 확인한다.

### 9.2 고정 정리 4개

M10-7은 EVAL AC-09의 문장과 `evals/Statements.lean`의 문장을 비교하고, `#print axioms`와 공허하지 않음을 보이는 `example`을 확인한다.

| AC-09 | `Statements.lean` | 점검 사항 |
|---|---|---|
| (1) 건전성 | `ac09_check_sound`, `ac09_check_complete`, `ac09_check_settled` | 위반이 없으면 `d.Satisfies`가 성립한다. `Dataset.Satisfies`의 네 필드가 명세의 "모든 규칙"에 해당하는지 확인한다 |
| (2) 분류의 정확성 | `ac09_classify`, `ac09_classified_fixpoint`, `ac09_classified_least` | 분류기의 결과가 `Graph.Classified`와 같고, `Graph.Classified`가 최소 고정점이다 |
| (3) 보존 | `ac09_preservation`, `ac09_local_check` | 전제와 결론이 모두 `d.Satisfies`이다. EVAL의 "스키마 규칙과 대응 규칙"보다 넓은 전제이므로, M5 설계가 이 범위를 기록하였는지 확인한다 |
| (4) SHACL 일치 | `ac09_shacl_agreement` | 전제 세 개(`Schema.problems`, `Shacl.problems`, `Shacl.dataProblems`가 비어 있음)가 README의 거부 목록과 같고, `Finding.rule`만 대상인지 확인한다 |

(3)과 (4)는 점검에서 판단이 필요한 항목으로 예상된다. (3)의 전제에는 미정 자리와 사건의 조건(`VoidsAlone`, `EventsHold`)이 포함되며, 명세 SC5-2~4는 이를 위반으로 정의한다. (4)의 대상에는 `void(p)`가 포함되지 않으며, M8 설계 4절은 이 행에 대응하는 shape가 없음을 기록하였다.

### 9.3 실패의 처리

| 원인 | 처리 |
|---|---|
| 기대 결과가 명세의 처리를 포함하지 않음 | 하네스 작업으로 사례를 보완한다. 기대 결과는 사례의 설계에서 작성한다 |
| 동작이 명세와 다름 | 라이브러리 수정 작업을 추가하고, 그 작업에서 사례를 다시 확인한다 |
| 고정 문장이 EVAL보다 약함 | `evals/QUESTIONS.md`에 기록하고 보완 인터뷰를 요청한다. 고정 문장은 CLAUDE.md의 조건에서만 수정한다 |
| 명세의 문장이 모호함 | `evals/QUESTIONS.md`에 기록하고 추천안으로 진행한다(W3) |

## 10. 열린 항목

1. 실행 파일의 이름(3.4절). 선택지는 다음과 같다. (1) 실행 파일 `lab` 하나로 모든 명령을 제공하고 `lake exe lab check data.trig`로 실행한다. (2) F1의 문장대로 실행 파일 `check`를 만들고 `main`이 `"check"`를 추가한다. 다른 명령에는 실행 파일이 하나 더 필요하다. (3) 두 실행 파일을 모두 둔다. 추천은 (1)이며, 예제 3개와 같은 형식이고 첫 사용자가 모든 명령을 같은 방법으로 사용한다. ASSUMED로 진행하고 보완 인터뷰에서 확인한다.
2. GitHub 주소와 태그. README의 Git 의존성은 `https://github.com/<owner>/leanonia`와 `rev = "v0.1.0"`을 사용한다. 선택지는 다음과 같다. (1) 보완 인터뷰에서 소유자 이름을 확인하여 M10-2가 기록하고, 태그는 사용자가 공개할 때 만든다. (2) `<owner>`를 유지하고 사용자가 공개할 때 수정한다. 추천은 (1)이다. 공개와 푸시는 사용자가 수행하므로(N1) 태그도 공개 시점에 만든다.
3. 앵커 줄과 주석 검사(6.4절). 선택지는 다음과 같다. (1) 스크립트를 변경하지 않고 주 대화가 `ANCHOR` 줄을 제외하여 확인한다. (2) 사용자가 스크립트에서 앵커 줄을 제외한다. 추천은 (1)이다. 앵커를 추가하는 작업은 세 개이며, 스크립트는 저장소 밖의 사용자 파일이다.
4. 공개 범위와 해설의 근거. PROGRESS의 사용자 항목은 `PROJECT_SPEC.md`, `research/`, `PROGRESS.md`의 공개 여부를 묻는다. 해설은 명세 ID(P1a, F15 등)와 `docs/design/`의 절을 근거로 인용하므로, 명세를 공개하지 않으면 해설의 근거 표시를 수정해야 한다. 추천은 `PROJECT_SPEC.md`와 `docs/design/`을 공개하는 것이다. 공개하지 않기로 하면 M10-4~M10-6은 명세 ID 대신 문장으로 근거를 기록한다.

## 11. 작업 분할

각 작업은 위임 한 번이며, 변경 파일은 10개 이하이고, 새 모듈은 없다.

| 작업 | 새 모듈 | 변경 파일 | 끝 기준 |
|---|---|---|---|
| M10-1 하네스 | 없음 | `evals/run.py`, `evals/cases/consumer/`의 7개, 합계 8개 | `--only ac-13`이 `README`와 `commentary` 사례의 실패를 보고하고 `consumer` 사례는 통과한다 |
| M10-2 README와 변경 내역 | 없음 | `README.md`, `CHANGELOG.md`, 합계 2개 | `--only ac-13`의 `README` 사례가 통과한다 |
| M10-3 API 문서 | 없음 | `docs/api/`의 9개, 합계 9개 | 문서의 Lean 예시를 수집한 임시 파일이 `lake env lean`으로 컴파일된다 |
| M10-4 해설 1 | 없음 | `docs/commentary/README.md`, `01-overview.md`, `02-schema.md`, `03-data.md`, `Leanonia/Value.lean`, `Schema.lean`, `Dataset.lean`, 합계 7개 | `--only ac-13`이 통과하고, 요약 줄이 해설 파일 4개와 인용 8개 이상을 보고한다 |
| M10-5 해설 2 | 없음 | `04-rules.md`, `05-events.md`, `06-contexts.md`, `Leanonia/Rule.lean`, `Semantics.lean`, `CheckSound.lean`, `Preserve.lean`, `Ontology.lean`, 합계 8개 | `--only ac-13`이 통과하고, 요약 줄이 해설 파일 7개와 인용 16개 이상을 보고한다 |
| M10-6 해설 3 | 없음 | `07-classification.md`, `08-import.md`, `09-shacl.md`, `10-queries.md`, `Leanonia/Semantics.lean`, `ShaclAgree.lean`, `Query.lean`, 합계 7개 | `--only ac-13`이 통과하고, 요약 줄이 해설 파일 11개와 인용 20개 이상을 보고한다 |
| M10-7 최종 점검 | 없음 | 없음 | 전체 평가가 모든 관문과 기준을 통과하고, 9절의 대조표 두 개가 모든 행에서 일치한다 |

작업별 지시는 다음과 같다.

- M10-1. 7.3절의 순서로 `ac13.py`를 적용하고, `m10-samples/consumer/`의 7개 파일을 `evals/cases/consumer/`로 복사한다. `--only ac-10 --only ac-11`의 결과가 변경되지 않는지 함께 확인한다.
- M10-2. 표본 README와 CHANGELOG를 복사하고 2.5절의 내용을 다시 측정한다. README의 명령 출력은 주 대화가 명령을 실행하여 확인한다. 열린 항목 2의 답이 없으면 `<owner>`를 유지한다.
- M10-3. `api-outline.md`의 절 구성으로 작성한다. 각 문서는 다루는 Lean 이름을 원본에서 확인한다.
- M10-4~M10-6. `commentary/plan.md`의 장과 앵커를 작성한다. `ac-13`은 장의 누락을 검사하지 않으므로, 끝 기준은 요약 줄의 파일 수와 인용 수로 확인한다. 각 장은 kolint의 결과가 `A 0, B 0`이어야 하며, 150자를 초과하는 문장이 없어야 한다. 앵커를 추가한 뒤 `lake build`와 범위 검사를 실행한다.
- M10-7. 9절의 점검을 수행하고 결과를 대조표로 보고한다. 문제가 발견되면 9.3절에 따라 별도 작업을 추가한다.

M9와 같은 파일을 변경하는 작업은 M10-1(`evals/run.py`, M9-1이 `ac-12`를 추가)과 M10-6(`Leanonia/Query.lean`, M9-3이 작성)이다. M10의 어떤 작업도 `Leanonia/Cli.lean`, `examples/`, `LeanoniaTest/Cli.lean`을 변경하지 않는다. M10-2와 M10-3은 M9의 출력과 이름을 문서에 기록하므로 M9의 결과에 의존한다. 따라서 M10의 모든 작업은 M9가 종료된 뒤 M10-1부터 순서대로 시작한다.

PROGRESS의 M10 항목(M10-1~M10-4)은 이 표의 7개 작업으로 변경한다. 사용자 프로젝트는 PROGRESS에서 M10-2에 포함되어 있었으나, 하네스 작업이 구현 전의 실패를 보고하려면 사용자 프로젝트가 먼저 있어야 하므로 M10-1로 옮겼다.
