# 설계 해설의 장 구성과 앵커 목록

설계 해설은 `docs/commentary/`에 한국어로 작성한다(W5). 독자는 Lean을 처음 사용하는 지식 그래프 엔지니어(U8)와 모든 코드를 읽는 사용자(T9)이다. 해설은 설계의 이유를 설명하며, `docs/design/`에 기록한 arena의 경과와 기각한 후보는 반복하지 않는다. 필요한 경우 설계 문서의 절을 괄호 안에 인용한다.

## 1. 인용 규칙

- 코드 인용은 W7의 형식을 따른다. 인용 블록 직전 줄에 `<!-- src: <파일>#<앵커> -->`를 두고, 원본 파일에는 `-- ANCHOR: <앵커>`와 `-- ANCHOR_END: <앵커>`를 둔다.
- 인용 블록의 내용은 두 앵커 줄 사이의 줄과 같아야 한다. `ac-13`은 줄 끝 공백만 정규화하여 비교한다.
- 파일 전체를 인용할 때는 `#<앵커>`를 생략한다. 이 형식은 consumer 프로젝트의 파일에만 사용한다.
- 앵커는 선언의 앞줄과 뒷줄에 둔다. 증명의 중간에 두지 않는다.
- 앵커가 감싼 선언을 변경하면 인용한 장을 같은 커밋에서 갱신한다(CLAUDE.md). 갱신하지 않으면 `ac-13`이 불일치한 줄을 보고한다.
- 각 장은 "이 장은 ~를 설명한다."로 시작하고, 명세 ID와 수용 기준 ID를 괄호 안에 기록한다.

## 2. 장 목록

| 장 | 파일 | 제목 | 설명하는 질문 | 인용 | 명세 근거 | 참고 설계 문서 | 작업 |
|---|---|---|---|---|---|---|---|
| 목차 | `README.md` | 설계 해설 | 읽는 순서와 장마다 다루는 모듈 | 없음 | W5, W7 | 없음 | M10-4 |
| 1 | `01-overview.md` | 전체 구조 | 하나의 스키마에서 무엇이 생성되고, 어떤 정리가 그 일치를 보장하는가 | `evals/cases/consumer/Main.lean`(전체) | P1, P1a, F1 | m1 3절 | M10-4 |
| 2 | `02-schema.md` | 스키마와 값의 범위 | 클래스와 속성을 열거형과 해석 함수로 작성하는 이유와 빌드 단계에서 검출되는 오류 | `schema`, `range`, `derived-rules` | P1a, P8, F15, AC-02 | m1 4.1~4.3절, m2 3절 | M10-4 |
| 3 | `03-data.md` | 자리 상태와 추가만 하는 저장 | 값의 부재를 표현하는 방법과 기록을 삭제하지 않는 구조 | `slot`, `dataset`, `append`, `append-extends` | SC3d, E1a, D4, D5, D9 | m1 4.5~4.7절, m5 3절 | M10-4 |
| 4 | `04-rules.md` | 규칙의 의미와 검사기의 건전성 | 규칙의 의미를 정의하는 방법과 검사기가 그 의미와 일치한다는 증명 | `rule`, `test-holds`, `satisfies`, `check-sound` | F18, E1a, AC-05, AC-09(1) | m2 3~5절 | M10-5 |
| 5 | `05-events.md` | 사건, 액션, 보존 정리 | 국소 검사만으로 전체 규칙이 유지되는 이유 | `local-check` | SC3e, F19, AC-06, AC-09(3) | m5 5~7절, m6 7절 | M10-5 |
| 6 | `06-contexts.md` | 맥락과 대응 규칙 | 관점마다 스키마를 두는 이유와 활성 여부를 저장하지 않고 계산하는 이유 | `ontology`, `binding`, `binds` | SC3f, SC3g, SC3h, SC5-5, SC5-6, AC-07 | m6 3~6절 | M10-5 |
| 7 | `07-classification.md` | 정의식 분류 | 순환 정의식에 최소 고정점을 사용하는 이유와 규칙의 대상에서 제외하는 이유 | `classified` | SC5-7, F18, AC-11, AC-09(2) | m7 3~5절 | M10-6 |
| 8 | `08-import.md` | 가져오기 | 모든 파일을 읽은 뒤 변환하는 이유, 오류의 종류, 표준과 다르게 처리하는 항목 | `evals/cases/consumer/data.trig`(전체) | SC3b, F16, SC5-1, SC5-9, SC5-10, Q2, Q3 | m3 3~4절, m4 3~6절 | M10-6 |
| 9 | `09-shacl.md` | SHACL 내보내기와 일치 정리 | 렌더링을 정리의 대상으로 정한 이유와 내보내기를 거부하는 규칙 | `shacl-agreement` | F17, AC-08, AC-09(4), Q4, Q5 | m8 3~11절, 19절 | M10-6 |
| 10 | `10-queries.md` | 질의 | 질의를 데이터로 작성하는 이유와 변수가 채워진 값에만 대응하는 이유 | `query` | F2-12, Q6 | m9 3~6절 | M10-6 |

## 3. 앵커 목록

| 번호 | 파일 | 앵커 | 감싸는 선언 | 장 | 작업 |
|---|---|---|---|---|---|
| 1 | `Leanonia/Value.lean` | `range` | `inductive Range`, `Range.El` | 2 | M10-4 |
| 2 | `Leanonia/Value.lean` | `slot` | `inductive Slot` | 3 | M10-4 |
| 3 | `Leanonia/Schema.lean` | `schema` | `structure Schema` | 2 | M10-4 |
| 4 | `Leanonia/Schema.lean` | `derived-rules` | `Schema.derivedRules` | 2 | M10-4 |
| 5 | `Leanonia/Dataset.lean` | `dataset` | `structure Graph`, `structure Graphs`, `structure Dataset` | 3 | M10-4 |
| 6 | `Leanonia/Dataset.lean` | `append` | `Dataset.append` | 3 | M10-4 |
| 7 | `Leanonia/Dataset.lean` | `append-extends` | `Dataset.Extends`, `Dataset.append_extends` | 3 | M10-4 |
| 8 | `Leanonia/Rule.lean` | `rule` | `inductive Test`부터 `structure Rule`까지 | 4 | M10-5 |
| 9 | `Leanonia/Semantics.lean` | `test-holds` | `Test.Holds` | 4 | M10-5 |
| 10 | `Leanonia/Semantics.lean` | `satisfies` | `structure Dataset.Satisfies` | 4 | M10-5 |
| 11 | `Leanonia/CheckSound.lean` | `check-sound` | `check_sound` | 4 | M10-5 |
| 12 | `Leanonia/Preserve.lean` | `local-check` | `localCheck_sound`, `apply_preserves` | 5 | M10-5 |
| 13 | `Leanonia/Ontology.lean` | `binding` | `structure Binding` | 6 | M10-5 |
| 14 | `Leanonia/Ontology.lean` | `ontology` | `structure Ontology` | 6 | M10-5 |
| 15 | `Leanonia/Semantics.lean` | `binds` | `Graphs.Active`, `Graphs.Binds` | 6 | M10-5 |
| 16 | `Leanonia/Semantics.lean` | `classified` | `Graph.Matches`, `Graph.Derives`, `Graph.Closed`, `Graph.Classified` | 7 | M10-6 |
| 17 | `Leanonia/ShaclAgree.lean` | `shacl-agreement` | `Shacl.shacl_agreement` | 9 | M10-6 |
| 18 | `Leanonia/Query.lean` | `query` | M9가 작성한 `Query.Term`, `Query.Atom`, `structure Query` | 10 | M10-6 |

앵커를 받는 원본 파일은 10개이다(`Value`, `Schema`, `Dataset`, `Rule`, `Semantics`, `CheckSound`, `Preserve`, `Ontology`, `ShaclAgree`, `Query`). 작업별로 M10-4는 3개, M10-5는 5개, M10-6은 3개를 수정하며, `Semantics.lean`은 M10-5와 M10-6에서 모두 수정한다. 라이브러리 모듈 31개 가운데 선언의 정의와 정리의 문장이 있는 모듈만 선택하였다. 계산 모듈(`Check`, `Classify`, `Shacl`, `Import`)의 함수는 길이가 길어 인용하지 않고, 해설에서 이름과 위치만 언급한다.

## 4. 작업이 확인할 사항

- `Value.lean`의 앵커는 라이브러리 전체의 재컴파일을 유발한다. 깨끗한 빌드는 개발 컴퓨터에서 21 s이었다.
- new-comments 스크립트(`~/.claude/skills/build/scripts/new-comments.ps1`)는 앵커 줄을 새 주석으로 출력한다. CLAUDE.md는 앵커 줄을 주석으로 보지 않으므로, 작업은 출력에서 `ANCHOR`를 포함한 줄을 제외한 나머지가 요약 줄뿐인지 확인한다.
- 각 장은 `python -I ~/.claude/style/kolint.py <파일>`의 결과가 `A 0, B 0`이어야 한다. 150자를 초과하는 문장은 `--paper`로 확인한다.
- `python -I -X utf8 evals/run.py --only ac-13`에서 작업이 작성한 장의 사례가 모두 일치해야 한다.
