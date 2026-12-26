# 설계 해설

이 해설은 leanonia의 Lean 선언이 현재의 형태를 가지는 이유를 설명한다. 독자는 RDF와 SHACL에 익숙하고 Lean을 처음 사용하는 지식 그래프 엔지니어와, 라이브러리의 코드를 모두 읽는 사용자이다. 함수의 사용법은 영문 API 문서(`docs/api/`)에 있다.

## 읽는 순서

1장부터 4장까지는 각 장이 앞 장의 개념을 사용하므로, 장 번호의 순서에 따라 읽는다. 1장은 전체 구조를, 2장과 3장은 스키마와 데이터의 타입을, 4장은 이후의 장이 사용하는 규칙의 의미를 설명한다. 5장부터 10장까지는 필요한 장을 선택하여 읽는다. 다음 표의 "먼저 읽을 장"은 각 장이 사용하는 개념을 설명한 장이다.

## 장 목록

| 장 | 제목 | 설명하는 질문 | 다루는 모듈 | 먼저 읽을 장 |
|---|---|---|---|---|
| 1 | [전체 구조](01-overview.md) | 하나의 스키마에서 무엇이 생성되고, 어떤 정리가 그 일치를 보장하는가 | `Leanonia.lean`, `Cli.lean` | 없음 |
| 2 | [스키마와 값의 범위](02-schema.md) | 클래스와 속성을 열거형과 해석 함수로 작성하는 이유, 빌드 단계에서 검출되는 오류, 자료형 목록을 열거형으로 정한 이유 | `Value.lean`, `Schema.lean`, `Extend.lean` | 1 |
| 3 | [자리 상태와 추가만 하는 저장](03-data.md) | 값의 부재를 표현하는 방법, 기록을 삭제하지 않는 구조, 날짜·시각 값의 정규화와 비교 | `Value.lean`, `Records.lean`, `Dataset.lean`, `View.lean` | 2 |
| 4 | [규칙의 의미와 검사기의 건전성](04-rules.md) | 규칙의 의미를 정의하는 방법, 부정에서 미정이 미정으로 남는 이유, 검사기가 그 의미와 일치한다는 증명 | `Rule.lean`, `Semantics.lean`, `Check.lean`, `CheckSound.lean`, `Report.lean` | 3 |
| 5 | [사건, 액션, 보존 정리](05-events.md) | 국소 검사만으로 전체 규칙이 유지되는 이유 | `Event.lean`, `ViewFast.lean`, `Action.lean`, `Submit.lean`, `Preserve.lean` | 3, 4 |
| 6 | [맥락과 대응 규칙](06-contexts.md) | 관점마다 스키마를 두는 이유와 활성 여부를 저장하지 않고 계산하는 이유 | `Ontology.lean`, `Semantics.lean` | 2, 4 |
| 7 | [정의식 분류](07-classification.md) | 순환 정의식에 최소 고정점을 사용하는 이유와 규칙의 대상에서 제외하는 이유 | `Classify.lean`, `ClassifySound.lean`, `Semantics.lean` | 2, 4 |
| 8 | [가져오기](08-import.md) | 모든 파일을 읽은 뒤 변환하는 이유, 오류의 종류, 표준과 다르게 처리하는 항목, 무시한 입력의 경고 | `Rdf.lean`, `Turtle.lean`, `Json.lean`, `JsonLd.lean`, `Lexical.lean`, `Csvw.lean`, `Import.lean` | 2, 3 |
| 9 | [SHACL 내보내기와 일치 정리](09-shacl.md) | 렌더링을 정리의 대상으로 정한 이유와 내보내기를 거부하는 규칙 | `Shacl.lean`, `ShaclModel.lean`, `ShaclAgree.lean` | 4 |
| 10 | [질의](10-queries.md) | 질의를 데이터로 작성하는 이유, 변수가 채워진 값에만 대응하는 이유, 경로 원자가 그래프에 나타나는 값에서 시작하는 이유 | `Query.lean`, `QuerySound.lean` | 3 |

모듈은 `Leanonia/` 아래의 파일이며, `Leanonia.lean`은 저장소 최상위의 공개 모듈이다.

## 코드 인용

장의 코드 블록은 원본 파일의 일부를 그대로 인용한 것이다. 코드 블록 앞 줄의 `<!-- src: <파일>#<앵커> -->` 주석이 원본 파일과 앵커 이름을 나타내며, 원본 파일에서는 `-- ANCHOR: <앵커>`와 `-- ANCHOR_END: <앵커>` 줄이 인용 구간을 감싼다. 앵커 이름이 없는 인용은 파일 전체를 인용한 것이며, README의 첫 사용 흐름에서 작성하는 사용자 프로젝트의 파일에만 사용한다.

인용하지 않은 선언은 "`Check.lean`의 `check`"와 같이 모듈과 이름으로 언급한다.
