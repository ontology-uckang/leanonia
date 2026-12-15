# M4 JSON-LD와 CSVW 가져오기 설계

## 1. 범위

M4는 JSON-LD 1.1 문서와 CSVW(메타데이터와 CSV)를 읽어 M3의 쿼드 배열로 변환한다. 쿼드 이후의 처리(데이터셋 변환, 진단, 보고서)는 M3의 코드를 변경 없이 사용한다(F16). 예제의 실행 파일은 JSON-LD와 CSV 파일을 검사한다(`lake exe plant check line3.jsonld`, `lake exe plant check hazards.csv --context <IRI>`). 명세의 근거는 F16, 명세 307·308·312행, SC3b, F2-6, F12, D11, I1, U7, T10이다. 수용 기준은 AC-03의 JSON-LD와 CSVW 사례이며, AC-10 사례 09에 새 형식의 오류를 추가한다.

코드 스케치는 `m4-sketch.lean`이다. M3까지의 라이브러리와 예제 위에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m4-sketch.lean`으로 확인한다. 사용 예의 입력 파일은 `m4-samples/`에 있다. 스케치에는 `sorry`와 경고가 없다.

스케치는 모듈 순서로 작성하였다. 선언과 모듈의 대응은 다음과 같다.

- `failAt`부터 `within`까지: `Leanonia/Rdf.lean`에 추가한다. 스케치의 `invalidAt`과 `unsupportedAt`은 `failAt`과 같으며, 저장소에서는 오류 종류(6.1절)를 설정한다.
- `namespace Json`: `Leanonia/Json.lean`(새 모듈). JSON 읽기이다.
- `namespace JsonLd`: `Leanonia/JsonLd.lean`(새 모듈). 컨텍스트 처리와 RDF 변환이다.
- `namespace Csvw`: `Leanonia/Csvw.lean`(새 모듈). CSV 읽기, URI 템플릿, 메타데이터, RDF 변환이다.
- `namespace M4`의 `Format`부터 `read`까지: `Leanonia/Import.lean`의 변경. `usage`부터 `cli`까지: `Leanonia/Cli.lean`의 변경. 저장소에서는 M3의 같은 이름의 정의를 대체한다.
- `namespace Usage`: 사용 예

모듈의 가져오기 순서는 `Rdf`, `Turtle`, `Json`, `JsonLd`, `Csvw`, `Import`, `Report`, `Cli`이다. `hrdf`와 `qudt` 상수는 `Import.lean`에서 `Rdf.lean`으로 이동한다. `Csvw.lean`이 표시 셀과 값 노드에 이 상수를 사용하며, `Import.lean`이 `Csvw.lean`을 가져오기 때문이다.

## 2. arena 결과

후보 두 개를 서로 다른 설정으로 작성하였다(후보 1은 opus xhigh, 후보 2는 상위 모델 상속). 교차 심사(opus xhigh)는 6개 기준의 합계를 22:24로 평가하고 후보 2를 기준으로 추천하였다. 두 스케치에는 `sorry`, `native_decide`, 매크로, `Float`가 없다.

| 기준 | 후보 1 | 후보 2 |
|---|---|---|
| JSON-LD의 충실도 | 4 | 4 |
| CSVW의 충실도 | 4 | 3 |
| M3와의 적합성 | 3 | 4 |
| 실행 경로(U7) | 4 | 5 |
| 공개 범위와 사용성(T9, F15) | 3 | 4 |
| 하네스와 이후 마일스톤 | 4 | 4 |

후보 2를 기준으로 선택한 이유는 세 가지다. 첫째, M3의 순수 함수 `Import.parse`를 유지하므로 M3의 시험을 변경하지 않는다. 후보 1은 이 함수를 IO로 변경하여 `LeanoniaTest`의 호출 5곳을 수정해야 했다. 둘째, M3의 읽기 상태와 오류 구조(`Parse`)를 재사용하며 새 개념은 `failAt`과 `within` 두 함수이다. 후보 1은 모나드 세 개와 전역 위치(`Sources`)를 추가하였고 라이브러리 코드가 약 300줄 길었다. 셋째, 후보 2는 8만~64만 트리플의 측정, rdflib과의 대조(문서 28개), `--context`를 AC-03에서 시험하는 사례 형식(`.args`)을 갖추었다. 후보 2의 약점은 CSVW의 의미(메타데이터 탐색, 단위, 표시 셀)와 JSON-LD의 두 곳에 한정되었으며, 2.1절의 이식과 수정으로 보완하였다.

### 2.1 이식과 수정

| 항목 | 출처 | 내용 |
|---|---|---|
| 오류 종류 | 후보 1 | 구문 오류, 해석할 수 없는 입력, 지원하지 않는 기능을 구분하여 출력한다(6.1절) |
| 메타데이터 탐색 | 후보 1 | CSVW 5절을 따른다. 후보 파일이 CSV를 기술하지 않으면 다음 후보를 확인한다. 기준은 처음 존재하는 파일을 사용하였다 |
| 단위 | 후보 1 | 열의 단위를 URI 템플릿으로 작성하므로 단위 열을 참조하여 행마다 다른 단위를 사용할 수 있다. 기준은 고정 IRI였다 |
| 표시 셀 | 후보 1 | `hrdf:Absent`와 `hrdf:Unknown`의 축약형과 전체 IRI를 모두 받는다. 기준은 전체 IRI만 받았다 |
| 비어 있음 | 후보 1 | `valueUrl` 참조 열로 비어 있음 노드를 연결한다. 기준의 `hrdf:Void` 셀은 셀마다 새 빈 노드를 만들었으며, M5의 사건이 그 노드를 채울 수 없었다 |
| 접두어 | 후보 1 | CSVW 초기 컨텍스트의 접두어 46개를 사용한다. 기준은 13개였다 |
| 기록 비교 | 후보 1 | 제조 설비 자료를 CSV 파일 5개로 작성하고 가져온 기록이 `Plant.records`와 같음을 확인한다 |
| 인수 오류 | 후보 1 | 인수 오류마다 원인을 출력한다. 기준은 사용법 줄만 출력하였다 |
| 수의 확인 | 후보 1 | `rdf_expected.py`가 rdflib이 다르게 읽는 JSON 수를 거부한다(10절) |
| 범위 컨텍스트의 위치 | 합성 | 속성 범위 컨텍스트가 정의된 파일의 이름과 바이트를 함께 저장한다. 기준은 컨텍스트 파일 안의 오류를 문서의 위치로 보고하였다 |
| 지역 컨텍스트 조회 | 합성 | 용어 정의 중의 지역 컨텍스트 조회를 HashMap으로 수행한다. 기준은 선형 탐색이었으므로 용어 수의 제곱에 비례하였다 |
| `@version` | 합성 | 어휘 형식이 아니라 값으로 비교한다(`1.1`, `1.10`, `11e-1`) |
| 문서 IRI | 합성 | 파일 IRI의 점 구간을 제거한다. 문서 IRI가 상대 IRI와 컨텍스트 파일 참조의 기준이기 때문이다 |
| 형식이 있는 열의 IRI | 합성 | 형식이 있는 열에서 절대 IRI 텍스트를 노드로 변환하는 기준의 규칙을 제거하였다. 셀 텍스트에 따라 리터럴과 노드가 바뀌면 사용자가 결과를 예측하기 어렵다 |
| decimal 강제 변환 | 합성 | 지수가 없는 JSON 수는 작성한 숫자를 유지한다(4.3절) |
| `--context`의 범위 | 합성 | CSV 파일에만 허용한다(명세 312행). 기준은 모든 형식에 적용하였다 |

### 2.2 기각한 대안

- 후보 1의 이진 double을 거친 수 변환(가장 가까운 double과 가장 짧은 XSD 표기). JSON-LD 1.1의 정의를 정확히 따르지만 수를 실수로 다루지 않는 D11과 다르고, 코드가 약 60줄 길다. 십진 텍스트에서 계산하면 유효 숫자 15자리 이하의 수에서 결과가 같다.
- 후보 1의 `Import.parse`를 IO로 변경하는 방식. M3의 순수 함수와 시험을 유지하고, 파일을 읽는 IO 함수 `readFile`을 추가한다.
- 후보 1의 전역 위치(`Sources`). `within`이 읽기 상태의 파일 이름과 바이트를 교체하므로 위치의 표현을 변경하지 않는다.
- 후보 1의 `@nest` 거부. 실제 자료가 사용하며 구현은 약 10줄이다.
- 후보 1의 `required`와 `primaryKey` 검사(읽기 오류, 종료 코드 2). 필수 값은 온톨로지의 자리 규칙이 위반으로 보고한다(SC2). 읽기 오류로 처리하면 위반 목록 없이 종료하므로 다른 위반의 보고도 사라진다.
- 후보 1의 `.json` 거부. F16은 JSON을 JSON-LD 1.1로 가져온다고 정하므로 `.json`도 JSON-LD 문서로 처리한다. CSVW 메타데이터를 직접 전달하면 CSV 파일을 전달하도록 안내한다.
- 후보 1의 `decimalChar`, `groupChar`, 논리값 형식. 예제 자료와 AC-03 사례가 사용하지 않으므로 방언과 자료형 속성을 부분집합(5.2절, 5.3절)으로 제한하고, 나머지는 지원하지 않는 기능으로 보고한다.
- 순수 CSVW로 수량을 표현하는 방법(가상 열로 값 노드를 구성). 빈 셀에도 값 노드가 생성된다(스케치의 사용 예).
- Lean의 `Lean.Json.parse`. 오류 위치가 바이트 오프셋이고, 키 순서와 수의 어휘 형식이 사라지며, 단독 서로게이트를 U+FFFD로 대체한다(후보 2의 측정).

## 3. JSON 읽기 (`Leanonia/Json.lean`)

M3의 바이트 읽기 상태(`Reader`)와 `Parse` 위에 RFC 8259의 읽기 함수를 작성한다. `Json` 값은 모두 바이트 위치를 가지며, 객체는 키와 키의 위치를 문서 순서로 가진다(`fields : Array (String × Nat × Json)`). JSON-LD와 CSVW의 오류가 키나 값의 줄과 열을 보고하기 위해서이다.

- 수는 RFC 8259의 문법으로 확인한 뒤 어휘 형식을 유지한다(`num pos lexical`). JSON-LD는 이 어휘 형식에서 십진 연산으로 RDF의 어휘 형식을 계산한다(D11, 4.3절).
- 중복 키는 오류이며 두 번째 키의 위치를 보고한다. RFC 8259는 중복 키의 의미를 정하지 않으며, rdflib은 마지막 값을 사용한다.
- 단독 서로게이트(`"\ud83d"`)는 오류이고, 서로게이트 쌍은 한 문자로 결합한다. 파일 앞의 바이트 순서 표시는 생략한다.
- 중첩 깊이는 512로 제한한다. 재귀 읽기 함수의 스택을 보호하기 위해서이다.

자체 읽기 함수는 `Lean.Json.parse`보다 트리플당 약 76 ns 느리며, 이는 JSON-LD 경로 전체의 약 12%이다(후보 2의 측정). 이 비용으로 모든 오류의 줄과 열, 문서 순서, 수의 어휘 형식을 얻는다.

## 4. JSON-LD (`Leanonia/JsonLd.lean`)

### 4.1 변환 방식

W3C 알고리즘은 확장, 노드 맵 생성, RDF 변환의 세 단계로 구성된다. leanonia는 JSON 트리를 한 번 순회하면서 활성 컨텍스트를 인수로 전달하고 쿼드를 직접 생성한다. 중간 문서를 만들지 않으므로 코드와 메모리가 감소한다. 노드 맵 생성이 수행하는 같은 노드의 병합은 M3의 중복 제거와 데이터셋 변환이 담당한다.

컨텍스트 파일은 변환 전에 IO 함수 `loadContexts`가 모두 읽는다. 문서와 컨텍스트 파일에서 문자열 `@context` 참조를 수집하고, 파일마다 한 번 읽으며, 순환 참조는 오류이다. 이후의 변환(`JsonLd.quads`)은 순수 함수이다.

### 4.2 부분집합

| 기능 | 처리 |
|---|---|
| 인라인 컨텍스트, 배열, `null` | 지원. 보호된 용어가 있으면 `null`은 오류 |
| 로컬 컨텍스트 파일 | 지원. 상대 참조는 참조한 파일을 기준으로 해석하며 `file:` IRI도 허용한다 |
| 원격 컨텍스트 | 지원하지 않음(명세 307행, I1). 컨텍스트를 문서 옆에 저장하고 상대 경로로 참조하도록 안내한다. CSVW 컨텍스트이면 CSV 파일을 전달하도록 안내한다 |
| `@version` | 1.1만 허용 |
| `@vocab`, `@language`, `@base` | 지원. `@base`는 문서 안의 컨텍스트에서만 적용한다(JSON-LD 1.1과 같음) |
| `@direction` | 값만 확인하고 RDF에는 포함하지 않는다(`rdfDirection`이 null인 경우와 같으며 rdflib과 같음) |
| 용어 정의 | `@id`, `@reverse`, `@type`, `@language`, `@prefix`, `@protected`, `@nest`, `@context`를 지원 |
| `@container` | `@list`, `@set`, `@language`, `@index` 지원. 속성 기반 `@index`, `@id`, `@type`, `@graph`는 지원하지 않음 |
| 범위 컨텍스트 | 속성 범위는 지원. 타입 범위는 지원하지 않음 |
| `@propagate: false`, `@import`, `@included`, `@json` | 지원하지 않음 |
| 키워드 별칭 | 지원. `@context`의 별칭은 오류(JSON-LD 1.1과 같음) |
| 노드 객체 | `@id`, `@type`, `@reverse`, `@nest`, `@index`, 압축 IRI, `_:` 빈 노드, 상대 IRI를 지원 |
| `@graph` | 최상위는 기본 그래프이다. `@id`가 있는 노드의 `@graph`는 이름 있는 그래프이며 맥락이 된다(명세 312행). `@id`가 없는 중첩 `@graph`는 새 빈 노드를 그래프 이름으로 사용한다 |
| `@list`, `@set` | 지원. 중첩 목록은 중첩 `rdf:List`, 빈 목록은 `rdf:nil` |
| 언어 맵, 색인 맵, 값 객체 | 지원 |
| 정의되지 않은 키 | 오류(4.4절) |
| 빈 노드 이름 | M3와 같이 파일마다 범위를 가진다(`_:f<파일 번호>.<이름>`) |

지원하지 않는 기능은 사용한 위치에서 `not supported` 오류로 보고한다(6.1절). 무시하고 진행하면 사용자가 알 수 없는 방식으로 쿼드가 누락되기 때문이다.

### 4.3 수와 논리값

JSON 수의 변환은 JSON-LD 1.1 toRdf를 따르며, JSON 텍스트의 십진수에서 계산한다.

- 정수 값이고 절댓값이 10^21 미만이면 xsd:integer의 표준 형식이다. `85.0`과 `1.0e2`도 정수 값이므로 `"85"`, `"100"`이다.
- 소수부가 0이 아니거나 절댓값이 10^21 이상이면 xsd:double의 표준 형식이다(`1.5E0`, `1.0E-1`, `1.0E21`).
- 용어가 자료형을 강제 변환하면 그 자료형을 사용한다. xsd:double로 강제 변환한 `3`은 `"3.0E0"^^xsd:double`이다.
- `true`와 `false`는 xsd:boolean이다.

JSON-LD 1.1과 다른 점은 하나이다. xsd:decimal로 강제 변환한 수에 지수가 없으면 작성한 숫자를 유지한다(`79.9`는 `"79.9"^^xsd:decimal`). JSON-LD 1.1은 `"7.99E1"^^xsd:decimal`을 생성하며, 이 형식은 xsd:decimal의 어휘 공간에 속하지 않는다. 따라서 M3의 변환에서 misfit이 되어 `range(p)` 위반으로 보고되며, 소수가 있는 측정값을 JSON 수로 작성할 수 없다. rdflib 7.6.0도 `"79.9"^^xsd:decimal`과 `"85.0"^^xsd:decimal`을 생성한다. 지수가 있는 수(`2.5e-1`)는 표준을 따르므로 misfit이 된다.

십진수에서 계산하므로 유효 숫자 15자리 이하의 수는 이진 double을 사용하는 구현과 결과가 같다. 그보다 긴 수는 작성한 자릿수를 유지한다. 예를 들어 `12345678901234567890`은 `"12345678901234567890"^^xsd:integer`이며, double을 사용하는 구현은 `"12345678901234567168"`을 생성한다.

### 4.4 정의되지 않은 키

JSON-LD 1.1은 IRI로 확장되지 않는 키(정의되지 않은 용어이고 `@vocab`이 없는 경우)를 경고 없이 무시한다. leanonia는 이 키를 오류로 보고한다.

```text
data.jsonld:1:71: error: the key "temprature" does not expand to an IRI: define it in the context or set @vocab (JSON-LD would drop it silently)
```

무시하면 오타가 있는 속성의 값이 사라지고, 검사기는 그 자리를 "표시 없이 누락"으로 보고한다. 사용자는 보고서에서 원인을 확인할 수 없다. 컨텍스트에서 `null`로 정의한 용어와 `@`로 시작하는 알 수 없는 키는 표준과 같이 무시한다. 이 결정은 `evals/QUESTIONS.md`의 Q3에 기록하였다.

### 4.5 위치와 문서 IRI

오류는 키나 값의 위치를 보고한다. 컨텍스트 파일 안의 오류는 그 파일의 이름, 줄, 열을 보고한다. `within`이 읽기 상태의 파일 이름과 바이트를 컨텍스트 파일로 교체하며, 속성 범위 컨텍스트는 정의된 파일의 이름과 바이트를 함께 저장한다(`ScopedContext`).

문서 IRI는 파일 IRI(M3 설계 3.3절)에서 점 구간을 제거한 것이며, 상대 IRI와 로컬 컨텍스트 참조의 기준이 된다. 따라서 `docs/../data/x.jsonld`와 `data/x.jsonld`는 같은 문서 IRI를 가진다.

## 5. CSVW (`Leanonia/Csvw.lean`)

### 5.1 입력과 메타데이터 탐색

입력 파일은 CSV이다(명세 308행). 메타데이터는 CSVW 5절의 순서로 `<csv>-metadata.json`과 같은 폴더의 `csv-metadata.json`을 확인하고, CSV 파일을 기술하는 첫 파일을 사용한다. 기술한다는 것은 표의 `url`이 CSV 파일의 IRI로 해석된다는 의미이다. 기술하는 파일이 없으면 확인한 파일과, 다른 파일을 기술하는 파일을 함께 보고한다.

```text
orphan.csv: no CSVW metadata describes this file (looked for orphan.csv-metadata.json and csv-metadata.json)
```

메타데이터 파일을 직접 전달하면 JSON-LD 문서로 처리하며, CSVW 컨텍스트를 확인하여 CSV 파일을 전달하도록 안내한다.

### 5.2 메타데이터의 범위

- 표의 `url`, `tableSchema`, `dialect`, `suppressOutput`, `notes`와 표 그룹의 `tables`를 처리한다. 그룹 수준의 상속 속성과 `dialect`는 표가 상속하며, `notes`는 무시한다.
- 열의 `name`, `titles`(문자열, 배열, 언어 맵), `virtual`, `suppressOutput`을 처리한다. 상속 속성 `aboutUrl`, `propertyUrl`, `valueUrl`, `datatype`, `default`, `null`, `separator`, `ordered`, `lang`, `required`는 스키마, 표, 표 그룹에서 열이 상속한다.
- `datatype`은 XSD 이름, CSVW 별칭(`number`, `binary`, `datetime`, `any`, `xml`, `html`, `json`), `{"base", "@id"}` 객체이다. `format`, `minimum` 같은 다른 자료형 속성은 지원하지 않는다.
- `required`는 값의 형식만 확인하고, `primaryKey`와 `rowTitles`는 허용하고 검사하지 않는다. 필수 값은 온톨로지의 자리 규칙이 위반으로 보고한다(SC2).
- 알 수 없는 속성은 오류이다(`titel` 같은 오타). `:`를 포함한 이름(공통 속성)은 무시하며, 단위의 `http://qudt.org/schema/qudt/unit`만 사용한다(5.5절). `transformations`, `foreignKeys`, URL로 지정한 `tableSchema`는 지원하지 않는다.
- 메타데이터의 `@context`는 CSVW 네임스페이스 또는 `["http://www.w3.org/ns/csvw", {"@base", "@language"}]`이다.
- URI 템플릿은 RFC 6570 수준 4(연산자 `+ # . / ; ? &`, 접두어 `:n`, 분해 `*`)를 지원한다. 변수는 열 이름, `_row`, `_sourceRow`, `_column`, `_sourceColumn`, `_name`이다. 확장한 결과는 CSVW 초기 컨텍스트의 접두어 46개로 확장한 뒤 표의 URL을 기준으로 해석한다.

### 5.3 CSV 읽기

RFC 4180의 따옴표(따옴표 두 개는 따옴표 하나), CRLF와 LF, 따옴표 안의 줄 바꿈을 처리한다. 방언은 `header`, `headerRowCount`(0 또는 1), `skipRows`, `commentPrefix`(기본값 `#`), `delimiter`(ASCII 한 문자), `trim`(따옴표 없는 셀, 기본값 true)을 처리한다. `encoding`은 utf-8, `quoteChar`는 `"`만 허용한다. 빈 행과 바이트 순서 표시는 생략한다. 헤더 셀은 열의 `titles` 또는 `name`과 같아야 하며, 행의 셀 개수가 열의 개수와 다르면 오류이다.

### 5.4 셀의 변환

csv2rdf의 최소 모드를 따른다. 셀마다 주어는 `aboutUrl`(없으면 행마다 빈 노드 하나), 술어는 `propertyUrl`(없으면 `<표 URL>#<열 이름>`)이다. 목적어는 `valueUrl`이 있으면 IRI이고 없으면 리터럴이다. 가상 열은 `valueUrl`로 트리플 하나를 만든다. `separator`가 있으면 항목마다 트리플을 만들고, `ordered`이면 `rdf:List` 하나를 만든다. 빈 셀에는 `default`를 적용하고, `null`과 같으면 트리플을 만들지 않는다. 리터럴의 어휘 형식은 작성한 그대로 유지한다.

CSVW와 다른 점은 하나이다. 형식에 맞지 않는 셀은 선언한 자료형을 유지한다(`"twelve"^^xsd:integer`). CSVW는 이 셀을 오류로 기록하고 문자열 값으로 처리하므로, 리터럴 형식의 위반(SC5-10)이 검사기에 전달되지 않는다. leanonia에서는 M3의 변환이 이 리터럴을 misfit으로 처리하여 `range(p)` 위반으로 보고한다.

### 5.5 자리 상태와 수량

명세 312행은 자리 상태를 셀이나 값의 H-RDF IRI로 표시하도록 정한다. 셀의 텍스트가 `hrdf:Absent` 또는 `hrdf:Unknown`(축약형이나 전체 IRI)이면 표시 셀이다. 없음은 `hrdf:Absent` IRI이고, 알 수 없음은 `a hrdf:Unknown`인 새 빈 노드이다. 비어 있음은 이후의 사건이 채울 노드가 필요하므로, `valueUrl` 참조 열이 다른 파일(JSON-LD, TriG)에서 선언한 비어 있음 노드를 연결한다.

열에 공통 속성 `http://qudt.org/schema/qudt/unit`이 있으면 셀은 값 노드가 된다(F20). 값 노드는 `qudt:numericValue`(셀의 리터럴)와 `qudt:unit`(URI 템플릿을 확장한 IRI)을 가진다. 템플릿이 단위 열을 참조하면 행마다 다른 단위를 사용할 수 있다.

```json
{"name": "temperature", "titles": "temperature", "datatype": "decimal",
 "propertyUrl": "http://example.org/plant#temperature",
 "http://qudt.org/schema/qudt/unit": {"@id": "http://qudt.org/vocab/unit/{temperature_unit}"}},
{"name": "temperature_unit", "titles": "temperature unit", "suppressOutput": true}
```

### 5.6 맥락

CSVW는 그래프 이름을 표현하지 않으므로, CSV 파일 뒤의 `--context <IRI>`가 그 파일의 트리플을 넣을 맥락을 정한다(명세 312행). IRI는 절대 IRI이며 온톨로지의 맥락 그래프 IRI 중 하나여야 한다. `--context`가 없으면 기본 맥락이다. 다른 형식의 파일 뒤에 `--context`를 두면 오류이며, 그래프 이름은 TriG, N-Quads, JSON-LD 파일 안에 작성한다.

## 6. 오류와 명령 (`Rdf.lean`, `Import.lean`, `Cli.lean`)

### 6.1 오류 종류

`SyntaxError`에 `kind : ErrorKind := .syntax` 필드를 추가한다. 종류는 세 가지이며 출력의 표시가 다르다.

| 종류 | 표시 | 해당하는 입력 |
|---|---|---|
| `syntax` | `syntax error` | JSON과 CSV의 문법 오류, M3의 RDF 구문 오류 |
| `invalid` | `error` | 문법에는 맞지만 JSON-LD나 CSVW로 해석할 수 없는 입력(정의되지 않은 키, 헤더 불일치, 알 수 없는 자료형) |
| `unsupported` | `not supported` | 표준에는 있으나 leanonia가 지원하지 않는 기능(원격 컨텍스트, `@import`, `foreignKeys`) |

세 종류 모두 M3의 구문 오류와 같이 처리한다. 모든 입력 파일을 읽은 뒤 파일마다 첫 오류를 출력하고 종료 코드 2로 끝나며, 위반 목록은 출력하지 않는다(SC5-9). 저장소의 출력은 다음과 같다. 스케치는 세 종류를 모두 `syntax error`로 출력한다.

```text
$ lake exe plant check line3.jsonld broken.csv remote.jsonld
broken.csv:3:12: syntax error: unterminated quoted cell: the quote that opens here is never closed
remote.jsonld:1:14: not supported: the remote context <https://schema.org/>; leanonia reads no network, so save the context next to the document and refer to it by a relative path
(exit code 2)
```

### 6.2 읽기 경로

`Import.parse`는 M3와 같이 RDF 네 형식의 순수 함수로 유지한다. 새 IO 함수 `readFile`이 파일의 바이트를 읽고 문서 IRI를 계산한 뒤 형식에 따라 처리한다. RDF 네 형식은 `parse`, JSON-LD는 `Json.parse`와 `loadContexts`와 `JsonLd.quads`, CSVW는 메타데이터 탐색과 `Csvw.quads`를 사용한다. `Format`에는 `jsonLd`(`.jsonld`, `.json`)와 `csvw`(`.csv`)를 추가한다. `.json`을 JSON-LD 문서로 처리하는 것은 F16을 따른다.

`read`의 입력은 파일 경로 목록에서 `Source`(경로와 선택적 맥락)의 목록으로 변경한다. `ReadError`에는 `noMetadata`와 `contextOutsideCsv`를 추가한다.

### 6.3 명령

```text
usage: <exe> vocab | <exe> check [<file> [--context <graph IRI>]]... [--json] [--strict-vocabulary] | <exe> quads (<file> [--context <graph IRI>])...
```

`CheckArgs.parse`는 `Except String`을 반환한다. 인수 오류는 원인과 사용법 줄을 출력하고 종료 코드 2로 끝난다. 오류 문구는 다음과 같다.

- `--context names the graph of the file before it, and no file comes before it`
- `--context after <file> needs a graph IRI`
- `--context needs an absolute graph IRI, not "safety"`
- `<file> has two --context options`
- `--json is given twice`, `--strict-vocabulary is given twice`
- `unknown option --verbose`
- `--strict-vocabulary needs files: the Lean data has no unknown vocabulary`

맥락 IRI가 온톨로지의 맥락이 아니면 사용할 수 있는 맥락 IRI를 나열한다. `quads`의 `--context`도 같은 규칙을 따른다.

## 7. 예제 자료

- 제조 설비. `examples/plant/line3.jsonld`와 컨텍스트 파일 `plant-context.jsonld`가 M3의 `line3.trig`와 같은 자료를 기술한다. 측정값은 JSON 수로 작성한다(4.3절). CSVW 자료는 CSV 파일 5개(설비, 이상, 고장, 결함, 위험)와 `csv-metadata.json`이며, 고장, 결함, 위험의 파일은 `--context`로 관점 맥락에 넣는다.
- 도서관과 카페인. M3의 RDF 자료를 rdflib으로 JSON-LD로 변환한 파일을 기록한다. 변환 도구는 `tools/`에 둔다.
- 스케치에서 다섯 자료를 가져온 기록은 Lean 예제의 기록과 같다. 제조 설비는 JSON-LD와 CSVW에서 각각 34 쿼드, 기록 25행이다. 도서관은 41 쿼드에서 33행, 카페인은 236 쿼드에서 162행이다.

## 8. rdflib 대조

후보 2의 비교 도구가 JSON-LD 문서 28개를 후보 2의 코드와 rdflib 7.6.0으로 읽어 비교하였다. rdflib의 설정은 `NORMALIZE_LITERALS = False`이고 기준 IRI는 파일의 `file:` IRI이다. 결과는 일치 14, 차이 3, leanonia 거부 10, rdflib 오류 1이다. 원격 컨텍스트 문서 2개는 네트워크를 사용하지 않기 위해 rdflib으로 읽지 않았다. 차이와 오류는 모두 다음 항목에 해당한다.

| 입력 | leanonia | rdflib 7.6.0 |
|---|---|---|
| 소수(`1.5`, `79.9`, `2.5e-3`) | `"1.5E0"`, `"7.99E1"`, `"2.5E-3"`(xsd:double) | `"1.5"`, `"79.9"`, `"0.0025"`(xsd:double) |
| 정수 값의 실수(`85.0`, `1.0e2`)와 `-0.0` | `"85"`, `"100"`, `"0"`(xsd:integer) | `"85.0"`, `"100.0"`, `"-0.0"`(xsd:double) |
| 10^21 이상의 수 | `"1.0E21"`(xsd:double) | `"1e+21"`(xsd:double) |
| 22자리 이상의 정수 | xsd:double | xsd:integer |
| xsd:double로 강제 변환한 `3`, `0.5` | `"3.0E0"`, `"5.0E-1"` | `"3"`, `"0.5"` |
| `@id`가 없는 중첩 `@graph` | 새 빈 노드를 이름으로 가진 그래프 | 둘러싼 그래프 |
| 보호된 용어의 재정의 | 오류 | 재정의를 허용 |
| 파일 앞의 바이트 순서 표시 | 생략 | 오류 |
| 중복 키 | 오류 | 마지막 값을 사용 |
| 정의되지 않은 키 | 오류 | 무시 |
| `@propagate: false`, `@import`, `@container: @id`, `@json`, 타입 범위 컨텍스트 | 지원하지 않음 | 처리하거나 실패 |

xsd:decimal 강제 변환은 후보 2에서 차이였으나(`"85"`와 `"85.0"`) 4.3절의 결정으로 rdflib과 같은 결과가 되었다(`85.0`, `79.9`, `0.1`을 rdflib 7.6.0으로 확인). 작성한 숫자가 Python의 `float` 표기와 다르면(`1.10`, `2.5e-1`) 결과가 다르다.

rdflib은 JSON 수를 Python의 `float` 표기로 출력하므로 JSON-LD 1.1의 표준 형식과 다르다. 따라서 AC-03 사례는 이 표의 항목을 사용하지 않으며, `rdf_expected.py`가 이를 확인한다(10절). 일치한 14개 문서는 컨텍스트(인라인, 로컬 파일의 연쇄, 배열, null, 키워드 별칭, 강제 변환, `@base`), 이름 있는 그래프, `@list`, `@set`, `@reverse`, 언어 맵, 색인 맵, `@nest`, 속성 범위 컨텍스트, 상대 IRI, 값 객체, 세 예제의 자료를 포함한다.

CSVW는 rdflib이 읽지 않으므로 기대 쿼드를 사례의 설계에서 작성한다(T10, AC-03).

## 9. 성능

후보 2의 코드를 원시 빌드하여 측정하였다(AMD Ryzen 9 9900X, Windows 11). 입력은 제조 설비의 이상 N개를 JSON-LD(컨텍스트 파일 사용), CSV, Turtle로 생성한 같은 트리플이다. 단계별 시간은 7회 측정의 최솟값이다.

| 단계 | 트리플당 시간(640,000 트리플) |
|---|---|
| JSON 읽기 | 234 ns |
| JSON-LD 순회 | 415 ns |
| CSV 읽기 | 74 ns |
| CSVW 변환(CSV 읽기 포함) | 607 ns |
| 중복 제거(M3) | 223 ns |

입력이 8배 증가할 때 트리플당 시간은 9~22% 증가하였으므로 읽기는 근선형으로 판단된다. 전체 명령의 시간은 5회 측정의 중앙값이다.

| 명령 | 160,000 트리플 | 480,000 트리플 |
|---|---|---|
| `quads` JSON-LD | 363 ms | 905 ms |
| `quads` CSVW | 354 ms | 886 ms |
| `quads` Turtle(M3) | 325 ms | 834 ms |
| `check` JSON-LD | 380 ms | 1,042 ms |
| `check` CSVW | 410 ms | 1,223 ms |
| `check` Turtle(M3) | 374 ms | 1,042 ms |

같은 160,000 트리플을 rdflib 7.6.0은 JSON-LD 2,350 ms, Turtle 2,405 ms에 읽었다. `quads`의 최대 메모리는 160,000 트리플에서 JSON-LD 93 MiB, CSVW 86 MiB, Turtle 91 MiB이다.

합성에서 변경한 단위 템플릿(셀마다 템플릿 확장)과 메타데이터 탐색은 M4-4b에서 측정하였다. 같은 컴퓨터에서 5회 측정한 중앙값이다.

| 명령 | 160,000 트리플 | 480,000 트리플 |
|---|---|---|
| `quads` CSVW, 후보 2의 실행 파일(같은 날 다시 측정) | 301 ms | 850 ms |
| `quads` CSVW, 저장소의 실행 파일(같은 입력) | 328 ms | 982 ms |
| `quads` CSVW, 단위 템플릿 / 고정 단위(파일 출력) | 344 / 342 ms | 1,015 / 1,026 ms |

단위 템플릿과 고정 단위의 차이는 측정 잡음의 범위 안에 있었다. 메타데이터 탐색은 CSV 파일 하나당 약 0.18 ms이다. 저장소의 CSVW 변환은 같은 입력에서 후보 2보다 9~16% 느리다. 상수 템플릿을 셀마다 다시 확장하는 `toIri`의 비용이 원인으로 추정되나 프로파일로 확인하지 않았다. 평가 지표 Q1(19.2 s, 목표 300 s)에 영향이 없으므로 M4에서는 수정하지 않는다.

속성 범위 컨텍스트는 사용할 때마다 다시 처리하므로 시간이 사용 횟수와 컨텍스트 크기의 곱에 비례한다. 예제 자료는 이 기능을 사용하지 않으므로 M4에서는 처리 결과를 저장하지 않는다(12절).

## 10. 하네스(M4-1)의 형식

- 사례 선택. `evals/cases/import/<형식>/`에서 확장자로 사례를 선택한다. nt, nq, ttl, trig, jsonld는 `*.<형식>`, csvw는 `*.csv`이다. 현재의 `glob("*")`는 메타데이터와 컨텍스트 파일도 사례로 실행한다.
- `.args`. 사례 옆에 `<사례>.args`가 있으면 그 내용(`--context <IRI>`)을 `quads`의 인수에 추가한다.
- JSON-LD 사례. `contexts.jsonld`(하위 폴더 `contexts/`의 로컬 컨텍스트 파일, 배열, null, 별칭, 강제 변환, `@base`)와 `graphs.jsonld`(맥락이 되는 이름 있는 그래프, `@reverse`, `@list`, 언어 맵, `@nest`)를 둔다. 기대 쿼드는 `tools/rdf_expected.py`가 rdflib으로 생성한다.
- `rdf_expected.py`의 jsonld 분기. 기준 IRI는 사례 파일의 `file:` IRI이다. `NO_BASE`이면 rdflib이 로컬 컨텍스트를 `http://no-base.invalid/`에서 가져오려고 하기 때문이다. rdflib을 호출하기 전에 `@context`의 문자열 참조가 모두 상대 경로인지 확인하며, 결과 쿼드에 사례 폴더의 `file:` IRI가 있으면 사례를 거부한다.
- 수의 확인. `rdf_expected.py`는 다음 JSON 수가 있는 사례를 거부한다. 지수가 있는 수, 22자리 이상의 정수, Python의 `float` 표기와 다르게 작성한 소수(`1.10`), rdflib이 JSON 수에서 만든 xsd:double 리터럴(강제 변환하지 않은 소수와 `85.0`)이다.
- CSVW 사례. `readings.csv`(단위 템플릿의 값 노드, 축약형과 전체 IRI의 표시 셀, 비어 있음 참조 열, 빈 셀, CRLF)와 `defects.csv`(형식에 맞지 않는 정수, 따옴표 안의 쉼표, 공백이 있는 헤더)를 둔다. 표 그룹의 `hazards.csv`와 `failures.csv`는 주석 행, `default`로 작성한 표시, `.args`의 맥락을 다룬다. 기대 쿼드는 사례의 설계에서 작성한다.
- AC-10 사례 09. `expected.txt`에 run 네 개를 추가한다. JSON 문법 오류, 원격 컨텍스트, 닫히지 않은 따옴표, 메타데이터의 오타이며, 각각 종료 코드 2와 `파일:줄`을 확인한다. 실행기는 run 여러 개를 이미 지원한다.
- G4. `tools/tests`에 jsonld 분기의 시험을 추가한다. 로컬 컨텍스트 파일의 해석, 상대 IRI의 거부, 원격 컨텍스트의 거부(네트워크를 사용하지 않음), 수의 거부이다.

## 11. 작업 분할

| 작업 | 범위 | 끝 기준 |
|---|---|---|
| M4-1 | `evals/run.py`의 사례 선택과 `.args`, `tools/rdf_expected.py`의 jsonld 분기, AC-03 사례(jsonld 2개, csvw 4개)와 기대 쿼드, AC-10 사례 09의 run, pytest | G4 통과, 하네스가 구현 전 실패를 보고 |
| M4-2 | 오류 종류(`Rdf.lean`), `Json.lean`, `Import.lean`의 `Format`과 `Source`와 `readFile`과 `read`와 문서 IRI, `hrdf`와 `qudt`의 이동, `Cli.lean`의 `--context`와 인수 오류, `LeanoniaTest/Json.lean` | `LeanoniaTest/Json.lean`, M3의 AC 유지 |
| M4-3 | `JsonLd.lean`, `Format.jsonLd`, 세 예제의 JSON-LD 자료, `LeanoniaTest/JsonLd.lean`(가져온 기록과 Lean 예제의 비교) | AC-03의 jsonld 사례, AC-10 사례 09의 JSON run |
| M4-4 | `Csvw.lean`, `Format.csvw`, 제조 설비의 CSVW 자료, `LeanoniaTest/Csvw.lean` | AC-03 통과, AC-10 사례 09의 CSV run |

작업은 순서대로 진행한다. M4-2의 오류 종류, JSON 읽기, 읽기 경로가 M4-3과 M4-4의 전제이다. M4-3과 M4-4는 `Import.lean`의 `readFile`과 `Leanonia.lean`의 모듈 목록을 함께 수정하므로 병렬로 진행하지 않는다.

## 12. 이후 마일스톤에 미룬 결정

- M5. 비어 있음은 JSON-LD와 TriG에서 노드로 선언하고, CSV는 참조 열로 연결한다(5.5절). 사건이 이 노드를 채우는 방식은 M5의 사건 해석에서 확인한다.
- M8. xsd:decimal로 강제 변환한 JSON 수는 작성한 숫자를 유지하므로 SHACL의 `sh:datatype xsd:decimal`과 판정이 같다. 지수가 있는 수는 leanonia와 SHACL에서 모두 위반이다.
- M10. README의 제한 사항에 다음을 기록한다. 원격 컨텍스트와 지원하지 않는 기능(4.2절), 표준과 다른 처리(정의되지 않은 키, decimal 강제 변환, 형식에 맞지 않는 CSV 셀, 메타데이터의 알 수 없는 속성), 속성 범위 컨텍스트의 반복 처리, 두 줄로 출력되는 운영 체제의 오류 문구이다.
- 범위 밖. `--context`를 Turtle과 N-Triples 파일에 허용하는 것은 명세 312행의 범위 밖이므로 PROGRESS.md의 제안에 기록하였다.
