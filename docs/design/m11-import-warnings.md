# M11 가져오기의 표준 처리와 경고 설계

## 1. 범위

M11은 보완 인터뷰의 결정을 구현한다. 근거는 명세 F16, F19, 가정 "F16 무시한 입력의 경고"와 "AC-10 경계 사례 9", 수용 기준 AC-03, AC-09, AC-10이다. M11-1(AC-09 (3)의 두 규칙 형태 고정 문장)과 M11-2(표준 처리를 기대하는 시험 사례, fb490c4)는 완료하였다. 이 문서는 M11-3(JSON-LD와 CSVW의 표준 처리와 경고)과 M11-4(문서)의 설계이다.

코드 스케치는 `m11-sketch.lean`이다. 현재 라이브러리 위에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m11-sketch.lean`으로 확인한다. 3절의 경고 경로는 M11-3b에서 구현되었으므로, 스케치는 `Rdf`의 이름을 사용하고 4~6절의 정의를 담는다. 읽기 함수는 M11-3a에서 이동한 `Lexical`의 이름을 사용한다.

변경하는 동작은 다음 세 가지이다.

| 입력 | 현재 | M11 이후 |
|---|---|---|
| IRI로 확장되지 않는 JSON-LD 키 | 오류, 종료 코드 2 | RDF에서 제외하고 경고 |
| CSVW 메타데이터의 알 수 없는 속성 | 오류, 종료 코드 2 | 무시하고 경고 |
| 자료형에 맞지 않는 CSV 셀 | 자료형을 유지(`"twelve"^^xsd:integer`) | 문자열 값(`"twelve"`)과 경고 |

xsd:decimal로 변환한 JSON 수는 작성한 숫자를 유지한다(F16의 예외). 구문 오류와 그 밖의 읽기 오류는 현재와 같이 종료 코드 2로 끝난다.

## 2. 사용 예

경고는 표준 오류 출력에 기록된다. 표준 출력과 종료 코드는 변하지 않는다. 아래의 위치는 M11-2의 시험 사례에서 계산한 값이다.

```text
$ lake exe plant quads evals/cases/import/jsonld/dropped.jsonld
evals/cases/import/jsonld/dropped.jsonld:15:3: warning: ignored the key "inspecter": it does not expand to an IRI (define it in the context or set @vocab)
evals/cases/import/jsonld/dropped.jsonld:16:3: warning: ignored the key "@comment": it has the form of a keyword, and JSON-LD has no keyword @comment
(standard output: 5 quads, exit code 0)

$ lake exe plant quads evals/cases/import/csvw/ignored.csv
evals/cases/import/csvw/ignored.csv-metadata.json:5:3: warning: ignored the property "note" in a table: CSVW does not define it there
evals/cases/import/csvw/ignored.csv-metadata.json:6:31: warning: ignored the property "delimeter" in a dialect: CSVW does not define it there
evals/cases/import/csvw/ignored.csv-metadata.json:9:5: warning: ignored the property "language" in a table schema: CSVW does not define it there
evals/cases/import/csvw/ignored.csv-metadata.json:14:62: warning: ignored the property "datatyp" in a column: CSVW does not define it there

$ lake exe plant check evals/cases/import/csvw/defects.csv --json > report.json
evals/cases/import/csvw/defects.csv:2:33: warning: read the cell "twelve" as a string: it is not a valid integer (column "affected_units")

$ lake exe plant check t.csv        # the metadata has "tableschema" in place of "tableSchema"
t.csv-metadata.json:2:3: warning: ignored the property "tableschema" in a table: CSVW does not define it there
t.csv-metadata.json:1:1: error: the table has no tableSchema
(exit code 2)
```

Lean에서 `Import.read`를 호출하는 코드는 경고와 기존 결과를 함께 받는다.

```lean
let read ← Import.read [{ path := "data/line3.jsonld" }]
for w in read.warnings do IO.eprintln w.show
match read.result with
| .ok input => useRecords (Import.records Plant.ontology input)
| .error errors => for e in errors do IO.eprintln e.show
```

## 3. 경고의 구조

### 3.1 데이터

`Leanonia/Rdf.lean`에 다음을 추가한다(M11-3b, 1796290).

- `Warning`은 `file`, `line`, `column`, `key`, `message`를 가진다. `show`는 `<file>:<line>:<column>: warning: <message>`를 반환한다. 오류(`SyntaxError.show`)와 같은 형식이며 표지만 `warning`이다. 메시지의 줄바꿈 문자는 `\n`과 `\r`로 표시하여 경고 하나를 한 줄로 출력한다(M11-3f). 여러 줄로 된 CSV 셀이나 줄바꿈이 있는 JSON 키도 경고 한 줄이 된다.
- `Warned α`는 `warnings : Array Warning`과 `result : α`를 가진 구조체이다. `Warned.map`을 함께 정의한다.
- `Reader`에 `warnings : Array Warning := #[]`를 추가한다.
- `warnAt pos key message : Parse Unit`은 현재의 `src`와 `path`로 줄과 열을 계산한다(`failWith`와 같다). 같은 파일에서 같은 키를 이미 경고하였으면 위치를 계산하지 않고 생략한다.
- `warned ws file key`와 `addWarning ws w`는 "파일마다 같은 키는 한 번"을 판정하는 하나의 조건이다.
- `runParse act reader : Warned (Except SyntaxError α)`이다. `EStateM`은 오류에서도 상태를 반환하므로 오류가 발생한 읽기의 경고도 보존된다.
- `runReader`는 `runParse` 위에서 정의한다. 파서를 실행하는 함수는 `runReader`와 `runParse` 둘이며 둘 다 경고를 보존한다.
- `byPosition`은 파일을 처음 나타난 순서로, 파일 안의 경고를 줄과 열의 순서로 정렬한다.

### 3.2 소유와 위치

경고 배열의 소유자는 파서 실행마다 하나인 `Reader`이다. 다른 함수는 이 배열에 기록하지 않는다. 여러 실행의 경고는 `Import.read`만 통합한다(separate-before-serializing-shared-state).

- `within`은 `src`, `path`, `pos`만 복원한다. 따라서 맥락 파일 안에서 발생한 경고는 맥락 파일의 경로와 위치를 가지며, `quads`와 같이 상태에 유지된다. `within`은 변경하지 않는다.
- 메타데이터 읽기(`Csvw.tableFor`)는 메타데이터 파일의 경로와 위치를, CSV 읽기(`Csvw.quads`)는 CSV 파일의 경로와 위치를 사용한다.
- 키의 위치는 키 문자열의 여는 따옴표이다. 셀의 위치는 셀의 첫 바이트이다.

### 3.3 파일마다 한 번

같은 파일의 같은 키는 한 번 경고한다(명세 가정). 키는 JSON-LD의 키나 항, CSVW의 속성 이름, CSV 셀의 열 이름이다. 따라서 형식에 맞지 않는 셀은 열마다 파일에서 한 번 경고된다.

- 파서 안에서는 `warnAt`이 `warned`로 확인한다. 반복된 키는 `lineColumn`을 다시 계산하지 않으므로, 큰 파일에서도 위치 계산은 키마다 한 번이다.
- 여러 실행 사이에서는 `Import.read`가 `addWarning`으로 확인한다. CSV 파일 다섯 개가 같은 `csv-metadata.json`을 사용하거나 같은 파일을 두 번 지정하여도 경고는 한 번이다.
- 유지되는 경고는 처음 발생한 경고이다.

### 3.4 흐름과 시그니처

| 이름 | 현재 | M11 이후 |
|---|---|---|
| `Rdf.runReader`, `Import.parse` | `Except SyntaxError (Array Quad)` | `Warned (Except SyntaxError (Array Quad))` |
| `JsonLd.quads`, `Csvw.quads` | `Except SyntaxError (Array Quad)` | `Warned (Except SyntaxError (Array Quad))`, `runReader`로 실행 |
| `Csvw.tableFor` | `Except SyntaxError (Option Table)` | `Warned (Except SyntaxError (Option Table))`, `runParse`로 실행 |
| `Import.readFile` | `IO (Except ReadError (Array Quad))` | `IO (Warned (Except ReadError (Array Quad)))` |
| `Import.read` | `IO (Except (List ReadError) Input)` | `IO (Warned (Except (List ReadError) Input))` |
| `Cli.loadData` | `IO (Except (List String) (Dataset O))` | `IO (Option (Dataset O))` |
| `Import.Input`, `ReadError`, `SyntaxError`, `within` | | 변경 없음 |

`JsonLd.quads`와 `Csvw.quads`가 직접 작성한 `match act.run` 블록(JsonLd.lean 643~648행, Csvw.lean 550~561행)은 `runReader`로 대체한다. `readFile`의 CSVW 분기에서, 다른 파일을 기술하는 메타데이터 후보(`.ok none`)의 경고는 제외한다. 이 CSV와 관계없는 경고이기 때문이다. 오류가 발생한 후보는 경고를 유지한다. 이 CSV를 기술하는 후보는 메타데이터의 경고와 CSV의 경고를 통합한다.

### 3.5 명령줄

`Cli.readInput sources : IO (Option Import.Input)`는 경고를 출력한 뒤 읽기 오류를 출력한다. 파일을 읽는 여섯 명령(`check`, `classify`, `quads`, `run`, `query`, `shacl --view`)은 모두 이 함수를 사용한다. `checkFiles`, `classifyCommand`, `printQuads`는 직접 호출하고, `runCommand`, `queryCommand`, `shaclCommand`는 `loadData`를 통해 호출한다. 현재 네 곳에서 반복되는 오류 출력은 이 함수 하나로 통합한다.

- 표준 오류에는 경고, 읽기 오류의 순서로 기록한다. `run`의 단계 오류와 `shacl --view`의 데이터 문제는 그 뒤에 출력된다.
- 종료 코드 2에서도 경고를 출력한다. 메타데이터의 오타가 뒤따르는 오류의 원인인 경우가 많기 때문이다(예: `tableschema`).
- 표준 출력, `--json` 출력, 종료 코드는 변하지 않는다. 경고가 없는 입력의 표준 오류는 현재와 같이 비어 있다(`LeanoniaTest/Cli.lean`의 `stderr := ""` 단언 28개).

경고에 관련된 Lean 이름(`Warning`, `Warned`, `warnAt` 등)은 내부 API이다. README 368행에 따라 `docs/api`의 색인에 추가하지 않는다. 명령의 동작인 경고는 `docs/api/commands.md`에 설명한다(9절).

## 4. JSON-LD 키와 항 정의

JSON-LD 1.1의 확장 알고리즘(13.3단계)은 확장한 속성이 null이거나 콜론을 포함하지 않으면 키를 제외하고 값도 처리하지 않는다. RDF 변환 알고리즘은 속성이 빈 노드이거나 절대 IRI가 아니면 트리플을 생성하지 않는다. 그러나 노드 맵 생성은 그 값에 있는 노드 객체를 처리하므로, 그 노드의 트리플은 생성된다. leanonia는 이 두 규칙을 따른다.

| 키 | 현재 | M11 이후 | 경고 |
|---|---|---|---|
| 키워드, 키워드의 별칭 | 키워드 | 같음 | 없음 |
| null로 정의한 항 | 제외 | 같음 | 없음 |
| 키워드 형태(`@comment`, `@foo`) | 제외 | 제외, 값을 처리하지 않음 | 있음 |
| 콜론이 없는 결과(`@vocab`이 없을 때의 `temprature`) | 오류 | 제외, 값을 처리하지 않음 | 있음 |
| 빈 노드(`@vocab: "_:"`, `_:b`로 정의한 항, `"_:p"`) | 오류(`_:b`로 정의한 항은 `<_:b>` 출력) | 값은 처리하고 이 키의 트리플은 생성하지 않음 | 있음 |
| 콜론이 있으나 절대 IRI가 아닌 결과(`@vocab`이 없을 때의 `a/b:c`) | 오류(`a/b:c`로 정의한 항은 `<a/b:c>` 출력) | 빈 노드와 같음(항 정의는 아래의 오류) | 있음 |
| 절대 IRI(항, compact IRI, `@vocab`, `exx:p`) | 속성 | 같음 | 없음 |

구현은 다음과 같다.

- `expandKey`는 순수 함수 `Context → String → Key`가 된다(스케치). `Key.drop`은 `nullTerm`(경고 없음)과 `dropped reason`(경고)으로 나뉜다. 경고하지 않는 경우는 생성자로 구분된다.
- `entries`는 `dropped`에서 `warnAt pos key s!"ignored the key \"{key}\": {reason}"`를 호출하고 값은 처리하지 않는다. `property i d`에서 `i`가 절대 IRI가 아니면(`hasScheme`가 거짓) 경고한 뒤 속성으로 유지한다.
- `property`(JsonLd.lean 574행)는 값을 변환한 뒤, `iri`가 절대 IRI가 아니면 `emit`만 생략한다. 역방향 속성의 리터럴 값 오류는 현재와 같다.
- 빈 노드 키의 경고 문구는 `the key "<key>" expands to <iri>, which is not an absolute IRI: it gives no triple, and the nodes in its value are kept`이다.
- 이 키의 값에 있는 목록(`@list`, `@list` 컨테이너)은 RDF 목록 트리플을 생성하지 않는다. JSON-LD 1.1은 노드 맵에 목록 객체를 유지하고 RDF 변환에서 이 키를 생략하기 때문이다. 목록 항목의 노드 객체는 처리한다.
- `@vocab`이 있으면 `a/b:c`, `@foo1`, `:x` 같은 키는 IRI 확장 7단계에 따라 `@vocab`과 연결되어 절대 IRI가 되므로 경고하지 않는다.

항 정의(`defineTerm`)는 JSON-LD 1.1의 항 정의 생성 알고리즘을 따른다.

- 키워드 형태의 항(`"@label": ...`)은 무시하고 경고한다(현재는 경고 없이 무시한다). 문구는 `ignored the term "<term>": it has the form of a keyword`이다. 맥락 파일에 있으면 맥락 파일의 위치를 가진다.
- `@id`가 키워드 형태인 항(`"p": "@foo"`)은 정의하지 않고 경고한다(현재는 오류). 문구는 `ignored the term "<term>": its @id "<id>" has the form of a keyword`이다.
- `@reverse`가 키워드 형태인 항(`"p": {"@reverse": "@foo"}`)도 정의하지 않고 경고한다. 문구는 `ignored the term "<term>": its @reverse "<value>" has the form of a keyword`이다.
- 키워드 형태의 `@id`나 `@reverse`로 정의를 무시한 항은 앞선 맥락의 정의도 제거된다. 항 정의 생성 알고리즘이 6단계에서 이전 정의를 제거한 뒤 반환하기 때문이다.
- 항의 경고와 키의 경고는 같은 키 이름을 사용한다. 따라서 경고한 항을 같은 파일에서 키로 사용하면 키의 경고는 추가되지 않는다.
- IRI 대응이 키워드, 빈 노드, 절대 IRI가 아닌 항(`"p": "a/b:c"`)은 `invalid IRI mapping` 오류이다. 현재는 콜론의 포함 여부만 확인한다(JsonLd.lean 187·203행). `@reverse`의 IRI 대응은 빈 노드나 절대 IRI여야 하며, 키워드는 현재와 같이 오류이다.

역방향 속성의 값은 노드여야 한다(M11-3f). 역방향 항, `@reverse` 맵의 키, `@reverse` 맵 안의 역방향 항(두 번 역방향이므로 정방향 트리플을 생성한다)의 값에 목록 객체, 값 객체, 리터럴이 있으면 `invalid reverse property value` 오류이다. JSON-LD 1.1 확장 알고리즘의 13.13.4.1단계와 13.4.13.4.2.1.1단계에 해당한다. 현재는 정방향으로 바뀐 항의 리터럴과 모든 목록을 허용한다.

값이 null로 확장되면 키를 무시한다(13.10단계). JSON null과 `@value`가 null인 값 객체(15.3단계)가 이에 해당한다. 이 검사는 목록 변환(13.11단계)보다 먼저이므로, 목록 컨테이너 항의 값이 `{"@value": null}`이면 `rdf:nil`을 생성하지 않고 `@reverse` 맵 안에서도 오류가 아니다(M11-3g). 배열 `[{"@value": null}]`은 빈 배열로 확장되므로 `rdf:nil`이다. `@language`만 있는 맵도 null로 확장된다(18단계, W3C 시험 expand #t0008). leanonia는 이 맵을 제외하고 `@language` 키의 위치에 경고를 출력한다(M11-3h). `@language`와 다른 항목이 함께 있는 맵은 노드 객체이며, leanonia는 `@language`를 경고와 함께 무시한다(M11-3i).

노드 객체의 키워드는 JSON-LD 1.1의 처리를 따른다(M11-3i). `@id`, `@type`, `@graph`, `@reverse`, `@nest`, `@index` 이외의 키워드는 RDF 변환에서 사용되지 않으므로(문법 9.2절), leanonia는 키워드마다 파일에서 한 번 경고하고 노드의 다른 항목을 처리한다. 경고의 키는 `<키워드> in a node object`이며, 키워드의 별칭도 같은 키워드로 판정한다. `@language` 값이 문자열이 아니거나 `@direction` 값이 `ltr`, `rtl`이 아니면 오류이다(13.4.8.1단계, 13.4.9단계). `@nest` 값 안의 키워드는 바깥 노드의 키워드로 처리한다(14.2.2단계). `@type`은 바깥 노드에 유형을 추가하고, `@id`, `@reverse`, `@graph`, `@included`는 `not supported` 오류이다. 명시적 `@list` 안의 배열은 키가 목록 컨테이너일 때만 중첩 목록이 되며, 그 밖에는 배열의 항목을 바깥 목록에 추가한다(5.2.2단계, 5.2.3단계).

최상위 맵과 `@graph` 배열의 맵도 JSON-LD 1.1과 같이 검사한다(M11-3j). `@value`가 있는 맵은 값 객체로 검사한 뒤 제외하고(15.1단계, 19.1단계), `@set`이 있는 맵에 `@index` 이외의 항목이 있으면 오류이다(17.1단계). `@list`가 있는 맵은 `@index` 이외의 항목이 없으면 제외하고, 그 밖에는 `@list`를 경고와 함께 무시하여 노드 객체로 처리한다(13.4.11.1단계). 0.1.0은 이 맵을 모두 메시지 없이 제외하였으므로, `@id`, `@list`, 속성이 함께 있는 노드의 트리플이 누락되었다. 문자열이 아닌 `@index`(13.4.10.1단계), null인 `@nest` 값(14.2.1단계), null인 `@type` 값(13.4.4.1단계)은 오류이다. `@reverse` 맵의 `@context`는 맵의 항목을 읽기 전에 처리한다(13.4.13.2단계, 9단계).

최상위 맵에 `@id` 없이 `@graph`와 `@language`가 함께 있으면 이 맵은 노드 객체이므로, `@graph`의 쿼드는 빈 노드를 이름으로 가진 그래프에 포함된다. 이 그래프는 맥락을 선택하지 않으므로 `check`는 알 수 없는 그래프로 보고한다. 0.1.0은 이 입력을 `invalid node object` 오류로 처리하였고, rdflib은 이 쿼드를 기본 그래프에 포함한다.

다음 차이는 수정하지 않고 README의 차이 목록에 기록하였다. 노드와 그 `@nest` 값에 같은 키워드가 있으면 JSON-LD 1.1은 `colliding keywords` 오류이지만, leanonia는 이 입력을 읽고 해당 키워드를 무시한다. 반대로 leanonia가 오류로 처리하는 입력도 있다. `@nest` 값의 `@list`와 `@set`은 `invalid @nest value` 오류이지만 JSON-LD 1.1은 `@value`만 거부한다(14.2.1단계). `@type`과 그 별칭이 한 노드에 함께 있으면 `colliding keywords` 오류이지만 JSON-LD 1.1은 유형을 합한다(13.4.2단계). 최상위 맵에 `@list`와 함께 `@set`이나 `@value`가 있으면 오류이지만 JSON-LD 1.1은 `@list`를 먼저 제거한다. 최상위 맵에 `@list`와 `@graph`만 있으면 leanonia는 `@list`를 경고하고 `@graph`의 쿼드를 빈 노드를 이름으로 가진 그래프에 포함한다. JSON-LD 1.1은 `@list`를 제거한 뒤 `@graph`만 남은 맵을 기본 그래프로 처리한다(네 번째 검토의 지적). `@nest` 값을 합하면 `@language`만 남는 맵은 JSON-LD 1.1에서 null이지만, leanonia는 빈 노드에 대한 연결을 생성한다. 목록 컨테이너 키의 값에서 배열 안의 `@set` 객체와 `@set` 객체 안의 배열은 중첩 목록이 되어야 하지만, leanonia는 그 항목을 바깥 목록에 추가한다. 최상위 맵에 `@list`와 `@language`만 있으면 13.4.11.1단계에서 목록이 제거되고 18단계에서 null이 되므로 오류가 아니다. leanonia도 트리플을 생성하지 않으며, 두 키워드를 경고한다.

rdflib 7.6.0은 빈 노드로 확장되는 키의 값을 처리하지 않는다(M11-2 위임 보고, rdflib `jsonld.py` 427~437행). leanonia는 JSON-LD 1.1을 따르므로 그 값에 있는 노드의 트리플을 생성한다. 이 구성은 AC-03의 시험 사례에서 제외하였고 `LeanoniaTest`에서 확인한다. README의 차이 목록에 기록한다.

## 5. CSVW 메타데이터의 속성

CSVW 메타데이터 어휘 §4에 따라 정의되지 않은 속성은 무시하고 경고한다. 공통 속성(접두사 이름, 절대 IRI)은 표 그룹, 표, 스키마, 열, 자료형에서 허용되며 경고하지 않는다. 방언(dialect)에는 공통 속성이 허용되지 않으므로 경고한다.

`checkKeys fs allowed unsupported what`(스케치)는 표 그룹, 표, 스키마, 열에서 사용한다. `unsupported`의 속성은 "not supported" 오류이다. `allowed`, 상속 속성, 콜론을 포함한 이름은 통과하고, 그 밖의 속성은 경고한다. 방언과 자료형은 현재의 반복문에 같은 규칙을 적용한다.

| 수준, 위치 | 읽는 속성 | 지원하지 않음(오류) | 콜론을 포함한 이름 | 그 밖 |
|---|---|---|---|---|
| 표 그룹, `describe` | `@context @id @type tables tableSchema dialect notes tableDirection`, 상속 속성 | `transformations` | 통과 | 경고 |
| 표, `describe` | `@id @type url tableSchema dialect notes suppressOutput tableDirection`(표 하나의 형태는 `@context` 추가), 상속 속성 | `transformations` | 통과 | 경고 |
| 스키마, `tableOf` | `@id @type columns primaryKey rowTitles`, 상속 속성 | `foreignKeys` | 통과 | 경고 |
| 열, `column` | `@id @type name titles virtual suppressOutput`, 상속 속성 | 없음 | 통과(`qudt:unit` IRI는 읽음) | 경고 |
| 방언, `dialectOf` | 현재의 `match` 분기가 읽는 키 | 현재와 같음(384~386행) | 경고(현재는 통과) | 경고(현재는 오류) |
| 자료형, `datatypeOf` | `@id @type base` | `format length minLength maxLength minimum maximum minInclusive maxInclusive minExclusive maxExclusive` | 통과(현재는 오류) | 경고 |
| `@context` 객체, `metadataBase` | `@base @language` | 없음 | 오류(현재와 같음) | 오류(현재와 같음) |

- "not supported" 오류의 문구는 `the property "<k>" in <place>`로 통일한다. `transformations`는 표 그룹과 표에서, `foreignKeys`는 스키마에서 정의된 속성이다. 다른 수준에서는 알 수 없는 속성으로 경고한다.
- `@context` 객체는 CSVW가 `@base`와 `@language`로 제한하므로 현재의 오류를 유지한다. W3C CSVW 시험 test274는 이 입력을 오류로 처리하는 시험(`NegativeRdfTest`)이다.
- `describe`는 `url`로 이 CSV를 기술하는 표를 먼저 찾고, 그 표와 표 그룹의 키만 검사한다. 현재는 일치하는 표까지의 모든 표를 검사하므로, 앞의 표에 있는 `transformations`가 뒤의 표에 해당하는 CSV의 읽기를 중단한다. `url`이 없는 표는 키를 검사한 뒤 현재와 같이 오류를 보고한다. 이때 `"ur"` 같은 오타의 경고가 오류의 원인을 설명한다.
- 경고 문구는 `ignored the property "<k>" in <place>: CSVW does not define it there`이다. `<place>`는 `a table group`, `a table`, `a table schema`, `a column`, `a dialect`, `a datatype` 가운데 하나이다.

정의된 속성의 잘못된 값(예: `"required": "yes"`)은 M11에서 변경하지 않으며 현재와 같이 오류이다. CSVW는 경고 후 기본값을 사용한다. 이 차이는 README에 기록하고 `evals/QUESTIONS.md` Q10으로 질문한다.

## 6. CSV 셀의 검사

### 6.1 Lexical 모듈

`Import.lean` 152~219행의 `natOf`, `signed`, `parseInteger`, `parseDecimal`, `parseDouble`, `parseDate`, `parseBoolean`, `datatypes`, `literal`을 새 모듈 `Leanonia/Lexical.lean`(`namespace Leanonia.Lexical`)으로 내용의 변경 없이 이동한다. `Import`는 `Csvw`를 가져오므로 `Csvw`는 `Import`의 함수를 사용할 수 없다. `Lexical`은 두 모듈이 함께 가져온다. 호출하는 곳의 이름은 같은 커밋에서 변경한다(Cli.lean 167~181행, Shacl.lean 273·496행, ShaclAgree.lean 41·47·958행, LeanoniaTest/Import.lean). `Leanonia.lean`의 모듈 목록과 해설 README 20행의 모듈 목록에 `Lexical`을 추가한다.

### 6.2 형식 검사

`Lexical.wellFormed datatype lexical`은 형태가 자료형의 어휘 공간(XSD 1.1)에 속하는지 판정한다(스케치). `literal`은 leanonia가 읽는 값을 결정한다. 두 함수는 같은 읽기 함수를 사용하지만 답이 다를 수 있다.

| 자료형 | 판정 |
|---|---|
| `boolean`, `integer`, `decimal` | `datatypes`의 읽기 함수가 받아들이면 유효 |
| `date` | 시간대(`Z`, `±hh:mm`, 최대 `14:00`)를 제거한 뒤 `parseDate`와 `Date.valid` |
| `double`, `float`(CSVW `number`) | `INF`, `+INF`, `-INF`, `NaN`, 또는 십진수 가수와 선택적 지수이며 크기 제한은 없음 |
| 그 밖(`dateTime`, `time`, `gYear`, `int` 등) | 검사하지 않고 자료형을 유지 |

시간대가 있는 날짜는 `xsd:date`를 유지한다. leanonia의 `Date`는 시간대를 표현하지 않으므로, 검사기는 이 값을 `range(p)` 위반으로 보고한다. 이는 현재 RDF 입력의 처리와 같다.

### 6.3 셀의 처리

- `Csvw.Column`의 `stringLike : Bool`은 `base : String`(CSVW의 기본 자료형 이름)으로 대체한다. 공백 제거(`cellValue`)는 `stringLike col.base`로, 형식 검사는 `datatypeIri col.base`로 판정한다. 파생 자료형(`{"base": "integer", "@id": ".../Count"}`)은 정수로 검사하고, 유효하면 `Count`로 기록한다.
- `item`은 셀의 위치를 받는다. H-RDF 표지(`hrdf:Absent`, `hrdf:Unknown`)와 null 셀은 검사하지 않는다. 기본값(`default`)으로 대체한 빈 셀은 그 셀의 위치에서 검사한다.
- 형식에 맞지 않는 셀은 `.typed s (xsd "string")`이 된다. CSVW는 기본 자료형이 문자열일 때만 열의 언어를 적용하므로 언어 태그를 붙이지 않는다(스케치의 `cellTerm`).
- 구분자 목록은 항목마다 검사한다. 형식에 맞지 않는 항목만 문자열이 된다.
- 단위 열(QUDT)은 수를 검사한 뒤 값 노드를 만든다. 형식에 맞지 않으면 `qudt:numericValue`가 문자열이 되고 노드의 구조는 유지된다.
- `valueUrl`이 있는 열, 출력하지 않는 열, 가상 열은 리터럴을 생성하지 않으므로 검사하지 않는다.
- 경고 문구는 `read the cell "<s>" as a string: it is not a valid <base> (column "<name>")`이다. 키는 열 이름이다.

검사기에서 `.string "twelve"`는 `integer` 범위로 해석되지 않으므로 `range(p)` 위반은 유지된다.

## 7. 작업 분할

M11-3은 수정할 파일이 10개를 초과하므로 다섯 작업으로 나눈다. 모두 `Leanonia/`의 공유 파일을 수정하므로 차례로 위임한다.

| 작업 | 내용 | 주요 파일 | 끝 기준 |
|---|---|---|---|
| M11-3a | 리터럴 읽기 함수를 `Lexical`로 이동하고 동작은 변경하지 않음 | Lexical.lean(새 모듈), Import, Cli, Shacl, ShaclAgree, Leanonia.lean, LeanoniaTest/Import | G1, AC-09 |
| M11-3b | 경고 경로를 추가하고 경고는 아직 발생시키지 않음 | Rdf, Import, JsonLd, Csvw, Cli, LeanoniaTest(Rdf, Turtle, JsonLd, Csvw, Import) | G1과 `warnAt` 시험, AC-03·AC-10 유지 |
| M11-3c | JSON-LD 키와 항 정의(4절) | JsonLd, LeanoniaTest/JsonLd, 시험 자료, LeanoniaTest/Cli | AC-03의 jsonld 3/3 |
| M11-3d | CSVW 속성(5절) | Csvw, LeanoniaTest/Csvw, 시험 자료, LeanoniaTest/Import·Cli | AC-03의 csvw/ignored.csv |
| M11-3e | CSV 셀(6.2~6.3절) | Lexical, Csvw, LeanoniaTest/Csvw·Import·Cli | AC-03 16/16 |

## 8. 시험 계획

변경하는 기존 시험의 행 번호는 fb490c4 기준이다.

- LeanoniaTest/JsonLd.lean
  - 6~13행의 `convert`가 경고 줄을 먼저 반환한다.
  - 23~25행의 `undefinedKey`는 경고 문구가 된다.
  - 73~75행은 `@foo`의 경고를 확인한다.
  - 314~319행은 경고와 남은 쿼드를 확인한다.
  - 380~383행의 `readLines`는 `.result`를 사용한다.
- LeanoniaTest/Csvw.lean
  - 6~14행의 `convert`는 `tableFor`와 `quads`의 경고를 먼저 반환한다.
  - 247~251행의 `twelve`는 평문 리터럴과 경고(`t.csv:2:4`)가 된다.
  - 387~389행(`titel`), 401~403행(`comment`), 404~406행(`delimeter`)은 쿼드와 경고가 된다.
  - 395~397행(`tableschema`)과 398~400행(`column`)은 경고와 기존 오류가 된다.
  - 427~432행과 440~442행은 "not supported" 오류의 새 문구를 사용한다.
  - 460~463행은 `.result`를 사용한다.
- LeanoniaTest/Import.lean
  - 9~28행은 `Lexical.literal`을 사용한다.
  - 74행, 206~211행, 250~253행은 `.result`를 사용한다.
  - `importsExample`은 예제의 모든 파일이 경고 없이 읽히는 것을 확인한다.
- LeanoniaTest/Rdf.lean 9·14행과 LeanoniaTest/Turtle.lean 9·19행은 `Import.parse`의 `.result`를 사용한다.
- LeanoniaTest/Cli.lean의 `stderr := ""` 단언 28개는 변경하지 않는다.

새 시험은 다음과 같다.

- 경고 경로(M11-3b). `within` 안팎의 위치, 같은 키의 생략, 오류 뒤의 경고 보존을 확인한다(스케치의 `acrossFiles`와 같은 형태).
- JSON-LD(M11-3c). 4절 표의 행마다 하나씩 시험한다.
  - 빈 노드 키의 값에 있는 노드는 트리플을 생성하고, 연결 트리플은 생성하지 않는다.
  - `_:b`로 정의한 항을 일반 속성과 `@reverse`로 시험한다.
  - 키워드 형태의 항과 `@id`, `a/b:c` IRI 대응의 오류를 시험한다.
  - 두 노드 객체의 같은 키는 한 번 경고한다.
  - 맥락 파일의 경고 위치를 시험한다(`LeanoniaTest/data/jsonld/`의 문서와 맥락 파일).
- CSVW 속성(M11-3d).
  - 수준마다 알 수 없는 속성 하나와 콜론 이름 하나를 시험한다.
  - 방언의 `dc:title`은 경고하고, 자료형의 `dc:title`은 통과한다.
  - 열의 `transformations`는 경고한다. 일치하지 않는 표의 `transformations`는 오류가 아니다.
  - `"ur"`은 경고와 오류를 출력한다.
  - 두 CSV가 같은 메타데이터를 사용하면 `Import.read`의 경고는 한 번이다.
- CSV 셀(M11-3e).
  - 6.2절 표의 자료형마다 유효한 값과 무효한 값을 시험한다.
  - 파생 자료형, `lang`과 정수 자료형, 구분자 목록, 단위 열, 형식에 맞지 않는 기본값을 시험한다.
  - 한 열의 두 셀은 한 번, 두 열은 두 번 경고한다. H-RDF 표지는 검사하지 않는다.
- `capture` 시험(LeanoniaTest/Cli.lean).
  - 키 하나만 다른 두 JSON-LD 파일의 `check --json`은 표준 출력과 종료 코드가 같다. 표준 오류는 경고 한 줄과 빈 문자열이다.
  - CSVW에서 경고 뒤에 오류가 출력되고 종료 코드는 2이다.
  - `quads`는 셀 경고를 출력하고 종료 코드는 0이다.
  - `query`(`loadData` 경로)도 경고를 출력한다.

## 9. 문서 수정 목록(M11-4)

행 번호는 fb490c4 기준이며 교차 판정자가 확인하였다.

- README.md
  - 362행: 파일을 읽는 명령은 표준 오류에 경고를 출력할 수 있으며, 종료 코드와 표준 출력은 변하지 않는다.
  - 425행: `Literal.raw` 행에 형식에 맞지 않는 CSV 셀은 `Literal.string`이 된다는 내용을 추가한다.
  - 427~438행(차이 목록): 431, 433, 434행을 삭제하고 decimal 항목(432행)을 유지한다. 빈 노드 키에 대한 rdflib 7.6.0과의 차이, CSVW의 정의된 속성의 잘못된 값(Q10), 검사하는 셀 자료형의 범위를 추가한다.
  - 438행 뒤, 440행 `## SHACL export scope` 앞에 경고 문단을 추가한다.
  - 550행(Assumed behaviour): "four import differences"를 decimal 예외와 이 문서의 가정으로 대체한다.
- docs/api/commands.md 283행 부근에 경고가 먼저 출력된다는 내용을 추가한다. 파일 끝(315행) 뒤에 `## Warnings` 절을 추가한다(문구, 순서, 키·속성·열마다 한 번, null 항의 예외).
- docs/api/checker.md 315행: 표준 오류의 경고는 종료 코드를 바꾸지 않는다.
- docs/api/schema.md 283행: `raw` 행에 형식에 맞지 않는 CSV 셀은 `string`이 된다는 내용을 추가한다.
- docs/commentary/08-import.md
  - 76행의 예("정의되지 않은 JSON-LD 키")를 교체하고 77행 뒤에 경고의 행을 추가한다.
  - 83행에 경고의 형식을 추가한다.
  - 87행에 셀의 처리를 추가한다.
  - §8.5(89행)에서 93·95·96행의 항목을 삭제하고, 정의된 속성의 잘못된 값(Q10)과 검사하지 않는 셀 자료형을 추가한다. 91·98행의 "네 항목"을 수정한다.
  - 새 절 §8.6 "무시한 입력의 경고"는 `warnAt`과 `expandKey`를 `-- ANCHOR:` 표시로 인용한다(W7).
- docs/commentary/README.md 20행: `Lexical` 모듈과 경고 주제를 추가한다.
- CHANGELOG.md 5~7행 Unreleased
  - Changed: 세 동작, 항 정의, "not supported" 문구, 검사하는 표.
  - Added: 표준 오류의 경고, `Lexical` 모듈.
  - Fixed: `_:b`로 정의한 항이 `<_:b>`를 출력하던 문제.
- docs/design/m4-json-ld-csvw.md와 m4-sketch.lean은 기록으로 유지한다.

## 10. 종합 결정

설계 후보 두 개를 독립적으로 작성하였다. 후보 1은 opus xhigh, 후보 2는 주 대화와 같은 모델이 작성하였다. 읽기 전용 판정자(opus xhigh)가 평가표 R1~R5로 두 후보를 비교하였다.

- 기준은 후보 1이며, 판정자와 주 대화의 선택이 일치하였다. 이유는 다음과 같다.
  - 경고 상태의 소유자가 하나이다(파서 실행마다 `Reader`, 통합은 `Import.read`).
  - `Key`는 경고하지 않는 경우를 생성자로 구분한다.
  - `Lexical.wellFormed`는 CSVW의 검사와 값 읽기를 구분한다.
  - `Column.base` 하나로 공백 제거와 검사를 판정한다.
- 판정자는 후보 2의 점수(21)를 후보 1(18)보다 높게 평가하였다. 그 차이는 행 번호의 정확성과 공유 검사 함수에서 비롯되었으며, 후보 2의 표준 해석 오류는 그 공유 검사 함수의 구조에서 비롯되었다.
- 후보 2에서 가져온 것은 다음과 같다.
  - 파서 실행 함수 하나(`runReader`를 `runParse` 위에 정의)
  - 경고와 오류를 출력하는 `Cli.readInput`
  - 내부 API로 유지하는 방침(색인 추가 없음)
  - 시험과 문서의 정확한 행 번호
  - 위치 순서의 정렬(`byPosition`)과 단순한 `checkKeys` 시그니처
- 두 후보와 다르게 정한 것은 다음과 같다.
  - 빈 노드 키의 값. 두 후보는 rdflib을 따라 값을 처리하지 않았다. F16은 decimal 하나만 예외로 정하였으므로 JSON-LD 1.1을 따른다.
  - 방언의 공통 속성. 두 후보는 통과로 두었으나, CSVW는 방언에 공통 속성을 허용하지 않으므로 경고한다.
  - `@context` 객체의 다른 키는 오류를 유지한다.
  - 항 정의의 네 경우(키워드 형태의 항, 키워드 형태의 `@id`와 `@reverse`, 절대 IRI가 아닌 IRI 대응)는 JSON-LD 1.1을 따른다.
  - `double`의 검사는 `parseDouble`의 지수 제한(±1000)을 사용하지 않는다.
  - 수준별 키 목록 구조(`Level`)는 사용하지 않는다. 방언과 자료형은 현재의 반복문이 읽는 키를 판정하므로 별도의 목록이 필요하지 않다.
- 기각한 것은 다음과 같다.
  - 후보 2: `Warned`를 쌍(`.1`, `.2`)으로 표현하는 방법, 읽기 함수를 `Rdf.lean`으로 이동하는 방법, 시간대가 있는 날짜를 형식 오류로 판정하는 방법.
  - 후보 1: 경고만 출력하는 `Cli.readSources`(오류 출력이 네 곳에서 반복됨), `docs/api` 색인의 추가.

## 11. 수용한 대가

- `Import.read`와 파서 입구의 반환 형식이 변경되어 호출하는 곳은 `.result`를 사용한다. 대신 종료 코드 2에서도 원인이 되는 오타의 경고가 출력된다.
- 같은 판정(`warned`)을 발생과 통합의 두 곳에서 사용한다. 대신 위치 계산은 키마다 한 번이다.
- `wellFormed`와 `literal`의 답이 다를 수 있다(시간대가 있는 날짜, `INF`, `NaN`). 대신 CSVW의 어휘 공간과 일치한다.
- 셀 경고는 열마다 파일에서 한 번이다. 대신 큰 파일의 표준 오류가 제한된다. 같은 열의 다른 셀은 첫 셀을 수정한 뒤에 경고된다.
- 빈 노드 키에서 rdflib 7.6.0과 출력이 다르다. 대신 F16의 결정(표준의 처리, 예외는 decimal 하나)과 일치한다.
- 일치하지 않는 표의 키는 검사하지 않는다. 그 표의 오타는 해당 CSV를 읽을 때 경고된다.

## 12. 검토한 대안

- 성공한 읽기의 `Input`에만 경고를 두는 방법은 변경이 가장 작다. 그러나 `tableschema` 같은 오타가 오류의 원인일 때 경고가 출력되지 않으므로 기각하였다.
- 경고를 받는 콜백(`Import.read (onWarning : Warning → IO Unit)`)은 순수 파서에서 호출할 수 없다. 목록을 반환하는 방법과 함께 두 가지 방법이 존재하게 되므로 기각하였다.
- `SyntaxError`에 `ErrorKind.warning`을 추가하는 방법은 던질 수 있는 경고를 표현 가능하게 하므로 기각하였다.
- 통합할 때만 중복을 판정하는 방법은 반복된 키마다 위치를 계산하므로, 큰 파일에서 시간이 제곱으로 증가한다.
- 바이트 위치를 저장하고 마지막에 줄과 열로 변환하는 방법은 `within`과 범위 맥락 때문에 경로별 원본의 대응이 필요하다.

## 13. 미결 질문과 위험

- CSVW의 정의된 속성에 잘못된 값이 있는 경우(Q10)는 사용자의 답에 따라 M11 이후에 처리한다.
- 셀 경고는 열마다 한 번이다. 명세의 가정(F16, 같은 키는 파일마다 한 번)에 따른 동작이며, 나머지 셀 수는 보고하지 않는다.
- 검사하는 셀 자료형의 확장(`dateTime`, `time`, 범위가 있는 정수 유형)은 자료형 제약, `transformations`, `foreignKeys`와 함께 Q12로 사용자에게 질문한다. 자료형마다 `wellFormed`의 분기 하나이다.
- 위험: 읽기 함수의 이름 변경은 ShaclAgree.lean의 증명을 수정한다. 본문은 같으므로 증명은 유지되어야 하며, M11-3a에서 `lake build`와 AC-09로 확인한다.
- 위험: 하네스의 경계 사례 검사(`f"{error}:" in stderr`, run.py 538행)는 같은 위치의 경고와도 일치한다. M11-2의 실행에는 경고가 없다.

## 14. 다음 구현 단계

M11-3a에서 읽기 함수를 `Leanonia/Lexical.lean`으로 이동하고 호출하는 곳의 이름을 변경한다. 동작은 변하지 않으며 `lake build`와 AC-09로 확인한다.
