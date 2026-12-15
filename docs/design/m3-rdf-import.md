# M3 RDF 가져오기 설계

## 1. 범위

M3는 RDF 파일(N-Triples, N-Quads, Turtle, TriG)을 읽어 M1의 `Records`로 변환하고, 알 수 없는 어휘와 구문 오류를 보고한다. 예제의 실행 파일은 RDF 파일을 검사한다(`lake exe plant check line3.trig`). 명세의 근거는 SC3b(입력 형식), SC5의 1·5·8·9·10항, SC2(`read:` 줄), F16, F20, D9, D11, U7, T10이다. F16에 따라 M4의 JSON-LD와 CSVW는 이 설계의 쿼드로 변환된다. 수용 기준은 AC-03의 RDF 네 형식, AC-04, AC-10의 사례 01·08·09·10이다.

코드 스케치는 `m3-sketch.lean`이다. M2까지의 라이브러리와 예제 위에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m3-sketch.lean`으로 확인한다. 사용 예의 입력 파일은 `m3-samples/`에 있다. 스케치에는 `sorry`가 없다.

스케치는 모듈 순서로 작성하였다. 선언과 모듈의 대응은 다음과 같다.

- `Node`부터 `runReader`까지: `Leanonia/Rdf.lean`. RDF 항, 공용 바이트 읽기, N-Triples와 N-Quads, IRI 해석, N-Quads 출력을 포함한다.
- `resolve`부터 `turtleDocument`까지: `Leanonia/Turtle.lean`. Turtle과 TriG의 문법이다.
- `hrdf`부터 `records`까지: `Leanonia/Import.lean`. 형식 판별, 파일 읽기, 데이터셋으로의 변환, 진단을 포함한다.
- `Util.thousands`부터 `Report.json`까지: `Leanonia/Report.lean`의 M3 변경. 스케치는 M2의 `Report`를 확장한 `Leanonia.M3.Report`로 작성하였다. 저장소에서는 두 필드를 `Report`에 추가하고 함수는 M2의 정의를 대체한다. 스케치의 `Util.count`는 저장소에서 `Util.plural`의 새 본문이 된다.
- `usage`부터 `cli`까지: `Leanonia/Cli.lean`의 M3 변경. `M3.cli`는 저장소에서 `cli`를 대체한다.
- `namespace Usage`: 사용 예

모듈의 가져오기 순서는 `Rdf`, `Turtle`, `Import`, `Report`, `Cli`이다. `Util.hex4`는 `Report.lean`에서 `Value.lean`으로 이동한다. `Rdf.lean`(N-Quads의 확장 문자)과 `Import.lean`(파일 IRI)이 `Report.lean`을 가져오지 않기 위해서이다.

## 2. arena 결과

후보 두 개를 서로 다른 설정으로 작성하였다(후보 1은 opus xhigh, 후보 2는 상위 모델 상속). 교차 심사(opus xhigh)는 6개 기준의 합계를 23:22로 평가하고 후보 1을 기준으로 추천하였다. 두 스케치는 직접 컴파일하여 오류, 경고, `sorry`가 없음을 확인하였다.

| 기준 | 후보 1 | 후보 2 |
|---|---|---|
| 구문의 충실도 | 3 | 4 |
| 변환의 충실도 | 4 | 3 |
| 보고와 명령 | 4 | 4 |
| 실행 경로(U7) | 4 | 5 |
| 공개 범위와 사용성 | 4 | 3 |
| M1·M2 타입과 이후 마일스톤의 적합성 | 4 | 3 |

후보 1을 기준으로 선택한 이유는 세 가지다. 첫째, 알려진 속성의 값을 모두 `Stmt.raw`로 변환하여 M2의 해석 경로(사실 또는 misfit)를 그대로 사용한다. 따라서 리터럴 형식의 위반(SC5-10)과 단위의 위반(SC5-8)이 새 코드 없이 `range(p)`와 `unit(p)`로 보고된다. 둘째, 도서관과 카페인 자료를 가져온 기록이 Lean 예제의 기록과 같음을 보였다. 셋째, 후보 1의 결함은 구문 함수 두 개(지역 이름과 수)에 한정되었고, 후보 2의 결함은 고정된 의미를 변경하는 정책(`Range.decode`의 변경, `@base` 필수)이었다.

### 2.1 이식과 수정

| 항목 | 출처 | 내용 |
|---|---|---|
| 지역 이름 | 후보 2 | W3C Turtle 문법의 이름 문자표(`PN_CHARS_BASE`, `PN_CHARS_U`, `PN_CHARS`), `%` 부호화, `\` 확장 문자를 따른다. 이름 문자는 UTF-8을 복호화한 코드 포인트로 판정한다. 기준은 `ex:b\,ex:c`를 두 항으로 분할하고 `\~`와 `\/`를 거부하였다 |
| 수 | 후보 2 | `INTEGER`, `DECIMAL`, `DOUBLE` 문법을 따른다. `1.e5`는 double이고, `ex:p 7.`의 마침표는 문장의 끝이다. 어휘 형식은 작성된 그대로 유지한다 |
| N-Triples와 N-Quads | 후보 2 | 절대 IRI만 허용하고 한 줄에 문장 하나를 둔다. 접두어 이름, `a`, 수와 논리값의 축약, 세 따옴표 문자열은 거부한다. 두 문서 읽기는 항 읽기 함수를 공유한다 |
| 지시문 | 후보 2 | `@prefix`와 `@base`는 대소문자를 구분하고 마침표가 필요하다. `PREFIX`, `BASE`, `GRAPH`는 대소문자를 구분하지 않고 마침표가 없다 |
| 오류 문구 | 후보 2 | 기대한 구문과 발견한 구문을 함께 출력한다(`expected '.' at the end of the triples, found ex:d`) |
| 손상된 파일 | 후보 2 | 모든 입력 파일을 읽고, 손상된 파일마다 첫 구문 오류를 보고한다 |
| IRI 해석 예시 | 후보 2 | RFC 3986 5.4절의 예시 10개를 `#guard`로 둔다 |
| 수량 노드의 타입 | 후보 2 | 값 노드의 `a qudt:QuantityValue`는 값 노드와 함께 처리하며 알 수 없는 어휘가 아니다 |
| 알 수 없는 그래프 | 후보 2 | 그래프마다 진단 하나를 생성하고 쿼드 수를 포함한다. 기준은 쿼드마다 진단을 생성하였다 |
| 엄격 모드의 행 | 후보 2 | (맥락, 개체, 위치, IRI)마다 위반 한 행이다. 기준은 사용마다 행을 생성하였다 |
| 보고서 생성 경로 | 합성 | M2의 `Report.of`에 `Report.addImport`를 적용한다. 기준의 `Report.ofImport`는 M2의 행 생성을 반복하는 두 번째 경로였다(설계 위험 신호 "한 작업에 두 방법") |
| 이름 읽기의 속도 | 합성 | 일반 이름 문자의 구간을 한 번에 탐색한다(`localRunEnd`). Turtle 480,000 트리플의 읽기 시간이 408~425 ms에서 225~238 ms로 감소하였다 |
| 기준의 결함 | 합성 | 파일 IRI의 공백과 제어 문자를 백분율 부호화하고 Unix 경로에 `file://`를 사용한다. IRI 해석은 경로에서만 점 구간을 제거한다 |

### 2.2 기각한 대안

- 후보 2의 `Range.decodeRaw`(decimal 범위가 raw double을 정확한 십진수로 해석한다). M1 설계 4.1절의 "`decimal` 범위는 `Literal.decimal`만 받는다"와 맞지 않고, M8에서 SHACL의 `sh:datatype xsd:decimal`과 판정이 달라진다(AC-08).
- 후보 2의 "`@base` 없는 상대 IRI는 구문 오류". RFC 3986 5.1.3절은 문서를 가져온 위치를 기본 기준 IRI로 정한다. 따라서 기본 기준은 파일의 IRI이다.
- 후보 2의 "사건은 `a hrdf:Event`가 필요하다". `hrdf-core.ttl`은 사건 속성의 정의역을 `hrdf:Event`로 선언하므로, 사건 속성을 가진 노드는 사건이다.
- OBI 방식의 단위 읽기(수치와 `obo:IAO_0000039` 단위를 별도의 진술로 기록). 두 후보 모두 기각하였다. F20은 단위를 값 노드로 정하며, 두 번째 단위 표기는 같은 내용을 두 가지로 표현한다(6절).
- 문자열과 `Char` 반복자로 읽기(후보 2의 방식). 교차 심사의 측정에서 속도는 같았으나 구문 코드가 약 900행으로 후보 1(약 600행)보다 길었다. 바이트 배열은 위치마다 상수 시간에 접근하고 항마다 문자열을 한 번 생성한다.
- 파일을 `app.data`와 결합하기. `check line3.trig`는 그 파일만 보고해야 한다(SC2). 예제의 Lean 데이터가 섞이면 사용자가 볼 수 없는 방식으로 개수와 위반이 달라진다.
- 쿼드를 `Dataset`으로 직접 변환하기. `Records`를 거치면 M2의 해석 경로를 재사용하고, 가져온 결과를 Lean 예제의 `Records`와 비교할 수 있다. 비용은 중간 목록 하나이다(16만 쿼드에서 `Records.build` 14 ms).
- 엄격 모드를 `App`이나 `Ontology`의 필드로 두기. 같은 자료를 실행마다 다르게 판정하는 설정이므로 명령줄 플래그로 둔다.

## 3. RDF 항과 구문 (`Leanonia/Rdf.lean`, `Leanonia/Turtle.lean`)

### 3.1 항

`Node`는 IRI 또는 빈 노드이다. `Term`은 노드, 자료형이 있는 리터럴(어휘 형식과 자료형 IRI), 언어 태그가 있는 리터럴이다. 자료형이 없는 문자열은 `xsd:string` 리터럴이다. `Quad`는 주어, 술어(IRI), 목적어, 그래프(`Option Node`, `none`은 기본 그래프)를 가진다. 리터럴은 작성된 어휘 형식을 유지하며, 자료형의 해석은 변환 단계(4.5절)가 수행한다.

빈 노드의 범위는 파일이다. 입력 파일의 순서 번호를 이름 앞에 추가하므로, 첫 파일의 `_:b`는 `_:f1.b`이고 생성된 빈 노드는 `_:f1-0`이다. 두 파일의 같은 빈 노드 이름은 서로 다른 노드이며, 이름을 변경하는 별도의 단계가 필요하지 않다. 빈 노드가 개체가 되면 IRI는 `_:` 뒤에 이 이름을 연결한 문자열이다.

### 3.2 읽기

네 형식은 파일의 `ByteArray`에 대한 읽기 상태 하나(`Reader`)와 `EStateM SyntaxError Reader`를 사용한다. 공용 부분은 공백과 주석, IRI(`\u` 확장 문자 포함), 빈 노드 이름, 문자열(짧은 형식, 세 따옴표 형식, 모든 확장 문자), 언어 태그이다. N-Triples와 N-Quads는 엄격한 문서 읽기(`ntDocument`)를, Turtle과 TriG는 문법 읽기(`turtleDocument`)를 사용한다.

Turtle은 접두어와 기준 IRI, `a`, 술어 목록과 목적어 목록, 빈 노드 속성 목록, 컬렉션, 수와 논리값의 축약, 언어 태그, 자료형을 읽는다. TriG는 그래프 블록(`ex:g { }`, `GRAPH ex:g { }`)과 기본 그래프 블록(`{ }`)을 추가로 읽으며, 그래프 이름은 IRI, 빈 노드 이름, `[]`이다. UTF-8의 바이트 순서 표시는 생략한다. RDF 1.2 구문(`<<`, `VERSION`, 방향이 있는 언어 태그)은 구문 오류이다.

### 3.3 IRI 해석

기본 기준 IRI는 파일의 IRI이다(`fileIri`, RFC 3986 5.1.3절). Windows 경로 `C:/data/line3.ttl`은 `file:///C:/data/line3.ttl`이며, 공백과 제어 문자는 백분율 부호화한다. `@base`와 `BASE`는 기준 IRI를 변경한다. 상대 IRI는 RFC 3986 5.2절로 해석하고, 점 구간(`.`, `..`)은 경로에서만 제거한다. `@base` 없이 상대 IRI를 사용한 파일은 실행한 컴퓨터의 경로에 따라 IRI가 달라진다. 따라서 AC-03 사례는 상대 IRI를 사용할 때 `@base`를 선언한다.

### 3.4 구문 오류

구문 오류는 `<파일>:<줄>:<열>: syntax error: <내용>` 형식으로 표준 오류에 출력한다. 줄과 열은 오류를 보고할 때만 계산하며, 열은 코드 포인트 단위이다. 끝나지 않은 문자열은 시작 따옴표의 위치를 보고한다. 형식에 맞지 않는 구문은 필요한 형식을 명시한다(`GRAPH needs a .trig file`).

모든 입력 파일을 읽은 뒤 손상된 파일마다 첫 오류를 출력하고 종료 코드 2로 끝난다. 이때 위반 목록은 출력하지 않으며, 일부만 읽은 결과로 검사하지 않는다(SC5-9).

```text
$ lake exe plant check broken.ttl line3.ttl broken.nt
broken.ttl:6:1: syntax error: expected '.' at the end of the triples, found ex:press_2
broken.nt:3:91: syntax error: <Equipment> is relative; N-Triples and N-Quads need absolute IRIs
(exit code 2)
```

### 3.5 N-Quads 출력

`quads <file>...`은 읽은 쿼드에서 중복을 제거하고 N-Quads로 출력한다. 스키마를 적용하기 전의 결과이며, AC-03은 이 출력을 rdflib의 쿼드와 비교한다. IRI와 문자열의 특수 문자는 N-Quads 문법의 확장 문자로 출력한다.

## 4. 데이터셋으로의 변환 (`Leanonia/Import.lean`)

### 4.1 입력

`Import.read`는 경로 목록을 받아 확장자로 형식을 판별하고(`.nt`, `.nq`, `.ttl`, `.trig`, 대소문자 구분 없음), 모든 파일을 읽어 쿼드 배열 하나(`Input`)를 생성한다. 같은 쿼드는 한 번만 유지한다. 읽을 수 없는 파일, 알 수 없는 확장자, 구문 오류는 `ReadError`이며 파일마다 하나씩 수집한다. `Format`과 `parse`가 `Import.lean`에 있으므로, M4는 JSON-LD와 CSVW를 같은 위치에 추가한다.

### 4.2 맥락

기본 그래프의 쿼드는 기본 맥락으로, 이름이 `O.graphIri a`인 그래프의 쿼드는 관점 맥락 `a`로 변환한다. 그 밖의 이름을 가진 그래프는 그래프마다 진단 하나(`unknownGraph`)를 생성하며 진단은 쿼드 수를 포함한다. 그 그래프의 쿼드는 개체, 표시, 사건, 값 노드의 어느 것에도 사용하지 않는다.

### 4.3 색인과 전역 표시

변환 전에 모든 파일과 그래프의 쿼드를 한 번 탐색한다(`Index`). 이 탐색은 `hrdf:Void` 노드, `hrdf:Unknown` 노드, 값 노드(`qudt:numericValue`와 `qudt:unit`), 목적어로 사용된 노드를 수집한다. 한 파일이나 그래프에서 선언한 표시는 모든 맥락에 적용된다(M1 설계 6절). 따라서 미정 노드를 다른 파일에서 선언하여도 같은 결과를 얻는다.

### 4.4 진술

맥락마다 스키마의 완전한 클래스 목록과 속성 목록으로부터 IRI에서 열거형 값을 찾는 해시 맵을 생성한다. 각 쿼드는 다음과 같이 변환한다.

| 쿼드 | 변환 |
|---|---|
| `s rdf:type C`, C가 이 맥락의 클래스 | `s`의 타입 `C` |
| `s rdf:type hrdf:Void`, `hrdf:Unknown`, `hrdf:Event` | 표시(4.3절, 4.6절) |
| 값 노드의 `rdf:type qudt:QuantityValue` | 값 노드에 포함 |
| `v hrdf:accepts C`, v가 미정 노드 | 미정 자리가 받는 클래스 |
| `s p o`, p가 이 맥락의 속성 | `Stmt.raw p (o의 칸)` |
| 다른 맥락이 선언한 클래스나 속성 | 다른 관점의 어휘(소유 맥락을 기록) |
| 그 밖의 타입과 술어 | 알 수 없는 어휘 |

목적어의 칸은 다음과 같다. `hrdf:Absent`는 없음, 미정 노드는 미정, `hrdf:Unknown` 노드는 알 수 없음, 값 노드는 수량, 리터럴은 4.5절의 대응표, 그 밖의 IRI와 빈 노드는 개체이다. IRI를 가진 `hrdf:Unknown` 노드는 그 IRI를 유지하고, 빈 노드는 IRI 없이 기록하므로 Lean 데이터의 `unknown .p`와 같다.

`append`(M2)가 `Stmt.raw`를 속성의 범위로 해석하고, 해석되지 않는 값은 misfit으로 저장한다. 따라서 `"twelve"^^xsd:integer`는 `range(affectedUnits)`의 위반이 된다(SC5-10). 단위가 `unit:DEG_F`인 온도는 `unit(temperature)`의 위반이 된다(SC5-8). 알려진 타입이나 속성이 하나도 없는 주어는 개체가 아니며 `checked:`의 개수에 포함하지 않는다. 그 주어의 술어는 알 수 없는 어휘로 보고된다.

데이터의 H-RDF 사전 진술(`a hrdf:Relation`, `a hrdf:Slot`, `hrdf:slot`, 미정이 아닌 노드의 `hrdf:accepts`)은 스키마가 선언하지 않은 어휘이므로 알 수 없는 어휘로 보고한다. leanonia의 스키마는 Lean 코드이다(SC3a). H-RDF 이름공간은 사용자의 `hrdf-core.ttl`과 같은 `http://example.org/hrdf-core#`이며 한 곳(`hrdf`)에 정의한다.

### 4.5 자료형 대응표

| RDF 리터럴 | `Literal` |
|---|---|
| `xsd:string`(자료형이 없는 문자열 포함) | `string` |
| 언어 태그가 있는 문자열 | `langString` |
| `xsd:boolean`(`true`, `false`, `1`, `0`) | `boolean` |
| `xsd:integer` | `integer` |
| `xsd:decimal` | `decimal`(소수 자릿수 유지) |
| `xsd:date`, 시간대 없음, 유효한 날짜 | `date` |
| 그 밖의 자료형, 잘못된 어휘 형식, `xsd:double`, 시간대가 있는 날짜 | `raw`(어휘 형식과 자료형) |

값 노드의 `qudt:numericValue`는 `xsd:integer`, `xsd:decimal`, `xsd:double`을 정확한 십진수로 해석한다(D11). 수치나 단위가 잘못된 값 노드는 `rawQuantity`이며 단위는 유지한다. double의 지수는 절댓값 1000까지 읽는다. 큰 지수가 큰 수의 할당으로 이어지지 않도록 하기 위해서이다. 네 자리를 초과하는 연도는 0으로 시작할 수 없다(XSD의 규칙).

`Range.decode`는 변경하지 않는다. M1 설계 4.1절에 따라 `decimal` 범위는 `Literal.decimal`만 받으므로, `"6.5E1"^^xsd:double`은 decimal 범위의 misfit이다. 이 판정은 M8의 SHACL `sh:datatype xsd:decimal`과 같다. M1 설계 6절의 "`raw`로 가져온 값이 올바른 어휘 형식이면 `decode`가 해석한다"는 `Stmt.raw`로 가져온 값을 `append`가 범위로 해석한다는 뜻으로 해석하였다.

### 4.6 사건

사건 속성은 `hrdf:fills`, `hrdf:with`, `hrdf:begins`, `hrdf:ends`, `hrdf:status`이다. 사건 속성을 가진 노드는 사건이다(`hrdf-core.ttl`의 정의역). 사건은 M1의 `Records.events`와 같이 맥락에 속하지 않으므로 모든 그래프에서 읽는다.

사건 하나는 `hrdf:fills` 하나와 `hrdf:with` 하나를 함께 가지거나 둘 다 가지지 않는다. 둘 이상이면 채울 자리와 값의 짝을 정할 수 없으므로 `import` 위반이다. `hrdf:fills`, `hrdf:begins`, `hrdf:ends`의 목적어가 리터럴인 경우와, `hrdf:status`가 `hrdf:Committed`나 `hrdf:Aborted`가 아닌 경우도 `import` 위반이다.

### 4.7 진단

`Diagnostic`은 맥락(`Option`, 사건과 알 수 없는 그래프는 `none`), 개체 IRI, `Issue`를 가진다. `Issue`는 네 가지이다.

| `Issue` | 의미 | 보고 |
|---|---|---|
| `unknown position iri` | 스키마가 선언하지 않은 타입 또는 술어 | 알 수 없는 어휘 절 |
| `foreign position iri owner` | 다른 맥락이 선언한 타입 또는 술어 | 알 수 없는 어휘 절(`declared in <맥락>`) |
| `unknownGraph graph quads` | `graphIri`에 없는 그래프 | 알 수 없는 어휘 절(위치 `graph`) |
| `malformed message` | H-RDF 구조의 오류 | `import` 위반 |

`foreign`은 소유 맥락을 타입이 있는 값으로 유지한다. 따라서 M6에서 SC5-5의 위반으로 변환할 수 있으며, M1 설계 6절의 결정(다른 관점의 어휘는 `Dataset`에 저장하지 않고 진단으로 반환)과 일치한다.

### 4.8 계산량

읽기는 바이트 수에 비례하며 접두어는 해시 맵으로 찾는다. 중복 제거, 색인, 그래프 분할, 진술 변환, 사건 변환은 쿼드 수에 비례하며 해시 맵을 사용한다. 쿼드마다 목록을 선형 탐색하는 단계는 없다. 입력은 모두 메모리에 유지한다(파일의 바이트와 쿼드 배열).

## 5. 보고서와 명령 (`Leanonia/Report.lean`, `Leanonia/Cli.lean`)

### 5.1 표

파일을 검사하면 M2의 보고 앞에 `read:` 줄을, 뒤에 알 수 없는 어휘 절을 출력한다.

```text
$ lake exe plant check line3.trig
read: 31 quads, 3 contexts (default, quality, safety), 1 unknown graph
checked: 3 entities in 4 contexts (default, maintenance, quality, safety)
violations: 5
  context  entity         rule                        detail
  default  ex:anomaly_80  range(temperature)          value "eighty" DEG_C fails range quantity
  quality  ex:anomaly_85  range(affectedUnits)        value "twelve"^^integer fails range integer
  quality  ex:anomaly_85  affected-units-nonnegative  value "twelve"^^integer fails >= 0
  safety   ex:anomaly_80  severity-scale              value "extreme" fails in ("low", "medium", "high")
  -        ex:ev_9        import                      an event fills one slot with one value; found 2 hrdf:fills and 1 hrdf:with
pending: 0
unknown vocabulary: 4
  context  iri                                     used as                         uses  first entity
  default  http://example.org/hrdf-core#accepts    predicate                       1     ex:press_1
  default  http://example.org/hrdf-core#Slot       type                            1     plant:temperature
  quality  plant:label                             predicate, declared in default  1     ex:anomaly_85
  -        http://example.org/plant/graph/finance  graph                           2     ex:anomaly_85
(exit code 1)
```

- `read:` 줄은 중복을 제거한 쿼드 수, 쿼드가 있는 맥락, 알 수 없는 그래프의 수(있을 때)를 출력한다.
- 알 수 없는 어휘 절은 (맥락, IRI, 위치)마다 한 행이며 사용 횟수와 첫 개체를 출력한다. 알 수 없는 그래프의 사용 횟수는 쿼드 수이다.
- `read:`, `checked:`, 절의 개수, 사용 횟수는 천 단위 구분 기호를 사용한다(SC2 초안의 `read: 40,212 quads`). JSON의 수는 구분 기호가 없다.
- 가져오기 행(`import`, `vocabulary`)은 같은 개체의 스키마 규칙보다 앞에, 맥락 `-`의 행은 모든 맥락 뒤에 정렬한다.

### 5.2 JSON

`--json`은 `read`를 첫 키로, `unknown`을 마지막 키로 추가하며 M2의 키 순서는 유지한다. 다음은 `line3.ttl`의 출력이다.

```json
{
  "read": {"quads": 11, "contexts": ["default"], "unknownGraphs": 0},
  "contexts": ["default", "maintenance", "quality", "safety"],
  "entities": 2,
  "violations": [
    {"context": "default", "entity": "http://example.org/plant/data#anomaly_90", "rule": "unit(temperature)", "detail": "value 92.5 DEG_F fails unit in (DEG_C)"}
  ],
  "pending": [
    {"context": "default", "entity": "http://example.org/plant/data#anomaly_90", "void": "http://example.org/plant/data#reading_90", "property": "http://example.org/plant#vibration"}
  ],
  "unknown": [
    {"context": "default", "iri": "http://example.org/plant#operator", "usedAs": "predicate", "uses": 1, "entity": "http://example.org/plant/data#anomaly_90"}
  ]
}
```

### 5.3 엄격 모드

`--strict-vocabulary`를 주면 알 수 없는 어휘를 위반으로 보고한다(SC5-1의 설정). (맥락, 개체, 위치, IRI)마다 `vocabulary` 위반 한 행이며, 알 수 없는 그래프는 한 행이다. 알 수 없는 그래프의 행은 개체 열에 그래프 IRI를, 내용에 `unknown graph, 2 quads not checked`를 출력한다. 이 모드에서는 알 수 없는 어휘 절을 출력하지 않으며 JSON은 `"unknown": []`이다. Lean 데이터에는 알 수 없는 어휘가 없으므로, 파일 없이 이 플래그를 주면 사용법 오류이다.

### 5.4 명령과 종료 코드

```text
usage: <exe> vocab | <exe> check [<file>...] [--json] [--strict-vocabulary] | <exe> quads <file>...
```

- `check`에 파일을 주면 파일이 예제의 Lean 데이터(`app.data`)를 대체한다. 파일이 없으면 M2와 같이 Lean 데이터를 검사한다.
- 종료 코드 0은 위반이 없음을 의미한다(미정과 알 수 없는 어휘는 허용). 1은 위반이 있음을 의미한다. 2는 인자 오류, 읽을 수 없는 파일, 알 수 없는 확장자, 구문 오류, 온톨로지의 문제이다.
- 같은 플래그의 반복, 알 수 없는 플래그, 플래그를 준 `quads`는 사용법 오류(종료 코드 2)이다.

### 5.5 M2 출력과의 관계

`Report`에 기본값이 있는 필드 두 개(`read`, `unknown`)를 추가한다. Lean 데이터를 검사하면 두 필드가 `none`이므로 M2와 같은 표와 JSON을 출력한다. 스케치의 `#guard` 두 개가 제조 설비 예제에서 바이트 단위로 이를 확인한다. M2의 시험 가운데 `LeanoniaTest/Cli.lean`의 사용법 문자열만 변경되며, 기대 종료 코드는 모두 유지된다. 천 단위 구분 기호는 1,000 이상의 개수에서만 출력을 변경하며 M2의 시험에는 해당하는 값이 없다.

## 6. 카페인 예제의 RDF 자료

명세 316행은 lean_hybrid의 카페인 자료를 `examples/` 아래로 복사하여 사용하도록 정하고, F20은 지식 그래프가 수치와 단위를 값 노드에 기록하도록 정한다. 원자료 `caffeine_kg.ttl`은 OBI 방식(측정 자료의 `obo:IAO_0000004` 수치와 `obo:IAO_0000039` 단위)을 사용하며 측정값 72개가 모두 이 방식이다. 원자료를 변환하지 않고 가져오면 후보 2의 측정에서 위반 149개가 보고되었다.

따라서 개발 도구 `tools/caffeine_data.py`(rdflib)가 원자료를 F20 형식으로 한 번 변환하여 `examples/caffeine/`에 기록한다. 도구는 lean_hybrid의 선정 규칙(정상 자료 객체 42개)을 적용하고, 수치와 단위의 쌍을 `qudt:numericValue`와 `qudt:unit`을 가진 값 노드로 변환한다. 원자료의 다른 진술은 유지한다. 따라서 스키마가 선언하지 않은 술어 9개(`cfo:sourceLocation`, `rdfs:comment`, `cfo:dilutionFactor`, 분석 칼럼의 속성 6개)는 알 수 없는 어휘로 보고된다. 잘못된 자료의 사례(`invalid_example.ttl`)도 같은 방식으로 변환한다. 이 결정은 사용자의 확인이 필요하므로 `evals/QUESTIONS.md`의 Q2에 기록하였다.

스케치에서 변환한 자료를 가져온 기록은 Lean 예제의 기록과 같다. 카페인 자료는 236 쿼드에서 기록 162행, 잘못된 카페인 자료는 24 쿼드에서 20행, 도서관 자료는 41 쿼드에서 33행이 모두 일치하였다.

## 7. rdflib 대조

합성한 구문 읽기를 원시 코드로 빌드하고, 각 파일의 결과를 rdflib 7.6.0(`NORMALIZE_LITERALS = False`, 같은 기준 IRI)과 비교하였다. 명명 그래프를 술어에 포함하여 그래프 하나로 변환하고 동형 여부로 판정하였다.

| 파일 묶음 | 일치 | 둘 다 거부 | 불일치 |
|---|---|---|---|
| 합성 시료 11개 | 8 | 2 | 1 |
| 후보 1 시료 10개 | 8 | 1 | 1 |
| 후보 2 시료와 RDF 1.2 시료 12개 | 7 | 3 | 2 |
| 실제 파일 15개(1,665 쿼드) | 15 | 0 | 0 |

불일치는 모두 rdflib이 W3C 문법이나 RFC 3986과 다르게 처리하는 경우이다. rdflib은 `+3`, `.5`, `-0`, `+.5`, `007`의 어휘 형식을 변경하여 출력하고, `<?q=1>`을 RFC 3986 5.2.2절과 다르게 해석하며, 문법이 허용하는 지역 이름의 `\.`를 거부한다. 따라서 AC-03 사례는 이 형식을 사용하지 않는다.

## 8. 성능

원시 빌드에서 읽기 시간을 3회 측정하였다(ms).

| 파일 | 쿼드 | 후보 1 | 합성 |
|---|---|---|---|
| N-Triples 12.4 MB | 120,000 | 109~118 | 100~114 |
| N-Triples 49.8 MB | 480,000 | 434~438 | 414~422 |
| Turtle 3.4 MB | 120,000 | 99~109 | 59~77 |
| Turtle 13.5 MB | 480,000 | 408~425 | 225~238 |
| TriG 4.5 MB | 160,660 | 137~143 | 83~92 |

쿼드가 4배일 때 시간도 약 4배이므로 읽기는 선형이다. 같은 120,000 트리플을 rdflib은 1,247 ms(N-Triples)와 1,781 ms(Turtle)에 읽었다(후보 1의 측정). TriG 160,660 쿼드(개체 17,908개)의 전체 경로는 읽기 104 ms, 변환 69 ms, `Records.build` 14 ms, 검사 84 ms, 보고 11 ms였다(1회).

사건이 많으면 M1의 view가 검사 시간을 약 이차로 증가시킨다. 후보 2는 172,002 쿼드에서 사건 800개일 때 검사 4,826 ms, 사건이 없을 때 88 ms를 측정하였고, 교차 심사는 사건 200개에서 229 ms, 400개에서 1,033 ms로 재현하였다. 이 문제는 M2 설계 10절의 빠른 view(M5)에서 해결한다. M5가 사건의 해석을 변경하므로 view를 두 번 작성하지 않기 위해서이다. Q1(깨끗한 빌드 시간)에는 영향이 없다.

## 9. 하네스(M3-1)의 형식

- AC-03. `evals/cases/import/<형식>/`에 형식마다 사례 2개 이상을 둔다. N-Triples는 리터럴과 확장 문자, 유니코드와 주석을, N-Quads는 기본 그래프와 명명 그래프를 다룬다. Turtle과 TriG는 문법 기능 사례 하나와 H-RDF 사례(한글 IRI, 건네기 장면) 하나를 둔다.
- 기대 쿼드 `evals/expected/import/<형식>/<사례>.nq`는 `tools/rdf_expected.py`가 rdflib(`NORMALIZE_LITERALS = False`)으로 한 번 생성하며 leanonia의 출력을 복사하지 않는다. `evals/run.py`는 `lake exe plant quads <사례>`를 실행한다. 빈 노드가 없는 사례는 표준 라이브러리로 집합을 비교하고, 빈 노드가 있는 사례는 `tools/.venv`의 `tools/rdf_compare.py`(그래프 동형)를 호출한다.
- JSON-LD와 CSVW 사례는 M4에서 추가하므로 AC-03은 M4까지 실패로 보고되며, 하네스는 형식별 결과를 출력한다.
- G4. `tools/tests`의 pytest가 비교 도구를 시험한다. 빈 노드 이름만 다른 그래프는 일치이고, 리터럴(`"85.0"`과 `"85.00"`)이나 그래프 이름이 다르면 불일치이다.
- AC-04. `evals/cases/report/`에 제조 설비 스키마의 사례 세 개(위반 있음, 미정만 있음, 둘 다 없음)를 둔다. `lake exe plant check <사례>`와 `--json`으로 실행하여 종료 코드, 표의 절 머리, JSON의 (맥락, 개체, 규칙)과 미정 목록을 기대 결과와 비교한다. 기대 결과는 사례의 설계로 작성한다.
- AC-10. `evals/cases/edge/`에 사례 01, 08, 09, 10을 둔다. 01은 알 수 없는 술어와 알 수 없는 그래프이며 종료 코드 0이고, `--strict-vocabulary`를 주면 종료 코드 1이다. 08은 온도의 `unit:DEG_F`(종료 코드 1), 09는 마침표 누락(종료 코드 2, 표준 오류의 `파일:줄`, 표준 출력에 `violations:` 없음), 10은 `"twelve"^^xsd:integer`(종료 코드 1)이다. 사례 02~07은 이후 마일스톤에서 추가하므로 AC-10은 그때까지 실패로 보고된다.

## 10. 작업 분할

| 작업 | 범위 | 끝 기준 |
|---|---|---|
| M3-1 | `tools/`의 대조 도구와 pytest, AC-03 사례(RDF 네 형식)와 기대 쿼드, AC-04 사례, AC-10 사례 01·08·09·10, `evals/run.py` | G4 통과, 하네스가 구현 전 실패를 보고 |
| M3-2 | `Rdf.lean`, `Import.lean`의 읽기 부분(`Format`부터 `read`까지, N-Triples와 N-Quads), `quads` 명령 | AC-03의 nt·nq 사례 |
| M3-3 | `Turtle.lean`, `Format`의 Turtle과 TriG | AC-03의 ttl·trig 사례 |
| M3-4 | `Import.lean`의 변환 부분(`hrdf`부터 `records`까지), 예제의 RDF 자료(제조 설비 `line3.trig`, 도서관, 카페인과 변환 도구) | `LeanoniaTest/Import.lean`(가져온 기록과 Lean 예제의 기록 비교, 진단) |
| M3-5 | `Report.addImport`의 `read:` 줄과 가져오기 행, `check <file>...` 명령, 구문 오류의 종료 코드 2 | AC-04 |
| M3-6 | 알 수 없는 어휘 절, `--strict-vocabulary` | AC-10 사례 01·08·09·10 |

작업은 순서대로 진행한다. M3-2의 구문 계층이 M3-3과 M3-4의 전제이고, M3-4의 진단이 M3-5와 M3-6의 전제이다. `Import.lean`은 M3-2와 M3-4가, `Report.lean`과 `Cli.lean`은 M3-2, M3-5, M3-6이 순서대로 수정한다.

## 11. 이후 마일스톤에 미룬 결정

- M4. JSON-LD와 CSVW는 `Format`과 `parse`(`Import.lean`)에 추가하고 같은 `Quad` 배열을 생성한다. 이후의 변환과 진단은 변경하지 않는다.
- M5. 빠른 view(8절의 이차 증가)를 작성한다. RDF 사건 하나는 미정 하나를 채우므로, 여러 자리를 채우는 Lean 사건은 RDF에서 사건 여러 개로 표현한다.
- M6. `Issue.foreign`을 SC5-5의 위반으로 변환한다. M3에서는 알 수 없는 어휘 절에 `declared in <맥락>`으로 출력한다.
- M8. `qudt:numericValue`가 integer, decimal, double을 받으므로 SHACL 내보내기도 세 자료형을 허용해야 한다. 시간대가 있는 날짜는 leanonia에서 misfit이지만 pySHACL은 `xsd:date`로 받는다. 비정규 어휘 형식(`"007"^^xsd:integer`, `"1"^^xsd:boolean`)은 leanonia가 값으로 비교하고 SHACL의 `sh:in`은 항으로 비교한다. M2 설계 10절의 "가져오기가 리터럴의 어휘 형식을 보존한다"는 전제는 decimal의 소수 자릿수에만 성립한다. AC-08 사례에서 이 차이를 확인하고 정리의 가정이나 내보내기의 형태로 처리한다.
- M10. README에 제한을 기록한다. 시간대가 있는 날짜는 해석하지 않고, RDF 1.2 구문은 읽지 않으며, `@base` 없는 상대 IRI는 파일의 위치로 해석한다. H-RDF 이름공간은 `http://example.org/hrdf-core#`이다.
