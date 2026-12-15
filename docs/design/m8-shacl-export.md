# M8 SHACL 내보내기와 일치 정리 설계

## 1. 범위

M8은 스키마의 규칙을 맥락마다 SHACL Core shape로 내보내고, 내보낸 shape의 판정이 검사기의 판정과 같음을 증명한다. 구성은 다음과 같다.

- shape 데이터와 내보내기. 규칙 하나가 named shape 하나가 된다. shape는 Lean 값(`Shape`, `NamedShape`)으로 만들고, 같은 값을 Turtle로 출력하고 모형으로 해석한다.
- 데이터 그래프. 맥락의 현재 상태(view)를 RDF로 렌더링한다(`render`). pySHACL과 일치 정리는 모두 이 그래프를 사용한다(Q4의 선택지 1).
- 모형과 정리. SHACL Core의 Lean 모형(`Conforms`, `Violates`)으로 판정한 위반이 `check`의 규칙 위반과 같음을 증명한다(AC-09의 4부). 정리의 가정은 `shacl` 명령이 파일을 작성하기 전에 수행하는 검사와 같다.
- 거부. SHACL Core로 검사기의 의미를 표현할 수 없는 규칙은 `shacl` 명령만 거부한다(`Shacl.problems`, Q5의 선택지 1). `oneOf`에 수량을 나열한 규칙은 M1의 계획대로 `Schema.problems`가 거부한다.
- 명령과 도구. 새 명령 `shacl <dir> [--view ...]`가 맥락마다 `<맥락>.shapes.ttl`과 `<맥락>.view.nt`를 작성한다. 대조 도구 `tools/shacl_compare.py`가 pySHACL의 행을 leanonia의 행, 기대 행과 비교한다.
- 하네스. AC-08의 사례(`evals/cases/shacl/`), `ac-08`, `AC09_PARTS`의 4부, 고정 문장과 의미 예시를 추가한다.

명세의 근거는 F2-8, F17, F18, F20, SC2, SC5의 8항과 10항, T10, D1, D9, D11, U7, T9, F15, W5, F2-10이다. 수용 기준은 AC-08, AC-09의 4부, 관문 G3과 G4이다. D1의 핵심 타입은 변경하지 않는다. 이 설계가 제기한 질문은 `evals/QUESTIONS.md`의 Q4와 Q5이며, 두 질문 모두 선택지 1로 진행한다.

코드 스케치는 `m8-sketch.lean`(2,851행)이다. M7 종료 시점의 저장소(커밋 `8818024`, 라이브러리는 `171388e`와 같음)에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m8-sketch.lean`으로 확인한다. 컴파일은 약 10 s이다. 스케치에는 `sorry`, `admit`, `native_decide`, 경고, 주석이 없다. 출력은 `#print axioms` 10줄뿐이며 모두 propext, Classical.choice, Quot.sound 이내이다. 사용 예의 출력은 `#guard`와, 결과가 다르면 오류를 발생시키는 `#eval`로 고정하였다. 사용 예의 입력 파일과 제안하는 하네스 사례, 도구, 입력 파일 차이의 표본은 `m8-samples/`에 있다. 스케치는 저장소 루트 기준의 경로로 이 파일을 읽는다.

스케치의 `M8` 이름공간은 저장소의 정의를 대체하는 정의를 포함한다. `M8.quantityLists`와 `M8.Schema.problems`는 S4의 검사이며, 저장소에서는 `Schema.problems`에 이 검사를 추가한다(M8-2). 저장소의 `Schema.problems`에는 아직 이 검사가 없으므로 스케치는 대체 함수를 사용한다. `M8.usage`와 `M8.cli`는 `shacl` 명령을 추가한 사용법과 명령 분기이다. 스케치의 새 정의는 M7이 추가한 이름(`Graph.Entity`, `Matches`, `Derives`, `Closed`, `Classified`, `Classification`, `Util.contextList`, `ReadLine`, `MemberRow`, `ClassifyReport`, `classifyCommand`)을 다시 정의하지 않는다(S12). `HasNode`는 M7의 `Graph.Entity`를 그대로 사용한다. 선언과 모듈의 대응은 다음과 같다(괄호 안은 작업).

- 9~33행 `ValueTest.listed`, `Test.listed`, `Condition.listed`, `Rule.listed`, `Value.isQuantity`: `Leanonia/Schema.lean`(M8-2).
- 35~44행 `M8.quantityLists`, `M8.Schema.problems`: `Leanonia/Schema.lean`의 `Schema.problems`에 `quantityLists`의 행을 추가한다(M8-2).
- 46~124행 `Node`, `Term`, `Triple`, `DataGraph`, IRI 상수, `Datatype`, `Op`, `Bound`, `PropertyPath`, `Shape`, `TargetDecl`, `NamedShape`: 새 모듈 `Leanonia/Shacl.lean`(M8-2).
- 125~210행 모형(`PathValue`, `SubClass`, `InstanceOf`, `AtLeast`, `AtMost`, `Datatype.accepts`, `literalNumber?`, `Op.holds`, `Conforms`, `Focus`, `Violates`, `Violation`): 새 모듈 `Leanonia/ShaclAgree.lean`(M8-3).
- 212~369행 shape 도우미, 내보내기(`exportRule`, `exportSchema`), 경로 검사, `Shacl.problems`: `Leanonia/Shacl.lean`(M8-2).
- 370~376행 `SchemaOk`, 439~445행 `HasNode`, `DataOk`: `Leanonia/ShaclAgree.lean`(M8-3).
- 378~437행 `Blank`, `object`, `twin`, `describe`, `cellRows`, `render`: `Leanonia/Shacl.lean`(M8-2).
- 448~625행 Turtle과 N-Triples 작성기, 626~666행 `dataProblems`, `fileSafe`, `exportProblems`: `Leanonia/Shacl.lean`(M8-2).
- 668~712행 `ShaclArgs`, `shaclCommand`, 2399~2457행 `M8.usage`, `M8.cli`: `Leanonia/Cli.lean`(M8-2). 두 함수는 `CheckArgs.parse`와 `loadData`를 사용하므로 `Cli.lean`에 둔다. `cli`의 `quantityLists` 행은 `Schema.problems`가 포함하므로 이동하지 않는다.
- 714~2394행 증명(`mem_render`부터 `shacl_agreement_schema`까지): `Leanonia/ShaclAgree.lean`(M8-3). 이 모듈은 `Leanonia.Shacl`과 `Leanonia.CheckSound`를 가져온다.
- 2460~2591행 `Statements`: `evals/Statements.lean`(M8-4).
- 2593~2671행 `Usage`의 실행 가능한 평가기와 2673~2839행의 사용 예: 스케치에만 둔다. 2684~2712행과 2751~2769행의 거부 스키마와 `twin`의 `#guard`는 `LeanoniaTest/Cli.lean`으로 이동한다(M8-2). 이 파일은 `Library`만 가져오므로 Plant 기반의 두 스키마는 Library의 어휘로 다시 작성한다.
- 2842~2851행 `#print axioms`.

새 모듈은 두 개다. `Shacl`은 계산과 출력, `ShaclAgree`는 모형과 증명을 담당하며, M2의 `Check`와 `CheckSound`의 구분과 같다. 모형은 내보내기에 필요하지 않으므로 `ShaclAgree`에 둔다. 독자는 증명 없이 내보내기를 확인할 수 있고, 증명 작업(M8-3)을 별도로 수행할 수 있다.

## 2. arena 결과

후보 두 개가 서로 다른 방향을 설계하였다. 후보 1(방향 A, shape를 데이터로)은 shape를 Lean 값으로 만들어 Turtle로 출력하고, 같은 값을 RDF 그래프 위의 SHACL Core 모형으로 해석하였다. 정리는 view와 그 RDF 렌더링의 관계이며, AC-08은 pySHACL에 같은 렌더링을 제공한다. 후보 2(방향 B, 규칙 형태별 번역)는 규칙 형태마다 SHACL 텍스트를 만들고, 모형을 검사기의 그래프(셀) 위에서 해석하였다. 렌더링의 단계는 시험으로 확인하였다.

교차 심사는 6개 기준의 합계를 25:24로 평가하고 후보 1을 기준으로 추천하였다. 주 대화가 심사 결과를 읽기 전에 채점한 합계는 24:24였으며, 기준 2(모형과 정리)에서 후보 1을 추천하였다.

| 기준 | 심사(후보 1) | 심사(후보 2) | 주 대화(후보 1) | 주 대화(후보 2) |
|---|---|---|---|---|
| 1 내보내기의 충실도 | 4 | 4 | 4 | 4 |
| 2 모형과 정리 | 5 | 4 | 5 | 4 |
| 3 경험적 일치 | 5 | 4 | 4 | 5 |
| 4 M1~M7과의 적합성 | 4 | 4 | 4 | 3 |
| 5 공개 범위와 사용성 | 3 | 4 | 3 | 4 |
| 6 출력, 도구, 하네스 | 4 | 4 | 4 | 4 |
| 합계 | 25 | 24 | 24 | 24 |

후보 1을 기준으로 선택한 이유는 네 가지다.

1. 정리가 AC-08이 pySHACL에 제공하는 그래프 자체에 대한 것이다. 검사기와 RDF 모형의 동치는 증명으로, 모형과 pySHACL의 동치는 시험으로 확인한다. 후보 2는 렌더링 단계가 증명 밖에 있었다.
2. 모형이 SHACL Core를 RDF 항 위에서 그대로 해석한다. 값 노드는 서로 다른 RDF 항으로 세고, 하위 클래스는 `rdfs:subClassOf*`, 경로는 SHACL의 속성 경로이다.
3. `sh:datatype` 옆의 `sh:pattern`이 leanonia의 읽기 함수와 어휘 공간을 일치시킨다. 사용자가 입력 파일을 pySHACL로 검사해도 같은 리터럴을 거부한다.
4. 내보내기의 거부가 `Schema.problems` 밖에 있으므로 `check`, `run`, `classify`, M9의 질의가 모든 스키마에서 동작한다.

후보 1의 약점은 국소적이었다. 여러 수치를 가진 수량 노드를 거부하였고, 정리의 가정 두 개(`SchemaOk`, `DataOk`)를 명령의 검사와 연결하는 증명이 없었다. `oneOf`의 수량 검사가 `Schema.problems` 밖에 있었고, 고정 문장에 의미 예시가 없었으며, M8-1이 파일 10개를 초과하였다. 2.1절의 이식과 수정으로 보완하였다.

### 2.1 이식과 수정

| 항목 | 출처 | 내용 | 위치 |
|---|---|---|---|
| S1 쌍둥이 수치 | 후보 2 | 단위 하나와 수로 해석되는 첫 수치를 가진 `rawQuantity`에 같은 값의 두 번째 `qudt:numericValue`를 작성한다. `ambiguousQuantity`, `DataOk.quantities`, 데이터의 거부를 제거한다 | 405~425행, 1006~1027행, 1513~1602행, 1603~1788행, 12절 |
| S2 가정과 명령의 검사 | 종합 | 정리의 가정을 `M8.Schema.problems`, `Shacl.problems`, `dataProblems`가 빈 목록인 것으로 변경한다. `SchemaOk.of_problems`, `DataOk.of_dataProblems`를 증명한다. `dataProblems`는 `Std.HashMap`으로 선형 시간에 검사한다 | 626~657행, 2204~2394행, 11.2절 |
| S3 공허하지 않음 | 후보 2, 심사 | `ShaclLevel` 이름공간에서 두 가정이 성립하는 데이터셋, 위반되는 shape, 위반되지 않는 shape를 보인다 | 2460~2591행, 11.4절 |
| S4 `oneOf`의 수량 | 후보 2, M1 | `oneOf`에 수량을 나열한 규칙을 `Schema.problems`가 거부한다. 경로의 거부와 예약된 이름은 `Shacl.problems`에 유지한다 | 9~44행, 370~376행, 5.4절 |
| S5 `sh:message` | 후보 2 | 규칙의 `message`가 비어 있지 않으면 named shape에 `sh:message`를 작성한다. 모형은 이를 사용하지 않는다 | 118~123행, 313~315행, 571~581행, 9절 |
| S6 이름 | 심사 | `Shacl.Path`와 `Shacl.Target`을 `PropertyPath`와 `TargetDecl`로 변경한다. 셀 목록은 `Check.Index`를 사용한다 | 91~116행, 430~432행, 10절 |
| S7 도구 | 후보 2, 심사 | 대조를 도구 안에서 수행하고 종료 코드 0/1/2와 `--report`를 제공한다. `check --json`의 객체 행을 읽는다 | `m8-samples/tools/`, 14절 |
| S8 AC-08 사례 | 후보 1, 후보 2 | 예제 스키마의 사례 세 개와 형태 전용 스키마 다섯 개, 거부 사례 두 개, 기대 파일 하나를 둔다 | `m8-samples/cases/`, 15절 |
| S9 언어 태그 | 심사 | pySHACL의 언어 태그 비교를 측정하였고 불일치가 확인되었다. `Shacl.problems`가 언어 태그 문자열을 나열한 `oneOf`를 거부한다 | 347~349행, 363~365행, 5.5절 |
| S10 입력 파일의 차이 | 후보 2의 방법 | 입력 파일에 대한 pySHACL과 검사기의 차이를 예측을 먼저 기록한 표본으로 측정한다 | `m8-samples/gaps/`, 19.1절 |
| S11 작업 분할 | 후보 2, 종합 | 위임 다섯 번이며, 각 작업은 파일 10개 이하, 새 모듈 하나 이하, 끝 기준 하나이다 | 18절 |
| S12 스케치의 기준 | 종합 | M7 종료 시점(`8818024`)에서 컴파일하고 M7의 이름을 재사용하지 않는다 | 1절 |
| S13 측정 | 후보 1, 종합 | 후보 1의 측정을 이식 후 다시 수행하고, 약 50,000개 개체에서 컴파일한 `shacl --view`와 pySHACL, `dataProblems`를 측정한다 | 16절 |

### 2.2 기각한 대안

종합 단계에서 기각한 대안은 다음과 같다.

- 후보 2의 모형(검사기의 그래프 위의 모형)과 증명하지 않은 렌더링. 후보 2의 `xsd:double` 조건은 렌더링에서 성립하지 않는다.
- 후보 2의 `urn:leanonia:unread:` 데이터 타입. 읽지 못한 리터럴의 데이터 타입을 변경하면 렌더링에서만 일치하지만, `sh:pattern`은 사용자의 입력 파일에서도 같은 리터럴을 거부한다.
- 경로의 거부를 `Schema.problems`에 두는 방식(후보 2). `check`, `run`, `classify`, M9의 질의가 이러한 스키마에서 동작하지 않는다.
- 후보 2의 `contexts.tsv`. 파일 이름이 맥락 이름이며 `vocab`이 맥락을 출력하므로 시험할 출력 형식만 증가한다.
- 도구의 입력 파일 모드(후보 2의 `--input`). 입력 파일의 차이는 S10에서 설계의 측정으로 기록한다.
- 고정 문장을 M8-1에서 작성하는 방식(후보 1). M8-2가 끝날 때까지 G3가 실패한다.
- 여러 수치를 가진 데이터의 거부(후보 1). S1의 쌍둥이 수치로 대체하였다.
- 후보 1의 실행 가능한 모형 `Usage.eval`을 라이브러리에 두는 방식. 스케치의 사용 예에만 둔다.

후보 1이 검토하고 기각한 대안은 다음과 같다.

- 입력 파일을 그대로 데이터 그래프로 사용하는 방식. 사건이 있는 파일(`library.ttl`)에서 판정이 달라지고, rdflib의 정규화와 여러 수치를 정리의 가정으로 다루어야 한다.
- 렌더링에 `rdfs:subClassOf`를 포함하는 방식. 모형의 `SubClass`가 데이터에 의존하고, 사용자의 데이터에는 이 삼중항이 없으므로 shape만으로 동작하지 않는다.
- 자리마다 새 표시 노드를 만드는 방식. 같은 미상 노드나 같은 수량을 공유하는 두 자리에서 개수가 검사기(값으로 중복 제거)와 달라진다.
- 보조 named shape를 `sh:node`로 참조하는 방식. pySHACL 결과의 출처가 보조 shape가 되는 경우가 있어 규칙과 대응시키는 규칙이 추가로 필요하다.
- 실행 가능한 SHACL 평가 함수를 모형으로 사용하는 방식. `oneOrMore`의 반복 상한과 목록 연산이 정리에 포함되어 명세와의 대응을 검토하기 어렵다.

후보 2가 검토하고 기각한 대안은 다음과 같다.

- 규칙 형태마다 텍스트와 별도의 Lean 항을 두는 방식. 두 표현을 수작업으로 일치시켜야 하며, 증명이 출력되는 텍스트가 아닌 Lean 항에 대한 것이 된다.
- RDF 그래프 위의 모형(방향 A). 후보 2는 RDF 타입과 렌더링의 단사성을 모든 규칙 형태의 증명에 포함해야 하는 비용을 이유로 기각하였다. 종합 단계는 이 비용을 수용하고 방향 A를 선택하였다.
- 입력 파일을 AC-08의 관문으로 사용하는 방식. 도서관 예제가 사건 때문에 일치하지 않고, `sh:in`이 RDF 항을 비교한다("007"과 7).
- 경로를 약한 의미로 내보내거나 `shacl` 명령에서만 거부하는 방식. 후보 2는 스키마를 작성하는 시점에 제한을 보이기 위해 기각하였다. 종합 단계는 `check`를 유지하기 위해 `shacl` 명령의 거부를 선택하였다(Q5).
- 데이터에 `rdfs:subClassOf`를 작성하고 `inference="rdfs"`를 사용하는 방식. 파이프라인의 추론 설정에 의존하고 RDFS의 의미가 모형에 포함된다.

## 3. 데이터 그래프 (Q4)

### 3.1 렌더링

`render (d.view.get c) d.iri`는 맥락 c의 현재 상태를 삼중항 목록으로 만든다(434~437행). 삼중항은 세 종류이다.

- 타입. 기록된 타입마다 `<개체> rdf:type <클래스>`이다. 정의식으로 분류된 소속은 출력하지 않는다(F18).
- 셀. 셀마다 `<개체> <속성> <객체>`이다. 셀 목록은 `cellRows`가 `Check.Index.build`의 주어와 셀에서 만들며, 검사기가 판정하는 개체와 셀이 같다.
- 기술. 표시 노드와 수량 노드를 기술하는 삼중항이다.

셀의 객체는 다음과 같이 정한다(`object`, `litObject`).

| 셀 | RDF 객체 | 기술 |
|---|---|---|
| 채워진 개체 n | `<iri n>` | 없음 |
| 리터럴 | 같은 값의 리터럴 | 없음 |
| 수량 q | 공백 노드 `quantity q` | `qudt:numericValue`(decimal), `qudt:unit` |
| `rawQuantity v u` | 공백 노드 `rawQuantity v u` | `v`, 단위가 있으면 쌍둥이 수치와 `qudt:unit`(12절) |
| 알 수 없음 u | 공백 노드 `unknown u` | `rdf:type hrdf:Unknown` |
| 없음 | IRI `hrdf:Absent` | 없음 |
| 미정 v | 공백 노드 `void v` | `rdf:type hrdf:Void` |

공백 노드는 내용(`Blank` 값)을 이름으로 가진다. 같은 값의 두 셀은 같은 노드가 되므로, 검사기가 값으로 셀을 식별하는 방식과 RDF 항의 식별이 일치한다(`object_inj`, 909행). 미정 노드의 `hrdf:accepts`는 정리에 필요하지 않으므로 출력하지 않는다.

### 3.2 입력 파일을 사용하지 않는 이유

검사기는 사건을 적용한 현재 상태를 판정하지만, 입력 파일에는 사건 기록이 그대로 있다. 따라서 입력 파일에 대한 pySHACL의 판정은 사건이 있는 데이터에서 검사기와 다르다. 예를 들어 `library.ttl`에서는 확정된 반납 사건이 `loan_1`을 종료하지만, pySHACL은 `book_1`의 `item-one-loan` 위반을 보고한다. 리터럴의 어휘 형식, 공백 노드 표시의 중복, 데이터의 `rdfs:subClassOf`도 차이를 만든다(19.1절).

AC-08과 일치 정리는 모두 렌더링을 사용한다(Q4의 선택지 1). 검사기와 렌더링 위의 모형이 같음은 증명으로, 렌더링 위의 모형과 pySHACL이 같음은 AC-08의 시험으로 확인한다. M1 설계(186행)도 사건이 있는 데이터를 현재 상태의 RDF로 대조하는 방법을 제시하였다. 후보 1의 측정에서 사건이 없는 입력 파일(카페인 파일 두 개와 사례 세 개)은 입력 파일과 렌더링의 판정이 같았다(16.1절). 입력 파일과의 차이는 19.1절에 측정 결과로 기록하고 M10의 README에 명시한다.

## 4. shape 데이터와 규칙 형태별 내보내기

### 4.1 shape 데이터

`Shape`(98~111행)는 내보내기가 사용하는 SHACL Core 구성 요소만 가진다. `any`, `cls`(`sh:class`), `datatype`(`sh:datatype`과 `sh:pattern`), `isNode`(`sh:nodeKind sh:BlankNodeOrIRI`), `hasValue`, `memberOf`(`sh:in`), `compare`(`sh:minInclusive` 등), `not`, `and`, `or`, `count path s min max`, `all path s`이다. `count`는 `s = any`이면 `sh:minCount`와 `sh:maxCount`, 아니면 `sh:qualifiedValueShape`와 `sh:qualifiedMinCount`, `sh:qualifiedMaxCount`로 출력한다. `all path s`는 `sh:property`의 제약으로 출력하며, 제약에 `sh:hasValue`가 있으면 `sh:node`로 감싼다. `sh:hasValue`는 값 노드 전체에 대한 제약이므로 값마다의 제약으로 사용하려면 `sh:node`가 필요하다.

`NamedShape`(118~123행)는 IRI, 대상 목록, 본문, `message`를 가진다. 본문이 `count`나 `all` 하나이면 `sh:PropertyShape`로, 아니면 최상위 제약 하나를 가진 `sh:NodeShape`로 출력한다. 따라서 pySHACL의 모든 결과는 named shape를 `sh:sourceShape`로 가지며, 도구가 결과를 규칙 이름에 대응시킬 수 있다. 중첩된 `sh:property`를 본문으로 사용하면 결과의 출처가 공백 노드가 된다.

Turtle 작성기(486~583행)는 이 값을 그대로 문자열로 출력한다. shape를 문자열로 만들지 않으므로 출력과 모형이 같은 값을 공유한다.

### 4.2 규칙 형태별 내보내기

`exportRule`(313~315행)은 규칙 하나를 named shape 하나로 만든다. 아래 표에서 `Unknown`은 `sh:class hrdf:Unknown`, `Absent`는 `sh:hasValue hrdf:Absent`, `Void`는 `sh:class hrdf:Void`, `filled`는 `not (Unknown or Absent or Void)`, `T`는 값 시험의 shape이다.

| 검사기 | 내보낸 shape(값 노드는 경로의 값) |
|---|---|
| `stated` | `count path any 1 _` |
| `minCount n` | `count path (not Absent) n _` |
| `maxCount n` | `count path (not (Absent or Void)) _ n` |
| `each t` | `all path (Unknown or Absent or Void or T)` |
| `minCountOf n t` | `count path (not Absent and (Unknown or Void or T)) n _` |
| `maxCountOf n t` | `count path (filled and T) _ n` |
| `consistent` | `count path filled _ 0 or count path (Unknown or Absent) _ 0` |
| 조건 `when` | `or (not C) 시험`(8절) |
| 대상 `classes cs` | 하위 클래스마다 `sh:targetClass`(7절) |
| 대상 `subjectsOf p` | `sh:targetSubjectsOf p` |
| `isA c` | 하위 클래스마다 `sh:class`의 `sh:or` |

시험마다 세는 자리 상태는 다음과 같다. 이는 `Leanonia/Semantics.lean`의 `Slot.promisesValue`, `Slot.hasValue`, `Slot.mayMatch`, `Slot.passes`와 같다(E1a, M1 설계 104~111행).

| 시험 | 채워짐 | 알 수 없음 | 없음 | 미정 |
|---|---|---|---|---|
| `stated` | 셈 | 셈 | 셈 | 셈 |
| `minCount n` | 셈 | 셈 | 세지 않음 | 셈 |
| `maxCount n` | 셈 | 셈 | 세지 않음 | 세지 않음 |
| `each t` | t를 적용 | 통과 | 통과 | 통과 |
| `minCountOf n t` | t를 만족하면 셈 | 셈 | 세지 않음 | 셈 |
| `maxCountOf n t` | t를 만족하면 셈 | 세지 않음 | 세지 않음 | 세지 않음 |
| `consistent` | 표시와 함께 있으면 위반 | 채워짐과 함께 있으면 위반 | 채워짐과 함께 있으면 위반 | 판정하지 않음 |

값과 미정이 함께 있는 자리(SC5-2)는 AC-08이 대조에서 제외하는 사건 위반이며, `consistent`의 shape는 미정을 세지 않는다. 검사기가 이 경우에 보고하는 `void(p)` 행은 내보낸 shape가 없으므로 대조에서 제외된다.

### 4.3 값 시험

`valueShape`(273~284행)는 `isA`를 하위 클래스의 `sh:class`, `fits`를 `rangeShape`, `unitIn`을 `unitInShape`, 비교를 `compareShape`(5절), `oneOf`를 `sh:in`, `not`, `and`, `or`를 같은 이름의 구성 요소로 변환한다. 범위는 다음과 같다.

| 범위 | shape |
|---|---|
| `string` | `sh:datatype xsd:string` |
| `text` | `xsd:string` 또는 `rdf:langString` |
| `boolean`, `integer`, `decimal`, `date` | 해당 `sh:datatype`과 `sh:pattern` |
| `quantity us` | 잘 구성된 수량 노드(`wellFormedQuantity`) |
| `entity c` | c의 하위 클래스의 `sh:class` |
| `anyEntity` | 노드이며 수량 노드가 아님 |

`wellFormedQuantity`는 수치가 정확히 하나이고 그 데이터 타입이 integer, decimal, double 가운데 하나이며, 단위가 정확히 하나이고 노드인 경우이다. 검사기는 가져오기가 `.quantity`로 읽은 값만 수량 범위에 맞는 것으로 판정하며, 렌더링은 `.quantity`를 이 형태로만 작성한다. 수량 범위의 단위 검사는 별도의 규칙 `unit(p)`가 담당한다.

## 5. 비교, 단위, 리터럴 형식

### 5.1 비교와 단위

`compareShape op k`(242~247행)는 기준값 k의 `magnitude?`에 따라 형태가 다르다. 이는 `Leanonia/Semantics.lean`의 `Literal.order?`(M1 설계 4.2절의 비교 의미)를 경우마다 그대로 표현한 것이다(`compare_iff`, 1789행).

| 기준값 | shape |
|---|---|
| 순서가 없는 값 | `sh:in ()`(항상 실패) |
| 날짜 | `sh:datatype xsd:date`와 비교 |
| 단위 없는 수 | `(정수·십진 리터럴 and 비교) or amountShape` |
| 단위 있는 수량 | `unitInShape [u] and amountShape` |

`amountShape op b`는 "잘 구성된 수량 노드 또는 모든 수치가 정수·십진 리터럴", "수치가 하나 이상", "모든 수치가 비교를 통과"의 연언이다. 단위가 다른 수량은 `unitInShape`에서 실패하므로 비교하지 않는다(SC5-8). `unitIn us`는 단위가 정확히 하나이며 목록에 있는 경우이다(F20). 수량 비교의 shape는 길다(카페인의 `decaf-limit` 하나가 약 100줄). 검사기의 `order?`를 경우마다 표현하기 위한 비용이며, 출력의 길이는 판정에 영향을 미치지 않는다.

### 5.2 리터럴 형식과 `sh:pattern`

leanonia의 읽기 함수는 정규 형식이 아닌 일부 어휘 형식을 읽지 않고 `raw` 리터럴로 유지한다. 시간대가 있는 날짜, 지수가 있는 decimal, 공백이 있는 수가 이에 해당한다. 이러한 리터럴은 범위 규칙을 위반한다(SC5-10). rdflib은 같은 형식을 올바른 값으로 읽는 경우가 있으므로, `sh:datatype` 옆에 `sh:pattern`을 두어 어휘 공간을 일치시킨다(`Datatype.pattern`, 459~465행).

| 데이터 타입 | 패턴 | 대응하는 읽기 함수 |
|---|---|---|
| integer | `^[+-]?[0-9]+$` | `parseInteger` |
| decimal | `^[+-]?([0-9]+(\.[0-9]*)?\|\.[0-9]+)$` | `parseDecimal` |
| double | decimal 패턴과 절댓값 1000 이하의 지수 | `parseDouble` |
| boolean | `^(true\|false\|1\|0)$` | `parseBoolean` |
| date | `^-?([1-9][0-9]{4,}\|[0-9]{4})-[0-9]{2}-[0-9]{2}$` | `parseDate` |

렌더링은 읽은 리터럴을 정규 형식으로(`litTerm`), `raw` 리터럴을 읽은 형식 그대로 작성한다. 따라서 렌더링에서는 `sh:in`의 비교와 패턴이 모두 검사기와 일치한다. 대조 도구는 파일을 읽기 전마다 `rdflib.NORMALIZE_LITERALS = False`로 설정한다. pySHACL 0.40.2의 `validate`가 반환할 때 이 값을 `True`로 재설정하기 때문이다. 정규화하면 `"2024-01-01Z"`가 `"2024-01-01"`, `" 2.5"`가 `"2.5"`가 되어 패턴을 통과한다(19.1절).

모형의 `Datatype.accepts`(153~161행)는 읽기 함수의 결과로 판정한다. `xsd:double`은 가져오기가 값으로 만들지 않으므로, `parseDouble`이 읽는 `raw` double 리터럴을 허용한다. 패턴은 `parseDouble`의 결과와 같은 집합을 허용한다.

### 5.3 Lean 데이터의 리터럴

Lean으로 작성한 데이터는 읽기 함수를 거치지 않으므로, 출력한 형식이 다른 값으로 해석되는 리터럴을 가질 수 있다. 예를 들어 `.raw "7" xsd:integer`는 출력 후 정수 7로 해석되고, 유효하지 않은 `.date`는 출력 후 `raw`가 된다. `dataProblems`는 이러한 리터럴(`printsAsOther`, 637~641행)을 거부한다. 정리는 `Literal` 값에 대한 것이므로 이 검사가 필요하지 않다. 이 검사는 pySHACL이 읽는 파일이 렌더링과 같은 값을 가지도록 작성기를 보호하는 검사이다.

### 5.4 `oneOf`의 수량 (S4)

수량은 RDF에서 값 노드이므로 `sh:in`에 나열할 수 없다. M1 설계(108행)의 계획대로 `oneOf`에 수량을 나열한 규칙은 `Schema.problems`가 거부한다(`quantityLists`, 38~40행). `oneOf`는 `each`, `minCountOf`, `maxCountOf`, `not`, `and`, `or`, 조건의 `some` 안에 있을 수 있으므로 `Rule.listed`가 규칙의 모든 나열 값을 수집한다. 증명은 `SchemaOk.values`(376행)로 이 조건을 사용한다. `Schema.problems`는 공유 코드이므로 M8-2의 확인은 전체 하네스를 실행한다. 예제 3개에는 이러한 규칙이 없다.

### 5.5 언어 태그 (S9)

rdflib 7.6.0은 언어 태그를 대소문자 구분 없이 비교한다. leanonia는 가져온 태그를 그대로 유지하고(`Import.lean` 224행) 대소문자를 구분하여 비교한다. pySHACL로 측정한 결과는 다음과 같다. shape `sh:in ("x"@en)`과 데이터 `"x"@EN`, `"x"@en`, `"x"@en-US`에서 pySHACL은 `NORMALIZE_LITERALS`가 `False`와 `True`인 두 경우 모두 `"x"@en-US`만 위반으로 보고하였다. 검사기는 `"x"@EN`도 위반으로 판정하므로 두 판정이 일치하지 않는다.

SHACL Core에는 대소문자를 구분하는 언어 태그 비교가 없다. 따라서 `Shacl.problems`가 언어 태그 문자열을 나열한 `oneOf`를 가진 규칙을 거부한다(363~365행). 검사기, 가져오기, 정리는 변경하지 않는다. 언어 태그가 있는 값의 범위 검사(`text`)는 `sh:datatype rdf:langString`이므로 대소문자와 무관하다. 거부 사례 `lang-tag`가 AC-08의 거부 사례에 포함된다(15절).

## 6. 경로와 거부하는 경로 (Q5)

`exportPath`(252~256행)는 `prop`, `inv`, `seq`, `plus`를 `sh:path`의 술어, `sh:inversePath`, 목록, `sh:oneOrMorePath`로 변환한다. 검사기의 경로(`Reach`)는 표시에서 멈춘다. RDF에서 표시 노드는 기술 삼중항만 가지므로, 표시에서 시작하는 정방향 단계는 값을 찾지 않는다(`dead_end`, 1289행). 그러나 표시로 끝날 수 있는 단계 뒤의 역방향 단계는 그 표시 노드를 객체로 가진 모든 주어에 도달한다.

예를 들어 거부 사례 `same-supplier`의 경로 `madeBy / ^madeBy`는 공급자가 알 수 없음인 부품에서 같은 표시 노드를 가진 다른 부품 모두에 도달한다. 공백 노드는 내용으로 이름을 가지므로 식별자가 없는 알 수 없음 표시는 하나의 노드이다. 검사기는 표시에서 경로를 멈추므로 개수가 달라진다. 값의 개수를 세는 시험은 SHACL Core의 중첩 shape로도 표현할 수 없다.

`pathExportable`(333~337행)은 다음 경우를 거부한다. `seq a b`에서 a가 표시로 끝날 수 있고(`mayEndInMarker`) b가 역방향 단계로 시작하는 경우, `plus a`에서 a가 표시로 끝날 수 있고 역방향 단계로 시작하는 경우이다. 정방향 단계는 표시로 끝날 수 있고, 역방향 단계는 주어(개체)로 끝난다. 조건의 `some` 경로도 같은 검사를 한다(`conditionExportable`).

이러한 규칙을 가진 스키마는 `shacl` 명령만 거부한다(종료 코드 2, 규칙 이름과 이유 출력). `check`와 다른 명령은 그대로 사용할 수 있다(Q5의 선택지 1). 스키마에서 금지하면 검사기가 표현할 수 있는 규칙을 금지하게 되고, 다른 의미의 SHACL을 경고와 함께 내보내면 판정이 경고만으로 달라진다. 예제 3개와 AC-08의 다른 사례에는 이러한 경로가 없다.

## 7. 대상과 하위 클래스

`exportTarget`(304~306행)은 `classes cs`를 cs의 클래스와 그 하위 클래스(자기 포함)마다 `sh:targetClass`로 출력한다. `subjectsOf p`는 `sh:targetSubjectsOf p`이다. `isA c`와 범위 `entity c`도 하위 클래스마다 `sh:class`를 나열한 `sh:or`이다.

렌더링은 `rdfs:subClassOf`를 출력하지 않는다. 따라서 모형의 `SubClass`(139~142행)는 렌더링에서 반사 관계만 성립하고(`subClass_render`, 851행), shape는 데이터의 `rdfs:subClassOf`에 의존하지 않는다. 사용자의 파이프라인에 하위 클래스 공리가 없어도 shape가 동작하기 위해서이다. 렌더링의 `rdf:type`은 기록된 타입만이며, 이는 F18의 규칙 대상과 같다. 사용자의 입력 파일에 `rdfs:subClassOf`가 있으면 pySHACL의 대상이 증가한다(19.1절의 `subclass`).

## 8. 조건

`ruleBody`(308~311행)는 조건이 없으면 시험의 shape이고, 조건 C가 있으면 `or (not C) 시험`이다. `conditionShape`는 `is c`를 하위 클래스의 `sh:class`, `some path t`를 `count path (filled and T) 1 _`로 변환한다. `some`은 채워진 값만 세며 검사기의 `Condition.Holds`와 같다. 조건이 있는 규칙은 최상위 `sh:or` 하나를 가진 `sh:NodeShape`가 되므로, pySHACL의 결과는 named shape를 출처로 가진다.

## 9. 이름과 IRI

- shape IRI는 `shapeNamespace ++ rule.name`이다. 규칙 이름의 중복과 IRI 안전성은 `Schema.problems`가 이미 검사한다.
- 보고 행이 사용하는 이름 `vocabulary`, `import`, `void(...)`는 규칙 이름으로 사용할 수 없다(`Shacl.problems`). 도구는 규칙 이름으로 행을 대응시키므로, 같은 이름의 규칙이 있으면 보고 행과 구분할 수 없다.
- 속성 IRI `rdf:type`, `rdfs:subClassOf`, `qudt:numericValue`, `qudt:unit`과 클래스 IRI `hrdf:Unknown`, `hrdf:Void`는 사용할 수 없다. 렌더링이 이 IRI로 타입과 기술을 작성하므로, 스키마의 어휘와 같으면 모형이 두 삼중항을 구분하지 못한다.
- 개체 IRI `hrdf:Absent`는 `dataProblems`가 거부한다. 렌더링이 없음 표시를 이 IRI로 작성하기 때문이다.
- 맥락 이름은 파일 이름으로 사용하므로 영문자, 숫자, `_`, `-`, `.`만 허용한다(`fileSafe`).
- Turtle은 고정 접두사(`sh`, `rdf`, `rdfs`, `xsd`, `hrdf`, `qudt`), `shapes:`, 온톨로지의 접두사를 선언한다. 지역 이름이 안전하지 않으면 전체 IRI를 사용한다(예: `<...shapes#slot(label)>`).
- 규칙의 `message`가 비어 있지 않으면 `sh:message`를 작성한다(S5). pySHACL은 이를 결과의 `sh:resultMessage`로 출력하며, 모형은 사용하지 않는다.
- 공백 노드로 기록된 개체(IRI가 `_:`로 시작)는 렌더링에서 `<urn:leanonia:blank:x>`가 되고, 도구가 `_:x`로 복원한다.

## 10. 모형

모형(125~210행)은 RDF 그래프 위의 SHACL Core 의미이다. 모든 정의가 `Prop`이며 SHACL 명세의 문장과 대응한다.

- `PathValue G path x y`: 속성 경로의 값. 술어, 역방향, 나열, `oneOrMore`(한 번 이상의 반복)를 귀납적으로 정의한다.
- `SubClass`: 데이터의 `rdfs:subClassOf*`. `InstanceOf`는 `rdf:type`과 `SubClass`의 합성이다.
- `AtLeast`, `AtMost`: 서로 다른 항의 개수. 중복 없는 목록으로 정의한다.
- `Conforms G s x`: shape의 구조에 대한 재귀 정의. `Focus`는 대상, `Violates`는 대상이면서 본문을 만족하지 않는 경우이다.

다루는 범위는 4절의 구성 요소와 경로뿐이다. `sh:closed`, `sh:equals`, `sh:languageIn`, `sh:minLength` 등은 내보내지 않으므로 정의하지 않는다. 비교(`Op.holds`)는 수를 `literalNumber?`(integer, decimal, `parseDouble`이 읽는 double)의 정확한 십진수로, 날짜를 날짜 순서로 비교한다. 렌더링에서 double 수치가 비교의 결과를 정하는 경우는 없다(12절). 입력 파일에서는 rdflib이 double을 이진 부동소수점으로 비교하므로 경계값에서 다를 수 있다(19.1절의 `doubles`).

`Node`, `Term`, `Triple`(48~64행)은 M3의 `Rdf.Node`, `Rdf.Term`, `Rdf.Quad`와 다르다. `Rdf.*`는 구문 수준의 타입이다. 리터럴은 어휘 형식 문자열과 데이터 타입이고, 공백 노드는 문자열 이름이며, 그래프 이름을 가진다. 모형은 리터럴의 값(`Literal`)을 검사기와 같은 함수로 비교해야 하고, 공백 노드를 내용(`Blank`)으로 식별해야 한다. 맥락마다 그래프 하나이므로 그래프 이름은 필요하지 않다. 따라서 `Shacl.Term`은 `Literal`을, `Shacl.Node`는 공백 노드의 타입 매개변수 B를 가진다. 출력에서는 `litTerm`이 `Literal`을 `Rdf.Term`으로 변환한다.

개수는 `Count.AtLeast`와 `Count.AtMost`를 재사용하지 않고 일반화한 `AtLeast`, `AtMost`(147~151행)를 사용한다. `Count`의 정의는 `Cell → Prop`으로 고정되어 있지만, 모형은 RDF 항(`Term B`)을 센다. 두 개수는 `transport`(1439행)가 `object`의 단사성으로 연결한다. 셀 목록은 S6에 따라 검사기의 `Check.Index`를 사용한다(`cellRows`).

## 11. 일치 정리

### 11.1 문장

```lean
theorem shacl_agreement {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (hP : M8.Schema.problems (O.schemaOf c) = []) (hX : problems (O.schemaOf c) = [])
    (hD : dataProblems (d.view.get c) d.iri = []) :
    ∀ r ∈ (O.schemaOf c).allRules, ∀ t,
      Violates (render (d.view.get c) d.iri) (exportRule (O.schemaOf c) r) t ↔
        ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations
```

규칙 r의 shape가 렌더링의 항 t에서 위반되는 것은 t가 어떤 개체 e의 IRI이고 `check`가 r과 e의 위반을 보고하는 것과 동치이다. 파생 규칙(`slot(p)`, `consistent(p)`, `range(p)`, `unit(p)`)도 `allRules`에 포함된다. `shacl_agreement_schema`(2383행)는 같은 내용을 shape IRI로 표현한 맥락 수준의 문장이다. 저장소에서는 가정의 `M8.Schema.problems`가 `Schema.problems`가 된다.

### 11.2 가정과 명령의 검사 (S2)

정리의 가정은 `shacl` 명령이 파일을 작성하기 전에 수행하는 검사와 같다.

- `hP`: `cli`는 `O.problems`가 비어 있지 않으면 모든 명령을 거부한다. `O.problems`는 맥락마다 `Schema.problems`를 포함한다. 스케치의 `M8.cli`는 저장소의 `Schema.problems`에 없는 `quantityLists`의 행을 추가로 검사한다.
- `hX`: `shacl`은 `exportProblems`(맥락마다 `Shacl.problems`와 파일 이름 검사)가 비어 있지 않으면 거부한다.
- `hD`: `shacl --view`는 맥락마다 `dataProblems`가 비어 있지 않으면 거부한다.

따라서 `shacl --view`가 파일을 작성하면, 각 맥락의 파일에 대해 정리가 성립한다. 증명은 두 구조체를 사용한다. `SchemaOk`는 클래스·속성 IRI의 단사성, 예약된 IRI의 금지, 경로의 내보내기 가능성, 나열 값에 수량이 없음이다. `DataOk`는 그래프에 나타나는 노드에서 `iri`의 단사성(M1 186행의 IRI 유일성)과 개체 IRI가 `hrdf:Absent`가 아님이다.

- `SchemaOk.of_problems`(2251행): 단사성은 `Util.duplicates`에 대한 개수 보조정리(`two_le_count`, `inj_of_duplicates`), 예약된 IRI는 `filter_nil`과 `Schema`의 필드 `classes_complete`, `properties_complete`에서 얻는다.
- `DataOk.of_dataProblems`(2277행): `iriOwners`는 노드 목록을 IRI에서 노드로의 `Std.HashMap`으로 접는다. 모든 노드가 자기 IRI의 주인이면 단사이다(`iriOwners_get`, 2316행). `HasNode`인 노드는 `nodes`에 있다(`mem_nodes`).
- `dataProblems_eq_nil`(2336행): 역방향의 충분조건이다. 의미 예시에서 `dataProblems = []`를 보이는 데 사용한다.

`dataProblems`는 노드마다 `HashMap`의 삽입과 조회 한 번이므로 선형 시간이다. 정렬 후 인접 IRI를 비교하는 방식도 가능하지만, `HashMap`은 core `Std`의 보조정리(`getElem?_insert`)로 증명이 짧다. 50,600개 개체에서 97 ms이다(16.3절). `printsAsOther`의 검사는 정리의 가정이 아닌 작성기의 보호이다(5.3절).

### 11.3 증명의 구조

증명(714~2394행, 약 1,680행)은 후보 1의 연쇄를 유지한다.

1. 렌더링의 삼중항 분류: `mem_render`, `mem_render_prop`, `mem_render_type`, `subClass_render`.
2. 표시와 수량 노드: `conforms_unknown`, `conforms_void`, `conforms_absent`, `numeric_values`, `unit_values`.
3. 경로: `path_iff`(1305행), 표시에서의 `dead_end`, `plus`는 `PathValue`에 대한 귀납이다.
4. 개수의 이전: `transport`와 `object_inj`.
5. 값 시험: `value_iff`(1897행), `compare_iff`, `range_iff`, `isA_iff`, `conforms_amount`.
6. 시험, 조건, 대상: `test_iff`, `cond_iff`, `targets_iff`.
7. 규칙: `rule_agree`(2188행). Dataset 수준은 `mem_check_violations`로 연결한다.

S1로 변경된 보조정리는 `mem_describe_rawQuantity`, `conforms_wellFormed`, `conforms_amount`이며, `twin_ne`, `twin_of_number`, `cmp_twin_integer`, `cmp_twin_decimal`을 추가하였다. S4로 `value_iff`와 `test_iff`가 "나열 값에 수량이 없음"을 가정으로 가진다. 주요 정리 10개의 공리는 모두 propext, Classical.choice, Quot.sound이다.

### 11.4 공허하지 않음 (S3)

정리는 `Violates`, `render`, `exportRule`의 이름을 고정하지만 정의는 고정하지 않는다. 예를 들어 `Violates`가 항상 거짓이고 `check`가 위반을 보고하지 않으면 문장은 성립한다. `ShaclLevel` 이름공간(2472~2589행)은 문장이 공허하지 않음을 보인다.

- 스키마는 클래스 `thing`, decimal 범위의 속성 `p`, 규칙 `p-required`(`minCount 1`)를 가진다.
- 데이터셋 `withAbsent`는 개체 `e0` 하나이며, 유일한 셀은 `p`의 없음 표시이다.
- `M8.Schema.problems`와 `Shacl.problems`는 `decide`로 빈 목록이다. `dataProblems`는 `HashMap` 코드가 커널에서 계산되지 않으므로 `dataProblems_eq_nil`로 보인다.
- 렌더링은 삼중항 두 개(`e0 rdf:type Thing`, `e0 p hrdf:Absent`)이다(`mem_G`).
- `p-required`의 shape는 `e0`에서 위반된다. 없음 표시는 `minCount`에서 세지 않기 때문이다(E1a).
- `range(p)`의 shape는 어떤 항에서도 위반되지 않는다. 없음 표시는 `each`에서 통과한다.

두 예시는 모형의 정의에서 직접 증명한다. 정의를 변경하여 위반이 항상 거짓이거나 참이 되면 두 예시 가운데 하나가 실패한다.

### 11.5 고정 문장

```lean
theorem ac09_shacl_agreement :
    ∀ (O : Ontology) (d : Dataset O) (c : Context O.Aspect),
      Schema.problems (O.schemaOf c) = [] → Shacl.problems (O.schemaOf c) = [] →
      Shacl.dataProblems (d.view.get c) d.iri = [] →
      ∀ r ∈ (O.schemaOf c).allRules, ∀ t,
        Shacl.Violates (Shacl.render (d.view.get c) d.iri) (Shacl.exportRule (O.schemaOf c) r) t ↔
          ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations :=
  fun _ d c hP hX hD => Shacl.shacl_agreement d c hP hX hD
```

스케치(2463~2470행)는 `Schema.problems` 대신 `M8.Schema.problems`를 사용한다. `AC09_PARTS`의 4부는 `("SHACL agreement", ("ac09_shacl_agreement",))`이다. 의미 예시는 `ShaclLevel` 이름공간으로 같은 파일에 둔다.

## 12. 렌더링과 쌍둥이 수치 (S1)

가져오기는 수량 노드의 수치가 정확히 하나이고 읽을 수 있으며 단위가 정확히 하나일 때 `.quantity`를 만든다. 그 밖에는 `.rawQuantity v u`이며, v는 첫 수치이고 u는 단위 노드가 정확히 하나일 때만 `some`이다. 검사기는 `rawQuantity`가 수량 범위에 맞지 않는 것으로 판정하고, 단위가 선언되어 있으면 단위 규칙은 만족하며, 비교는 v의 값(integer, decimal)으로 수행한다.

렌더링이 수치 v 하나와 단위 하나를 작성하면 pySHACL은 이를 잘 구성된 수량으로 판정하므로 범위 규칙이 일치하지 않는다. 쌍둥이 수치는 같은 값을 다른 어휘 형식으로 두 번째 `qudt:numericValue`에 작성한다(`twin`, 405~411행).

| 첫 수치 v | 쌍둥이 |
|---|---|
| integer i | decimal `⟨i * 10, 1⟩`(예: 20 → 20.0) |
| decimal d | 자릿수를 하나 증가시킨 decimal(예: 21.5 → 21.50) |
| `parseDouble`이 읽는 raw double | `parseDouble`이 읽은 decimal |
| 그 밖 | 없음 |

단위가 있는 `rawQuantity`만 쌍둥이를 가진다(`rawAmounts`). 단위가 없으면 `wellFormedQuantity`가 이미 실패한다. 쌍둥이가 있으면 수치가 서로 다른 항 두 개이므로 `wellFormedQuantity`가 실패하고, 범위 규칙이 검사기와 같이 위반된다. 비교는 두 수치가 같은 값이므로 결과가 v와 같다(`cmp_twin_integer`, `cmp_twin_decimal`). 수가 아닌 첫 수치는 쌍둥이가 없으며, 데이터 타입이나 패턴에서 이미 실패한다.

작성기는 서로 다른 `Literal`을 서로 다른 RDF 항으로 출력한다. decimal은 자릿수를 유지하고, integer와 decimal은 데이터 타입이 다르다. 따라서 쌍둥이가 첫 수치와 같은 항이 되지 않는다(`twin_ne`). rdflib의 기본 정규화도 decimal의 자릿수를 유지하므로(`f"{d:f}"`) 두 항은 정규화 후에도 다르다.

쌍둥이로 후보 1의 `ambiguousQuantity`, `DataOk.quantities`, 데이터의 거부를 제거하였다. 후보 1의 거부 사례 `plant-ambiguous`는 AC-08 사례 `plant`의 `a11`(온도 수치 20과 25, 진동 수치 1.0과 2.0, 각각 단위 하나)이 되며, 범위 행 두 개(`range(temperature)`, `range(vibration)`)를 대조한다. 첫 수치 1.0은 쌍둥이 1.00과 함께 `vibration-nonnegative`를 만족한다. 사용 예(2771~2807행)는 `m8-samples/render/small.ttl`의 렌더링 전체를 고정한다. `x1`의 온도는 `"20"^^xsd:integer`와 쌍둥이 `"20.0"^^xsd:decimal`을 가진다.

N-Triples 작성기(`renderNTriples`, 601~624행)는 공백 노드에 처음 나타난 순서로 `b0`, `b1`, ...의 이름을 붙인다. 같은 수량을 가진 셀은 같은 기술을 만들므로 같은 줄은 한 번만 출력한다. 삼중항의 순서는 타입, 셀, 기술이며, 셀은 `Check.Index`의 순서이다.

## 13. 명령, 파일, 종료 코드

```
<exe> shacl <dir> [--view [<file> [--context <graph IRI>]]...]
```

- `<dir>/<맥락>.shapes.ttl`을 맥락마다 작성한다. 규칙 순서는 `allRules`이다.
- `--view`가 있으면 `<dir>/<맥락>.view.nt`도 작성한다. 파일이 없으면 Lean 데이터를, 있으면 `check`와 같은 방식으로 파일을 읽는다(`--context` 포함).
- 성공하면 작성한 파일마다 `wrote <경로>`를 출력하고 종료 코드 0이다.
- 종료 코드 2는 사용법 오류, 알 수 없는 맥락, 읽기 오류, 스키마 문제(`O.problems`), 내보내기 문제, 데이터 문제, 쓰기 오류이다. 이 경우 파일을 작성하지 않는다. 쓰기 오류는 일부 파일을 작성한 뒤 발생할 수 있다.
- `--json`과 `--strict-vocabulary`는 `check`의 선택지이므로 사용법 오류이다. 출력 디렉터리 인수가 없거나 `--`로 시작하면 사용법 오류이다. 디렉터리가 없으면 생성한다.
- 출력은 결정적이다. 규칙, 접두사, 셀의 순서가 데이터와 스키마의 함수이며, `HashMap`과 `HashSet`은 이름과 중복 확인에만 사용한다. 같은 입력으로 두 번 실행한 출력이 바이트 단위로 같음을 확인하였다.

검사 보고서 형식(SC2)과 SHACL 검증 보고서는 출력하지 않는다. 사용자는 작성된 두 파일을 자신의 SHACL 엔진에 전달한다.

## 14. 대조 도구와 시험 (S7)

`tools/shacl_compare.py`는 표준 라이브러리, rdflib, pySHACL만 사용하며 venv의 Python으로 실행한다.

```
shacl_compare.py <dir> --check <check.json> [--expected <expected.json> --case <name>] [--report <file>]
```

- 디렉터리의 `<맥락>.shapes.ttl`과 `<맥락>.view.nt`를 맥락마다 읽는다. 읽기 전마다 `rdflib.NORMALIZE_LITERALS = False`로 설정한다.
- 맥락마다 `pyshacl.validate(data, shacl_graph=shapes, inference="none")`을 실행한다. 결과는 `sh:sourceShape`와 `shapes:` 이름공간으로 (맥락, 개체, 규칙) 행이 된다. named shape가 아닌 출처의 결과는 오류이다.
- leanonia의 행은 `check --json`의 `violations` 객체에서 읽는다. 맥락에 shapes 파일이 있고 그 맥락에 같은 이름의 shape가 있는 행만 사용한다. `check --json`은 행의 종류를 구분하지 않으므로 이 규칙으로 대응 규칙(맥락 `-`), `void(p)`, `vocabulary`, `import` 행을 제외한다.
- pySHACL의 행을 leanonia의 행과, `--expected`가 있으면 사례의 기대 행과 비교한다. 차이를 출력하고 `--report`에 JSON(행, 차이, 맥락별 삼중항 수, shape 수, 검사 시간)을 작성한다.
- 종료 코드는 모든 비교가 같으면 0, 하나라도 다르면 1, 입력을 사용할 수 없으면 2이다.

도구를 작성한 위임이 추가한 결정은 다음과 같다. `shapes:` 접두사가 없는 파일, `validate`의 예외, 읽을 수 없는 JSON, 문자열이 아닌 행 필드는 종료 코드 2이다. 공백 노드 초점은 오류가 아닌 추가 행으로 보고한다. 모든 심각도를 위반으로 센다. 시험은 가장 가까운 상위 폴더에서 도구를 찾으므로 `tools/tests/`와 `m8-samples/tools/`에서 모두 동작한다.

시험 15개(`test_shacl_compare.py`, 매개변수화한 시험 포함)는 어휘 형식의 보존(`NORMALIZE_LITERALS`의 보호), `check --json` 객체, 종료 코드 세 가지, 이름 없는 shape의 결과, 공백 노드 개체, 기대 행의 비교를 다룬다. 저장소 루트에서 `tools/.venv/Scripts/python -I -B -m pytest -p no:cacheprovider docs/design/m8-samples/tools`로 통과하였다(0.43 s). 보호 줄을 제거한 사본에서는 `test_lexical_forms_survive_the_validation_of_an_earlier_context`만 실패함을 확인하였다.

## 15. AC-08 사례 (S8)

### 15.1 구성

`m8-samples/cases/`는 `evals/cases/shacl/`의 구성과 같으며 파일 10개이다.

| 사례 | 스키마 | 데이터 | 기대 행 | 확인하는 내용 |
|---|---|---|---|---|
| `plant` | 제조 설비 예제 | `plant.trig`(맥락 4) | 26 | 자리 상태, 단위, 잘못된 리터럴, 쌍둥이(`a11`), 관점 맥락 세 개 |
| `library` | 도서관 예제 | `library.ttl` | 7 | 역경로, 표시, 날짜, 미정, `sh:message` |
| `caffeine` | 카페인 예제 | `caffeine.ttl` | 18 | 조건, `seq (inv) (prop)`, 단위 비교, `anyEntity` |
| `slots` | `Cases.lean` | `slots.ttl` | 11 | 자리 상태 네 가지와 개수 시험 |
| `units` | `Cases.lean` | `units.ttl` | 14 | 단위, 수량 비교, 여러 수치 |
| `literals` | `Cases.lean` | `literals.ttl` | 20 | 리터럴 형식, `sh:in`, `not`, `and`, 날짜 비교 |
| `paths` | `Cases.lean` | `paths.ttl` | 6 | `plus`, `seq`, `inv`, 표시에서 멈추는 경로 |
| `conditions` | `Cases.lean` | `conditions.ttl` | 9 | `is`, `not`, `and`, `or`, `some` 조건 |
| `same-supplier` | `Cases.lean` | 없음 | 0 | 경로의 거부(종료 코드 2) |
| `lang-tag` | `Cases.lean` | 없음 | 0 | 언어 태그 `oneOf`의 거부(종료 코드 2) |

`Cases.lean`은 예제가 사용하지 않는 형태(`plus` 경로, `not` 조건, 여러 `oneOf`)를 위한 스키마 일곱 개와 `main`을 가진다. `main`은 `<사례> <명령> ...`을 `Leanonia.cli`에 전달하며, 하네스는 `lake env lean --run evals/cases/shacl/Cases.lean <사례> ...`로 실행한다(1회 약 1.1 s, lakefile 변경 없음). 스키마는 후보 2의 사례 스키마에 다음을 추가하였다. `literals`에 `price-band`(`atLeast`와 `atMost`의 `and`)와 `code-placeholder`(`oneOf`의 `not`), `conditions`에 `valve-rating-limit`(`is`와 `some`의 `and` 조건)를 추가하였다. `same-supplier`는 `paths`의 어휘에 역방향 경로 규칙 하나만을, `lang-tag`는 언어 태그 문자열의 `oneOf` 규칙 하나를 가진다.

`expected.json`은 사례마다 실행 방법, 데이터 파일, 개체마다의 `why`, 기대 행(맥락, 개체, 규칙)을 가진다. 기대 행은 사례의 설계에서 작성하였으며 leanonia의 출력을 복사하지 않았다. 거부 사례는 `exit: 2`와 빈 행 목록을 가진다.

### 15.2 세 방향의 대조

기대 행을 먼저 작성하고 세 출처와 비교하였다.

| 사례 | 기대 | `check --json` | pySHACL(렌더링) | 모형(`Usage`) | 결과 |
|---|---|---|---|---|---|
| `plant` | 26 | 26 | 26 | 26 | 같음 |
| `library` | 7 | 7 | 7 | 7 | 같음 |
| `caffeine` | 18 | 18 | 18 | 18 | 같음 |
| `slots` | 11 | 11 | 11 | 11 | 같음 |
| `units` | 14 | 14 | 14 | 14 | 같음 |
| `literals` | 20 | 20 | 20 | 20 | 같음 |
| `paths` | 6 | 6 | 6 | 6 | 같음 |
| `conditions` | 9 | 9 | 9 | 9 | 같음 |
| `same-supplier`, `lang-tag` | 종료 코드 2 | | 파일 없음 | | 같음 |

`check --json`은 예제 세 사례에서 저장소에 빌드된 예제 실행 파일을, 형태 전용 다섯 사례에서 `lake env lean --run .../Cases.lean`을 사용하였다. pySHACL은 스케치의 `shacl --view` 출력에 대해 대조 도구로 실행하였다. 모형의 행은 실행 가능한 평가기(`Usage.modelRows`)로 계산하였다. 예제 세 사례는 스케치의 `judge`(2823행)가 컴파일 시에 계산한다. 형태 전용 다섯 사례는 같은 평가기를 가져온 작업 폴더 밖의 실행 파일(16.2절)로 계산하였다. `Cases.lean`은 `main`을 가진 실행 스크립트이므로 스케치가 가져올 수 없기 때문이다. 모든 행 집합이 첫 실행에서 같았으므로 어느 쪽도 수정하지 않았다. `slots`의 `s_batch_void`에 대해 `check`가 보고하는 `void(batch)` 행은 shape가 없으므로 비교에서 제외되며, 그 이유를 `why`에 기록하였다.

예제의 Lean 데이터 세 개와 예제 입력 파일 일곱 개(`caffeine.ttl`, `caffeine.jsonld`, `caffeine-invalid.ttl`, `library.ttl`, `library.jsonld`, `line3.trig`, `line3.jsonld`)에서도 pySHACL의 행과 leanonia의 행이 같았다. `caffeine-invalid.ttl`만 위반이 8개이고 나머지는 0개이다. 따라서 AC-08이 요구하는 위반이 있는 사례와 없는 사례가 모두 있다. 스케치의 사용 예(2832~2837행)는 예제 세 사례와 예제 Lean 데이터 네 개에서 모형, 검사기, 기대 행이 같음을 컴파일 시에 확인한다.

### 15.3 범위

모든 규칙 형태와 내보내는 구성 요소가 위반이 있는 실행과 위반 없는 초점이 있는 실행에 모두 나타난다. 측정 방법은 다음과 같다. 사례의 named shape마다 Turtle 안의 구성 요소(중첩 포함)를 수집하고, 스키마에서 규칙의 형태(대상, 경로, 시험, 값 시험, 조건)를 수집하였다. 그 shape의 pySHACL 행이 있으면 "위반"에, 대상 초점의 수가 위반 행의 수보다 많으면 "위반 없음"에 해당한다. 아래 표의 실행 이름은 15.1절의 사례이며, "모두"는 8개 사례 모두를 의미한다.

| 형태 또는 구성 요소 | 위반이 있는 실행 | 위반 없는 초점이 있는 실행 |
|---|---|---|
| 대상 `classes`, `sh:targetClass` | 모두 | 모두 |
| 대상 `subjectsOf`, `sh:targetSubjectsOf` | paths를 제외한 7개 | 모두 |
| 경로 `prop` | 모두 | 모두 |
| 경로 `inv`, `sh:inversePath` | caffeine, conditions, library, paths | 같음 |
| 경로 `seq`(목록 경로) | caffeine, paths | 같음 |
| 경로 `plus`, `sh:oneOrMorePath` | paths | paths |
| 시험 `stated` | plant, slots | library, plant, slots |
| 시험 `minCount` | caffeine, conditions, paths, slots | 같음 |
| 시험 `maxCount` | caffeine, library, paths, slots | 같음 |
| 시험 `each` | 모두 | 모두 |
| 시험 `minCountOf` | caffeine, conditions, slots | 같음 |
| 시험 `maxCountOf` | library | library |
| 시험 `consistent` | plant, slots | 모두 |
| 값 `isA` | caffeine, conditions, library, slots | 같음 |
| 범위 `string` | literals, plant | library, literals, plant |
| 범위 `text` | literals | literals |
| 범위 `boolean` | literals | conditions, literals, paths |
| 범위 `integer` | literals, plant | conditions, literals, plant |
| 범위 `decimal` | literals | literals, slots |
| 범위 `date` | library, literals | 같음 |
| 범위 `quantity` | caffeine, plant, units | caffeine, conditions, plant, units |
| 범위 `entity` | conditions, plant, slots | conditions, library, paths, plant, slots |
| 범위 `anyEntity` | caffeine | caffeine |
| 값 `unitIn` | caffeine, conditions, plant, units | 같음 |
| 비교(수) | caffeine, conditions, literals, plant, slots, units | 같음 |
| 비교(수량) | caffeine, conditions, units | 같음 |
| 비교(날짜) | literals | literals |
| 값 `oneOf` | conditions, literals, paths, plant | 같음 |
| `sh:in` | caffeine, conditions, literals, paths, plant, units | 같음 |
| 값 `not`, `and` | literals | literals |
| 값 `or` | caffeine | caffeine |
| 조건 `is`, `not`, `and`, `or` | conditions | conditions |
| 조건 `some` | caffeine, conditions | 같음 |
| `sh:class`, `sh:hasValue`, `sh:or` | 모두 | 모두 |
| `sh:datatype`, `sh:pattern` | paths를 제외한 7개 | 모두 |
| `sh:nodeKind` | caffeine, conditions, literals, plant, slots, units | 같음 |
| `sh:minInclusive` | caffeine, literals, plant | 같음 |
| `sh:maxInclusive` | conditions, literals, units | 같음 |
| `sh:minExclusive` | conditions, slots, units | 같음 |
| `sh:maxExclusive` | caffeine | caffeine |
| `sh:minCount` | caffeine, conditions, literals, plant, slots, units | 여기에 library 추가 |
| `sh:maxCount` | caffeine, conditions, literals, plant, slots, units | 같음 |
| `sh:qualifiedValueShape` | caffeine, conditions, library, paths, plant, slots | 모두 |
| `sh:qualifiedMinCount` | caffeine, conditions, paths, slots | 같음 |
| `sh:qualifiedMaxCount` | caffeine, library, paths, plant, slots | 모두 |
| `sh:property`(중첩) | caffeine, conditions, literals, plant, slots, units | 모두 |
| `sh:not` | units를 제외한 7개 | 모두 |
| `sh:message` | library | library |
| `sh:NodeShape` | caffeine, conditions, plant, slots | 모두 |
| `sh:PropertyShape` | 모두 | 모두 |

`sh:in`은 `oneOf` 외에 수량 비교의 `unitInShape`에도 나타나므로 구성 요소의 실행이 형태보다 많다. `and`는 같은 노드의 제약 목록으로 출력하므로 `sh:and`는 나타나지 않는다. `literals`의 `i_flag_text`(boolean 자리의 문자열 "yes")는 범위 `boolean`의 위반을 포함하기 위해 추가하였다.

## 16. 성능

### 16.1 후보 1의 측정

측정 방법. 후보 1의 `run_samples.py`가 실행마다 스케치의 `shacl` 명령(`lake env lean --run Sketch.lean`), 예제 실행 파일의 `check --json`, 대조 도구를 실행하였다. `shacl` 시간은 `main` 안에서 `IO.monoMsNow`로 측정한 해석 실행 시간이다. pySHACL 시간은 맥락별 `validate`의 실행 시간(읽기 제외)의 합이다.

| 실행 | shape | 렌더링 삼중항 | `shacl`(해석) | pySHACL | leanonia 행 | pySHACL 행 | 일치 | 기대 행 |
|---|---|---|---|---|---|---|---|---|
| caffeine(Lean 데이터) | 46 | 190 | 70 ms | 0.12 s | 0 | 0 | 예 | |
| caffeine.ttl | 46 | 190 | 83 ms | 0.13 s | 0 | 0 | 예 | |
| caffeine-invalid.ttl | 46 | 24 | 68 ms | 0.03 s | 8 | 8 | 예 | |
| library(Lean 데이터) | 23 | 16 | 29 ms | 0.01 s | 0 | 0 | 예 | |
| library.ttl | 23 | 16 | 36 ms | 0.01 s | 0 | 0 | 예 | |
| plant(Lean 데이터, 맥락 4) | 28 | 34 | 43 ms | 0.03 s | 0 | 0 | 예 | |
| line3.trig(맥락 4) | 28 | 34 | 47 ms | 0.03 s | 0 | 0 | 예 | |
| 사례 plant-slots | 28 | 69 | 49 ms | 0.05 s | 15 | 15 | 예 | 15/15 |
| 사례 library-paths | 23 | 50 | 35 ms | 0.03 s | 7 | 7 | 예 | 7/7 |
| 사례 caffeine-conditions | 46 | 62 | 71 ms | 0.08 s | 12 | 12 | 예 | 12/12 |
| 사례 plant-ambiguous | | | 종료 코드 2 | | | | | 종료 코드 2 |
| caffeine-conditions ×100 | 46 | 5,111 | 648 ms | 6.32 s | 1,200 | 1,200 | 예 | |

plant의 두 실행에서 대응 규칙 행 1개는 shape가 없으므로 대조에서 제외되었다. ×100 실행에서 컴파일된 `check`는 0.06 s였다. `lean --run` 전체(9.2~9.4 s)는 대부분 스케치의 증명과 사용 예의 정교화 시간이다.

후보 1의 첫 실행에서 `library-paths`의 `l6 range(dueDate)`가 pySHACL 결과에 없었다. `validate`가 `NORMALIZE_LITERALS`를 `True`로 재설정하여 다음 맥락의 시간대가 정규화되었기 때문이다. 도구가 읽을 때마다 `False`로 설정하도록 수정한 뒤 불일치는 0건이었다.

### 16.2 이식 후의 측정 (S13)

측정 방법. 저장소를 `.git` 없이 작업 폴더 밖(scratchpad의 `m8d/repo`)에 복사하였다. 라이브러리 대상 `M8Sketch`(스케치의 라이브러리 정의, 증명, `M8.cli`, `Usage`의 평가기), `M8Cases`(`Cases.lean`의 스키마), 실행 파일 `m8drive`를 추가하고 `lake build m8drive`(Lake 기본 설정)로 빌드하였다. `m8drive <대상> shacl ...`은 `M8.cli`를 실행한다. `shacl` 시간은 프로세스의 벽시계 시간이며 3회의 중앙값이다. pySHACL 시간은 도구 보고서의 맥락별 `validate` 시간의 합이다. `check --json`은 16.1절과 같이 예제 실행 파일과 `Cases.lean`에서 얻었다.

| 실행 | 맥락 | shape | 삼중항 | `shacl`(컴파일) | pySHACL | 행(leanonia, pySHACL, 모형, 기대) |
|---|---|---|---|---|---|---|
| 사례 plant | 4 | 28 | 98 | 27 ms | 0.07 s | 26, 26, 26, 26 |
| 사례 library | 1 | 23 | 50 | 23 ms | 0.03 s | 7, 7, 7, 7 |
| 사례 caffeine | 1 | 46 | 75 | 25 ms | 0.09 s | 18, 18, 18, 18 |
| 사례 slots | 1 | 9 | 45 | 24 ms | 0.04 s | 11, 11, 11, 11 |
| 사례 units | 1 | 8 | 41 | 24 ms | 0.03 s | 14, 14, 14, 14 |
| 사례 literals | 1 | 22 | 49 | 24 ms | 0.04 s | 20, 20, 20, 20 |
| 사례 paths | 1 | 13 | 32 | 23 ms | 0.02 s | 6, 6, 6, 6 |
| 사례 conditions | 1 | 14 | 38 | 23 ms | 0.04 s | 9, 9, 9, 9 |
| plant(Lean 데이터) | 4 | 28 | 34 | 28 ms | 0.03 s | 0, 0, 0 |
| library(Lean 데이터) | 1 | 23 | 16 | 24 ms | 0.01 s | 0, 0, 0 |
| caffeine(Lean 데이터) | 1 | 46 | 190 | 24 ms | 0.12 s | 0, 0, 0 |
| caffeine.ttl, caffeine.jsonld | 1 | 46 | 190 | 24~25 ms | 0.12 s | 0, 0, 0 |
| caffeine-invalid.ttl | 1 | 46 | 24 | 24 ms | 0.03 s | 8, 8, 8 |
| library.ttl, library.jsonld | 1 | 23 | 16 | 23~24 ms | 0.01 s | 0, 0, 0 |
| line3.trig, line3.jsonld | 4 | 28 | 34 | 26 ms | 0.03 s | 0, 0, 0 |
| 사례 same-supplier, lang-tag | | | | 21~22 ms | | 종료 코드 2 |

컴파일한 명령은 해석 실행(29~83 ms)보다 짧으며, 시간의 대부분은 프로세스 시작이다. 렌더링 삼중항은 사례 `plant`에서 69개(후보 1의 plant-slots)에서 98개로 증가하였다. `a11`과 관점 맥락 세 개의 데이터를 추가하였기 때문이다.

### 16.3 U7 규모의 측정

데이터는 사례 `caffeine.ttl`의 본문을 접두사 `ex:k<번호>_`로 2,200번 복제한 Turtle 파일(6.4 MB)이다. 개체 50,600개이며 사례의 위반을 모두 포함한다. 같은 방법의 ×100(개체 2,300개)도 측정하였다.

| 연산 | ×100 | ×2,200 |
|---|---|---|
| `shacl --view`(프로세스, 3회 중앙값) | 0.05 s | 0.79 s(0.77~0.82) |
| `check --json`(프로세스, 3회 중앙값) | 0.07 s | 1.19 s |
| 가져오기와 데이터셋 생성(1회) | 9 ms | 311 ms |
| `view`(3회 중앙값) | 1 ms 미만 | 6 ms |
| `dataProblems`(3회 중앙값) | 2 ms | 97 ms |
| `nodes`(3회 중앙값) | 1 ms | 39 ms |
| `render`(3회 중앙값) | 1 ms | 64 ms |
| `render`와 N-Triples 작성(3회 중앙값) | 10 ms | 306 ms |
| `check d`(3회 중앙값) | 9 ms | 279 ms |
| 렌더링 파일 | 6,015줄, 0.8 MB | 132,015줄, 17.9 MB |
| pySHACL `validate`(1회) | 7.9 s | 208.6 s |
| 행(leanonia, pySHACL) | 1,800, 1,800 | 39,600, 39,600 |

프로세스 안의 시간은 `m8drive bench`가 `IO.monoNanosNow`로 측정하였다. 결과의 크기를 측정 구간 안에서 계산하여 계산이 구간 밖으로 이동하지 않도록 하였다.

결론은 다음과 같다.

- 내보내기와 렌더링은 50,600개 개체에서 1 s 이하이며 `check`보다 짧다. U7의 규모에서 사용하기에 충분하다.
- `dataProblems`는 97 ms이며 `check d`의 약 1/3이다. 선형 검사이며, 정렬이나 이중 반복이 없다.
- pySHACL은 같은 데이터에서 약 3.5분이 소요된다. 사용자의 파이프라인에서 시간의 대부분은 pySHACL이다. AC-08의 사례는 작으므로 하네스의 pySHACL 시간은 실행마다 약 0.1 s 이하이다.
- 두 규모에서 pySHACL의 행이 leanonia의 행과 같았다.

## 17. 하네스의 형식

### 17.1 사례 파일(M8-1a)

`m8-samples/cases/`의 10개 파일을 `evals/cases/shacl/`로 복사한다. 끝 기준은 사례마다 `check --json`의 스키마 규칙 행이 기대 행과 같은 것이다. 검사기는 M2부터 있으므로 내보내기 없이 사례의 설계를 확인할 수 있다. 이 설계에서 8개 사례 모두 같음을 확인하였다(15.2절). 차이가 있으면 원인을 조사하며 출력을 기대 파일에 복사하지 않는다.

### 17.2 `ac-08`과 도구(M8-1b)

`ac-08`은 다음을 실행한다.

1. 예제 세 개의 Lean 데이터와 예제 입력 파일 일곱 개(`caffeine.ttl`, `caffeine.jsonld`, `caffeine-invalid.ttl`, `library.ttl`, `library.jsonld`, `line3.trig`, `line3.jsonld`): `<exe> shacl <tmp> --view [<file>]`, `<exe> check [<file>] --json`, `shacl_compare.py <tmp> --check <json>`. 기대 파일 없이 pySHACL과 leanonia를 비교한다.
2. `expected.json`의 행이 있는 사례 여덟 개: 위와 같으며 `--expected evals/cases/shacl/expected.json --case <사례>`를 추가한다. 예제 사례는 예제 실행 파일로, 형태 전용 사례는 `lake env lean --run evals/cases/shacl/Cases.lean <사례>`로 실행한다.
3. 거부 사례 두 개: `shacl <tmp>`의 종료 코드가 2이고, `<tmp>`에 파일이 없으며, 표준 오류에 `rule <규칙 이름>:`이 있는지 확인한다. 현재의 `cli`도 `shacl`을 사용법 오류(종료 코드 2)로 거부하므로, 규칙 이름의 확인이 없으면 구현 전에도 통과한다.

도구의 종료 코드가 0이면 그 실행은 통과이다. 1이면 차이 행을, 2면 오류 내용을 실패 사유로 기록한다. 위반이 있는 실행과 없는 실행이 모두 있는지 확인한다. 도구와 시험은 `tools/shacl_compare.py`와 `tools/tests/test_shacl_compare.py`로 복사한다. G4는 시험 15개를 포함한다.

`AC09_PARTS`의 4부를 `("SHACL agreement", ("ac09_shacl_agreement",))`로 수정한다. M8-1b가 끝나면 `ac-08`은 `shacl` 명령이 없으므로 사용법 오류(종료 코드 2)를, `ac-09`는 4부의 이름이 없음을 보고한다. G3은 `evals/Statements.lean`을 변경하지 않으므로 통과한다.

### 17.3 고정 문장(M8-4)

`evals/Statements.lean`에 11.5절의 `ac09_shacl_agreement`와 `ShaclLevel` 이름공간을 추가한다. 스케치의 `M8.Schema.problems`는 `Schema.problems`로 변경한다. 끝 기준은 G3 통과와 AC-09의 4부 모두가 표준 공리만 사용하는 것이다. 고정 문장을 M8-3 뒤에 추가하므로 모든 커밋에서 G3가 통과한다.

## 18. 작업 분할 (S11)

| 작업 | 새 모듈 | 변경하는 파일 | 끝 기준 |
|---|---|---|---|
| M8-1a 사례 | 없음 | `evals/cases/shacl/`의 `plant.trig`, `library.ttl`, `caffeine.ttl`, `Cases.lean`, `slots.ttl`, `units.ttl`, `literals.ttl`, `paths.ttl`, `conditions.ttl`, `expected.json`(10개) | 사례마다 `check --json`의 스키마 규칙 행이 기대 행과 같다 |
| M8-1b 도구와 하네스 | 없음 | `tools/shacl_compare.py`, `tools/tests/test_shacl_compare.py`, `evals/run.py`(3개) | G4가 통과하고, `ac-08`이 `shacl`이 명령이 아님을, `ac-09`가 4부가 없음을 보고한다 |
| M8-2 내보내기 | `Leanonia/Shacl.lean` | `Leanonia/Shacl.lean`, `Leanonia/Schema.lean`, `Leanonia/Cli.lean`, `Leanonia.lean`, `LeanoniaTest/Cli.lean`(5개) | AC-08이 통과하고 전체 하네스가 이전 기준을 유지한다 |
| M8-3 모형과 정리 | `Leanonia/ShaclAgree.lean` | `Leanonia/ShaclAgree.lean`, `Leanonia.lean`(2개) | `#print axioms Leanonia.Shacl.shacl_agreement`가 표준 공리만 출력하고 `evals/Statements.lean`이 컴파일된다 |
| M8-4 고정 문장 | 없음 | `evals/Statements.lean`(1개) | G3이 통과하고 AC-09가 4부 모두 통과한다 |

각 작업은 위임 한 번으로 수행한다. 작업별 세부는 다음과 같다.

- M8-1a. `m8-samples/cases/`를 복사한다. 실행 방법은 `expected.json`의 `run`에 있다.
- M8-1b. `m8-samples/tools/`의 두 파일을 복사하고 17.2절의 `ac_shacl`을 작성한다. venv가 없으면 기존 기준과 같이 `VENV_MISSING`으로 보고한다.
- M8-2. 1절의 모듈 대응에서 M8-2에 해당하는 선언을 이동한다. `Schema.problems`에 `quantityLists`의 행을 추가하므로 확인에서 전체 하네스를 실행한다. `LeanoniaTest/Cli.lean`은 사용법 줄을 수정하고 거부 스키마와 `twin`의 `#guard`를 추가한다. 예제 실행 파일은 변경하지 않는다.
- M8-3. 714~2394행의 증명과 모형, `SchemaOk`, `DataOk`를 이동한다. 증명이 사용하는 기존 보조정리는 `CheckSound.lean`의 `Check.Index.mem_cells_getD`, `Check.Index.mem_subjects_of_cell`, `mem_check_violations`와 `ViewFast.lean`의 `Util.mem_dedup`, `Util.dedup_eq_eraseDups`이다.
- M8-4. 17.3절과 같다.

M8-2는 계산과 출력을, M8-3은 증명만을 다루므로 M8-3이 지연되어도 AC-08은 완료된다. README, API 문서, 변경 내역은 M10에서 작성한다.

## 19. 이후 마일스톤에 미룬 결정

### 19.1 입력 파일에 대한 차이 (S10)

사용자가 내보낸 shape로 자신의 입력 파일을 pySHACL에서 검사하면 다음 경우에 검사기와 판정이 다르다. 표본은 `m8-samples/gaps/<이름>/`에 있다. 각 표본의 `predicted.json`은 실행 전에 작성한 예측이고, `observed.json`은 관찰한 결과이다. 실행은 네 가지이다. 렌더링과 입력 파일을 각각 `NORMALIZE_LITERALS = False`와 rdflib의 기본값(`True`)으로 검사하였다. 10개 표본 모두 네 실행에서 예측이 관찰과 같았다.

| 표본 | 스키마 | 차이 | 렌더링 | 입력 파일 | 기본 정규화 |
|---|---|---|---|---|---|
| `events` | 도서관 | 반납 사건이 종료한 `loan_1`이 입력 파일에 Loan으로 남아 있다 | 같음 | `book_1 item-one-loan` 추가 | 입력 파일만 다름 |
| `lexical-in` | literals | `sh:in`이 "007", "1", "05.34"를 7, true, 5.34와 다른 항으로 비교한다 | 같음 | 위반 3개 추가 | 같음 |
| `blank-unknowns` | slots | 공백 노드 알 수 없음 표시 두 개가 값 두 개가 된다 | 같음 | `batch-single` 추가 | 입력 파일만 다름 |
| `amounts` | units | "INF", "1e5", " 2.5"를 `sh:pattern`이 거부한다 | 같음 | 같음 | "1e5", " 2.5"의 위반 4개 누락 |
| `void-facts` | paths | 사실을 가진 미정 노드를 경로가 통과한다 | 같음 | `supplier-certified` 추가 | 입력 파일만 다름 |
| `normalisation` | literals | 기본 정규화가 시간대, 지수, 공백을 제거한다 | 같음 | 같음 | 위반 5개 누락 |
| `dates` | literals | 연도 1~9999 밖의 날짜를 rdflib이 읽지 못한다 | 위반 4개 추가 | 위반 4개 추가 | 위반 4개 추가 |
| `doubles` | units | rdflib이 double을 이진 부동소수점으로 비교한다 | 같음 | 1개 누락, 1개 추가 | 입력 파일만 다름 |
| `lang-tag` | lang-tag | rdflib이 언어 태그를 대소문자 구분 없이 비교한다 | 1개 누락 | 1개 누락 | 1개 누락 |
| `subclass` | conditions | 데이터의 `rdfs:subClassOf`가 `sh:targetClass`와 `sh:class`를 확장한다 | 같음 | `rated`, `pump-monitored` 추가 | 입력 파일만 다름 |

각 표본의 내용은 다음과 같다.

- `events`. 표본은 예제 파일 `examples/library/library.ttl`이다. pySHACL은 사건을 적용하지 않는다. 렌더링은 현재 상태이므로 같다.
- `lexical-in`. 렌더링은 정규 형식을 작성하므로 같다. 기본 정규화는 입력 파일도 정규 형식으로 변환하므로 같다.
- `blank-unknowns`. 검사기는 두 표시를 셀 하나로, 렌더링은 노드 하나로 작성한다.
- `amounts`. `sh:pattern`은 세 형식을 모두 거부한다(`NORMALIZE_LITERALS = False`). 기본 정규화는 "1e5"를 100000, " 2.5"를 2.5로 변환하여 패턴을 통과하게 한다. "INF"는 정규화 후에도 "INF"이므로 거부된다. 첫 수치가 double인 두 수치 수량(`g_twodouble`)은 렌더링과 입력 파일 모두에서 검사기와 같다.
- `void-facts`. 검사기의 경로는 미정에서 멈추고, 렌더링은 미정을 공백 노드로 작성한다. 입력 파일에서는 경로 `madeBy/certified`가 `ex:v_sup`의 사실에 도달한다. `shacl --view`는 이 데이터를 거부하지 않는다.
- `normalisation`. 시간대가 있는 날짜는 범위와 비교의 위반 2개가, "1e5"는 범위 위반이, " 2.5"는 범위와 `price-band` 위반이 누락된다. decimal의 자릿수("5.340")와 "+3"은 정규화와 무관하다.
- `dates`. 연도 10000, 0, -1의 날짜는 검사기에서 유효하지만 Python의 날짜 범위 밖이다. 렌더링도 같은 형식을 작성하므로 렌더링에서도 다르다. AC-08의 사례는 이러한 날짜를 사용하지 않는다.
- `doubles`. 렌더링은 수량의 수치를 decimal로 작성하므로 같다. 입력 파일에서 `100.0000000000000001`은 100으로, `1e-400`은 0으로 반올림된다.
- `lang-tag`. `shacl`은 이 스키마를 거부한다(종료 코드 2). 측정에는 거부하지 않은 내보내기를 사용하였다.
- `subclass`. 렌더링은 기록된 타입만 작성하고, 검사기는 스키마의 클래스만 사용한다.

### 19.2 M10의 README

README의 SHACL 내보내기 범위 절(AC-13)에 다음을 기록한다.

- 내보내는 것과 내보내지 않는 것. 맥락마다 스키마 규칙과 파생 규칙(자리, 일관성, 범위, 단위)을 내보낸다. 대응 규칙, 미정 보고, 사건 위반(SC5-2~4), 다른 관점의 어휘(SC5-5)는 내보내지 않는다(F17). 정의식으로 분류된 소속은 대상이 아니다(F18).
- 정리의 범위. 일치 정리는 `shacl --view`가 작성한 렌더링에 대한 것이다. pySHACL은 `inference="none"`과 `NORMALIZE_LITERALS = False`로 사용한다.
- 거부. 표시로 끝날 수 있는 단계 뒤의 역방향 경로, 언어 태그 문자열을 나열한 `oneOf`, 예약된 IRI와 규칙 이름, 파일 이름이 될 수 없는 맥락 이름은 `shacl`이 거부한다. `oneOf`의 수량은 `Schema.problems`가 거부한다. Lean 데이터에서 출력 후 다른 값으로 해석되는 리터럴은 `shacl --view`가 거부한다.
- 19.1절의 입력 파일 차이 10가지와 각각의 회피 방법. 사건이 있는 데이터는 `--view`의 렌더링을 사용하고, rdflib의 정규화를 끄고, 데이터에 `rdfs:subClassOf`를 넣지 않는다.

### 19.3 M9가 알아야 할 것

- M9의 질의가 경로를 사용하면 M2의 경로 타입(`Leanonia.Path`)을 사용한다. M8의 `Shacl.PropertyPath`는 내보내기 전용이며 질의와 공유하지 않는다.
- `Shacl.problems`의 거부는 `shacl` 명령에만 적용되므로, 역방향 경로를 가진 스키마에서도 질의 명령이 동작한다. `Schema.problems`는 M8에서 `oneOf`의 수량 검사만 추가하며, M1부터 계획된 금지이다.
- M8은 `Leanonia.Shacl` 이름공간에 `Node`, `Term`, `Triple`, `Shape`, `NamedShape`, `TargetDecl`, `PropertyPath`, `Blank`, `render`, `nodes`, `HasNode`를 추가한다. M9의 새 정의는 이 이름과 M7의 이름을 재사용하지 않는다.
- M9가 명령을 추가하면 `LeanoniaTest/Cli.lean`의 사용법 줄을 다시 수정한다. `shacl`의 사용법 줄은 `classify`와 `run` 사이에 있다.
