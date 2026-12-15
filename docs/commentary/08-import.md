# 8. 가져오기

이 장은 RDF, JSON-LD, CSVW 파일을 데이터셋으로 가져오는 과정을 설명한다. 모든 파일을 읽은 뒤 변환하는 이유, 가져오기가 보고하는 오류의 종류, 표준과 다르게 처리하는 항목, 무시한 입력의 경고를 다룬다(명세 SC3b, F16, SC5-1, SC5-9, SC5-10).

## 8.1 하나의 변환 경로

leanonia가 읽는 형식은 RDF의 네 형식(N-Triples, N-Quads, Turtle, TriG), JSON-LD 1.1, CSVW이며, 파일의 확장자가 형식을 정한다(명세 SC3b, F16). 가져오기는 두 단계로 구성된다.

1. 읽기. `Import.lean`의 `Import.read`가 모든 파일을 읽어 쿼드 배열 하나를 만든다. 읽기 함수는 형식마다 다르지만(`Turtle.lean`, `JsonLd.lean`, `Csvw.lean` 등), 결과는 모두 같은 쿼드 타입(`Rdf.Quad`)이다. 같은 쿼드는 한 번만 유지한다.
2. 변환. `Import.records`가 쿼드를 맥락별로 분류하고, 각 쿼드를 3장의 `Records` 항목으로 변환한다. 이후의 처리(`Records.build`, `Dataset.append`)는 Lean으로 작성한 데이터와 같다.

JSON-LD와 CSVW도 쿼드로 변환한 뒤 RDF와 같은 방식으로 처리한다(명세 F16). 형식마다 별도의 변환을 작성하면 같은 데이터의 검사 결과가 파일 형식에 따라 달라질 수 있다. 쿼드를 공통의 중간 결과로 두면 형식별 코드는 읽기 함수에 한정되고, 진단과 보고서는 한 경로에서 생성된다. `quads` 명령은 이 중간 결과를 N-Quads로 출력하며, 수용 기준 AC-03은 이 출력을 rdflib이 읽은 쿼드와 비교한다(m3 설계 3.5절).

변환의 결과가 `Records`이므로 가져온 데이터를 Lean으로 작성한 데이터와 직접 비교할 수 있다. `LeanoniaTest/Import.lean`의 `importsExample`은 예제의 TriG, JSON-LD, CSV, Turtle 파일을 가져온 기록이 각 예제의 `records`와 같음을 확인한다.

## 8.2 예제 데이터

다음은 README의 첫 사용 흐름에서 사용하는 데이터 파일이며, 수용 기준 AC-13이 빌드하고 실행하는 사용자 프로젝트(`evals/cases/consumer/`)의 파일이다. 스키마는 같은 폴더의 `Lab.lean`이다. 기본 맥락은 클래스 `run`과 속성 `label`, `temperature`를 선언하고, 관점 `chem`은 클래스 `reaction`과 속성 `product`를 선언한다.

<!-- src: evals/cases/consumer/data.trig -->
```trig
@prefix lab:  <http://example.org/lab#> .
@prefix chem: <http://example.org/lab/chem#> .
@prefix qudt: <http://qudt.org/schema/qudt/> .
@prefix unit: <http://qudt.org/vocab/unit/> .
@prefix hrdf: <http://example.org/hrdf-core#> .
@prefix ex:   <http://example.org/lab/data#> .

ex:run_1 a lab:Run ;
    lab:label "Run 1" ;
    lab:temperature [ qudt:numericValue 65.0 ; qudt:unit unit:DEG_C ] .

ex:run_2 a lab:Run ;
    lab:label "Run 2" ;
    lab:temprature [ qudt:numericValue 70.0 ; qudt:unit unit:DEG_C ] .

ex:run_3 a lab:Run ;
    lab:label "Run 3" ;
    lab:temperature [ qudt:numericValue 160.0 ; qudt:unit unit:DEG_C ] .

ex:product_1 a hrdf:Void .

GRAPH <http://example.org/lab/graph/chem> {
    ex:run_1 a chem:Reaction ;
        chem:product ex:product_1 .
}
```

이 파일의 각 부분은 다음과 같이 변환된다.

- `ex:run_1`의 `lab:temperature` 값은 `qudt:numericValue`와 `qudt:unit`을 가진 값 노드이다. 값 노드는 수량(`Literal.quantity`)이 되며, 수치 `65.0`은 정확한 십진수로 해석된다(명세 F20, D11).
- `ex:run_2`의 `lab:temprature`는 스키마에 없는 술어이므로 알 수 없는 어휘로 보고된다. `run_2`에는 `temperature` 자리의 값과 표시가 모두 없으므로 파생 규칙 `slot(temperature)`의 위반도 보고된다. 데이터의 오타 하나가 보고서의 두 행으로 나타난다.
- `ex:run_3`의 160.0 ℃는 규칙 `temperature-max`(150.0 ℃ 이하)를 위반한다.
- `ex:product_1 a hrdf:Void`는 `product_1`을 미정 노드로 선언한다. 이 선언은 기본 그래프에 있지만, `chem` 그래프의 `chem:product ex:product_1`도 미정 자리로 변환된다. 이 자리를 채운 사건이 없으므로 `check`는 이 자리를 보류 중인 미정 자리(`pending`)로 보고한다.
- `GRAPH <http://example.org/lab/graph/chem>`의 쿼드는 관점 `chem`으로 변환된다. 관점의 그래프 IRI는 `Lab.lean`의 `graphIri`가 정하며, 기본 그래프는 기본 맥락이다.

`lake exe lab check data.trig`는 위반이 있으므로 종료 코드 1을 반환한다. 기대 결과는 같은 폴더의 `expected.txt`에 있다.

## 8.3 모든 파일을 읽은 뒤 변환하는 이유

`Import.read`는 모든 입력 파일을 읽은 뒤에 변환을 시작한다. 이유는 두 가지다.

첫째, 자리 상태의 표시는 파일과 그래프의 경계를 넘어 적용된다. 변환 전에 `Import.lean`의 `Index.build`가 모든 파일과 그래프의 쿼드를 한 번 탐색하여 미정 노드(`hrdf:Void`), 알 수 없음 노드(`hrdf:Unknown`), 값 노드를 수집한다(m3 설계 4.3절). 따라서 한 파일에서 선언한 미정 노드를 다른 파일의 자리가 사용할 수 있고, 세 번째 파일의 사건이 그 자리를 채울 수 있다. 8.2절의 예제에서 기본 그래프의 미정 선언이 `chem` 그래프에 적용되는 것도 같은 처리이다. CSVW는 미정 노드를 선언할 수 없으므로, CSV의 열은 JSON-LD나 TriG 파일에서 선언한 미정 노드를 IRI로 참조한다(m4 설계 5.5절). 파일을 하나씩 변환하면, 다른 파일에서 선언한 미정 노드를 참조하는 자리는 채워진 자리로 변환된다.

둘째, 손상된 파일이 하나라도 있으면 검사하지 않는다(명세 SC5-9). 일부 파일만 읽은 결과로 검사하면 누락된 사실이 위반으로 보고되므로, 사용자는 구문 오류와 데이터의 문제를 구분할 수 없다. `Import.read`는 모든 파일을 읽으면서 파일마다 첫 오류를 수집하고, 오류가 하나라도 있으면 쿼드 대신 오류 목록을 반환한다. 명령은 손상된 모든 파일의 오류를 한 번에 출력하고 종료 코드 2로 끝나며, 위반 목록은 출력하지 않는다.

빈 노드의 범위는 파일이다. 읽기 함수가 입력 파일의 순서 번호를 이름 앞에 추가하므로(`_:f1.b`), 두 파일에 있는 같은 이름의 빈 노드는 서로 다른 노드이다(m3 설계 3.1절). 파일을 함께 읽어도 빈 노드는 파일 사이에서 결합되지 않는다.

## 8.4 오류의 종류

가져오기의 문제는 명령을 중단하는 읽기 오류, 표준 오류에 출력되는 경고, 보고서에 포함되는 진단과 위반으로 구분된다.

| 종류 | 예 | 결과 |
|---|---|---|
| 구문 오류(`syntax error`) | RDF, JSON, CSV의 문법 오류 | 종료 코드 2, 보고서 없음 |
| 해석할 수 없는 입력(`error`) | IRI가 아닌 JSON-LD 항 정의(`"p": "a/b:c"`), CSV 헤더의 불일치 | 종료 코드 2, 보고서 없음 |
| 지원하지 않는 기능(`not supported`) | 원격 JSON-LD 컨텍스트, `@import`, URL로 지정한 CSVW `tableSchema` | 종료 코드 2, 보고서 없음 |
| 무시한 입력(`warning`) | IRI로 확장되지 않는 JSON-LD 키, CSVW 메타데이터의 알 수 없는 속성, CSVW가 허용하지 않는 속성 값, leanonia가 적용하지 않는 CSVW 기능, 자료형에 맞지 않는 CSV 셀 | 표준 오류에 경고, 종료 코드와 표준 출력에 영향 없음 |
| 알 수 없는 어휘 | 스키마에 없는 타입, 술어, 그래프 IRI | 보고서의 별도 절, 종료 코드에 영향 없음 |
| 다른 관점의 어휘 | 다른 맥락이 선언한 클래스나 속성 | `vocabulary` 위반(6장) |
| H-RDF 구조의 오류 | `hrdf:fills`가 두 개인 사건, 리터럴인 `hrdf:ends` | `import` 위반 |
| 범위나 단위가 맞지 않는 값 | `"twelve"^^xsd:integer`, `unit:DEG_F`인 온도 | `range(p)`, `unit(p)` 위반 |

읽기 오류는 `<파일>:<줄>:<열>: <종류>: <내용>` 형식으로 표준 오류에 출력된다(m3 설계 3.4절, m4 설계 6.1절). 오류의 표시가 세 종류이므로 사용자는 수정할 대상을 구분할 수 있다. 구문 오류는 파일의 문법을 수정해야 하고, 해석할 수 없는 입력은 문서와 컨텍스트 또는 CSV와 메타데이터가 서로 일치하도록 수정해야 한다. 지원하지 않는 기능은 다른 표현으로 작성해야 하며, 원격 컨텍스트의 오류 문구는 컨텍스트를 문서 옆에 저장하도록 안내한다. 경고도 같은 형식이며 표시는 `warning`이다(`<파일>:<줄>:<열>: warning: <내용>`). 경고는 읽기 오류보다 먼저 출력되고 명령을 중단하지 않는다(8.6절).

알 수 없는 어휘는 검사를 중단하지 않고 보고서의 별도 절에 보고된다(명세 SC5-1). 지식 그래프에는 스키마가 다루지 않는 어휘가 흔하다. 예를 들어 카페인 예제의 RDF 자료에는 `rdfs:comment`를 포함하여 스키마가 선언하지 않은 술어 9개가 있다(m3 설계 6절). 알 수 없는 어휘만 있으면 종료 코드는 0이며, `--strict-vocabulary`를 지정하면 위반으로 보고된다. 스키마에 선언되지 않은 그래프 IRI도 알 수 없는 어휘이며, 그 그래프의 쿼드는 변환하지 않는다.

값은 가져오기 단계에서 거부하지 않는다. 알려진 속성의 값은 모두 `Stmt.raw`로 변환되고, 3장의 `Dataset.append`가 속성의 범위로 해석한다. 해석되지 않는 값은 misfit으로 저장되어 `range(p)` 위반으로 보고된다(명세 SC5-10). 자료형에 맞지 않는 CSV 셀은 경고와 함께 문자열 값으로 변환되며(명세 F16), 셀의 형식은 `Lexical.lean`의 `Lexical.wellFormed`가 판정한다. 문자열 `"twelve"`는 `integer` 범위로 해석되지 않으므로, 이 셀도 `range(p)` 위반으로 보고된다. 단위가 선언과 다른 수량은 단위를 환산하지 않고 `unit(p)` 위반으로 보고된다(명세 SC5-8). 따라서 가져온 값의 형식은 Lean으로 작성한 데이터와 같은 규칙으로 판정된다.

## 8.5 표준과 다르게 처리하는 항목

가져오기는 다음 세 항목에서 JSON-LD 1.1과 CSVW의 정의와 다르게 동작한다.

- `xsd:decimal`로 강제 변환한 JSON 수에 지수가 없으면 작성한 숫자를 유지한다(`"79.9"^^xsd:decimal`). JSON-LD 1.1은 `"7.99E1"^^xsd:decimal`을 생성하며, 이 형식은 `xsd:decimal`의 어휘 공간에 속하지 않으므로 `range(p)` 위반이 된다. 표준대로 처리하면 소수가 있는 측정값을 JSON 수로 작성할 수 없다(m4 설계 4.3절).
- CSV 셀의 형식은 `boolean`, `integer`, `decimal`, `date`, 실수 자료형(`number`, `double`, `float`)과 이 자료형을 `base`로 가진 자료형에서만 검사한다. 그 밖의 자료형(`dateTime`, `time`, `int` 등)의 셀은 형식에 맞지 않아도 선언한 자료형을 유지한다(m11 설계 6.2절).
- CSVW의 자료형 제약 10종, `transformations`, `foreignKeys`는 적용하지 않고 경고한다. 자료형 제약은 `format`, `length`, `minLength`, `maxLength`, `minimum`, `maximum`, `minInclusive`, `maxInclusive`, `minExclusive`, `maxExclusive`이다. 제약을 위반한 셀은 선언한 자료형을 유지하며, 가져오기는 이 셀을 보고하지 않는다. CSVW는 이 셀을 문자열로 해석한다(W3C test 204). 비교와 같은 규칙이 스키마에 있으면 `check`가 이 값을 위반으로 보고한다. `format`을 적용하지 않으므로 셀은 자료형의 표준 형식으로 해석된다. `"format": "Y|N"`인 불리언 열의 `Y`는 경고와 함께 문자열이 된다(m12 설계 6절).

첫 항목은 rdflib 7.6.0과 같은 값을 읽기 위해 사용자가 선택한 예외이며, README의 `Assumed behaviour` 절에 기록한 가정이다(명세 F16). 나머지 두 항목도 사용자가 결정하였다. 셀의 형식 검사는 일곱 자료형으로 제한하고(명세 결정 기록 12), 자료형 제약과 두 기능은 적용하지 않고 경고한다(보완 Q12).

CSVW 메타데이터에서 정의된 속성에 CSVW가 허용하지 않는 값이 있으면 CSVW와 같이 경고하고 기본값을 사용하며, 기본값이 없는 속성은 지정하지 않은 것으로 처리한다(보완 Q10, 8.6절). 다음 여섯 항목 가운데 다섯 항목은 CSVW와 다른 처리이며, 둘째 항목은 W3C 시험이 확인하지 않는 leanonia의 해석이다(m12 설계 5절, 11절).

- 상속 속성은 열부터 바깥 수준의 순서로 조회하며, 값을 결정한 수준에서 조회를 종료한다. 따라서 그보다 바깥 수준의 잘못된 값은 경고하지 않는다. 예를 들어 모든 열에 `lang`이 있으면 표의 `"lang": 1`은 경고하지 않는다. CSVW는 모든 잘못된 값에 경고를 요구한다.
- 기본값이 있는 상속 속성의 잘못된 값은 그 수준에서 기본값이 되며, 바깥 수준의 값은 그 수준에 적용되지 않는다. 이는 leanonia의 해석이다. W3C의 잘못된 값 시험(040~049)은 바깥 수준의 값을 포함하지 않으므로, 이 해석과 바깥 수준의 값을 적용하는 해석을 구분하지 않는다.
- 방언의 `"encoding": "foo"`는 `not supported` 오류이다. CSVW는 경고하고 파일을 UTF-8로 해석한다(W3C test062). leanonia는 WHATWG 인코딩 표 가운데 UTF-8의 이름표 6개(`utf-8`, `utf8` 등)만 가지므로, 알 수 없는 이름(`foo`)과 읽지 않는 실제 인코딩 이름(`latin1`)을 구분할 수 없다.
- 문자열이 아닌 `@id`는 지정하지 않은 것으로 처리하며, 이러한 `@id`를 가진 자료형은 `base`의 IRI를 사용한다. CSVW는 이 값을 빈 링크로 해석하며, 그 IRI는 메타데이터 파일의 URL이 된다.
- 언어 태그(`lang`의 값과 `titles` 언어 맵의 키)는 BCP 47의 형태만 검사하며 등록부는 확인하지 않는다. 따라서 `english`는 언어 태그로 허용된다.
- 값을 대체한 뒤 열이 없는 스키마(`"columns": {"name": "id"}`)는 오류 `the table schema has no columns`로 보고한다. CSVW는 표를 읽고 열을 `_col.<n>`으로 명명한다.

이 밖에 다음 항목이 표준의 일부를 제한한다.

- 원격 JSON-LD 컨텍스트는 읽지 않는다. leanonia는 네트워크를 사용하지 않으므로(명세 I1), 컨텍스트를 문서 옆에 저장하고 상대 경로로 참조한다.
- 수량은 QUDT 값 노드 형식만 지원한다(명세 F20). 수치와 단위를 별도의 진술로 기록하는 OBI 방식은 수량으로 해석하지 않는다. 카페인 예제의 원자료는 OBI 방식이므로, 개발 도구 `tools/caffeine_data.py`가 값 노드 형식으로 한 번 변환하여 `examples/caffeine/`에 기록하였다(m3 설계 6절, Q2).
- CSVW의 `required`, `primaryKey`, `rowTitles`는 값을 확인하지만 셀에는 적용하지 않는다. 필수 값의 누락은 스키마의 자리(`slot(p)`)와 규칙이 위반으로 보고한다. 이를 읽기 오류로 처리하면 위반 목록 없이 종료하므로 다른 위반의 보고도 출력되지 않는다.
- `--context <IRI>`는 CSV 파일 뒤에만 허용한다. CSVW는 그래프 이름을 표현하지 않으므로 명령줄에서 맥락을 지정하며, TriG, N-Quads, JSON-LD는 파일 안에 그래프 이름을 작성한다.
- RDF 1.2 구문은 읽지 않는다. `@base`가 없는 상대 IRI는 파일의 위치를 기준으로 해석한다(RFC 3986 5.1.3절).

`not supported` 오류로 보고하는 기능의 현재 목록은 README의 `Input formats` 절에 있으며, 처음 설계한 JSON-LD와 CSVW의 지원 범위는 m4 설계 4.2절과 5.2절에 있다. 지원하지 않는 기능을 무시하고 진행하면 사용자가 알 수 없는 방식으로 쿼드가 누락되므로, 사용한 위치에서 `not supported` 오류로 보고한다. CSVW의 항목을 오류와 경고로 구분하는 기준은 명세 F16이다. 인코딩, 방언 값, URL로 지정한 `tableSchema`처럼 데이터를 읽는 방법을 바꾸는 항목은 `not supported` 오류이다. 값의 검사나 다른 출력에만 관련된 항목(자료형 제약, `foreignKeys`, `transformations`)은 경고이다.

## 8.6 무시한 입력의 경고

가져오기의 변환은 JSON-LD 1.1과 CSVW의 처리를 따른다(명세 F16). JSON-LD 1.1은 IRI로 확장되지 않는 키와 `@language`만 가진 맵(`"ex:p": {"@language": "en"}`)을 RDF에서 제외한다. 노드 객체에 있는 `@language`, `@direction`, `@vocab` 같은 키워드도 RDF 변환에서 무시한다. CSVW는 메타데이터의 알 수 없는 속성을 무시하고, 자료형에 맞지 않는 CSV 셀을 문자열 값으로 변환한다. JSON-LD 1.1은 제외한 키를 보고하지 않으므로, `temprature` 같은 오타가 있으면 그 속성의 값이 경고 없이 RDF에서 제외된다. 검사기는 그 자리를 표시 없이 누락된 자리(`slot(p)`)로 보고하지만, 사용자는 보고서만으로 원인을 확인할 수 없다.

따라서 leanonia는 무시한 입력마다 파일과 위치를 포함한 경고를 표준 오류에 출력한다(명세의 가정 "F16 무시한 입력의 경고"). CSVW는 알 수 없는 속성에 경고를 요구하고, 허용하지 않는 속성 값에도 경고와 기본값을 요구한다. leanonia는 나머지 경우와 적용하지 않는 CSVW 기능에도 같은 방법을 사용한다. 다음은 키의 오타(`inspecter`)와 JSON-LD에 없는 키워드(`@comment`)가 있는 시험 사례를 읽은 결과이다. 표준 출력은 파일로 전달하였다.

```text
$ lake exe plant quads evals/cases/import/jsonld/dropped.jsonld > dropped.nq
evals/cases/import/jsonld/dropped.jsonld:15:3: warning: ignored the key "inspecter": it does not expand to an IRI (define it in the context or set @vocab)
evals/cases/import/jsonld/dropped.jsonld:16:3: warning: ignored the key "@comment": it has the form of a keyword, and JSON-LD has no keyword @comment
```

경고는 표준 출력과 종료 코드를 변경하지 않는다. 따라서 `check --json`의 출력은 경고가 있어도 유효한 JSON이며, 무시한 키만 다른 두 입력은 같은 보고서와 같은 종료 코드를 가진다.

### 경고의 소유자

경고 배열의 소유자는 파서 실행마다 하나인 `Reader`이다(m11 설계 3.2절). `Rdf.lean`의 `Reader`는 파서의 상태이며, `warnings` 필드가 그 실행의 경고를 저장한다. 파서 안에서 경고를 기록하는 함수는 `warnAt` 하나이다.

<!-- src: Leanonia/Rdf.lean#warn-at -->
```lean
def warnAt (pos : Nat) (key message : String) : Parse Unit := do
  let r ← get
  unless warned r.warnings r.path key do
    let (line, column) := lineColumn r.src pos
    set { r with warnings := r.warnings.push { file := r.path, line, column, key, message } }
```

`warnAt`은 오류를 생성하는 `failWith`와 같이 현재의 원본(`src`)과 경로(`path`)로 줄과 열을 계산한다. 경고는 상태(`Reader`의 `warnings`)에 추가되므로 파서는 다음 입력을 계속 읽는다. 파서의 실행은 `runParse`가 `Warned` 구조체(경고 배열과 결과)로 반환한다. `EStateM`은 오류가 발생한 경우에도 상태를 반환하므로, 오류로 중단된 읽기의 경고도 보존된다.

여러 실행의 경고는 `Import.lean`의 `Import.read`만 통합한다. CSV 파일 하나를 읽으면 메타데이터의 실행과 CSV의 실행이 각각 경고 배열을 반환하며, `Import.read`는 모든 파일의 배열을 하나로 통합한다. 다른 함수는 경고 배열에 기록하지 않으므로, 경고의 중복과 순서는 `warnAt`과 `Import.read`에서만 판정된다.

### 파일마다 한 번

같은 파일의 같은 키는 한 번 경고한다(명세의 가정). 키는 JSON-LD의 키나 항, CSVW의 속성 이름, CSV 셀의 열 이름이다. 따라서 형식에 맞지 않는 셀은 열마다 파일에서 한 번 경고되며, 이름이 같은 항과 키는 하나의 키로 판정된다. CSVW가 허용하지 않는 값과 leanonia가 적용하지 않는 CSVW 기능의 경고는 `required in a column`과 같은 `<속성> in <위치>`를 키로 사용한다(m12 설계 3.2절). 따라서 이 경고는 속성과 위치마다 파일에서 한 번 출력되며, 열 30개에 같은 잘못된 값이 있어도 경고는 하나이다. 두 열의 잘못된 값이 서로 달라도(`"titles": ["id", 1]`과 `"titles": 5`) 첫 값만 경고된다. `@language`만 가진 맵의 경고는 키워드 `@language`를 키로 사용하므로 파일에서 한 번 출력된다. JSON-LD 키워드는 무시되는 키가 아니며 항으로 정의할 수도 없으므로, 다른 경고는 이 키를 사용하지 않는다. 노드 객체에서 무시한 키워드의 경고는 `<키워드> in a node object`를 키로 사용하므로 키워드마다 파일에서 한 번 출력된다. 이 키는 `@language`만 가진 맵의 키와 다르므로, 같은 파일에서 두 경고가 각각 출력된다. 다른 경고가 이 키를 사용하려면 JSON 키나 항의 이름이 공백을 포함한 이 문자열과 같아야 한다. JSON 키에는 제한이 없으므로 키워드가 아닌 키로는 이 경우를 제외할 수 없으며, 키워드 `@language` 자체는 `@language`만 가진 맵의 경고가 사용한다. 유지되는 경고는 처음 발생한 경고이다.

이 판정은 두 곳에서 수행된다. 파서 안에서는 `warnAt`이 `warned`로 확인하며, 이 확인은 위치 계산(`lineColumn`)보다 먼저 수행된다. 큰 파일에서 같은 키가 반복되어도 줄과 열은 키마다 한 번 계산된다. 여러 실행 사이에서는 `Import.read`가 같은 조건의 `addWarning`으로 확인한다. 두 CSV 파일이 같은 `csv-metadata.json`을 사용하여도 메타데이터의 경고는 한 번 출력된다(m11 설계 3.3절).

### 트리플을 생성하지 않는 JSON-LD 키

JSON-LD 키의 판정은 `JsonLd.lean`의 `expandKey`가 담당한다.

<!-- src: Leanonia/JsonLd.lean#expand-key -->
```lean
inductive Key where
  | keyword (k : String)
  | property (iri : String) (d : Definition)
  | nullTerm
  | dropped (reason : String)

def expandKey (ctx : Context) (key : String) : Key :=
  match expandIri ctx key true false, ctx.terms.get? key with
  | none, some _ => .nullTerm
  | none, none => .dropped s!"it has the form of a keyword, and JSON-LD has no keyword {key}"
  | some i, d =>
    if isKeyword i then .keyword i
    else if i.contains ':' then .property i (d.getD { iri := some i })
    else .dropped "it does not expand to an IRI (define it in the context or set @vocab)"
```

`expandKey`는 위치를 받지 않는 순수 함수이며, 경고 여부를 결과의 생성자로 구분한다. `nullTerm`은 맥락에서 null로 정의한 항이다. 맥락이 키의 제외를 요청한 것이므로 경고하지 않는다. `dropped`는 키워드 형태의 키와 콜론이 없는 결과이며 경고의 이유를 포함한다. 호출하는 `entries`는 `dropped`에서 `warnAt`을 호출하고, 그 키의 값은 처리하지 않는다(JSON-LD 1.1 확장 알고리즘 13.3단계).

콜론을 포함한 결과는 `property`가 되며, 빈 노드(`_:rel`)와 절대 IRI가 아닌 결과(`a/b:c`)도 이에 해당한다. JSON-LD 1.1은 이러한 키를 확장 단계에서 유지하고 RDF 변환에서 트리플을 생성하지 않는다. 따라서 값에 있는 노드 객체의 트리플은 생성된다. `entries`는 이 키에 경고를 기록하고, `property`는 값을 변환한 뒤 이 키의 트리플만 생성하지 않는다. rdflib 7.6.0은 빈 노드로 확장되는 키의 값을 처리하지 않으므로 출력이 다르며, 이 차이는 README에 기록하였다(m11 설계 4절).

### CSVW 메타데이터의 잘못된 값

CSVW 메타데이터 어휘 4절은 허용되지 않는 속성 값에 대해 두 가지 처리를 정한다. 기본값이 있는 속성은 경고하고 기본값을 사용한다. 기본값이 없는 속성은 경고하고 그 속성을 지정하지 않은 것으로 처리한다("behave as if the property had not been specified"). leanonia는 이 두 문장을 따른다(명세 F16, 보완 Q10).

두 처리는 상속 속성에서 결과가 다르다. `lang`, `datatype`, `null` 같은 상속 속성 11개는 열, 스키마, 표, 표 그룹의 순서로 조회된다. 기본값을 사용하면 잘못된 값이 있는 수준에서 조회가 종료되고, 지정하지 않은 것으로 처리하면 다음 수준의 조회가 계속된다. 따라서 4절의 규칙은 값을 읽는 함수에 두지 않고 상속 속성을 조회하는 함수에 둔다(m12 설계 3.1절).

- 열의 `"lang": 1`과 스키마의 `"lang": "en"`. `lang`의 기본값은 `"und"`이다. 열의 값이 허용되지 않으므로 열은 `"und"`를 지정한 것과 같고, 스키마의 `"en"`은 이 열에 적용되지 않는다. 이 열의 셀은 언어 태그가 없는 문자열이 된다.
- 열의 `"datatype": "foo"`와 표의 `"datatype": "integer"`. `datatype`에는 기본값이 없다. 열의 값은 경고와 함께 제외되고 다음 수준의 조회가 계속되므로, 표의 `integer`가 적용된다.

두 처리는 `Csvw.lean`의 조회 함수 `valueOr`와 `valueOrAbsent`가 담당한다.

<!-- src: Leanonia/Csvw.lean#csvw-lookup -->
```lean
def valueOr {α : Type} (levels : List Level) (key : String) (default : α) (shown : String)
    (read : Reader α) : Parse α := do
  return (← valueOrEmpty levels key default shown read).getD default

def valueOrAbsent {α : Type} (levels : List Level) (key : String) (read : Reader α) :
    Parse (Option α) :=
  levels.findSomeM? fun l => do
    let some x := Json.get? l.fields key | return none
    match ← read l.place x with
    | .ok a => return some a
    | .error reason =>
      warnValue x.pos key l.place .absent reason
      return none
```

`levels`는 안쪽 수준부터 나열한 수준(`Level`)의 목록이다. 각 수준은 메타데이터의 객체 하나와 경고에 사용하는 위치 이름(`place`)을 가진다. `read`는 속성마다 정의한 읽기 함수(`Reader`)이며, CSVW가 허용하는 값은 `.ok`로, 허용하지 않는 값은 경고의 이유와 함께 `.error`로 반환한다.

`valueOr`가 사용하는 `valueOrEmpty`는 키가 있는 첫 수준의 값을 읽는다. 그 값이 허용되지 않으면 경고하고 인수로 받은 값을 반환하며, `valueOr`는 이 인수로 기본값(`default`)을 전달한다. 키가 있는 수준이 없으면 `getD`가 기본값을 반환한다. `valueOrAbsent`는 `findSomeM?`으로 수준을 차례로 조회한다. 허용되지 않는 값은 경고한 뒤 `none`을 반환하므로 다음 수준의 조회가 계속된다. 결과를 결정하는 수준은 `valueOr`에서 키가 있는 첫 수준이고, `valueOrAbsent`에서 허용되는 값이 있는 첫 수준이다.

두 함수는 결과를 결정한 수준보다 바깥 수준을 읽지 않는다. 따라서 안쪽 수준의 값이 사용되면 바깥 수준의 잘못된 값은 경고하지 않으며, 이 처리는 CSVW와 다르다(8.5절). 대신 사용하지 않는 바깥 수준의 값(해석할 수 없는 URI 템플릿 등)이 새 오류를 발생시키지 않는다(m12 설계 11절).

방언의 속성은 상속 속성이 아니며, 같은 속성에서 세 가지 결과가 나온다. `"quoteChar": true`는 CSVW가 허용하지 않는 값이므로 경고하고 기본값을 사용한다. `"quoteChar": "'"`는 CSVW가 허용하지만 leanonia가 읽을 수 없는 값이므로 `not supported` 오류이다. 순수 함수 `dialectValue`가 속성과 값마다 결과를 분류하고 `dialectOf`의 반복문이 그 결과를 처리하므로, 방언의 규칙은 한 함수에서 확인할 수 있다(m12 설계 3.3절). 두 속성의 관계도 `dialectValue`가 판정한다. CSVW는 `headerRowCount`가 있으면 `header`를 무시하고, `trim`이 있으면 `skipInitialSpace`를 무시한다. `dialectOf`는 방언 객체에 키가 있는지를 확인하는 함수 `provided`를 `dialectValue`에 전달하므로, 결과는 속성의 순서와 관계없다(m12 설계 15절).

### 맥락 파일 안의 위치

맥락 파일에서 발생한 경고는 맥락 파일의 경로와 위치를 가진다. `Rdf.lean`의 `within`은 맥락 파일을 처리하는 동안 `src`와 `path`를 맥락 파일로 바꾸고, 처리를 완료하면 `src`, `path`, `pos`만 복원한다. `warnings`는 복원하지 않으므로 맥락 파일의 경고는 문서의 경고와 같은 배열에 유지된다. `warnAt`은 현재의 `path`를 기록하므로 위치는 맥락 파일을 기준으로 한다.

```text
$ lake exe plant quads LeanoniaTest/data/jsonld/warned.jsonld
LeanoniaTest/data/jsonld/context/warned.jsonld:4:5: warning: ignored the term "@note": it has the form of a keyword
LeanoniaTest/data/jsonld/warned.jsonld:5:3: warning: ignored the key "temprature": it does not expand to an IRI (define it in the context or set @vocab)
<http://example.org/a> <http://example.org/label> "A" .
```

첫 줄은 맥락 파일에서 키워드 형태로 정의한 항(`@note`)의 경고이며, 둘째 줄은 문서의 키에 대한 경고이다. 마지막 줄은 표준 출력이다.

### 표준 오류의 순서

`Import.read`는 모든 파일을 읽은 뒤 `byPosition`으로 경고를 정렬한다. 경고는 파일별로 분류되며, 파일은 첫 경고가 기록된 순서로, 파일 안의 경고는 줄과 열의 순서로 정렬된다. `Cli.lean`의 `readInput`은 경고를 모두 출력한 뒤 읽기 오류를 출력한다. 파일을 읽는 여섯 명령(`check`, `classify`, `quads`, `run`, `query`, `shacl --view`)이 이 함수를 사용하므로 출력 순서는 명령마다 같다.

종료 코드 2로 종료하는 경우에도 경고를 출력한다. 메타데이터의 오타가 뒤따르는 오류의 원인인 경우가 많기 때문이다(m11 설계 3.5절). 다음은 `tableSchema`를 `tableschema`로 작성한 메타데이터를 읽은 결과이며, 종료 코드는 2이다.

```text
$ lake exe plant check t.csv
t.csv-metadata.json:4:3: warning: ignored the property "tableschema" in a table: CSVW does not define it there
t.csv-metadata.json:1:1: error: the table has no tableSchema
```

경고 메시지의 줄바꿈 문자는 `Warning.show`가 `\n`과 `\r`로 표시하므로, 여러 줄로 된 CSV 셀도 경고 한 줄이 된다.
