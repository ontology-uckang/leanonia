# M12 CSVW 메타데이터의 잘못된 값과 적용하지 않는 기능 설계

## 1. 범위

M12는 보완 인터뷰 2의 결정을 구현한다. 근거는 명세 F16, 가정 "F16 무시한 입력의 경고", 첫 공개 버전의 결정(보완 Q13), 수용 기준 AC-03, AC-10, AC-13이다. 이 문서는 M12-1(하네스 사례), M12-2(적용하지 않는 기능), M12-3(잘못된 값), M12-4(문서)의 설계이다.

코드 스케치는 `m12-sketch.lean`이다. 1479271의 라이브러리 위에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m12-sketch.lean`으로 확인한다. 스케치의 정의는 `Leanonia/Csvw.lean`에서 같은 이름의 정의를 대체한다. 파일 끝의 `#guard` 39개는 8절의 시험이며 모두 통과한다.

변경하는 동작은 다음과 같다.

| 입력 | 현재 | M12 이후 |
|---|---|---|
| CSVW가 허용하지 않는 속성 값(`"required": "yes"`) | 오류, 종료 코드 2 | 경고, 기본값을 사용하거나 지정하지 않은 것으로 처리 |
| `transformations`, `foreignKeys`, 자료형 제약 10종 | `not supported`, 종료 코드 2 | 경고, 적용하지 않음 |
| leanonia가 사용하지 않는 속성의 허용되지 않는 값(`"textDirection": "forwards"`) | 경고 없이 통과 | 경고 |
| CHANGELOG | `Unreleased` 절과 `0.1.0` 절 | `0.1.0` 절 하나 |

현재 시험 가운데 결과가 바뀌는 것은 `LeanoniaTest/Csvw.lean`의 507, 584, 588, 595, 606행의 다섯 개이다. 저장소의 CSV 파일과 메타데이터 41쌍(예제, 하네스 사례, 시험 자료, 설계 표본)은 현재 함수와 스케치에서 같은 경고, 쿼드, 오류를 생성한다(스케치로 측정).

## 2. 사용 예

M12-1의 하네스 사례(8.3절)를 읽으면 다음과 같이 출력된다. 종료 코드는 0이며 표준 출력은 쿼드 7개이다.

```text
$ lake exe plant quads evals/cases/import/csvw/invalid.csv > invalid.nq
evals/cases/import/csvw/invalid.csv-metadata.json:4:3: warning: ignored the property "transformations" in a table: leanonia does not apply transformations
evals/cases/import/csvw/invalid.csv-metadata.json:6:20: warning: read the property "textDirection" in a table as "inherit": it must be "ltr", "rtl", "auto", or "inherit", found "forwards"
evals/cases/import/csvw/invalid.csv-metadata.json:7:25: warning: read the property "header" in a dialect as true: it must be true or false, found "yes"
evals/cases/import/csvw/invalid.csv-metadata.json:7:44: warning: read the property "skipRows" in a dialect as 0: it must be a whole number, found -1
evals/cases/import/csvw/invalid.csv-metadata.json:7:56: warning: read the property "trim" in a dialect as true: it must be true, false, "true", "false", "start", or "end", found 1
evals/cases/import/csvw/invalid.csv-metadata.json:10:13: warning: read the property "lang" in a table schema as "und": "en_US" is not a language tag
evals/cases/import/csvw/invalid.csv-metadata.json:11:5: warning: ignored the property "foreignKeys" in a table schema: leanonia does not check foreign keys
evals/cases/import/csvw/invalid.csv-metadata.json:14:50: warning: read the property "required" in a column as false: it must be true or false, found "yes"
evals/cases/import/csvw/invalid.csv-metadata.json:15:59: warning: ignored an item of the property "titles" in a column: it must be a string, found 1
evals/cases/import/csvw/invalid.csv-metadata.json:18:40: warning: ignored the property "maximum" in a datatype: leanonia does not check datatype constraints
evals/cases/import/csvw/invalid.csv-metadata.json:20:87: warning: ignored an item of the property "null" in a column: it must be a string, found 0
evals/cases/import/csvw/invalid.csv-metadata.json:21:26: warning: read the property "suppressOutput" in a column as false: it must be true or false, found "no"
```

경고의 문구는 세 형식이다. M11과 같이 수행한 처리를 먼저 기록하고, 콜론 뒤에 이유를 기록한다.

| 처리 | 문구 | 위치 |
|---|---|---|
| 기본값이나 빈 값으로 대체함 | `read the property "<p>" in <place> as <shown>: <reason>` | 값 |
| 지정하지 않은 것으로 처리함, 적용하지 않음(Q12) | `ignored the property "<p>" in <place>: <reason>` | 값, Q12는 속성 이름 |
| 배열의 항목이나 언어 맵의 항목을 제외함 | `ignored an item of the property "<p>" in <place>: <reason>` | 항목, 언어 맵의 키 |

`<reason>`은 대부분 `it must be <허용하는 값>, found <작성한 값>`이다. 작성한 값은 수를 작성한 그대로, 문자열을 따옴표와 함께, 불리언을 `true`나 `false`로, 그 밖의 값을 종류(`an array`, `an object`, `null`)로 표시한다. M11의 오류 문구(`found a string`)와 달리 값을 표시하는 이유는 `"yes"`와 `"no"`처럼 값 자체가 수정할 대상이기 때문이다.

## 3. 구조

### 3.1 읽기 함수와 세 조회 함수

CSVW 메타데이터 어휘 4절은 허용되지 않는 값에 대해 두 가지 처리를 정한다. 기본값이 있는 속성은 경고하고 기본값을 사용하며, 기본값이 없는 속성은 경고하고 지정하지 않은 것으로 처리한다. 상속 속성 11개는 열, 스키마, 표, 표 그룹의 순서로 조회되므로 두 처리는 조회 결과가 다르다. 따라서 4절의 규칙은 값을 읽는 함수가 아니라 조회하는 함수에 둔다.

```lean
structure Level where            -- 메타데이터의 객체 하나와 경고에 사용하는 위치 이름
  place : String                 -- "a table group", "a table", "a table schema", "a column", ...
  fields : Fields
abbrev Reader (α : Type) := (place : String) → Json → Parse (Except String α)
```

읽기 함수(`Reader`)의 세 결과가 세 분류에 대응한다. `.ok`는 CSVW가 허용하는 값, `.error reason`은 허용하지 않는 값(경고)이다. `Parse`의 예외는 허용되지만 leanonia가 읽을 수 없는 값(`not supported`)과 leanonia의 제한(`error`)이다. 따라서 어떤 값이 어느 분류에 속하는지는 속성마다 읽기 함수 하나에서 결정된다. 위치 인수는 배열의 항목을 제외하는 `nullsOf`와 `titlesOf`가 경고에 사용한다.

| 함수 | 반환 | 허용되지 않는 값 | 키가 없는 경우 | 근거 |
|---|---|---|---|---|
| `valueOr levels key default shown read` | `α` | 경고, `default` | `default` | 4절, 기본값이 있는 속성 |
| `valueOrAbsent levels key read` | `Option α` | 경고, 다음 수준을 조회 | `none` | 4절, 기본값이 없는 속성 |
| `valueOrEmpty levels key empty shown read` | `Option α` | 경고, `some empty` | `none` | 5.1절, 템플릿, 객체, 배열 |

`valueOr`와 `valueOrEmpty`는 키가 있는 첫 수준이 결과를 결정하고, `valueOrAbsent`는 유효한 값이 있는 첫 수준이 결정한다. 두 조회 방식의 차이가 4절의 두 문장의 차이이다. 기본값과 그 JSON 표기(`shown`)는 호출하는 곳에 한 번 기록된다.

- 열의 `"lang": 1`과 스키마의 `"lang": "en"`. `valueOr`는 열의 값을 읽고, 값이 허용되지 않으므로 기본값 `"und"`를 사용한다. 열은 `"und"`를 지정한 것과 같으므로 스키마의 `"en"`은 적용되지 않으며, 셀은 언어 태그가 없는 문자열이 된다. 명세 F16의 "경고하고 기본값을 사용한다"를 그 수준에 적용한 결과이다.
- 열의 `"datatype": "foo"`와 표의 `"datatype": "integer"`. `valueOrAbsent`는 열의 값을 경고와 함께 제외하고 다음 수준을 조회하므로 표의 `integer`가 적용된다. 4절의 "behave as if the property had not been specified"에 해당한다.
- URI 템플릿은 5.1.3절에 따라 빈 문자열로 대체되며, 빈 문자열은 지정한 값이므로 바깥 수준의 값보다 우선한다. 빈 템플릿은 표의 URL로 확장된다(W3C test047~049).

### 3.2 경고의 문구와 키

```lean
inductive Fallback where | replaced (shown : String) | absent | dropped
def warnValue (pos : Nat) (key place : String) (fallback : Fallback) (reason : String) :
    Parse Unit
```

M12의 경고는 모두 `warnValue`가 기록한다. 문구와 키의 형식은 이 함수 하나에 있으므로, 호출하는 곳은 위치, 속성, 처리, 이유만 지정한다. M11의 `ignoreAt`과 함께 메타데이터의 경고를 기록하는 함수는 두 개이다.

키는 `<p> in <place>`(예: `required in a column`)이다. 같은 속성과 위치의 문제는 파일마다 한 번 경고한다(명세의 가정 "같은 키는 파일마다 한 번"). 열 30개에 `"required": "yes"`가 있으면 경고는 하나이며, 표와 열의 잘못된 `lang`은 경고 두 개이다. 표의 값은 열마다 조회되지만 키가 같으므로 한 번 출력된다. 대체, 제외, 항목 제외는 같은 키를 사용한다.

M11의 키는 메타데이터의 속성 이름과 CSV 셀의 열 이름이다. 새 키는 공백과 `in a`를 포함하므로 M11의 키와 실제로는 일치하지 않는다. 작성자가 정의되지 않은 속성을 `"required in a column"`으로 명명한 경우에만 일치하며, JSON-LD 키워드의 키(`<키워드> in a node object`)가 해설 8.6절에서 수용한 것과 같은 위험이다. 열 이름의 키는 CSV 파일의 경고이므로 파일 단위의 판정에서도 메타데이터의 키와 구분된다. 따라서 열의 `transformations`(M11), 표의 `transformations`(Q12), 표 그룹의 `transformations`(Q12)는 세 경고가 된다.

### 3.3 방언

방언은 같은 속성에서 세 결과가 나온다. `"quoteChar": true`는 허용되지 않는 값(경고, 기본값), `"quoteChar": "'"`는 허용되지만 leanonia가 읽을 수 없는 값(`not supported`), `"quoteChar": "\""`는 leanonia가 읽는 값이다. 순수 함수 `dialectValue`가 속성과 값마다 결과를 분류하고, `dialectOf`의 반복문이 그 결과를 처리한다. 속성마다 세 결과의 분기가 인접하므로 규칙을 한 곳에서 확인할 수 있다(`JsonLd.expandKey`와 `Key`의 형태).

```lean
inductive DialectValue where
  | read (d : Dialect)                        -- leanonia가 읽는 값
  | invalid (default expected : String)       -- CSVW가 허용하지 않는 값: 경고하고 기본값
  | unsupported (message : String)            -- CSVW가 허용하고 leanonia가 읽을 수 없는 값
  | undefined                                 -- 방언에 정의되지 않은 속성(M11의 경고)
def dialectValue (d : Dialect) (k : String) (x : Json) : DialectValue
```

`Dialect`의 필드 초기값은 CSVW의 기본값과 같으므로, 허용되지 않는 값은 필드를 변경하지 않는다. 방언이 문자열이면 방언 설명의 URL이므로 `not supported: a dialect given by URL; write the dialect inline`이다(현재 오류 `a dialect must be an object`). `tableSchema`의 URL과 같은 형식이다.

| 속성 | 기본값 | 읽는 값 | `not supported` | 허용되지 않는 값 |
|---|---|---|---|---|
| `commentPrefix` | `"#"` | 문자열 | 없음 | 문자열이 아님 |
| `delimiter` | `","` | 1바이트 문자열 | 다른 문자열(현재는 오류 `the delimiter must be one ASCII character`) | 문자열이 아님 |
| `doubleQuote` | `true` | `true` | `false` | 불리언이 아님 |
| `encoding` | `"utf-8"` | UTF-8의 이름표 6개(`utf-8`, `utf8` 등, 15절) | 다른 문자열(`"foo"` 포함, 문구 유지) | 문자열이 아님 |
| `header` | `true` | 불리언(`headerRowCount`가 있으면 무시, 15절) | 없음 | 불리언이 아님 |
| `headerRowCount` | `1` | `0`, `1` | 2 이상의 정수 | 0 이상의 정수가 아님 |
| `lineTerminators` | `["\r\n", "\n"]` | 기본값과 같은 배열 | 다른 문자열, 문자열 배열 | 문자열이나 문자열 배열이 아님 |
| `quoteChar` | `"\""` | `"\""` | 다른 문자열, `null` | 문자열이나 `null`이 아님 |
| `skipBlankRows` | `false` | 불리언(빈 줄은 항상 제외) | 없음 | 불리언이 아님 |
| `skipColumns` | `0` | `0` | 1 이상의 정수 | 0 이상의 정수가 아님 |
| `skipInitialSpace` | `false` | `false`(`trim`을 false로 설정), `trim`이 있으면 불리언(무시, 15절) | `trim`이 없는 `true` | 불리언이 아님 |
| `skipRows` | `0` | 0 이상의 정수 | 없음 | 0 이상의 정수가 아님 |
| `trim` | `true` | 불리언, `"true"`, `"false"` | `"start"`, `"end"`(현재는 오류 `trim must be true or false`) | 그 밖의 값 |

기본값과 같은 값(`"skipColumns": 0`, `"skipInitialSpace": false`, 기본값과 같은 `lineTerminators`, `"trim": "false"`)은 허용한다. leanonia가 그 값대로 읽기 때문이며, 모든 방언 속성을 기록하는 도구가 생성한 메타데이터도 읽을 수 있다. 방언의 `@id`는 다른 객체의 `@id`와 같이 3.4절의 방법으로 확인한다.

### 3.4 leanonia가 사용하지 않는 속성

명세 F16은 "CSVW 메타데이터에서 정의된 속성에 허용되지 않는 값이 있으면 CSVW와 같이 경고하고 기본값을 사용한다"이다. 보완 인터뷰의 질문도 W3C test040~044를 근거로 제시하였으며, test042는 leanonia가 사용하지 않는 `textDirection`의 시험이다. 따라서 사용하지 않는 속성의 값도 같은 조회 함수로 확인하고 결과는 사용하지 않는다(`discard`).

| 속성 | 위치 | 확인하는 곳 | 허용되지 않는 값의 처리 | W3C |
|---|---|---|---|---|
| `@id` | 표 그룹, 표, 스키마, 열, 방언 | 각 객체 | 지정하지 않은 것으로 처리 | 102 |
| `notes` | 표 그룹, 표 | `tableOf` | `[]` | 없음(5.1절 배열 속성) |
| `tableDirection` | 표 그룹, 표 | `tableOf`, 표와 표 그룹의 순서로 조회 | `"auto"` | 없음 |
| `textDirection` | 상속 속성 | `column` | `"inherit"` | 042 |
| `primaryKey`, `rowTitles` | 스키마 | `tableOf`, 열을 읽은 뒤 | 지정하지 않은 것으로 처리 | 105 |
| `skipBlankRows` | 방언 | `dialectValue` | `false` | 067 |

`primaryKey`와 `rowTitles`는 열 참조 속성이다. 값이 열 이름이나 열 이름의 배열이 아니거나, 빈 배열이거나(15절), 이름이 이 표의 열에 없으면 허용되지 않는 값이다. 열 이름은 `name`이 없으면 제목에서 만든 이름이다. `@id`는 5.1.2절의 링크 속성이며 CSVW는 문자열이 아닌 값을 빈 링크로 해석한다. leanonia는 자료형의 `@id`(4절)와 같은 규칙을 적용하여 지정하지 않은 것으로 처리한다. 사용하지 않는 `@id`는 어느 처리에서도 출력이 같으므로, 모든 `@id`에 규칙 하나를 사용한다.

`@type`은 확인하지 않는다. 잘못된 `@type`은 CSVW가 오류를 요구하는 입력(`NegativeRdfTest` 083~088)이며 M12의 범위가 아니다.

### 3.5 변경하는 Lean 이름

모두 `Leanonia.Csvw`의 이름이며 `docs/api`의 색인에는 없다. `tableFor`, `quads`, `Table`, `Column`, `Dialect`의 시그니처는 변경하지 않으므로 `Import.lean`과 변환 부분(셀의 처리)은 변경하지 않는다.

- 추가. `Level`, `Reader`, `Fallback`, `warnValue`, `foundValue`, `mustBe`, `valueOrEmpty`, `valueOr`, `valueOrAbsent`, 읽기 함수(`flagOf`, `textOf`, `oneOf`, `langOf`, `separatorOf`, `nullsOf`, `titlesOf`, `nameOf`, `templateOf`, `builtInOf`, `datatypeIdOf`, `datatypeOf`, `dialectOf`, `schemaOf`, `arrayOf`, `columnRefsOf`), `listed`, `isLanguageTag`, `stringItems`, `isVarName`, `parsedTemplate`, `stringDatatype`, `constraints`, `unappliedTransformations`, `DialectValue`, `dialectValue`, `isWholeNumber`, `isLineTerminators`, `unitShape`.
- 변경. `checkKeys`(세 번째 인수가 이름과 이유의 쌍 목록), `column`(`List Level`과 `Fields`를 받음), `datatypeOf`와 `dialectOf`(`Reader`), `tableOf`, `describe`, `parseVar`(`isVarName` 사용).
- 삭제. `inherited`, `strings`, 현재의 `templateOf`.

Lean의 정의는 `private`가 아니므로 추가한 이름은 모두 모듈의 공개 이름이다. 호출하는 곳에 필요한 것은 세 조회 함수와 `Reader`이며, 문구, 키, 상속 조회는 그 뒤에 있다. `Csvw.lean`은 572행에서 약 770행이 된다(스케치 기준 추정). `Json.boolOf`와 `Json.items`는 `JsonLd.lean`과 시험이 사용하므로 유지한다.

## 4. 속성별 규칙

R, A, D는 2절의 세 문구(대체, 지정하지 않은 것으로 처리, 항목 제외)이다. 키는 모두 `<p> in <place>`이다.

| 속성 | 위치 | 허용되지 않는 값 | 처리 | 이유 문구 | W3C |
|---|---|---|---|---|---|
| `aboutUrl`, `propertyUrl`, `valueUrl` | 상속 | 문자열이 아님 | R `""`, 바깥 수준보다 우선 | `it must be a string, found <v>` | 047~049 |
| `datatype` | 상속 | 문자열이나 객체가 아님 | A, 바깥 수준, 없으면 `string` | `it must be a string or an object, found <v>` | 없음(5.1절) |
| | | 기본 제공 이름이 아닌 문자열 | A | `"<s>" is not a built-in datatype` | 046, 150, 238 |
| `default` | 상속 | 문자열이 아님 | R `""` | `it must be a string, found <v>` | 045 |
| `lang` | 상속 | 문자열이 아님, 언어 태그의 형태가 아님 | R `"und"`, 언어 태그 없음 | `"<s>" is not a language tag` | 041 |
| `null` | 상속 | 문자열이나 배열이 아님 | R `""` | `it must be a string or an array, found <v>` | 040 |
| | | 문자열이 아닌 배열 항목 | D | `it must be a string, found <v>` | 266 |
| `ordered`, `required` | 상속 | 불리언이 아님 | R `false` | `it must be true or false, found <v>` | 044 |
| `separator` | 상속 | 문자열이나 `null`이 아님 | R `null` | `it must be a string or null, found <v>` | 043 |
| `textDirection` | 상속 | 네 값이 아님 | R `"inherit"` | `it must be "ltr", "rtl", "auto", or "inherit", found <v>` | 042 |
| `name` | 열 | 문자열이 아님 | A, 첫 제목에서 이름, 없으면 `_col.<n>` | `it must be a string, found <v>` | 114, 129 |
| | | URI 템플릿의 변수 이름이 아님 | A | `"<s>" is not a URI template variable name` | 130 |
| | | `_`로 시작함 | A | `"<s>" starts with "_", which CSVW reserves` | 131 |
| `titles` | 열 | 문자열, 배열, 객체가 아님 | R `[]` | `it must be a string, an array, or an object, found <v>` | 111 |
| | | 문자열이 아닌 항목 | D | `it must be a string, found <v>` | 110, 112 |
| | | 언어 태그가 아닌 언어 맵의 키 | D | `"<tag>" is not a language tag` | 109 |
| | | 문자열이나 배열이 아닌 언어 맵의 값 | D | `it must be a string or an array, found <v>` | 없음 |
| `virtual`, `suppressOutput` | 열(`suppressOutput`은 표도) | 불리언이 아님 | R `false` | `it must be true or false, found <v>` | 113, 115 |
| `tableSchema` | 표, 표 그룹 | 문자열이나 객체가 아님 | R `{}`, 뒤에 열이 없다는 오류 | `it must be an object, found <v>` | 107 |
| `dialect` | 표, 표 그룹 | 문자열이나 객체가 아님 | R `{}`, 기본 방언 | `it must be an object, found <v>` | 106 |
| `columns` | 스키마 | 배열이 아님 | R `[]`, 뒤에 열이 없다는 오류 | `it must be an array, found <v>` | 100 |
| | | 객체가 아닌 항목 | D, 남은 열의 번호를 다시 매김 | `it must be an object, found <v>` | 없음(5.1.1절) |
| `tables` | 표 그룹 | 객체가 아닌 항목 | D | `it must be an object, found <v>` | 없음(5.1.1절) |
| `base` | 자료형 | 문자열이 아님, 기본 제공 이름이 아님 | R `"string"` | `datatype`과 같음 | 151 |
| `@id` | 자료형 | 문자열이 아님 | A, `base`의 IRI | `it must be a string, found <v>` | 없음 |
| `@id` | 그 밖의 객체 | 문자열이 아님 | A | `it must be a string, found <v>` | 102 |
| `notes` | 표, 표 그룹 | 배열이 아님 | R `[]` | `it must be an array, found <v>` | 없음 |
| `tableDirection` | 표, 표 그룹 | 세 값이 아님 | R `"auto"` | `it must be "rtl", "ltr", or "auto", found <v>` | 없음 |
| `primaryKey`, `rowTitles` | 스키마 | 열 이름이나 그 배열이 아님 | A | `it must be a column name or an array of column names, found <v>` | 없음 |
| | | 이 표의 열 이름이 아님 | A | `"<s>" is not the name of a column` | 105 |
| | | 빈 배열(15절) | A | `an empty array names no column` | 없음 |
| 방언 13종 | 방언 | 3.3절 | R 기본값 | `it must be <허용하는 값>, found <v>` | 059~072 |

`lang`의 `"und"`는 대소문자와 관계없이 작성한 경우에도 언어 태그가 없는 문자열이 된다. 현재는 `"x"@und`를 생성한다. CSVW의 기본값이 `"und"`이고 기본값의 결과가 태그 없는 문자열(test041)이므로, 같은 값은 같은 결과를 가져야 한다. 언어 태그의 형태는 BCP 47의 구문이다. 첫 부표는 영문자 2~8자이거나 사적 용도와 예전 등록 태그의 `x`, `i`이고, 나머지 부표는 영문자나 숫자 1~8자이다. 등록부는 확인하지 않는다.

열 이름(`name`)은 URI 템플릿의 변수 이름이어야 한다. leanonia는 RFC 6570 2.3절의 varname 규칙으로 판정하며(15절), `parseVar`와 `nameOf`는 `isVarName` 하나를 사용한다. 점으로 구분한 각 부분은 비어 있지 않으며, ASCII 영문자, 숫자, `_`, 그리고 `%`와 16진 숫자 2개로 구성된다. 따라서 `"온도"` 같은 비ASCII 이름은 경고와 함께 무시되고, 첫 제목을 퍼센트 인코딩한 이름(`%EC%98%A8%EB%8F%84`)이 사용된다. 제목도 같으면 기본 술어의 IRI는 현재와 같고, 제목이 없으면 이름은 `_col.<n>`이 된다.

## 5. 오류로 유지하는 항목

- CSVW가 요구하는 오류(`NegativeRdfTest`). leanonia가 보고하는 것은 074(이 CSV를 기술하는 표가 없음), 089와 090(`the table has no url`), 098(`tables must be an array`), 103(`url must be a string`), 133(가상 열 뒤의 일반 열), 274(`@context` 객체의 다른 속성)이다. 243, 244, 267 가운데 `_:`로 시작하는 자료형 `@id`는 절대 IRI가 아니라는 오류로 보고된다. 077~082(다른 객체의 `_:` `@id`), 083~088(`@type`), 128(중복 열 이름), 134~146(공통 속성의 JSON-LD 형식), 기본 제공 자료형의 URL인 자료형 `@id`는 현재와 같이 검사하지 않는다. 외래 키와 자료형 제약의 오류(104, 108, 199~201, 216~227, 251~253, 261, 271, 272)는 Q12에 따라 검사하지 않는다.
- leanonia의 제한(`error`). `tableSchema`가 없는 표, 열이 없는 스키마, `qudt:unit`의 형식, 자료형의 상대 `@id`, 해석할 수 없는 URI 템플릿 문자열, 헤더와 열의 불일치이다. 열이 없는지는 열을 읽은 뒤 한 번 확인한다. 따라서 `columns`가 없는 경우, 배열이 아니어서 `[]`로 대체한 경우, `[]`를 작성한 경우, 모든 항목을 제외한 경우가 같은 오류 `the table schema has no columns`가 된다(현재 `[]`는 헤더 오류). `tableSchema`와 `columns`의 허용되지 않는 값은 대체한 뒤 이 제한에 도달하므로 경고와 오류가 함께 출력된다. CSVW는 이 경우 열을 `_col.<n>`으로 명명한다.
- 허용되지만 leanonia가 읽을 수 없는 값(`not supported`). URL로 지정한 `tableSchema`(문구 유지)와 방언, 3.3절 표의 `not supported` 열이다.

M12가 변경하는 문구와 동작은 다음과 같으며, 그 밖의 경고와 오류 문구는 동일하다.

- 경고로 바뀌는 오류. `unknown datatype "<n>"`, `a datatype must be a name or an object`, CSVW 속성의 `<what> must be true or false, found <k>`와 `<what> must be a string, found <k>`(`url`과 `@base`, `qudt:unit`의 템플릿은 제외), `a column must be an object, found <k>`, `a table must be an object`, `tableSchema must be an object`, `columns must be an array`, `a dialect must be an object`(문자열은 `not supported`), `skipRows must be a whole number`, Q12의 `not supported: the property "<k>" in <place>`, 허용되지 않는 종류의 방언 값에 대한 `not supported: this value of the dialect property "<k>"`.
- 종류가 바뀌는 오류. `error: the delimiter must be one ASCII character`와 `trim`의 `"start"`, `"end"`에 대한 `error: trim must be true or false`가 `not supported: this value of the dialect property "<k>"`가 된다.
- 새 `not supported`. `a dialect given by URL; write the dialect inline`.
- 오류에서 허용으로 바뀌는 값. `"skipColumns": 0`, `"skipInitialSpace": false`, 기본값과 같은 `lineTerminators`, `"trim": "true"`와 `"false"`.
- 현재 경고 없이 읽던 값 가운데 바뀌는 것. 변수 이름이 아니거나 `_`로 시작하는 열 `name`, 태그의 형태가 아닌 `lang`(`"en_US"`)과 `"und"`, `"null": null`과 `"titles": null`, leanonia가 사용하지 않는 속성의 허용되지 않는 값(3.4절)이다. 저장소의 CSV 41쌍에는 해당하는 입력이 없다.

## 6. 적용하지 않는 기능(Q12)

키는 `<p> in <place>`이고 위치는 속성 이름이다. 값은 읽지 않으므로 값의 형태와 관계없이 같은 경고이다(W3C 095, 097, 099, 101). 다른 위치의 `transformations`와 `foreignKeys`는 M11과 같이 정의되지 않은 속성으로 경고한다. 이름과 이유는 `checkKeys`와 `datatypeOf`가 받는 쌍 목록(`unappliedTransformations`, `constraints`, 스키마의 `foreignKeys`)에 한 번 기록된다.

| 속성 | 위치 | 문구 |
|---|---|---|
| `transformations` | 표 그룹, 표 | `ignored the property "transformations" in <place>: leanonia does not apply transformations` |
| `foreignKeys` | 스키마 | `ignored the property "foreignKeys" in a table schema: leanonia does not check foreign keys` |
| `length`, `minLength`, `maxLength`, `minimum`, `maximum`, `minInclusive`, `maxInclusive`, `minExclusive`, `maxExclusive` | 자료형 | `ignored the property "<p>" in a datatype: leanonia does not check datatype constraints` |
| `format` | 자료형 | `ignored the property "format" in a datatype: leanonia reads each cell in the standard form of its datatype` |

`format`을 적용하지 않으면 셀은 자료형의 표준 형식으로 해석된다. `"format": "Y|N"`인 불리언 열의 `Y`는 문자열과 셀 경고가 되고(CSVW는 `true`), `"dd.MM.yyyy"`인 날짜 열의 `15.12.2026`은 문자열이 된다. 따라서 `format`에는 별도의 이유 문구를 사용한다. 셀의 형식 검사는 현재의 7개 자료형과 그 자료형을 `base`로 가진 자료형에 한정한다(명세 결정 기록 12).

## 7. 작업 분할

| 작업 | 파일 | 규모(추정) | 완료 기준 |
|---|---|---|---|
| M12-1 하네스 | `evals/cases/import/csvw/invalid.csv`, `invalid.csv-metadata.json`, `evals/expected/import/csvw/invalid.nq` | 파일 3개 | `--only ac-03`에서 invalid 사례만 실패 |
| M12-2 적용하지 않는 기능 | `Csvw.lean`(`Fallback`, `warnValue`, `constraints`, `unappliedTransformations`, `checkKeys`, 현재 `datatypeOf`의 반복문), `LeanoniaTest/Csvw.lean`(`convert`의 정렬, 도우미, 시험 3개 변경과 Q12 시험) | 코드 약 30행, 시험 약 40행 | `lake build`, `LeanoniaTest` |
| M12-3a 잘못된 값 | `Csvw.lean`(`Level`, `Reader`, `foundValue`, `mustBe`, 세 조회 함수, 읽기 함수, `column`, `tableOf`, `describe`, `parseVar`, 방언 외의 사용하지 않는 속성), 시험 2개 변경과 방언 외의 새 시험 | 코드 약 270행으로 약 140행 대체, 시험 약 170행 | `lake build`, `LeanoniaTest` |
| M12-3b 방언 | `Csvw.lean`(`DialectValue`, `dialectValue`, `isWholeNumber`, `isLineTerminators`, `dialectOf`를 `Reader`로, `tableOf`의 방언 조회), 방언 시험 | 코드 약 70행으로 28행 대체, 시험 약 60행 | `--only ac-03` 전체 통과 |
| M12-4 문서 | 9절 | | AC-13, kolint A 0 B 0 |
| M12-5 기준선 | 전체 하네스, 새 복제의 빌드 | | 점수 100.00 |

M12-3은 둘로 분할한다. 방언은 같은 속성에서 세 결과가 나오는 별도의 규칙이며, 3a의 조회 함수 없이도 검토할 수 있다. 3a는 `tableOf`의 방언 읽기를 현재와 같이 유지하고, 3b가 `valueOr [tableLevel, groupLevel] "dialect" {} "{}" dialectOf`로 변경한다. M12-2는 `Fallback`의 세 생성자를 모두 정의하여 3a가 `warnValue`를 변경하지 않도록 한다. 세 작업은 같은 두 파일을 변경하므로 순서대로 수행한다.

## 8. 시험 계획

`LeanoniaTest/Csvw.lean`의 `convert`(6행)는 메타데이터의 경고를 `Rdf.byPosition`으로 정렬한다. 명령줄과 같은 순서이므로 시험은 사용자가 보는 결과를 기록하며, 현재 시험 가운데 이 변경으로 바뀌는 것은 없다. 도우미 `replaced`, `absent`, `dropped`, `notBool`, `m`을 `notValid`(23행) 뒤에 추가한다. 스케치의 끝에 같은 도우미와 시험이 있다.

### 8.1 변경하는 시험

| 행 | 현재 | 변경 |
|---|---|---|
| 507~509 | `unknown datatype "decimals"` 오류 | `datatype`의 A 경고(2:76)와 문자열 쿼드 2개 |
| 584~586 | `required must be true or false` 오류 | `required`의 R 경고(2:58)와 `idLine` |
| 588~590 | `transformations`의 `not supported` | Q12 경고(2:3)와 `idLine` |
| 595~598 | `foreignKeys`의 `not supported` | Q12 경고(2:48)와 `idLine` |
| 606~608 | `minimum`의 `not supported` | Q12 경고(2:77)와 `"1"^^xsd:integer` |

나머지 시험은 변경하지 않으며 스케치에서 통과한다. 599~602(URL로 지정한 스키마), 603~605(`latin1`), 609~616(`quoteChar`, `headerRowCount: 2`)은 오류로 유지된다.

### 8.2 새 시험

616행 뒤(`notes` 시험 앞)에 추가한다. 입력과 기대 결과는 스케치의 `#guard`와 같다.

| 계열 | 입력 | 확인하는 것 |
|---|---|---|
| 불리언(113, 115) | 열의 `suppressOutput`, `virtual`이 `"foo"` | 기본값 `false` |
| `lang`(041) | 스키마 `"en"`, 열 `1`, `"UND"`, `"x-plant"`, 표의 `"notavalidlanguagetag"` | 기본값이 바깥 수준보다 우선, `"und"`는 대소문자와 관계없이 태그 없음, 사적 용도 태그 |
| `datatype`(046, 150, 238) | 표 `integer`, 열 `"foo"`와 `1`, `anySimpleType`, 절대 URL | 바깥 수준 적용, 키마다 경고 하나 |
| 자료형 객체(151) | `base: "foo"`, `@id: 1` | `string`, `base`의 IRI |
| `null`(040, 266) | 스키마 `["-", 0]`, 열 `true` | 항목 제외, 열의 기본값이 스키마보다 우선 |
| `default`, `separator`, `ordered`(043~045) | 열 하나 | 세 기본값 |
| URI 템플릿(047~049) | 스키마의 세 템플릿이 `true` | 주어, 술어, 목적어가 표의 URL |
| `name`(114, 129~131) | `1`, `"_GID"`, `"G I D"`, `"_id"`, `"온도"` | 제목에서 만든 이름, 키마다 경고 하나 |
| `titles`(109~112) | `1`, 언어 맵의 잘못된 키와 항목 | `[]`, 항목 제외 뒤의 헤더 불일치 |
| 항목 | `columns`의 `1`과 `{}`, `tables`의 `1` | 항목 제외, `_col.1` |
| 객체와 배열(107, 100) | `tableSchema: 1`, 객체인 `columns`, `columns: []` | 경고 뒤 `the table schema has no columns` |
| 사용하지 않는 속성(042, 102, 105) | 표의 `@id`, `notes`, `tableDirection`, `textDirection`, 스키마의 `@id`, `primaryKey`, `rowTitles`, 열의 `@id` | 경고 8개, 쿼드 변화 없음 |
| 키 | 표의 `ordered`, 두 열의 `required`, 열의 `lang` | 속성과 위치마다 경고 하나 |
| 방언(059~072, 106) | `dialect: 1`, 13개 속성의 잘못된 값과 `@id` | 기본 방언 |
| 방언의 기본값 | `skipColumns: 0` 등 9개 | 경고 없음, `trim: "false"` 적용 |
| 방언의 `not supported` | `trim: "start"`, `delimiter: "\|\|"`, `lineTerminators: "\n"`, `skipColumns: 1`, `encoding: "foo"`, 방언 URL | 오류 문구 |
| Q12 | 두 열의 `minimum`, `format`, `maximum`, `"format": "Y\|N"`, 세 수준의 `transformations` | 이름과 위치마다 경고 하나, 셀 경고, M11 키와 Q12 키의 공존 |

`LeanoniaTest/Cli.lean`에는 시험을 추가하지 않는다. M12는 경고의 출력 경로를 변경하지 않으며, 경고와 오류의 순서와 종료 코드는 M11의 `misspelled`, `malformed` 시험이 확인한다. M12-1 사례가 `quads`의 종료 코드 0과 쿼드를 확인한다.

### 8.3 하네스 사례(M12-1)

AC-03의 CSVW 사례 `invalid`를 추가한다. `evals/run.py`는 변경하지 않으며, 사례는 종료 코드 0과 기대 쿼드의 일치를 요구한다. 기대 쿼드는 아래의 규칙에서 유도하였고, 스케치의 출력과 일치함을 확인하였다. 구현 전에는 4:3의 `not supported`(종료 코드 2)로 실패한다. 파일은 아래와 같이 작성하며, 줄바꿈은 LF이다.

`evals/cases/import/csvw/invalid.csv`:

```text
id,failure mode,parts replaced,downtime
anomaly_61,  belt slip  ,2,1.5
anomaly_62,motor overheat,6,-
```

`evals/cases/import/csvw/invalid.csv-metadata.json`:

```json
{
  "@context": "http://www.w3.org/ns/csvw",
  "url": "invalid.csv",
  "transformations": [{"url": "repairs.xsl", "targetFormat": "http://www.w3.org/1999/xhtml",
                       "scriptFormat": "http://www.w3.org/1999/XSL/Transform"}],
  "textDirection": "forwards",
  "dialect": {"header": "yes", "skipRows": -1, "trim": 1},
  "tableSchema": {
    "aboutUrl": "http://example.org/plant/data#{id}",
    "lang": "en_US",
    "foreignKeys": [{"columnReference": "id",
                     "reference": {"resource": "anomalies.csv", "columnReference": "id"}}],
    "columns": [
      {"name": "id", "titles": "id", "required": "yes", "suppressOutput": true},
      {"name": "failure_mode", "titles": ["failure mode", 1],
       "propertyUrl": "http://example.org/plant/maintenance#failureMode"},
      {"name": "parts_replaced", "titles": "parts replaced",
       "datatype": {"base": "integer", "maximum": 4},
       "propertyUrl": "http://example.org/plant/maintenance#partsReplaced"},
      {"name": "downtime", "titles": "downtime", "datatype": "decimal", "null": ["-", 0],
       "suppressOutput": "no",
       "propertyUrl": "http://example.org/plant/maintenance#downtimeHours"},
      {"virtual": true, "propertyUrl": "rdf:type",
       "valueUrl": "http://example.org/plant/maintenance#Failure"}
    ]
  }
}
```

| 메타데이터의 값 | 규칙 | 기대 결과에 나타나는 것 |
|---|---|---|
| 표의 `transformations` | Q12 | 쿼드 변화 없음 |
| 표의 `textDirection: "forwards"` | 사용하지 않는 속성, `"inherit"` | 쿼드 변화 없음 |
| 방언의 `header: "yes"`, `skipRows: -1` | 기본값 `true`, `0` | 첫 줄이 헤더 |
| 방언의 `trim: 1` | 기본값 `true` | `"  belt slip  "`이 `"belt slip"` |
| 스키마의 `lang: "en_US"` | `"und"` | 고장 형태에 언어 태그 없음 |
| 스키마의 `foreignKeys` | Q12 | 쿼드 변화 없음 |
| `id` 열의 `required: "yes"` | `false` | 쿼드 변화 없음 |
| 고장 형태 열의 `titles: ["failure mode", 1]` | `1` 제외 | 헤더 일치 |
| 부품 열의 `{"base": "integer", "maximum": 4}` | Q12 | `"6"^^xsd:integer`(제약 위반을 검출하지 않음) |
| 정지 시간 열의 `null: ["-", 0]` | `0` 제외 | `-`는 null이므로 두 번째 행의 정지 시간 쿼드 없음 |
| 정지 시간 열의 `suppressOutput: "no"` | `false` | 첫 번째 행의 `downtimeHours` 쿼드 출력 |

`evals/expected/import/csvw/invalid.nq`:

```text
<http://example.org/plant/data#anomaly_61> <http://example.org/plant/maintenance#failureMode> "belt slip" .
<http://example.org/plant/data#anomaly_61> <http://example.org/plant/maintenance#partsReplaced> "2"^^<http://www.w3.org/2001/XMLSchema#integer> .
<http://example.org/plant/data#anomaly_61> <http://example.org/plant/maintenance#downtimeHours> "1.5"^^<http://www.w3.org/2001/XMLSchema#decimal> .
<http://example.org/plant/data#anomaly_61> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/plant/maintenance#Failure> .
<http://example.org/plant/data#anomaly_62> <http://example.org/plant/maintenance#failureMode> "motor overheat" .
<http://example.org/plant/data#anomaly_62> <http://example.org/plant/maintenance#partsReplaced> "6"^^<http://www.w3.org/2001/XMLSchema#integer> .
<http://example.org/plant/data#anomaly_62> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/plant/maintenance#Failure> .
```

모든 IRI는 절대 IRI이다. 하네스의 표 URL은 컴퓨터마다 다른 파일 IRI이기 때문이다. 이 사례의 결과는 13절의 미결 질문 1에 대한 답과 관계없다. 잘못된 `lang`이 스키마에 있고 바깥 수준에는 `lang`이 없기 때문이다.

## 9. 문서 수정 목록(M12-4)

- README.md 434행. `not supported` 항목에서 `transformations`, `foreignKeys`, 제약 10종을 삭제한다. 방언 목록을 3.3절의 `not supported` 열로 수정하고, URL로 지정한 방언을 추가한다. 기본값과 같은 방언 값은 읽는다고 기록한다.
- README.md 442행. "잘못된 값은 오류이다"를 삭제하고 남은 차이를 기록한다. 안쪽 수준의 값이 우선하여 사용되지 않는 잘못된 값은 경고하지 않음, `"encoding": "foo"`, 문자열이 아닌 `@id`(자료형은 `base`의 IRI), 언어 태그의 형태만 검사함, 대체한 뒤의 열 없음 오류(CSVW는 `_col.<n>`)이다. Q12의 차이(제약, 외래 키, `format`, `transformations`를 적용하지 않음, 제약을 위반한 셀은 가져오기에서 검출하지 않음)를 별도 항목으로 추가한다.
- README.md 444행. `format`을 적용하지 않으므로 셀은 `base`의 표준 형식으로 검사한다고 추가한다. 445행은 `required`, `primaryKey`, `rowTitles`의 값은 검사하고 셀에는 적용하지 않는다고 수정한다.
- README.md 462행. 경고 목록의 첫 문장("as JSON-LD 1.1 and CSVW require")을 경고의 출처가 둘(표준이 요구하는 무시, leanonia가 적용하지 않는 기능)임을 나타내도록 수정한다. 469~470행에 항목 두 개(CSVW가 허용하지 않는 값, leanonia가 적용하지 않는 CSVW 기능)를 추가한다.
- README.md 480행. "once for each key, keyword, property, or column"에 CSVW의 잘못된 값과 적용하지 않는 기능은 속성과 위치마다 한 번이라는 내용을 추가한다.
- README.md 588행(Q13). "A review after version 0.1.0 kept ..."를 "A review before the release of version 0.1.0 kept ..."로 수정한다. 0.1.0은 M12 이후의 상태이다.
- docs/api/commands.md 319행. 경고 대상에 CSVW가 허용하지 않는 값과 leanonia가 적용하지 않는 CSVW 기능을 추가한다. 337행 뒤에 문구의 행 네 개(R, A, D, Q12)를 추가하고, 340행의 위치 설명에 값과 항목을 추가한다. `<reason>`과 작성한 값의 표시 규칙을 항목으로 추가한다. 348~361행의 예에 `invalid` 사례의 출력을 추가한다.
- docs/api/commands.md 407~409행. 제목과 본문에 CSVW의 잘못된 값과 적용하지 않는 기능은 속성과 위치마다 한 번이며, 여러 열이 상속한 값은 한 번 경고한다는 내용을 추가한다.
- docs/commentary/08-import.md 77~78행. `not supported`의 예를 URL로 지정한 `tableSchema`로 수정하고, 경고의 예에 잘못된 값과 적용하지 않는 기능을 추가한다.
- docs/commentary/08-import.md 92~106행. 95행을 삭제하고 "세 항목"을 "두 항목"으로 수정한다. 98행의 미결 질문은 Q10과 Q12의 결정으로 수정한다. 102행의 `required`와 106행의 근거를 수정한다. 근거는 "데이터를 읽는 방법을 바꾸는 항목은 오류이고, 검증이나 다른 출력에만 관련된 항목은 경고이다"(명세 F16)이다.
- docs/commentary/08-import.md 112행. CSVW는 허용하지 않는 값에도 경고와 기본값을 요구한다는 내용을 추가한다. 141행에 CSVW의 잘못된 값과 적용하지 않는 기능의 키(`<p> in <place>`)를 추가한다.
- docs/commentary/08-import.md 8.6절. "CSVW 메타데이터의 잘못된 값" 하위 절을 "트리플을 생성하지 않는 JSON-LD 키" 뒤에 추가한다. 기본값이 있는 속성과 없는 속성의 상속 차이를 `lang`과 `datatype`의 예로 설명하고, `valueOr`와 `valueOrAbsent`를 `Csvw.lean`의 `-- ANCHOR: csvw-lookup`으로 인용한다(W7, AC-13). 해설은 kolint A 0, B 0이어야 한다.
- CHANGELOG.md 5~56행(Q13). `## Unreleased`를 삭제하고 그 항목을 0.1.0 절에 통합한다. 0.1.0은 공개되지 않았으므로 `### Changed`와 `### Fixed`를 두지 않고, 각 항목을 0.1.0의 동작으로 다시 작성한다("was", "now", "in 0.1.0"의 비교를 삭제). 예를 들어 25행은 "A JSON-LD map whose only entry is `@language` is dropped with a warning, as JSON-LD 1.1 specifies."가 된다. JSON-LD 1.1을 따른다는 항목은 47행의 JSON-LD 가져오기 항목에 통합한다. 14행(Q12 기능의 `not supported` 문구)은 삭제하고, CSVW의 잘못된 값과 적용하지 않는 기능의 항목을 추가한다. 18행은 경고 항목이 되며 잘못된 값을 포함한다. 날짜는 M12를 완료한 커밋의 날짜이다.
- 변경하지 않는 것. docs/design/m11-import-warnings.md(M11의 기록), docs/api/commands.md 298행(일반 `not supported` 행).

## 10. 종합 결정

설계 후보 두 개를 독립적으로 작성하였다. 후보 1은 opus xhigh, 후보 2는 주 대화와 같은 모델이 작성하였다. 읽기 전용 판정자(opus xhigh)가 평가표 R1~R5로 두 후보를 비교하였다.

- 기준은 후보 1이며, 판정자(21점 대 18점)와 주 대화의 선택이 일치하였다. 두 후보의 형태는 거의 같았다(4절의 조회 함수 세 개, `Except String α`를 반환하고 `not supported`는 예외로 처리하는 읽기 함수). 후보 1을 선택한 이유는 다음과 같다.
  - 문구와 키를 `warnValue` 하나가 생성하므로 문구와 파일 단위의 판정이 일치한다.
  - 객체와 배열 속성(`tableSchema`, `columns`, `dialect`)도 같은 조회 함수를 사용한다.
  - 문구가 M11과 같이 위치(`in <place>`)를 포함하고, 키는 JSON-LD 키워드의 선례(`<keyword> in a node object`)를 따른다.
  - 하네스 사례가 미결 질문의 답과 관계없다.
- 후보 2에서 채택한 것은 다음과 같다.
  - 방언의 `DialectValue`와 순수 함수 `dialectValue`. 후보 1의 `dialectProperties`(방언 분기와 별도로 유지하는 목록)를 제거한다.
  - 열을 읽은 뒤 한 번 확인하는 `the table schema has no columns`.
  - 언어 태그의 `x`, `i`와 대소문자를 무시한 `"und"`.
  - 작성한 값을 표시하는 `foundValue`.
  - 위치 순서로 정렬하는 시험의 `convert`.
  - 문서 수정 목록의 정확한 행 번호(해설 112, 141행, README 444행, CHANGELOG 14, 18, 25, 47행)와 CHANGELOG의 날짜.
- 두 후보와 다르게 정한 것은 다음과 같다.
  - leanonia가 사용하지 않는 속성(3.4절)도 확인한다. 두 후보는 사용하는 값만 확인하였다. 명세 F16의 "정의된 속성"과 보완 질문이 근거로 제시한 test042가 이 속성을 포함한다.
  - Q12의 이름과 이유를 쌍 목록으로 `checkKeys`에 전달한다. 후보 1의 `unappliedReason`(이름을 문자열로 비교하고 나머지를 제약의 이유로 처리하는 분기)을 제거한다.
  - 하네스 사례에 `trim`, `null` 배열 항목, `textDirection`을 추가하였다. `trim`과 `null`의 처리가 쿼드에 나타난다.
  - 항목 제외의 문구는 `ignored an item of the property`이다.
- 기각한 것은 다음과 같다.
  - 후보 2: 값의 위치를 키로 사용하는 방법(복사한 실수마다 경고가 출력되며 명세의 가정 "같은 키는 파일마다 한 번"과 다름), 위치가 없는 문구, `qudt:unit`의 문구 변경, `tableSchema`와 `columns`와 방언을 조회 함수 밖에서 직접 읽는 방법.
  - 후보 1: `dialectProperties`, `unappliedReason`, 항목 제외 뒤 헤더 불일치로 끝나는 `columns`의 처리.

## 11. 수용한 대가

- 안쪽 수준의 값이 우선하여 사용되지 않는 잘못된 값은 경고하지 않는다(표의 `"lang": 1`과 모든 열의 `lang`). CSVW 4절은 모든 잘못된 값에 경고를 요구한다. 대신 값을 사용하는 곳에서만 읽으므로, 사용하지 않는 바깥 값(해석할 수 없는 템플릿, 상대 IRI인 자료형 `@id`)이 새 오류를 발생시키지 않는다. M11도 표에 `tableSchema`가 있으면 표 그룹의 `tableSchema`를 검사하지 않는다.
- 기본값이 있는 상속 속성은 잘못된 값이 있는 수준에서 기본값이 되며, 이 기본값이 바깥 수준의 값보다 우선한다. 대신 경고가 사용한 값을 정확히 기록하고, 규칙이 그 수준 안에서 완결된다.
- 각 기본값 옆에 JSON 표기(`false "false"`)를 기록하며, 두 값이 일치하지 않을 수 있다. 시험이 문구를 확인한다. 대신 Lean의 값을 JSON으로 출력하는 클래스를 추가하지 않는다.
- `Reader`는 대부분 사용하지 않는 위치 인수를 가진다. 대신 읽기 함수의 타입이 하나이다.
- 언어 태그는 BCP 47의 형태만 검사한다. `english`(5~8자의 첫 부표)는 통과한다. 대신 등록부 없이 10행 이내로 구현된다.
- `"encoding": "foo"`는 `not supported`이다(test062는 경고). WHATWG 인코딩 이름표가 없으므로 `foo`와 실제 인코딩 이름(`latin1`)을 구분할 수 없고, 둘 다 UTF-8로 해석하면 데이터의 문자가 잘못 변환될 수 있다. 사용자가 결정한 "인코딩은 오류로 유지"를 우선한다.
- 자료형의 문자열이 아닌 `@id`는 무시하고 `base`의 IRI를 사용한다. CSVW는 빈 링크로 해석하며, 그 IRI는 메타데이터 파일의 URL이 된다.
- Q12에 따라 일관되지 않은 제약과 잘못된 외래 키(`NegativeRdfTest`)도 경고이다. 제약을 위반한 셀은 가져오기에서 검출하지 않으며, 같은 규칙이 스키마에 있으면 검사기가 위반으로 보고한다.
- `format`을 적용하지 않으므로 표준 형식이 아닌 셀은 문자열과 셀 경고가 된다.
- 비ASCII 열 `name`은 무시된다. 제목이 없는 열은 `_col.<n>`이 되어 기본 술어가 바뀐다. 경고가 이 변화를 알린다.

## 12. 검토한 대안

- 정규화 단계(읽기 전에 `Fields`를 기본값으로 재작성). 현재의 읽기 함수를 유지할 수 있으나, 속성마다 허용 값을 정규화와 읽기 함수가 각각 알아야 한다. 읽기 함수의 오류 분기는 도달하지 않는 코드가 되며, `delimiter: "||"`처럼 읽을 수 없는 값은 결국 읽기 함수가 판정한다.
- 수준마다 한 번 해석하는 타입 모델(`Option` 필드의 레코드와 병합). 사용되지 않는 바깥 수준의 값도 경고하므로 4절에 더 가깝다. 그러나 상속 속성이 `inheritedKeys`, 레코드 필드, 해석 함수, 병합 함수의 네 곳에 나열되고, `lang`은 `Option (Option String)`이 된다. 바깥 수준을 항상 해석하므로 사용하지 않는 값의 제한 오류가 새로 발생한다.
- 엄격한 읽기 함수의 오류를 포착하여 경고로 변환하는 방법. 변경이 가장 작으나, 허용되지 않는 값과 leanonia의 제한이 모두 `invalidAt`이므로 구분하려면 오류 종류를 추가해야 하고, 경고가 오류 문구를 그대로 사용하게 된다.
- 값의 위치를 경고 키로 사용하는 방법(후보 2). 다른 값을 숨기지 않으나, 열 30개에 복사한 같은 실수가 경고 30개가 된다.

## 13. 미결 질문과 위험

1. 기본값이 있는 상속 속성의 잘못된 값은 그 수준에서 기본값이 되며 바깥 수준의 값보다 우선한다(3.1절). 명세 F16의 "경고하고 기본값을 사용한다"를 그대로 적용한 해석이다. W3C 시험(040~049)은 모두 바깥 수준이 없으므로 두 해석을 구분하지 않는다. decisions.tsv에 `ASSUMED`로 기록한다.
2. `"encoding": "foo"`를 `not supported`로 유지한다(11절). WHATWG 이름표를 추가하면 test062와 같이 경고할 수 있으나, 명세의 "인코딩은 오류로 유지"와 다르다.
3. 위험. 사용하지 않는 속성의 확인(3.4절)은 지금까지 통과하던 메타데이터에 경고를 추가한다. 저장소의 41쌍에는 해당하는 입력이 없으며, 경고는 종료 코드와 출력을 변경하지 않는다.
4. 위험. 자료형 `@id`의 처리(11절)는 CSVW의 링크 속성 규칙과 다르다. README의 차이 목록에 기록한다.

## 14. 다음 구현 단계

8.3절의 세 파일을 추가하고(M12-1), `--only ac-03`이 invalid 사례에서만 실패하는지 확인한다. 그다음 M12-2(적용하지 않는 기능)를 위임한다.

## 15. 교차 검토 후 수정(M12-6)

M12의 교차 검토(sonnet)와 그 확인 과정에서 코드가 CSVW와 다른 다섯 항목을 확인하였다. 모두 경고 없이 출력이 달라지거나 CSVW가 허용하는 입력을 거부하는 항목이므로 M12-6에서 수정하였다.

| 항목 | 수정 전 | 수정 후 | CSVW 근거 |
|---|---|---|---|
| 열 `name` | ASCII 영문자, 숫자, `_`, `.`, `%`로 구성된 문자열을 허용하여 `.x`, `a..b`, `a%zz`를 경고 없이 사용 | RFC 6570 2.3절의 varname. 점으로 구분한 각 부분은 비어 있지 않고, `%` 뒤에는 16진 숫자 2개가 온다 | 5.6절 |
| `primaryKey`, `rowTitles` | 빈 배열을 경고 없이 허용 | 경고하고 지정하지 않은 것으로 처리 | 5.1.4절 |
| `header` | 파일의 순서대로 적용하여 `{"headerRowCount": 1, "header": false}`에서 헤더 행을 데이터로 변환 | `headerRowCount`가 있으면 무시 | 5.9절 |
| `skipInitialSpace` | `false`는 `trim`을 변경하지 않고, `true`는 `trim`이 있어도 `not supported` | `trim`이 없으면 `false`는 `trim`을 false로 설정하고 `true`는 `not supported`이다. `trim`이 있으면 무시한다 | 5.9절 |
| `encoding` | 대소문자를 무시한 `utf-8`만 허용 | 앞뒤의 ASCII 공백(탭, LF, FF, CR, 공백)을 제거하고 ASCII 대소문자를 무시하여 UTF-8의 이름표 6개와 비교 | 5.9절, WHATWG Encoding 4.2절 |

`header`와 `skipInitialSpace`의 결과는 다른 속성의 존재에 따라 달라지므로, `dialectValue`에 첫 매개변수 `provided : String → Bool`을 추가하였다. `dialectOf`는 방언 객체에 키가 있는지를 이 함수로 전달하며, 결과는 속성의 순서와 관계없다. 값이 허용되지 않아 기본값으로 대체된 키도 제공된 것으로 판정한다. CSVW 4절에 따라 그 속성은 기본값을 가지기 때문이다.

허용되지 않는 값은 그 자리에 기본값을 작성한 것과 같이 처리한다(3.1절의 상속 속성과 같은 원칙). 따라서 `DialectValue.invalid`에 계속 사용할 방언을 첫 필드로 추가하였다. 허용되지 않는 `skipInitialSpace`는 경고 문구(`read ... as false`)와 같이 `false`로 처리되며, `trim`이 없으면 `trim`을 false로 설정한다. 다른 방언 속성은 기본값을 작성하여도 방언이 변경되지 않으므로 현재의 방언을 그대로 전달한다. W3C test070(`"skipInitialSpace": 1`)의 CSV에는 앞뒤 공백이 있는 셀이 없으므로, 이 시험은 두 해석을 구분하지 않는다.

UTF-8의 이름표는 WHATWG Encoding 현행 표의 6개(`unicode-1-1-utf-8`, `unicode11utf8`, `unicode20utf8`, `utf-8`, `utf8`, `x-unicode20utf8`)이다. CSVW가 참조하는 2015년 10월의 W3C 후보 권고안은 이 가운데 3개(`unicode-1-1-utf-8`, `utf-8`, `utf8`)를 가진다. 그 참조 URL은 현재 WHATWG 현행 표준으로 이동하므로 현행 표를 사용한다. 그 밖의 문자열은 5절과 같이 `not supported`로 유지한다. 추가한 정의는 `isVarchars`와 `utf8Labels`이며, 이름표 앞뒤의 공백은 `dialectValue` 안의 지역 함수로 판정한다.

다음 두 지적은 코드를 수정하지 않았다.

- `1.0`, `1e0`처럼 소수점이나 지수로 작성한 JSON 수는 `headerRowCount`, `skipRows`, `skipColumns`의 정수로 해석하지 않으며, 경고한 뒤 기본값을 사용한다. JSON-LD 가져오기도 작성한 형태로 정수와 실수를 구분하며, M12 이전에는 이 값이 오류였다.
- 같은 속성과 위치의 경고는 파일에서 한 번이다(3.2절). 두 열에 서로 다른 잘못된 값이 있어도 첫 값만 경고하며, 이 규칙을 README, 명령 문서, 해설에 추가하였다.

두 번째 교차 검토(sonnet)는 차단 사항을 보고하지 않았다. 다음 세 항목은 코드를 수정하지 않았다.

- 제목에서 만든 열 이름은 RFC 3986의 규칙으로 퍼센트 인코딩되므로(CSVW 5.6절), `No.`처럼 변수 이름이 아닐 수 있다. 이 이름을 참조하는 템플릿(`{No.}`)은 RFC 6570에 따라 `invalid URI template` 오류이다. 이 열을 템플릿에서 사용하려면 `name`을 지정한다. M12-6 이전에는 점의 위치를 검사하지 않았으므로 이 템플릿을 확장하였다.
- `{"headerRowCount": 0, "header": "yes"}`에서 `header`는 무시되지만, 허용되지 않는 값이므로 경고한다(CSVW 4절).
- 허용되지 않는 `skipInitialSpace`는 `false`와 같으므로, `trim`이 없으면 셀의 앞뒤 공백을 유지한다. `skipInitialSpace`를 지정하지 않으면 `trim`의 기본값에 따라 공백을 제거한다.
