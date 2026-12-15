# M9 질의 함수 설계

## 1. 범위

M9는 데이터의 현재 상태를 Lean으로 작성한 질의로 조회하는 기능을 추가한다(F2-12). 구성은 다음과 같다.

- 질의. 질의는 데이터이다. 변수, 개체 상수, 리터럴 상수로 이루어진 항(`Query.Term`)과 경로 원자, 클래스 원자(`Query.Atom`)의 목록을 한 맥락 안에서 작성한다. 경로는 M2의 `Path` 전체를 사용한다.
- 의미. `Graph.Sat`, `Graph.Answers`, `Query.Answers`가 모든 질의의 의미를 view 그래프(`d.view.get q.context`)에서 정의한다.
- 계산. `Query.run`은 검사기의 색인(`Check.Index`)에서 원자를 왼쪽부터 결합한다. `Query.csv`는 행을 CSV 줄로 변환하고 중복 줄을 제거한 뒤 정렬한다.
- 정리. 계산한 행이 의미의 답과 같고(`Query.mem_run`) 중복이 없으며(`Query.nodup_run`), 출력한 줄이 행의 표기와 같고 중복이 없음(`Query.mem_lines`, `Query.nodup_lines`)을 증명한다.
- 명령. 새 명령 `query`가 질의 목록을 출력하거나, 질의 하나의 결과를 CSV로 출력한다.
- 예제와 하네스. 예제마다 질의를 2~4개 추가한다(합계 9개). 제조 설비의 기본 맥락에 설비 계층(`partOf`)을 추가한다(S1). 하네스에 AC-12의 검사를 추가한다.

명세의 근거는 F2-12, F3, F15, F2-10, D1, D9, D11, U7, T9, W5이다. 수용 기준은 AC-12이며, 관문 G1~G4는 모든 작업에서 통과한다. D1의 핵심 타입은 변경하지 않는다. `Query`는 D1의 목록(Range, Rule, Definition, Binding, Action, Value)에 포함되지 않으므로 M1의 필드 `columns`, `rows`를 변경하여도 RK3에 해당하지 않는다. `App.queries`의 역할은 유지한다.

코드 스케치는 `m9-sketch.lean`이다. M7 종료 시점의 저장소(커밋 `8818024`)에서 컴파일되며, 저장소 루트에서 `lake env lean docs/design/m9-sketch.lean`으로 확인한다. 스케치에는 `sorry`, 경고, 주석이 없으며 `-DautoImplicit=false`로도 컴파일된다. 출력은 `#print axioms` 6줄뿐이고, 모든 정리가 표준 공리(propext, Classical.choice, Quot.sound) 이내이다. 사용 예의 출력은 `#guard`와 `IO` 함수 `expect`, `expectTable`, `importsExample`로 고정하였다. 이 함수들은 결과가 다르면 오류를 발생시키므로 출력이 바뀌면 컴파일이 실패한다. 기대 CSV, 제조 설비 데이터 파일, 하네스 코드, 측정 코드는 `m9-samples/`에 있으며, 스케치는 저장소 루트 기준의 경로로 이 파일을 읽는다.

스케치의 `M9` 이름공간은 라이브러리의 정의를 대체하는 정의(`M9.Query`, `M9.App`, `M9.usage`, `M9.cli`)를 포함한다. `M9.Query.*`의 나머지 이름은 저장소에서 `Leanonia.Query.*`가 된다. `_root_.Leanonia`로 시작하는 정의는 라이브러리의 이름으로 추가한다. `PlantM9`는 S1을 적용한 제조 설비 예제의 사본이다. 스케치는 M8이 추가할 `Leanonia.Shacl`의 이름을 사용하지 않는다(S8). M8 설계 스케치와 함께 불러와도 이름이 충돌하지 않음을 확인하였다. 선언과 모듈의 대응은 다음과 같다(괄호 안은 작업).

- 9~58행 `Query.Term`, `Query.Atom`, `Query.Atom.fact`, `vars`, `iris`, `Query`, `Query.Assignment`, `Query.Term.value?`: `Leanonia/Query.lean`(M9-3). M1의 `Query`를 대체한다.
- 60~73행 `Graph.Sat`, `Graph.Answers`, `Query.Answers`: `Leanonia/Query.lean`(M9-3).
- 75~136행 `Query.Solution`, `Query.Term.bind`, `Query.starts`, `ends`, `pairs`, `members`, `step`, `solve`, `Graph.rows`, `Query.finder`, `Query.run`: `Leanonia/Query.lean`(M9-3).
- 138~165행 `Util.csvQuote`, `Util.csvField`, `Literal.csv`, `Value.csv`, `Query.line`, `Query.lines`, `Query.csv`: `Leanonia/Query.lean`(M9-3).
- 169~550행 `Query.Extends`부터 `Query.nodup_lines`까지의 증명: 새 모듈 `Leanonia/QuerySound.lean`(M9-4). 이 모듈은 `Leanonia.Query`와 `Leanonia.CheckSound`를 가져온다.
- 555~573행 `Query.Term.show`, `Query.Atom.show`, `Query.Atom.isPath`, `Query.show`, `Query.kind`: `Leanonia/Query.lean`(M9-3).
- 575~671행 `App`, `queryProblems`, `queryList`, `findQuery`, `queryCommand`, `M9.usage`, `M9.cli`: `Leanonia/Cli.lean`(M9-3). 저장소의 `App`은 변경하지 않는다. 스케치는 `queries`의 타입이 `M9.Query`이므로 `App`을 다시 정의하였다.
- 673~740행 도서관과 카페인의 질의: `examples/library/Library.lean`, `examples/caffeine/Caffeine.lean`(M9-3). 각 파일의 `app`에 `queries`를 추가한다. 스케치의 `queryApp`이 그 결과이다.
- 742~882행 `PlantM9`: 스키마와 레코드의 변경은 `examples/plant/Plant.lean`(M9-2), 질의 네 개와 `queries`는 같은 파일(M9-3).
- 884~1021행의 사용 예: 930~938행의 비교는 하네스(M9-1)가 같은 내용을 확인한다. 940~1021행의 명령 출력은 `LeanoniaTest/Cli.lean`으로 옮긴다(M9-3). 데이터 파일의 경로는 `examples/plant/`가 되며, 이 파일은 `Plant`와 `Caffeine`을 추가로 가져온다.
- 1023~1072행 제조 설비의 `#guard`: 9.2절의 새 값이다(M9-2).
- 1074~1129행 가져오기 비교: `LeanoniaTest/Import.lean`의 `importsExample`과 같은 비교이다. M9-2가 데이터 파일을 교체하면 기존 검사(224~234행)가 같은 내용을 확인하므로 옮기지 않는다.
- 1131~1225행 `Toy`: `LeanoniaTest/Query.lean`(M9-3). M1의 시험을 대체한다.
- 1229~1234행 `#print axioms`.

`Leanonia/Query.lean`은 `Leanonia.Report`를 가져온다. `Literal.show`, `Path.show`, `Path.reverse`, `Check.Index`가 이 모듈과 그 의존 모듈에 있으며, `Report`는 `Query`를 가져오지 않으므로 순환이 없다. 새 모듈은 `QuerySound` 하나다. `Query`는 계산, `QuerySound`는 증명을 담당하며, `Check`와 `CheckSound`, `Classify`와 `ClassifySound`의 구분과 같다.

M8과 함께 변경하는 파일은 다음과 같다. M8의 작업이 먼저 병합되며, M9의 작업은 M8의 변경 위에서 수행한다.

- `evals/run.py`(M9-1). M8-1b가 `ac-08`과 `AC09_PARTS`의 4부를 추가한다. M9-1은 `ac-12`와 그 함수만 추가하므로 같은 줄을 변경하지 않는다.
- `Leanonia/Cli.lean`, `LeanoniaTest/Cli.lean`(M9-3). M8-2가 `shacl` 명령과 사용법을 추가한다. 두 작업이 같은 사용법 문자열과 `usageLine`을 변경하므로 M9-3은 M8-2 이후에 시작하고 두 명령을 모두 포함한다.
- `Leanonia.lean`(M9-4). M8-2와 M8-3이 `Leanonia.Shacl`, `Leanonia.ShaclAgree`를 추가한다. M9-4는 `Leanonia.QuerySound` 한 줄을 추가한다.
- 제조 설비 형상의 `#guard`(M9-2). M8 설계는 `shapesTurtle Plant.ontology .base`의 줄 수와 해시를 고정한다. S1은 이 출력을 변경하므로 M9-2가 갱신한다(9.2절).

## 2. arena 결과

후보 두 개가 질의를 서로 다르게 설계하였다. 후보 1(방향 A, 데이터로서의 질의)은 질의를 변수가 있는 원자의 목록으로 작성하고, 만족 관계 하나로 모든 질의의 의미를 정의하였다. 계산 함수가 이 의미와 일치함을 질의에 무관한 정리 하나로 증명하였다. 후보 2(방향 B, 타입이 있는 Lean 함수)는 질의를 view에서 행을 만드는 Lean 함수로 작성하고, 함수가 사용하는 구성 요소(속성 행, 경로의 끝, 두 패턴의 결합)를 각각 증명하였다.

교차 심사는 6개 기준의 합계를 25:22로 평가하고 후보 1을 기준으로 추천하였다. 주 대화가 심사 결과를 읽기 전에 채점한 합계도 후보 1이 높았다(24:22). 두 스케치는 오류, 경고, `sorry` 없이 컴파일되었으며, 출력한 공리는 모두 표준 공리였다.

| 기준 | 심사(후보 1) | 심사(후보 2) | 주 대화(후보 1) | 주 대화(후보 2) |
|---|---|---|---|---|
| F2-12에 대한 표현력 | 5 | 4 | 5 | 4 |
| 의미와 증명 | 5 | 4 | 5 | 4 |
| 예제 질의와 기대 결과 | 4 | 4 | 3 | 3 |
| M1~M8과의 적합성 | 4 | 4 | 3 | 4 |
| 공개 범위와 사용성(T9) | 4 | 3 | 4 | 3 |
| 출력, 하네스, 규모 | 3 | 3 | 4 | 4 |
| 합계 | 25 | 22 | 24 | 22 |

후보 1을 기준으로 선택한 이유는 네 가지다.

1. 만족 관계 하나가 모든 질의의 의미를 정의하고, 정리 하나(`mem_run`)가 사용자가 작성하는 모든 질의에 대해 계산의 건전성과 완전성을 보장한다. M1 설계가 요구한 형태이다. 후보 2에서는 질의마다 의미를 별도로 증명해야 한다.
2. 질의가 SPARQL의 기본 그래프 패턴과 속성 경로와 같은 형태이며, 명령이 질의를 같은 표기로 출력한다.
3. CSV가 레이블과 수치를 구분한다. AC-12는 이 구분으로 행을 비교한다.
4. M2의 `Path`, `Check.Index`, `follow`, `mem_follow`를 재사용하며 새 자료 구조를 추가하지 않는다.

후보 1의 약점은 네 가지였다. 제조 설비의 계층을 Lean 레코드에만 추가하여 데이터 파일과의 비교 시험(`LeanoniaTest/Import.lean`)이 실패하였다. 정수 `85`와 소수 자릿수 0인 소수 `85`가 같은 줄로 출력되어 CSV에 중복 줄이 생길 수 있었다. 새 타입의 이름 `Term`, `Atom`이 `Rdf.Term`, M8의 `Shacl.Term`과 혼동될 수 있었다. 측정은 한 번 실행한 값이었다. 2.1절의 이식과 수정으로 보완하였다.

### 2.1 이식과 수정

| 항목 | 출처 | 내용 |
|---|---|---|
| S1 제조 설비 계층 | 후보 1, 심사 | 기본 맥락에 `partOf`(범위 Equipment, 자리 아님), `line_3`, `site_1`을 추가한다. 같은 사실을 모든 제조 설비 데이터 파일에 추가하고, 변경되는 `#guard`를 모두 새 값과 함께 명시한다(9.2절) |
| S2 출력 줄 | 후보 2 | 행을 줄로 변환한 뒤 중복 줄을 제거하고 정렬한다. `mem_lines`, `nodup_lines`를 증명한다(6절, 7.4절) |
| S3 이름 | 종합 | 항과 원자를 `Query.Term`, `Query.Atom`으로 둔다. M7의 `Path.reverse`를 사용한다(3.1절) |
| S4 경로 | 종합 | M2의 `Path` 전체를 사용한다. ASSUMED로 기록하고 Q6으로 질문한다(13절) |
| S5 작업 분할 | 후보 2, 심사 | 작업 네 개이며, 각 작업은 파일 10개 이하, 새 모듈 하나 이하, 끝 기준 하나이다(12절) |
| S6 측정 | 후보 2 | 색인 계산과 단순 계산을 번갈아 5회 실행한 중앙값과 행 집합의 일치, 프로세스 시간을 측정한다(10절) |
| S7 M10의 제한 | 종합 | `query`가 하지 않는 일을 README의 제한으로 기록한다(13절) |
| S8 스케치의 기준 | 종합 | M7 종료 시점(`8818024`)에서 컴파일하고 M8의 이름을 사용하지 않는다(1절) |
| 추가 수정 1 | 설계 작성 | 부분 결과의 이름을 `Query.Solution`으로 한다. 후보 1의 `Binding`은 M6의 `Leanonia.Binding`(대응 규칙)과 같다(5.1절) |
| 추가 수정 2 | 측정 | `Query.starts`가 중복 시작점을 제거한다. 주어이면서 값인 노드가 두 번 시작하여 자유 시작 경로의 행이 두 배가 되었다(5.5절, 10절) |
| 추가 수정 3 | 설계 작성 | 질의 정의의 문제를 행동 이름의 문제와 같이 모든 명령 전에 검사하고, 질의의 사용법 오류는 전체 사용법을 출력한다(8절) |

### 2.2 기각한 대안

- 후보 2의 타입이 있는 Lean 함수로서의 질의. 질의마다 의미를 별도로 증명해야 한다.
- 행의 표시 칸(후보 2의 `unknown`, `absent`, `void <IRI>`). 같음으로 결합하면 알 수 없는 값 두 개가 결합된다. CSV에서 문자열 "absent"와 표시를 구분할 수 없다. ASSUMED로 기록하고 Q6으로 질문한다.
- 후보 2의 SPARQL 1.1 CSV 칸. 레이블 "12"와 수치 12를 구분할 수 없고, 언어 태그와 raw 리터럴의 데이터형을 제외한다.
- 후보 2의 `View` 구조. 이름이 `Leanonia/View.lean`, `Dataset.view`와 같다.
- 후보 1의 README, 영문 문서, 변경 내역. M10에서 작성한다.
- 후보 1의 제조 설비 변경을 `Plant.records`에만 적용하는 방식. `LeanoniaTest/Import.lean`과 `LeanoniaTest/Report.lean`이 실패한다.
- 질의 전용의 제한된 경로 타입(후보 1의 `QPath`). `Path`의 사본과 그 증명이 추가된다.
- `evals/Statements.lean`의 질의 고정 문장. AC-09는 정리 네 개를 지정하며, 질의의 정리는 M9-4의 공리 확인으로 검사한다.
- 타입이 있는 변수(질의마다 변수 열거형). 결합 변수의 오타를 빌드 시점에 검출하지만 질의마다 열거형과 `DecidableEq`가 필요하다(T9).
- 사실 원자와 경로 원자를 별도 생성자로 두는 형태. 같은 패턴을 두 가지로 작성할 수 있고 증명의 경우가 증가한다. `Atom.fact`를 정의로 둔다.
- 원자마다 맥락을 지정하는 형태. F2-12는 한 맥락 안의 결합이며, 맥락 간 관계는 대응 규칙이 담당한다.
- 비교 조건 원자(예: 온도 80 이상), 해시 결합, 결합 순서의 자동 재배치. F2-12의 범위 밖이며 10절의 측정에서 필요하지 않다.
- 중복을 유지하는 결과. 선택에 의한 중복이 행 집합 비교에 의미 없는 차이를 만든다.
- 모든 칸을 Turtle 항으로 쓰는 CSV(`<iri>`, `"85.0"^^xsd:decimal`). 모호성은 없으나 수량과 수치를 읽기 어렵다.
- 후보 2의 `feeds` 속성 추가. 설비 사이의 순환을 추가하지만 계층(S1)이 같은 경로 질의를 보여주며 F2-10의 구성에 가깝다.

## 3. 질의의 작성 (`Leanonia/Query.lean`)

### 3.1 타입

```lean
inductive Query.Term where
  | var (name : String)
  | node (iri : IRI)
  | lit (l : Literal)

inductive Query.Atom (S : Schema) where
  | path (subject : Term) (path : Path S.Property) (object : Term)
  | isA (subject : Term) (cls : S.Class)

def Query.Atom.fact (subject : Term) (p : S.Property) (object : Term) : Atom S :=
  .path subject (.prop p) object

structure Query (O : Ontology) where
  name : String
  context : Context O.Aspect
  select : List String
  pattern : List (Query.Atom (O.schemaOf context))
  selected : ∀ x ∈ select, x ∈ pattern.flatMap Query.Atom.vars := by decide
```

항은 변수, 개체 상수, 리터럴 상수이다. 원자는 두 종류다. 경로 원자 `path s p o`는 M2의 `Path`로 `s`에서 `o`에 도달함을 나타내고, 클래스 원자 `isA t c`는 `t`가 클래스 `c`의 개체임을 나타낸다. 사실 원자 `fact s p o`는 한 속성의 경로 원자를 정의한 것이므로 트리플 패턴의 표기는 하나다.

`context`에는 기본값이 없다. `pattern`의 타입이 `context`에 의존하기 때문이다. 질의의 속성과 클래스는 그 맥락 스키마의 생성자이며, 다른 맥락의 어휘는 컴파일되지 않는다. `selected`는 선택한 변수가 패턴에 나타남을 요구하며, 질의를 상수로 작성하면 `decide`가 자동으로 증명한다.

이름은 S3에 따른다. 항과 원자는 `Query` 이름공간에 둔다. `Leanonia.Term`, `Leanonia.Atom`은 `Rdf.Term`, M8의 `Shacl.Term`과 혼동되기 때문이다. 계산의 부분 결과는 `Query.Solution`(변수와 값의 목록)이다. `Binding`은 M6의 대응 규칙의 이름이다.

### 3.2 SPARQL과의 대응

| SPARQL | 질의 |
|---|---|
| `SELECT ?a ?b` | `select := ["a", "b"]` |
| `?x ex:p ?y` | `.fact (.var "x") .p (.var "y")` |
| `?x a ex:C` | `.isA (.var "x") .c` |
| `<iri>` (개체 상수) | `.node ⟨"iri"⟩` |
| `"Bob"`, `85.0`, `"초순수"@ko` | `.lit (.string "Bob")`, `.lit (.decimal 85.0)`, `.lit (.langString "초순수" "ko")` |
| `?x ^ex:p ?y` | `.path (.var "x") (.inv .p) (.var "y")` |
| `?x ex:p/ex:q ?y` | `.path (.var "x") (.seq (.prop .p) (.prop .q)) (.var "y")` |
| `?x ex:p+ ?y` | `.path (.var "x") (.plus (.prop .p)) (.var "y")` |
| `GRAPH <g> { ... }` | `context := .aspect a` |
| 같은 변수의 반복(결합) | 같은 이름의 변수 |

술어 자리의 변수, `OPTIONAL`, `FILTER`, `UNION`, 집계는 없다. 집계나 계산이 필요한 사용자는 `q.run d`의 행을 사용하는 Lean 코드를 작성한다(F3). `?x ex:p* ?y`와 `?x ex:p? ?y`도 없다. 0 단계 경로는 `Path`에 없으며, 같은 결과는 질의 두 개로 얻는다.

### 3.3 상수, 클래스, 맥락

개체 상수는 데이터 셋의 번호(`d.find?`)로 변환한다. 데이터에 없는 IRI는 값을 갖지 않으므로 그 원자는 성립하지 않고 행이 없다. 오류는 아니다. 리터럴 상수는 값의 같음으로 비교한다. `85.0`과 `85.00`은 소수 자릿수가 다르므로 다른 값이다(D11).

클래스 원자는 기록된 타입과 그 하위 클래스(`Graph.hasType`)로 판정한다. 카페인의 `?datum a IAO_0000032`는 농도, 함량 등 하위 클래스의 개체를 포함한다. 정의식에 의한 분류(M7)는 포함하지 않는다(4.5절).

질의는 맥락 하나에서 실행한다. 기본 맥락의 질의는 기본 그래프를, 측면 맥락의 질의는 그 측면의 그래프를 읽는다. 맥락 사이의 결합은 대응 규칙이 담당한다.

### 3.4 빌드 시점의 오류

다른 맥락의 속성을 사용하면 컴파일되지 않는다. 기본 맥락의 질의에 safety 맥락의 `severity`를 사용한 경우의 오류는 다음과 같다.

```text
error: Unknown constant `PlantM9.Base.Property.severity`
Note: Inferred this name from the expected resulting type of `.severity`:
  (ontology.schemaOf Context.base).Property
```

선택한 변수가 패턴에 없으면 `selected`의 기본값을 만들 수 없다. `select := ["anomaly", "temprature"]`의 오류는 다음과 같다.

```text
error: could not synthesize default value for field 'selected' of 'M9.Query' using tactics
error: Tactic `decide` proved that the proposition
  ∀ (x : String), x ∈ ["anomaly", "temprature"] → x ∈ List.flatMap Query.Atom.vars [...]
is false
```

두 오류는 스케치에 고정할 수 없다. 이 저장소에서는 `#guard_msgs`의 문서 블록이 주석으로 판정되기 때문이다. 별도 파일에서 스케치의 정의로 확인하였다.

명령을 실행할 때 확인하는 질의 정의의 문제는 세 가지다. 질의 이름의 중복, IRI에 사용할 수 없는 이름, 숫자만으로 이루어진 이름이다. 숫자 이름은 질의 번호와 구분할 수 없다. 이 문제는 행동 이름의 문제(`commit`, `abort`)와 같이 모든 명령 전에 검사하며 종료 코드 2를 반환한다.

## 4. 의미

### 4.1 만족 관계

```lean
def Graph.Sat (g : Graph S) (find : IRI → Option NodeId) (σ : Query.Assignment) :
    Query.Atom S → Prop
  | .path s p o => ∃ v w, s.value? find σ = some v ∧ o.value? find σ = some w ∧
      g.Reach p v (.filled w)
  | .isA t c => ∃ n, t.value? find σ = some (.node n) ∧ g.hasType n c = true

def Graph.Answers (g : Graph S) (find : IRI → Option NodeId)
    (pattern : List (Query.Atom S)) (select : List String) (row : List (Value NodeId)) : Prop :=
  ∃ σ : Query.Assignment, (∀ a ∈ pattern, g.Sat find σ a) ∧ select.mapM σ = some row

def Query.Answers (q : Query O) (d : Dataset O) (row : List (Value IRI)) : Prop :=
  ∃ r, (d.view.get q.context).Answers d.find? q.pattern q.select r ∧
    row = r.map (Value.map d.iri)
```

할당(`Query.Assignment`)은 변수에서 값으로의 부분 함수이다. 경로 원자는 양 끝의 항이 값을 가지고 `Graph.Reach`가 성립할 때 만족된다. 클래스 원자는 항이 노드이고 그 노드가 클래스의 개체일 때 만족된다. 답은 패턴의 모든 원자를 만족하는 할당에서 선택한 변수의 값을 순서대로 나열한 행이다. 의미는 실행하지 않는 `Prop`이며, 독자는 계산 없이 세 정의로 질의의 결과를 확인할 수 있다.

### 4.2 채워진 값에만 대응하는 변수

변수는 채워진 값(`.filled`)에만 대응한다. 알 수 없음, 없음, 미정인 자리를 가진 원자는 성립하지 않는다. 이유는 세 가지다.

1. 결합은 같음으로 비교한다. 알 수 없는 값 두 개를 같은 값으로 결합하면 서로 무관한 두 개체가 연결된다.
2. 같은 판정을 이미 `Condition.some`, `ClassExpr.some`, `Graph.Reach`의 채워진 끝이 사용한다. 질의, 규칙, 정의식이 같은 경로에서 같은 값을 얻는다.
3. 자리의 상태는 `check`가 보고한다. 제조 설비의 `vibrations`에서 `anomaly_85`(알 수 없음)와 `anomaly_80`(없음)이 결과에 없는 이유는 `check`의 출력으로 확인할 수 있다.

H-RDF 데이터를 SPARQL로 조회하면 `hrdf:Unknown`이 변수에 대응하므로 결과가 다르다. 표시를 행에 포함하는 방법은 Q6에서 질문한다(13절).

### 4.3 misfit

범위와 맞지 않는 값(misfit)은 값이므로 행에 나타난다. `Graph.Reach`가 misfit을 채워진 값으로 다루므로 질의와 검사기가 같은 그래프를 읽는다. 카페인의 잘못된 데이터에서 문자열 "2.3"인 측정값은 `"2.3"`으로 출력된다(945~952행). 장난감 그래프의 문자열 "heavy"도 같다(1184~1185행).

### 4.4 사건

질의는 `d.view`, 즉 확정된 사건을 반영한 현재 상태를 읽는다. 종료된 개체와 취소된 사건이 시작한 개체는 결과에 없다. 사건이 채운 미정 자리는 채워진 값으로 결합된다. 도서관 예제의 세 질의가 세 경우를 모두 포함한다(9.1절).

### 4.5 분류를 포함하지 않음

클래스 원자는 기록된 소속만 판정한다. 분류를 포함하면 `classify`와 결과가 일치해야 하는 두 번째 경로가 생긴다(M7 설계 11절). 분류된 소속이 필요한 사용자는 `classify d`나 `Graph.classify`를 사용한다. 제조 설비의 `press_1`은 정의식으로 AnomalousEquipment로 분류되지만 `?x a AnomalousEquipment`에는 나타나지 않는다.

## 5. 계산

### 5.1 결합 순서

```lean
def Query.step (idx : Check.Index S) (find : IRI → Option NodeId) (β : Solution) :
    Atom S → List Solution
  | .path s p o => (pairs idx find β s p o).filterMap fun (v, w) =>
      (s.bind find β v).bind (o.bind find · w)
  | .isA t c => (members idx find β t c).filterMap (t.bind find β)

def Query.solve (idx : Check.Index S) (find : IRI → Option NodeId) :
    List (Atom S) → Solution → List Solution
  | [], β => [β]
  | a :: rest, β => (step idx find β a).flatMap (solve idx find rest)
```

원자는 작성한 순서로 왼쪽부터 결합한다. 각 원자는 현재의 부분 결과(`Query.Solution`)에서 가능한 값의 쌍을 만들고, `Term.bind`가 이미 값이 있는 변수는 같음을 확인하고 없는 변수는 값을 추가한다. 순서는 속도에만 영향을 미치며 결과는 같다. 사용자는 값이 정해진 원자를 앞에 작성한다. 예를 들어 `?a a Anomaly . ?a onEquipment ?e`는 이상마다 설비 하나를 찾는다. 자동 재배치는 하지 않는다. 10절의 측정에서 50,000개 개체의 결합이 100 ms 이하였다.

### 5.2 색인

계산은 M2의 `Check.Index`를 사용한다. 질의마다 `Check.Index.build`를 한 번 실행하며, 50,000개 개체에서 약 21 ms이다(10절). 경로의 끝은 `Check.Index.follow`로 계산한다. 클래스 원자는 `Check.Index.hasType`으로 판정한다. 질의 전용 색인은 추가하지 않는다.

`pairs`는 세 경우를 구분한다.

- 주어가 값을 가지면 그 값에서 `follow`로 경로를 진행한다.
- 주어는 값이 없고 목적어가 값을 가지면, 목적어에서 역방향 경로(`Path.reverse`)를 진행한다.
- 둘 다 값이 없으면 모든 시작점(`Query.starts`)에서 진행한다.

### 5.3 역방향 경로

`Path.reverse`는 M7의 `Classify.lean`에 있다. `inv`와 `prop`을 교환하고 `seq`의 순서를 바꾼다. `?x partOf+ <e0>`처럼 목적어만 상수인 원자는 상수에서 역방향으로 진행하므로, 모든 시작점을 조사하지 않는다. 증명은 `Graph.Reach.reverse`와 `Path.reverse_reverse`로 두 방향의 도달이 같음을 보인다(`Graph.reach_reverse_iff`).

### 5.4 종료

`follow`는 M2의 연료(`Check.Index.fuel`)로 종료하며, `mem_follow`가 순환이 있는 `p+`에서도 결과가 `Graph.Reach`와 같음을 보장한다. 장난감 그래프의 세 노드 순환과 자기 순환이 이를 확인한다(1198~1210행). `solve`는 원자 목록에 대한 구조적 재귀이다.

### 5.5 중복

`Query.starts`는 주어의 목록과 값을 가진 노드(`holders`의 키)의 목록을 연결한 뒤 중복을 제거한다. 주어이면서 값인 노드는 계층 데이터에서 일반적이다. 중복을 제거하지 않으면 그 노드에서 경로를 두 번 진행하여 자유 시작 경로의 계산이 두 배가 된다(10절). `Util.dedup`은 해시 집합을 사용하므로 선형 시간이다.

`Query.run`은 행을 IRI로 변환한 뒤 `Util.dedup`으로 중복 행을 제거한다. 선택하지 않은 변수만 다른 답은 같은 행이 되기 때문이다. 결과는 행의 집합이다. 같은 행의 개수가 필요한 사용자는 그 변수를 선택한다.

## 6. 정리 (`Leanonia/QuerySound.lean`)

```lean
theorem Graph.mem_rows (g : Graph S) (find : IRI → Option NodeId)
    (pattern : List (Query.Atom S)) (select : List String)
    (hsel : ∀ x ∈ select, x ∈ pattern.flatMap Query.Atom.vars) (r : List (Value NodeId)) :
    r ∈ g.rows find pattern select ↔ g.Answers find pattern select r

theorem Query.finder_eq (q : Query O) (d : Dataset O) : q.finder d = d.find?

theorem Query.mem_run (q : Query O) (d : Dataset O) (row : List (Value IRI)) :
    row ∈ q.run d ↔ q.Answers d row

theorem Query.nodup_run (q : Query O) (d : Dataset O) : (q.run d).Nodup

theorem Query.mem_lines (q : Query O) (d : Dataset O) (l : String) :
    l ∈ q.lines d ↔ ∃ row ∈ q.run d, Query.line row = l

theorem Query.nodup_lines (q : Query O) (d : Dataset O) : (q.lines d).Nodup
```

`mem_run`은 모든 질의에 대해 계산한 행이 의미의 답과 정확히 같음을 말한다. 결합, 상수, 클래스, 역방향 경로, 순환이 있는 `p+`를 모두 포함한다. `mem_lines`와 `nodup_lines`는 출력한 줄이 행의 표기와 정확히 같고 각 줄이 한 번만 출력됨을 말한다. 따라서 하네스가 읽는 출력까지 증명의 범위에 포함된다.

증명의 구조는 다음과 같다.

- 건전성. `step_sound`와 `solve_sound`는 부분 결과가 확장되는 동안 만족한 원자가 계속 만족됨(`Graph.Sat.mono`)을 사용한다.
- 완전성. `step_complete`와 `solve_complete`는 답의 할당보다 작은 부분 결과에서 그 할당에 도달함을 보인다. 경로의 쌍은 `pairs_complete`가 세 경우에서 보장하며, 자유 시작의 경우에 `mem_starts`를 사용한다.
- 상수의 표. `Query.finder`는 패턴의 상수를 한 번만 변환하는 표이다. `finder_eq`는 표가 `d.find?`와 같음을 보인다.
- 사용하는 기존 보조정리는 `Check.Index.mem_follow`, `hasType_build`, `mem_subjects_of_cell`, `mem_holders_of_cell`, `mem_subjects_of_type`, `Graph.hasType_iff`, `Util.mem_dedup`, `Util.nodup_dedup`이다.

정리는 AC-09의 고정 문장에 추가하지 않는다. AC-09는 정리 네 개를 지정하며, 질의의 정리는 M9-4의 끝 기준(`#print axioms`)으로 확인한다.

## 7. CSV 형식

### 7.1 칸

| 값 | 칸 | 예 |
|---|---|---|
| 개체(IRI) | 그대로 | `http://example.org/plant/data#press_1` |
| 문자열 | 따옴표로 감싼다 | `"Press 1"` |
| 언어 태그 문자열 | 따옴표 뒤에 `@` 태그 | `"초순수"@ko` |
| 정수 | 그대로 | `12` |
| 소수 | 기록된 소수 자릿수 | `85.0`, `4.2` |
| 수량 | 수치, 공백, 단위 IRI | `85.0 http://qudt.org/vocab/unit/DEG_C` |
| 날짜 | `YYYY-MM-DD` | `2026-04-01` |
| 참 거짓 | `true`, `false` | `true` |
| raw 리터럴 | 따옴표 뒤에 `^^` 데이터형 IRI | `"7.5"^^http://www.w3.org/2001/XMLSchema#double` |
| raw 수량 | `Literal.show`의 표기를 따옴표로 감싼다 | `"7.5 (no unit)"` |

따옴표가 있는 칸은 레이블(문자열, 언어 태그 문자열, raw 리터럴)이고, 따옴표가 없는 칸은 IRI, 수치, 수량, 날짜, 참 거짓이다. 따라서 레이블 "12"(`"12"`)와 수치 12(`12`)가 구분된다. AC-12는 이 구분으로 행을 비교한다(11절). 수치는 Float를 사용하지 않고 기록된 소수 자릿수를 유지한다(D11).

### 7.2 따옴표와 접미사

레이블 안의 따옴표는 두 번 쓴다(`"E, ""the"" last"`). IRI는 쉼표, 따옴표, 줄 바꿈을 포함할 때만 RFC 4180에 따라 따옴표로 감싼다. 언어 태그와 데이터형은 닫는 따옴표 뒤에 접미사로 기록한다. 이 접미사는 RFC 4180의 범위를 벗어나며, 일반 CSV 도구는 접미사를 레이블 문자열에 포함하여 해석한다. 레이블과 그 언어나 데이터형을 한 칸에 보존하기 위하여 이 형식을 선택하였다.

### 7.3 머리글, 줄 끝, 정렬

첫 줄은 `select`의 변수 이름이며, 행이 없어도 출력한다. 줄 끝은 `\n`이고 인코딩은 UTF-8이다. 줄은 문자열 순서로 정렬한다. 결정적인 출력을 위한 순서이므로 `10`이 `9`보다 앞에 온다.

### 7.4 줄 단위 중복 제거

`Query.lines`는 행을 줄로 변환한 뒤 중복 줄을 제거하고 정렬한다.

```lean
def Query.lines (q : Query O) (d : Dataset O) : List String :=
  (Util.dedup ((q.run d).map Query.line)).mergeSort fun a b => compare a b != .gt
```

서로 다른 값이 같은 칸이 되는 경우가 있다. 정수 `85`와 소수 자릿수 0인 소수 `85`는 다른 값이지만 같은 칸 `85`가 된다. 행의 중복 제거만으로는 같은 줄이 두 번 출력된다. 줄 단위로 중복을 제거하면 하네스가 비교하는 줄 집합에서 중복이 없고, `nodup_lines`가 이를 보장한다. 장난감 그래프의 1193~1196행이 이 경우를 확인한다. `run`은 행 네 개이고 CSV는 세 줄이다.

## 8. 명령 (`Leanonia/Cli.lean`)

### 8.1 목록

`<exe> query`는 질의의 번호, 이름, 맥락, 종류, 열, 패턴을 출력한다. 종류는 경로 원자(`prop` 한 단계가 아닌 경로)가 있으면 `path`, 없으면 `pattern`이다. 패턴은 SPARQL과 같은 표기로 출력한다.

```text
queries: 3
  1  current-loans  default  pattern  loan, name, title, due
     ?loan a Loan . ?loan borrower ?member . ?member name ?name . ?loan item ?item . ...
  2  reservations  default  pattern  reservation, title, reservedBy, recipient
     ?reservation a Reservation . ?reservation item ?item . ?item title ?title . ...
  3  borrowed-titles  default  path  member, name, title
     ?member name ?name . ?member ^borrower/item/title ?title
```

세 예제의 목록 전체는 스케치의 954~984행에 있다.

### 8.2 인수

```text
<exe> query [<query name or number> [<file> [--context <graph IRI>]]...]
```

질의는 이름이나 1부터 시작하는 번호로 지정한다. 번호는 `App.queries`에서의 위치이다. 파일은 `check`와 같은 방식으로 읽으며, 파일이 없으면 Lean 데이터를 사용한다. `--context`는 `check`와 같다. `--json`과 `--strict-vocabulary`는 사용법 오류이다. 출력은 CSV뿐이며, 알 수 없는 어휘의 처리는 `check`가 담당한다(13절).

### 8.3 종료 코드

| 경우 | 종료 코드 | 출력 |
|---|---|---|
| 목록, 결과 출력(행이 없는 경우 포함) | 0 | 표준 출력 |
| 알 수 없는 질의 이름이나 번호 | 2 | `unknown query 4; library has 1 current-loans, 2 reservations, 3 borrowed-titles` |
| 알 수 없는 `--context`, 파일 읽기 오류 | 2 | `check`와 같은 메시지 |
| `--json`, `--strict-vocabulary`, 파일 없는 `--context` | 2 | 메시지와 전체 사용법 |
| 질의 정의의 문제(중복, IRI 불가, 숫자 이름) | 2 | 모든 명령에서 문제 목록 |

질의의 사용법 오류는 전체 사용법을 출력한다. 다른 명령의 사용법 오류와 같은 형식이며, 하네스의 `usage_problem`이 이 형식으로 "query is not a command"를 판별한다(11절).

## 9. 예제

### 9.1 질의

| 예제 | 번호 | 이름 | 맥락 | 종류 | 보여주는 내용 | 행 |
|---|---|---|---|---|---|---|
| 도서관 | 1 | `current-loans` | default | pattern | 종료된 대출(`loan_1`)이 없고, 사건이 채운 미정 borrower(`bob`)가 결합된다 | 1 |
| 도서관 | 2 | `reservations` | default | pattern | 취소된 예약(`reservation_2`)이 없고, 같은 변수의 두 결합 | 1 |
| 도서관 | 3 | `borrowed-titles` | default | path | 역방향과 나열 `^borrower/item/title` | 1 |
| 제조 설비 | 1 | `temperatures` | default | pattern | 수량과 단위 IRI | 3 |
| 제조 설비 | 2 | `vibrations` | default | pattern | 알 수 없음과 없음인 자리가 행을 만들지 않음 | 1 |
| 제조 설비 | 3 | `hazards` | safety | pattern | 측면 맥락의 질의 | 3 |
| 제조 설비 | 4 | `equipment-units` | default | path | 한 속성의 `partOf+`(S1) | 3 |
| 카페인 | 1 | `datum-values` | default | pattern | 하위 클래스, 수량, 언어 태그 | 12 |
| 카페인 | 2 | `regular-lineage` | default | path | 고정 시작점의 `(^hasOutput/hasInput)+` | 8 |

각 예제에 패턴 질의와 경로 질의가 하나 이상 있다(AC-12). 기대 CSV와 손 유도는 `m9-samples/expected/`와 `m9-samples/derivations.md`에 있다. 질의는 예제 파일에 일반 Lean 정의로 작성한다(F15).

### 9.2 제조 설비의 계층 (S1)

기본 맥락에 속성 `partOf`(범위 Equipment)와 설비 두 개를 추가한다. `partOf`는 어느 클래스의 자리도 아니므로 `slot(partOf)` 규칙이 생기지 않는다. F2-10의 구성(설비의 섭씨 온도와 mm/s 진동, 세 측면 맥락, 80도 조건을 가진 대응 규칙 두 개, 이상 데이터)은 변경하지 않는다. AC-03의 사례는 `evals/cases/import/`의 별도 파일이므로 변경하지 않는다.

`examples/plant/Plant.lean`의 변경은 다음과 같다.

| 위치 | 이전 | 이후 |
|---|---|---|
| `Base.Property` | `label \| onEquipment \| temperature \| vibration` | `... \| vibration \| partOf` |
| `properties` | `[.label, .onEquipment, .temperature, .vibration]` | `[..., .vibration, .partOf]` |
| `propertyIri` | (없음) | `.partOf => plant "partOf"` |
| `range` | `.onEquipment => .entity .equipment` | `.onEquipment \| .partOf => .entity .equipment` |
| `records`의 `press_1` | `[has .label "Press 1"]` | `[has .label "Press 1", has .partOf (ex "line_3")]` |
| `records`에 추가 | (없음) | `line_3`(label "Line 3", partOf `site_1`), `site_1`(label "Site 1"), 모두 Equipment |
| `ontology.vocabulary.length` | 16 | 17 |
| `Base.schema.allRules` | `... "unit(vibration)", "vibration-nonnegative"` | `... "unit(vibration)", "consistent(partOf)", "range(partOf)", "vibration-nonnegative"` |
| 분류 표의 첫 줄 | `classified: 4 entities in 4 contexts (...)` | `classified: 6 entities in 4 contexts (...)` |
| 분류 JSON | `"entities": 4` | `"entities": 6` |
| `queries` | (없음) | `[temperatures, vibrations, hazards, equipmentUnits]`(M9-3) |

분류된 소속은 `press_1`의 AnomalousEquipment 하나로 변경되지 않는다. `line_3`과 `site_1`에는 이상이 없기 때문이다. `stepData`의 검사 표(`checked: 3 entities`)는 별도 레코드이므로 변경되지 않는다.

데이터 파일의 변경은 다음과 같다. 새 내용은 `m9-samples/plant/`에 있으며 M9-2가 복사한다.

| 파일 | 변경 |
|---|---|
| `line3.trig` | `press_1`에 `plant:partOf ex:line_3`를 추가하고, `ex:line_3`(label, partOf `ex:site_1`)과 `ex:site_1`(label)을 추가한다 |
| `line3.jsonld` | `press_1`에 `"partOf": "ex:line_3"`를 추가하고, 같은 두 개체를 추가한다 |
| `plant-context.jsonld` | `"partOf": {"@id": "plant:partOf", "@type": "@id"}`를 추가한다. 이 항이 없으면 JSON-LD 읽기가 `partOf`를 거부한다 |
| `equipment.csv` | 열 `part of`를 추가하고 `line_3`, `site_1`의 행을 추가한다. `site_1`의 칸은 비어 있다 |
| `csv-metadata.json` | 열 `part_of`(제목 `part of`, `propertyUrl` `plant#partOf`, `valueUrl` `data#{part_of}`)를 `label`과 가상 열 사이에 추가한다. 빈 칸은 트리플을 만들지 않는다 |

새 파일을 가져온 레코드가 S1의 레코드와 같음은 스케치의 1119~1129행이 `LeanoniaTest/Import.lean`과 같은 비교로 확인한다. 데이터 파일에서 `line_3 partOf site_1`을 제거하면 이 비교와 `ac12_plant_4.csv`의 비교가 함께 실패한다. 다른 시험의 변경은 다음과 같다.

| 파일 | 위치 | 이전 | 이후 |
|---|---|---|---|
| `LeanoniaTest/Report.lean` | `plantReport.table`의 첫 줄 | `checked: 4 entities in 4 contexts (...)` | `checked: 6 entities in 4 contexts (...)` |
| `LeanoniaTest/Report.lean` | `plantReport.json` | `"entities": 4` | `"entities": 6` |
| `LeanoniaTest/Check.lean` | 18행 `reports Plant.records` | 위반 `binding(DefectCause ~ Hazard)` 하나 | 변경 없음 |
| `LeanoniaTest/Import.lean` | 224~234행 | | 변경 없음(데이터 파일과 레코드가 함께 변경된다) |
| M8의 제조 설비 형상 | `lineCount (shapesTurtle Plant.ontology .base)` | 392 | 436 |
| M8의 제조 설비 형상 | `hash (shapesTurtle Plant.ontology .base)` | 961167266933620012 | 10503483851939733173 |

검사 보고서의 위반과 미정은 변경되지 않는다. `line_3`과 `site_1`은 label을 가진 Equipment이고 `partOf`의 값은 Equipment이기 때문이다. 1054~1072행이 새 표와 JSON을 확인한다.

M8의 형상 값은 M8 설계 스케치의 내보내기로 S1의 스키마를 출력하여 얻었다. 추가된 내용은 새 규칙 두 개의 형상 `consistent(partOf)`(31줄)와 `range(partOf)`(12줄), 빈 줄 하나이다. M8의 구현이 스케치와 다르면 M9-2는 값을 다시 계산하고, 차이가 이 두 형상뿐임을 확인한다. M8의 `agree Plant.dataset`은 S1의 데이터에서도 성립한다. AC-08의 사례 파일과 AC-01의 기대 어휘는 변경하지 않는다. AC-08은 별도 스키마의 사례를 사용하며, AC-01은 기대한 줄이 출력에 포함되는지만 확인한다.

## 10. 성능 (S6)

측정 방법. 저장소의 사본(`.git` 제외)에 대상 세 개를 추가하였다. `M9Sketch.lean`은 스케치의 1~882행(라이브러리와 예제)이다. 세 예제의 실행 파일은 `M9.cli`를 사용하도록 교체하였다. `bench`는 `m9-samples/bench/Bench.lean`이다. `lake build`로 빌드하여 이 Windows 11 컴퓨터에서 실행하였다.

각 값은 5회 실행의 중앙값과 범위이며 `IO.monoNanosNow`로 측정하였다. 색인 계산과 단순 계산은 같은 반복 안에서 번갈아 실행하였다. 단순 계산은 색인 없이 사실 배열을 반복하는 중첩 반복과, 시작점마다 모든 행을 조사하는 너비 우선 탐색이다. 두 계산의 행 집합이 같음을 해시 집합으로 확인하였다. 측정할 값은 `@[noinline] pick`으로 반복 번호에 의존하게 하여, 컴파일러가 계산을 반복 밖으로 이동하지 않게 하였다.

데이터는 제조 설비의 기본 스키마(S1 포함)이다. `loops`는 설비 10,000대(5대씩 `partOf` 순환)와 이상 40,000개(각각 설비 하나에 연결)로 개체 50,000개, 사실 100,000개이다. 사슬과 순환은 설비 50,000대를 `partOf`로 연결한다.

| 측정 | 색인 계산 | 단순 계산 | 행 | 행 집합 |
|---|---|---|---|---|
| `loops`의 view 계산 | 5.5 ms (5.3~6.1) | | 사실 100,000 | |
| `loops`의 색인 구성 | 21.5 ms (21.0~24.9) | | 개체 50,000 | |
| `?a onEquipment ?e . ?e label ?l`의 행 | 65.9 ms (63.9~80.6) | 560.9 ms (558.5~569.8) | 40,000 | 일치 |
| 같은 질의의 `run`(view, 색인, 결합, IRI, 중복 제거) | 79.9 ms (79.4~80.5) | | 40,000 | |
| 같은 질의의 CSV(문자 3,220,016개) | 110.8 ms (102.5~118.5) | | 40,000 | |
| `?x partOf+ ?y`, 5대 순환 2,000개 | 66.7 ms (63.9~68.7) | 4,476.9 ms (4,469.3~4,572.1) | 50,000 | 일치 |
| 같은 질의의 CSV(문자 3,588,904개) | 98.1 ms (97.7~112.6) | | 50,000 | |
| `<e0> partOf+ ?y`, 사슬 50,000 | 67.8 ms (62.6~70.6) | 18,625.7 ms (18,597.9~18,835.7) | 49,999 | 일치 |
| `<e0> partOf+ ?y`, 순환 50,000 | 67.5 ms (62.9~81.3) | 18,703.4 ms (18,694.0~18,813.4) | 50,000 | 일치 |
| `?x partOf+ <e0>`, 순환 50,000(역방향) | 63.2 ms (62.5~69.3) | | 50,000 | |
| `?x partOf+ ?y`, 사슬 1,000 | 207.3 ms (200.4~270.0) | 3,803.3 ms (3,781.2~3,979.6) | 499,500 | 일치 |
| `?x partOf+ ?y`, 사슬 2,000 | 854.6 ms (831.4~879.9) | | 1,999,000 | |
| `?x partOf+ ?y`, 사슬 4,000 | 3,550.3 ms (3,522.6~3,635.4) | | 7,998,000 | |

행 계산의 시간은 `Graph.rows`(색인 구성과 결합)이며, `run`은 view 계산, IRI 변환, 중복 제거를 추가로 포함한다. 결합은 단순 계산보다 약 8.5배, 자유 시작 `p+`는 약 67배, 고정 시작 `p+`는 약 275배 빠르다.

차이의 원인은 다음과 같다. 단순 결합은 이상 40,000개마다 label 행 10,000개를 조사하므로 비교가 4억 회이다. 색인 결합은 이상마다 설비의 칸을 해시 표에서 한 번 찾는다. 단순 탐색은 단계마다 모든 `partOf` 행을 조사한다. 사슬 50,000에서는 50,000단계에 50,000행으로 비교가 25억 회이며, 비교당 약 7.5 ns이다. 색인의 `follow`는 노드마다 칸을 한 번 찾는다. 따라서 고정 시작 `p+`는 도달하는 개체 수에 비례하며, 사슬, 순환, 역방향이 모두 약 65 ms이다.

자유 시작 `p+`의 시간은 시작점마다 도달하는 개체 수의 합에 비례한다. 사슬 하나에서는 그 합이 n(n-1)/2이므로 길이의 제곱에 비례하며, 길이를 두 배로 하면 시간이 약 4.1배가 된다(13절). 5대 순환에서는 합이 설비 수의 5배이므로 선형이다.

예제 질의는 프로세스 안에서 `q.csv d`를 5회 200번씩 호출하여 호출당 시간을 측정하였다. 각 호출은 view 계산, 색인 구성, 결합, CSV 변환을 모두 포함한다.

| 예제 | 질의 | 호출당 시간 | CSV 바이트 |
|---|---|---|---|
| 도서관 | 1 `current-loans` | 6.4 µs (6.3~6.7) | 83 |
| 도서관 | 2 `reservations` | 6.6 µs (6.6~6.7) | 104 |
| 도서관 | 3 `borrowed-titles` | 6.5 µs (6.5~6.8) | 67 |
| 제조 설비 | 1 `temperatures` | 10.1 µs (10.0~10.4) | 297 |
| 제조 설비 | 2 `vibrations` | 7.5 µs (7.5~7.6) | 155 |
| 제조 설비 | 3 `hazards` | 5.8 µs (5.8~5.8) | 162 |
| 제조 설비 | 4 `equipment-units` | 9.4 µs (9.4~10.1) | 272 |
| 카페인 | 1 `datum-values` | 75.8 µs (75.2~95.0) | 1,660 |
| 카페인 | 2 `regular-lineage` | 67.8 µs (66.8~67.9) | 702 |

기본 그래프의 사실은 도서관 10개, 제조 설비 14개, 카페인 118개이다. 각 호출이 view와 색인을 다시 구성하므로, 카페인의 시간이 다른 예제보다 약 10배 길다.

중복 시작점을 제거하기 전에는 `loops`의 자유 시작 `p+`가 81.9 ms(범위 77.5~87.7 ms)였고, 행 100,000개(같은 쌍 두 번)를 만든 뒤 `run`이 제거하였다. 제거 후에는 66.7 ms이며 행이 50,000개로 단순 계산과 같다.

명령의 시간은 `m9-samples/bench/cli_times.py`로 측정하였다. 예제마다 `vocab`, `query`(목록), `query <번호>`를 한 반복에서 차례로 실행하고, 이를 10회 반복한 중앙값과 범위를 기록하였다. `vocab`은 질의 계산이 없는 프로세스 시작의 기준이다.

| 예제 | `vocab` | `query` | `query 1` | `query 2` | `query 3` | `query 4` |
|---|---|---|---|---|---|---|
| 제조 설비 | 21.9 ms (20.3~112.3) | 21.6 ms | 21.3 ms | 21.5 ms | 20.7 ms | 21.7 ms |
| 도서관 | 20.7 ms (19.4~109.3) | 20.6 ms | 20.8 ms | 21.1 ms | 20.5 ms | |
| 카페인 | 21.4 ms (20.2~112.7) | 21.0 ms | 21.3 ms | 21.3 ms | | |

`query`의 시간은 모두 `vocab`과 1 ms 이내로 같다. 질의 계산(76 µs 이하)은 프로세스 시작 시간의 0.4% 이하이므로, 명령의 시간은 프로세스 시작이 결정한다. `vocab`의 최댓값 약 110 ms는 첫 반복의 첫 실행이며, 실행 파일을 처음 불러오는 시간으로 판단된다. `query`의 범위는 모두 25 ms 이하였다.

측정에 사용한 파일은 `m9-samples/bench/`에 있다. `Bench.lean`은 데이터 생성, 단순 계산, 시간 측정이며 `bench loops`, `bench chain`, `bench ring`, `bench free`, `bench examples`로 부분을 선택한다. `lakefile-additions.toml`은 사본의 `lakefile.toml`에 추가한 대상이다. 예제의 실행 파일은 `main`이 `M9.cli`와 `PlantM9.app`, `Library.queryApp`, `Caffeine.queryApp`을 호출하도록 교체하였다.

## 11. 하네스(M9-1)의 형식

`m9-samples/ac12.py`는 `evals/run.py`에 추가할 코드이다. `run`, `describe`, `rel`, `usage_problem`, `case_summary`, `Result`, `ROOT`, `EXPECTED`, `EXAMPLES`, `STEP_TIMEOUT`을 그대로 사용한다. M9-1은 이 코드를 `ACS` 앞에 추가하고 `"ac-12": Criterion(2, ac_queries)`로 변경한다. `decimal`의 `Decimal`만 새로 가져온다.

`ac_queries`는 다음을 수행한다.

1. G1이 통과하고 세 예제의 실행 파일(`.lake/build/bin/<예제>`)이 있는지 확인한다. `run.py`의 `PLANT`, `LIBRARY`와 같은 위치이며, 카페인도 포함한다.
2. `evals/expected/ac12_<예제>_<번호>.csv`를 예제별로 수집한다. 번호는 `App.queries`에서의 위치(1부터)이다.
3. 예제마다 사례 하나에서 `<exe> query`의 목록을 실행한다. 기대 파일이 2개 이상이고, 각 번호가 목록에 있으며, 기대 파일의 질의 가운데 `pattern`과 `path`가 각각 하나 이상인지 확인한다.
4. 기대 파일마다 `<exe> query <번호>`를 실행하여 종료 코드 0을 요구하고, 머리글 목록과 행의 다중 집합을 비교한다.
5. 결과는 `case_summary`로 보고한다. 사례는 12개(예제 3개, 질의 9개)이다.

CSV 읽기(`read_csv`)는 RFC 4180을 따르며, 칸마다 따옴표 여부와 닫는 따옴표 뒤의 접미사를 보존한다. 칸의 값(`csv_value`)은 다음 순서로 판별한다.

| 칸 | 값 |
|---|---|
| 따옴표가 있음 | `("label", 본문, 접미사)` |
| `true`, `false` | `("boolean", 본문)` |
| `-?\d{4,}-\d{2}-\d{2}` | `("date", 본문)` |
| `-?\d+(\.\d+)?` | `("number", Decimal)` |
| `<수치> <IRI>` | `("quantity", Decimal, 단위 IRI)` |
| 그 밖 | `("iri", 본문)` |

수치는 `Decimal`의 값으로 비교하므로 `85.0`과 `85`는 같다. 기대 파일의 수치 표기가 출력과 소수 자릿수만 다른 경우를 차이로 보고하지 않기 위해서다. 정확한 표기는 스케치의 `expectTable`과 `LeanoniaTest`가 고정한다.

`ac12.py`를 사본의 `run.py`에 추가하여 두 경우를 확인하였다. M7의 실행 파일에서는 `0 of 12 cases match: query is not a command (usage printed, exit 2)`이다. 스케치의 실행 파일에서는 `12 of 12 cases match`이다. 기대 파일을 변경하면 다음과 같이 실패하였다. 레이블의 따옴표를 제거하면 `missing`과 `unexpected`가 보고되었다. 언어 태그를 제거한 경우와 머리글 순서를 바꾼 경우도 실패하였다. 경로 질의의 기대 파일을 제거하면 `1 expected tables, at least 2 needed`와 `no path query has an expected table`이 보고되었다.

## 12. 작업 분할 (S5)

| 작업 | 새 모듈 | 변경하는 파일 | 끝 기준 |
|---|---|---|---|
| M9-1 하네스 | 없음 | `evals/run.py`, `evals/expected/ac12_*.csv`(9개), 합계 10개 | `--only ac-12`가 12개 사례 모두 `query is not a command`로 실패함을 보고한다. 다른 결과는 변경되지 않는다 |
| M9-2 제조 설비 계층(S1) | 없음 | `examples/plant/Plant.lean`, `line3.trig`, `line3.jsonld`, `plant-context.jsonld`, `equipment.csv`, `csv-metadata.json`, `LeanoniaTest/Report.lean`, M8의 형상 `#guard`가 있는 파일, 합계 8개 | `lake build`가 통과하고 전체 하네스가 이전의 모든 기준을 유지한다 |
| M9-3 질의와 명령 | 없음 | `Leanonia/Query.lean`, `Leanonia/Cli.lean`, 예제 `.lean` 세 개, `LeanoniaTest/Query.lean`, `LeanoniaTest/Cli.lean`, 합계 7개 | AC-12가 통과한다 |
| M9-4 증명 | `Leanonia/QuerySound.lean` | `Leanonia/QuerySound.lean`, `Leanonia.lean`, 합계 2개 | `mem_run`, `nodup_run`, `mem_lines`, `nodup_lines`의 `#print axioms`가 표준 공리만 출력하고 `lake build`가 통과한다 |

각 작업은 위임 한 번으로 수행한다. 작업별 세부는 다음과 같다.

- M9-1. `m9-samples/ac12.py`를 11절과 같이 추가하고 기대 CSV 9개를 `evals/expected/`로 복사한다. 기대 CSV는 손 유도로 작성하였으며 leanonia의 출력을 복사하지 않았다.
- M9-2. 9.2절의 표를 줄 단위로 적용한다. 데이터 파일은 `m9-samples/plant/`에서 복사한다. 줄 끝은 LF이다(`.gitattributes`). M8의 형상 값은 9.2절과 같이 확인한다.
- M9-3. M8-2 이후에 시작한다. 1절의 모듈 대응에서 M9-3에 해당하는 선언을 옮긴다. `Leanonia/Query.lean`은 M1의 내용을 대체한다. `LeanoniaTest/Cli.lean`의 `usageLine`은 M8의 `shacl`과 `query`를 모두 포함한다. 940~1021행의 명령 출력을 `LeanoniaTest/Cli.lean`으로, `Toy`를 `LeanoniaTest/Query.lean`으로 옮긴다.
- M9-4. 169~550행의 증명을 옮긴다. `Graph.Reach.reverse`, `Path.reverse_reverse`, `Graph.reach_reverse_iff`는 경로 일반의 보조정리이므로 이 모듈에 둔다.

작업은 M9-1부터 순서대로 진행한다. M9-3의 `equipment-units`와 파일 기반 시험은 M9-2의 계층과 데이터 파일을 사용한다. M9-3은 증명 없이 AC-12를 완료한다. M9-4가 지연되어도 질의와 명령은 동작하며, M9-4는 계산을 변경하지 않는다. README, API 문서, 변경 내역은 M9에서 작성하지 않으며 M10에서 작성한다.

## 13. M10에 미룬 결정 (S7, Q6)

M10은 README의 제한 사항에 다음을 기록한다(S7).

- `query`는 가져오기 진단과 알 수 없는 어휘를 출력하지 않으며, `classify`와 같이 `--strict-vocabulary`를 사용법 오류로 처리한다. 데이터 파일에 술어의 오타가 있으면 행이 감소하므로 `check`를 먼저 실행한다.
- 질의 번호는 `App.queries`에서의 위치이다. 질의를 추가하거나 순서를 바꾸면 번호가 변경된다. 스크립트에서는 이름을 사용한다.
- 결합에만 사용하는 변수의 오타는 빌드 오류가 아니다. 그 변수는 다른 원자와 결합되지 않으므로 결과가 확장된다. 선택한 변수의 오타는 `decide`가 검출한다.
- 쉼표나 따옴표를 포함한 IRI는 RFC 4180에 따라 따옴표로 감싸므로, CSV를 읽는 쪽에서는 레이블로 해석된다.
- 사슬 하나의 자유 시작 `p+`는 길이의 제곱에 비례한다. 설비 4,000대의 사슬에서 약 3.6 s이다(10절, M7 설계 11절).
- 프로그램으로 질의를 만드는 사용자는 `selected`를 직접 증명해야 한다. 질의를 상수로 작성하면 `by decide`가 자동으로 증명한다는 문장을 README에 추가한다.

경로의 범위는 Q6(`evals/QUESTIONS.md`)에서 질문한다. 설계는 Q6의 추천안 1(M2의 `Path` 전체, 변수는 채워진 값에만 대응)을 ASSUMED로 적용하였다(S4). F2-12는 "속성의 나열과 한 속성의 p+"를 언급하며, `Path`는 역방향과 경로의 p+를 추가로 허용한다. 경로를 제한하면 질의 전용 경로 타입과 그 증명이 추가되며, 규칙은 이미 `Path` 전체를 사용한다. 사용자가 경로를 제한하면 카페인 `regular-lineage`는 `^hasOutput/hasInput` 한 단계의 나열로 변경된다. 사용자가 표시 칸(추천안 3)을 선택하면 4.2절의 판정과 7절의 칸 형식을 다시 설계한다.
