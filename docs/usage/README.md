# leanonia 사용 설명서

이 문서는 leanonia 0.3.0의 설치, 예제 실행, 첫 사용 프로젝트의 작성, 검사 보고서의 해석, 명령과 입력 형식, 정리, 제한을 설명한다. 독자는 RDF와 SHACL에 익숙하고 Lean을 처음 사용하는 지식 그래프 엔지니어이다.

같은 내용의 영문 안내는 저장소 최상위의 [README.md](../../README.md)이며, 공개 API의 세부는 `docs/api/`의 영문 문서에 있다. [index.html](index.html)은 이 문서와 같은 내용에 그림과 도표를 추가한 HTML 판이다.

출력 예시는 모두 Windows에서 이 저장소의 실행 파일로 실행한 결과이다. 긴 출력에서 생략한 부분은 `...`로 표시하였다.

## 1. leanonia 소개

leanonia는 Lean을 처음 사용하는 지식 그래프 엔지니어를 위한, 증명이 포함된 온톨로지 라이브러리이다. 온톨로지의 클래스, 속성, 규칙은 Lean의 일반 열거형과 정의로 한 번 작성한다. 이 스키마 하나에서 RDF, JSON-LD, CSVW 데이터의 검사기와 SHACL 내보내기가 생성된다.

라이브러리의 Lean 증명은 검사기가 위반을 보고하는 경우와 내보낸 SHACL shape가 위반을 보고하는 경우가 정확히 같음을 보인다. 스키마에서 클래스나 속성의 이름에 오기가 있으면 `lake build`가 실패한다.

현재 버전은 0.3.0이다. 0.x 버전 사이에서는 API가 변경될 수 있다.

<!-- figure: structure -->

스키마에서 생성되는 결과는 어휘 목록, 파생 규칙, 가져오기의 어휘 대응, 검사기, 분류, 액션의 제출 조건, SHACL 내보내기이다. 사용자 프로젝트의 실행 파일은 `Leanonia.cli`를 통해 이 결과를 명령 일곱 개로 제공한다. 이 가운데 `quads`는 스키마를 사용하지 않고 가져온 쿼드를 출력한다.

데이터는 다음 순서로 처리된다.

1. 가져오기. 파일의 확장자가 형식을 정한다. 가져오기는 명령의 모든 파일을 읽은 뒤 쿼드로 변환한다. 경고는 표준 오류에 출력되고, 구문 오류는 명령을 종료 코드 2로 중단한다.
2. 데이터셋 구성. `Records.build`가 모든 IRI에 정수 번호를 부여하고, 맥락마다 그래프 하나를 저장한다.
3. 현재 상태의 계산. `Dataset.view`가 사건과 사건의 상태에서 현재 상태를 계산한다.
4. 검사. `check`가 현재 상태를 판정하고 표 또는 JSON 보고서를 출력한다. 종료 코드는 위반의 유무로 정해진다.

<!-- figure: dataflow -->

## 2. 설치

필요한 도구는 다음과 같다.

- elan. Lean 도구 체인 관리자이며, `lean-toolchain`을 읽고 프로젝트가 지정한 Lean 버전을 설치한다.
- Lean 4.36.0과 그 빌드 도구 Lake. elan이 두 도구를 설치한다.

leanonia는 Lean 핵심 라이브러리에만 의존하며, Mathlib과 Batteries를 사용하지 않는다. 라이브러리를 사용할 때는 Python이 필요하지 않다.

자기 Lake 프로젝트에서 leanonia를 사용하려면 `lakefile.toml`에 다음 블록을 추가한다.

```toml
[[require]]
name = "leanonia"
git = "https://github.com/ontology-uckang/leanonia"
rev = "v0.3.0"
```

leanonia를 로컬에 복제하였으면 `git`과 `rev` 대신 경로를 사용한다. 경로는 프로젝트 폴더를 기준으로 한 상대 경로이다.

```toml
[[require]]
name = "leanonia"
path = "../leanonia"
```

프로젝트의 `lean-toolchain`은 leanonia와 같은 버전인 `leanprover/lean4:v4.36.0`을 포함해야 한다. Lean은 다른 버전의 Lean이 컴파일한 파일을 읽지 않는다.

프로젝트에서 `lake build`를 실행하면 Lake가 leanonia를 내려받아 `.lake/packages/leanonia`에 저장하고, 프로젝트가 `import`하는 부분을 컴파일한다. 개발 컴퓨터(24 스레드)에서 Git 의존성을 가진 작은 프로젝트의 첫 빌드에는 18 s가 소요되었다. 이후의 빌드는 변경한 파일만 컴파일한다.

## 3. 예제 실행

저장소를 복제하고 전체를 빌드한다.

```text
git clone https://github.com/ontology-uckang/leanonia
cd leanonia
lake build
```

처음부터 실행한 `lake build`는 라이브러리, 시험, 예제 실행 파일 세 개를 컴파일한다. 개발 컴퓨터에서 22 s가 소요되었다.

| 실행 파일 | 폴더 | 내용 |
|---|---|---|
| `plant` | `examples/plant/` | 기본 맥락과 관점 세 개(정비, 품질, 안전)에 기록한 설비 이상, 대응 규칙 두 개, 정의식 분류 |
| `library` | `examples/library/` | 관계 개체인 대출과 예약, 공유된 미정 자리를 채우는 사건, 대출 한도가 있는 액션 |
| `caffeine` | `examples/caffeine/` | UO 단위의 수량을 가진 카페인 HPLC 분석 데이터 |

각 실행 파일은 파일을 지정하지 않으면 자기 Lean 데이터를 검사하고, 파일을 지정하면 그 파일을 검사한다.

```text
$ lake exe plant check examples/plant/line3.trig
read: 40 quads, 4 contexts (default, maintenance, quality, safety)
checked: 6 entities in 4 contexts (default, maintenance, quality, safety)
violations: 1
  context  entity         rule                           detail
  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
pending: 0
unknown vocabulary: 0
```

보고서에 위반이 있으므로 종료 코드는 1이다. 맥락 열의 `-`는 두 관점에 걸친 규칙인 대응 규칙의 행을 의미한다.

`run` 명령은 액션과 사건 단계를 메모리의 데이터에 적용하고 변경된 내용을 보고한다. 결과는 저장하지 않는다. 전체 출력은 9절에 있다.

```text
$ lake exe library run checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01 --then commit ex:ev_checkout_3
step 1: checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01
result: accepted
...
step 2: commit ex:ev_checkout_3
result: accepted
...
changes: 4
  context  entity     slot      before  after
  default  ex:loan_3  type      -       lib:Loan
  default  ex:loan_3  item      -       ex:book_2
  default  ex:loan_3  borrower  -       ex:alice
  default  ex:loan_3  dueDate   -       2026-05-01
run: accepted, 2 steps
```

`query` 명령은 실행 파일이 정의한 질의의 행을 CSV로 출력한다. plant의 질의 `equipment-units`는 `partOf` 경로를 한 번 이상 반복하여 도달하는 단위를 조회한다. 따라서 `press_1`은 `line_3`의 일부이고, `line_3`을 통해 `site_1`의 일부이다.

```text
$ lake exe plant query equipment-units
equipment,unit,label
http://example.org/plant/data#line_3,http://example.org/plant/data#site_1,"Site 1"
http://example.org/plant/data#press_1,http://example.org/plant/data#line_3,"Line 3"
http://example.org/plant/data#press_1,http://example.org/plant/data#site_1,"Site 1"
```

CSV는 IRI를 전체 형태로 기록하고, 레이블과 문자열은 큰따옴표 안에, 수는 따옴표 없이 기록한다. 수량은 수 뒤에 단위 IRI를 기록한다.

다른 명령도 모든 실행 파일에서 같은 방식으로 사용한다. 다음은 영문 README가 제시한 세 명령의 출력이다. 세 명령의 종료 코드는 모두 0이다.

```text
$ lake exe plant classify
classified: 6 entities in 4 contexts (default, maintenance, quality, safety)
memberships: 1
  context  class               entity      basis
  default  AnomalousEquipment  ex:press_1  definition(AnomalousEquipment)
$ lake exe plant shacl out --view examples/plant/line3.trig
wrote out\default.shapes.ttl
wrote out\maintenance.shapes.ttl
wrote out\quality.shapes.ttl
wrote out\safety.shapes.ttl
wrote out\default.view.nt
wrote out\maintenance.view.nt
wrote out\quality.view.nt
wrote out\safety.view.nt
$ lake exe library query current-loans
loan,name,title,due
http://example.org/library/data#loan_2,"Bob","Dune",2026-04-01
```

### 예제 데이터의 크기

다음 표는 각 예제의 데이터 파일을 `check`로 검사한 출력의 수치이다. 쿼드 수는 `read:` 줄의 값이고, 개체 수와 맥락 수는 `checked:` 줄의 값이다. 맥락 수는 온톨로지의 모든 맥락을 센다. 4절의 첫 사용 프로젝트 `lab`도 함께 비교한다.

| 실행 파일 | 파일 | 쿼드 | 개체 | 맥락 |
|---|---|---|---|---|
| `plant` | `examples/plant/line3.trig` | 40 | 6 | 4 |
| `library` | `examples/library/library.ttl` | 41 | 6 | 1 |
| `caffeine` | `examples/caffeine/caffeine.ttl` | 236 | 42 | 1 |
| `lab` | 4절의 `data.trig` | 18 | 3 | 2 |

`plant`, `library`, `caffeine`의 JSON-LD 파일(`line3.jsonld`, `library.jsonld`, `caffeine.jsonld`)도 같은 수의 쿼드와 개체를 출력한다. `library`와 `caffeine`의 출력은 다음과 같다. 두 명령의 종료 코드는 0이다.

```text
$ lake exe library check examples/library/library.ttl
read: 41 quads, 1 context (default)
checked: 6 entities in 1 context (default)
violations: 0
pending: 0
unknown vocabulary: 0
$ lake exe caffeine check examples/caffeine/caffeine.ttl
read: 236 quads, 1 context (default)
checked: 42 entities in 1 context (default)
violations: 0
pending: 0
unknown vocabulary: 9
  context  iri                                                       used as    uses  first entity
  default  http://www.w3.org/2000/01/rdf-schema#comment              predicate  7     https://example.org/caffeine-kg/d_massfrac_decaf
...
```

`caffeine.ttl`은 스키마에 없는 술어 9개를 사용하며, 이 술어들은 알 수 없는 어휘로 보고된다. 알 수 없는 어휘는 종료 코드를 변경하지 않는다(5절).

<!-- figure: sizes -->

## 4. 첫 사용

이 절은 관점 `chem` 하나를 가진 프로젝트 `lab`을 작성하고, 이 프로젝트로 TriG 파일을 검사한다.

<!-- figure: steps -->

<!-- figure: tree -->

### 1단계. Lake 프로젝트 생성

```text
lake new lab exe.toml
cd lab
```

Lake는 `lakefile.toml`, `lean-toolchain`, `Main.lean`을 작성한다. `lean-toolchain`을 열어 `leanprover/lean4:v4.36.0`이 기록되어 있는지 확인한다.

### 2단계. leanonia 추가

`lakefile.toml`을 다음 내용으로 바꾼다. 이 파일은 leanonia와 스키마를 위한 라이브러리 `Lab`을 추가한다.

```toml
name = "lab"
version = "0.1.0"
defaultTargets = ["lab"]

[[require]]
name = "leanonia"
git = "https://github.com/ontology-uckang/leanonia"
rev = "v0.3.0"

[[lean_lib]]
name = "Lab"

[[lean_exe]]
name = "lab"
root = "Main"
```

### 3단계. 스키마 작성

`Lab.lean`에 스키마를 작성한다. 기본 맥락과 관점 세 개를 가진 `examples/plant/Plant.lean`의 사본에서 시작하여, 기본 맥락과 관점 하나를 유지하고 클래스와 속성의 이름을 변경한다.

```lean
import Leanonia

namespace Lab
open Leanonia

def lab (s : String) : IRI := ⟨"http://example.org/lab#" ++ s⟩
def chem (s : String) : IRI := ⟨"http://example.org/lab/chem#" ++ s⟩
def degC : IRI := ⟨"http://qudt.org/vocab/unit/DEG_C"⟩

namespace Base

inductive Class where
  | run
  deriving DecidableEq, Repr

inductive Property where
  | label | temperature
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/lab/shapes/default#"
  Class := Class
  Property := Property
  classes := [.run]
  properties := [.label, .temperature]
  classIri
    | .run => lab "Run"
  propertyIri
    | .label => lab "label"
    | .temperature => lab "temperature"
  range
    | .label => .string
    | .temperature => .quantity [degC]
  slots
    | .run => [.label, .temperature]
  rules := [
    { name := "temperature-max", target := .classes [.run], path := .prop .temperature,
      test := .each (.atMost (.quantity ⟨150.0, degC⟩)) } ]

end Base

namespace Chem

inductive Class where
  | reaction
  deriving DecidableEq, Repr

inductive Property where
  | product
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "chem"
  shapeNamespace := "http://example.org/lab/shapes/chem#"
  Class := Class
  Property := Property
  classes := [.reaction]
  properties := [.product]
  classIri
    | .reaction => chem "Reaction"
  propertyIri
    | .product => chem "product"
  range
    | .product => .string
  slots
    | .reaction => [.product]

end Chem

inductive Aspect where
  | chem
  deriving DecidableEq, Repr

abbrev ontology : Ontology where
  name := "lab"
  base := Base.schema
  Aspect := Aspect
  aspects := [.chem]
  schema
    | .chem => Chem.schema
  graphIri
    | .chem => ⟨"http://example.org/lab/graph/chem"⟩
  prefixes := [("lab", "http://example.org/lab#"), ("chem", "http://example.org/lab/chem#"),
    ("ex", "http://example.org/lab/data#")]

def app : App ontology := {}

end Lab
```

스키마의 각 부분은 다음과 같다.

- 맥락마다 `Class`와 `Property` 열거형이 있다.
- `classIri`, `range` 같은 필드는 함수이며, 생성자마다 `match`의 경우 하나로 작성한다.
- `slots`는 클래스의 모든 개체가 값이나 표시로 기술해야 하는 속성의 목록이다.
- `rules`는 사용자의 규칙을 추가한다. `temperature-max`는 `run`의 온도가 150.0 ℃ 이하여야 한다는 규칙이다.
- `chem` 관점은 `graphIri`가 정한 이름 있는 그래프에 진술을 저장한다.
- `prefixes`는 보고서가 IRI를 축약할 때 사용하는 접두어이다.

[docs/api/schema.md](../api/schema.md)는 모든 필드와 규칙의 형태를 설명한다.

### 4단계. 빌드와 오류 메시지

`lake build`를 실행하면 빌드 과정에서 스키마가 검사된다. 다음은 `Lab.lean`의 흔한 실수 네 가지에서 Lean 4.36.0이 출력하는 메시지이다. 각 출력은 이 절의 프로젝트에서 해당 실수를 만들고 `lake build`를 실행한 결과이며, Lake의 진행 표시는 `...`로 생략하였다. 네 경우 모두 `lake build`의 종료 코드는 1이다.

`range`에서 생성자 `.temperature`를 `.temprature`로 잘못 작성한 경우:

```text
$ lake build
...
error: Lab.lean:34:6: Unknown constant `Lab.Base.Property.temprature`

Note: Inferred this name from the expected resulting type of `.temprature`:
  Property
...
```

`propertyIri`에서 `.temperature` 줄을 삭제하여 `match`의 경우가 누락된 경우:

```text
$ lake build
...
error: Lab.lean:29:2: Missing cases:
Property.temperature
...
```

`properties := [.label]`과 같이 목록에서 생성자가 누락된 경우:

```text
$ lake build
...
error: Lab.lean:20:23: could not synthesize default value for field 'properties_complete' of 'Leanonia.Schema' using tactics
error: Lab.lean:20:23: Tactic `decide` proved that the proposition
  Property.temperature ∈ [Property.label]
is false
...
```

`chem` 관점의 규칙이 기본 맥락의 속성을 사용한 경우(`path := .prop .temperature`):

```text
$ lake build
...
error: Lab.lean:69:76: Unknown constant `Lab.Chem.Property.temperature`

Note: Inferred this name from the expected resulting type of `.temperature`:
  Property
...
```

오기와 다른 맥락의 속성은 `Unknown constant`, 누락된 `match`의 경우는 `Missing cases`로 보고된다. 목록에서 누락된 생성자는 `decide`가 거짓으로 판정한 명제로 보고된다. 이러한 오류가 있으면 실행 파일이 생성되지 않는다.

### 5단계. main 함수 작성

`Main.lean`의 내용을 다음 정의 하나로 바꾼다. 이 정의는 명령줄 인수를 leanonia에 전달한다.

```lean
import Leanonia
import Lab

def main (args : List String) : IO UInt32 := Leanonia.cli Lab.ontology Lab.app args
```

### 6단계. 데이터 파일 작성

다음 데이터를 `data.trig`로 저장한다. 이 데이터에는 술어 하나의 오기 `lab:temprature`와, 사건을 기다리는 미정 자리 하나가 있다.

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

### 7단계. 데이터 검사

다음 출력은 leanonia를 경로 의존성으로 추가한 프로젝트에서 실행한 결과이다. Git 의존성을 사용하는 프로젝트에서는 빌드 작업의 수가 다를 수 있다.

```text
$ lake build
...
Build completed successfully (102 jobs).
$ lake exe lab check data.trig
read: 18 quads, 2 contexts (default, chem)
checked: 3 entities in 2 contexts (default, chem)
violations: 2
  context  entity    rule               detail
  default  ex:run_2  slot(temperature)  slot missing without a marker
  default  ex:run_3  temperature-max    value 160.0 DEG_C fails <= 150.0 DEG_C
pending: 1
  context  entity    void          detail
  chem     ex:run_1  ex:product_1  waiting for an event to fill product
unknown vocabulary: 1
  context  iri             used as    uses  first entity
  default  lab:temprature  predicate  1     ex:run_2
```

종료 코드는 1이다. 스키마의 오기는 빌드를 중단하지만, 데이터의 오기는 알 수 없는 어휘로 보고된다. 오기가 채우려던 자리는 누락된 자리로 보고된다. `--json`을 추가하면 같은 보고서를 JSON으로 출력하고, `--strict-vocabulary`를 추가하면 알 수 없는 어휘를 위반으로 센다. 모든 옵션은 [docs/api/commands.md](../api/commands.md)에 있다.

## 5. 검사 보고서 읽기

`check`의 표 보고서는 다음 절을 이 순서로 가진다.

| 절 | 출력 조건 | 내용 |
|---|---|---|
| `read:` | 파일을 검사할 때 | 중복을 제거한 쿼드 수, 쿼드가 있는 맥락, 알 수 없는 그래프가 있으면 그 수 |
| `checked:` | 항상 | 개체 수와 온톨로지의 모든 맥락 |
| `violations:` | 항상 | 위반 행의 수와 행. 열은 `context`, `entity`, `rule`, `detail`이다 |
| `pending:` | 항상 | 미정 자리의 수와 행. 열은 `context`, `entity`, `void`, `detail`이다 |
| `unknown vocabulary:` | 파일을 검사하고 `--strict-vocabulary`가 없을 때 | 알 수 없는 어휘의 수와 행. 열은 `context`, `iri`, `used as`, `uses`, `first entity`이다 |

각 절은 행이 있을 때만 열 이름을 출력한다. 1,000 이상의 수에는 쉼표를 사용한다. IRI는 `Ontology.prefixes`의 접두어 가운데 가장 긴 것으로 축약되며(예: `ex:run_2`), 일치하는 접두어가 없으면 전체 IRI로 출력된다. `context` 열은 맥락 이름이며, 한 맥락에 속하지 않는 사건 행, 대응 규칙 행, 알 수 없는 그래프의 행은 `-`이다.

7단계의 보고서에서 각 행의 원인은 다음과 같다.

1. `ex:run_2`의 술어 `lab:temprature`는 스키마에 없는 IRI이므로 알 수 없는 어휘 절에 보고된다. 가져오기는 이 진술을 저장하지 않으므로 `ex:run_2`의 온도 자리는 표시 없이 누락되고, `slot(temperature)` 위반이 된다.
2. `ex:run_3`의 온도 160.0 ℃는 규칙 `temperature-max`의 상한 150.0 ℃를 초과한다.
3. `ex:product_1`은 `hrdf:Void` 타입의 미정 자리이며, `chem` 맥락에서 `ex:run_1`의 `product` 자리에 있다. 미정 자리는 위반이 아니며 미정 절에 보고된다.

<!-- figure: annotated -->

`--json`은 같은 보고서를 JSON 객체 하나로 출력한다. 키는 다음 순서로 출력된다.

| 키 | 출력 조건 | 값 |
|---|---|---|
| `read` | 파일을 검사할 때 | `quads`, `contexts`, `unknownGraphs`를 가진 객체 |
| `contexts` | 항상 | 모든 맥락의 이름 |
| `entities` | 항상 | 개체 수 |
| `violations` | 항상 | `context`, `entity`, `rule`, `detail`을 가진 객체의 배열 |
| `pending` | 항상 | `context`, `entity`, `void`, `property`를 가진 객체의 배열 |
| `unknown` | 파일을 검사할 때 | `context`, `iri`, `usedAs`, `uses`, `entity`를 가진 객체의 배열. `--strict-vocabulary`가 있으면 `[]`이다 |

`entity`, `void`, `property`, `iri`는 전체 IRI이다. `property`는 미정 자리를 가진 속성의 IRI이고, `unknown`의 `entity`는 그 IRI를 처음 사용한 개체이다. `detail`은 표 보고서와 같으며 축약된 IRI를 사용한다. 같은 데이터의 두 보고서는 다음과 같다.

<!-- tabs: 표 보고서 | JSON 보고서 -->

```text
$ lake exe lab check data.trig
read: 18 quads, 2 contexts (default, chem)
checked: 3 entities in 2 contexts (default, chem)
violations: 2
  context  entity    rule               detail
  default  ex:run_2  slot(temperature)  slot missing without a marker
  default  ex:run_3  temperature-max    value 160.0 DEG_C fails <= 150.0 DEG_C
pending: 1
  context  entity    void          detail
  chem     ex:run_1  ex:product_1  waiting for an event to fill product
unknown vocabulary: 1
  context  iri             used as    uses  first entity
  default  lab:temprature  predicate  1     ex:run_2
```

```text
$ lake exe lab check data.trig --json
{
  "read": {"quads": 18, "contexts": ["default", "chem"], "unknownGraphs": 0},
  "contexts": ["default", "chem"],
  "entities": 3,
  "violations": [
    {"context": "default", "entity": "http://example.org/lab/data#run_2", "rule": "slot(temperature)", "detail": "slot missing without a marker"},
    {"context": "default", "entity": "http://example.org/lab/data#run_3", "rule": "temperature-max", "detail": "value 160.0 DEG_C fails <= 150.0 DEG_C"}
  ],
  "pending": [
    {"context": "chem", "entity": "http://example.org/lab/data#run_1", "void": "http://example.org/lab/data#product_1", "property": "http://example.org/lab/chem#product"}
  ],
  "unknown": [
    {"context": "default", "iri": "http://example.org/lab#temprature", "usedAs": "predicate", "uses": 1, "entity": "http://example.org/lab/data#run_2"}
  ]
}
```

<!-- /tabs -->

`--strict-vocabulary`는 알 수 없는 어휘와 다른 관점의 어휘를 위반으로 센다. 알 수 없는 술어는 `vocabulary` 위반 행 `unknown predicate <IRI>`가 되고, `unknown vocabulary` 절은 출력되지 않는다.

```text
$ lake exe lab check data.trig --strict-vocabulary
read: 18 quads, 2 contexts (default, chem)
checked: 3 entities in 2 contexts (default, chem)
violations: 3
  context  entity    rule               detail
  default  ex:run_2  vocabulary         unknown predicate lab:temprature
  default  ex:run_2  slot(temperature)  slot missing without a marker
  default  ex:run_3  temperature-max    value 160.0 DEG_C fails <= 150.0 DEG_C
pending: 1
  context  entity    void          detail
  chem     ex:run_1  ex:product_1  waiting for an event to fill product
```

`--strict-vocabulary`에는 파일이 하나 이상 필요하다. Lean 데이터에는 알 수 없는 어휘가 없기 때문이다. 파일 없이 사용하면 사용법 오류가 되며 종료 코드는 2이다.

```text
$ lake exe library check --strict-vocabulary
--strict-vocabulary needs files: the Lean data has no unknown vocabulary
usage: <exe> vocab | <exe> check [<file> [--context <graph IRI>]]... [--json] [--strict-vocabulary] | <exe> classify [<file> [--context <graph IRI>]]... [--json] | <exe> query [<query name or number> [<file> [--context <graph IRI>]]...] | <exe> quads (<file> [--context <graph IRI>])... | <exe> shacl <dir> [--view [<file> [--context <graph IRI>]]...] | <exe> run <step> [--then <step>]... [<file> [--context <graph IRI>]]... [--json], where <step> is <action> [<name>=<value>]..., commit <event IRI> or abort <event IRI>
```

`check`의 종료 코드는 다음과 같다.

| 종료 코드 | 조건 |
|---|---|
| 0 | 보고서에 위반이 없다. 미정 자리와 알 수 없는 어휘는 종료 코드를 변경하지 않는다 |
| 1 | 보고서에 위반이 있다. `--strict-vocabulary`가 있으면 알 수 없는 어휘도 위반으로 센다 |
| 2 | 명령이 작업을 수행할 수 없다. 보고서는 출력되지 않는다 |

표준 오류의 경고는 종료 코드와 표준 출력을 변경하지 않는다. 따라서 `check --json`의 출력은 경고가 있어도 유효한 JSON이다.

<!-- figure: exitcodes -->

## 6. 자리 상태

자리는 개체의 한 속성 값이 놓이는 위치와 그 상태이다. 자리 상태는 네 가지이며, RDF에서는 H-RDF 어휘(이름공간 `http://example.org/hrdf-core#`)로 기록한다. Lean 데이터에서는 `docs/api/data.md`의 도우미 함수로 작성한다.

| 상태 | 의미 | RDF 표기 | Lean 도우미 |
|---|---|---|---|
| 채워짐 | 값이 기록된 상태 | 값 | `has p x` |
| 알 수 없음 | 값이 있으나 그 값을 알지 못하는 상태 | `hrdf:Unknown` 타입의 노드. 예: `[ a hrdf:Unknown ]` | `unknown p` |
| 없음 | 값이 없다는 것이 확인된 상태 | IRI `hrdf:Absent` | `absent p` |
| 미정 | 사건이 나중에 채울 값 | `hrdf:Void` 타입의 IRI. 선택적으로 `hrdf:accepts <class>` | `void p v` |

`examples/plant/line3.trig`의 두 이상은 진동 자리에 알 수 없음과 없음을 기록한다.

```trig
ex:anomaly_85 a plant:Anomaly ;
    plant:onEquipment ex:press_1 ;
    plant:temperature [ qudt:numericValue 85.0 ; qudt:unit unit:DEG_C ] ;
    plant:vibration [ a hrdf:Unknown ] .

ex:anomaly_80 a plant:Anomaly ;
    plant:onEquipment ex:press_1 ;
    plant:temperature [ qudt:numericValue 80.0 ; qudt:unit unit:DEG_C ] ;
    plant:vibration hrdf:Absent .
```

`examples/library/library.ttl`의 미정 자리 `ex:next_book_1`은 회원만 받으며, 예약의 수령자 자리와 대출의 대출자 자리가 이 미정 자리를 공유한다.

```trig
ex:reservation_1 a lib:Reservation ; lib:item ex:book_1 ; lib:reservedBy ex:bob ;
    lib:recipient ex:next_book_1 .
ex:loan_2 a lib:Loan ; lib:item ex:book_1 ; lib:borrower ex:next_book_1 ;
    lib:dueDate "2026-04-01"^^xsd:date .
ex:next_book_1 a hrdf:Void ; hrdf:accepts lib:Member .
```

다섯 번째 경우는 자리가 기록되지 않은 경우이다. 이 경우에는 그 개체와 속성에 대한 사실이 저장되지 않는다. 스키마가 그 속성을 `slots`에 선언하였으면 `slot(p)` 규칙이 `slot missing without a marker`로 보고한다.

자리 규칙 `slot(p)`, 사용자가 작성하는 필수 규칙(`minCount 1`), 범위 규칙 `range(p)`는 각 상태를 다음과 같이 판정한다.

| 상태 | 자리 규칙 | 필수 규칙 | 범위 규칙 |
|---|---|---|---|
| 채워짐 | 만족 | 만족 | 값으로 판정 |
| 알 수 없음 | 만족 | 만족 | 만족 |
| 없음 | 만족 | 위반 | 만족 |
| 미정 | 만족 | 만족, 미정 절에 보고 | 만족 |
| 표시 없이 누락 | 위반 | 위반 | 대상 아님 |

<!-- figure: slots -->

자리 규칙은 자리의 상태가 기록되었는지를 판정하고, 필수 규칙은 값이 있는지를 판정한다. 따라서 없음 표시는 자리 규칙을 만족하지만 필수 규칙은 위반한다. 알 수 없음은 모르는 값이 있다는 기록이므로 필수 규칙을 만족한다.

미정 자리는 사건이 채울 값으로 해석하여 필수 규칙의 개수에 포함하고, 위반과 별도로 미정 절에 보고한다. 범위 규칙은 채워진 값에만 적용한다. 검사기는 알 수 없음과 미정 자리가 어떤 값이 되더라도 규칙이 성립하지 않을 때만 위반을 보고한다.

`slots`의 자리는 값이나 어느 표시(알 수 없음, 없음, 미정)로도 만족된다. 즉 `slots`는 필수 속성을 의미하지 않는다. 값을 요구하려면 `test := .minCount 1`인 규칙을 추가한다.

## 7. 명령과 종료 코드

`Leanonia.cli`는 모든 실행 파일에 같은 명령을 제공한다. 파일 인수는 8절의 입력 형식 가운데 하나인 파일이다. 파일을 지정하지 않으면 명령은 `App.data`의 Lean 데이터를 사용한다.

| 명령 | 출력 | 종료 코드 |
|---|---|---|
| `vocab` | 모든 클래스와 속성의 IRI. 한 줄에 맥락, `class` 또는 `property`, IRI | 0 |
| `check [<file>...] [--json] [--strict-vocabulary]` | 위반, 미정 자리, 알 수 없는 어휘. 표 또는 JSON | 위반이 없으면 0, 있으면 1 |
| `classify [<file>...] [--json]` | 정의식이 도출한 클래스 소속 | 0 |
| `quads <file>...` | 가져온 쿼드. N-Quads 형식 | 0 |
| `shacl <dir> [--view [<file>...]]` | 맥락마다 `<context>.shapes.ttl`, `--view`가 있으면 `<context>.view.nt` | 0 |
| `run <step> [--then <step>]... [<file>...] [--json]` | 각 단계의 결과, 검사한 규칙, 사건, 변경 | 모든 단계가 수락되면 0, 거부된 단계가 있으면 1 |
| `query [<name or number> [<file>...]]` | 질의 목록, 또는 질의 하나의 행. CSV | 0 |

모든 명령은 작업을 수행할 수 없을 때 2를 반환한다. 사용법 오류, 읽을 수 없는 파일, 파일 이름과 줄을 포함한 구문 오류, 알 수 없는 `--context` 그래프, 온톨로지 자체의 문제가 이에 해당한다. `run`은 알 수 없는 액션이나 사건에서, `query`는 알 수 없는 질의 이름에서도 2를 반환한다. 2를 반환하는 명령은 보고서를 출력하지 않는다.

```text
$ lake exe library check missing.ttl
missing.ttl: cannot read the file: no such file or directory (error code: 4058)
  file: missing.ttl
$ lake exe library run lend item=ex:book_2
unknown action lend; library has checkout, handOver, return
$ lake exe plant query no-such-query
unknown query no-such-query; plant has 1 temperatures, 2 vibrations, 3 hazards, 4 equipment-units
$ lake exe plant check examples/plant/equipment.csv --context http://example.org/plant/graph/finance
--context http://example.org/plant/graph/finance names no context of plant; use one of: http://example.org/plant/graph/maintenance, http://example.org/plant/graph/quality, http://example.org/plant/graph/safety
```

네 명령의 종료 코드는 모두 2이다. 읽을 수 없는 파일의 메시지는 운영 체제의 메시지이며, Windows에서는 두 줄이다.

`vocab`은 맥락, 종류, IRI를 탭으로 구분하여 출력한다. 다음은 `lab`의 출력이다.

```text
$ lake exe lab vocab
default	class	http://example.org/lab#Run
default	property	http://example.org/lab#label
default	property	http://example.org/lab#temperature
chem	class	http://example.org/lab/chem#Reaction
chem	property	http://example.org/lab/chem#product
```

`quads`는 스키마를 사용하지 않으므로 검사 전에 파일의 내용을 확인할 때 사용한다. 다음은 41줄 가운데 처음 4줄이다.

```text
$ lake exe library quads examples/library/library.ttl
<http://example.org/library/data#alice> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/library#Member> .
<http://example.org/library/data#alice> <http://example.org/library#name> "Alice" .
<http://example.org/library/data#bob> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/library#Member> .
<http://example.org/library/data#bob> <http://example.org/library#name> "Bob" .
...
```

파일을 읽는 명령은 표준 오류에 경고를 출력할 수 있다. 경고의 형식은 `<file>:<line>:<column>: warning: <message>`이다. 다음 예에서는 표준 출력을 파일로 보냈으므로 터미널에는 경고만 표시된다. 종료 코드는 0이다.

```text
$ lake exe plant quads examples/plant/dropped.jsonld > dropped.nq
examples/plant/dropped.jsonld:15:3: warning: ignored the key "inspecter": it does not expand to an IRI (define it in the context or set @vocab)
examples/plant/dropped.jsonld:16:3: warning: ignored the key "@comment": it has the form of a keyword, and JSON-LD has no keyword @comment
```

경고는 다음 규칙을 따른다.

- 경고는 종료 코드와 표준 출력을 변경하지 않는다.
- 파일 안의 키, 키워드, 속성, 열마다 처음 사용한 위치에서 한 번 경고한다.
- CSVW가 허용하지 않는 속성 값과 leanonia가 적용하지 않는 CSVW 기능은 파일 안의 속성과 위치(예: 열의 `required`)마다 한 번 경고한다. 열 30개가 반복하는 값이나 표 스키마가 모든 열에 주는 값은 경고 하나를 받는다. 두 열이 한 속성에 허용되지 않는 서로 다른 값을 주면(예: `"titles": ["id", 1]`과 `"titles": 5`) 첫 값만 경고를 받는다.
- 경고는 파일별로 분류되어 줄과 열의 순서로 출력된다.
- 명령은 읽기 오류보다 경고를 먼저 출력하며, 종료 코드 2로 중단할 때도 경고를 출력한다. `tableschema` 같은 오기가 다음 오류의 원인인 경우가 많기 때문이다.
- 키나 셀 안의 줄바꿈은 `\n`으로 표시되므로 경고는 한 줄이다.

모든 메시지는 [docs/api/commands.md](../api/commands.md)에 있다. 경고를 출력하는 입력은 8절에 있다.

## 8. 입력 형식

`check`, `classify`, `quads`, `shacl --view`, `run`, `query`는 같은 형식을 읽는다. 파일의 확장자가 형식을 정하며, 확장자의 대소문자는 구분하지 않는다.

| 형식 | 확장자 | 맥락 |
|---|---|---|
| N-Triples | `.nt` | 기본 맥락만 |
| N-Quads | `.nq` | 그래프 IRI가 관점을 정한다 |
| Turtle | `.ttl` | 기본 맥락만 |
| TriG | `.trig` | 그래프 IRI가 관점을 정한다 |
| JSON-LD 1.1 | `.jsonld`, `.json` | 이름 있는 그래프(`@id`를 가진 노드의 `@graph`)가 관점을 정한다 |
| CSVW | `.csv`와 `<name>.csv-metadata.json` 또는 `csv-metadata.json` | 파일 뒤의 `--context <graph IRI>`가 관점을 정한다 |

<!-- figure: formats -->

관점의 그래프 IRI는 `Ontology.graphIri`의 값이며, 기본 그래프는 기본 맥락이다. CSV 파일에는 그래프 이름이 없으므로, 관점의 그래프에 넣으려면 파일 뒤에 `--context <graph IRI>`를 작성한다. `--context`가 없는 파일은 기본 맥락에 들어간다. 다음 명령은 CSV 파일 다섯 개를 네 맥락에 넣어 plant 데이터를 검사한다. 종료 코드는 1이다.

```text
$ lake exe plant check examples/plant/equipment.csv examples/plant/anomalies.csv examples/plant/failures.csv --context http://example.org/plant/graph/maintenance examples/plant/defects.csv --context http://example.org/plant/graph/quality examples/plant/hazards.csv --context http://example.org/plant/graph/safety
read: 40 quads, 4 contexts (default, maintenance, quality, safety)
checked: 6 entities in 4 contexts (default, maintenance, quality, safety)
violations: 1
  context  entity         rule                           detail
  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
pending: 0
unknown vocabulary: 0
```

CSV 파일 `<name>.csv`의 메타데이터는 `<name>.csv-metadata.json`에서 읽고, 그 파일이 없으면 같은 폴더의 `csv-metadata.json`이 그 CSV 파일을 기술할 때 그 파일에서 읽는다. TriG, N-Quads, JSON-LD 파일 뒤의 `--context`는 오류이다.

```text
$ lake exe plant check examples/plant/line3.trig --context http://example.org/plant/graph/quality
examples/plant/line3.trig: --context applies to CSV files; name the graph inside a TriG, N-Quads or JSON-LD file
```

leanonia는 명령의 모든 파일을 읽은 뒤 변환하며, 파일 사이의 중복 쿼드를 제거한다. 따라서 한 파일이 선언한 미정 자리를 다른 파일의 사건이 채울 수 있다. Lean 데이터의 형태는 [docs/api/data.md](../api/data.md)에 있다.

사건은 H-RDF 어휘로 기록한다.

| 데이터 | RDF |
|---|---|
| 사건 | `hrdf:Event` 타입의 노드. `hrdf:fills <void>`, `hrdf:with <value>`, `hrdf:begins <entity>`, `hrdf:ends <entity>`를 가진다 |
| 사건의 상태 | `hrdf:status hrdf:Committed` 또는 `hrdf:status hrdf:Aborted`. 상태가 없는 사건은 미확정이다 |

수량은 `qudt:numericValue`와 `qudt:unit`을 가진 값 노드이며, `qudt:`는 `http://qudt.org/schema/qudt/`이다. `qudt:numericValue`는 `xsd:integer`, `xsd:decimal`, `xsd:double`을 받고, leanonia는 각 값을 정확한 십진수로 해석한다. 단위는 변환하지 않는다. 스키마가 그 속성에 나열하지 않은 단위는 위반이다.

| RDF 리터럴 | Lean 값 |
|---|---|
| `xsd:string` 또는 datatype이 없는 문자열 | `Literal.string` |
| 언어 태그가 있는 문자열 | `Literal.langString` |
| `xsd:boolean`(`true`, `false`, `1`, `0`) | `Literal.boolean` |
| `xsd:integer` | `Literal.integer` |
| `xsd:decimal` | `Literal.decimal`. 소수점 아래 자릿수를 유지한다 |
| 시간대가 없는 `xsd:date` | `Literal.date` |
| 시간대가 있거나 없는 `xsd:dateTime` | `Literal.dateTime`. 시간대가 있는 값은 UTC로 저장되므로 `09:00:00+09:00`은 `00:00:00Z`가 된다 |
| `xsd:dateTimeStamp` | `Literal.dateTime`. 리터럴은 시간대를 가져야 한다 |
| 열의 datatype과 일치하지 않는 CSV 셀(예: `integer` 열의 `twelve`) | 경고와 함께 `Literal.string`. 정수 속성의 `range` 규칙을 위반한다 |
| 다른 datatype, 다른 잘못된 어휘 형식, `xsd:double`, 시간대가 있는 날짜, UTC로 0001~9999년 밖인 날짜·시각 | `Literal.raw`. `range` 규칙을 위반한다 |

날짜·시각의 어휘 형식은 `YYYY-MM-DDThh:mm:ss`이며, 초의 소수부와 시간대(`Z`, `+hh:mm`, `-hh:mm`)는 선택이다. leanonia는 시간대의 차이를 보존하지 않으므로 `2024-01-01T09:00:00+09:00`과 `2024-01-01T00:00:00Z`는 같은 값이다. 보고서, `quads`, 렌더링, shape는 이 값을 `Z`를 붙여 기록하며, `xsd:dateTimeStamp`에서 읽은 값도 `xsd:dateTime`으로 기록한다. `LeanoniaTest/data/datetimes.ttl`의 날짜·시각 세 개 가운데 처음 두 개는 같은 시각이므로, `quads`는 쿼드 두 개를 출력한다. 종료 코드는 0이다.

```text
$ lake exe plant quads LeanoniaTest/data/datetimes.ttl
<http://example.org/meeting> <http://example.org/starts> "2024-01-01T00:00:00Z"^^<http://www.w3.org/2001/XMLSchema#dateTime> .
<http://example.org/meeting> <http://example.org/starts> "2024-01-01T09:00:00"^^<http://www.w3.org/2001/XMLSchema#dateTime> .
```

Lean 데이터에서는 `DateTime.utc 연 월 일 시 분 초`로 시간대가 있는 값을, `DateTime.unzoned`로 시간대가 없는 값을 작성한다. 초는 `Decimal`이며 생략하면 0이다. 필드는 `DateTime.fieldsValid`를 만족해야 하며, 이 범위는 가져오기가 해석하는 필드의 범위와 같다. 범위 밖의 상수는 빌드 오류가 된다. 예를 들어 `DateTime.utc 2024 2 30 0 0`에서 Lean은 다음 오류를 출력한다(파일 이름과 위치는 생략하였다).

```text
error: could not synthesize default value for parameter '_valid' using tactics
error: Tactic `decide` proved that the proposition
  DateTime.fieldsValid 2024 2 30 0 0 0 = true
is false
```

형식, 날짜, 시간대의 범위는 [docs/api/data.md](../api/data.md)에 있다.

### 표준과 다르게 처리하는 항목

가져오기는 다음 항목에서 표준과 다르게 동작한다.

- 원격 JSON-LD 컨텍스트를 내려받지 않는다. 컨텍스트를 문서 옆에 저장하고 상대 경로로 참조한다.
- leanonia가 지원하지 않는 JSON-LD 기능은 사용한 위치에서 `not supported` 오류로 가져오기를 중단한다. `@propagate: false`, `@import`, `@included`, `@json`, 타입 범위 컨텍스트가 이에 해당한다. `@nest`를 의미하는 용어의 범위 컨텍스트, `@id`와 `@type`과 `@graph` 컨테이너, 속성 기반 `@index` 컨테이너도 해당한다. `@nest` 키의 값인 중첩 객체가 `@context`, `@id`, `@reverse`, `@graph`, `@included`를 포함하여도 같은 오류로 중단한다.
- CSVW가 허용하지만 leanonia의 해석을 변경하는 값은 그 값에서 `not supported` 오류로 중단한다. URL로 지정한 `tableSchema`나 `dialect`가 이에 해당한다. 다음 dialect 값도 해당한다.
  - Encoding Standard의 UTF-8 레이블이 아닌 `encoding` 문자열(예: `latin1`)
  - ASCII 문자 하나가 아닌 `delimiter` 문자열
  - `0`이나 `1`이 아닌 정수 `headerRowCount`
  - `null`이거나 `"`가 아닌 문자열인 `quoteChar`
  - `"doubleQuote": false`, `trim`이 없는 `"skipInitialSpace": true`
  - `0`이 아닌 정수 `skipColumns`
  - `["\r\n", "\n"]`이 아닌 `lineTerminators` 문자열 또는 문자열 배열
  - `"trim": "start"` 또는 `"end"`
- CSVW 기본값과 같은 dialect 값(예: `"skipColumns": 0`)은 읽는다. `utf-8`, `utf8`처럼 UTF-8의 레이블인 `encoding`도 대소문자와 무관하게 읽는다. CSVW가 허용하지 않는 종류의 dialect 값(예: `"header": "yes"`)은 경고를 출력하고 기본값을 사용한다.
- datatype 제약 `format`, `length`, `minLength`, `maxLength`, `minimum`, `maximum`, `minInclusive`, `maxInclusive`, `minExclusive`, `maxExclusive`는 적용하지 않는다. 표 그룹과 표의 `transformations`, 표 스키마의 `foreignKeys`도 적용하지 않으며, 각각 경고를 출력한다.
- 제약을 위반한 셀은 datatype을 유지한다. CSVW는 이 셀을 문자열로 해석한다(W3C test 204). 가져오기는 이 셀을 보고하지 않으며, 스키마에 그 값의 규칙(예: 비교)이 있으면 `check`가 보고한다.
- `format`을 적용하지 않으므로 각 셀은 datatype의 표준 형식으로 해석된다. 예를 들어 `"format": "Y|N"`인 boolean 열의 `Y`는 경고와 함께 문자열이 된다.
- `xsd:decimal`로 변환한 JSON 수는 작성한 자릿수를 유지한다(예: `"79.9"^^xsd:decimal`). JSON-LD 1.1은 유효한 decimal이 아닌 `"7.99E1"^^xsd:decimal`로 기록한다.
- JSON-LD 1.1이 거부하는 일부 JSON-LD를 읽고, 오류의 원인인 키워드를 무시한다. JSON-LD 1.1은 `@type` 이외의 키워드(예: `@index`)가 노드 객체와 그 중첩 객체에 함께 있으면 `colliding keywords`를 보고한다.
- `@nest` 키의 값인 중첩 객체가 `@list`나 `@set`을 포함하면 `invalid @nest value` 오류로 중단한다. JSON-LD 1.1은 이 위치에서 `@value`만 거부하고, `@list`와 `@set`을 `@nest` 키를 가진 맵의 항목으로 센다. 따라서 `"ex:p": {"@nest": {"@list": ["a"]}}`를 리스트 `"a"`로 해석한다.
- 위의 경우에 그 맵이 `@index` 이외의 항목(예: `@id`)을 가지면 JSON-LD 1.1은 `invalid set or list object`를 보고한다. 그 맵이 최상위나 `@graph` 안에 있으면 JSON-LD 1.1은 오류 대신 `@list`를 제거한다.
- JSON-LD 1.1이 받아들이는 일부 JSON-LD에서 오류로 중단한다. `@type`과 그 별칭(예: `"type": "@type"`)을 함께 가진 노드 객체는 `colliding keywords` 오류이며, JSON-LD 1.1은 두 타입을 통합한다. `@list`와 함께 `@set`이나 `@value`를 가진 최상위 맵은 `invalid set object`나 `invalid value object` 오류이며, JSON-LD 1.1은 먼저 `@list`를 제거한다.
- `@list`와 `@graph`를 가진 최상위 맵(예: `{"@list": [1], "@graph": [...]}`)은 `@graph`의 쿼드를 빈 노드가 이름인 그래프에 넣고, `@list`에서 경고를 출력한다. JSON-LD 1.1은 먼저 `@list`를 제거하므로 맵은 `@graph`만 가지며, 쿼드는 기본 그래프에 들어간다.
- `@nest` 값을 자기 항목으로 세었을 때 `@language`만 가진 맵(예: `{"@language": "en", "@nest": {}}`)은 경고와 함께 빈 노드로의 연결을 만든다. JSON-LD 1.1은 `{"@language": "en"}`과 같이 이 맵을 제거한다.
- `"@container": "@list"`인 키 아래에서 JSON-LD 1.1은 배열 안의 `@set` 객체와 `@set` 객체 안의 배열을 중첩 리스트로 만든다. leanonia는 그 항목을 바깥 리스트에 추가하므로, `"lst": [{"@set": ["a", "b"]}]`는 리스트 `"a"`, `"b"`가 된다.
- CSVW가 허용하지 않는 CSVW 속성 값(예: `"required": "yes"`)은 경고를 받는다. CSVW의 요구에 따라 leanonia는 속성의 기본값을 사용하고, 기본값이 없으면 속성이 없는 것으로 처리한다. 이러한 값에서 leanonia는 다음 여섯 항목 가운데 다섯 항목에서 CSVW와 다르다. 두 번째 항목은 W3C 시험이 확인하지 않는 leanonia의 CSVW 해석이다.
  - 상속되는 CSVW 속성(예: `lang`)은 열에서 바깥쪽으로 찾고, 값을 결정하는 첫 수준에서 멈춘다. 더 바깥 수준의 잘못된 값은 경고하지 않는다. 모든 열이 자기 `lang`을 가지면 표의 `"lang": 1`은 경고를 받지 않으며, CSVW는 모든 잘못된 값을 경고한다.
  - 기본값이 있는 상속 속성의 잘못된 값은 자기 수준에서 그 기본값을 주므로, 바깥 수준의 값이 적용되지 않는다. `"lang": "en"`인 표 스키마 안에서 `"lang": 1`인 열은 언어 태그가 없는 문자열을 만든다. W3C의 잘못된 값 시험에는 바깥 수준이 없으므로, 이 해석과 바깥 값이 적용되는 해석을 구분하지 않는다.
  - dialect의 `"encoding": "foo"`는 `not supported` 오류이다. CSVW는 경고를 출력하고 파일을 UTF-8로 해석한다. leanonia는 알 수 없는 인코딩 이름과 leanonia가 읽지 않는 실제 인코딩(예: `latin1`)을 구분하지 못한다.
  - 문자열이 아닌 CSVW `@id`는 없는 것으로 처리되므로, 그런 `@id`를 가진 datatype은 `base`의 IRI를 가진다. CSVW는 이 값을 빈 링크로 해석하며, 빈 링크는 메타데이터 파일의 URL로 해석된다.
  - `lang`이나 `titles` 맵의 언어 태그는 BCP 47의 형태만 검사한다. 하위 태그를 레지스트리에서 확인하지 않으므로 `english`도 통과한다.
  - 대체 후 열이 없는 표 스키마(예: `"columns": {"name": "id"}`)는 `the table schema has no columns` 오류로 중단한다. CSVW는 표를 읽고 열 이름을 `_col.<n>`으로 정한다.
- CSVW 메타데이터의 `@context` 객체는 `@base`와 `@language`만 가질 수 있다(예: `"@context": ["http://www.w3.org/ns/csvw", {"@language": "en"}]`). CSVW는 이 두 속성만 허용하고 다른 속성(예: `@vocab`)에 오류를 요구하므로, 이 오류는 표준을 따른다.
- CSV 셀의 어휘 형식은 datatype `boolean`, `integer`, `decimal`, `date`, `dateTime`, `datetime`, `dateTimeStamp`, `number`, `double`, `float`과, 이 가운데 하나를 `base`로 가진 datatype에서만 검사한다. 다른 datatype(예: `gYear`)의 잘못된 셀은 datatype을 유지한다. `format`을 적용하지 않으므로 셀은 datatype의 표준 형식과 비교한다.
- CSVW 속성 `required`, `primaryKey`, `rowTitles`의 값은 검사하지만 셀에 적용하지 않는다. 누락된 값은 스키마의 자리와 규칙이 보고한다.
- `--context`는 CSV 파일 뒤에만 사용할 수 있다. TriG, N-Quads, JSON-LD는 파일 안에서 그래프 이름을 정한다.
- RDF 1.2 구문은 읽지 않는다. `@base`가 없는 상대 IRI는 파일의 위치를 기준으로 해석된다.
- 이 형식들의 W3C 시험 모음 전체를 통과하지는 않는다.

### rdflib과의 차이

rdflib 7.6.0은 다음 경우에 JSON-LD 1.1과 다르며, leanonia는 JSON-LD 1.1을 따른다. `quads`의 출력을 rdflib과 비교하면 다음 차이가 나타난다.

- 빈 노드로 확장되는 키(예: `"rel": "_:rel"`로 정의한 용어)는 트리플을 만들지 않는다. rdflib은 키 값 안의 노드의 트리플도 제거하지만, leanonia는 그 트리플을 유지하고 경고를 출력한다.
- 상대 IRI로 확장되는 키(예: `a/b:c`)는 leanonia에서 경고와 함께 트리플을 만들지 않는다. rdflib은 키를 파일 위치 기준으로 해석하여 그 술어의 트리플을 만든다.
- 역방향 속성의 값인 리스트는 `invalid reverse property value` 오류이며, `@reverse` 안의 역방향 용어의 값인 리터럴도 같은 오류이다. rdflib은 리스트 노드를 역방향 속성의 주어로 한 리스트의 트리플을 만들고, 리터럴에서는 정방향 트리플을 만든다.
- 값이 `{"@value": null}`이거나 `@language`만 가진 맵(예: `{"@language": "en"}`)인 `@list` 용어는 트리플을 만들지 않는다. JSON-LD 1.1은 이러한 값을 null로 바꾸고 값이 null인 키를 제거하기 때문이다. leanonia는 `@language` 맵에 경고도 출력하며, rdflib은 객체가 `rdf:nil`인 트리플을 만든다.
- `@value` 없이 `@language`와 다른 항목을 가진 맵(예: `{"@language": "en", "@id": "http://example.org/x"}`)은 JSON-LD 1.1에서 노드 객체이다. leanonia는 경고와 함께 `@language`를 무시하고, 그 노드로의 연결을 포함한 노드의 트리플을 만든다. rdflib은 `@language`를 가진 모든 맵을 값 객체로 해석하므로, `@value`가 없으면 트리플을 만들지 않는다.
- `@list` 객체 안의 배열(예: `"ex:p": {"@list": [["a", ["b"]], "c"]}`)은 키에 `@list` 컨테이너가 없으면 JSON-LD 1.1의 요구에 따라 바깥 리스트에 포함된다. leanonia는 리스트 `"a"`, `"b"`, `"c"`를 만들고, rdflib은 안쪽 배열마다 문자열 항목 하나(예: `"['a', ['b']]"`)를 만든다.
- `@id` 없이 `@graph`와 다른 항목(속성이나 `"@language": "en"`)을 가진 최상위 맵은 JSON-LD 1.1에서 노드 객체이므로, 그 `@graph`는 빈 노드가 이름인 그래프이다. leanonia는 `@graph`의 쿼드를 그 그래프에 넣고 `check`는 이를 알 수 없는 그래프로 보고한다. rdflib은 쿼드를 기본 그래프에 넣는다.

### 경고를 출력하는 입력

가져오기는 다음 입력마다 표준 오류에 경고를 출력한다. JSON-LD 1.1과 CSVW는 leanonia가 적용하지 않는 CSVW 기능을 제외한 각 입력을 무시하거나 대체하도록 요구한다.

- IRI로 확장되지 않는 JSON-LD 키(예: `@vocab`이 없을 때의 `temprature`), JSON-LD가 정의하지 않는 키워드 형태의 키(예: `@comment`)
- 빈 노드나 상대 IRI로 확장되는 JSON-LD 키. 키는 트리플을 만들지 않고, 값 안의 노드는 유지된다
- 키워드 형태를 가진 JSON-LD 용어, 또는 키워드 형태를 가진 용어의 `@id`나 `@reverse`. leanonia는 그 용어를 정의하지 않는다
- `@language`만 가진 JSON-LD 맵(예: `"ex:p": {"@language": "en"}`). `@value`가 없으므로 트리플을 만들지 않는다
- JSON-LD 1.1이 노드 객체에서 무시하는 키워드(예: `{"@language": "en", "@id": "http://example.org/x"}`의 `@language`, 컨텍스트 밖의 `@vocab`). 노드는 다른 항목을 유지하며, `@nest` 키의 값인 중첩 객체의 키워드는 노드의 키워드로 센다. 문자열이 아닌 `@language` 값과 `"ltr"`, `"rtl"` 이외의 `@direction` 값은 오류이다
- 그 위치에서 CSVW가 정의하지 않는 CSVW 속성(예: 열의 `titel`). `dc:title` 같은 공통 속성은 dialect에서만 경고를 받는다
- CSVW가 허용하지 않는 CSVW 속성 값(예: `"required": "yes"`). leanonia는 속성의 기본값(이 예에서는 `false`)을 사용하고, 기본값이 없으면 속성이 없는 것으로 처리한다. 허용되지 않는 배열 항목(예: `"null": ["-", 0]`의 `0`)은 제거되고 다른 항목은 유지된다. 허용되지 않는 `titles`의 언어 맵 항목도 같은 방식으로 제거된다
- leanonia가 적용하지 않는 CSVW 기능(예: datatype의 `minimum`, 표 스키마의 `foreignKeys`)
- 열의 datatype과 일치하지 않는 CSV 셀. leanonia는 그 셀을 문자열로 해석한다

## 9. 사건과 액션

`run`은 단계의 나열을 메모리의 데이터에 적용하고, 첫 번째로 거부된 단계에서 멈춘다. 결과는 저장하지 않는다. 단계는 다음 세 종류이다.

| 단계 | 효과 |
|---|---|
| `<action> [<name>=<value>]...` | `App.actions`의 액션을 이 인수로 제출한다 |
| `commit <event IRI>` | 미확정 사건을 확정한다 |
| `abort <event IRI>` | 미확정 사건을 취소한다 |

`--then`은 단계를 구분한다. 파일과 `--json`은 마지막 단계 뒤에 작성한다. 파일이 없으면 `run`은 Lean 데이터에서 시작한다. 수량 인수는 `"2.5 MilliM-PER-SEC"`와 같이 따옴표 안에 작성한다.

단계의 결과는 수락(`accepted`), 거부(`rejected`), 오류 가운데 하나이다. 오류는 인수, 기록의 구조, 사건의 상태 같은 입력의 문제이고, 거부는 입력에 문제가 없으나 규칙을 위반하는 경우이다. 각 단계는 그 단계가 변경할 수 있는 규칙만 다시 검사한다. 이 국소 검사는 새로 생긴 실패만 보고한다.

| 종료 코드 | 조건 |
|---|---|
| 0 | 모든 단계가 수락되었다 |
| 1 | 거부된 단계가 있다. 마지막 줄은 `run: rejected at step <k> of <n>`이다 |
| 2 | 사용법 오류, 모든 명령을 중단하는 오류, 실행할 수 없는 단계. 보고서는 출력되지 않는다 |

다음은 `library` 예제에서 대출 액션 `checkout`을 제출하고 그 사건을 확정한 출력이다. 종료 코드는 0이다.

```text
$ lake exe library run checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01 --then commit ex:ev_checkout_3
step 1: checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01
result: accepted
checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), loan-limit, item-one-loan)
events: 1
  event             status   fills  begins     ends
  ex:ev_checkout_3  pending  -      ex:loan_3  -
changes: 0
step 2: commit ex:ev_checkout_3
result: accepted
checked: 11 rules (default: slot(item), consistent(item), range(item), slot(borrower), consistent(borrower), range(borrower), slot(dueDate), consistent(dueDate), range(dueDate), loan-limit, item-one-loan)
events: 1
  event             status     fills  begins     ends
  ex:ev_checkout_3  committed  -      ex:loan_3  -
changes: 4
  context  entity     slot      before  after
  default  ex:loan_3  type      -       lib:Loan
  default  ex:loan_3  item      -       ex:book_2
  default  ex:loan_3  borrower  -       ex:alice
  default  ex:loan_3  dueDate   -       2026-05-01
run: accepted, 2 steps
```

1단계의 제출은 대출 `ex:loan_3`을 시작하는 미확정 사건 `ex:ev_checkout_3`을 기록한다. 미확정 사건만 시작한 개체는 현재 상태에 포함되지 않으므로 변경은 0개이다. 2단계에서 사건이 확정되면 `ex:loan_3`이 현재 상태에 포함되고, 타입과 세 자리의 변경 4개가 보고된다.

<!-- figure: events -->

같은 제출 뒤에 `abort`로 사건을 취소하면 사건의 상태는 `aborted`가 된다. 취소된 사건은 현재 상태에 영향을 미치지 않으므로 변경은 0개이다. 종료 코드는 0이다.

```text
$ lake exe library run checkout event=ex:ev_checkout_3 loan=ex:loan_3 member=ex:alice item=ex:book_2 due=2026-05-01 --then abort ex:ev_checkout_3
...
step 2: abort ex:ev_checkout_3
result: accepted
checked: 0 rules
events: 1
  event             status   fills  begins     ends
  ex:ev_checkout_3  aborted  -      ex:loan_3  -
changes: 0
run: accepted, 2 steps
```

기록은 추가만 되므로 확정된 효과는 유지된다. 효과를 되돌리려면 새 사건을 기록한다. 예를 들어 `library`의 반납 액션 `return`은 대출을 삭제하지 않고, 대출을 종료하는 사건을 기록한다. 액션 이름이 `App.actions`에 없으면 단계를 실행할 수 없으므로 종료 코드는 2이다(7절의 `lend` 예).

[docs/api/actions.md](../api/actions.md)는 범위별 인수의 해석, 국소 검사, JSON 출력을 설명한다.

## 10. 맥락과 대응 규칙

기본 맥락은 관측 사실을 기록하고, 관점 맥락은 같은 현상을 특정 분야의 어휘로 해석한다. RDF에서 기본 맥락은 기본 그래프이고, 관점 맥락은 관점마다 하나의 이름 있는 그래프이다. 관점마다 별도의 스키마가 있으므로, 관점의 기록과 규칙은 그 관점의 클래스와 속성만 사용한다.

`plant` 예제는 같은 설비 이상을 정비 관점에서 고장(`Failure`), 품질 관점에서 결함 원인(`DefectCause`), 안전 관점에서 위험(`Hazard`)으로 기록한다. 세 관점의 그래프 IRI는 `http://example.org/plant/graph/maintenance`, `http://example.org/plant/graph/quality`, `http://example.org/plant/graph/safety`이다.

대응 규칙은 조건이 성립하는 기본 맥락의 개체가 두 관점의 클래스에 함께 속하거나 함께 속하지 않아야 한다는 규칙이다. `examples/plant/Plant.lean`은 대응 규칙 두 개를 선언한다.

```lean
  bindings := [
    { left := .maintenance, leftClass := .failure, right := .quality, rightClass := .defectCause },
    { left := .quality, leftClass := .defectCause, right := .safety, rightClass := .hazard,
      when := .some (.prop .temperature) (.atLeast (.quantity ⟨80.0, degC⟩)) } ]
```

첫 번째 대응 규칙은 정비의 `Failure`와 품질의 `DefectCause`가 항상 대응해야 한다는 규칙이다. 두 번째 대응 규칙은 온도가 80.0 ℃ 이상일 때 품질의 `DefectCause`와 안전의 `Hazard`가 대응해야 한다는 규칙이다.

`examples/plant/line3.trig`의 세 이상은 다음과 같다.

| 개체 | 온도 | 정비 `Failure` | 품질 `DefectCause` | 안전 `Hazard` | 판정 |
|---|---|---|---|---|---|
| `ex:anomaly_85` | 85.0 ℃ | 있음 | 있음 | 있음 | 두 대응 규칙을 만족 |
| `ex:anomaly_80` | 80.0 ℃ | 없음 | 없음 | 있음 | `binding(DefectCause ~ Hazard)` 위반 |
| `ex:anomaly_79` | 79.9 ℃ | 없음 | 없음 | 있음 | 조건이 성립하지 않으므로 두 번째 대응 규칙은 비활성 |

<!-- figure: contexts -->

보고서는 대응 규칙의 위반을 맥락 `-`로 보고한다. 대응 규칙은 두 관점 맥락을 함께 참조하므로 한 맥락에 속하지 않기 때문이다. 내용은 개체가 속한 클래스, 속하지 않은 클래스, 활성 조건의 순서이다.

```text
  -        ex:anomaly_80  binding(DefectCause ~ Hazard)  Hazard in safety but no DefectCause in quality (when temperature >= 80.0 DEG_C)
```

대응 규칙의 활성 여부는 저장하지 않고, 현재 기본 맥락의 사실에서 계산한다. 조건은 채워진 값만 확인한다. 기본 맥락의 온도 자리에 따른 `binding(DefectCause ~ Hazard)`의 판정은 다음과 같다(해설 6장).

| 기본 맥락의 온도 | 활성 여부 | 보고 |
|---|---|---|
| 80.0 ℃ 이상의 채워진 값 | 활성 | 두 소속이 다르면 대응 규칙 위반 |
| 80.0 ℃ 미만의 채워진 값 | 비활성 | 없음 |
| 다른 단위의 채워진 값 | 비활성 | `unit(temperature)` 위반 |
| 미정 자리 | 비활성 | 미정 행 |
| 알 수 없음, 없음 | 비활성 | 없음 |

관점 그래프에 다른 관점의 어휘가 있으면 위반이다. 관점이 없는 온톨로지는 `Ontology.single`로 작성하며, `library`와 `caffeine` 예제가 이 형태이다.

## 11. 정의식 분류

정의식은 클래스의 충분조건이며, 스키마의 `defs` 필드에 기록한다. 클래스 식은 클래스 `cls`, 교집합 `and`, 존재 제한 `some path e`로 구성된다. `classify`는 정의식이 도출한 소속을 출력하며, 정의식은 서로를 참조할 수 있다. 분류의 결과는 기록된 타입에서 시작한 정의식의 최소 고정점과 같다.

`plant`의 `AnomalousEquipment`는 이상(`Anomaly`)이 `onEquipment`로 연결된 설비이다.

```lean
    { cls := .anomalousEquipment,
      expr := .and (.cls .equipment) (.some (.inv .onEquipment) (.cls .anomaly)) },
```

`line3.trig`의 세 이상은 모두 `ex:press_1`에서 발생하였으므로 `ex:press_1`만 분류된다. `ex:line_3`과 `ex:site_1`은 설비이지만 연결된 이상이 없다. 다음 출력의 종료 코드는 0이다.

```text
$ lake exe plant classify examples/plant/line3.trig
read: 40 quads, 4 contexts (default, maintenance, quality, safety)
classified: 6 entities in 4 contexts (default, maintenance, quality, safety)
memberships: 1
  context  class               entity      basis
  default  AnomalousEquipment  ex:press_1  definition(AnomalousEquipment)
```

<!-- figure: classify -->

`caffeine`의 Lean 데이터에서는 두 분석이 `CaffeineAssay`로 분류된다.

```text
$ lake exe caffeine classify
classified: 42 entities in 1 context (default)
memberships: 2
  context  class          entity                                         basis
  default  CaffeineAssay  https://example.org/caffeine-kg/assay_decaf    definition(CaffeineAssay)
  default  CaffeineAssay  https://example.org/caffeine-kg/assay_regular  definition(CaffeineAssay)
```

분류된 소속은 규칙의 대상에 포함되지 않는다. 규칙은 데이터가 기록한 클래스에 적용되며, 이는 SHACL의 `sh:targetClass`와 같다. `--json`은 소속을 JSON으로 출력한다. [docs/api/classification.md](../api/classification.md)는 보고서를 설명한다.

## 12. 질의

질의는 실행 파일의 `App.queries`에 Lean 값으로 작성한다. 질의는 한 맥락 안의 트리플 원자와 클래스 원자로 구성되며, 경로에는 `prop`, `inv`, `seq`, `alternative`, `plus`, `zeroOrMore`를 사용할 수 있다. 질의 목록과 보고서는 `alternative a b`를 `(a|b)`로, `zeroOrMore a`를 `(a)*`로 표시한다. 인수 없는 `query`는 질의 목록을 출력한다.

```text
$ lake exe plant query
queries: 4
  1  temperatures  default  pattern  anomaly, equipment, temperature
     ?anomaly a Anomaly . ?anomaly onEquipment ?e . ?e label ?equipment . ?anomaly temperature ?temperature
  2  vibrations  default  pattern  anomaly, temperature, vibration
     ?anomaly a Anomaly . ?anomaly temperature ?temperature . ?anomaly vibration ?vibration
  3  hazards  safety  pattern  anomaly, severity
     ?anomaly a Hazard . ?anomaly severity ?severity
  4  equipment-units  default  path  equipment, unit, label
     ?equipment a Equipment . ?equipment (partOf)+ ?unit . ?unit label ?label
```

질의 `equipment-units`는 경로 `(partOf)+`를 사용한다. `ex:press_1`의 `partOf`는 `ex:line_3`이고 `ex:line_3`의 `partOf`는 `ex:site_1`이므로, 결과는 다음 세 행이다. 종료 코드는 0이다.

```text
$ lake exe plant query equipment-units
equipment,unit,label
http://example.org/plant/data#line_3,http://example.org/plant/data#site_1,"Site 1"
http://example.org/plant/data#press_1,http://example.org/plant/data#line_3,"Line 3"
http://example.org/plant/data#press_1,http://example.org/plant/data#site_1,"Site 1"
```

<!-- figure: query -->

질의 번호는 `App.queries`에서 질의의 위치이며, 질의를 추가하거나 순서를 변경하면 함께 변경된다. 따라서 스크립트에서는 이름을 사용한다. 행이 없는 질의의 종료 코드도 0이고, 알 수 없는 질의 이름의 종료 코드는 2이다.

질의 변수는 채워진 값에만 대응하며, 알 수 없음, 없음, 미정인 자리에는 대응하지 않는다. 예를 들어 질의 `vibrations`의 결과에는 진동이 알 수 없음인 `anomaly_85`와 없음인 `anomaly_80`이 포함되지 않는다. `query`는 가져오기 진단과 알 수 없는 어휘를 출력하지 않으므로, 먼저 `check`를 실행한다. [docs/api/queries.md](../api/queries.md)는 질의의 작성과 CSV 형식을 설명한다.

경로 원자는 그래프에 나타나는 값(`Graph.Occurs`)에서만 시작한다. 그래프에 나타나는 값은 개체이거나 어느 칸의 채워진 값이다. 0회로 통과할 수 없는 경로에서는 이 조건이 결과를 변경하지 않는다(`Graph.sat_path_iff`). `zeroOrMore`처럼 0회로 통과할 수 있는 경로는 시작 값 자체에 도달하므로, 이 조건은 그래프에 없는 시작 값의 행을 제외한다.

예를 들어 plant 데이터에서 `ex:press_1`에서 시작한 `(partOf)*`의 `?unit`은 `press_1`, `line_3`, `site_1`의 세 행이다. 데이터에 없는 `ex:press_9`에서 시작하면 행이 없다. SPARQL은 `ex:press_9 plant:partOf* ?unit`에 `ex:press_9`의 행을 반환한다. [docs/api/queries.md](../api/queries.md)의 `unitsOrSelf`와 `fromMissing`이 이 두 질의이다.

## 13. 중첩 형상

값 시험 `property path t`는 값 노드에서 경로 `path`가 도달하는 칸이 시험 `t`를 만족하는지 판정한다. 값 노드는 바깥 시험이 읽는 채워진 값이며, 이 값 시험은 SHACL의 `sh:node`에 해당한다. `ValueTest.node [(p, t), (q, u)]`는 목록의 모든 쌍을 만족하는 값 시험이며, 빈 목록은 모든 값이 만족한다.

이 절은 4절의 `lab` 스키마에 시료 클래스 `sample`과 속성 `uses`를 추가하고, 실험에 사용한 모든 시료가 라벨을 가지는지 검사한다. `Lab.lean`의 `namespace Base` 블록을 다음 내용으로 바꾼다.

```lean
namespace Base

inductive Class where
  | run | sample
  deriving DecidableEq, Repr

inductive Property where
  | label | temperature | uses
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "http://example.org/lab/shapes/default#"
  Class := Class
  Property := Property
  classes := [.run, .sample]
  properties := [.label, .temperature, .uses]
  classIri
    | .run => lab "Run"
    | .sample => lab "Sample"
  propertyIri
    | .label => lab "label"
    | .temperature => lab "temperature"
    | .uses => lab "uses"
  range
    | .label => .string
    | .temperature => .quantity [degC]
    | .uses => .entity .sample
  slots
    | .run => [.label, .temperature]
    | .sample => []
  rules := [
    { name := "temperature-max", target := .classes [.run], path := .prop .temperature,
      test := .each (.atMost (.quantity ⟨150.0, degC⟩)) },
    { name := "sample-labelled", target := .classes [.run], path := .prop .uses,
      test := .each (.property (.prop .label) (.minCount 1)) } ]

end Base
```

규칙 `sample-labelled`는 `run`의 `uses` 값마다 `label`의 값이 하나 이상 있어야 한다는 규칙이다. 알 수 없음, 없음, 미정 표시는 값 노드가 아니며, `each`는 채워진 값에만 값 시험을 적용한다. 리터럴과 수량에서 정방향 경로는 값에 도달하지 않으므로, `uses`의 값이 문자열이면 중첩 시험 `minCount 1`이 실패한다.

다음 데이터를 `samples.ttl`로 저장한다. `run_4`는 라벨이 있는 시료와 라벨이 없는 시료를 사용하고, `run_5`는 라벨이 미정인 시료를 사용한다.

```turtle
@prefix lab:  <http://example.org/lab#> .
@prefix qudt: <http://qudt.org/schema/qudt/> .
@prefix unit: <http://qudt.org/vocab/unit/> .
@prefix hrdf: <http://example.org/hrdf-core#> .
@prefix ex:   <http://example.org/lab/data#> .

ex:run_4 a lab:Run ;
    lab:label "Run 4" ;
    lab:temperature [ qudt:numericValue 65.0 ; qudt:unit unit:DEG_C ] ;
    lab:uses ex:sample_1, ex:sample_2 .

ex:run_5 a lab:Run ;
    lab:label "Run 5" ;
    lab:temperature [ qudt:numericValue 70.0 ; qudt:unit unit:DEG_C ] ;
    lab:uses ex:sample_3 .

ex:sample_1 a lab:Sample ;
    lab:label "Sample 1" .

ex:sample_2 a lab:Sample .

ex:sample_3 a lab:Sample ;
    lab:label ex:label_3 .

ex:label_3 a hrdf:Void .
```

`lake build`로 다시 빌드한 뒤 검사한다. 종료 코드는 1이다.

```text
$ lake exe lab check samples.ttl
read: 19 quads, 1 context (default)
checked: 5 entities in 2 contexts (default, chem)
violations: 1
  context  entity    rule             detail
  default  ex:run_4  sample-labelled  value ex:sample_2 fails (label has at least 1 value)
pending: 1
  context  entity       void        detail
  default  ex:sample_3  ex:label_3  waiting for an event to fill label
unknown vocabulary: 0
```

`run_4`의 위반 상세는 시험을 만족하지 않은 값 노드 `ex:sample_2`와 중첩 시험의 문구를 기록한다. 중첩 시험의 문구 `(label has at least 1 value)`는 경로와 시험으로 구성된다. `run_5`는 위반으로 보고되지 않는다. `sample_3`의 미정 라벨이 채워지면 시험이 성립할 수 있으므로 `run_5`의 판정은 미정이다. 미정 목록은 미정 자리를 가진 개체 `ex:sample_3`을 기록하며, 바깥 규칙과 대상 개체 `ex:run_5`는 기록하지 않는다.

활성 조건의 `some`도 중첩 형상을 포함할 수 있다. 규칙은 중첩 형상이 읽는 미정 자리를 어떻게 채워도 조건이 성립할 때만 활성이다. 예를 들어 `when := .some (.prop .uses) (.property (.prop .label) (.minCount 1))`인 규칙은 `run_4`에서 활성이고, 라벨이 미정인 시료만 사용하는 `run_5`에서는 활성이 아니다. `some`의 경로가 도달하는 미정 자리는 중첩 형상이 읽지 않는다. 경로가 미정 자리에만 도달하는 개체에서 `some`은 성립하지 않으며, `not (some ...)`인 조건은 활성이다.

`shacl`은 중첩 형상을 `sh:node`로 내보낸다. 다음 명령의 종료 코드는 0이다.

```text
$ lake exe lab shacl out
wrote out\default.shapes.ttl
wrote out\chem.shapes.ttl
```

`default.shapes.ttl`에서 규칙 `sample-labelled`는 다음 shape가 된다.

```text
shapes:sample-labelled a sh:PropertyShape ;
  sh:targetClass lab:Run ;
  sh:path lab:uses ;
  sh:or (
    [ sh:class hrdf:Unknown ]
    [ sh:hasValue hrdf:Absent ]
    [ sh:class hrdf:Void ]
    [
      sh:node [
        sh:property [
          sh:path lab:label ;
          sh:qualifiedValueShape [ sh:not [ sh:hasValue hrdf:Absent ] ] ;
          sh:qualifiedMinCount 1
        ]
      ]
    ]
  ) .
```

`sh:or`의 앞 세 항은 표시를 통과시키고, 넷째 항의 `sh:node`는 채워진 값에 중첩 시험의 shape를 적용한다. `ValueTest.node`는 쌍마다 `sh:node` 하나를 기록하며, SHACL은 한 노드의 모든 `sh:node`를 요구한다. `minCountOf`와 `maxCountOf` 안의 중첩 형상은 `sh:qualifiedValueShape` 안의 `sh:node`가 된다.

`shacl`은 역방향 단계로 시작할 수 있는 중첩 경로를 거부한다. SHACL 엔진은 표시 값 노드에서도 중첩 형상을 평가하며, 역방향 단계는 표시에서 다른 개체로 진행하기 때문이다. 예를 들어 시료마다 그 시료를 사용한 실험이 하나 이하인지 검사하는 다음 규칙을 `rules`에 추가하면, `shacl`은 종료 코드 2로 종료한다.

```lean
    { name := "single-use", target := .classes [.run], path := .prop .uses,
      test := .each (.property (.inv .uses) (.maxCount 1)) }
```

```text
$ lake exe lab shacl out
default: rule single-use: the path of a nested shape may start with an inverse step; SHACL engines also evaluate a nested shape at a marker and would continue from the marker
```

역방향 단계는 규칙의 경로에 작성한다. `target := .classes [.sample], path := .inv .uses, test := .maxCount 1`인 규칙은 `sample`의 개체에서 같은 조건을 검사하며, `shacl`은 이 규칙을 내보낸다. 중첩 형상의 다른 거부 조건은 15절에 있다.

## 14. 스키마 합성

스키마를 코어와 모듈로 나누어 작성하고 `Schema.extend`로 합성할 수 있다. 모듈은 `Extension B` 타입의 값이며, `B`는 기반 스키마이다. 모듈의 필드는 `Schema`의 필드와 이름이 같으며, `name`과 `shapeNamespace`는 없다. `parents`, `range`, `slots`, `rules`, `defs`는 기반의 클래스와 속성을 `.inl`로, 모듈의 클래스와 속성을 `.inr`로 참조한다.

다음 모듈은 13절의 스키마에 HPLC 실험 클래스 `hplcRun`과 속성 `column`을 추가한다. `hplcRun`의 상위 클래스는 코어의 `run`이며, 모듈 규칙 `hplc-temperature-max`는 코어 속성 `temperature`를 사용한다. 이 블록을 `Lab.lean`의 `end Base` 다음에 추가한다.

```lean
namespace Hplc

inductive Class where
  | hplcRun
  deriving DecidableEq, Repr

inductive Property where
  | column
  deriving DecidableEq, Repr

abbrev ext : Extension Base.schema where
  Class := Class
  Property := Property
  classes := [.hplcRun]
  properties := [.column]
  classIri
    | .hplcRun => lab "HplcRun"
  propertyIri
    | .column => lab "column"
  parents
    | .hplcRun => [.inl .run]
  range
    | .column => .string
  slots
    | .inr .hplcRun => [.column]
    | _ => []
  rules := [
    { name := "hplc-temperature-max", target := .classes [.inr .hplcRun],
      path := .prop (.inl .temperature), test := .each (.atMost (.quantity ⟨40.0, degC⟩)) } ]

end Hplc
```

`ontology`의 `base`를 합성한 스키마로 바꾼다. 다른 필드는 변경하지 않는다.

```lean
abbrev ontology : Ontology where
  name := "lab"
  base := Base.schema.extend Hplc.ext
```

합성한 스키마의 클래스 타입은 `Base.Class ⊕ Hplc.Class`이고, 속성 타입은 `Base.Property ⊕ Hplc.Property`이다. `vocab`은 코어의 어휘 다음에 모듈의 어휘를 출력한다.

```text
$ lake exe lab vocab
default	class	http://example.org/lab#Run
default	class	http://example.org/lab#Sample
default	class	http://example.org/lab#HplcRun
default	property	http://example.org/lab#label
default	property	http://example.org/lab#temperature
default	property	http://example.org/lab#uses
default	property	http://example.org/lab#column
chem	class	http://example.org/lab/chem#Reaction
chem	property	http://example.org/lab/chem#product
```

다음 데이터를 `hplc.ttl`로 저장하고 검사한다. 종료 코드는 1이다.

```turtle
@prefix lab:  <http://example.org/lab#> .
@prefix qudt: <http://qudt.org/schema/qudt/> .
@prefix unit: <http://qudt.org/vocab/unit/> .
@prefix ex:   <http://example.org/lab/data#> .

ex:hplc_1 a lab:HplcRun ;
    lab:label "HPLC 1" ;
    lab:temperature [ qudt:numericValue 35.0 ; qudt:unit unit:DEG_C ] ;
    lab:column "C18" .

ex:hplc_2 a lab:HplcRun ;
    lab:label "HPLC 2" ;
    lab:temperature [ qudt:numericValue 160.0 ; qudt:unit unit:DEG_C ] .
```

```text
$ lake exe lab check hplc.ttl
read: 11 quads, 1 context (default)
checked: 2 entities in 2 contexts (default, chem)
violations: 3
  context  entity     rule                  detail
  default  ex:hplc_2  slot(column)          slot missing without a marker
  default  ex:hplc_2  temperature-max       value 160.0 DEG_C fails <= 150.0 DEG_C
  default  ex:hplc_2  hplc-temperature-max  value 160.0 DEG_C fails <= 40.0 DEG_C
pending: 0
unknown vocabulary: 0
```

`hplc_2`는 모듈의 자리에서 도출된 `slot(column)`, 코어 규칙 `temperature-max`, 모듈 규칙 `hplc-temperature-max`를 위반한다. 코어 규칙은 `run`의 하위 클래스인 `hplcRun`의 개체에도 적용된다. 모듈은 `slots`의 `.inl` 경우로 코어 클래스에 자리를 추가할 수도 있으며, 이 자리도 `slot(p)` 규칙을 생성한다.

합성한 스키마는 기반 스키마의 이름과 shape 이름공간을 사용한다. 따라서 보고서의 맥락은 `default`이며, `shacl`은 모듈 규칙의 shape도 `default.shapes.ttl`에 작성한다. 이 파일에서 코어 규칙 `temperature-max`의 shape는 `sh:targetClass lab:Run`과 `sh:targetClass lab:HplcRun`을 함께 가진다. 이름을 변경하려면 `base := { Base.schema.extend Hplc.ext with name := "core" }`로 작성한다. 이 경우 보고서의 맥락과 shape 파일의 이름이 `core`로 변경된다.

서로 참조하지 않는 두 모듈 `X`와 `Y`는 `B.extend (X.also Y)`로 합성한다. 모듈이 다른 모듈 `X`의 클래스나 속성을 참조하면, 그 모듈을 `Extension (B.extend X)`로 작성한다.

모듈의 클래스나 속성이 코어와 같은 IRI나 이름을 가지면, `check`는 문제를 출력하고 종료 코드 2로 종료한다. 다음은 `hplcRun`의 IRI를 `lab "Run"`으로 작성한 경우의 출력이다.

```text
$ lake exe lab check hplc.ttl
default: duplicate class IRI http://example.org/lab#Run
default: duplicate class name Run
```

## 15. SHACL 내보내기

`shacl <dir>`은 맥락마다 SHACL Core shape 파일 `<context>.shapes.ttl` 하나를 작성한다. 스키마의 각 규칙은 이름 있는 shape 하나가 된다. leanonia가 스키마에서 도출하는 규칙 `slot(p)`, `consistent(p)`, `range(p)`, `unit(p)`도 각각 shape 하나가 된다. 자리 상태는 H-RDF 어휘와 `sh:or`, `sh:not`으로 표현한다.

규칙의 모든 시험, 경로, 대상은 다음과 같이 SHACL Core의 형태로 내보낸다.

- `not t`는 미정 자리를 모두 `t`에 불리하게 해석한 `t`의 shape에 `sh:not`을 적용한다. 따라서 `not t`는 미정 자리를 어떻게 채워도 `t`가 성립할 때만 위반이다.
- `equals`, `disjoint`, `lessThan`, `lessThanOrEquals`는 `sh:equals`, `sh:disjoint`, `sh:lessThan`, `sh:lessThanOrEquals`가 된다. 이 shape는 일부 개체를 비교 없이 통과시키는 `sh:or` 안에 있다. `equals`는 경로와 `p`의 두 쪽 모두 채워진 값이 없는 개체를 통과시키고, 나머지 세 가지는 한쪽에 채워진 값이 없는 개체를 통과시킨다. SHACL 엔진은 문자열과 IRI도 순서로 비교하므로, 순서 비교는 두 쪽이 같은 종류의 수, 날짜, 날짜·시각일 것도 요구한다.
- `alternative`와 `zeroOrMore`는 `sh:alternativePath`와 `sh:zeroOrMorePath`가 된다. 대상 `objectsOf p`는 `sh:targetObjectsOf p`가 되며, 이 대상이 함께 선택하는 리터럴과 값 노드는 보호 조건이 통과시킨다.
- `minLength`와 `maxLength`는 `sh:minLength`와 `sh:maxLength`가 된다. `pattern`은 문자 클래스 하나와 횟수로 구성된 `sh:pattern`과, 끝의 줄바꿈을 거부하는 두 번째 `sh:pattern`이 된다. Python의 `$`는 마지막 줄바꿈 앞에서도 일치하기 때문이다.
- 범위 `dateTime`과 `dateTimeStamp`는 어휘 형식의 패턴을 가진 `xsd:dateTime`, `langString`은 `rdf:langString`, `datatypes`는 자료형들의 `sh:or`가 된다. pySHACL은 `xsd:dateTimeStamp` 리터럴을 문자열로 비교하므로, 렌더링은 모든 날짜·시각을 `xsd:dateTime`으로 기록한다.
- 값 시험 `property path t`는 `t`의 shape를 가진 `sh:node`가 된다(13절).

`--view [<file>...]`를 추가하면 현재 상태의 렌더링을 맥락마다 `<context>.view.nt`로 작성한다. 다음 명령의 종료 코드는 0이며, 경로 구분자는 운영 체제의 구분자이다.

```text
$ lake exe plant shacl out --view examples/plant/line3.trig
wrote out\default.shapes.ttl
wrote out\maintenance.shapes.ttl
wrote out\quality.shapes.ttl
wrote out\safety.shapes.ttl
wrote out\default.view.nt
wrote out\maintenance.view.nt
wrote out\quality.view.nt
wrote out\safety.view.nt
```

`lab`의 `default.shapes.ttl`에서 자리 규칙 `slot(temperature)`는 다음 shape가 된다.

```text
<http://example.org/lab/shapes/default#slot(temperature)> a sh:PropertyShape ;
  sh:targetClass lab:Run ;
  sh:path lab:temperature ;
  sh:minCount 1 .
```

<!-- figure: shacl -->

내보내기는 검사 보고서의 다음 항목을 제외한다. SHACL Core는 맥락 사이의 조건이나 사건 기록에 대한 조건을 표현할 수 없기 때문이다.

- 관점 사이의 대응 규칙
- 미정 자리
- 사건 위반 `void(p)`, `fill-conflict`, `fill-type`, `status-conflict`
- 관점 그래프의 다른 관점 어휘와 알 수 없는 어휘
- 정의식이 도출한 소속. 규칙은 `sh:targetClass`와 같이 데이터가 기록한 클래스에 적용된다

`shacl`은 SHACL Core가 규칙의 의미를 표현할 수 없으면 규칙의 이름을 출력하고 종료 코드 2로 내보내기를 거부한다.

- 표시로 끝날 수 있는 단계 뒤의 역방향 단계(예: 경로 `madeBy/^madeBy`). `p/(q)*/^r`도 해당하며, `(q)*`는 0회로 통과할 수 있다
- 역방향 단계로 시작할 수 있는 중첩 형상의 경로. SHACL 엔진은 표시 값 노드에서도 중첩 형상을 평가한다. 중첩 형상의 경로에는 앞 항목의 조건도 적용된다
- 0회로 통과할 수 있는 경로를 가진 중첩 형상의 `lessThan`이나 `lessThanOrEquals`(예: 경로 `(part)*`). 표시 값 노드에서 이 경로는 표시 노드 자체에 도달하며, pySHACL은 순서 비교가 빈 노드에 도달하면 검증을 중단한다
- 언어 태그가 있는 문자열을 나열한 `oneOf`. SHACL 엔진은 언어 태그를 대소문자의 구분 없이 비교한다
- 문자가 없거나 시작이 끝보다 뒤인 구간을 가진 `pattern`. SHACL 엔진은 이 정규식을 거부한다
- 최대 길이가 최소 길이보다 작거나 반복 횟수가 2147483647을 초과하는 `pattern`. SHACL 엔진은 이 정규식도 거부한다
- 제어 문자를 허용하는 `pattern`. 값의 끝에 있는 줄바꿈의 판정이 SHACL 엔진마다 다르다
- 값이 0인 `minLength`. 검사기와 SHACL은 수량(RDF의 빈 노드)을 위반으로 판정하지만, pySHACL은 이 빈 노드를 통과시킨다
- 0회로 통과할 수 있거나 역방향 단계로 시작하는 경로를 가진, `objectsOf p` 대상의 `lessThan`이나 `lessThanOrEquals`. 비교가 시험의 중첩 형상 안에 있으면 규칙의 경로에, 활성 조건의 중첩 형상 안에 있으면 `some`의 경로에 이 조건을 적용한다. `sh:targetObjectsOf`는 빈 노드도 선택하며, pySHACL은 보호 조건이 통과시킨 빈 노드에서도 비교를 수행하므로 검증을 중단할 수 있다
- shape가 15단계 이상 중첩되는 규칙. pySHACL 0.40.2는 기본 설정에서 이 깊이에 도달하면 검증을 중단한다. 검사기에는 깊이의 제한이 없다
- 내보내기가 예약한 규칙 이름이나 IRI, 파일 이름이 될 수 없는 맥락 이름

`pattern`과 값이 0인 `minLength`의 위 조건은 중첩 형상 안의 시험에도 적용한다.

수량을 나열한 `oneOf`는 `Schema.problems`가 모든 명령에서 거부한다. `shacl --view`는 렌더링과 `check`가 다른 값을 보는 다음 데이터도 거부한다.

- 출력 후 다른 값으로 해석되는 리터럴을 가진 Lean 데이터
- UTC로 0001~9999년 밖인 `xsd:dateTime` 원시 리터럴. leanonia는 이 리터럴을 날짜·시각으로 해석하지 않지만, SHACL 엔진은 날짜·시각으로 해석한다
- 한쪽에 채워진 값과 표시 또는 미정 자리가 함께 있는 쌍 비교. SHACL은 모든 값 노드를 비교한다
- 대문자를 포함한 언어 태그에 도달하는 `equals`나 `disjoint`
- 알 수 없음, 미정 자리, 수량에 도달하는 `lessThan`이나 `lessThanOrEquals`. RDF는 이 값을 빈 노드로 기록하며, SHACL 엔진은 빈 노드의 순서 비교에서 검증을 중단한다
- `_:x`로 이름을 붙인 개체에 도달하는 길이 시험이나 `pattern`. 렌더링은 이 개체를 `urn:leanonia:blank:` IRI로 기록한다
- IRI가 `urn:leanonia:blank:`로 시작하는 개체. 렌더링은 이 접두어를 `_:x` 개체의 IRI에 사용한다
- 한 속성에 텍스트가 같고 언어 태그가 대소문자만 다른 두 값을 가진 개체(예: `"hello"@en-US`와 `"hello"@en-us`). RDF는 두 값을 하나의 값으로 센다

쌍 비교, 길이 시험, `pattern`에 대한 위 조건은 중첩 형상이 도달하는 값 노드에도 적용되며, 거부 메시지는 그 값 노드를 기록한다.

일치 정리 `Leanonia.Shacl.shacl_agreement`는 렌더링된 현재 상태, 즉 `shacl <dir> --view [<file>...]`가 작성한 `<context>.view.nt`를 대상으로 하며, 입력 파일은 대상이 아니다. pySHACL에서 `check`와 같은 위반을 얻으려면 `.view.nt` 파일을 `inference="none"`으로 검증하고, rdflib의 리터럴 정규화를 사용하지 않는다(`rdflib.NORMALIZE_LITERALS = False`).

렌더링 대신 입력 파일을 검증하면 pySHACL은 다음 경우에 `check`와 다르게 판정한다.

| 경우 | 입력 파일 | 렌더링 |
|---|---|---|
| 확정된 사건이 개체를 종료함(예: 반납된 대출) | pySHACL은 종료된 개체도 검사한다 | `check`와 같다 |
| `sh:in`은 항을 비교하므로 `"007"`, `"1"`, `"05.34"`는 7, true, 5.34와 다르다 | 추가 위반 | `check`와 같다 |
| 한 자리의 빈 노드 알 수 없음 표시 두 개 | pySHACL은 값 두 개로 센다 | `check`와 같다 |
| 수량의 값 `"INF"`, `"1e5"`, `" 2.5"` | rdflib 정규화가 일부 위반을 제거한다 | 정규화를 사용하지 않으면 `check`와 같다 |
| 자기 사실을 가진 미정 노드 | 경로가 미정 노드를 통과한다 | `check`와 같다 |
| 리터럴의 시간대, 지수, 공백 | rdflib 정규화가 위반을 제거한다 | 정규화를 사용하지 않으면 `check`와 같다 |
| 연도가 1부터 9999 밖인 날짜 | 추가 위반 | 추가 위반 |
| `100.0000000000000001` 같은 `xsd:double` 값 | rdflib이 반올림한다 | `check`와 같다 |
| 대소문자가 다른 언어 태그 | rdflib은 대소문자를 무시한다 | rdflib은 대소문자를 무시한다 |
| 마이크로초 아래에서만 다른 날짜·시각(예: `00:00:00.0000001Z`와 `00:00:00.0000002Z`) | rdflib은 같은 시각으로 해석한다 | rdflib은 같은 시각으로 해석한다 |
| 데이터의 `rdfs:subClassOf` 트리플 | `sh:targetClass`와 `sh:class`의 범위를 확장한다 | `check`와 같다 |

이 차이를 피하려면 `--view`의 출력을 검증하고, 리터럴 정규화를 사용하지 않으며, 데이터 그래프에 `rdfs:subClassOf`를 포함하지 않는다. 연도가 1부터 9999 밖인 날짜, 소수 초가 6자리를 초과하는 날짜·시각, 언어 태그가 있는 문자열의 `oneOf` 목록도 사용하지 않는다. [docs/api/shacl.md](../api/shacl.md)는 각 규칙 형태가 생성하는 shape를 나열한다.

## 16. 정리와 공리 확인

라이브러리는 다음 정리를 Lean으로 증명하며, `lake build`가 모든 증명을 검사한다. 각 정리는 공리 `propext`, `Classical.choice`, `Quot.sound` 이외의 공리를 사용하지 않는다. 증명은 `sorry`, `admit`, `native_decide`를 사용하지 않는다.

| 정리 | 파일 | 내용 |
|---|---|---|
| `Leanonia.check_sound`, `check_complete` | `Leanonia/CheckSound.lean` | `check d`가 위반을 보고하지 않는 것은 `d.Satisfies`가 성립하는 것과 동치이다. `d.Satisfies`는 모든 스키마 규칙이 성립하고, 값과 미정 자리를 함께 가진 자리가 없고, 모든 사건 규칙과 대응 규칙이 성립한다는 의미이다 |
| `Leanonia.Test.not_holds_iff`, `Test.not_settled_iff` | `Leanonia/Semantics.lean` | `not t`의 `Holds`는 `t`의 `Settled`가 성립하지 않는 것과 동치이고, `not t`의 `Settled`는 `t`의 `Holds`가 성립하지 않는 것과 동치이다 |
| `Leanonia.Graph.mem_instances`, `Graph.classified_fixpoint`, `Graph.classified_least` | `Leanonia/ClassifySound.lean` | 분류기가 개체를 클래스에 나열하는 것은, 기록된 타입에서 시작한 정의식의 최소 고정점이 그 소속을 포함하는 것과 동치이다 |
| `Leanonia.apply_preserves`, `localCheck_sound` | `Leanonia/Preserve.lean` | `d.Satisfies`가 성립하고 `d.apply step`이 단계를 수락하면, 새 데이터셋 `d'`에서도 `d'.Satisfies`가 성립한다 |
| `Leanonia.apply_preserves_rules`, `localCheck_rules_sound` | `Leanonia/Preserve.lean` | 스키마 규칙과 대응 규칙만 가정한 경우의 보존이다. `d.RulesHold`와 `d.BindingsHold`가 성립하고 `d.apply step`이 단계를 수락하면, 데이터가 미정 자리나 사건의 조건을 위반하여도 `d'`에서 두 조건이 성립한다 |
| `Leanonia.Shacl.shacl_agreement` | `Leanonia/ShaclAgree.lean` | `shacl`이 받아들이는 스키마와 데이터에서, SHACL Core 모형이 내보낸 규칙의 shape 위반을 노드에서 찾는 것은 `check`가 그 개체의 그 규칙을 보고하는 것과 동치이다 |
| `Leanonia.Query.mem_run`, `Query.nodup_run` | `Leanonia/QuerySound.lean` | 행이 `q.run d`에 있는 것은 `q.Answers d row`가 성립하는 것과 동치이며, `q.run d`는 각 행을 한 번 나열한다 |
| `Leanonia.Query.mem_lines`, `Query.nodup_lines` | `Leanonia/QuerySound.lean` | `query`가 머리글 아래에 출력하는 CSV 줄은 `q.run d`의 행이며, 각 행은 한 번 출력된다 |
| `Leanonia.Graph.sat_path_iff` | `Leanonia/QuerySound.lean` | 0회로 통과할 수 없는 경로에서, 경로 원자가 성립하는 것은 경로가 끝 값에 도달하는 것과 동치이다. 시작 값이 그래프에 나타난다는 조건은 결과를 변경하지 않는다 |

정리의 공리를 출력하려면 `Leanonia`를 `import`하는 Lean 파일에 `#print axioms Leanonia.check_sound` 같은 줄을 추가하고, 저장소의 최상위 폴더에서 그 파일을 `lake env lean <file>`로 실행한다. 다음은 주요 정리 12개의 공리를 출력한 결과이다.

```lean
import Leanonia

#print axioms Leanonia.check_sound
#print axioms Leanonia.check_complete
#print axioms Leanonia.Test.not_holds_iff
#print axioms Leanonia.Test.not_settled_iff
#print axioms Leanonia.Graph.mem_instances
#print axioms Leanonia.Graph.classified_fixpoint
#print axioms Leanonia.Graph.classified_least
#print axioms Leanonia.apply_preserves
#print axioms Leanonia.localCheck_sound
#print axioms Leanonia.Shacl.shacl_agreement
#print axioms Leanonia.Query.mem_run
#print axioms Leanonia.Graph.sat_path_iff
```

```text
$ lake env lean Axioms.lean
'Leanonia.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.check_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.Test.not_holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.Test.not_settled_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.Graph.mem_instances' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.Graph.classified_fixpoint' depends on axioms: [propext]
'Leanonia.Graph.classified_least' depends on axioms: [propext]
'Leanonia.apply_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.localCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.Shacl.shacl_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.Query.mem_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'Leanonia.Graph.sat_path_iff' depends on axioms: [propext]
```

모든 정리는 Lean의 표준 공리 `propext`, `Classical.choice`, `Quot.sound` 이외의 공리를 사용하지 않는다. `classified_fixpoint`, `classified_least`, `sat_path_iff`는 `propext`만 사용한다. `sorry`를 사용한 증명의 공리에는 `sorryAx`가 포함된다. [docs/api/theorems.md](../api/theorems.md)는 정리의 전체 문장과 각 정리의 공리를 제시한다.

## 17. 제한과 가정

### 스키마와 빌드

- Lean의 오류 메시지는 영어이며 길 수 있다.
- 원소가 32개를 초과하는 리스트 리터럴에서는 Lean이 원소에 기대 타입을 전달하지 않으므로, `.hplcRun` 같은 점 표기가 `Unknown constant`로 실패한다. `examples/caffeine/Caffeine.lean`의 `analyses`, `preparation`, `validation`처럼 타입을 가진 하위 리스트로 나눈다.
- 정의식은 자기 맥락만 읽는다.
- 합성한 스키마는 기반 스키마의 이름과 shape 이름공간을 사용한다.

### 검사

- leanonia는 모든 데이터를 메모리에 읽은 뒤 검사한다. 한 번에 수만 개의 객체를 처리하는 용도이다.
- 현재 상태만 검사한다. 확정된 사건이 종료한 개체(예: 반납된 대출)는 검사하지 않는다.
- `not`을 가진 조건은 미정이거나 알 수 없는 자리에서 활성이다. 조건은 현재 값을 두 진릿값으로 판정하기 때문이다.
- 대응 규칙에는 미정 상태가 없다. 미정 자리는 대응 규칙의 판정을 연기하지 않는다.
- `pattern`은 문자 구간의 집합과 길이를 검사하며, 일반 정규식이 아니다.
- 날짜·시각은 시간대의 차이를 보존하지 않는다. 시간대가 있는 값은 UTC의 시각으로 저장되며 `Z`를 붙여 기록된다.
- 시간대가 있는 날짜·시각과 시간대가 없는 날짜·시각에는 순서가 없으므로, 두 값의 비교는 실패한다.
- leanonia는 날짜·시각의 소수 초를 모든 자릿수로 비교한다. rdflib과 pySHACL은 마이크로초까지만 구분하므로, 마이크로초 아래에서만 다른 두 날짜·시각의 순서 비교와 상수 비교는 pySHACL과 결과가 다를 수 있다. `shacl --view`는 이 데이터를 거부하지 않는다.
- `equals`와 `disjoint`는 값을 기록된 형태로 비교하므로 `1`과 `1.0`은 다른 값이다.
- 중첩 형상의 위반은 바깥 규칙의 위반 하나로 보고된다. `each`의 상세는 시험을 만족하지 않은 값 노드를 나열하며, 중첩 시험 안의 상세는 기록하지 않는다.
- 미정 목록은 중첩 형상이 읽는 미정 자리를 그 자리의 개체로 기록하며, 바깥 규칙과 대상 개체는 기록하지 않는다.

### 사건과 액션

- `run`은 결과를 저장하지 않는다. 각 명령은 파일이나 Lean 데이터에서 다시 시작한다.
- `run`은 가져오기 진단을 보고하지 않으며, 경고만 표준 오류에 출력한다. `run`의 입력에 있는 다른 관점의 어휘는 행 없이 제외된다.
- 단계의 국소 검사는 새 실패만 보고한다. 단계 전에 이미 실패한 규칙은 단계가 상태를 악화시켜도 다시 보고하지 않는다.
- `fill-type`(미정 자리가 받지 않는 값)은 확정된 채움에서만 판정한다.
- `commit`이나 `abort` 단계 하나는 사건 하나를 결정한다. 사건 여러 개를 기록하는 액션은 중간 상태에서 거부될 수 있다.
- 미확정 사건이 같은 미정 자리를 이미 채우고 있어도 제출은 수락되며, 두 번째 `commit`이 거부된다.
- 기본 맥락의 타입을 변경하는 단계는 국소 검사에서 모든 대응 규칙을 선택한다.
- `abort`도 국소 검사를 실행한다. 사건 10,000개와 개체 51,010개에서 단계 하나에 133 ms가 소요되었다.

### 분류와 질의

- `classify`와 `query`는 가져오기 진단과 알 수 없는 어휘를 출력하지 않으며, 경고만 표준 오류에 출력한다. `@vocab`이 없을 때의 JSON-LD 키 `temprature`처럼 가져오기가 무시한 오기는 경고를 받는다. `plant:temperature` 대신 `plant:temprature`를 사용한 경우처럼 IRI로 확장되는 오기는 메시지 없이 결과의 행을 감소시킨다. 따라서 먼저 `check`를 실행한다.
- `classify`는 정의식이 있는 클래스의 소속만 출력하며, 도출된 클래스의 상위 클래스는 출력하지 않는다.
- 긴 사슬의 `plus` 경로에는 길이의 제곱에 비례하는 시간이 소요된다. 설비 4,000개의 라인을 분류하는 데 7 s, 시작점이 정해지지 않은 `p+` 질의에 약 3.6 s가 소요되었다.
- 경로 원자는 그래프에 나타나는 값에서만 시작한다. SPARQL에서 `ex:press_9 plant:partOf* ?unit`은 `ex:press_9`가 데이터에 없어도 `ex:press_9`의 행을 반환하지만, 질의는 행을 반환하지 않는다.
- 질의 번호는 `App.queries`에서 질의의 위치이며, 질의를 추가하거나 순서를 변경하면 함께 변경된다. 스크립트에서는 이름을 사용한다.
- 원자의 결합에만 사용하는 변수의 오타는 빌드 오류가 아니다. 그 변수는 아무것도 결합하지 않으므로 질의가 더 많은 행을 반환한다. 선택한 변수의 오타는 빌드에서 `decide`가 실패한다.
- 쉼표나 따옴표를 포함한 IRI는 RFC 4180에 따라 CSV에서 따옴표로 감싼다. 따라서 CSV 판독기는 그 IRI를 문자열로 해석한다.
- 상수로 작성한 질의는 `selected`의 증명을 `by decide`에서 얻는다. 질의를 생성하는 프로그램은 `selected`를 직접 증명해야 한다.

### 가져오기

- 가져오기는 시험으로 검증되며, 정리의 대상에 포함되지 않는다. 정리는 가져오기가 만든 데이터셋에서 시작하며, 구문 분석기는 Lean이 종료를 증명하지 않는 `partial` 함수이다.
- JSON-LD 속성 범위 컨텍스트는 사용할 때마다 다시 처리되므로, 처리 시간은 사용 횟수와 컨텍스트 크기의 곱에 비례하여 증가한다.
- 읽을 수 없는 파일은 운영 체제의 메시지를 그대로 출력한다. Windows에서는 메시지가 두 줄이다.
- `_:a:b`처럼 콜론을 포함한 빈 노드 레이블은 모든 형식에서 구문 오류이다. RDF 1.1 N-Triples와 N-Quads는 콜론을 허용하며, RDF 1.2는 이를 허용하지 않는다.

### 가정한 동작

0.1.0 공개 전의 검토는 자리, caffeine 데이터, SHACL 일치, `shacl`의 거부, 질의에 대한 선택을 유지하였다. 가져오기는 JSON-LD 1.1과 CSVW를 따르도록 변경하였으며, 현재의 차이는 8절에 정리하였다.

검토는 그 차이 가운데 일부를 선택하였다. 아래의 decimal 변환, leanonia가 적용하지 않는 CSVW 기능, `not supported`로 유지하는 CSVW 값, 셀을 검사하는 datatype이 이에 해당한다. 마지막 세 항목은 이후의 SHACL Core 확장에 대한 검토에서 선택하였다. 이 확장은 시험의 `not`, 쌍 비교, 경로 `alternative`와 `zeroOrMore`를 추가하였다. leanonia는 이 선택을 따르며, 이후의 0.x 버전은 다른 검토를 거쳐 선택을 변경할 수 있다.

- `slots`의 자리는 값이나 어느 표시(알 수 없음, 없음, 미정)로도 만족된다. 필수 속성을 의미하지 않으며, 값을 요구하려면 `test := .minCount 1`인 규칙을 추가한다.
- caffeine 예제의 RDF 데이터는 각 측정을 QUDT 값 노드로 기록한다. 가져오기는 OBI 방식의 값과 단위 진술을 읽지 않는다.
- `xsd:decimal`로 변환한 JSON 수는 rdflib 7.6.0과 같이 작성한 자릿수를 유지하므로, leanonia와 rdflib은 같은 값을 읽는다. JSON-LD 1.1은 `79.9`를 `"7.99E1"^^xsd:decimal`로 기록한다.
- SHACL 일치는 입력 파일 대신 렌더링(`--view`)에서 확인한다.
- `shacl`은 SHACL Core가 표현할 수 없는 규칙을 거부하며, `check`는 그 규칙을 받아들인다.
- 질의 경로는 모든 `Path` 형태(`prop`, `inv`, `seq`, `alternative`, `plus`, `zeroOrMore`)를 사용할 수 있다. 질의 변수는 채워진 값에만 대응하며, 표시에는 대응하지 않는다.
- 시험의 `not t`는 미정 자리를 어떻게 채워도 `t`가 성립할 때만 위반이며, 미정 자리의 채움으로 `t`가 성립할 수 있으면 미정이다. 조건의 `not`은 현재 값을 두 진릿값으로 판정한다.
- 쌍 비교 `equals`, `disjoint`, `lessThan`, `lessThanOrEquals`는 두 쪽 모두 채워진 값만 읽는다. 어느 쪽의 표시도 무시한다.

## 18. 더 읽을 문서

- [README.md](../../README.md). 영문 사용 안내이며, 이 문서와 같은 사실을 다룬다.
- [docs/api/schema.md](../api/schema.md). `Schema`, `Rule`, `Ontology`, `Binding`을 포함한 스키마의 이름
- [docs/api/data.md](../api/data.md). `Records`, 자리 표시의 도우미 함수, 사건, `Dataset`
- [docs/api/checker.md](../api/checker.md). `check`, 위반의 종류, 표 보고서와 JSON 보고서
- [docs/api/actions.md](../api/actions.md). `Action`, `Step`, `Dataset.apply`, 국소 검사
- [docs/api/classification.md](../api/classification.md). `classify`와 분류의 정의
- [docs/api/shacl.md](../api/shacl.md). 규칙 형태별 shape, 거부되는 규칙, 일치 정리
- [docs/api/queries.md](../api/queries.md). `Query`, CSV 형식, 질의의 메시지
- [docs/api/commands.md](../api/commands.md). `App`, `cli`, 모든 명령의 인수와 출력, 경고 메시지
- [docs/api/theorems.md](../api/theorems.md). 정리의 문장과 공리 확인 방법
- [docs/commentary/README.md](../commentary/README.md). 한국어 설계 해설이며, 선언이 현재의 형태를 가지는 이유를 설명한다.
