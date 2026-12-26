# 10. 질의

이 장은 데이터의 현재 상태를 조회하는 질의의 구성과 의미를 설명한다. 질의를 Lean 데이터로 작성하는 이유와, 질의의 변수가 채워진 값에만 대응하는 이유를 다룬다.

## 10.1 질의의 구성

다음은 `Query.lean`의 질의 타입이다.

<!-- src: Leanonia/Query.lean#query -->
```lean
inductive Term where
  | var (name : String)
  | node (iri : IRI)
  | lit (l : Literal)
  deriving DecidableEq, Repr

inductive Atom (S : Schema) where
  | path (subject : Term) (path : Path S.Property) (object : Term)
  | isA (subject : Term) (cls : S.Class)

def Atom.fact {S : Schema} (subject : Term) (p : S.Property) (object : Term) : Atom S :=
  .path subject (.prop p) object

def Term.vars : Term → List String
  | .var x => [x]
  | _ => []

def Term.iris : Term → List IRI
  | .node i => [i]
  | _ => []

def Atom.vars {S : Schema} : Atom S → List String
  | .path s _ o => s.vars ++ o.vars
  | .isA t _ => t.vars

def Atom.iris {S : Schema} : Atom S → List IRI
  | .path s _ o => s.iris ++ o.iris
  | .isA t _ => t.iris

end Query

structure Query (O : Ontology) where
  name : String
  context : Context O.Aspect
  select : List String
  pattern : List (Query.Atom (O.schemaOf context))
  selected : ∀ x ∈ select, x ∈ pattern.flatMap Query.Atom.vars := by decide
```

항(`Query.Term`)은 변수, 개체 상수(IRI), 리터럴 상수의 세 가지이다. 원자(`Query.Atom`)는 두 종류이다. 경로 원자 `path s p o`는 `s`에서 경로 `p`로 `o`에 도달한다는 조건이며, 경로는 규칙과 같은 `Path`(`prop`, `inv`, `seq`, `alternative`, `plus`, `zeroOrMore`, 4장)이다. 클래스 원자 `isA t c`는 `t`가 클래스 `c`의 개체라는 조건이다. `Atom.fact`는 속성 하나의 경로 원자를 만드는 함수이므로, 트리플 패턴은 별도의 원자 없이 경로 원자로 표현된다.

항과 원자는 `Query` 이름공간에 있으며, 인용의 `end Query`는 이 이름공간을 닫는 줄이다. `Leanonia.Term`이라는 이름은 RDF 구문의 `Rdf.Term`, SHACL 모형의 `Shacl.Term`과 혼동되므로 사용하지 않았다. `Term.vars`와 `Atom.vars`는 원자에 나타나는 변수를 나열하며, `selected` 필드가 이 함수를 사용한다. `Term.iris`와 `Atom.iris`는 개체 상수를 나열하며, `Query.lean`의 `Query.finder`가 사용한다.

`structure Query`의 `pattern`은 원자의 목록이며, 답은 모든 원자를 만족해야 한다. 원자의 타입 `Query.Atom (O.schemaOf context)`는 `context` 필드에 의존한다. 따라서 질의의 속성과 클래스는 그 맥락 스키마의 생성자이며, 다른 맥락의 속성을 사용한 질의는 `Unknown constant` 오류로 컴파일되지 않는다. `context`에 기본값이 없는 이유도 이 의존성이다.

`selected`는 `select`의 모든 변수가 패턴에 나타난다는 조건이다. 질의를 상수로 작성하면 기본값 `by decide`가 이 조건을 증명하므로, 선택한 변수의 오타는 빌드 오류가 된다. 결합에만 사용하는 변수의 오타는 검출되지 않으며, 그 변수가 다른 원자와 결합되지 않으므로 결과의 행이 증가한다. 프로그램으로 질의를 생성하는 사용자는 `selected`를 직접 증명해야 한다.

## 10.2 질의를 데이터로 작성하는 이유

질의 언어 SPARQL은 첫 버전의 범위에 포함되지 않는다. 첫 버전이 다루는 질의는 한 맥락 안에서 트리플 패턴을 연결한 조회와 경로이며, 이 구성은 위의 두 원자로 표현된다. 다음 표는 SPARQL의 구성과 질의의 대응이다.

| SPARQL | 질의 |
|---|---|
| `SELECT ?a ?b` | `select := ["a", "b"]` |
| `?x ex:p ?y` | `.fact (.var "x") .p (.var "y")` |
| `?x a ex:C` | `.isA (.var "x") .c` |
| `?x ^ex:p ?y` | `.path (.var "x") (.inv .p) (.var "y")` |
| `?x ex:p/ex:q ?y` | `.path (.var "x") (.seq (.prop .p) (.prop .q)) (.var "y")` |
| `?x ex:p+ ?y` | `.path (.var "x") (.plus (.prop .p)) (.var "y")` |
| `?x ex:p\|ex:q ?y` | `.path (.var "x") (.alternative (.prop .p) (.prop .q)) (.var "y")` |
| `?x ex:p* ?y` | `.path (.var "x") (.zeroOrMore (.prop .p)) (.var "y")` |
| `GRAPH <g> { ... }` | `context := .aspect a` |

질의를 Lean 값으로 작성하면 2장의 스키마와 같이 어휘의 오류를 빌드 단계에서 검출한다. 문자열로 작성한 질의에서는 속성 이름의 오타를 실행할 때에만 확인할 수 있으며, 오타가 있는 패턴은 오류 없이 빈 결과를 반환한다.

질의의 의미는 같은 모듈에서 실행하지 않는 명제(`Prop`)로 정의한다. `Query.lean`의 `Graph.Sat`은 할당(변수에서 값으로의 부분 함수)이 원자를 만족하는 조건이다. `Graph.Answers`와 `Query.Answers`는 패턴의 모든 원자를 만족하는 할당에서, 선택한 변수의 값을 순서대로 나열한 행을 답으로 정의한다. 독자는 계산 방법을 읽지 않고 세 정의로 질의의 결과를 판정할 수 있다.

`QuerySound.lean`의 `Query.mem_run`은 `Query.run`이 계산한 행이 이 의미의 답과 정확히 같음을 증명한다. `Query.mem_lines`와 `Query.nodup_lines`는 CSV로 출력한 줄이 행의 표기와 같고 각 줄이 한 번만 출력됨을 증명한다. 따라서 `query` 명령의 출력까지 증명의 범위에 포함된다.

`OPTIONAL`, `FILTER`, `UNION`, 집계, 술어 자리의 변수는 지원하지 않는다. 집계나 계산이 필요한 사용자는 `Query.run`이 반환하는 행을 Lean 코드에서 사용한다. 질의와 결과가 모두 Lean 값이므로 별도의 변환이 필요하지 않다.

## 10.3 변수가 채워진 값에만 대응하는 이유

다음은 `Query.lean`의 `Graph.Occurs`와 `Graph.Sat`이다.

<!-- src: Leanonia/Query.lean#sat -->
```lean
def Graph.Occurs {S : Schema} (g : Graph S) (v : Value NodeId) : Prop :=
  (∃ n, v = .node n ∧ g.Entity n) ∨ ∃ x p, Slot.filled v ∈ g.cells x p

def Graph.Sat {S : Schema} (g : Graph S) (find : IRI → Option NodeId)
    (σ : Query.Assignment) : Query.Atom S → Prop
  | .path s p o => ∃ v w, s.value? find σ = some v ∧ o.value? find σ = some w ∧
      g.Occurs v ∧ g.Reach p v (.filled w)
  | .isA t c => ∃ n, t.value? find σ = some (.node n) ∧ g.hasType n c = true
```

경로 원자는 시작 값 `v`가 그래프에 나타나고(`g.Occurs v`) `g.Reach p v (.filled w)`가 성립할 때 만족된다. 따라서 변수는 채워진 값에만 대응하며, 알 수 없음, 없음, 미정인 자리는 어떤 원자도 만족하지 않는다. 이유는 두 가지다.

- 결합은 값의 같음으로 판정한다. 두 개체의 알 수 없는 값을 같은 값으로 결합하면 서로 무관한 두 개체가 연결된다.
- 조건의 `some`(`Graph.When`)과 정의식의 존재 제한(`Graph.Matches`, 7장)도 경로가 채워진 값에 도달한 경우에만 성립하며, `Graph.Reach`는 경로의 중간 단계를 채워진 값에서만 진행한다. 질의도 같은 판정을 사용하므로, 질의, 조건, 정의식이 같은 경로에서 같은 값을 얻는다.

제조 설비 예제(`examples/plant/Plant.lean`)의 질의 `vibrations`는 이상마다 온도와 진동을 조회한다. 결과는 진동이 기록된 `anomaly_79`의 행 하나이며, 진동이 알 수 없음인 `anomaly_85`와 없음인 `anomaly_80`은 결과에 없다. 자리의 상태는 `check`가 판정하는 대상이며, 질의는 채워진 값만 조회한다.

같은 H-RDF 데이터를 SPARQL로 조회하면 `hrdf:Unknown` 노드가 변수에 대응하므로 결과가 다르다. 변수가 채워진 값에만 대응하고 경로에 `Path` 전체를 사용하는 것은 README의 `Assumed behaviour` 절에 기록한 가정이다. 질의는 규칙과 같은 `Path` 타입을 사용하므로, 규칙에서 사용하는 선택과 0회 이상 반복도 질의에서 사용할 수 있다. 질의 전용의 경로 타입을 두면 그 타입의 의미와 증명이 추가로 필요하다.

범위와 맞지 않는 값(misfit)은 값이므로 행에 나타난다. `Graph.Reach`는 misfit을 채워진 값으로 처리하므로, 질의와 검사기는 같은 그래프를 읽는다.

`g.Occurs v`는 `v`가 유형이나 칸을 가진 개체이거나, 어떤 칸의 채워진 값이라는 조건이다. 이 조건은 0회로 통과할 수 있는 경로(`zeroOrMore`를 포함하는 경로, 4.6절)를 위한 것이다. `Graph.Reach`의 `starZero`는 임의의 값에서 그 값 자신에 도달한다. 따라서 이 조건이 없으면 그래프에 없는 값도 `p*`의 0회 도달로 답의 행이 된다. 그래프에 없는 리터럴 상수와 다른 맥락에만 나타나는 개체가 이에 해당한다. `g.Occurs v`를 요구하면 질의의 답은 그래프에 나타나는 값만 포함한다. 0회로 통과할 수 없는 경로는 칸에 도달하면 시작 값이 그래프에 나타나므로, 이 조건이 의미를 변경하지 않는다(`QuerySound.lean`의 `Graph.sat_path_iff`).

SPARQL과의 차이는 그래프에 없는 상수에서 시작하는 0회 도달이다. SPARQL의 0회 경로는 상수가 그래프에 없어도 그 상수 자신에 도달하므로, `<urn:x> ex:p* ?y`는 `?y`가 `<urn:x>`인 답을 가진다. leanonia에서 같은 원자는 답을 가지지 않는다. 데이터셋에 없는 IRI는 노드 번호가 없고(10.4절), 다른 맥락에만 나타나는 개체와 그래프에 없는 리터럴은 `g.Occurs`를 만족하지 않기 때문이다.

## 10.4 질의가 읽는 상태와 계산

질의는 한 맥락의 현재 상태(`d.view.get q.context`)를 읽는다. 확정된 사건으로 종료된 개체는 결과에 없고, 사건이 채운 미정 자리는 채워진 값으로 결합된다(5장). 맥락 사이의 결합은 지원하지 않으며, 맥락 사이의 관계는 6장의 대응 규칙이 검사한다.

클래스 원자 `isA t c`는 c 또는 c의 하위 클래스로 기록된 개체만 판정하며(`Graph.hasType`), 정의식에 의한 분류는 포함하지 않는다. 분류를 포함하면 `classify`와 결과가 일치해야 하는 두 번째 계산 경로가 생긴다. 분류된 소속이 필요한 사용자는 `Classify.lean`의 `classify`나 `Graph.classify`를 사용한다(7장). 예를 들어 제조 설비의 `press_1`은 정의식에 의해 `anomalousEquipment`로 분류되지만, 원자 `.isA (.var "x") .anomalousEquipment`는 `press_1`을 반환하지 않는다.

개체 상수는 데이터셋의 노드 번호로 변환한다(`Dataset.find?`). 데이터에 없는 IRI는 노드가 없으므로 그 원자는 성립하지 않으며, 결과는 빈 목록이고 오류는 아니다. 리터럴 상수는 값의 같음으로 비교한다. `85.0`과 `85.00`은 소수 자릿수가 다르므로 다른 값이다.

`Query.run`은 검사기의 색인(`Check.Index`)에서 원자를 작성한 순서대로 왼쪽부터 결합한다. 각 원자는 현재의 부분 결과에서 가능한 값의 쌍을 만들고, 이미 값이 있는 변수는 같음을 확인하며 값이 없는 변수에는 값을 추가한다. 순서는 계산 시간에만 영향을 미치며, `Query.mem_run`은 모든 순서에서 성립한다. `Query.run`은 원자의 순서를 자동으로 재배치하지 않으므로, 사용자는 값이 정해진 원자를 앞에 작성한다.

`Query.run`은 행의 중복을 제거한다(`QuerySound.lean`의 `Query.nodup_run`). 선택하지 않은 변수의 값만 다른 두 답은 같은 행이 되기 때문이다. 같은 행의 개수가 필요한 사용자는 그 변수를 `select`에 추가한다.
