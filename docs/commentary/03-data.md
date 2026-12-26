# 3. 자리 상태와 추가만 하는 저장

이 장은 값의 부재를 표현하는 방법과, 기록을 삭제하지 않고 추가만 하는 저장 구조를 설명한다. 마지막 절은 날짜·시각 값의 표현과 비교를 설명한다.

## 3.1 자리 상태 네 가지

RDF는 트리플이 없는 경우의 의미를 정하지 않는다. 개방 세계 가정에서는 모르는 값으로 해석되고, SHACL의 개수 판정에서는 값이 없는 것으로 해석된다. leanonia는 어느 가정에도 의존하지 않고, 개체의 한 속성 값이 놓이는 위치(자리)의 상태를 데이터에 명시하도록 한다. 다음은 자리 상태의 정의이다.

<!-- src: Leanonia/Value.lean#slot -->
```lean
inductive Slot (Ref α : Type) where
  | filled (a : α)
  | unknown (u : Option Ref)
  | absent
  | void (v : Ref)
  deriving DecidableEq, Hashable, Repr
```

네 상태의 의미는 다음과 같다.

- `filled`는 값이 기록된 상태이다.
- `unknown`은 값이 있으나 그 값을 알지 못하는 상태이다. RDF의 `hrdf:Unknown` 노드에 IRI가 있으면 그 IRI를 보관하고, Lean으로 작성한 `unknown .p`는 `none`이다.
- `absent`는 값이 없다는 것이 확인된 상태이다.
- `void`는 사건이 나중에 값을 채울 미정 상태이며, 미정 자리의 IRI를 가진다.

미정 자리를 IRI로 식별하므로 여러 자리가 같은 미정 자리를 공유할 수 있다. 사건은 IRI로 미정 자리를 채우므로, 공유된 자리는 하나의 사건에 의해 함께 채워진다. 도서관 예제에서는 예약의 수령자 자리와 대출의 대출자 자리가 미정 자리 `next_book_1`을 공유하며, 대출 처리 사건 하나가 두 자리를 함께 채운다.

다섯 번째 경우는 자리가 기록되지 않은 경우이다. 이 경우에 대응하는 생성자는 없으며, 그 개체와 속성에 대한 사실이 저장되지 않는다. 스키마가 그 속성을 자리로 선언하였으면 2장의 `slot(p)` 규칙이 "표시 없이 누락된 자리"로 보고한다.

두 타입 인수는 단계에 따라 달라지는 부분이다. `Ref`는 개체를 나타내는 타입으로, 기록에서는 `IRI`이고 데이터셋에서는 `NodeId`이다. `α`는 값의 타입으로, 저장된 사실에서는 범위가 정한 타입 `(S.range p).El NodeId`이고, 규칙의 판정에서는 타입이 없는 `Value NodeId`이다. `Value.lean`의 `Slot.map`이 두 인수를 함께 변환한다.

2장의 자리 규칙 `slot(p)`, 사용자가 작성하는 필수 규칙(`minCount 1`), 2장의 범위 규칙 `range(p)`의 판정은 다음과 같다.

| 상태 | 자리 규칙 | 필수 규칙 | 범위 규칙 |
|---|---|---|---|
| 채워짐 | 만족 | 만족 | 값으로 판정 |
| 알 수 없음 | 만족 | 만족 | 만족 |
| 없음 | 만족 | 위반 | 만족 |
| 미정 | 만족 | 만족, 미정 목록에 보고 | 만족 |
| 표시 없이 누락 | 위반 | 위반 | 대상 아님 |

없음 표시는 자리 규칙을 만족하지만 필수 규칙은 위반한다. 자리 규칙은 자리의 상태가 기록되었는지를 판정하고, 필수 규칙은 값이 있는지를 판정하기 때문이다. 알 수 없음은 모르는 값이 있다는 기록이므로 필수 규칙을 만족한다.

미정 자리는 사건이 채울 값으로 해석하여 필수 규칙의 개수에 포함하고, 위반과 별도로 미정 목록에 보고한다. 범위 규칙은 채워진 값에만 적용한다. 위반은 알 수 없음과 미정 자리가 어떤 값이 되더라도 규칙이 성립하지 않을 때만 보고하므로, 두 상태는 범위 규칙을 만족한다. 각 시험의 정확한 정의는 4장에서 설명한다.

## 3.2 데이터셋의 구조

데이터셋은 맥락마다 그래프 하나를 가지고, 개체의 IRI 목록, 사건, 사건의 상태를 함께 가진다. 다음은 그래프와 데이터셋의 정의이다.

<!-- src: Leanonia/Dataset.lean#dataset -->
```lean
structure Graph (S : Schema) where
  types : List (NodeId × S.Class) := []
  facts : List (Fact S) := []
  misfits : List (Misfit S) := []
  accepts : List (NodeId × S.Class) := []

structure Graphs (O : Ontology) where
  base : Graph O.base := {}
  aspects : (a : O.Aspect) → Graph (O.schema a) := fun _ => {}

structure Dataset (O : Ontology) where
  names : Array IRI := #[]
  graphs : Graphs O := {}
  events : List (Event NodeId) := []
  statuses : List (NodeId × Status) := []
```

`Graph`의 네 목록은 개체의 클래스, 사실, 범위에 맞지 않는 값, 미정 자리가 받는 클래스이다. 사실(`Dataset.lean`의 `Fact`)의 자리 타입은 `Slot NodeId ((S.range prop).El NodeId)`이므로, 저장된 값도 2장의 범위가 정한 타입을 가진다. 가져온 값처럼 타입이 정해지지 않은 값이 범위로 해석되지 않으면 사실로 저장할 수 없다. 이 값은 제외하지 않고 타입이 없는 `Value NodeId`로 `misfits`에 저장하며, 범위 규칙이 위반으로 보고한다.

`Graphs`의 `aspects`는 관점에서 그래프로 가는 함수이며, 각 관점의 그래프는 그 관점의 스키마를 타입 인수로 가진다. 따라서 관점 그래프에는 다른 관점의 속성을 저장할 수 없다.

`Dataset`의 `names`는 IRI의 배열이며, 배열의 위치가 개체의 번호 `NodeId`이다. 데이터의 개체는 IRI로 식별하지만, 실행 중에는 정수 번호로 바꾸어 비교한다. 설계 단계의 측정에서 식별자 300개의 중복 검사(비교 44,850회)를 Lean 커널에서 계산하는 데 문자열 IRI는 49.22 s, 정수는 2.01 s가 소요되었다. 보고서는 `Dataset.iri`로 번호를 IRI로 변환하여 출력한다.

데이터셋의 필드는 추가만 하는 목록과 배열이며, 현재 값이나 변경 이력을 위한 필드는 없다. 사건의 기록 자체가 이력이다. 검사기는 실행마다 이 목록에서 색인을 만들어 사용한다(`Check.lean`의 `Check.Index.build`).

## 3.3 추가만 하는 쓰기 함수

데이터셋을 변경하는 함수는 `Dataset.append` 하나이다. 다음은 그 정의이다.

<!-- src: Leanonia/Dataset.lean#append -->
```lean
def append (d : Dataset O) (r : Records O) : Dataset O :=
  let st := r.iris.foldl Interner.add (Interner.ofNames d.names)
  { names := st.names
    graphs := { base := d.graphs.base.add st.id r.base
                aspects := fun a => (d.graphs.aspects a).add st.id (r.aspects a) }
    events := d.events ++ r.events.map (Event.map st.id)
    statuses := d.statuses ++ r.statuses.map (fun (e, s) => (st.id e, s)) }
```

`append`는 기록(`Records.lean`의 `Records`)에 나타난 IRI에 번호를 부여한다. 이미 있는 IRI는 같은 번호를 사용하고, 새 IRI는 `names`의 끝에 추가한다. 그다음 각 맥락의 항목을 저장 형식으로 변환하여 목록의 끝에 추가하고, 사건과 상태도 끝에 추가한다.

Lean으로 작성한 데이터, 가져온 파일, 액션의 결과는 모두 `Records`이며 이 함수를 거친다. Lean으로 작성한 값(`has`)은 빌드에서 타입이 검사되었으므로 그대로 사실이 된다. 가져온 값은 `Stmt.raw`로 기록되며, `append`가 범위로 해석하여 사실이나 `misfits`의 행으로 저장한다(`Dataset.lean`의 `Entry.stmtFact`, `Entry.stmtMisfit`). `Records.build`는 빈 데이터셋에 대한 `append`이다.

기록을 삭제하지 않으므로 상태의 변경은 사건으로 표현한다. 사건(`Event`)은 미정 자리를 채우고(`fills`), 관계를 나타내는 개체를 성립시키거나(`begins`) 종료한다(`ends`). 사건의 상태는 `statuses`에 확정 또는 취소로 기록하며, 상태가 없는 사건은 미확정이다. 예를 들어 도서관 예제의 반납 액션은 대출을 삭제하지 않고, 대출을 종료하는 사건을 기록한다.

현재 상태는 저장하지 않고 `View.lean`의 `Dataset.view`가 계산한다. `view`는 성립하지 않는 개체의 사실을 제외하고, 확정된 사건이 허용되는 값으로 채운 미정 자리를 채워진 자리로 바꾼다. 취소된 사건과 확정되지 않은 사건은 현재 상태에 영향을 미치지 않는다. 규칙의 판정, 분류, 질의는 모두 이 현재 상태를 읽는다.

## 3.4 추가만 한다는 증명

`append`가 이전 기록을 변경하지 않는다는 것은 정리로 증명되어 있다. 다음은 그 관계와 정리이다.

<!-- src: Leanonia/Dataset.lean#append-extends -->
```lean
def Extends (d d' : Dataset O) : Prop :=
  d.names.toList <+: d'.names.toList ∧ Graph.Extends d.graphs.base d'.graphs.base ∧
    (∀ a, Graph.Extends (d.graphs.aspects a) (d'.graphs.aspects a)) ∧
    d.events <+: d'.events ∧ d.statuses <+: d'.statuses

theorem append_extends (d : Dataset O) (r : Records O) : d.Extends (d.append r) := by
  refine ⟨?_, Graph.add_extends _ _ _, fun a => Graph.add_extends _ _ _, ?_, ?_⟩
  · exact Interner.foldl_prefix r.iris (Interner.ofNames d.names)
  · simp [append]
  · simp [append]
```

`<+:`는 목록의 접두어 관계이다. `Dataset.Extends d d'`는 `d`의 모든 목록이 `d'`의 대응하는 목록의 접두어라는 관계이며, 그래프의 네 목록은 `Graph.Extends`가 같은 방법으로 정의한다. 포함 관계 대신 접두어 관계를 사용하였으므로 순서도 보존된다. 특히 `names`가 접두어이므로, 이미 부여한 번호는 추가 뒤에도 같은 IRI를 의미한다.

액션의 제출, 확정, 취소는 `Submit.lean`의 `Dataset.apply`가 실행하며, 받아들여진 단계의 결과는 `append`의 결과이다. `Submit.lean`의 `apply_extends`는 이 사실과 `append_extends`로부터 액션의 결과가 이전 데이터셋을 접두어로 가진다는 것을 증명한다.

같은 기록을 두 번 추가하면 목록에 같은 행이 두 번 저장된다. 규칙이 읽는 칸(`Dataset.lean`의 `Graph.cells`)과 사건의 채움(`View.lean`의 `Dataset.fillOf?`)은 중복을 제거하여 계산하고, 규칙의 대상도 개체의 중복을 제거한다. 따라서 중복된 기록은 판정을 변경하지 않는다.

## 3.5 날짜·시각 값

`Literal.dateTime`의 값 `DateTime`은 `instant`와 `zoned`의 두 필드를 가진다. `instant`는 0001-01-01T00:00:00부터의 경과 시간을 초 단위의 정확한 십진수로 나타내며, 시간대가 있는 값은 UTC 시각으로 계산한다. `zoned`는 원래의 리터럴에 시간대가 있었는지를 나타낸다. 가져오기는 `xsd:dateTime`과 `xsd:dateTimeStamp` 리터럴을 `Lexical.lean`의 `DateTime.parse`로 해석한다.

시간대가 있는 값은 UTC 시각으로 변환하여 저장하며, 원래의 오프셋은 보존하지 않는다. 소수 초의 끝자리 0도 제거한다. 예를 들어 `2024-01-01T09:00:00.500+09:00`은 `2024-01-01T00:00:00.5Z`와 같은 값이다. 따라서 같은 시각은 하나의 값으로만 표현되며, 보고와 렌더링(9장)도 이 형식을 기록한다. 원래의 형식을 보존하면 같은 시각이 서로 다른 두 리터럴로 렌더링되고, SHACL은 두 리터럴을 다른 항으로 판정한다. 그 결과 같은 시각을 같은 값으로 판정하는 검사기와 SHACL의 판정이 `equals`와 `oneOf`에서 일치하지 않는다.

순서는 `DateTime.cmp?`가 정한다.

<!-- src: Leanonia/Value.lean#datetime-cmp -->
```lean
def cmp? (a b : DateTime) : Option Ordering :=
  if a.zoned == b.zoned then
    some (compare (a.instant.mantissa * 10 ^ b.instant.scale)
      (b.instant.mantissa * 10 ^ a.instant.scale))
  else none
```

두 값의 `zoned`가 같으면 `instant`를 비교하고, 다르면 순서가 없다(`none`). 순서가 없는 쌍은 크기 비교(`atLeast`, `lessThan` 등)와 쌍 비교(`lessThan p` 등, 4장)를 만족하지 않는다. 예를 들어 `2024-01-01T00:00:00Z`와 `2030-01-01T00:00:00`도 비교할 수 없는 쌍이다. 시간대가 없는 값이 어느 시간대의 시각인지는 데이터에 기록되어 있지 않으므로, leanonia는 이 값을 UTC로 간주하지 않는다. XSD는 시간대 유무가 다른 두 값도 차이가 14시간을 초과하면 순서를 정하지만, leanonia는 이 경우에도 순서를 정하지 않는다. 내보낸 shape는 두 값의 시간대 유무가 같은지를 `sh:pattern`으로 확인하므로, 이 쌍의 판정은 SHACL 엔진의 비교 방식에 의존하지 않는다.

`DateTime.parse`는 연도가 네 자리(0001~9999)인 형식만 해석하며, UTC 시각도 같은 범위에 있어야 한다(`Value.lean`의 `DateTime.valid`). 어휘 형식과 달력에는 맞지만 UTC 시각이 이 범위를 벗어나는 리터럴이 있다. 예를 들어 `0001-01-01T00:00:00+14:00`의 UTC 시각은 0000년 12월 31일 10시이다. 이러한 리터럴은 해석하지 않고 원시 리터럴(`Literal.raw`)로 저장한다. 따라서 범위가 `dateTime`인 속성에서는 범위 규칙의 위반이 되며, 순서 시험을 만족하지 않는다.

해석하는 값을 UTC 시각으로 0001~9999년으로 제한한 이유는 SHACL 엔진이 표현하는 값과 범위를 일치시키기 위해서이다. XSD의 어휘 공간 전체(음수 연도, `24:00:00` 등)를 해석하면, Python으로 작성한 SHACL 엔진이 표현하지 못하는 값이 생긴다. 반면 SHACL 엔진은 어휘 형식과 달력에 맞는 위의 리터럴을 날짜·시각으로 해석하므로, 이 리터럴을 가진 데이터는 SHACL 내보내기에서 거부한다(9.4절).

Lean 데이터는 `DateTime.utc`와 `DateTime.unzoned`로 날짜·시각을 작성한다. 두 함수는 연, 월, 일, 시, 분, 초를 받아 `ofCivil`로 시각을 계산한다. `DateTime`은 필드 대신 시각만 저장하므로, 잘못된 필드는 값으로 나타낼 수 없다. 예를 들어 필드를 검사하지 않으면 `DateTime.utc 2024 2 30 0 0`은 2024년 3월 1일의 시각이 된다. 이 값은 유효한 시각이므로, 범위 규칙과 `Shacl.dataProblems`도 입력의 오류를 확인할 수 없다.

따라서 두 함수는 필드가 `DateTime.fieldsValid`를 만족한다는 증명을 마지막 인수로 받으며, 기본값은 `by decide`이다. 범위 밖의 상수는 `decide`가 실패하므로 컴파일 오류가 된다. `fieldsValid`의 범위는 `DateTime.parse`가 해석하는 필드의 범위와 같다(연도 1~9999, 달력의 날짜, 시 24 미만, 분 60 미만, 초 0 이상 60 미만). 스키마의 오류와 같이 데이터 상수의 오류도 `lake build`에서 확인된다.

소수 초는 모든 자릿수를 정확한 십진수로 저장하고 비교한다. Python으로 작성한 SHACL 엔진(pySHACL, rdflib)은 마이크로초까지만 구분하므로, 마이크로초 아래에서만 다른 두 시각을 같은 시각으로 해석한다. 따라서 이러한 두 값의 순서 비교와 상수 비교는 pySHACL에서 다른 결과가 될 수 있다. `shacl --view`는 이 데이터를 거부하지 않으며, 이 차이는 README의 `Limitations` 절에 한계로 기록하였다. 일치 정리는 모든 자릿수를 비교하는 모형에 대한 것이므로 이 데이터에서도 성립한다.
