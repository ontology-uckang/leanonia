# 9. SHACL 내보내기와 일치 정리

이 장은 스키마의 규칙을 SHACL Core shape로 내보내는 방법과, 내보낸 shape의 판정이 검사기의 판정과 같다는 정리를 설명한다. 정리의 대상을 입력 파일 대신 현재 상태의 렌더링으로 정한 이유와, 내보내기를 거부하는 규칙을 다룬다(명세 F17, AC-08, AC-09(4)).

## 9.1 내보내는 범위

`shacl <dir>` 명령은 맥락마다 `<맥락>.shapes.ttl` 파일 하나를 작성한다. 스키마의 규칙과 파생 규칙(`slot(p)`, `consistent(p)`, `range(p)`, `unit(p)`)은 각각 named shape 하나가 된다(`Shacl.lean`의 `exportRule`). 자리 상태는 H-RDF 어휘와 `sh:or`, `sh:not`으로 표현한다(명세 F17). 예를 들어 없음 표시는 `minCount`에서 세지 않으므로, `minCount n`의 shape는 `hrdf:Absent`가 아닌 값의 개수를 센다. 규칙의 형태마다 생성되는 shape는 m8 설계 4.2절의 표에 있다.

검사 보고서의 다음 항목은 내보내지 않는다. 대응 규칙은 두 맥락의 사실을 비교하지만, SHACL Core에는 맥락 사이의 조건을 표현하는 구성 요소가 없다. 보류 중인 미정 자리와 사건 위반(`void(p)` 등)은 사건 기록에 대한 판정이고, 다른 관점의 어휘와 알 수 없는 어휘는 가져오기의 진단이다(8장). 정의식으로 분류된 소속은 규칙의 대상이 아니므로 shape의 대상에도 포함되지 않는다(7장).

shape는 Lean 값(`Shape`, `NamedShape`)으로 만든다. Turtle 작성기는 이 값을 출력하고, 9.3절의 모형은 같은 값을 해석한다. 따라서 정리가 다루는 shape와 사용자가 받는 파일의 shape는 같은 값에서 생성된다. Turtle 작성기 자체의 정확성은 증명하지 않으며, 수용 기준 AC-08이 출력 파일을 pySHACL로 실행하여 시험한다(m8 설계 4.1절).

## 9.2 렌더링을 정리의 대상으로 정한 이유

`Shacl.lean`의 `render`는 맥락의 현재 상태를 삼중항 목록으로 만든다. 삼중항은 기록된 타입, 셀마다 하나인 `<개체> <속성> <객체>`, 표시 노드와 수량 노드를 기술하는 삼중항의 세 종류이다. `shacl <dir> --view`는 이 렌더링을 맥락마다 `<맥락>.view.nt`로 작성한다.

일치 정리와 AC-08의 pySHACL 대조는 모두 입력 파일 대신 이 렌더링을 사용한다. 검사기는 확정된 사건을 적용한 현재 상태를 판정하지만, 입력 파일에는 사건 기록이 그대로 있다. 예를 들어 도서관 예제의 `library.ttl`에서는 확정된 반납 사건이 대출 `loan_1`을 종료한다. 그러나 이 파일을 검사한 pySHACL은 `book_1`에 대한 `item-one-loan`의 위반을 보고한다. 리터럴의 어휘 형식, 빈 노드로 작성한 알 수 없음 표시의 중복, 데이터의 `rdfs:subClassOf`도 판정의 차이를 만든다. 입력 파일에서 차이가 나타나는 10가지 경우는 m8 설계 19.1절에 측정 결과와 함께 기록하였으며, README의 `SHACL export scope` 절이 같은 내용을 사용자에게 제시한다. 이 선택은 README의 `Assumed behaviour` 절에 기록한 가정이다(Q4).

렌더링은 검사기와 같은 대상을 같은 방식으로 식별하도록 작성한다.

- 셀 목록은 검사기의 색인(`Check.Index.build`)에서 만든다(`Shacl.lean`의 `cellRows`). 따라서 렌더링의 개체와 셀은 검사기가 판정하는 개체와 셀과 같다.
- 빈 노드는 내용(`Blank` 값)을 이름으로 가진다. 같은 값을 가진 두 셀은 같은 노드가 되므로, 검사기가 값으로 셀을 식별하는 방식과 RDF 항의 식별이 일치한다(`ShaclAgree.lean`의 `object_inj`).
- 렌더링은 `rdfs:subClassOf`를 작성하지 않는다. 대신 내보내기가 대상 클래스와 그 하위 클래스를 각각 `sh:targetClass`로 나열한다(m8 설계 7절). 따라서 shape는 데이터 그래프의 하위 클래스 공리에 의존하지 않는다.

이 구성에서 근거는 두 단계로 구분된다. 검사기와 렌더링 위의 모형이 같은 판정을 한다는 사실은 증명으로 확인한다. 렌더링 위의 모형과 pySHACL이 같은 판정을 한다는 사실은 AC-08의 시험(`tools/shacl_compare.py`)으로 확인한다.

## 9.3 일치 정리

다음은 `ShaclAgree.lean`의 일치 정리이다.

<!-- src: Leanonia/ShaclAgree.lean#shacl-agreement -->
```lean
theorem shacl_agreement {O : Ontology} (d : Dataset O) (c : Context O.Aspect)
    (hP : Schema.problems (O.schemaOf c) = []) (hX : problems (O.schemaOf c) = [])
    (hD : dataProblems (d.view.get c) d.iri = []) :
    ∀ r ∈ (O.schemaOf c).allRules, ∀ t,
      Violates (render (d.view.get c) d.iri) (exportRule (O.schemaOf c) r) t ↔
        ∃ e detail, t = .node (.iri (d.iri e)) ∧ Finding.rule c r e detail ∈ (check d).violations := by
  intro r hr t
  rw [rule_agree (SchemaOk.of_problems hP hX) (DataOk.of_dataProblems hD) r hr t]
  constructor
  · rintro ⟨e, rfl, ht, hh⟩
    obtain ⟨detail, hd⟩ := (mem_check_violations d c r e).mpr ⟨hr, ht, hh⟩
    exact ⟨e, detail, rfl, hd⟩
  · rintro ⟨e, detail, rfl, hd⟩
    obtain ⟨-, ht, hh⟩ := (mem_check_violations d c r e).mp ⟨detail, hd⟩
    exact ⟨e, rfl, ht, hh⟩
```

결론은 맥락 c의 규칙 r과 RDF 항 t에 대한 동치이다. r의 shape가 렌더링의 t에서 위반되는 것은, t가 어떤 개체 e의 IRI이고 `check`가 r과 e의 위반을 보고하는 것과 같다. `allRules`는 파생 규칙을 포함하므로 자리, 일관성, 범위, 단위의 판정도 정리의 범위에 포함된다. 양방향의 동치이므로 shape는 검사기가 보고하지 않는 위반을 보고하지 않고, 검사기가 보고하는 위반을 누락하지 않는다.

`Violates`는 `ShaclAgree.lean`에 정의한 SHACL Core의 모형이다. 모형은 내보내기가 사용하는 구성 요소(`sh:class`, `sh:datatype`, `sh:in`, 개수 제한, 속성 경로 등)만 `Prop`으로 정의하며, 각 정의는 SHACL 명세의 문장과 대응한다(m8 설계 10절). 정리는 이 모형에 대한 것이며, pySHACL의 동작은 9.2절의 시험이 확인한다.

세 가정은 `shacl` 명령이 파일을 작성하기 전에 수행하는 검사와 같다(m8 설계 11.2절).

- `hP`는 `Schema.problems`가 비어 있다는 가정이다. `cli`는 이 목록이 비어 있지 않으면 모든 명령을 거부한다.
- `hX`는 `Shacl.problems`가 비어 있다는 가정이다. `shacl`은 이 목록이 비어 있지 않으면 거부한다(9.4절).
- `hD`는 `Shacl.dataProblems`가 비어 있다는 가정이다. `shacl --view`는 두 노드가 같은 IRI를 가지거나 개체의 IRI가 `hrdf:Absent`인 데이터를 거부하며, 9.4절의 리터럴을 가진 데이터도 거부한다.

따라서 `shacl --view`가 파일을 작성하였다면, 각 맥락의 파일에 대해 정리가 성립한다. 정리의 가정이 명령의 거부와 같으므로, 사용자는 가정의 충족 여부를 명령의 종료 코드로 확인할 수 있다.

증명은 두 정리를 연결한다. `rule_agree`는 그래프 수준에서 shape의 위반과 규칙의 불성립(`¬ Graph.Holds`)이 같음을 증명한다. `CheckSound.lean`의 `mem_check_violations`는 규칙의 불성립을 `check`의 위반 행과 연결한다. `SchemaOk.of_problems`와 `DataOk.of_dataProblems`는 가정을 증명에 필요한 성질(IRI의 단사성, 예약된 IRI의 미사용, 경로의 내보내기 가능성 등)로 변환한다.

고정 문장은 `evals/Statements.lean`의 `ac09_shacl_agreement`이다(AC-09(4)). 문장은 `Violates`, `render`, `exportRule`의 이름을 고정하지만 정의는 고정하지 않는다. 따라서 `Violates`가 항상 거짓이고 `check`가 위반을 보고하지 않는 정의에서도 문장이 성립할 수 있다. 같은 파일의 `ShaclLevel`은 `minCount 1` 규칙 하나를 가진 스키마에서 이 가능성을 배제한다. 없음 표시만 가진 개체에서 규칙의 shape는 위반되고, `range(p)`의 shape는 위반되지 않는다(m8 설계 11.4절).

## 9.4 내보내기를 거부하는 규칙

`Shacl.lean`의 `Shacl.problems`는 SHACL Core로 검사기의 의미를 표현할 수 없는 규칙을 보고한다. `shacl` 명령은 이 경우 규칙의 이름과 이유를 출력하고 종료 코드 2로 끝난다.

- 표시로 끝날 수 있는 단계 뒤의 역방향 단계. 검사기의 경로는 표시에서 멈추지만, RDF에서 표시는 노드이므로 역방향 단계는 같은 표시 노드를 객체로 가진 모든 주어에 도달한다. 예를 들어 경로 `madeBy/^madeBy`는 공급자가 알 수 없음인 부품에서, 같은 알 수 없음 노드를 가진 다른 부품 모두에 도달한다. 표시에서 경로를 멈추는 조건은 SHACL Core의 속성 경로로 표현할 수 없다(m8 설계 6절).
- 언어 태그가 있는 문자열을 나열한 `oneOf`. 검사기는 언어 태그를 대소문자를 구분하여 비교한다. SHACL Core에는 이러한 비교가 없으며, rdflib은 언어 태그의 대소문자를 구분하지 않는다(m8 설계 5.5절).
- 렌더링과 모형이 사용하는 IRI와 이름. 모형은 `rdf:type`과 `rdfs:subClassOf`의 삼중항으로 클래스 소속을 판정하고, 렌더링은 `qudt:numericValue`, `qudt:unit`, `hrdf:Unknown`, `hrdf:Void`로 수량과 표시를 기술한다. 스키마의 속성이나 클래스가 이 IRI를 사용하면 셀의 삼중항과 이 삼중항을 구분할 수 없다. 보고 행의 이름(`vocabulary`, `import`, `void(...)`)과 같은 규칙 이름은 대조 도구가 보고 행과 구분할 수 없으므로 사용할 수 없다. 파일 이름이 될 수 없는 맥락 이름도 거부한다(m8 설계 9절).

수량을 나열한 `oneOf`는 `Schema.problems`가 모든 명령에서 거부한다. RDF에서 수량은 값 노드이므로 `sh:in`에 나열할 수 없다(m8 설계 5.4절).

`Shacl.problems`의 거부는 `shacl` 명령에만 적용되며, `check`를 포함한 다른 명령은 같은 스키마를 사용할 수 있다. 스키마 단계에서 금지하면 검사기가 판정할 수 있는 규칙까지 금지하게 된다. 다른 의미의 shape를 경고와 함께 내보내면, 두 판정의 차이가 경고 한 줄로만 사용자에게 전달된다. 거부를 선택하면 SHACL 파일이 필요한 사용자만 영향을 받으며, 작성된 모든 파일에는 일치 정리가 적용된다. 이 선택은 README의 `Assumed behaviour` 절에 기록한 가정이다(Q5).

`Shacl.dataProblems`는 Lean으로 작성한 데이터에서 출력 후 다른 값으로 해석되는 리터럴도 보고한다(`printsAsOther`). 예를 들어 `.raw "7" xsd:integer`는 출력 후 정수 7로 해석된다. 이 조건은 가정 `hD`에 포함되지만, 증명이 사용하는 성질(`DataOk`)은 IRI의 유일성과 `hrdf:Absent`의 미사용뿐이다. 정리는 `Literal` 값에 대한 것이므로, 이 검사는 pySHACL이 읽는 파일이 렌더링과 같은 값을 가지도록 작성기를 보호하는 역할을 한다(m8 설계 5.3절).

## 9.5 pySHACL로 같은 판정을 얻는 조건

pySHACL로 `check`와 같은 판정을 얻으려면 `shacl <dir> --view`가 작성한 `<맥락>.view.nt`를 데이터 그래프로 사용한다. pySHACL은 `inference="none"`으로 실행하고, rdflib의 리터럴 정규화를 사용하지 않는다(`rdflib.NORMALIZE_LITERALS = False`). 정규화를 사용하면 `"2024-01-01Z"`가 `"2024-01-01"`로 변환되어 `sh:pattern`을 통과하므로, 시간대가 있는 날짜의 범위 위반이 보고되지 않는다(m8 설계 5.2절).

AC-08은 `evals/cases/shacl/`의 사례에서 이 조건으로 pySHACL을 실행하고, 그 결과를 leanonia의 결과와 기대 결과에 대조한다. 두 거부 사례(`same-supplier`, `lang-tag`)에서는 `shacl`이 종료 코드 2를 반환하는지 확인한다(m8 설계 15절).
