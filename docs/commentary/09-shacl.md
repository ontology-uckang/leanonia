# 9. SHACL 내보내기와 일치 정리

이 장은 스키마의 규칙을 SHACL Core shape로 내보내는 방법과, 내보낸 shape의 판정이 검사기의 판정과 같다는 정리를 설명한다. 정리의 대상을 입력 파일 대신 현재 상태의 렌더링으로 정한 이유와, 내보내기를 거부하는 규칙을 다룬다.

## 9.1 내보내는 범위

`shacl <dir>` 명령은 맥락마다 `<맥락>.shapes.ttl` 파일 하나를 작성한다. 스키마의 규칙과 파생 규칙(`slot(p)`, `consistent(p)`, `range(p)`, `unit(p)`)은 각각 named shape 하나가 된다(`Shacl.lean`의 `exportRule`). 자리 상태는 H-RDF 어휘와 `sh:or`, `sh:not`으로 표현한다. 예를 들어 없음 표시는 `minCount`에서 세지 않으므로, `minCount n`의 shape는 `hrdf:Absent`가 아닌 값의 개수를 센다. 규칙의 형태마다 생성되는 shape는 `docs/api/shacl.md`의 `Shapes for each rule form` 절에 있다.

시험, 경로, 대상, 범위의 생성자는 모두 SHACL Core의 구성 요소로 내보낸다(`Shacl.lean`의 `testShape`, `exportPath`, `rangeShape`). 4장과 2장에서 설명한 구문의 대응은 다음과 같다.

| 구문 | 내보내는 구성 요소 |
|---|---|
| `not t` | `t`의 `Settled` shape를 감싼 `sh:not` |
| `equals p` | `sh:equals`. 두 쪽 모두 채워진 값이 없는 경우를 `sh:or`로 허용한다 |
| `disjoint p` | `sh:disjoint`. 한쪽에 채워진 값이 없는 경우를 `sh:or`로 허용한다 |
| `lessThan p`, `lessThanOrEquals p` | `sh:lessThan`, `sh:lessThanOrEquals`. 두 쪽의 값이 같은 종류라는 조건을 함께 둔다 |
| `alternative a b`, `zeroOrMore a` | `sh:alternativePath`, `sh:zeroOrMorePath` |
| `objectsOf p` | `sh:targetObjectsOf`. 개체가 아닌 노드를 통과시키는 조건을 본문에 추가한다 |
| `dateTime`, `dateTimeStamp` 범위 | `sh:datatype xsd:dateTime`과 어휘 형식의 `sh:pattern`. `dateTimeStamp`의 pattern은 시간대를 요구한다 |
| `langString` 범위 | `sh:datatype rdf:langString` |
| `datatypes` 범위 | 자료형마다 만든 shape를 `sh:or`로 연결한다 |
| `minLength n`, `maxLength n` | `sh:minLength`, `sh:maxLength` |
| `pattern allowed min max` | 구간 목록을 문자 클래스로 변환한 `sh:pattern`과, 줄바꿈으로 끝나는 값을 제외하는 `sh:not` |
| `property path t` | `sh:node`. 노드 형상은 경로 `path`와 시험 `t`의 `sh:property` 하나를 가진다 |
| `minCountOf`, `maxCountOf` 안의 `property path t` | `sh:qualifiedValueShape` 안의 `sh:node` |

값 시험과 조건의 형상(`Shacl.lean`의 `valueShape`, `conditionShape`)은 `Test.Reads`와 같이 인수 `sure`를 가진다. `each`와 `minCountOf`는 값 시험의 형상을 같은 판정으로, `maxCountOf`는 반대 판정으로 만든다. 값 시험과 조건의 `not`은 판정을 교차하며, 규칙의 본문은 조건의 `Settled` 형상을 사용한다(4.7절). 중첩 형상이 없으면 두 판정의 형상은 같다.

중첩 형상은 `each`의 `sh:or`의 넷째 항이거나 `sh:qualifiedValueShape` 안에 있다. 따라서 SHACL 엔진은 이름이 있는 규칙의 shape에 대해서만 결과를 보고하며, 보고 행과 대조하는 방법은 중첩 형상이 없는 규칙과 같다. `ValueTest.node`의 `and`는 한 노드에 `sh:node` 두 개를 기록한다. SHACL에서 한 노드의 여러 `sh:node`는 모두 만족해야 하므로 `sh:and`와 같다. Turtle 작성기는 `sh:node`를 한 노드에 여러 번 기록할 수 있는 술어로 처리한다(9.4절).

렌더링은 `xsd:dateTimeStamp`로 가져온 값도 정규화한 `xsd:dateTime` 리터럴로 기록한다(3.5절). pySHACL은 `xsd:dateTimeStamp` 리터럴의 형식을 검사하지 않고 어휘 순서로 비교하므로, shape도 `xsd:dateTime`과 시간대를 요구하는 `sh:pattern`을 사용한다. 줄바꿈을 제외하는 `sh:not`은 Python 정규식의 `$`가 마지막 줄바꿈 앞에서도 일치하기 때문에 추가한다.

검사 보고서의 다음 항목은 내보내지 않는다. 대응 규칙은 두 맥락의 사실을 비교하지만, SHACL Core에는 맥락 사이의 조건을 표현하는 구성 요소가 없다. 보류 중인 미정 자리와 사건 위반(`void(p)` 등)은 사건 기록에 대한 판정이고, 다른 관점의 어휘와 알 수 없는 어휘는 가져오기의 진단이다(8장). 정의식으로 분류된 소속은 규칙의 대상이 아니므로 shape의 대상에도 포함되지 않는다(7장).

shape는 Lean 값(`Shape`, `NamedShape`)으로 만든다. Turtle 작성기는 이 값을 출력하고, 9.3절의 모형은 같은 값을 해석한다. 따라서 정리가 다루는 shape와 사용자가 받는 파일의 shape는 같은 값에서 생성된다. Turtle 작성기 자체의 정확성은 증명하지 않으며, 출력 파일을 pySHACL로 실행하여 시험한다.

## 9.2 렌더링을 정리의 대상으로 정한 이유

`Shacl.lean`의 `render`는 맥락의 현재 상태를 삼중항 목록으로 만든다. 삼중항은 기록된 타입, 셀마다 하나인 `<개체> <속성> <객체>`, 표시 노드와 수량 노드를 기술하는 삼중항의 세 종류이다. `shacl <dir> --view`는 이 렌더링을 맥락마다 `<맥락>.view.nt`로 작성한다.

일치 정리와 pySHACL의 대조 시험은 모두 입력 파일 대신 이 렌더링을 사용한다. 검사기는 확정된 사건을 적용한 현재 상태를 판정하지만, 입력 파일에는 사건 기록이 그대로 있다. 예를 들어 도서관 예제의 `library.ttl`에서는 확정된 반납 사건이 대출 `loan_1`을 종료한다. 그러나 이 파일을 검사한 pySHACL은 `book_1`에 대한 `item-one-loan`의 위반을 보고한다. 리터럴의 어휘 형식, 빈 노드로 작성한 알 수 없음 표시의 중복, 데이터의 `rdfs:subClassOf`도 판정의 차이를 만든다. 입력 파일에서 차이가 나타나는 10가지 경우는 README의 `SHACL export scope` 절에 있다. 이 선택은 README의 `Assumed behaviour` 절에 기록한 가정이다.

렌더링은 검사기와 같은 대상을 같은 방식으로 식별하도록 작성한다.

- 셀 목록은 검사기의 색인(`Check.Index.build`)에서 만든다(`Shacl.lean`의 `cellRows`). 따라서 렌더링의 개체와 셀은 검사기가 판정하는 개체와 셀과 같다.
- 빈 노드는 내용(`Blank` 값)을 이름으로 가진다. 같은 값을 가진 두 셀은 같은 노드가 되므로, 검사기가 값으로 셀을 식별하는 방식과 RDF 항의 식별이 일치한다(`ShaclModel.lean`의 `object_inj`).
- 렌더링은 `rdfs:subClassOf`를 작성하지 않는다. 대신 내보내기가 대상 클래스와 그 하위 클래스를 각각 `sh:targetClass`로 나열한다. 따라서 shape는 데이터 그래프의 하위 클래스 공리에 의존하지 않는다.

이 구성에서 근거는 두 단계로 구분된다. 검사기와 렌더링 위의 모형이 같은 판정을 한다는 사실은 증명으로 확인한다. 렌더링 위의 모형과 pySHACL이 같은 판정을 한다는 사실은 `tools/shacl_compare.py`의 시험으로 확인한다.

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

`Violates`는 `ShaclModel.lean`에 정의한 SHACL Core의 모형이다. 모형은 내보내기가 사용하는 구성 요소(`sh:class`, `sh:datatype`, `sh:in`, 개수 제한, 속성 경로 등)만 `Prop`으로 정의하며, 각 정의는 SHACL 명세의 문장과 대응한다. 정리는 이 모형에 대한 것이며, pySHACL의 동작은 9.2절의 시험이 확인한다.

세 가정은 `shacl` 명령이 파일을 작성하기 전에 수행하는 검사와 같다.

- `hP`는 `Schema.problems`가 비어 있다는 가정이다. `cli`는 이 목록이 비어 있지 않으면 모든 명령을 거부한다.
- `hX`는 `Shacl.problems`가 비어 있다는 가정이다. `shacl`은 이 목록이 비어 있지 않으면 거부한다(9.4절).
- `hD`는 `Shacl.dataProblems`가 비어 있다는 가정이다. `shacl --view`는 9.4절의 데이터 조건에 해당하는 데이터를 거부한다.

따라서 `shacl --view`가 파일을 작성하였다면, 각 맥락의 파일에 대해 정리가 성립한다. 정리의 가정이 명령의 거부와 같으므로, 사용자는 가정의 충족 여부를 명령의 종료 코드로 확인할 수 있다.

증명은 두 정리를 연결한다. `rule_agree`는 그래프 수준에서 shape의 위반과 규칙의 불성립(`¬ Graph.Holds`)이 같음을 증명한다. `CheckSound.lean`의 `mem_check_violations`는 규칙의 불성립을 `check`의 위반 행과 연결한다. `SchemaOk.of_problems`와 `DataOk.of_dataProblems`는 가정을 증명에 필요한 성질(IRI의 단사성, 예약된 IRI의 미사용, 경로의 내보내기 가능성 등)로 변환한다.

중첩 형상의 일치는 `ShaclAgree.lean`의 `value_iff`와 `test_iff`가 상호 재귀로 증명한다. 두 정리는 대상 개체에 한정하지 않고 렌더링의 모든 채워진 값에서 성립하도록 작성한다. 중첩 형상의 값 노드는 대상 개체가 아닌 값이기 때문이다. 모형의 `Shape.node s`는 `s`와 같은 적합 조건을 가지므로, `property` 분기는 안쪽 시험의 `test_iff`를 값 노드에 적용한다. 활성 조건의 `cond_iff`는 `sure`를 인수로 가지며, `not` 분기에서 반대 판정의 귀납 가정을 사용한다.

## 9.4 내보내기를 거부하는 규칙

`Shacl.lean`의 `Shacl.problems`는 SHACL Core로 검사기의 의미를 표현할 수 없거나, SHACL 엔진이 처리하지 못하거나 다르게 판정하는 규칙을 보고한다. `shacl` 명령은 이 경우 규칙의 이름과 이유를 출력하고 종료 코드 2로 끝난다.

- 표시로 끝날 수 있는 단계 뒤의 역방향 단계. 검사기의 경로는 표시에서 멈추지만, RDF에서 표시는 노드이므로 역방향 단계는 같은 표시 노드를 객체로 가진 모든 주어에 도달한다. 예를 들어 경로 `madeBy/^madeBy`는 공급자가 알 수 없음인 부품에서, 같은 알 수 없음 노드를 가진 다른 부품 모두에 도달한다. 표시에서 경로를 멈추는 조건은 SHACL Core의 속성 경로로 표현할 수 없다. 중첩 형상의 경로도 같은 조건으로 검사한다.
- 역방향 단계로 시작할 수 있는 중첩 형상의 경로(활성 조건 안의 중첩 형상을 포함). 중첩 형상은 `sh:or`의 넷째 항이며, pySHACL은 표시 노드에서도 `sh:or`의 모든 항을 평가한다. 표시 노드에서 역방향 단계는 같은 표시를 가진 개체에 도달하며, 그 개체의 순서 비교가 빈 노드에 도달하면 pySHACL은 검증을 중단한다. 리터럴의 값 노드에서 역방향 단계는 그 리터럴을 가진 개체에 도달한다. rdflib은 언어 태그의 대소문자를 구분하지 않고 리터럴을 비교하므로, 도달하는 개체가 `check`와 다를 수 있다. 정방향 단계로 시작하고 0회로 통과할 수 없는 경로는 표시와 리터럴에서 값에 도달하지 않으므로 두 문제가 발생하지 않는다. 역방향 탐색이 필요하면 대상을 반대쪽 개체로 정하고 규칙의 경로에 작성한다.
- 0회로 통과할 수 있는 경로를 가진 중첩 형상의 순서 비교(`lessThan p`, `lessThanOrEquals p`와 그 부정, 활성 조건 안의 중첩 형상을 포함). pySHACL은 표시 노드에서도 중첩 형상을 평가하며, 0회로 통과하는 경로는 표시 노드 자체에 도달한다. 이 빈 노드에서 순서 비교를 수행하면 pySHACL은 검증을 중단한다. `plus`처럼 0회로 통과할 수 없는 정방향 경로는 표시 노드에서 값에 도달하지 않는다. `equals p`와 `disjoint p`는 같은 경로에서도 내보낸다.
- 언어 태그가 있는 문자열을 나열한 `oneOf`. 검사기는 언어 태그를 대소문자를 구분하여 비교한다. SHACL Core에는 이러한 비교가 없으며, rdflib은 언어 태그의 대소문자를 구분하지 않는다.
- 렌더링과 모형이 사용하는 IRI와 이름. 모형은 `rdf:type`과 `rdfs:subClassOf`의 삼중항으로 클래스 소속을 판정하고, 렌더링은 `qudt:numericValue`, `qudt:unit`, `hrdf:Unknown`, `hrdf:Void`로 수량과 표시를 기술한다. 스키마의 속성이나 클래스가 이 IRI를 사용하면 셀의 삼중항과 이 삼중항을 구분할 수 없다. 보고 행의 이름(`vocabulary`, `import`, `void(...)`)과 같은 규칙 이름은 대조 도구가 보고 행과 구분할 수 없으므로 사용할 수 없다. 파일 이름이 될 수 없는 맥락 이름도 거부한다.
- 문자 집합 시험의 잘못된 구간 목록. `pattern`의 구간 목록이 비어 있거나, 시작이 끝보다 뒤인 구간이 있거나, 구간이 제어 문자(U+0000~U+001F, U+007F)를 포함하면 거부한다. SHACL 엔진은 앞의 두 경우의 정규식을 거부한다. 줄바꿈을 포함한 값의 판정은 엔진마다 다르다. 길이 범위는 `Shacl.lengthProblem?`이 검사한다. 최대 길이가 최소 길이보다 작거나 반복 횟수가 2147483647을 초과하면 거부하며, SHACL 엔진은 두 경우의 정규식을 거부한다. 상한 2147483647은 Java 정규식의 반복 횟수 상한이며, Python `re`의 상한보다 작다. 중첩 형상 안의 `pattern`도 같은 조건으로 검사한다.
- 값이 0인 `minLength`(부정, `and`, `or`, 활성 조건과 중첩 형상 안의 시험을 포함). RDF는 수량을 빈 노드로 기록한다. SHACL 명세에서 빈 노드는 모든 `sh:minLength`를 위반하며, 검사기도 수량을 모든 길이 시험의 위반으로 판정한다. 그러나 pySHACL은 길이가 0이면 빈 노드를 통과시킨다.
- `objectsOf` 대상의 순서 비교(`lessThan p`, `lessThanOrEquals p`와 그 부정)에서, 0회로 통과할 수 있거나 역방향 단계로 시작하는 경로. `sh:targetObjectsOf`는 표시 노드와 값 노드도 초점 노드로 선택하며, 본문의 보호 조건은 `sh:or`로 이 빈 노드를 통과시킨다. pySHACL은 `sh:or`의 모든 항을 평가하므로, 이 초점 노드에서도 순서 비교를 수행한다. 0회로 통과하는 경로는 초점 노드 자체에 도달하고, 역방향 단계로 시작하는 경로는 초점 노드에서 그래프의 다른 노드로 이동한다. 비교가 빈 노드에 도달하면 pySHACL은 검증을 중단한다. 정방향 단계로 시작하는 경로는 표시 노드와 값 노드에서 값에 도달하지 않는다. 시험 안의 중첩 형상에 있는 순서 비교에는 규칙의 경로에 같은 조건을 적용하며, 활성 조건의 중첩 형상에서는 `some`의 경로에 적용한다.
- pySHACL이 기본 설정에서 검증을 중단하는 깊이의 shape. pySHACL 0.40.2는 shape 안의 shape가 15단계에 도달하면 검증을 중단한다(`max_validation_depth`의 기본값 15). `Shacl.lean`의 `Shape.levels`는 Turtle 작성기가 기록하는 shape의 단계를 pySHACL과 같은 방법으로 센다. 단계는 `sh:or`와 `sh:and`의 항, `sh:not`, `sh:node`, `sh:qualifiedValueShape`의 shape, 노드 shape 안의 속성 shape마다 하나씩 증가한다. `depthProblem?`은 15단계 이상인 규칙을 거부하며, 검사기에는 깊이의 제한이 없다.

수량을 나열한 `oneOf`는 `Schema.problems`가 모든 명령에서 거부한다. RDF에서 수량은 값 노드이므로 `sh:in`에 나열할 수 없다.

`Shacl.problems`의 거부는 `shacl` 명령에만 적용되며, `check`를 포함한 다른 명령은 같은 스키마를 사용할 수 있다. 스키마 단계에서 금지하면 검사기가 판정할 수 있는 규칙까지 금지하게 된다. 다른 의미의 shape를 경고와 함께 내보내면, 두 판정의 차이가 경고 한 줄로만 사용자에게 전달된다. 거부를 선택하면 SHACL 파일이 필요한 사용자만 영향을 받으며, 작성된 모든 파일에는 일치 정리가 적용된다. 이 선택은 README의 `Assumed behaviour` 절에 기록한 가정이다.

값이 0인 `minLength`와 `objectsOf` 대상의 순서 비교는 일치 정리에 필요한 거부가 아니다. 모형은 SHACL 명세를 따르므로, 두 규칙에서도 검사기와 같은 판정을 한다. 두 경우의 거부는 shape와 모형을 변경하지 않는 가장 단순한 방법이며, pySHACL로 파일을 검증하는 사용자가 다른 판정을 받지 않도록 한다. 값이 0인 `minLength`는 수량 외의 모든 값을 통과시키므로 의미 있는 제약이 아니다. 0회 경로를 가진 중첩 형상의 순서 비교와 shape의 깊이에 대한 거부도 일치 정리에 필요하지 않으며, pySHACL이 검증을 중단하지 않도록 한다.

`and`의 두 쪽이 같은 술어를 기록하는 시험은 거부하지 않고 다른 형태로 출력한다. 두 쪽의 구성 요소를 한 노드에 기록하면, 예를 들어 `fits integer`와 `fits decimal`의 `and`는 `sh:datatype` 두 개를 가진 shape가 된다. SHACL은 `sh:datatype`과 `sh:minLength`에 shape마다 하나의 값만 허용하며, pySHACL은 이러한 shape를 읽지 못하고 오류로 중단한다. 따라서 Turtle 작성기는 두 쪽이 같은 술어를 기록하면 각 쪽을 별도의 shape로 만들어 `sh:and`로 연결한다. `sh:property`, `sh:class`, `sh:hasValue`, `sh:not`, `sh:and`, `sh:or`, `sh:node`는 한 shape에서 여러 값을 가질 수 있으므로 한 노드에 기록한다. 이 처리는 Turtle 작성기에만 해당하며, 정리가 다루는 `Shape` 값은 변경되지 않는다.

`Shacl.dataProblems`는 데이터에 대한 조건을 보고하며, `shacl --view`는 이 목록이 비어 있지 않으면 거부한다. 다음 조건은 규칙의 대상 개체가 가진 값에 의존한다.

- 같은 IRI를 가진 두 노드와, `hrdf:Absent`를 IRI로 가진 개체.
- IRI가 `urn:leanonia:blank:`로 시작하는 개체. 렌더링 파일은 `_:x` 개체를 `urn:leanonia:blank:x`로 기록하므로, 이 개체가 있으면 파일에서 두 개체가 같은 IRI를 가질 수 있다.
- 쌍 비교의 한쪽에 채워진 값과 표시 또는 미정 자리가 함께 있는 개체. 검사기는 표시를 비교에서 제외하지만, `sh:equals` 등은 표시 노드를 포함한 모든 값 노드를 비교한다. SHACL Core에는 값 노드의 일부만 선택하여 비교하는 구성 요소가 없다.
- 순서 비교(`lessThan p`, `lessThanOrEquals p`)의 한쪽에 알 수 없음, 미정 자리, 수량이 있는 개체. RDF는 이 값을 빈 노드로 기록하며, pySHACL은 빈 노드의 순서 비교에서 검증을 중단한다.
- `equals p`, `disjoint p`의 한쪽에 대문자를 포함한 언어 태그의 문자열이 있는 개체. leanonia는 태그의 표기를 보존하여 구조적 같음으로 비교하지만, SHACL 엔진은 언어 태그를 대소문자의 구분 없이 비교한다.
- 길이와 문자 집합 시험(부정과 활성 조건 안의 시험을 포함)의 값 가운데 IRI가 `_:`로 시작하는 개체. 렌더링은 이 개체를 `urn:leanonia:blank:`로 시작하는 IRI로 기록하므로, SHACL 엔진은 다른 문자열을 검사한다.
- 중첩 형상의 값 노드에서 위의 쌍 비교, 순서 비교, 언어 태그, 길이 시험의 조건. 렌더링에서 값 노드는 대상 개체와 같은 방법으로 판정되므로, 같은 조건이 필요하다. `Shacl.lean`의 `nestedFoci`가 대상 개체와 값 노드의 위치를 나열하며, 보고 문구는 조건이 적용된 개체의 IRI나 리터럴을 기록한다.
- 한 속성에 텍스트가 같고 언어 태그가 대소문자만 다른 두 문자열을 가진 개체(예: `"hello"@en-US`와 `"hello"@en-us`). 검사기는 두 값을 구분하여 세지만, RDF는 언어 태그의 대소문자를 구분하지 않으므로 두 리터럴을 하나의 값으로 센다. 이 조건은 규칙과 관계없이 모든 개체의 모든 속성에 적용한다.
- UTC 시각이 0001~9999년 밖인 `xsd:dateTime` 원시 리터럴(3.5절). leanonia는 이 리터럴을 날짜·시각으로 해석하지 않지만, SHACL 엔진은 날짜·시각으로 해석한다.
- Lean으로 작성한 데이터에서 출력 후 다른 값으로 해석되는 리터럴(`printsAsOther`). 예를 들어 `.raw "7" xsd:integer`는 출력 후 정수 7로 해석된다.

이 조건을 스키마에서 판정하지 않는 이유는 범위가 데이터의 값을 제한하지 않기 때문이다. 범위에 맞지 않는 값도 데이터에 저장되며(3장), 쌍 비교의 값에 표시가 있는지는 데이터를 읽어야 확인할 수 있다. 스키마 단계에서 거부하면 데이터에 문제가 없는 규칙도 내보낼 수 없게 된다.

일치 정리의 증명이 사용하는 데이터의 성질은 `ShaclModel.lean`의 `DataOk`이다.

<!-- src: Leanonia/ShaclModel.lean#data-ok -->
```lean
def HasNode (g : Graph S) (n : NodeId) : Prop :=
  g.Entity n ∨ ∃ s p, Slot.filled (.node n) ∈ g.cells s p

def Unmixed (V : Cell → Prop) : Prop :=
  (∃ x, V (.filled x)) → ∀ c, V c → ∃ x, c = .filled x

inductive Nested (g : Graph S) (r : Rule S.Class S.Property) :
    Leanonia.Path S.Property × Test S.Class S.Property × Value NodeId → Prop
  | target {e : NodeId} : g.Targets r.target e → Nested g r (r.path, r.test, .node e)
  | condition {e : NodeId} {path π : Leanonia.Path S.Property} {v : ValueTest S.Class S.Property}
      {t : Test S.Class S.Property} {y : Value NodeId} :
      g.Targets r.target e → (path, v) ∈ r.when.pathTests → (π, t) ∈ valueProperties v →
      g.Reach path (.node e) (.filled y) → Nested g r (π, t, y)
  | property {path π : Leanonia.Path S.Property} {s t : Test S.Class S.Property}
      {v : ValueTest S.Class S.Property} {x y : Value NodeId} :
      Nested g r (path, s, x) → v ∈ s.valueTests → (π, t) ∈ valueProperties v →
      g.Reach path x (.filled y) → Nested g r (π, t, y)

def ComparedOk (g : Graph S) : Prop :=
  ∀ r ∈ S.allRules, ∀ π t x, Nested g r (π, t, x) → ∀ op p, comparison? t = some (op, p) →
    ∀ σ ∈ [π, .prop p], Unmixed (g.Reach σ x) ∧ ∀ c, g.Reach σ x c → op.refuses c = false

def Named (iri : NodeId → IRI) (V : Cell → Prop) : Prop :=
  ∀ n, V (.filled (.node n)) → (iri n).val.startsWith "_:" = false

def MeasuredOk (g : Graph S) (iri : NodeId → IRI) : Prop :=
  ∀ r ∈ S.allRules, (∀ π t x, Nested g r (π, t, x) → t.valueTests.any ValueTest.measures = true →
      Named iri (g.Reach π x)) ∧
    ∀ e, g.Targets r.target e → ∀ u ∈ r.when.pathTests, u.2.measures = true →
      Named iri (g.Reach u.1 (.node e))

structure DataOk (g : Graph S) (iri : NodeId → IRI) : Prop where
  unique : ∀ a b, HasNode g a → HasNode g b → iri a = iri b → a = b
  not_absent : ∀ a, HasNode g a → iri a ≠ hrdfAbsent
  compared : ComparedOk g
  years : ∀ e p l, Slot.filled (.lit l) ∈ g.cells e p → outsideYears l = false
  measured : MeasuredOk g iri
```

`DataOk`의 다섯 필드는 위 목록에서 `urn:leanonia:blank:` IRI와 마지막 항목(`printsAsOther`)을 제외한 조건에 대응한다. `unique`와 `not_absent`는 IRI의 유일성과 `hrdf:Absent`의 미사용이다. `compared`(`ComparedOk`)는 쌍 비교가 적용되는 모든 위치에서, 두 쪽의 칸에 채워진 값과 다른 칸이 함께 있지 않고(`Unmixed`) 비교가 거부하는 칸(`PairOp.refuses`)이 없다는 성질이다. `years`는 범위 밖의 날짜·시각 원시 리터럴이 없다는 성질이고, `measured`(`MeasuredOk`)는 길이와 문자 집합 시험의 값에 `_:` 개체가 없다는 성질이다. `measured`는 활성 조건의 길이 시험에도 적용된다.

위치는 귀납 술어 `Nested g r (π, t, x)`로 정의하며, 규칙 `r`의 시험 `t`가 경로 `π`로 값 `x`에 적용된다는 명제이다. `target`은 대상 개체에서 규칙의 경로와 시험의 위치이다. `property`는 한 위치의 값 시험에 있는 중첩 형상이 경로로 도달한 채워진 값에서 만드는 위치이다. `condition`은 활성 조건의 `some` 안에 있는 중첩 형상의 위치이다. 활성 조건 안의 중첩 형상도 렌더링에서 대상 개체의 시험과 같은 방법으로 판정되므로, 같은 데이터 조건이 필요하다. `dataProblems`는 `Shacl.lean`의 `nestedFoci`로 위치를 계산한다. `DataOk.of_dataProblems`는 `nestedFoci`의 원소가 정확히 `Nested`의 위치라는 보조 정리 `mem_nestedFoci`를 사용한다. `ShaclAgree.lean`의 `DataOk.of_dataProblems`는 `dataProblems`가 빈 목록이면 다섯 필드가 성립함을 증명한다. 반대 방향의 `dataProblems_eq_nil`은 일곱 가정에서 `dataProblems`가 빈 목록임을 증명한다. 가정 `hlit`은 `years`에 `printsAsOther`의 조건을 추가하고, 가정 `hblank`는 노드의 IRI가 `urn:leanonia:blank:`로 시작하지 않는다는 조건이다. 가정 `htag`는 한 자리가 같은 텍스트를 대소문자만 다른 두 언어 태그로 가지지 않는다는 조건이다.

`printsAsOther`의 검사는 `DataOk`에 포함되지 않는다. 정리는 `Literal` 값에 대한 것이므로, 이 검사는 pySHACL이 읽는 파일이 렌더링과 같은 값을 가지도록 작성기를 보호하는 역할을 한다. `urn:leanonia:blank:`의 검사도 같은 역할을 한다. 모형의 렌더링은 개체를 IRI로 구분하므로 `_:x`와 `urn:leanonia:blank:x`는 다른 항이지만, N-Triples 작성기는 두 개체를 같은 IRI로 기록한다. 언어 태그의 대소문자 검사도 `DataOk`에 포함되지 않는다. 모형의 그래프는 두 리터럴을 다른 값으로 저장하므로 정리에는 이 조건이 필요하지 않다. 이 검사는 pySHACL이 세는 값의 수를 검사기와 같게 한다.

## 9.5 pySHACL로 같은 판정을 얻는 조건

pySHACL로 `check`와 같은 판정을 얻으려면 `shacl <dir> --view`가 작성한 `<맥락>.view.nt`를 데이터 그래프로 사용한다. pySHACL은 `inference="none"`으로 실행하고, rdflib의 리터럴 정규화를 사용하지 않는다(`rdflib.NORMALIZE_LITERALS = False`). 정규화를 사용하면 `"2024-01-01Z"`가 `"2024-01-01"`로 변환되어 `sh:pattern`을 통과하므로, 시간대가 있는 날짜의 범위 위반이 보고되지 않는다.
