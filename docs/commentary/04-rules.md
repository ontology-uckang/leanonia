# 4. 규칙의 의미와 검사기의 건전성

이 장은 규칙의 의미를 Lean의 명제로 정의하는 방법과, 검사기의 결과가 그 의미와 일치한다는 증명을 설명한다(명세 F18, E1a, AC-05, AC-09(1)). 규칙을 선언하는 스키마는 2장(`02-schema.md`)에서, 규칙이 판정하는 자리 상태와 데이터셋은 3장(`03-data.md`)에서 설명한다.

## 4.1 생성자로 작성한 규칙

규칙은 대상, 경로, 시험, 조건, 메시지의 다섯 필드를 가진 구조체이며, 각 필드의 값은 열거형의 생성자로 작성한다. 다음은 `Rule.lean`의 시험, 대상, 조건, 규칙의 정의이다.

<!-- src: Leanonia/Rule.lean#rule -->
```lean
inductive Test (C : Type) where
  | minCount (n : Nat)
  | maxCount (n : Nat)
  | each (t : ValueTest C)
  | minCountOf (n : Nat) (t : ValueTest C)
  | maxCountOf (n : Nat) (t : ValueTest C)
  | stated
  | consistent

inductive Target (C P : Type) where
  | classes (cs : List C)
  | subjectsOf (p : P)

inductive Condition (C P : Type) where
  | always
  | is (c : C)
  | some (path : Path P) (t : ValueTest C)
  | not (c : Condition C P)
  | and (a b : Condition C P)
  | or (a b : Condition C P)

structure Rule (C P : Type) where
  name : String
  target : Target C P
  path : Path P
  test : Test C
  when : Condition C P := .always
  message : String := ""
```

규칙을 `Bool`을 반환하는 함수로 작성하지 않은 이유는 같은 규칙 값을 네 구성 요소가 사용하기 때문이다. `Semantics.lean`은 규칙의 의미를 명제로 정의하고, `Check.lean`의 `check`는 규칙을 계산으로 판정한다. `Submit.lean`의 `Rule.reads`는 규칙이 참조하는 속성과 클래스를 계산하고(5장), `Shacl.lean`은 규칙을 SHACL shape로 변환한다(9장). 함수로 작성한 규칙은 실행할 수 있으나, 참조하는 속성을 계산하거나 SHACL로 변환할 수 없다.

시험(`Test`)의 생성자는 SHACL Core의 제약에 대응한다. `minCount`와 `maxCount`는 `sh:minCount`와 `sh:maxCount`에, `minCountOf`와 `maxCountOf`는 `sh:qualifiedMinCount`와 `sh:qualifiedMaxCount`에 해당한다. `each`는 모든 채워진 값에 값 시험(`Rule.lean`의 `ValueTest`)을 적용한다. `stated`와 `consistent`는 자리 상태에 대한 시험이며, 사용자가 작성하지 않고 `Schema.lean`의 `Schema.derivedRules`가 생성한다(2장).

`Target`, `Condition`, `Rule`은 스키마의 클래스 타입 `C`와 속성 타입 `P`를 매개변수로 가진다. 따라서 규칙은 자신이 속한 스키마의 어휘만 사용할 수 있으며, 다른 관점의 속성을 참조한 규칙은 빌드 오류가 된다(AC-02).

대상(`Target`)은 규칙을 적용할 개체를 정한다. `.classes cs`는 `cs`의 클래스 또는 그 하위 클래스로 기록된 개체이며, SHACL의 `sh:targetClass`와 같은 의미이다(명세 F18). 정의식으로 분류된 소속은 대상에 포함하지 않으며, 그 이유는 7장(`07-classification.md`)에서 설명한다. `.subjectsOf p`는 속성 `p`의 칸(값, 표시, 미정 자리)을 하나 이상 가진 개체이며 `sh:targetSubjectsOf`에 해당한다.

조건(`Condition`)은 규칙을 적용하는 추가 조건이며, 기본값 `.always`는 모든 대상에 적용함을 의미한다. 조건은 채워진 값만 확인하여 참과 거짓으로 판정한다. 예를 들어 `.some path t`는 경로로 도달하는 채워진 값이 시험 `t`를 통과할 때 성립하며, 미정 자리와 표시는 이 조건을 성립시키지 않는다. 6장의 대응 규칙도 같은 `Condition` 타입으로 활성 조건을 작성한다.

## 4.2 시험의 의미와 자리 상태

`Semantics.lean`의 `Test.Holds`는 시험 하나의 의미를 정의한다. 인수 `V`는 개체에서 규칙의 경로로 도달하는 칸(`Cell`)의 집합이며, 칸 하나는 3장의 자리 상태(`Slot`) 하나이다.

<!-- src: Leanonia/Semantics.lean#test-holds -->
```lean
def Test.Holds {C : Type} (vt : ValueTest C → Value NodeId → Bool) :
    Test C → (Cell → Prop) → Prop
  | .stated, V => ∃ c, V c
  | .minCount n, V => Count.AtLeast n (fun c => V c ∧ Slot.promisesValue c = true)
  | .maxCount n, V => Count.AtMost n (fun c => V c ∧ Slot.hasValue c = true)
  | .each t, V => ∀ x, V (.filled x) → vt t x = true
  | .minCountOf n t, V => Count.AtLeast n (fun c => V c ∧ Slot.mayMatch (vt t) c = true)
  | .maxCountOf n t, V => Count.AtMost n (fun c => V c ∧ Slot.passes (vt t) c = true)
  | .consistent, V => ¬ ((∃ x, V (.filled x)) ∧ ∃ m, V m ∧ Slot.isMarker m = true)
```

`V`의 타입이 `Cell → Prop`인 이유는 경로의 의미를 귀납적 관계 `Graph.Reach`(`Semantics.lean`)로 정의하기 때문이다. `plus` 경로는 같은 단계를 반복하여 도달하는 모든 칸을 포함하며, 이 집합은 계산하지 않고 명제로 정의한다. 개수는 Mathlib을 사용하지 않으므로 `Semantics.lean`의 `Count.AtLeast`와 `Count.AtMost`로 정의한다. `AtLeast n P`는 `P`를 만족하는 서로 다른 칸 `n`개의 목록이 존재함을 의미한다. `AtMost n P`는 `P`를 만족하는 서로 다른 칸의 목록이 모두 `n`개 이하임을 의미한다.

자리 상태별 판정은 다음 원칙을 따른다. 알 수 없음은 존재하지만 성질을 모르는 값이다. 미정 자리는 사건이 채우기 전의 상태이며, 이후에 채워질 수도 있고 채워지지 않을 수도 있다. 검사기는 두 상태를 데이터에 유리하게 해석하여, 어떻게 확정되더라도 규칙이 성립하지 않는 경우에만 위반을 보고한다(m2 설계 3.1~3.2절). 없음은 값이 없다는 확정된 기록이다. 각 시험이 사용하는 `Slot`의 판정 함수는 다음과 같다.

| 함수 | 채워짐 | 알 수 없음 | 없음 | 미정 | 사용하는 시험 |
|---|---|---|---|---|---|
| `promisesValue` | 참 | 참 | 거짓 | 참 | `minCount` |
| `hasValue` | 참 | 참 | 거짓 | 거짓 | `maxCount` |
| `mayMatch t` | `t`의 결과 | 참 | 거짓 | 참 | `minCountOf` |
| `passes t` | `t`의 결과 | 거짓 | 거짓 | 거짓 | `maxCountOf` |
| `isMarker` | 거짓 | 참 | 참 | 거짓 | `consistent` |

미정 자리는 최소 개수에 포함하고 최대 개수에서는 제외한다. 채워지면 값 하나가 되어 최소 개수에 기여하고, 채워지지 않으면 최대 개수에 영향을 미치지 않기 때문이다. 채움을 확정하는 단계에서는 5장의 국소 검사가 최대 개수를 다시 판정한다. 알 수 없음은 값이므로 두 개수에 모두 포함한다. 값 시험에서는 `each`와 `minCountOf`가 알 수 없음을 시험을 통과하는 값으로, `maxCountOf`가 통과하지 않는 값으로 해석한다.

이 정의에서 명세 E1a의 판정이 성립한다. 필수 규칙(`minCount 1`)은 채워짐, 알 수 없음, 미정에서 성립하고, 없음과 칸이 없는 자리에서는 성립하지 않는다. 미정 자리는 위반이 아니며, `check`가 규칙과 별도로 미정 목록(`pending`)에 보고한다. 범위 규칙(`each (fits r)`)은 `.filled` 칸에만 적용되므로 채워진 값만 판정한다. `evals/Statements.lean`의 `TestLevel`과 `GraphLevel` 절은 이 판정을 예시로 증명한다. 의미를 변경하면 예시가 컴파일되지 않으므로 관문 G3이 실패한다(AC-05).

값 시험의 판정은 `Semantics.lean`의 `ValueTest.test` 하나로 정의하고 인수 `vt`로 전달한다. 의미와 검사기는 같은 함수를 사용하며, 유형 판정 함수(`hasType`)만 각각의 것을 전달한다. 따라서 수치 비교, 단위, 범위의 판정은 두 쪽에서 동일하고, 건전성 증명은 경로, 개수, 대상의 계산만 다룬다.

## 4.3 데이터셋이 만족하는 조건

`Dataset.Satisfies`는 데이터셋이 온톨로지를 만족한다는 명제이며, 네 조건을 필드로 가진 구조체이다.

<!-- src: Leanonia/Semantics.lean#satisfies -->
```lean
structure Dataset.Satisfies {O : Ontology} (d : Dataset O) : Prop where
  rules : d.RulesHold
  voids : d.VoidsAlone
  events : d.EventsHold
  bindings : d.BindingsHold
```

- `rules`(`Dataset.RulesHold`). 모든 맥락의 모든 규칙(`Schema.allRules`)이 현재 상태(`d.view`)에서 성립한다. 규칙 하나는 대상인 모든 개체에서, 조건이 성립하면 경로로 도달하는 칸이 시험을 만족할 때 성립한다(`Graph.Satisfies`, `Graph.Holds`).
- `voids`(`Dataset.VoidsAlone`). 성립하는 개체의 저장된 자리 하나에 미정 자리와 채워진 값이 함께 기록되지 않는다(명세 SC5-2). 미정 자리가 채워진 뒤의 현재 상태에서는 이 모순이 값 두 개로 나타나므로, 이 조건은 저장된 기록에서 판정한다(m5 설계 4.2절).
- `events`(`Event.lean`의 `Dataset.EventsHold`). 사건의 확정과 취소, 미정 자리의 채움이 서로 모순되지 않는다(5장).
- `bindings`(`Dataset.BindingsHold`). 모든 대응 규칙이 성립한다(6장).

네 조건을 구조체의 필드로 구분한 이유는 증명이 필요한 부분에 필드 이름으로 접근하기 때문이다. 예를 들어 5장의 `localCheck_sound`는 `hs.bindings`로 대응 규칙 부분만 전달한다. 새 종류의 조건은 필드 하나로 추가하며, 필드 이름으로 접근하는 기존 증명은 변경되지 않는다.

## 4.4 건전성 정리

`Check.lean`의 `check`는 해시 테이블 색인(`Check.Index`)과 너비 우선 탐색으로 위반을 계산한다. 반면 `Dataset.Satisfies`는 계산하지 않는 명제이다. `check_sound`는 두 정의를 연결하며, 검사기가 위반을 보고하지 않으면 데이터셋이 의미를 만족함을 증명한다(AC-09(1)).

<!-- src: Leanonia/CheckSound.lean#check-sound -->
```lean
theorem check_sound {O : Ontology} (d : Dataset O) :
    (check d).violations = [] → d.Satisfies := by
  intro hv
  refine ⟨fun c r hr e ht => ?_, fun c e p v x hl hvoid hx => ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hn
    obtain ⟨detail, hm⟩ := (mem_check_violations d c r e).2 ⟨hr, ht, hn⟩
    rw [hv] at hm
    cases hm
  · obtain ⟨voids, values, hm⟩ := (mem_check_void d c e p).2
      ((Check.Index.mem_mixedSlots _ _ e p).2 ⟨hl, ⟨v, hvoid⟩, ⟨x, hx⟩⟩)
    rw [hv] at hm
    cases hm
  · apply (d.eventFindings_eq_nil_iff).mp
    match hf : d.eventFindings with
    | [] => rfl
    | f :: _ =>
      have hm := (mem_check_event d f).mpr (by simp [hf])
      rw [hv] at hm
      cases hm
  · apply (bindingFindings_eq_nil_iff d.view d.iri).mp
    simp only [check, List.append_eq_nil_iff] at hv
    exact hv.2
```

증명은 네 필드마다 한 경우이며, 각 경우는 귀류법을 사용한다. 필드가 성립하지 않는 위치(맥락, 규칙, 개체)가 있으면, 소속 보조정리가 그 위치의 위반이 `(check d).violations`에 있음을 보인다. 이는 위반 목록이 비어 있다는 가정과 모순이다. 규칙 부분의 소속 보조정리는 `mem_check_violations`이고, 미정 자리, 사건, 대응 규칙 부분은 각각 `mem_check_void`, `mem_check_event`, `bindingFindings_eq_nil_iff`이다.

정리가 짧은 이유는 계산과 의미의 대응을 `CheckSound.lean`의 보조정리가 세 층으로 증명하기 때문이다(m2 설계 5.3절).

1. 색인의 조회는 목록의 거르기와 같다. 예를 들어 `Check.Index.hasType_build`는 색인의 유형 판정이 `Graph.hasType`과 같음을 보인다.
2. 경로의 계산은 경로의 의미와 같다. `Check.Index.mem_follow`는 색인이 계산한 칸의 목록과 `Graph.Reach`가 같은 칸을 포함함을 보인다. `plus` 경로는 방문 집합의 불변식과 연료의 충분성으로 증명한다.
3. 개수의 계산은 개수의 의미와 같다. `Check.le_length_filter_iff`는 중복 없는 목록에서 거른 목록의 길이가 `Count.AtLeast`와 동치임을 보인다.

세 층으로부터 `Check.judge_eq_none`이 성립한다. 규칙과 개체 한 쌍에서 `Check.judge`가 위반을 찾지 않는 것은 "개체가 대상이면 규칙이 성립한다"와 동치이다. 5장의 국소 검사는 같은 `Check.judge`를 사용하므로 이 보조정리를 다시 사용한다.

역방향의 `check_complete`도 증명되어 있다. 데이터셋이 의미를 만족하면 검사기는 위반을 보고하지 않는다. 두 정리에 의해 검사기는 위반을 누락하지 않고, 의미를 만족하는 데이터에서 위반을 보고하지 않는다. `check_settled`는 위반과 미정이 모두 없을 때 현재 상태에 미정 자리가 없음을 추가로 보인다. 이 경우의 결론은 미정 자리의 해석과 무관하다.

세 정리는 모든 온톨로지와 데이터셋에 대해 성립하며, 데이터의 형식에 대한 가정이 없다. 정리가 사용하는 `View.lean`의 `Dataset.view`는 확정된 사건의 효과를 목록 검색으로 계산하는 단순한 정의이다. 실행 코드는 `ViewFast.lean`의 색인을 사용하는 `Dataset.viewFast`를 실행한다. 두 정의가 같다는 `@[csimp]` 정리 `view_eq_viewFast`에 의해 컴파일러가 함수를 교체하므로, 정리의 함수와 실행되는 함수는 같다. 관문 G3은 `evals/Statements.lean`에서 세 정리의 문장을 타입으로 고정한다(`ac09_check_sound` 등). 수용 기준 AC-09는 `#print axioms`로 표준 공리만 사용함을 확인한다(명세 T11).

가져오기의 진단(알 수 없는 어휘, 다른 관점의 어휘)은 데이터셋에 저장되지 않으므로 이 정리의 범위 밖이다. 다른 관점의 어휘는 6장에서, 가져오기의 오류는 8장(`08-import.md`)에서 설명한다.
