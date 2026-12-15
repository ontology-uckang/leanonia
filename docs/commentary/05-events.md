# 5. 사건, 액션, 보존 정리

이 장은 액션의 사건을 적용할 때 단계가 변경한 부분만 검사하여도 데이터셋 전체의 조건이 유지되는 이유를 설명한다(명세 SC3e, F19, AC-06, AC-09(3)). 사건과 기록을 추가하는 구조는 3장(`03-data.md`)에서, 유지되는 조건 `Dataset.Satisfies`는 4장(`04-rules.md`)에서 설명한다.

## 5.1 단계와 결과

데이터셋은 기록을 추가하는 방식으로만 변경한다(명세 SC3e, D4). `Submit.lean`의 `Dataset.apply`는 단계 하나를 수행하며, 단계는 액션의 제출(`submit`), 사건의 확정(`commit`), 사건의 취소(`abort`)의 세 종류이다. 결과는 수락(`accepted`), 거부(`rejected`), 오류(`error`) 가운데 하나이다. 오류는 인수, 기록의 구조, 사건의 상태 같은 입력의 문제이고, 거부는 입력에 문제가 없으나 규칙을 위반하는 경우이다.

수락된 결과는 원래 데이터셋에 새 기록을 추가한 `d.append r`이며, 기존 기록은 삭제되지 않는다. 확정된 효과를 철회하려면 새 사건을 기록한다. 예를 들어 도서관 예제의 반납은 대출을 종료하는 사건을 기록한다. `evals/Statements.lean`의 `ac06_prefix`는 수락된 결과가 `d.append r`이고 이전 기록을 접두부로 가짐을 고정한다(AC-06).

액션은 팔란티어 온톨로지의 액션에 해당하며, 실행 결과는 미확정 사건의 기록이다. 제출은 두 상태를 검사한다. 하나는 액션의 사건을 모두 확정한 가정 상태이며, 이 검사가 제출 조건이다. 다른 하나는 실제로 반환하는 미확정 상태이며, 보존 정리가 이 상태에 대한 검사를 필요로 한다. 제출 조건은 스키마의 규칙에서 계산되므로, 사용자는 액션의 검증 조건을 규칙과 별도로 작성하지 않는다(명세 F19).

확정과 취소는 그 시점의 데이터셋에서 다시 검사한다. 제출한 뒤에 다른 사건이 확정되어 같은 미정 자리가 채워지거나 대출 한도에 도달하였을 수 있기 때문이다. 도서관 예제(`examples/library/`)의 `#guard`가 제출, 확정, 취소의 결과를 확인한다.

## 5.2 국소 검사

`Submit.lean`의 `localCheck d d'`는 단계 전의 데이터셋 `d`와 단계 후의 데이터셋 `d'`를 비교하여 새로 생긴 위반만 보고한다. 규칙 부분은 다음 세 단계로 구성된다.

1. 변경의 계산. `Graph.changes`는 맥락마다 두 현재 상태를 비교하여 행이 달라진 속성과 클래스, IRI 이름의 변경 여부를 계산한다.
2. 규칙의 선택. `Rule.reads`는 규칙이 참조하는 속성, 클래스, IRI 여부를 대상, 경로의 모든 단계, 조건, 값 시험에서 수집한다. `Reads.touches`는 변경된 속성이나 클래스를 참조하는 규칙만 선택한다.
3. 판정. 선택한 규칙을 새 현재 상태의 모든 대상에서 4장의 `Check.judge`로 판정하고, 이전 상태에서 실패하지 않은 (규칙, 개체) 쌍만 위반으로 보고한다.

선택의 단위는 속성과 클래스이며, 개체 단위로 선택하지 않는다. `inv`, `seq`, `plus` 경로를 가진 규칙은 다른 개체의 칸을 참조하므로, 개체 단위로 선택하려면 변경이 영향을 미치는 개체를 도달 관계로 계산해야 한다. 속성 단위의 선택은 이 계산이 필요하지 않고 경로의 길이와 무관하다. 그 대신 판정하는 규칙의 수가 증가하며, 선택한 규칙은 모든 대상에서 판정한다(m5 설계 6.1절).

이전 상태에서 이미 실패하던 쌍을 보고하지 않는 이유는 가져온 데이터에 있는 위반이 무관한 단계를 막지 않게 하기 위함이다. 예를 들어 대출 한도를 이미 초과한 회원의 반납은 수락된다. 규칙을 만족하는 데이터에서는 모든 실패가 새 실패이므로, 이 처리는 보존 정리에 영향을 미치지 않는다(m5 설계 6.3절).

미정 자리와 사건의 조건도 같은 방식으로 판정한다. `newVoidFindings`는 새로 생긴 값과 미정 자리의 공존만, 사건 부분은 `d'.eventFindings` 가운데 `d.eventFindings`에 없는 것만 보고한다. 대응 규칙은 `bindingCheck`가 판정하며, 이는 5.4절에서 설명한다.

## 5.3 보존 정리

`Preserve.lean`의 두 정리가 국소 검사의 의미를 고정한다.

<!-- src: Leanonia/Preserve.lean#local-check -->
```lean
theorem localCheck_sound (d d' : Dataset O) (hs : d.Satisfies)
    (hf : (localCheck d d').findings = []) : d'.Satisfies := by
  have hkept := localCheck_preserves_rules_voids_events d d' ⟨hs.rules, hs.voids, hs.events⟩ hf
  simp only [localCheck, List.append_eq_nil_iff] at hf
  exact ⟨hkept.1, hkept.2.1, hkept.2.2,
    bindingCheck_sound _ _ _ _ _ iri_eq_of_names hs.bindings hf.2⟩

theorem apply_preserves (d : Dataset O) (step : Step O) (d' : Dataset O) (r : Records O)
    (lc : LocalCheck O) (hs : d.Satisfies) (h : d.apply step = .accepted d' r lc) :
    d'.Satisfies :=
  localCheck_sound d d' hs (apply_accepted d step d' r lc h).2
```

`localCheck_sound`는 `d`가 모든 조건을 만족하고 국소 검사가 위반을 찾지 않으면 `d'`도 모든 조건을 만족한다는 정리이다. `apply_preserves`는 이를 단계에 적용한 것이다. `Submit.lean`의 `apply_accepted`가 수락된 결과는 `d.append r`이고 그 국소 검사의 위반이 없음을 보이므로, 증명은 한 줄이다. `evals/Statements.lean`의 `ac09_local_check`와 `ac09_preservation`이 두 문장을 고정한다(AC-09(3)).

국소 검사만으로 충분한 이유를 규칙의 선택 여부에 따라 두 경우로 나누어 설명한다.

- 선택된 규칙. 새 상태의 모든 대상에서 판정한다. `d`가 조건을 만족하므로 이전 상태에서 실패한 쌍은 없고, 새 상태의 실패는 모두 위반으로 보고된다. 따라서 위반이 없으면 선택된 규칙은 새 상태에서 성립한다(`contextCheck_rules`).
- 선택되지 않은 규칙. 규칙이 참조하는 속성의 칸, 클래스의 소속, IRI가 두 상태에서 같다. 같은 것을 참조하는 규칙은 같은 참값을 가지므로, 이전 상태의 참값이 새 상태에서 유지된다.

두 번째 경우를 증명하는 정리가 `Preserve.lean`의 프레임 보조정리이다. `Graph.Agree`는 두 그래프가 규칙이 참조하는 부분에서 같다는 조건이며, `Graph.Satisfies_frame`은 이 조건에서 규칙의 참값이 같음을 보인다. 경로 부분의 증명(`Graph.Reach.frame`)은 `Graph.Reach`의 도출에 대한 귀납이므로 경로의 길이와 무관하다. `ValueTest`, `Test`, `Condition`, `Target`은 생성자마다 한 경우씩 증명한다(`ValueTest.test_frame`, `Test.Holds_frame`, `Graph.When_frame`, `Graph.Targets_frame`). `Graph.agree_of_not_touches`는 선택되지 않은 규칙에서 `Graph.Agree`가 성립함을 보인다.

IRI를 참조하는 규칙(`oneOf` 시험)에는 별도의 처리가 필요하다. 개체는 실행 중에 정수 번호로 식별되고 IRI는 데이터셋의 이름 목록(`names`)에서 계산되기 때문이다(명세 D9). 이름 목록이 같으면 두 상태의 IRI가 같고(`iri_eq_of_names`), 다르면 IRI를 참조하는 규칙이 모두 선택된다.

## 5.4 대응 규칙의 보존

대응 규칙(6장)은 기본 맥락과 두 관점 맥락의 세 그래프를 참조한다. `Submit.lean`의 `Binding.touched`는 세 그래프의 변경을 각각 확인하여 대응 규칙을 선택한다. 두 관점 맥락에서는 대응 규칙의 클래스를, 기본 맥락에서는 활성 조건이 참조하는 속성과 기본 스키마의 모든 클래스를 확인한다. 모든 클래스를 확인하는 이유는 판정 대상이 기본 맥락에 클래스가 있는 개체이기 때문이다. 개체의 시작과 종료는 조건이 참조하는 속성을 변경하지 않고도 판정 대상을 변경한다.

증명의 구조는 규칙과 같다. 선택된 대응 규칙은 새 상태에서 판정하고, 선택되지 않은 대응 규칙은 `Graphs.Binds_frame`으로 참값을 유지한다(`bindingCheck_sound`). `localCheck_sound`는 대응 규칙을 제외한 세 조건의 보존(`localCheck_preserves_rules_voids_events`)과 대응 규칙의 보존을 통합한다. 세 조건의 보존은 `hs.bindings`를 사용하지 않으므로, 대응 규칙을 위반하는 데이터에서도 수락된 단계는 나머지 세 조건을 보존한다. `evals/Statements.lean`의 `BindingLevel` 절이 이 성질을 예시로 확인한다.

사건이 기본 맥락의 사실을 변경하여 대응 규칙을 활성화하는 경우도 국소 검사가 거부한다(명세 F19). 제조 설비 예제에서 사건 `ev_77`은 `anomaly_77`의 온도 미정 자리 `reading_77`을 85.0 ℃로 채운다. 이 개체는 안전 해석(Hazard)만 있고 품질 해석(DefectCause)이 없으므로 확정이 거부된다. `examples/plant/Plant.lean`의 `#guard`가 이 결과를 고정한다.

## 5.5 정리가 약속하는 것

두 정리는 임의의 두 데이터셋에 대해 성립하며, 데이터의 형식에 대한 가정이 없다. 정리가 약속하는 것은 조건을 만족하는 데이터셋에서 출발한 경우의 보존이다. 가져온 데이터에 위반이 있으면 `d.Satisfies`가 성립하지 않으므로 정리는 결론을 주지 않는다. 이 경우에도 국소 검사는 새로 생긴 실패만 보고하므로, 새 실패를 만들지 않는 단계는 기존 위반과 무관하게 수락된다.

`apply_preserves_rules`는 `d.Satisfies`의 네 조건 가운데 스키마 규칙(`d.RulesHold`)과 대응 규칙(`d.BindingsHold`)만 가정하고, 수락된 단계 뒤의 `d'`에서도 두 규칙이 성립함을 보인다. 이는 AC-09(3)이 기술하는 보존의 형태이다. 따라서 가져온 데이터가 미정 자리나 사건의 조건을 위반하여도, 두 규칙을 만족하면 수락된 단계는 두 규칙을 보존한다.

국소 검사가 항상 위반을 보고한다면 정리의 가정이 성립하지 않으므로 정리는 공허하게 참이 된다. 제조 설비 예제의 `stepData`는 이 경우가 아님을 보인다. `check`는 이 데이터에서 위반을 보고하지 않으므로 `check_sound`에 의해 조건이 성립한다. `ev_91`의 확정은 위반 없이 수락되고, `ev_77`과 `ev_92`의 확정은 거부된다. 커널은 `HashMap`을 사용하는 `check`를 계산할 수 없고 `native_decide`는 사용하지 않으므로, 이 결과는 `#guard`의 실행으로 확인한다(명세 T11).
