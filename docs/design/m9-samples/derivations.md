# AC-12 기대 결과의 유도

`expected/ac12_<예제>_<번호>.csv`는 예제의 Lean 데이터와 질의의 정의로부터 손으로 유도하였다. 스케치의 출력은 사용하지 않았다. 번호는 `App.queries`에서 질의의 위치(1부터)이다. 행은 유도한 순서로 기록하였으며, 비교에서 행의 순서는 사용하지 않는다. 셀 형식은 `../m9-queries.md`의 CSV 형식 절을 따른다.

유도는 다음 순서로 수행하였다.

1. 사건과 상태로부터 현재 상태(`d.view`)에 남는 개체와 채워지는 미정 자리를 판정한다.
2. 질의의 원자를 왼쪽부터 적용하여 변수의 값을 결정한다. 변수는 채워진 값에만 대응한다. 따라서 알 수 없음, 없음, 미정인 자리는 행을 만들지 않는다.
3. 클래스 원자 `?x a C`는 기록된 타입이 C이거나 C의 하위 클래스인 개체에 해당한다. 정의에 의한 분류(M7)는 적용하지 않는다.
4. 선택한 열의 값을 셀로 변환한다. IRI는 그대로, 문자열은 따옴표로 감싸고, 언어 태그는 닫는 따옴표 뒤에 `@ko`로 기록한다. 수량은 `<수치> <단위 IRI>`이며 수치는 기록된 소수 자릿수를 유지한다.

## 도서관 (`examples/library/Library.lean`, 변경 없음)

현재 상태의 판정은 다음과 같다.

- `loan_1`은 확정된 `ev_return_1`이 종료하므로 현재 상태에 없다.
- `loan_2`는 확정된 `ev_handover_2`가 시작한다. 같은 사건이 미정 `next_book_1`을 `bob`으로 채우므로 `loan_2`의 borrower는 `bob`이다.
- `reservation_1`은 확정된 `ev_reserve_1`이 시작하며, recipient(미정 `next_book_1`)도 `bob`으로 채워진다.
- `reservation_2`는 취소된 `ev_reserve_2`가 시작하므로 현재 상태에 없다.

| 번호 | 질의 | 유도 | 행 수 |
|---|---|---|---|
| 1 | `current-loans` | 현재 Loan은 `loan_2`이다. borrower `bob`의 name은 "Bob", item `book_1`의 title은 "Dune", dueDate는 2026-04-01이다 | 1 |
| 2 | `reservations` | 현재 Reservation은 `reservation_1`이다. item `book_1`("Dune"), reservedBy `bob`("Bob"), recipient `bob`("Bob")이다 | 1 |
| 3 | `borrowed-titles` | name을 가진 개체는 `alice`와 `bob`이다. `alice`를 borrower로 가진 `loan_1`은 현재 상태에 없다. `bob`은 `loan_2`와 `book_1`을 거쳐 "Dune"에 도달한다 | 1 |

## 제조 설비 이상 (`PlantM9`, S1 적용)

S1에 따라 기본 맥락에 `partOf`(범위 Equipment)와 설비 두 개를 추가하였다. `press_1 partOf line_3`, `line_3 partOf site_1`이고, label은 각각 "Line 3", "Site 1"이다. 사건은 없다. 온도 단위는 `http://qudt.org/vocab/unit/DEG_C`, 진동 단위는 `http://qudt.org/vocab/unit/MilliM-PER-SEC`이다.

| 번호 | 질의 | 유도 | 행 수 |
|---|---|---|---|
| 1 | `temperatures` | Anomaly 세 개가 모두 `press_1`("Press 1")에 연결되며 온도는 85.0, 80.0, 79.9 DEG_C이다 | 3 |
| 2 | `vibrations` | `anomaly_85`의 vibration은 알 수 없음, `anomaly_80`은 없음이므로 행이 없다. `anomaly_79`만 79.9 DEG_C와 4.2 MilliM-PER-SEC를 가진다 | 1 |
| 3 | `hazards` (safety 맥락) | safety 맥락의 Hazard 세 개의 severity는 "high", "medium", "low"이다 | 3 |
| 4 | `equipment-units` | Equipment는 `press_1`, `line_3`, `site_1`이다. `partOf+`로 `press_1`은 `line_3`과 `site_1`, `line_3`은 `site_1`에 도달한다. `site_1`은 도달하는 개체가 없다 | 3 |

## 카페인 분석 (`examples/caffeine/Caffeine.lean`, 변경 없음)

`datum`(IAO_0000032)의 하위 클래스는 농도, 함량, 검출 한계, 정량 한계, 정밀도, 정확도이다. 단위는 mg/L이 `http://purl.obolibrary.org/obo/UO_0000273`, mg/g이 `https://example.org/caffeine-ontology#milligram_per_gram`, %가 `http://purl.obolibrary.org/obo/UO_0000187`이다.

| 번호 | 질의 | 유도 | 행 수 |
|---|---|---|---|
| 1 | `datum-values` | 측정값과 label을 모두 가진 datum은 농도 2개, 함량 2개, 검출 한계 2개, 정량 한계 2개, 정밀도 2개, 정확도 2개이다 | 12 |
| 2 | `regular-lineage` | 아래 표의 단계로 입력 8개에 도달한다 | 8 |

`regular-lineage`의 경로 `(^hasOutput/hasInput)+`는 산출물에서 그것을 만든 과정으로 이동한 뒤 그 과정의 입력으로 이동하는 단계를 반복한다. 출발점은 `d_massfrac_regular`이다.

| 단계 | 출발 | 과정 (`^hasOutput`) | 입력 (`hasInput`) |
|---|---|---|---|
| 1 | `d_massfrac_regular` | `calc_regular` | `d_conc_regular` |
| 2 | `d_conc_regular` | `assay_regular` | `injection_solution_regular`, `caffeine_in_regular` |
| 3 | `injection_solution_regular` | `dilution_regular` | `filtrate_regular` |
| 3 | `caffeine_in_regular` | 없음 | 없음 |
| 4 | `filtrate_regular` | `filtration_regular` | `extract_regular` |
| 5 | `extract_regular` | `extraction_regular` | `coffee_regular_portion`, `mgo_reagent`, `ultrapure_water` |
| 6 | 5단계의 세 개체 | 없음 | 없음 |

`coffee_regular_portion`은 `derivesFrom`으로 시판품과 연결되지만, 이 속성은 경로에 포함되지 않으므로 시판품은 결과에 없다.

## 스케치 출력과의 비교

아홉 파일을 작성한 뒤 `m9-sketch.lean`의 `expectTable`로 비교하였다. 이 검사는 `<exe> query <번호>`와 같은 `M9.cli` 호출의 출력에서 머리글과 행 집합을 비교한다. 아홉 파일이 모두 처음 비교에서 일치하였으므로 어느 쪽도 수정하지 않았다.

비교가 오류를 검출하는지는 스케치 사본과 표본 사본을 변경하여 확인하였다. `ac12_plant_4.csv`의 마지막 행을 삭제한 경우, `ac12_caffeine_1.csv`의 5.34를 5.340으로 수정한 경우, 데이터 파일에서 `line_3 partOf site_1`을 제거한 경우에 모두 컴파일 오류가 발생하였다.

## 파일로부터의 확인

스케치는 다음 결과도 고정한다. 아래 값은 위와 같은 방법으로 데이터 파일로부터 유도하였다.

- `plant/line3.trig`, `plant/line3.jsonld`, `plant/equipment.csv`와 기존 CSV 네 개를 가져온 레코드는 `PlantM9.records`와 일치하며 진단이 없다.
- `plant query 4 plant/line3.trig`와 `plant query equipment-units plant/equipment.csv`는 `ac12_plant_4.csv`와 같은 행을 출력한다. `plant query 1 plant/line3.jsonld`는 `ac12_plant_1.csv`와 같은 행을 출력한다.
- `caffeine query datum-values examples/caffeine/caffeine-invalid.ttl`은 세 행을 출력한다. `d_conc_x`의 측정값은 범위에 맞지 않는 문자열 "2.3"(misfit)이므로 따옴표로 감싼 `"2.3"`으로 기록된다. `d_massfrac_y`의 2 %는 범위의 단위 목록에 포함되므로 수량 `2 http://purl.obolibrary.org/obo/UO_0000187`로 기록된다.
