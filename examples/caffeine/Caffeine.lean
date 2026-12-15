import Leanonia

namespace Caffeine
open Leanonia

def obo (s : String) : IRI := ⟨"http://purl.obolibrary.org/obo/" ++ s⟩
def cfo (s : String) : IRI := ⟨"https://example.org/caffeine-ontology#" ++ s⟩
def afr (s : String) : IRI := ⟨"http://purl.allotrope.org/ontologies/result#" ++ s⟩
def rdfs (s : String) : IRI := ⟨"http://www.w3.org/2000/01/rdf-schema#" ++ s⟩
def ex (s : String) : IRI := ⟨"https://example.org/caffeine-kg/" ++ s⟩
def ex2 (s : String) : IRI := ⟨"https://example.org/caffeine-kg-test/" ++ s⟩

def mgPerL : IRI := obo "UO_0000273"
def percent : IRI := obo "UO_0000187"
def gram : IRI := obo "UO_0000021"
def milliliter : IRI := obo "UO_0000098"
def mgPerG : IRI := cfo "milligram_per_gram"

def ko (s : String) : Text := { value := s, lang := some "ko" }

inductive Class where
  | analyteAssay | analyticalChromatography | hplcRun | repeatabilityRun | caffeineAssay
  | datum | concentration | massFraction | detectionLimit | quantificationLimit
  | precision | accuracy | relativeStandardDeviation
  | caffeine | analyteRole | sample | coffee | decafCoffee | methodParameter
  | performanceEvaluation | column | protocol | extraction | filtration
  | dilution | dataTransformation | magnesiumOxide | water
  deriving DecidableEq, Repr

inductive Property where
  | label | hasInput | hasOutput | realizes | inheresIn | partOf | hasPart | derivesFrom
  | isAbout | measurementValue | numericValue | usesColumn | followsProtocol
  | hasParameter | purpose | analyte
  deriving DecidableEq, Repr

abbrev schema : Schema where
  name := "default"
  shapeNamespace := "https://example.org/caffeine-ontology/shapes#"
  Class := Class
  Property := Property
  classes := [
    .analyteAssay, .analyticalChromatography, .hplcRun, .repeatabilityRun, .caffeineAssay,
    .datum, .concentration, .massFraction, .detectionLimit, .quantificationLimit,
    .precision, .accuracy, .relativeStandardDeviation,
    .caffeine, .analyteRole, .sample, .coffee, .decafCoffee, .methodParameter,
    .performanceEvaluation, .column, .protocol, .extraction, .filtration,
    .dilution, .dataTransformation, .magnesiumOxide, .water]
  properties := [.label, .hasInput, .hasOutput, .realizes, .inheresIn, .partOf, .hasPart,
    .derivesFrom, .isAbout, .measurementValue, .numericValue, .usesColumn, .followsProtocol,
    .hasParameter, .purpose, .analyte]
  classIri
    | .analyteAssay => obo "OBI_0000443"
    | .analyticalChromatography => obo "OBI_0001630"
    | .hplcRun => obo "OBI_0002116"
    | .repeatabilityRun => cfo "RepeatabilityRun"
    | .caffeineAssay => cfo "CaffeineAssay"
    | .datum => obo "IAO_0000032"
    | .concentration => cfo "CaffeineConcentration"
    | .massFraction => cfo "CaffeineMassFraction"
    | .detectionLimit => cfo "DetectionLimit"
    | .quantificationLimit => cfo "QuantificationLimit"
    | .precision => cfo "ConcentrationPrecision"
    | .accuracy => cfo "ConcentrationAccuracy"
    | .relativeStandardDeviation => afr "AFR_0002443"
    | .caffeine => obo "CHEBI_27732"
    | .analyteRole => obo "OBI_0000275"
    | .sample => obo "OBI_0000747"
    | .coffee => obo "FOODON_03543416"
    | .decafCoffee => obo "FOODON_03543417"
    | .methodParameter => cfo "MethodParameter"
    | .performanceEvaluation => cfo "MethodPerformanceEvaluation"
    | .column => obo "OBI_0000603"
    | .protocol => obo "OBI_0000272"
    | .extraction => obo "OBI_0302884"
    | .filtration => obo "OBI_0302885"
    | .dilution => cfo "Dilution"
    | .dataTransformation => obo "OBI_0200000"
    | .magnesiumOxide => obo "CHEBI_31794"
    | .water => obo "CHEBI_15377"
  propertyIri
    | .label => rdfs "label"
    | .hasInput => obo "OBI_0000293"
    | .hasOutput => obo "OBI_0000299"
    | .realizes => obo "BFO_0000055"
    | .inheresIn => obo "RO_0000052"
    | .partOf => obo "BFO_0000050"
    | .hasPart => obo "BFO_0000051"
    | .derivesFrom => obo "RO_0001000"
    | .isAbout => obo "IAO_0000136"
    | .measurementValue => obo "IAO_0000004"
    | .numericValue => obo "OBI_0001937"
    | .usesColumn => cfo "usesColumn"
    | .followsProtocol => cfo "followsProtocol"
    | .hasParameter => cfo "hasParameter"
    | .purpose => cfo "purpose"
    | .analyte => cfo "analyte"
  parents
    | .analyticalChromatography => [.analyteAssay]
    | .hplcRun => [.analyticalChromatography]
    | .repeatabilityRun => [.hplcRun]
    | .concentration | .massFraction | .detectionLimit | .quantificationLimit
    | .accuracy => [.datum]
    | .precision => [.datum, .relativeStandardDeviation]
    | _ => []
  range
    | .label => .text
    | .purpose | .analyte => .string
    | .realizes => .entity .analyteRole
    | .measurementValue => .quantity [mgPerL, obo "UO_0000031", percent, obo "UO_0000186",
        obo "UO_0000101", obo "UO_0000027", obo "UO_0000018", obo "UO_0000106", mgPerG,
        cfo "milliliter_per_minute"]
    | .numericValue => .quantity [gram, milliliter]
    | .usesColumn => .entity .column
    | .followsProtocol => .entity .protocol
    | .hasParameter => .entity .methodParameter
    | _ => .anyEntity
  rules := [
    { name := "datum-value-required", target := .classes [.datum],
      path := .prop .measurementValue, test := .minCount 1 },
    { name := "datum-single-value", target := .classes [.datum], path := .prop .measurementValue,
      test := .maxCount 1 },
    { name := "datum-about-required", target := .classes [.datum], path := .prop .isAbout,
      test := .minCount 1 },
    { name := "concentration-nonnegative", target := .classes [.concentration],
      path := .prop .measurementValue, test := .each (.atLeast (.decimal 0)) },
    { name := "concentration-unit", target := .classes [.concentration],
      path := .prop .measurementValue, test := .each (.unitIn [mgPerL]) },
    { name := "concentration-provenance", target := .classes [.concentration],
      path := .seq (.inv .hasOutput) (.prop .hasInput), test := .minCount 1 },
    { name := "fraction-nonnegative", target := .classes [.massFraction],
      path := .prop .measurementValue, test := .each (.atLeast (.decimal 0)) },
    { name := "fraction-unit", target := .classes [.massFraction],
      path := .prop .measurementValue, test := .each (.unitIn [mgPerG]) },
    { name := "fraction-about-coffee", target := .classes [.massFraction], path := .prop .isAbout,
      test := .minCountOf 1 (.or (.isA .coffee) (.isA .decafCoffee)) },
    { name := "decaf-limit", target := .classes [.massFraction], path := .prop .measurementValue,
      test := .each (.lessThan (.quantity ⟨1, mgPerG⟩)),
      when := .some (.prop .isAbout) (.isA .decafCoffee) },
    { name := "parameter-value-required", target := .classes [.methodParameter],
      path := .prop .numericValue, test := .minCount 1 },
    { name := "parameter-single-value", target := .classes [.methodParameter],
      path := .prop .numericValue, test := .maxCount 1 } ]
  defs := [
    { cls := .caffeineAssay,
      expr := .and (.and (.cls .analyteAssay) (.some (.prop .hasInput) (.cls .caffeine)))
        (.some (.prop .realizes)
          (.and (.cls .analyteRole) (.some (.prop .inheresIn) (.cls .caffeine)))) } ]

abbrev ontology : Ontology := .single "caffeine" schema

def analyses : List (Entry schema) := [
  node (ex "assay_regular") [.hplcRun]
    [has .label (ko "HPLC 분석 (일반 커피)"), has .purpose "시료 분석", has .analyte "caffeine",
     has .hasInput (ex "injection_solution_regular"), has .hasInput (ex "caffeine_in_regular"),
     has .realizes (ex "analyte_role_regular"), has .hasOutput (ex "d_conc_regular")],
  node (ex "assay_decaf") [.hplcRun]
    [has .label (ko "HPLC 분석 (디카페인 커피)"), has .purpose "시료 분석", has .analyte "caffeine",
     has .hasInput (ex "injection_solution_decaf"), has .hasInput (ex "caffeine_in_decaf"),
     has .realizes (ex "analyte_role_decaf"), has .hasOutput (ex "d_conc_decaf")],
  node (ex "fast_run_col3_a") [.hplcRun]
    [has .label (ko "짧은 컬럼 분석, 0.43 mL/min (컬럼 3)"), has .purpose "짧은 컬럼 분석",
     has .analyte "caffeine"],
  node (ex "caffeine_in_regular") [.caffeine]
    [has .label (ko "주입 용액의 카페인 (일반 커피)"),
     has .partOf (ex "injection_solution_regular")],
  node (ex "caffeine_in_decaf") [.caffeine]
    [has .label (ko "주입 용액의 카페인 (디카페인 커피)"),
     has .partOf (ex "injection_solution_decaf")],
  node (ex "analyte_role_regular") [.analyteRole]
    [has .label (ko "분석물 역할 (일반 커피의 카페인)"), has .inheresIn (ex "caffeine_in_regular")],
  node (ex "analyte_role_decaf") [.analyteRole]
    [has .label (ko "분석물 역할 (디카페인 커피의 카페인)"),
     has .inheresIn (ex "caffeine_in_decaf")],
  node (ex "injection_solution_regular") [.sample]
    [has .label (ko "주입 용액 (일반 커피, 1:10 희석)")],
  node (ex "injection_solution_decaf") [.sample]
    [has .label (ko "주입 용액 (디카페인 커피, 희석하지 않은 여과액)")],
  node (ex "d_conc_regular") [.concentration]
    [has .label (ko "카페인 농도 (일반 커피, 주입 용액)"), has .measurementValue ⟨5.34, mgPerL⟩,
     has .isAbout (ex "injection_solution_regular")],
  node (ex "d_conc_decaf") [.concentration]
    [has .label (ko "카페인 농도 (디카페인 커피, 주입 용액)"), has .measurementValue ⟨2.3, mgPerL⟩,
     has .isAbout (ex "injection_solution_decaf")],
  node (ex "calc_regular") [.dataTransformation]
    [has .label (ko "함량 계산 (일반 커피)"), has .hasInput (ex "d_conc_regular"),
     has .hasOutput (ex "d_massfrac_regular")],
  node (ex "d_massfrac_regular") [.massFraction]
    [has .label (ko "카페인 함량 (일반 커피)"), has .measurementValue ⟨21.36, mgPerG⟩,
     has .isAbout (ex "coffee_regular_portion")],
  node (ex "d_massfrac_decaf") [.massFraction]
    [has .label (ko "카페인 함량 (디카페인 커피)"), has .measurementValue ⟨0.92, mgPerG⟩,
     has .isAbout (ex "coffee_decaf_portion")],
  node (ex "coffee_regular_portion") [.coffee, .sample]
    [has .label (ko "일반 커피 시료 0.5 g"), has .derivesFrom (ex "coffee_regular_product")],
  node (ex "coffee_decaf_portion") [.decafCoffee, .sample]
    [has .label (ko "디카페인 커피 시료 0.5 g"), has .derivesFrom (ex "coffee_decaf_product")],
  node (ex "coffee_regular_product") [.coffee] [has .label (ko "일반 인스턴트 커피 (시판품)")],
  node (ex "coffee_decaf_product") [.decafCoffee]
    [has .label (ko "디카페인 인스턴트 커피 (시판품)")] ]

def preparation : List (Entry schema) := [
  node (ex "extraction_regular") [.extraction]
    [has .label (ko "추출 (일반 커피)"), has .hasInput (ex "coffee_regular_portion"),
     has .hasInput (ex "mgo_reagent"), has .hasInput (ex "ultrapure_water"),
     has .hasOutput (ex "extract_regular"), has .followsProtocol (ex "sample_prep_protocol")],
  node (ex "extract_regular") [.sample] [has .label (ko "추출액 (일반 커피)")],
  node (ex "filtration_regular") [.filtration]
    [has .label (ko "여과 (일반 커피)"), has .hasInput (ex "extract_regular"),
     has .hasOutput (ex "filtrate_regular"), has .followsProtocol (ex "sample_prep_protocol")],
  node (ex "filtrate_regular") [.sample] [has .label (ko "여과액 (일반 커피)")],
  node (ex "dilution_regular") [.dilution]
    [has .label (ko "1:10 희석 (일반 커피)"), has .hasInput (ex "filtrate_regular"),
     has .hasOutput (ex "injection_solution_regular")],
  node (ex "mgo_reagent") [.magnesiumOxide] [has .label (ko "산화마그네슘 (MgO)")],
  node (ex "ultrapure_water") [.water] [has .label (ko "초순수")],
  node (ex "sample_prep_protocol") [.protocol]
    [has .label (ko "커피 시료 전처리 절차"), has .hasParameter (ex "p_coffee_mass"),
     has .hasParameter (ex "p_water_volume")],
  node (ex "p_coffee_mass") [.methodParameter]
    [has .label (ko "인스턴트 커피 질량"), has .numericValue ⟨0.5, gram⟩],
  node (ex "p_water_volume") [.methodParameter]
    [has .label (ko "물 부피"), has .numericValue ⟨200, milliliter⟩] ]

def validation : List (Entry schema) := [
  node (ex "validation_col1") [.performanceEvaluation]
    [has .label (ko "방법 성능 평가 (컬럼 1)"), has .usesColumn (ex "column_1"),
     has .hasPart (ex "acc_col1"), has .hasOutput (ex "d_lod_col1"),
     has .hasOutput (ex "d_loq_col1")],
  node (ex "validation_col2") [.performanceEvaluation]
    [has .label (ko "방법 성능 평가 (컬럼 2)"), has .usesColumn (ex "column_2"),
     has .hasPart (ex "acc_col2"), has .hasOutput (ex "d_lod_col2"),
     has .hasOutput (ex "d_loq_col2")],
  node (ex "column_1") [.column]
    [has .label (ko "컬럼 1: ZORBAX Eclipse Plus C18, 4.6 × 150 mm, 5 µm")],
  node (ex "column_2") [.column]
    [has .label (ko "컬럼 2: Poroshell 120 EC-C18, 3.0 × 150 mm, 2.7 µm")],
  node (ex "acc_col1") [.repeatabilityRun]
    [has .label (ko "12 mg/L 정밀도·정확도 평가 (컬럼 1)"), has .purpose "정밀도·정확도 평가",
     has .analyte "caffeine", has .hasOutput (ex "d_precision_col1"),
     has .hasOutput (ex "d_accuracy_col1")],
  node (ex "acc_col2") [.repeatabilityRun]
    [has .label (ko "12 mg/L 정밀도·정확도 평가 (컬럼 2)"), has .purpose "정밀도·정확도 평가",
     has .analyte "caffeine", has .hasOutput (ex "d_precision_col2"),
     has .hasOutput (ex "d_accuracy_col2")],
  node (ex "d_lod_col1") [.detectionLimit]
    [has .label (ko "검출 한계 (컬럼 1)"), has .measurementValue ⟨0.034, mgPerL⟩,
     has .isAbout (ex "validation_col1")],
  node (ex "d_loq_col1") [.quantificationLimit]
    [has .label (ko "정량 한계 (컬럼 1)"), has .measurementValue ⟨0.113, mgPerL⟩,
     has .isAbout (ex "validation_col1")],
  node (ex "d_lod_col2") [.detectionLimit]
    [has .label (ko "검출 한계 (컬럼 2)"), has .measurementValue ⟨0.015, mgPerL⟩,
     has .isAbout (ex "validation_col2")],
  node (ex "d_loq_col2") [.quantificationLimit]
    [has .label (ko "정량 한계 (컬럼 2)"), has .measurementValue ⟨0.051, mgPerL⟩,
     has .isAbout (ex "validation_col2")],
  node (ex "d_precision_col1") [.precision]
    [has .label (ko "농도 정밀도, 12 mg/L (컬럼 1)"), has .measurementValue ⟨0.14, percent⟩,
     has .isAbout (ex "acc_col1")],
  node (ex "d_accuracy_col1") [.accuracy]
    [has .label (ko "농도 정확도, 12 mg/L (컬럼 1)"), has .measurementValue ⟨101.03, percent⟩,
     has .isAbout (ex "acc_col1")],
  node (ex "d_precision_col2") [.precision]
    [has .label (ko "농도 정밀도, 12 mg/L (컬럼 2)"), has .measurementValue ⟨0.17, percent⟩,
     has .isAbout (ex "acc_col2")],
  node (ex "d_accuracy_col2") [.accuracy]
    [has .label (ko "농도 정확도, 12 mg/L (컬럼 2)"), has .measurementValue ⟨100.26, percent⟩,
     has .isAbout (ex "acc_col2")] ]

def records : Records ontology where
  base := analyses ++ preparation ++ validation

def invalidRecords : Records ontology where
  base := [
    node (ex2 "assay_x") [.hplcRun]
      [has .label (ko "HPLC 분석 (입력 시료 누락)"), has .hasOutput (ex2 "d_conc_x")],
    node (ex2 "d_conc_x") [.concentration]
      [has .label (ko "카페인 농도 (수치가 문자열, 단위 누락)"),
       .raw .measurementValue (.filled (.lit (.string "2.3"))), has .isAbout (ex2 "solution_x")],
    node (ex2 "solution_x") [.sample] [has .label (ko "주입 용액 x")],
    node (ex2 "decaf_portion_x") [.decafCoffee, .sample] [has .label (ko "디카페인 커피 시료 x")],
    node (ex2 "d_massfrac_x") [.massFraction]
      [has .label (ko "카페인 함량 (디카페인 기준 초과)"), has .measurementValue ⟨2.1, mgPerG⟩,
       has .isAbout (ex2 "decaf_portion_x")],
    node (ex2 "d_massfrac_y") [.massFraction]
      [has .label (ko "카페인 함량 (단위와 대상 오류)"), has .measurementValue ⟨2, percent⟩,
       has .isAbout (ex2 "solution_x")] ]

def datumValues : Query ontology where
  name := "datum-values"
  context := .base
  select := ["datum", "label", "value"]
  pattern := [
    .isA (.var "datum") .datum,
    .fact (.var "datum") .measurementValue (.var "value"),
    .fact (.var "datum") .label (.var "label") ]

def regularLineage : Query ontology where
  name := "regular-lineage"
  context := .base
  select := ["input", "label"]
  pattern := [
    .path (.node (ex "d_massfrac_regular")) (.plus (.seq (.inv .hasOutput) (.prop .hasInput)))
      (.var "input"),
    .fact (.var "input") .label (.var "label") ]

def app : App ontology := { data := records, queries := [datumValues, regularLineage] }

def dataset : Dataset ontology := records.build

def invalidDataset : Dataset ontology := invalidRecords.build

def subjects (r : Records ontology) : List IRI :=
  r.base.filterMap fun
    | .node subject _ _ => some subject
    | .accepts _ _ => none

def viewCells (d : Dataset ontology) (subject : IRI) (p : Property) :
    Option (List (Slot IRI (Value IRI))) :=
  (d.find? subject).map fun e =>
    (d.view.base.cells e p).map fun cell => cell.map d.iri (fun value => value.map d.iri)

def storedMisfits (d : Dataset ontology) : List (IRI × Property × Value IRI) :=
  d.graphs.base.misfits.map fun m => (d.iri m.subject, m.prop, m.value.map d.iri)

#guard ontology.problems == []
#guard ontology.vocabulary.length == 44
#guard schema.supers .repeatabilityRun ==
  [.repeatabilityRun, .hplcRun, .analyticalChromatography, .analyteAssay]
#guard (schema.derivedRules.map Rule.name).take 3 ==
  ["consistent(label)", "range(label)", "consistent(OBI_0000293)"]
#guard (schema.derivedRules.map Rule.name).filter
    (fun n => n.startsWith "slot(" || n.startsWith "unit(") ==
  ["unit(IAO_0000004)", "unit(OBI_0001937)"]

#guard (subjects records).length == 42 && (subjects records).eraseDups.length == 42
#guard (subjects invalidRecords).length == 6 && (subjects invalidRecords).eraseDups.length == 6
#guard records.iris.all (subjects records).contains
#guard invalidRecords.iris.all (subjects invalidRecords).contains

#guard viewCells dataset (ex "d_conc_regular") .measurementValue ==
  some [.filled (.lit (.quantity ⟨5.34, mgPerL⟩))]
#guard viewCells dataset (ex "d_massfrac_decaf") .measurementValue ==
    some [.filled (.lit (.quantity ⟨0.92, mgPerG⟩))] &&
  viewCells dataset (ex "d_massfrac_decaf") .isAbout ==
    some [.filled (.node (ex "coffee_decaf_portion"))]
#guard viewCells dataset (ex "assay_regular") .label ==
  some [.filled (.lit (.langString "HPLC 분석 (일반 커피)" "ko"))]

#guard (ClassifyReport.of dataset (classify dataset)).members.map
    (fun m => (m.className, m.entity, m.basis)) ==
  [("CaffeineAssay", ex "assay_decaf", "definition(CaffeineAssay)"),
   ("CaffeineAssay", ex "assay_regular", "definition(CaffeineAssay)")]

#guard storedMisfits invalidDataset ==
  [(ex2 "d_conc_x", .measurementValue, .lit (.string "2.3"))]
#guard viewCells invalidDataset (ex2 "d_conc_x") .measurementValue ==
  some [.filled (.lit (.string "2.3"))]
#guard match invalidDataset.find? (ex2 "d_conc_x") with
  | some e => (invalidDataset.view.base.values e .measurementValue).isEmpty
  | none => false

end Caffeine
