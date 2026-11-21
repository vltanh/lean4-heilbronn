module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((93/250),(440339/500000)), ((88717/200000),(907/1000)), ((75939/500000),(440339/500000)), ((545333/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((75939/500000),(40127/62500)), ((127601/1000000),(141839/200000)), ((303413/1000000),(907/1000)), ((13019/100000),(767603/1000000)), ((112577/200000),(1)), ((127601/1000000),(289019/500000))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(105378767/125000000)⟩, ⟨areaIndex (2,4,9),false,(188809720159/250000000000)⟩, ⟨areaIndex (2,3,9),false,(122365643/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(233978313841/250000000000)⟩, ⟨areaIndex (1,4,9),false,(424061/500000)⟩,
   ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩, ⟨areaIndex (1,3,4),false,(424061/500000)⟩, ⟨areaIndex (1,2,9),false,(263296309/625000000)⟩,
   ⟨areaIndex (0,5,9),false,(153083/250000)⟩, ⟨areaIndex (0,3,9),false,(779399/1000000)⟩, ⟨areaIndex (0,3,4),false,(301919718937/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(67408415137/125000000000)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(75939/500000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (105378767/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (188809720159/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (122365643/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (233978313841/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424061/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492937673/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (424061/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (263296309/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (153083/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (301919718937/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (67408415137/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (75939/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (1,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 9 2 4 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 0 2 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 2 5 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 4 0 3 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 4 0 5 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 3 5 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 8 1 2 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 3 8 1 4 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 8 1 5 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 1 3 4 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 0 1 3 4

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 8 9 1 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 8 9 1 3 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,3,4)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,1,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,5,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (4,7,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms45 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((1),[(3,7,9),(5,7,9)]), ((-1023/1000),[(3,7,9)]), ((1023/1000),[(3,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,1,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,3,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,4,5) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 9 1 2 5 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 9 1 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 0 9 1 3 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 9 2 3 7 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 0 9 3 5 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 1 3 4 5 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 4 0 3 7 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 5 1 3 7 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 7 0 1 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 9 1 3 4 5

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 3 8 1 2 4 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 8 0 1 5 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,1,7,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,2,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,4,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,3,7,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,4,8,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (3,7,8,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (5,7,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def terms80 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms81 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation82 : Relation := .fan (1,2,4) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (2,4,9) 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 0 9 2 5 7 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 8 9 0 3 4 5

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 8 9 2 3 4 5

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 8 9 2 3 5 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,1,7,8)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (2,4,8,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (2,5,7,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (3,4,7,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def terms93 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation94 : Relation := .fan (1,5,9) 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .fan (2,3,5) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (2,3,5,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (2,3,7,9)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (3,5,7,9)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .fan (1,3,5) 7

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 0 9 2 3 5 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 3 8 1 2 4 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 8 9 1 3 5 7

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (3,5,8,9)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 0 9 1 3 5 7

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 0 9 3 4 7 8

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 4 7 0 1 5 9

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .affine (0,3,8,9)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (3,4,8,9)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .plucker ⟨8,1,3,7,9⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 0 9 2 3 4 5

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .six 0 9 3 4 5 7

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .six 3 8 1 2 7 9

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .six 8 9 3 4 5 7

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .affine (1,3,7,9)

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .affine (1,4,7,9)

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .affine (2,3,8,9)

def clause131 : Clause := [(relation131.index facts true).getD []]

def terms132 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause132 : Clause := [(terms132.index facts).getD []]

theorem clause132_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause132).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms132 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms132,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   clause80_holds S hs,
   clause81_holds S hs,
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   clause93_holds S hs,
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   clause132_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 24],⟨areaIndex (4,7,8),false,(15517/62500)⟩⟩, .regular ⟨.polynomial 1,[1, 17],⟨areaIndex (2,7,8),false,(243181/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 49, 45],⟨areaIndex (3,4,7),false,(238061/500000)⟩⟩, .regular ⟨.polynomial 3,[8, 46, 24],⟨areaIndex (1,7,9),false,(238061/500000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 48, 67, 53, 10],⟨areaIndex (0,1,4),true,(8619/50000)⟩⟩, .regular ⟨.polynomial 5,[69, 48, 0, 52, 12],⟨areaIndex (0,1,7),true,(66403/500000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 51, 56, 55, 11],⟨areaIndex (1,2,3),true,(106693/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 50, 54, 51, 14],⟨areaIndex (1,5,7),true,(63031/500000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 49, 53, 51, 15],⟨areaIndex (1,7,9),true,(238497/1000000)⟩⟩, .regular ⟨.polynomial 9,[74, 38, 70, 59, 21],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 45, 69, 3, 24],⟨areaIndex (1,3,9),true,(104871/1000000)⟩⟩, .regular ⟨.polynomial 11,[75, 38, 71, 60, 17],⟨areaIndex (0,3,4),true,(130933/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(130933/1000000)⟩, ⟨areaIndex (1,3,9),true,(104871/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (1,7,9),true,(238497/1000000)⟩, ⟨areaIndex (1,5,7),true,(63031/500000)⟩, ⟨areaIndex (1,2,3),true,(106693/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(66403/500000)⟩, ⟨areaIndex (0,1,4),true,(8619/50000)⟩, ⟨areaIndex (1,7,9),false,(238061/500000)⟩,
   ⟨areaIndex (3,4,7),false,(238061/500000)⟩, ⟨areaIndex (2,7,8),false,(243181/1000000)⟩, ⟨areaIndex (4,7,8),false,(15517/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[17, 9, 55, 38, 61],⟨areaIndex (4,7,9),false,(142349/250000)⟩⟩, .regular ⟨.polynomial 13,[76, 42, 68, 3, 17],⟨areaIndex (0,2,5),true,(251/2500)⟩⟩,
   .regular ⟨.polynomial 14,[48, 39, 43, 41, 17],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 48, 58, 52, 12],⟨areaIndex (1,2,7),true,(108993/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 35, 46, 40, 14],⟨areaIndex (3,5,8),true,(17783/125000)⟩⟩, .regular ⟨.polynomial 17,[58, 33, 8, 37, 4],⟨areaIndex (1,8,9),true,(30461/200000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 3, 47, 44, 19],⟨areaIndex (3,5,9),true,(97001/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 72, 50, 76, 52, 74, 31],⟨areaIndex (4,5,7),true,(56081/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 67, 51, 84, 76, 13, 26],⟨areaIndex (0,2,7),true,(12993/125000)⟩⟩, .regular ⟨.polynomial 21,[52, 10, 39, 14, 50, 68, 27],⟨areaIndex (2,7,9),true,(118243/500000)⟩⟩,
   .regular ⟨.polynomial 22,[45, 17, 75, 71, 81, 65, 27],⟨areaIndex (0,3,7),true,(163399/1000000)⟩⟩, .regular ⟨.polynomial 23,[40, 18, 75, 67, 78, 65, 28],⟨areaIndex (0,5,8),true,(15917/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(15917/125000)⟩, ⟨areaIndex (0,3,7),true,(163399/1000000)⟩, ⟨areaIndex (2,7,9),true,(118243/500000)⟩,
   ⟨areaIndex (0,2,7),true,(12993/125000)⟩, ⟨areaIndex (4,5,7),true,(56081/500000)⟩, ⟨areaIndex (3,5,9),true,(97001/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(30461/200000)⟩, ⟨areaIndex (3,5,8),true,(17783/125000)⟩, ⟨areaIndex (1,2,7),true,(108993/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(93731/1000000)⟩, ⟨areaIndex (0,2,5),true,(251/2500)⟩, ⟨areaIndex (4,7,9),false,(142349/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[42, 73, 47, 68, 5, 67, 29],⟨areaIndex (3,5,7),true,(144449/500000)⟩⟩, .regular ⟨.polynomial 25,[15, 47, 54, 71, 75, 8, 29],⟨areaIndex (2,3,8),true,(93577/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[69, 48, 47, 72, 67, 50, 22],⟨areaIndex (3,4,8),true,(208219/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 49, 45, 73, 67, 51, 23],⟨areaIndex (3,5,8),true,(214677/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[77, 46, 71, 9, 75, 13, 32],⟨areaIndex (3,4,7),true,(48893/200000)⟩⟩, .regular ⟨.polynomial 29,[78, 83, 17, 68, 24, 53, 44],⟨areaIndex (4,7,8),true,(5267/50000)⟩⟩,
   .regular ⟨.polynomial 30,[79, 47, 57, 12, 74, 52, 36],⟨areaIndex (4,8,9),true,(94161/1000000)⟩⟩, .regular ⟨.polynomial 31,[80, 47, 74, 53, 78, 0, 28],⟨areaIndex (1,8,9),true,(2089/10000)⟩⟩,
   .regular ⟨.polynomial 32,[47, 43, 81],⟨areaIndex (0,1,4),false,(395159/500000)⟩⟩, .regular ⟨.polynomial 33,[48, 27, 80],⟨areaIndex (0,3,7),false,(468673/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 86, 51],⟨areaIndex (0,5,9),true,(39167/125000)⟩⟩, .regular ⟨.polynomial 35,[19, 78, 68],⟨areaIndex (1,2,4),true,(294993/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(294993/1000000)⟩, ⟨areaIndex (0,5,9),true,(39167/125000)⟩, ⟨areaIndex (0,3,7),false,(468673/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(395159/500000)⟩, ⟨areaIndex (1,8,9),true,(2089/10000)⟩, ⟨areaIndex (4,8,9),true,(94161/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5267/50000)⟩, ⟨areaIndex (3,4,7),true,(48893/200000)⟩, ⟨areaIndex (3,5,8),true,(214677/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(208219/1000000)⟩, ⟨areaIndex (2,3,8),true,(93577/1000000)⟩, ⟨areaIndex (3,5,7),true,(144449/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[43, 79, 7],⟨areaIndex (1,3,7),false,(510657/1000000)⟩⟩, .regular ⟨.polynomial 37,[80, 76, 7],⟨areaIndex (1,4,8),true,(14567/50000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 77, 57],⟨areaIndex (1,5,8),true,(156031/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 71, 12],⟨areaIndex (2,3,4),true,(98699/250000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 68, 64],⟨areaIndex (2,3,7),true,(279577/1000000)⟩⟩, .regular ⟨.polynomial 41,[74, 72, 21],⟨areaIndex (2,4,5),true,(149081/500000)⟩⟩,
   .regular ⟨.polynomial 42,[73, 42, 20],⟨areaIndex (5,7,9),false,(102709/200000)⟩⟩, .regular ⟨.polynomial 43,[13, 12, 59],⟨areaIndex (4,7,9),true,(292501/1000000)⟩⟩,
   .support 44 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [15, 10] ⟨areaIndex (0,3,4),true,(66233/500000)⟩, .support 45 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [68, 8] ⟨areaIndex (1,3,9),true,(139729/1000000)⟩,
   .support 46 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [69, 3] ⟨areaIndex (3,5,9),true,(69471/500000)⟩, .regular ⟨.polynomial 47,[40],⟨areaIndex (1,2,5),true,(106693/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(106693/1000000)⟩, ⟨areaIndex (3,5,9),true,(69471/500000)⟩, ⟨areaIndex (1,3,9),true,(139729/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(66233/500000)⟩, ⟨areaIndex (4,7,9),true,(292501/1000000)⟩, ⟨areaIndex (5,7,9),false,(102709/200000)⟩,
   ⟨areaIndex (2,4,5),true,(149081/500000)⟩, ⟨areaIndex (2,3,7),true,(279577/1000000)⟩, ⟨areaIndex (2,3,4),true,(98699/250000)⟩,
   ⟨areaIndex (1,5,8),true,(156031/500000)⟩, ⟨areaIndex (1,4,8),true,(14567/50000)⟩, ⟨areaIndex (1,3,7),false,(510657/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 48,[87],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 49,[10],⟨areaIndex (2,4,5),false,(151301/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[65, 10, 28, 30, 109, 9, 78],⟨areaIndex (4,5,7),true,(130277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, true⟩,[61, 69, 104, 28, 65, 64],⟨areaIndex (0,2,8),false,(70637/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[60, 24, 96, 100, 7, 94],⟨areaIndex (1,7,9),true,(243621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,5,9, false⟩,[61, 25, 97, 101, 58, 7, 39],⟨areaIndex (5,7,9),false,(239669/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[61, 30, 47, 102, 105, 90, 84],⟨areaIndex (2,7,9),true,(263081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[19, 80, 95, 102, 120, 33],⟨areaIndex (0,3,8),true,(39037/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[62, 13, 3, 100, 64, 11],⟨areaIndex (1,3,7),false,(4473/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[63, 14, 4, 101, 63],⟨areaIndex (1,7,9),false,(462621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[64, 28, 27, 21, 122, 117, 24],⟨areaIndex (0,5,8),true,(10543/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(10543/62500)⟩, ⟨areaIndex (1,7,9),false,(462621/1000000)⟩, ⟨areaIndex (1,3,7),false,(4473/10000)⟩,
   ⟨areaIndex (0,3,8),true,(39037/250000)⟩, ⟨areaIndex (2,7,9),true,(263081/1000000)⟩, ⟨areaIndex (5,7,9),false,(239669/500000)⟩,
   ⟨areaIndex (1,7,9),true,(243621/1000000)⟩, ⟨areaIndex (0,2,8),false,(70637/125000)⟩, ⟨areaIndex (4,5,7),true,(130277/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(151301/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[64, 78, 6, 52, 109, 87, 86],⟨areaIndex (3,4,7),true,(1701/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,1,4, false⟩,[65, 78, 29, 22, 105, 66],⟨areaIndex (1,4,8),false,(270321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 37, 93, 21, 127, 126, 125],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[14, 38, 94, 22, 14],⟨areaIndex (2,3,7),false,(262551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 88, 92, 38, 22, 91, 12],⟨areaIndex (4,5,8),true,(67989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[65, 83, 9, 96, 16, 100],⟨areaIndex (2,3,7),false,(496513/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[90, 36],⟨areaIndex (1,3,4),true,(70519/100000)⟩⟩, .regular ⟨.polynomial 50,[4, 120, 13],⟨areaIndex (0,1,9),true,(98249/200000)⟩⟩,
   .regular ⟨.polynomial 51,[47, 121, 12],⟨areaIndex (0,2,9),true,(18401/40000)⟩⟩, .regular ⟨.polynomial 52,[12, 121, 91],⟨areaIndex (0,3,9),true,(85537/250000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 122, 87],⟨areaIndex (0,5,9),true,(5542/15625)⟩⟩, .regular ⟨.polynomial 54,[104, 102, 19],⟨areaIndex (2,4,5),true,(316277/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316277/1000000)⟩, ⟨areaIndex (0,5,9),true,(5542/15625)⟩, ⟨areaIndex (0,3,9),true,(85537/250000)⟩,
   ⟨areaIndex (0,2,9),true,(18401/40000)⟩, ⟨areaIndex (0,1,9),true,(98249/200000)⟩, ⟨areaIndex (1,3,4),true,(70519/100000)⟩,
   ⟨areaIndex (2,3,7),false,(496513/1000000)⟩, ⟨areaIndex (4,5,8),true,(67989/500000)⟩, ⟨areaIndex (2,3,7),false,(262551/500000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (1,4,8),false,(270321/500000)⟩, ⟨areaIndex (3,4,7),true,(1701/6250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 55,[136, 130, 135, 27, 39],⟨areaIndex (0,3,5),true,(97253/1000000)⟩⟩, .regular ⟨.polynomial 4,[137, 117, 136, 6, 79],⟨areaIndex (0,1,4),true,(34687/200000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 28, 124, 7, 79],⟨areaIndex (1,2,3),true,(125927/1000000)⟩⟩, .regular ⟨.polynomial 56,[137, 121, 18, 0, 90],⟨areaIndex (2,3,8),true,(19127/200000)⟩⟩,
   .regular ⟨.polynomial 11,[140, 103, 3, 9, 82],⟨areaIndex (0,3,4),true,(135031/1000000)⟩⟩, .regular ⟨.polynomial 57,[141, 101, 54, 123, 19],⟨areaIndex (0,3,8),true,(35653/200000)⟩⟩,
   .regular ⟨.polynomial 13,[141, 107, 7, 30, 82],⟨areaIndex (0,2,5),true,(21879/200000)⟩⟩, .regular ⟨.polynomial 58,[0, 106, 137, 117, 28],⟨areaIndex (0,3,5),true,(24691/200000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 33, 109, 107, 31],⟨areaIndex (4,5,9),true,(119609/1000000)⟩⟩, .regular ⟨.polynomial 15,[128, 114, 124, 40, 78],⟨areaIndex (1,2,7),true,(21821/200000)⟩⟩,
   .regular ⟨.polynomial 59,[55, 98, 106, 51, 81],⟨areaIndex (3,8,9),true,(28317/250000)⟩⟩, .regular ⟨.polynomial 60,[35, 136, 114, 15, 1, 12, 95],⟨areaIndex (1,5,7),true,(8493/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(8493/62500)⟩, ⟨areaIndex (3,8,9),true,(28317/250000)⟩, ⟨areaIndex (1,2,7),true,(21821/200000)⟩,
   ⟨areaIndex (4,5,9),true,(119609/1000000)⟩, ⟨areaIndex (0,3,5),true,(24691/200000)⟩, ⟨areaIndex (0,2,5),true,(21879/200000)⟩,
   ⟨areaIndex (0,3,8),true,(35653/200000)⟩, ⟨areaIndex (0,3,4),true,(135031/1000000)⟩, ⟨areaIndex (2,3,8),true,(19127/200000)⟩,
   ⟨areaIndex (1,2,3),true,(125927/1000000)⟩, ⟨areaIndex (0,1,4),true,(34687/200000)⟩, ⟨areaIndex (0,3,5),true,(97253/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 61,[17, 13, 111, 16, 128, 14, 90],⟨areaIndex (0,4,9),true,(70551/200000)⟩⟩, .regular ⟨.polynomial 62,[132, 137, 109, 17, 131, 138, 95],⟨areaIndex (1,7,8),true,(25751/250000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 138, 110, 17, 10, 139, 96],⟨areaIndex (2,7,8),true,(49831/500000)⟩⟩, .regular ⟨.polynomial 19,[15, 140, 118, 2, 120, 16, 99],⟨areaIndex (4,5,7),true,(4287/31250)⟩⟩,
   .regular ⟨.polynomial 64,[63, 140, 112, 17, 60, 141, 98],⟨areaIndex (5,7,8),true,(10241/100000)⟩⟩, .regular ⟨.polynomial 65,[24, 43, 106, 22, 8, 135, 95],⟨areaIndex (4,8,9),true,(97077/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[114, 16, 144, 23, 12, 133, 28],⟨areaIndex (0,3,7),true,(181803/1000000)⟩⟩, .regular ⟨.polynomial 24,[109, 24, 114, 135, 44, 134, 96],⟨areaIndex (3,5,7),true,(148589/500000)⟩⟩,
   .regular ⟨.polynomial 67,[139, 121, 115, 44, 46, 123, 43],⟨areaIndex (1,7,9),true,(130313/500000)⟩⟩, .regular ⟨.polynomial 68,[156, 37, 22, 11, 25, 124, 97],⟨areaIndex (0,2,7),true,(7269/62500)⟩⟩,
   .regular ⟨.polynomial 69,[27, 123, 138, 129, 44, 102, 100],⟨areaIndex (2,4,9),true,(379983/1000000)⟩⟩, .regular ⟨.polynomial 70,[59, 12, 0, 141, 145, 68, 100],⟨areaIndex (2,3,8),true,(20779/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(20779/200000)⟩, ⟨areaIndex (2,4,9),true,(379983/1000000)⟩, ⟨areaIndex (0,2,7),true,(7269/62500)⟩,
   ⟨areaIndex (1,7,9),true,(130313/500000)⟩, ⟨areaIndex (3,5,7),true,(148589/500000)⟩, ⟨areaIndex (0,3,7),true,(181803/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(97077/1000000)⟩, ⟨areaIndex (5,7,8),true,(10241/100000)⟩, ⟨areaIndex (4,5,7),true,(4287/31250)⟩,
   ⟨areaIndex (2,7,8),true,(49831/500000)⟩, ⟨areaIndex (1,7,8),true,(25751/250000)⟩, ⟨areaIndex (0,4,9),true,(70551/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[139, 13, 52, 142, 137, 120, 37],⟨areaIndex (3,4,8),true,(55271/250000)⟩⟩, .regular ⟨.polynomial 71,[160, 7, 26, 59, 29, 32, 101],⟨areaIndex (0,4,8),true,(191429/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[31, 152, 21, 12, 24, 122, 113],⟨areaIndex (4,7,8),true,(108601/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 116, 126, 67, 143, 16, 105],⟨areaIndex (4,8,9),true,(103677/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 116, 143, 17, 147, 0, 97],⟨areaIndex (1,8,9),true,(11031/50000)⟩⟩, .regular ⟨.polynomial 72,[38, 154, 8],⟨areaIndex (0,1,9),true,(2033/4000)⟩⟩,
   .regular ⟨.polynomial 73,[8, 156, 15],⟨areaIndex (0,2,8),true,(154483/500000)⟩⟩, .regular ⟨.polynomial 74,[5, 155, 3],⟨areaIndex (0,4,9),true,(194053/500000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 147, 137],⟨areaIndex (1,2,4),true,(59021/200000)⟩⟩, .regular ⟨.polynomial 75,[151, 19, 129],⟨areaIndex (1,3,7),true,(72251/250000)⟩⟩,
   .regular ⟨.polynomial 37,[149, 20, 7],⟨areaIndex (1,4,8),true,(60921/200000)⟩⟩, .regular ⟨.polynomial 76,[112, 6, 7],⟨areaIndex (1,4,8),false,(20953/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(20953/40000)⟩, ⟨areaIndex (1,4,8),true,(60921/200000)⟩, ⟨areaIndex (1,3,7),true,(72251/250000)⟩,
   ⟨areaIndex (1,2,4),true,(59021/200000)⟩, ⟨areaIndex (0,4,9),true,(194053/500000)⟩, ⟨areaIndex (0,2,8),true,(154483/500000)⟩,
   ⟨areaIndex (0,1,9),true,(2033/4000)⟩, ⟨areaIndex (1,8,9),true,(11031/50000)⟩, ⟨areaIndex (4,8,9),true,(103677/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(108601/1000000)⟩, ⟨areaIndex (0,4,8),true,(191429/1000000)⟩, ⟨areaIndex (3,4,8),true,(55271/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[12, 140, 11],⟨areaIndex (2,3,4),true,(417979/1000000)⟩⟩, .regular ⟨.polynomial 77,[60, 111, 138],⟨areaIndex (3,5,9),false,(702463/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 23, 134],⟨areaIndex (2,3,7),true,(296557/1000000)⟩⟩, .regular ⟨.polynomial 41,[144, 142, 23],⟨areaIndex (2,4,5),true,(20199/62500)⟩⟩,
   .regular ⟨.polynomial 78,[136, 29, 128],⟨areaIndex (3,7,9),true,(74817/250000)⟩⟩, .regular ⟨.polynomial 43,[14, 13, 129],⟨areaIndex (4,7,9),true,(152639/500000)⟩⟩,
   .regular ⟨.polynomial 79,[25, 131, 130],⟨areaIndex (5,7,9),true,(28841/100000)⟩⟩, .support 45 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [2, 57] ⟨areaIndex (1,3,9),true,(33683/200000)⟩,
   .support 46 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [3, 61] ⟨areaIndex (3,5,9),true,(79521/500000)⟩, .regular ⟨.polynomial 47,[42],⟨areaIndex (1,2,5),true,(125927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[132, 22, 40, 15, 176, 6, 145],⟨areaIndex (4,5,8),true,(138629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[66, 32, 173, 25, 177, 7, 0],⟨areaIndex (4,5,7),true,(140273/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(140273/1000000)⟩, ⟨areaIndex (4,5,8),true,(138629/1000000)⟩, ⟨areaIndex (1,2,5),true,(125927/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(79521/500000)⟩, ⟨areaIndex (1,3,9),true,(33683/200000)⟩, ⟨areaIndex (5,7,9),true,(28841/100000)⟩,
   ⟨areaIndex (4,7,9),true,(152639/500000)⟩, ⟨areaIndex (3,7,9),true,(74817/250000)⟩, ⟨areaIndex (2,4,5),true,(20199/62500)⟩,
   ⟨areaIndex (2,3,7),true,(296557/1000000)⟩, ⟨areaIndex (3,5,9),false,(702463/1000000)⟩, ⟨areaIndex (2,3,4),true,(417979/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[127, 59, 163, 14, 45, 15],⟨areaIndex (1,2,7),true,(114367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[128, 60, 164, 15, 128],⟨areaIndex (3,4,7),false,(233059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[129, 61, 165, 16, 128, 149],⟨areaIndex (3,5,7),false,(63767/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[130, 62, 166, 17, 128, 149],⟨areaIndex (4,7,9),false,(455921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,5,9, false⟩,[131, 63, 167, 18, 128, 7, 43],⟨areaIndex (5,7,9),false,(45617/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[131, 33, 41, 19, 175, 160, 154],⟨areaIndex (2,7,9),true,(269179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[131, 12, 33, 169, 133, 10],⟨areaIndex (1,3,7),false,(431377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[132, 13, 34, 170, 132],⟨areaIndex (1,7,9),false,(112461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[133, 28, 27, 21, 191, 186, 57],⟨areaIndex (0,5,8),true,(37397/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[133, 14, 36, 45, 62, 156, 155],⟨areaIndex (3,4,7),true,(281651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[64, 154, 43, 34, 18, 157, 10],⟨areaIndex (4,5,8),true,(73003/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[131, 16, 5, 162, 82, 166],⟨areaIndex (2,3,7),false,(486389/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(486389/1000000)⟩, ⟨areaIndex (4,5,8),true,(73003/500000)⟩, ⟨areaIndex (3,4,7),true,(281651/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(37397/200000)⟩, ⟨areaIndex (1,7,9),false,(112461/250000)⟩, ⟨areaIndex (1,3,7),false,(431377/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(269179/1000000)⟩, ⟨areaIndex (5,7,9),false,(45617/100000)⟩, ⟨areaIndex (4,7,9),false,(455921/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(63767/125000)⟩, ⟨areaIndex (3,4,7),false,(233059/500000)⟩, ⟨areaIndex (1,2,7),true,(114367/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[132, 17, 6, 163, 134, 22],⟨areaIndex (3,7,9),false,(552101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,5, true⟩,[0, 149, 50, 157, 171, 164, 162],⟨areaIndex (2,5,8),true,(295473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,9, false⟩,[10, 150, 34, 35, 10],⟨areaIndex (4,8,9),false,(3179/12500)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,9, false⟩,[10, 151, 152, 46, 164, 9],⟨areaIndex (2,8,9),true,(49091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,7, true⟩,[11, 152, 153, 47, 16, 12],⟨areaIndex (4,7,8),false,(9657/40000)⟩⟩, .regular ⟨.polynomial 0,[161, 38],⟨areaIndex (1,3,4),true,(708451/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[52, 154],⟨areaIndex (1,4,9),true,(351427/500000)⟩⟩, .regular ⟨.polynomial 81,[163, 50],⟨areaIndex (2,3,5),true,(35113/50000)⟩⟩,
   .regular ⟨.polynomial 1,[53, 156],⟨areaIndex (2,5,9),true,(87439/125000)⟩⟩, .regular ⟨.polynomial 51,[47, 194, 15],⟨areaIndex (0,2,9),true,(478483/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 194, 159],⟨areaIndex (0,5,9),true,(74597/200000)⟩⟩, .regular ⟨.polynomial 82,[22, 186, 176],⟨areaIndex (1,2,4),true,(300367/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300367/1000000)⟩, ⟨areaIndex (0,5,9),true,(74597/200000)⟩, ⟨areaIndex (0,2,9),true,(478483/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(87439/125000)⟩, ⟨areaIndex (2,3,5),true,(35113/50000)⟩, ⟨areaIndex (1,4,9),true,(351427/500000)⟩,
   ⟨areaIndex (1,3,4),true,(708451/1000000)⟩, ⟨areaIndex (4,7,8),false,(9657/40000)⟩, ⟨areaIndex (2,8,9),true,(49091/250000)⟩,
   ⟨areaIndex (4,8,9),false,(3179/12500)⟩, ⟨areaIndex (2,5,8),true,(295473/1000000)⟩, ⟨areaIndex (3,7,9),false,(552101/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 54,[177, 175, 24],⟨areaIndex (2,4,5),true,(326273/1000000)⟩⟩, .regular ⟨.polynomial 83,[177, 9, 45],⟨areaIndex (2,4,9),true,(393041/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[210, 190, 209, 8, 152],⟨areaIndex (0,1,4),true,(173743/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 31, 197, 9, 152],⟨areaIndex (1,2,3),true,(137329/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[212, 175, 68, 10, 154],⟨areaIndex (0,3,4),true,(154181/1000000)⟩⟩, .regular ⟨.polynomial 57,[213, 173, 58, 195, 22],⟨areaIndex (0,3,8),true,(188813/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 33, 9, 177, 101],⟨areaIndex (4,5,9),true,(16117/125000)⟩⟩, .regular ⟨.polynomial 15,[45, 184, 194, 40, 29],⟨areaIndex (1,2,7),true,(116831/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[55, 168, 176, 52, 15],⟨areaIndex (3,8,9),true,(62551/500000)⟩⟩, .regular ⟨.polynomial 84,[12, 169, 27, 170, 28],⟨areaIndex (2,8,9),true,(12343/62500)⟩⟩,
   .regular ⟨.polynomial 60,[36, 207, 185, 52, 2, 11, 166],⟨areaIndex (1,5,7),true,(147773/1000000)⟩⟩, .regular ⟨.polynomial 62,[49, 207, 179, 53, 201, 208, 165],⟨areaIndex (1,7,8),true,(106227/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(106227/1000000)⟩, ⟨areaIndex (1,5,7),true,(147773/1000000)⟩, ⟨areaIndex (2,8,9),true,(12343/62500)⟩,
   ⟨areaIndex (3,8,9),true,(62551/500000)⟩, ⟨areaIndex (1,2,7),true,(116831/1000000)⟩, ⟨areaIndex (4,5,9),true,(16117/125000)⟩,
   ⟨areaIndex (0,3,8),true,(188813/1000000)⟩, ⟨areaIndex (0,3,4),true,(154181/1000000)⟩, ⟨areaIndex (1,2,3),true,(137329/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(173743/1000000)⟩, ⟨areaIndex (2,4,9),true,(393041/1000000)⟩, ⟨areaIndex (2,4,5),true,(326273/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 63,[45, 208, 180, 14, 60, 209, 166],⟨areaIndex (2,7,8),true,(26219/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 210, 188, 53, 190, 14, 169],⟨areaIndex (4,5,7),true,(145713/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[189, 210, 1, 15, 24, 211, 170],⟨areaIndex (5,7,8),true,(54211/500000)⟩⟩, .regular ⟨.polynomial 65,[28, 43, 176, 21, 8, 205, 165],⟨areaIndex (4,8,9),true,(51967/500000)⟩⟩,
   .regular ⟨.polynomial 66,[184, 13, 214, 22, 10, 203, 52],⟨areaIndex (0,3,7),true,(95073/500000)⟩⟩, .regular ⟨.polynomial 24,[46, 23, 48, 205, 44, 204, 166],⟨areaIndex (3,5,7),true,(62389/200000)⟩⟩,
   .regular ⟨.polynomial 67,[56, 21, 49, 44, 46, 193, 113],⟨areaIndex (1,7,9),true,(281709/1000000)⟩⟩, .regular ⟨.polynomial 68,[226, 37, 20, 11, 61, 194, 167],⟨areaIndex (0,2,7),true,(123811/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[20, 11, 18, 210, 214, 67, 169],⟨areaIndex (2,3,8),true,(55823/500000)⟩⟩, .regular ⟨.polynomial 26,[208, 12, 51, 211, 26, 189, 37],⟨areaIndex (3,4,8),true,(117141/500000)⟩⟩,
   .regular ⟨.polynomial 71,[229, 6, 23, 59, 64, 35, 170],⟨areaIndex (0,4,8),true,(211009/1000000)⟩⟩, .regular ⟨.polynomial 29,[29, 221, 18, 11, 20, 191, 182],⟨areaIndex (4,7,8),true,(55891/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(55891/500000)⟩, ⟨areaIndex (0,4,8),true,(211009/1000000)⟩, ⟨areaIndex (3,4,8),true,(117141/500000)⟩,
   ⟨areaIndex (2,3,8),true,(55823/500000)⟩, ⟨areaIndex (0,2,7),true,(123811/1000000)⟩, ⟨areaIndex (1,7,9),true,(281709/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(62389/200000)⟩, ⟨areaIndex (0,3,7),true,(95073/500000)⟩, ⟨areaIndex (4,8,9),true,(51967/500000)⟩,
   ⟨areaIndex (5,7,8),true,(54211/500000)⟩, ⟨areaIndex (4,5,7),true,(145713/1000000)⟩, ⟨areaIndex (2,7,8),true,(26219/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 86,[19, 185, 195, 220, 226, 15, 33],⟨areaIndex (0,3,5),true,(17017/125000)⟩⟩, .regular ⟨.polynomial 30,[31, 186, 196, 68, 213, 16, 175],⟨areaIndex (4,8,9),true,(106913/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[32, 186, 213, 17, 64, 0, 48],⟨areaIndex (1,8,9),true,(232599/1000000)⟩⟩, .regular ⟨.polynomial 87,[62, 188, 198, 17, 26, 18, 122],⟨areaIndex (4,8,9),true,(10811/100000)⟩⟩,
   .regular ⟨.polynomial 88,[32, 188, 203, 19, 61, 189, 49],⟨areaIndex (2,8,9),true,(40979/200000)⟩⟩, .regular ⟨.polynomial 89,[110, 227, 17],⟨areaIndex (0,1,8),true,(353851/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[111, 227, 11],⟨areaIndex (0,1,9),true,(529333/1000000)⟩⟩, .regular ⟨.polynomial 74,[8, 227, 3],⟨areaIndex (0,4,9),true,(412119/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 219, 209],⟨areaIndex (1,2,4),true,(302831/1000000)⟩⟩, .regular ⟨.polynomial 75,[223, 21, 201],⟨areaIndex (1,3,7),true,(292227/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[221, 22, 10],⟨areaIndex (1,4,8),true,(311009/1000000)⟩⟩, .regular ⟨.polynomial 76,[184, 8, 7],⟨areaIndex (1,4,8),false,(507413/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(507413/1000000)⟩, ⟨areaIndex (1,4,8),true,(311009/1000000)⟩, ⟨areaIndex (1,3,7),true,(292227/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(302831/1000000)⟩, ⟨areaIndex (0,4,9),true,(412119/1000000)⟩, ⟨areaIndex (0,1,9),true,(529333/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(353851/1000000)⟩, ⟨areaIndex (2,8,9),true,(40979/200000)⟩, ⟨areaIndex (4,8,9),true,(10811/100000)⟩,
   ⟨areaIndex (1,8,9),true,(232599/1000000)⟩, ⟨areaIndex (4,8,9),true,(106913/1000000)⟩, ⟨areaIndex (0,3,5),true,(17017/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[15, 212, 14],⟨areaIndex (2,3,4),true,(27433/62500)⟩⟩, .regular ⟨.polynomial 40,[16, 24, 205],⟨areaIndex (2,3,7),true,(154761/500000)⟩⟩,
   .regular ⟨.polynomial 41,[215, 213, 24],⟨areaIndex (2,4,5),true,(331713/1000000)⟩⟩, .regular ⟨.polynomial 90,[215, 10, 11],⟨areaIndex (2,4,9),true,(81201/200000)⟩⟩,
   .regular ⟨.polynomial 91,[215, 27, 25],⟨areaIndex (2,5,8),true,(153149/500000)⟩⟩, .regular ⟨.polynomial 92,[55, 72, 61],⟨areaIndex (3,4,9),true,(62499/500000)⟩⟩,
   .regular ⟨.polynomial 78,[210, 33, 202],⟨areaIndex (3,7,9),true,(155551/500000)⟩⟩, .regular ⟨.polynomial 43,[19, 15, 203],⟨areaIndex (4,7,9),true,(78223/250000)⟩⟩,
   .regular ⟨.polynomial 79,[29, 205, 204],⟨areaIndex (5,7,9),true,(147211/500000)⟩⟩, .support 93 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [15, 9] ⟨areaIndex (0,1,4),true,(178339/1000000)⟩,
   .support 45 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [3, 63] ⟨areaIndex (1,3,9),true,(179917/1000000)⟩, .support 46 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [4, 66] ⟨areaIndex (3,5,9),true,(172377/1000000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(172377/1000000)⟩, ⟨areaIndex (1,3,9),true,(179917/1000000)⟩, ⟨areaIndex (0,1,4),true,(178339/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(147211/500000)⟩, ⟨areaIndex (4,7,9),true,(78223/250000)⟩, ⟨areaIndex (3,7,9),true,(155551/500000)⟩,
   ⟨areaIndex (3,4,9),true,(62499/500000)⟩, ⟨areaIndex (2,5,8),true,(153149/500000)⟩, ⟨areaIndex (2,4,9),true,(81201/200000)⟩,
   ⟨areaIndex (2,4,5),true,(331713/1000000)⟩, ⟨areaIndex (2,3,7),true,(154761/500000)⟩, ⟨areaIndex (2,3,4),true,(27433/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[44],⟨areaIndex (1,2,5),true,(137329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[200, 63, 236, 15, 45, 16],⟨areaIndex (1,2,7),true,(119401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[201, 64, 237, 16, 201],⟨areaIndex (3,4,7),false,(92579/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[202, 65, 238, 17, 200, 9],⟨areaIndex (4,7,9),false,(449189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,5,9, false⟩,[203, 66, 239, 18, 200, 4, 45],⟨areaIndex (5,7,9),false,(447483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[203, 35, 42, 19, 247, 232, 56],⟨areaIndex (2,7,9),true,(136389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[203, 10, 35, 241, 205, 7],⟨areaIndex (1,3,7),false,(211251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[204, 11, 36, 242, 204],⟨areaIndex (1,7,9),false,(44223/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[205, 28, 29, 21, 263, 258, 57],⟨areaIndex (0,5,8),true,(195671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[205, 12, 38, 46, 63, 228, 15],⟨areaIndex (3,4,7),true,(145831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[153, 40, 233, 20, 153],⟨areaIndex (3,5,7),false,(252239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[71, 227, 46, 38, 20, 230, 45],⟨areaIndex (4,5,8),true,(75371/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(75371/500000)⟩, ⟨areaIndex (3,5,7),false,(252239/500000)⟩, ⟨areaIndex (3,4,7),true,(145831/500000)⟩,
   ⟨areaIndex (0,5,8),true,(195671/1000000)⟩, ⟨areaIndex (1,7,9),false,(44223/100000)⟩, ⟨areaIndex (1,3,7),false,(211251/500000)⟩,
   ⟨areaIndex (2,7,9),true,(136389/500000)⟩, ⟨areaIndex (5,7,9),false,(447483/1000000)⟩, ⟨areaIndex (4,7,9),false,(449189/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(92579/200000)⟩, ⟨areaIndex (1,2,7),true,(119401/1000000)⟩, ⟨areaIndex (1,2,5),true,(137329/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[204, 15, 6, 235, 155, 239],⟨areaIndex (2,3,7),false,(479921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,9, false⟩,[9, 221, 33, 37, 9],⟨areaIndex (4,8,9),false,(244407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,7, true⟩,[9, 222, 223, 47, 48, 10],⟨areaIndex (4,7,8),false,(232197/1000000)⟩⟩, .regular ⟨.polynomial 0,[231, 39],⟨areaIndex (1,3,4),true,(44477/62500)⟩⟩,
   .regular ⟨.polynomial 80,[52, 224],⟨areaIndex (1,4,9),true,(706077/1000000)⟩⟩, .regular ⟨.polynomial 1,[52, 225],⟨areaIndex (2,5,9),true,(352363/500000)⟩⟩,
   .regular ⟨.polynomial 51,[46, 263, 12],⟨areaIndex (0,2,9),true,(489589/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 263, 228],⟨areaIndex (0,5,9),true,(381671/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[18, 255, 245],⟨areaIndex (1,2,4),true,(305401/1000000)⟩⟩, .regular ⟨.polynomial 94,[58, 50, 24],⟨areaIndex (1,5,9),true,(11311/15625)⟩⟩,
   .regular ⟨.polynomial 95,[32, 245, 52],⟨areaIndex (2,3,5),true,(714467/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 24, 265, 7, 220],⟨areaIndex (1,2,3),true,(142819/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(142819/1000000)⟩, ⟨areaIndex (2,3,5),true,(714467/1000000)⟩, ⟨areaIndex (1,5,9),true,(11311/15625)⟩,
   ⟨areaIndex (1,2,4),true,(305401/1000000)⟩, ⟨areaIndex (0,5,9),true,(381671/1000000)⟩, ⟨areaIndex (0,2,9),true,(489589/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(352363/500000)⟩, ⟨areaIndex (1,4,9),true,(706077/1000000)⟩, ⟨areaIndex (1,3,4),true,(44477/62500)⟩,
   ⟨areaIndex (4,7,8),false,(232197/1000000)⟩, ⟨areaIndex (4,8,9),false,(244407/1000000)⟩, ⟨areaIndex (2,3,7),false,(479921/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 11,[280, 243, 47, 8, 222],⟨areaIndex (0,3,4),true,(163733/1000000)⟩⟩, .regular ⟨.polynomial 57,[281, 241, 56, 263, 18],⟨areaIndex (0,3,8),true,(38923/200000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 26, 8, 245, 169],⟨areaIndex (4,5,9),true,(67651/500000)⟩⟩, .regular ⟨.polynomial 15,[41, 252, 262, 37, 24],⟨areaIndex (1,2,7),true,(120897/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[54, 236, 244, 48, 13],⟨areaIndex (3,8,9),true,(27427/200000)⟩⟩, .regular ⟨.polynomial 96,[35, 32, 34, 2, 25],⟨areaIndex (3,5,9),true,(87819/500000)⟩⟩,
   .regular ⟨.polynomial 60,[29, 275, 253, 47, 2, 10, 234],⟨areaIndex (1,5,7),true,(9739/62500)⟩⟩, .regular ⟨.polynomial 62,[45, 275, 247, 48, 269, 276, 233],⟨areaIndex (1,7,8),true,(109127/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 276, 248, 13, 59, 277, 234],⟨areaIndex (2,7,8),true,(108673/1000000)⟩⟩, .regular ⟨.polynomial 19,[42, 278, 256, 49, 258, 13, 237],⟨areaIndex (4,5,7),true,(150823/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[257, 278, 1, 14, 41, 279, 238],⟨areaIndex (5,7,8),true,(113273/1000000)⟩⟩, .regular ⟨.polynomial 66,[251, 37, 281, 19, 9, 270, 47],⟨areaIndex (0,3,7),true,(39757/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(39757/200000)⟩, ⟨areaIndex (5,7,8),true,(113273/1000000)⟩, ⟨areaIndex (4,5,7),true,(150823/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(108673/1000000)⟩, ⟨areaIndex (1,7,8),true,(109127/1000000)⟩, ⟨areaIndex (1,5,7),true,(9739/62500)⟩,
   ⟨areaIndex (3,5,9),true,(87819/500000)⟩, ⟨areaIndex (3,8,9),true,(27427/200000)⟩, ⟨areaIndex (1,2,7),true,(120897/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(67651/500000)⟩, ⟨areaIndex (0,3,8),true,(38923/200000)⟩, ⟨areaIndex (0,3,4),true,(163733/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[39, 20, 41, 272, 6, 271, 233],⟨areaIndex (3,5,7),true,(32201/100000)⟩⟩, .regular ⟨.polynomial 67,[51, 19, 42, 36, 38, 260, 180],⟨areaIndex (1,7,9),true,(4572/15625)⟩⟩,
   .regular ⟨.polynomial 68,[293, 32, 18, 10, 55, 261, 234],⟨areaIndex (0,2,7),true,(64503/500000)⟩⟩, .regular ⟨.polynomial 70,[18, 10, 47, 277, 281, 65, 236],⟨areaIndex (2,3,8),true,(119591/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[275, 11, 44, 278, 23, 256, 32],⟨areaIndex (3,4,8),true,(121563/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 12, 44, 279, 19, 257, 33],⟨areaIndex (3,5,8),true,(32809/125000)⟩⟩,
   .regular ⟨.polynomial 71,[297, 62, 22, 55, 59, 30, 238],⟨areaIndex (0,4,8),true,(22283/100000)⟩⟩, .regular ⟨.polynomial 29,[27, 289, 18, 11, 45, 259, 250],⟨areaIndex (4,7,8),true,(22859/200000)⟩⟩,
   .regular ⟨.polynomial 86,[19, 253, 263, 288, 294, 15, 30],⟨areaIndex (0,3,5),true,(149871/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 254, 264, 66, 281, 16, 243],⟨areaIndex (4,8,9),true,(110197/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[30, 254, 281, 17, 60, 0, 43],⟨areaIndex (1,8,9),true,(240093/1000000)⟩⟩, .regular ⟨.polynomial 87,[58, 256, 266, 66, 56, 18, 190],⟨areaIndex (4,8,9),true,(14521/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(14521/125000)⟩, ⟨areaIndex (1,8,9),true,(240093/1000000)⟩, ⟨areaIndex (4,8,9),true,(110197/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(149871/1000000)⟩, ⟨areaIndex (4,7,8),true,(22859/200000)⟩, ⟨areaIndex (0,4,8),true,(22283/100000)⟩,
   ⟨areaIndex (3,5,8),true,(32809/125000)⟩, ⟨areaIndex (3,4,8),true,(121563/500000)⟩, ⟨areaIndex (2,3,8),true,(119591/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(64503/500000)⟩, ⟨areaIndex (1,7,9),true,(4572/15625)⟩, ⟨areaIndex (3,5,7),true,(32201/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 88,[25, 256, 271, 19, 58, 257, 37],⟨areaIndex (2,8,9),true,(53513/250000)⟩⟩, .regular ⟨.polynomial 89,[178, 295, 17],⟨areaIndex (0,1,8),true,(356751/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[179, 295, 12],⟨areaIndex (0,1,9),true,(67529/125000)⟩⟩, .regular ⟨.polynomial 74,[8, 295, 3],⟨areaIndex (0,4,9),true,(215999/500000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 287, 277],⟨areaIndex (1,2,4),true,(306897/1000000)⟩⟩, .regular ⟨.polynomial 75,[291, 21, 269],⟨areaIndex (1,3,7),true,(295127/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[289, 22, 10],⟨areaIndex (1,4,8),true,(158211/500000)⟩⟩, .regular ⟨.polynomial 76,[252, 8, 7],⟨areaIndex (1,4,8),false,(491861/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 280, 15],⟨areaIndex (2,3,4),true,(455717/1000000)⟩⟩, .regular ⟨.polynomial 97,[67, 280, 20],⟨areaIndex (2,3,5),true,(181133/250000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 25, 274],⟨areaIndex (2,3,7),true,(20079/62500)⟩⟩, .regular ⟨.polynomial 98,[46, 53, 64],⟨areaIndex (2,3,9),true,(103959/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(103959/1000000)⟩, ⟨areaIndex (2,3,7),true,(20079/62500)⟩, ⟨areaIndex (2,3,5),true,(181133/250000)⟩,
   ⟨areaIndex (2,3,4),true,(455717/1000000)⟩, ⟨areaIndex (1,4,8),false,(491861/1000000)⟩, ⟨areaIndex (1,4,8),true,(158211/500000)⟩,
   ⟨areaIndex (1,3,7),true,(295127/1000000)⟩, ⟨areaIndex (1,2,4),true,(306897/1000000)⟩, ⟨areaIndex (0,4,9),true,(215999/500000)⟩,
   ⟨areaIndex (0,1,9),true,(67529/125000)⟩, ⟨areaIndex (0,1,8),true,(356751/1000000)⟩, ⟨areaIndex (2,8,9),true,(53513/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[285, 283, 26],⟨areaIndex (2,4,5),true,(336823/1000000)⟩⟩, .regular ⟨.polynomial 90,[285, 12, 13],⟨areaIndex (2,4,9),true,(21161/50000)⟩⟩,
   .regular ⟨.polynomial 91,[285, 29, 27],⟨areaIndex (2,5,8),true,(157473/500000)⟩⟩, .regular ⟨.polynomial 92,[53, 68, 59],⟨areaIndex (3,4,9),true,(6143/40000)⟩⟩,
   .regular ⟨.polynomial 99,[27, 69, 59],⟨areaIndex (3,5,9),true,(185629/1000000)⟩⟩, .regular ⟨.polynomial 78,[281, 36, 273],⟨areaIndex (3,7,9),true,(64627/200000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 18, 274],⟨areaIndex (4,7,9),true,(323463/1000000)⟩⟩, .regular ⟨.polynomial 79,[32, 276, 275],⟨areaIndex (5,7,9),true,(299273/1000000)⟩⟩,
   .support 93 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [18, 12] ⟨areaIndex (0,1,4),true,(23153/125000)⟩, .support 45 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [3, 62] ⟨areaIndex (1,3,9),true,(189679/1000000)⟩,
   .regular ⟨.polynomial 47,[46],⟨areaIndex (1,2,5),true,(142819/1000000)⟩⟩, .regular ⟨.polynomial 48,[13],⟨areaIndex (3,4,5),false,(68867/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(68867/250000)⟩, ⟨areaIndex (1,2,5),true,(142819/1000000)⟩, ⟨areaIndex (1,3,9),true,(189679/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(23153/125000)⟩, ⟨areaIndex (5,7,9),true,(299273/1000000)⟩, ⟨areaIndex (4,7,9),true,(323463/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64627/200000)⟩, ⟨areaIndex (3,5,9),true,(185629/1000000)⟩, ⟨areaIndex (3,4,9),true,(6143/40000)⟩,
   ⟨areaIndex (2,5,8),true,(157473/500000)⟩, ⟨areaIndex (2,4,9),true,(21161/50000)⟩, ⟨areaIndex (2,4,5),true,(336823/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 49,[11],⟨areaIndex (2,3,4),false,(663177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, false⟩,[272, 63, 308, 19, 49, 20],⟨areaIndex (1,2,7),true,(122453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[273, 64, 309, 20, 271, 10],⟨areaIndex (4,7,9),false,(88631/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[273, 38, 44, 21, 317, 15, 57],⟨areaIndex (2,7,9),true,(55571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[69, 292, 44, 314, 332, 40],⟨areaIndex (0,3,8),true,(196517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[274, 10, 39, 312, 276, 7],⟨areaIndex (1,3,7),false,(20543/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[275, 11, 40, 313, 275],⟨areaIndex (1,7,9),false,(431659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[276, 31, 32, 24, 334, 329, 59],⟨areaIndex (0,5,8),true,(100349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[276, 12, 42, 49, 64, 299, 16],⟨areaIndex (3,4,7),true,(150451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[224, 44, 304, 22, 8, 9],⟨areaIndex (3,4,7),false,(9157/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[225, 45, 305, 23, 225],⟨areaIndex (3,5,7),false,(7699/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[226, 46, 306, 24, 275, 18],⟨areaIndex (5,7,9),false,(438951/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(438951/1000000)⟩, ⟨areaIndex (3,5,7),false,(7699/15625)⟩, ⟨areaIndex (3,4,7),false,(9157/20000)⟩,
   ⟨areaIndex (3,4,7),true,(150451/500000)⟩, ⟨areaIndex (0,5,8),true,(100349/500000)⟩, ⟨areaIndex (1,7,9),false,(431659/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(20543/50000)⟩, ⟨areaIndex (0,3,8),true,(196517/1000000)⟩, ⟨areaIndex (2,7,9),true,(55571/200000)⟩,
   ⟨areaIndex (4,7,9),false,(88631/200000)⟩, ⟨areaIndex (1,2,7),true,(122453/1000000)⟩, ⟨areaIndex (2,3,4),false,(663177/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[227, 42, 21, 44, 11, 12],⟨areaIndex (3,4,8),false,(23861/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[72, 301, 52, 45, 24, 304, 51],⟨areaIndex (4,5,8),true,(154657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[278, 18, 10, 309, 229, 26],⟨areaIndex (2,3,7),false,(473493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,5,9, false⟩,[12, 295, 39, 43, 60, 3],⟨areaIndex (5,8,9),false,(205229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,7, true⟩,[4, 296, 297, 53, 54, 13],⟨areaIndex (4,7,8),false,(223419/1000000)⟩⟩, .regular ⟨.polynomial 0,[305, 45],⟨areaIndex (1,3,4),true,(142829/200000)⟩⟩,
   .regular ⟨.polynomial 1,[57, 298],⟨areaIndex (2,5,9),true,(708523/1000000)⟩⟩, .regular ⟨.polynomial 51,[52, 336, 15],⟨areaIndex (0,2,9),true,(499861/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 336, 63],⟨areaIndex (0,3,9),true,(106663/250000)⟩⟩, .regular ⟨.polynomial 53,[13, 337, 302],⟨areaIndex (0,5,9),true,(193349/500000)⟩⟩,
   .regular ⟨.polynomial 82,[20, 329, 319],⟨areaIndex (1,2,4),true,(308453/1000000)⟩⟩, .regular ⟨.polynomial 100,[41, 64, 58],⟨areaIndex (1,3,5),true,(772961/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(772961/1000000)⟩, ⟨areaIndex (1,2,4),true,(308453/1000000)⟩, ⟨areaIndex (0,5,9),true,(193349/500000)⟩,
   ⟨areaIndex (0,3,9),true,(106663/250000)⟩, ⟨areaIndex (0,2,9),true,(499861/1000000)⟩, ⟨areaIndex (2,5,9),true,(708523/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(142829/200000)⟩, ⟨areaIndex (4,7,8),false,(223419/1000000)⟩, ⟨areaIndex (5,8,9),false,(205229/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(473493/1000000)⟩, ⟨areaIndex (4,5,8),true,(154657/1000000)⟩, ⟨areaIndex (3,4,8),false,(23861/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 3,[331, 58, 29],⟨areaIndex (1,4,9),true,(709071/1000000)⟩⟩, .regular ⟨.polynomial 94,[66, 59, 29],⟨areaIndex (1,5,9),true,(149541/200000)⟩⟩,
   .regular ⟨.polynomial 95,[39, 321, 61],⟨areaIndex (2,3,5),true,(368137/500000)⟩⟩, .regular ⟨.polynomial 11,[355, 318, 54, 9, 297],⟨areaIndex (0,3,4),true,(174029/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[356, 316, 64, 338, 22],⟨areaIndex (0,3,8),true,(40417/200000)⟩⟩, .regular ⟨.polynomial 15,[47, 326, 336, 42, 19],⟨areaIndex (1,2,7),true,(125203/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[48, 68, 337, 65, 20],⟨areaIndex (1,5,7),true,(162627/1000000)⟩⟩, .regular ⟨.polynomial 59,[62, 311, 319, 55, 14],⟨areaIndex (3,8,9),true,(149559/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[50, 348, 320, 53, 342, 349, 306],⟨areaIndex (1,7,8),true,(55387/500000)⟩⟩, .regular ⟨.polynomial 102,[6, 350, 328, 12, 46, 11, 309],⟨areaIndex (3,5,7),true,(334847/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[47, 350, 322, 14, 66, 351, 308],⟨areaIndex (2,7,8),true,(14031/125000)⟩⟩, .regular ⟨.polynomial 19,[46, 352, 330, 55, 332, 13, 311],⟨areaIndex (4,5,7),true,(77423/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(77423/500000)⟩, ⟨areaIndex (2,7,8),true,(14031/125000)⟩, ⟨areaIndex (3,5,7),true,(334847/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(55387/500000)⟩, ⟨areaIndex (3,8,9),true,(149559/1000000)⟩, ⟨areaIndex (1,5,7),true,(162627/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(125203/1000000)⟩, ⟨areaIndex (0,3,8),true,(40417/200000)⟩, ⟨areaIndex (0,3,4),true,(174029/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(368137/500000)⟩, ⟨areaIndex (1,5,9),true,(149541/200000)⟩, ⟨areaIndex (1,4,9),true,(709071/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 64,[2, 352, 324, 14, 66, 353, 310],⟨areaIndex (5,7,8),true,(23483/200000)⟩⟩, .regular ⟨.polynomial 66,[325, 40, 355, 19, 8, 344, 53],⟨areaIndex (0,3,7),true,(10413/50000)⟩⟩,
   .regular ⟨.polynomial 67,[56, 19, 44, 39, 40, 333, 253],⟨areaIndex (1,7,9),true,(2407/8000)⟩⟩, .regular ⟨.polynomial 68,[366, 35, 17, 9, 60, 334, 307],⟨areaIndex (0,2,7),true,(66511/500000)⟩⟩,
   .regular ⟨.polynomial 103,[17, 328, 337, 350, 347, 72, 27],⟨areaIndex (1,2,7),true,(5077/40000)⟩⟩, .regular ⟨.polynomial 70,[18, 9, 51, 351, 355, 72, 310],⟨areaIndex (2,3,8),true,(6373/50000)⟩⟩,
   .regular ⟨.polynomial 26,[349, 10, 47, 352, 17, 330, 35],⟨areaIndex (3,4,8),true,(254679/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 11, 47, 353, 17, 331, 36],⟨areaIndex (3,5,8),true,(56383/200000)⟩⟩,
   .regular ⟨.polynomial 71,[371, 68, 22, 61, 65, 30, 312],⟨areaIndex (0,4,8),true,(231553/1000000)⟩⟩, .regular ⟨.polynomial 29,[27, 363, 17, 12, 48, 333, 324],⟨areaIndex (4,7,8),true,(11689/100000)⟩⟩,
   .regular ⟨.polynomial 104,[22, 326, 15, 14, 64, 327, 35],⟨areaIndex (1,8,9),true,(125477/500000)⟩⟩, .regular ⟨.polynomial 87,[62, 328, 338, 70, 58, 15, 262],⟨areaIndex (4,8,9),true,(24843/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(24843/200000)⟩, ⟨areaIndex (1,8,9),true,(125477/500000)⟩, ⟨areaIndex (4,7,8),true,(11689/100000)⟩,
   ⟨areaIndex (0,4,8),true,(231553/1000000)⟩, ⟨areaIndex (3,5,8),true,(56383/200000)⟩, ⟨areaIndex (3,4,8),true,(254679/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6373/50000)⟩, ⟨areaIndex (1,2,7),true,(5077/40000)⟩, ⟨areaIndex (0,2,7),true,(66511/500000)⟩,
   ⟨areaIndex (1,7,9),true,(2407/8000)⟩, ⟨areaIndex (0,3,7),true,(10413/50000)⟩, ⟨areaIndex (5,7,8),true,(23483/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 88,[21, 328, 343, 16, 61, 329, 37],⟨areaIndex (2,8,9),true,(227829/1000000)⟩⟩, .regular ⟨.polynomial 89,[250, 367, 16],⟨areaIndex (0,1,8),true,(179199/500000)⟩⟩,
   .regular ⟨.polynomial 74,[5, 366, 2],⟨areaIndex (0,4,9),true,(7012/15625)⟩⟩, .regular ⟨.polynomial 35,[10, 358, 348],⟨areaIndex (1,2,4),true,(12517/40000)⟩⟩,
   .regular ⟨.polynomial 75,[362, 19, 340],⟨areaIndex (1,3,7),true,(148387/500000)⟩⟩, .regular ⟨.polynomial 37,[360, 20, 7],⟨areaIndex (1,4,8),true,(40083/125000)⟩⟩,
   .regular ⟨.polynomial 76,[323, 7, 6],⟨areaIndex (1,4,8),false,(472953/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 351, 12],⟨areaIndex (2,3,4),true,(475139/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[69, 351, 22],⟨areaIndex (2,3,5),true,(749111/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 22, 345],⟨areaIndex (2,3,7),true,(83177/250000)⟩⟩,
   .regular ⟨.polynomial 98,[43, 54, 64],⟨areaIndex (2,3,9),true,(127497/1000000)⟩⟩, .regular ⟨.polynomial 41,[356, 354, 23],⟨areaIndex (2,4,5),true,(170423/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(170423/500000)⟩, ⟨areaIndex (2,3,9),true,(127497/1000000)⟩, ⟨areaIndex (2,3,7),true,(83177/250000)⟩,
   ⟨areaIndex (2,3,5),true,(749111/1000000)⟩, ⟨areaIndex (2,3,4),true,(475139/1000000)⟩, ⟨areaIndex (1,4,8),false,(472953/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(40083/125000)⟩, ⟨areaIndex (1,3,7),true,(148387/500000)⟩, ⟨areaIndex (1,2,4),true,(12517/40000)⟩,
   ⟨areaIndex (0,4,9),true,(7012/15625)⟩, ⟨areaIndex (0,1,8),true,(179199/500000)⟩, ⟨areaIndex (2,8,9),true,(227829/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 90,[356, 11, 12],⟨areaIndex (2,4,9),true,(111261/250000)⟩⟩, .regular ⟨.polynomial 91,[356, 26, 24],⟨areaIndex (2,5,8),true,(322663/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[53, 68, 59],⟨areaIndex (3,4,9),true,(90441/500000)⟩⟩, .regular ⟨.polynomial 105,[19, 31, 47],⟨areaIndex (3,5,9),true,(45249/200000)⟩⟩,
   .regular ⟨.polynomial 78,[352, 32, 344],⟨areaIndex (3,7,9),true,(335559/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 17, 345],⟨areaIndex (4,7,9),true,(66821/200000)⟩⟩,
   .regular ⟨.polynomial 79,[29, 347, 346],⟨areaIndex (5,7,9),true,(60683/200000)⟩⟩, .support 93 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 12] ⟨areaIndex (0,1,4),true,(192703/1000000)⟩,
   .regular ⟨.polynomial 48,[11],⟨areaIndex (3,4,5),false,(250889/1000000)⟩⟩, .regular ⟨.polynomial 49,[9],⟨areaIndex (2,3,4),false,(329577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[341, 61, 377, 17, 339, 7],⟨areaIndex (4,7,9),false,(219257/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[341, 37, 40, 18, 385, 12, 52],⟨areaIndex (2,7,9),true,(141989/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(141989/500000)⟩, ⟨areaIndex (4,7,9),false,(219257/500000)⟩, ⟨areaIndex (2,3,4),false,(329577/500000)⟩,
   ⟨areaIndex (3,4,5),false,(250889/1000000)⟩, ⟨areaIndex (0,1,4),true,(192703/1000000)⟩, ⟨areaIndex (5,7,9),true,(60683/200000)⟩,
   ⟨areaIndex (4,7,9),true,(66821/200000)⟩, ⟨areaIndex (3,7,9),true,(335559/1000000)⟩, ⟨areaIndex (3,5,9),true,(45249/200000)⟩,
   ⟨areaIndex (3,4,9),true,(90441/500000)⟩, ⟨areaIndex (2,5,8),true,(322663/1000000)⟩, ⟨areaIndex (2,4,9),true,(111261/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[66, 360, 39, 382, 400, 34],⟨areaIndex (0,3,8),true,(20423/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[342, 7, 34, 380, 342],⟨areaIndex (1,7,9),false,(421017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[343, 26, 27, 20, 401, 396, 52],⟨areaIndex (0,5,8),true,(204043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[343, 8, 36, 44, 57, 366, 12],⟨areaIndex (3,4,7),true,(7741/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[291, 42, 371, 18, 6, 7],⟨areaIndex (3,4,7),false,(441807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[292, 43, 372, 19, 292],⟨areaIndex (3,5,7),false,(120323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[293, 44, 373, 20, 342, 14],⟨areaIndex (5,7,9),false,(424149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[294, 35, 17, 37, 9, 10],⟨areaIndex (3,4,8),false,(367289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, false⟩,[9, 360, 32, 34, 387, 6],⟨areaIndex (1,7,8),false,(96373/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,9, false⟩,[10, 361, 33, 35, 10],⟨areaIndex (4,8,9),false,(14289/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,7, true⟩,[3, 362, 363, 45, 46, 11],⟨areaIndex (4,7,8),false,(212263/1000000)⟩⟩, .regular ⟨.polynomial 0,[371, 37],⟨areaIndex (1,3,4),true,(35837/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(35837/50000)⟩, ⟨areaIndex (4,7,8),false,(212263/1000000)⟩, ⟨areaIndex (4,8,9),false,(14289/62500)⟩,
   ⟨areaIndex (1,7,8),false,(96373/500000)⟩, ⟨areaIndex (3,4,8),false,(367289/1000000)⟩, ⟨areaIndex (5,7,9),false,(424149/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(120323/250000)⟩, ⟨areaIndex (3,4,7),false,(441807/1000000)⟩, ⟨areaIndex (3,4,7),true,(7741/25000)⟩,
   ⟨areaIndex (0,5,8),true,(204043/1000000)⟩, ⟨areaIndex (1,7,9),false,(421017/1000000)⟩, ⟨areaIndex (0,3,8),true,(20423/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 1,[49, 364],⟨areaIndex (2,5,9),true,(356049/500000)⟩⟩, .regular ⟨.polynomial 51,[45, 402, 13],⟨areaIndex (0,2,9),true,(51/100)⟩⟩,
   .regular ⟨.polynomial 52,[13, 402, 54],⟨areaIndex (0,3,9),true,(446789/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 403, 368],⟨areaIndex (0,5,9),true,(390043/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[35, 57, 54],⟨areaIndex (1,3,5),true,(99281/125000)⟩⟩, .regular ⟨.polynomial 3,[396, 50, 23],⟨areaIndex (1,4,9),true,(36399/50000)⟩⟩,
   .regular ⟨.polynomial 94,[59, 51, 23],⟨areaIndex (1,5,9),true,(766917/1000000)⟩⟩, .regular ⟨.polynomial 15,[38, 388, 398, 33, 14],⟨areaIndex (1,2,7),true,(26501/200000)⟩⟩,
   .regular ⟨.polynomial 101,[39, 56, 399, 58, 15],⟨areaIndex (1,5,7),true,(174499/1000000)⟩⟩, .regular ⟨.polynomial 106,[40, 26, 0, 28, 19],⟨areaIndex (3,5,7),true,(70591/200000)⟩⟩,
   .regular ⟨.polynomial 107,[44, 382, 412, 404, 13],⟨areaIndex (0,3,8),true,(217799/1000000)⟩⟩, .regular ⟨.polynomial 59,[52, 375, 383, 47, 12],⟨areaIndex (3,8,9),true,(83003/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(83003/500000)⟩, ⟨areaIndex (0,3,8),true,(217799/1000000)⟩, ⟨areaIndex (3,5,7),true,(70591/200000)⟩,
   ⟨areaIndex (1,5,7),true,(174499/1000000)⟩, ⟨areaIndex (1,2,7),true,(26501/200000)⟩, ⟨areaIndex (1,5,9),true,(766917/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(36399/50000)⟩, ⟨areaIndex (1,3,5),true,(99281/125000)⟩, ⟨areaIndex (0,5,9),true,(390043/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(446789/1000000)⟩, ⟨areaIndex (0,2,9),true,(51/100)⟩, ⟨areaIndex (2,5,9),true,(356049/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 108,[7, 413, 3, 9, 43, 8, 18],⟨areaIndex (0,1,9),true,(55597/100000)⟩⟩, .regular ⟨.polynomial 62,[44, 413, 385, 0, 407, 414, 371],⟨areaIndex (1,7,8),true,(7053/62500)⟩⟩,
   .regular ⟨.polynomial 63,[40, 414, 386, 12, 56, 415, 372],⟨areaIndex (2,7,8),true,(115763/1000000)⟩⟩, .regular ⟨.polynomial 19,[39, 416, 394, 48, 396, 11, 375],⟨areaIndex (4,5,7),true,(494/3125)⟩⟩,
   .regular ⟨.polynomial 109,[24, 416, 388, 49, 57, 417, 374],⟨areaIndex (4,7,8),true,(30221/250000)⟩⟩, .regular ⟨.polynomial 64,[7, 417, 389, 13, 57, 418, 375],⟨areaIndex (5,7,8),true,(24459/200000)⟩⟩,
   .regular ⟨.polynomial 66,[390, 34, 420, 18, 7, 409, 47],⟨areaIndex (0,3,7),true,(221657/1000000)⟩⟩, .regular ⟨.polynomial 68,[430, 31, 15, 11, 6, 398, 371],⟨areaIndex (0,2,7),true,(27737/200000)⟩⟩,
   .regular ⟨.polynomial 103,[52, 392, 401, 414, 411, 62, 24],⟨areaIndex (1,2,7),true,(8441/62500)⟩⟩, .regular ⟨.polynomial 70,[53, 9, 44, 415, 419, 62, 374],⟨areaIndex (2,3,8),true,(137977/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[413, 10, 40, 416, 16, 394, 26],⟨areaIndex (1,7,9),true,(3887/12500)⟩⟩, .regular ⟨.polynomial 26,[414, 11, 41, 417, 17, 395, 33],⟨areaIndex (3,4,8),true,(271277/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(271277/1000000)⟩, ⟨areaIndex (1,7,9),true,(3887/12500)⟩, ⟨areaIndex (2,3,8),true,(137977/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8441/62500)⟩, ⟨areaIndex (0,2,7),true,(27737/200000)⟩, ⟨areaIndex (0,3,7),true,(221657/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(24459/200000)⟩, ⟨areaIndex (4,7,8),true,(30221/250000)⟩, ⟨areaIndex (4,5,7),true,(494/3125)⟩,
   ⟨areaIndex (2,7,8),true,(115763/1000000)⟩, ⟨areaIndex (1,7,8),true,(7053/62500)⟩, ⟨areaIndex (0,1,9),true,(55597/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 27,[15, 12, 41, 418, 17, 396, 34],⟨areaIndex (3,5,8),true,(152617/500000)⟩⟩, .regular ⟨.polynomial 110,[436, 43, 21, 416, 12, 9, 377],⟨areaIndex (0,4,7),true,(165863/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[21, 390, 17, 14, 57, 391, 32],⟨areaIndex (1,8,9),true,(54201/200000)⟩⟩, .regular ⟨.polynomial 87,[55, 392, 402, 62, 51, 15, 326],⟨areaIndex (4,8,9),true,(134463/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[17, 428, 16],⟨areaIndex (0,3,9),true,(95361/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 420, 410],⟨areaIndex (1,2,4),true,(10033/31250)⟩⟩,
   .regular ⟨.polynomial 75,[424, 16, 402],⟨areaIndex (1,3,7),true,(9339/31250)⟩⟩, .regular ⟨.polynomial 37,[422, 17, 14],⟨areaIndex (1,4,8),true,(81683/250000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 412, 8],⟨areaIndex (2,3,4),true,(251127/500000)⟩⟩, .regular ⟨.polynomial 97,[59, 412, 23],⟨areaIndex (2,3,5),true,(778663/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[333, 413, 24],⟨areaIndex (2,3,7),false,(92209/200000)⟩⟩, .regular ⟨.polynomial 40,[13, 20, 407],⟨areaIndex (2,3,7),true,(17337/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(17337/50000)⟩, ⟨areaIndex (2,3,7),false,(92209/200000)⟩, ⟨areaIndex (2,3,5),true,(778663/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(251127/500000)⟩, ⟨areaIndex (1,4,8),true,(81683/250000)⟩, ⟨areaIndex (1,3,7),true,(9339/31250)⟩,
   ⟨areaIndex (1,2,4),true,(10033/31250)⟩, ⟨areaIndex (0,3,9),true,(95361/200000)⟩, ⟨areaIndex (4,8,9),true,(134463/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(54201/200000)⟩, ⟨areaIndex (0,4,7),true,(165863/1000000)⟩, ⟨areaIndex (3,5,8),true,(152617/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 98,[1, 48, 55],⟨areaIndex (2,3,9),true,(39623/250000)⟩⟩, .regular ⟨.polynomial 41,[418, 416, 21],⟨areaIndex (2,4,5),true,(4301/12500)⟩⟩,
   .regular ⟨.polynomial 91,[417, 23, 20],⟨areaIndex (2,5,8),true,(165529/500000)⟩⟩, .regular ⟨.polynomial 112,[15, 27, 41],⟨areaIndex (3,4,9),true,(208659/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[412, 28, 404],⟨areaIndex (3,7,9),true,(176003/500000)⟩⟩, .regular ⟨.polynomial 43,[24, 13, 405],⟨areaIndex (4,7,9),true,(348347/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[24, 407, 406],⟨areaIndex (5,7,9),true,(61659/200000)⟩⟩, .regular ⟨.polynomial 48,[9],⟨areaIndex (3,4,5),false,(221337/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6],⟨areaIndex (2,3,4),false,(8199/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,9, false⟩,[400, 53, 436, 14, 398, 5],⟨areaIndex (4,7,9),false,(216697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[400, 36, 37, 15, 444, 9, 45],⟨areaIndex (2,7,9),true,(146129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[400, 5, 24, 438, 400],⟨areaIndex (1,7,9),false,(16271/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(16271/40000)⟩, ⟨areaIndex (2,7,9),true,(146129/500000)⟩, ⟨areaIndex (4,7,9),false,(216697/500000)⟩,
   ⟨areaIndex (2,3,4),false,(8199/12500)⟩, ⟨areaIndex (3,4,5),false,(221337/1000000)⟩, ⟨areaIndex (5,7,9),true,(61659/200000)⟩,
   ⟨areaIndex (4,7,9),true,(348347/1000000)⟩, ⟨areaIndex (3,7,9),true,(176003/500000)⟩, ⟨areaIndex (3,4,9),true,(208659/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(165529/500000)⟩, ⟨areaIndex (2,4,5),true,(4301/12500)⟩, ⟨areaIndex (2,3,9),true,(39623/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[401, 20, 21, 16, 459, 454, 44],⟨areaIndex (0,5,8),true,(207433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[348, 39, 428, 13, 4, 5],⟨areaIndex (3,4,7),false,(422527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[349, 40, 429, 14, 349],⟨areaIndex (3,5,7),false,(23363/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[350, 26, 12, 29, 6, 7],⟨areaIndex (3,4,8),false,(350397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,2, false⟩,[6, 416, 24, 35, 22, 31, 450],⟨areaIndex (1,2,8),true,(30997/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, false⟩,[7, 417, 25, 36, 444, 5],⟨areaIndex (1,7,8),false,(173327/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 455, 7],⟨areaIndex (0,2,9),true,(523943/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 455, 420],⟨areaIndex (0,5,9),true,(393433/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[25, 47, 46],⟨areaIndex (1,3,5),true,(413151/500000)⟩⟩, .regular ⟨.polynomial 3,[448, 34, 15],⟨areaIndex (1,4,9),true,(752307/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[49, 35, 15],⟨areaIndex (1,5,9),true,(396877/500000)⟩⟩, .regular ⟨.polynomial 95,[23, 438, 49],⟨areaIndex (2,3,5),true,(158539/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(158539/200000)⟩, ⟨areaIndex (1,5,9),true,(396877/500000)⟩, ⟨areaIndex (1,4,9),true,(752307/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(413151/500000)⟩, ⟨areaIndex (0,5,9),true,(393433/1000000)⟩, ⟨areaIndex (0,2,9),true,(523943/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(173327/1000000)⟩, ⟨areaIndex (1,2,8),true,(30997/200000)⟩, ⟨areaIndex (3,4,8),false,(350397/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(23363/50000)⟩, ⟨areaIndex (3,4,7),false,(422527/1000000)⟩, ⟨areaIndex (0,5,8),true,(207433/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 113,[41, 451, 34, 29, 10],⟨areaIndex (0,1,7),true,(1661/10000)⟩⟩, .regular ⟨.polynomial 114,[0, 433, 463, 30, 7],⟨areaIndex (0,3,7),true,(249471/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[31, 443, 453, 26, 12],⟨areaIndex (1,2,7),true,(8881/62500)⟩⟩, .regular ⟨.polynomial 101,[32, 47, 454, 53, 13],⟨areaIndex (1,5,7),true,(94747/500000)⟩⟩,
   .regular ⟨.polynomial 115,[33, 22, 455, 23, 16],⟨areaIndex (3,4,7),true,(841/2500)⟩⟩, .regular ⟨.polynomial 116,[34, 47, 1, 437, 14],⟨areaIndex (1,7,8),true,(28983/250000)⟩⟩,
   .regular ⟨.polynomial 106,[35, 23, 2, 25, 15],⟨areaIndex (1,7,9),true,(339931/1000000)⟩⟩, .regular ⟨.polynomial 106,[36, 24, 3, 26, 19],⟨areaIndex (3,5,7),true,(390477/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[20, 17, 37, 25, 4],⟨areaIndex (3,7,9),false,(516831/1000000)⟩⟩, .regular ⟨.polynomial 117,[460, 26, 2, 53, 23],⟨areaIndex (1,5,7),true,(38029/200000)⟩⟩,
   .regular ⟨.polynomial 118,[0, 434, 4, 27, 22],⟨areaIndex (5,7,8),true,(131337/1000000)⟩⟩, .regular ⟨.polynomial 119,[35, 28, 450, 30, 20],⟨areaIndex (2,7,9),true,(298837/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(298837/1000000)⟩, ⟨areaIndex (5,7,8),true,(131337/1000000)⟩, ⟨areaIndex (1,5,7),true,(38029/200000)⟩,
   ⟨areaIndex (3,7,9),false,(516831/1000000)⟩, ⟨areaIndex (3,5,7),true,(390477/1000000)⟩, ⟨areaIndex (1,7,9),true,(339931/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(28983/250000)⟩, ⟨areaIndex (3,4,7),true,(841/2500)⟩, ⟨areaIndex (1,5,7),true,(94747/500000)⟩,
   ⟨areaIndex (1,2,7),true,(8881/62500)⟩, ⟨areaIndex (0,3,7),true,(249471/1000000)⟩, ⟨areaIndex (0,1,7),true,(1661/10000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 120,[36, 436, 0, 444, 3],⟨areaIndex (2,7,8),true,(58083/500000)⟩⟩, .regular ⟨.polynomial 121,[8, 2, 445, 57, 22],⟨areaIndex (4,7,8),true,(63009/500000)⟩⟩,
   .regular ⟨.polynomial 122,[21, 446, 468, 1, 20],⟨areaIndex (2,3,8),true,(9093/62500)⟩⟩, .regular ⟨.polynomial 123,[469, 1, 43, 447, 23],⟨areaIndex (1,7,8),true,(24033/200000)⟩⟩,
   .regular ⟨.polynomial 124,[470, 440, 49, 448, 22],⟨areaIndex (3,8,9),true,(195309/1000000)⟩⟩, .regular ⟨.polynomial 108,[20, 478, 7, 48, 46, 21, 26],⟨areaIndex (0,1,9),true,(15253/25000)⟩⟩,
   .regular ⟨.polynomial 62,[47, 478, 450, 0, 472, 479, 24],⟨areaIndex (0,3,9),true,(268807/500000)⟩⟩, .regular ⟨.polynomial 125,[46, 23, 454, 24, 41, 0, 378],⟨areaIndex (0,4,9),true,(475537/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[20, 481, 459, 1, 44, 24, 29],⟨areaIndex (0,2,9),true,(55673/100000)⟩⟩, .regular ⟨.polynomial 63,[45, 481, 453, 0, 6, 482, 439],⟨areaIndex (2,7,8),true,(31291/250000)⟩⟩,
   .regular ⟨.polynomial 19,[44, 483, 461, 2, 463, 26, 442],⟨areaIndex (4,5,7),true,(32511/200000)⟩⟩, .regular ⟨.polynomial 126,[458, 484, 0, 4, 18, 27, 32],⟨areaIndex (0,4,9),true,(488789/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(488789/1000000)⟩, ⟨areaIndex (4,5,7),true,(32511/200000)⟩, ⟨areaIndex (2,7,8),true,(31291/250000)⟩,
   ⟨areaIndex (0,2,9),true,(55673/100000)⟩, ⟨areaIndex (0,4,9),true,(475537/1000000)⟩, ⟨areaIndex (0,3,9),true,(268807/500000)⟩,
   ⟨areaIndex (0,1,9),true,(15253/25000)⟩, ⟨areaIndex (3,8,9),true,(195309/1000000)⟩, ⟨areaIndex (1,7,8),true,(24033/200000)⟩,
   ⟨areaIndex (2,3,8),true,(9093/62500)⟩, ⟨areaIndex (4,7,8),true,(63009/500000)⟩, ⟨areaIndex (2,7,8),true,(58083/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 109,[19, 484, 456, 0, 60, 485, 442],⟨areaIndex (4,7,8),true,(130833/1000000)⟩⟩, .regular ⟨.polynomial 68,[496, 13, 29, 22, 7, 464, 437],⟨areaIndex (0,2,7),true,(75027/500000)⟩⟩,
   .regular ⟨.polynomial 103,[56, 458, 467, 480, 477, 11, 34],⟨areaIndex (1,2,7),true,(14851/100000)⟩⟩, .regular ⟨.polynomial 127,[0, 10, 15, 481, 485, 459, 39],⟨areaIndex (2,3,8),true,(16089/100000)⟩⟩,
   .regular ⟨.polynomial 26,[479, 11, 46, 482, 30, 460, 36],⟨areaIndex (1,7,9),true,(68793/200000)⟩⟩, .regular ⟨.polynomial 26,[480, 12, 47, 483, 31, 461, 41],⟨areaIndex (3,4,8),true,(74073/250000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 13, 47, 484, 31, 462, 42],⟨areaIndex (3,5,8),true,(68651/200000)⟩⟩, .regular ⟨.polynomial 104,[34, 455, 21, 14, 60, 456, 40],⟨areaIndex (1,8,9),true,(303419/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[32, 456, 471, 15, 56, 457, 41],⟨areaIndex (2,8,9),true,(265657/1000000)⟩⟩, .regular ⟨.polynomial 128,[468, 457, 10, 16, 28, 458, 42],⟨areaIndex (4,8,9),true,(15341/100000)⟩⟩,
   .regular ⟨.polynomial 36,[63, 485, 29],⟨areaIndex (1,3,4),true,(91031/125000)⟩⟩, .regular ⟨.polynomial 75,[489, 19, 467],⟨areaIndex (1,3,7),true,(61233/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(61233/200000)⟩, ⟨areaIndex (1,3,4),true,(91031/125000)⟩, ⟨areaIndex (4,8,9),true,(15341/100000)⟩,
   ⟨areaIndex (2,8,9),true,(265657/1000000)⟩, ⟨areaIndex (1,8,9),true,(303419/1000000)⟩, ⟨areaIndex (3,5,8),true,(68651/200000)⟩,
   ⟨areaIndex (3,4,8),true,(74073/250000)⟩, ⟨areaIndex (1,7,9),true,(68793/200000)⟩, ⟨areaIndex (2,3,8),true,(16089/100000)⟩,
   ⟨areaIndex (1,2,7),true,(14851/100000)⟩, ⟨areaIndex (0,2,7),true,(75027/500000)⟩, ⟨areaIndex (4,7,8),true,(130833/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 129,[0, 48, 27],⟨areaIndex (1,3,9),false,(617441/1000000)⟩⟩, .regular ⟨.polynomial 37,[488, 21, 12],⟨areaIndex (1,4,8),true,(171999/500000)⟩⟩,
   .regular ⟨.polynomial 130,[489, 451, 9],⟨areaIndex (4,7,9),false,(411157/1000000)⟩⟩, .regular ⟨.polynomial 76,[1, 452, 7],⟨areaIndex (4,8,9),false,(40141/200000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 480, 10],⟨areaIndex (2,3,4),true,(275091/500000)⟩⟩, .regular ⟨.polynomial 97,[400, 480, 33],⟨areaIndex (2,3,7),false,(423523/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 20, 474],⟨areaIndex (2,3,7),true,(189527/500000)⟩⟩, .regular ⟨.polynomial 40,[1, 21, 475],⟨areaIndex (2,3,8),false,(205359/1000000)⟩⟩,
   .regular ⟨.polynomial 131,[0, 11, 27],⟨areaIndex (2,3,9),true,(255607/1000000)⟩⟩, .regular ⟨.polynomial 41,[486, 484, 22],⟨areaIndex (2,4,5),true,(69711/200000)⟩⟩,
   .regular ⟨.polynomial 112,[16, 29, 6],⟨areaIndex (3,4,9),true,(18181/62500)⟩⟩, .regular ⟨.polynomial 78,[479, 38, 471],⟨areaIndex (3,8,9),false,(330831/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(330831/1000000)⟩, ⟨areaIndex (3,4,9),true,(18181/62500)⟩, ⟨areaIndex (2,4,5),true,(69711/200000)⟩,
   ⟨areaIndex (2,3,9),true,(255607/1000000)⟩, ⟨areaIndex (2,3,8),false,(205359/1000000)⟩, ⟨areaIndex (2,3,7),true,(189527/500000)⟩,
   ⟨areaIndex (2,3,7),false,(423523/1000000)⟩, ⟨areaIndex (2,3,4),true,(275091/500000)⟩, ⟨areaIndex (4,8,9),false,(40141/200000)⟩,
   ⟨areaIndex (4,7,9),false,(411157/1000000)⟩, ⟨areaIndex (1,4,8),true,(171999/500000)⟩, ⟨areaIndex (1,3,9),false,(617441/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 78,[480, 31, 472],⟨areaIndex (3,7,9),true,(381309/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 15, 473],⟨areaIndex (4,7,9),true,(377243/1000000)⟩⟩,
   .support 132 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [58, 2] ⟨areaIndex (3,4,9),false,(258937/500000)⟩, .regular ⟨.polynomial 49,[10],⟨areaIndex (2,4,5),false,(224909/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6],⟨areaIndex (2,3,4),false,(130289/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[475, 10, 51, 27, 519, 7, 488],⟨areaIndex (4,5,7),true,(163893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[467, 4, 25, 505, 19, 7],⟨areaIndex (3,4,7),true,(355821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, false⟩,[468, 5, 26, 506, 18, 4],⟨areaIndex (3,7,9),false,(127339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[3, 26, 496, 28, 415, 4],⟨areaIndex (2,5,8),false,(95391/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,8, false⟩,[416, 49, 496, 14, 0, 26],⟨areaIndex (5,7,8),false,(147781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,9, true⟩,[16, 490, 36, 30, 13, 9],⟨areaIndex (3,8,9),true,(200981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[17, 491, 37, 31, 13, 494, 5],⟨areaIndex (4,5,8),true,(176047/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(176047/1000000)⟩, ⟨areaIndex (3,8,9),true,(200981/1000000)⟩, ⟨areaIndex (5,7,8),false,(147781/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(95391/250000)⟩, ⟨areaIndex (3,7,9),false,(127339/250000)⟩, ⟨areaIndex (3,4,7),true,(355821/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(163893/1000000)⟩, ⟨areaIndex (2,3,4),false,(130289/200000)⟩, ⟨areaIndex (2,4,5),false,(224909/500000)⟩,
   ⟨areaIndex (3,4,9),false,(258937/500000)⟩, ⟨areaIndex (4,7,9),true,(377243/1000000)⟩, ⟨areaIndex (3,7,9),true,(381309/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,4,7, false⟩,[4, 484, 1, 492, 5, 10],⟨areaIndex (4,7,8),true,(26769/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(26769/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def zeroTest : BaryTest := ⟨(4,7,9), 8,5,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (4,7,9),false,(411157/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(15341/100000)⟩,
   ⟨areaIndex (4,7,8),true,(26769/200000)⟩, ⟨areaIndex (4,5,8),true,(176047/1000000)⟩, ⟨areaIndex (5,7,8),false,(147781/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hsub : zeroInputs.all (state39.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-197768041/51394625000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmmppStage0
