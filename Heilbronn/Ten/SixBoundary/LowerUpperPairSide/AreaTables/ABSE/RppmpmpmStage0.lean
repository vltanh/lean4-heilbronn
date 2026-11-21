module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmpmStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (4,8,9) false, Bracket.fact (1,3,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(164010139/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(105378767/125000000)⟩,
   ⟨areaIndex (2,3,9),false,(122365643/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(413825327/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(233978313841/250000000000)⟩, ⟨areaIndex (1,3,7),false,(137623663577/200000000000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩,
   ⟨areaIndex (1,2,3),false,(826277/1250000)⟩, ⟨areaIndex (0,5,9),false,(153083/250000)⟩, ⟨areaIndex (0,3,9),false,(779399/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(301919718937/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(67408415137/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,9),false,(401097050117/500000000000)⟩, ⟨areaIndex (0,1,4),false,(166965141407/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10071595713/100000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (164010139/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (105378767/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (413825327/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (137623663577/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (826277/1250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (401097050117/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (166965141407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10071595713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 1 2 3 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 3 1 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 9 2 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 0 2 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 7 0 2 3 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 9 0 1 3 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 0 2 3 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 7 0 1 2 3

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 8 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,3,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,2,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,1,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,1,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,3,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,7,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 7 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 7 0 1 3 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 7 0 1 2 3

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 4 8 0 1 3 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,1,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,1,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,3,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,5,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 1 7 2 3 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 2 3 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .six 2 5 0 3 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 4 7 1 2 3 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 0 7 1 3 5 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨0,3,5,7,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 1 3 0 5 7 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (2,5,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 0 9 2 3 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 5 1 3 4 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 7 9 2 3 4 5

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,3,7,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,5,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (4,7,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[58, 44, 55, 51, 13],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 32, 59, 41, 14],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 40, 1, 41, 20],⟨areaIndex (3,5,7),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 26, 2, 40, 10],⟨areaIndex (0,3,8),true,(13927/125000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 27, 41, 1, 11],⟨areaIndex (3,5,8),true,(111667/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 66, 34, 65, 38, 64, 9],⟨areaIndex (0,1,7),true,(10647/100000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 5, 42, 64, 48, 59, 24],⟨areaIndex (2,4,7),true,(97713/1000000)⟩⟩, .regular ⟨.polynomial 7,[41, 51, 36, 58, 40, 53, 20],⟨areaIndex (3,5,7),true,(6711/40000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 46, 37, 68, 55, 6, 16],⟨areaIndex (0,2,7),true,(101733/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 3, 60, 51, 63, 47, 24],⟨areaIndex (1,7,9),true,(63211/500000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 66, 54, 44, 61, 39, 12],⟨areaIndex (0,3,7),true,(34529/250000)⟩⟩, .regular ⟨.polynomial 11,[49, 65, 0, 51, 5, 42, 29],⟨areaIndex (2,7,9),true,(114241/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(114241/1000000)⟩, ⟨areaIndex (0,3,7),true,(34529/250000)⟩, ⟨areaIndex (1,7,9),true,(63211/500000)⟩,
   ⟨areaIndex (0,2,7),true,(101733/1000000)⟩, ⟨areaIndex (3,5,7),true,(6711/40000)⟩, ⟨areaIndex (2,4,7),true,(97713/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10647/100000)⟩, ⟨areaIndex (3,5,8),true,(111667/1000000)⟩, ⟨areaIndex (0,3,8),true,(13927/125000)⟩,
   ⟨areaIndex (3,5,7),true,(132241/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(130387/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 31, 43, 60, 66, 37, 23],⟨areaIndex (2,4,8),true,(63599/500000)⟩⟩, .regular ⟨.polynomial 13,[74, 5, 11, 60, 73, 42, 28],⟨areaIndex (1,5,7),true,(100027/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 58, 66, 4, 73, 36, 32],⟨areaIndex (5,7,9),true,(929/8000)⟩⟩, .regular ⟨.polynomial 15,[73, 34, 68, 42, 72, 36, 20],⟨areaIndex (0,8,9),true,(120649/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 43, 46, 37, 50, 35, 21],⟨areaIndex (5,8,9),true,(59891/500000)⟩⟩, .regular ⟨.polynomial 17,[35, 11, 6],⟨areaIndex (1,3,7),false,(635893/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 14, 55],⟨areaIndex (0,1,8),false,(676063/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 64, 54],⟨areaIndex (0,1,8),true,(29247/100000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 69, 13],⟨areaIndex (0,2,4),true,(146223/500000)⟩⟩, .regular ⟨.polynomial 21,[12, 66, 49],⟨areaIndex (0,2,8),true,(287733/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 66, 10],⟨areaIndex (0,2,9),true,(154487/500000)⟩⟩, .regular ⟨.polynomial 23,[19, 7, 44],⟨areaIndex (0,3,9),true,(65013/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(65013/200000)⟩, ⟨areaIndex (0,2,9),true,(154487/500000)⟩, ⟨areaIndex (0,2,8),true,(287733/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(146223/500000)⟩, ⟨areaIndex (0,1,8),true,(29247/100000)⟩, ⟨areaIndex (0,1,8),false,(676063/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(635893/1000000)⟩, ⟨areaIndex (5,8,9),true,(59891/500000)⟩, ⟨areaIndex (0,8,9),true,(120649/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(929/8000)⟩, ⟨areaIndex (1,5,7),true,(100027/1000000)⟩, ⟨areaIndex (2,4,8),true,(63599/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[60, 10, 44],⟨areaIndex (1,4,5),true,(286027/1000000)⟩⟩, .regular ⟨.polynomial 25,[57, 12, 50],⟨areaIndex (2,3,4),true,(156599/500000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 55, 46],⟨areaIndex (2,4,5),true,(283713/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 48, 10],⟨areaIndex (3,5,9),true,(324449/1000000)⟩⟩,
   .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [50, 10] ⟨areaIndex (1,3,9),true,(52787/500000)⟩, .regular ⟨.polynomial 29,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(343401/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(716287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[50, 70, 21, 26, 9, 72, 63],⟨areaIndex (2,7,9),true,(40359/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[51, 70, 29, 13, 10, 73, 64],⟨areaIndex (2,8,9),true,(28953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[52, 71, 30, 14, 84, 9, 60],⟨areaIndex (4,5,8),true,(4697/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[52, 71, 84, 29, 13, 76, 22],⟨areaIndex (2,7,8),true,(59527/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(59527/500000)⟩, ⟨areaIndex (4,5,8),true,(4697/40000)⟩, ⟨areaIndex (2,8,9),true,(28953/250000)⟩,
   ⟨areaIndex (2,7,9),true,(40359/250000)⟩, ⟨areaIndex (2,3,4),false,(716287/1000000)⟩, ⟨areaIndex (2,4,5),false,(343401/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(52787/500000)⟩, ⟨areaIndex (3,5,9),true,(324449/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(283713/1000000)⟩, ⟨areaIndex (2,3,4),true,(156599/500000)⟩, ⟨areaIndex (1,4,5),true,(286027/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[17, 71, 81, 30, 86, 11, 1],⟨areaIndex (4,5,7),true,(123399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,3, true⟩,[50, 4, 81, 28, 95, 13],⟨areaIndex (0,3,7),true,(140651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[51, 5, 82, 29, 56, 36, 9],⟨areaIndex (1,3,7),false,(150953/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[52, 6, 83, 30, 92, 13, 63],⟨areaIndex (3,4,7),true,(38831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[53, 7, 84, 31, 92, 74, 12],⟨areaIndex (3,5,7),true,(41493/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[2, 64, 76, 78, 101, 3],⟨areaIndex (0,3,8),true,(64277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[3, 65, 77, 79, 81, 1],⟨areaIndex (3,5,8),true,(34711/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 68, 30, 75, 85, 81, 79],⟨areaIndex (1,7,8),true,(126029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 3, 73, 77, 105, 104, 103],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[15, 4, 74, 78, 15],⟨areaIndex (2,3,7),false,(121307/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[0, 69, 10, 78, 25, 99, 95],⟨areaIndex (0,4,8),true,(25019/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[16, 10, 76, 40, 13, 66, 30],⟨areaIndex (7,8,9),true,(100909/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(100909/1000000)⟩, ⟨areaIndex (0,4,8),true,(25019/200000)⟩, ⟨areaIndex (2,3,7),false,(121307/200000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (1,7,8),true,(126029/1000000)⟩, ⟨areaIndex (3,5,8),true,(34711/250000)⟩,
   ⟨areaIndex (0,3,8),true,(64277/500000)⟩, ⟨areaIndex (3,5,7),true,(41493/200000)⟩, ⟨areaIndex (3,4,7),true,(38831/250000)⟩,
   ⟨areaIndex (1,3,7),false,(150953/250000)⟩, ⟨areaIndex (0,3,7),true,(140651/1000000)⟩, ⟨areaIndex (4,5,7),true,(123399/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[49, 67, 69, 73, 81, 41, 15],⟨areaIndex (2,7,8),true,(26109/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[50, 68, 70, 74, 8, 12, 34],⟨areaIndex (5,7,8),true,(129339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[50, 33, 71, 7, 12, 97, 94],⟨areaIndex (0,7,8),true,(2499/25000)⟩⟩, .regular ⟨.polynomial 31,[0, 74],⟨areaIndex (0,1,3),true,(69981/100000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 75],⟨areaIndex (0,2,3),true,(69981/100000)⟩⟩, .regular ⟨.polynomial 33,[76, 3],⟨areaIndex (1,3,5),true,(729189/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[77, 4],⟨areaIndex (2,3,5),true,(729189/1000000)⟩⟩, .regular ⟨.polynomial 35,[73, 10, 17],⟨areaIndex (1,3,7),false,(146301/250000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 5, 12],⟨areaIndex (0,1,8),true,(380613/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 101, 47],⟨areaIndex (0,1,9),true,(187023/500000)⟩⟩,
   .regular ⟨.polynomial 38,[49, 102, 25],⟨areaIndex (0,2,9),true,(356169/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 43, 80],⟨areaIndex (0,3,9),true,(342203/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(342203/1000000)⟩, ⟨areaIndex (0,2,9),true,(356169/1000000)⟩, ⟨areaIndex (0,1,9),true,(187023/500000)⟩,
   ⟨areaIndex (0,1,8),true,(380613/1000000)⟩, ⟨areaIndex (1,3,7),false,(146301/250000)⟩, ⟨areaIndex (2,3,5),true,(729189/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(729189/1000000)⟩, ⟨areaIndex (0,2,3),true,(69981/100000)⟩, ⟨areaIndex (0,1,3),true,(69981/100000)⟩,
   ⟨areaIndex (0,7,8),true,(2499/25000)⟩, ⟨areaIndex (5,7,8),true,(129339/1000000)⟩, ⟨areaIndex (2,7,8),true,(26109/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[97, 16, 83],⟨areaIndex (1,3,7),true,(312029/1000000)⟩⟩, .regular ⟨.polynomial 41,[93, 12, 84],⟨areaIndex (2,3,7),true,(63309/200000)⟩⟩,
   .regular ⟨.polynomial 42,[55, 91, 25],⟨areaIndex (2,4,5),true,(4908/15625)⟩⟩, .regular ⟨.polynomial 43,[20, 84, 46],⟨areaIndex (3,5,9),true,(175813/500000)⟩⟩,
   .regular ⟨.polynomial 44,[87, 85, 16],⟨areaIndex (3,7,9),true,(286909/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 109, 20, 5, 81],⟨areaIndex (0,3,7),true,(14709/100000)⟩⟩,
   .regular ⟨.polynomial 1,[127, 97, 13, 106, 79],⟨areaIndex (1,2,3),true,(106241/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 96, 123, 5, 37],⟨areaIndex (0,2,7),true,(26053/250000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 91, 2, 105, 12],⟨areaIndex (0,3,8),true,(33647/250000)⟩⟩, .regular ⟨.polynomial 47,[16, 95, 121, 43, 39],⟨areaIndex (0,3,4),true,(103869/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 6, 16, 101, 40],⟨areaIndex (1,3,9),true,(23191/200000)⟩⟩, .regular ⟨.polynomial 4,[17, 94, 108, 30, 15],⟨areaIndex (3,5,8),true,(37213/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(37213/250000)⟩, ⟨areaIndex (1,3,9),true,(23191/200000)⟩, ⟨areaIndex (0,3,4),true,(103869/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(33647/250000)⟩, ⟨areaIndex (0,2,7),true,(26053/250000)⟩, ⟨areaIndex (1,2,3),true,(106241/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(14709/100000)⟩, ⟨areaIndex (3,7,9),true,(286909/1000000)⟩, ⟨areaIndex (3,5,9),true,(175813/500000)⟩,
   ⟨areaIndex (2,4,5),true,(4908/15625)⟩, ⟨areaIndex (2,3,7),true,(63309/200000)⟩, ⟨areaIndex (1,3,7),true,(312029/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[128, 98, 122, 17, 41],⟨areaIndex (0,3,5),true,(27833/250000)⟩⟩, .regular ⟨.polynomial 50,[47, 120, 99, 5, 10, 7, 43],⟨areaIndex (0,4,7),true,(93739/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[105, 29, 14, 116, 15, 13, 89],⟨areaIndex (1,7,9),true,(174961/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 131, 119, 20, 15, 104, 77],⟨areaIndex (0,3,7),true,(74921/500000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 105, 3, 118, 135, 14, 84],⟨areaIndex (0,2,7),true,(106377/1000000)⟩⟩, .regular ⟨.polynomial 52,[138, 37, 10, 3, 24, 113, 95],⟨areaIndex (2,4,7),true,(101633/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 97, 7, 31, 20, 103, 89],⟨areaIndex (1,4,8),true,(73373/500000)⟩⟩, .regular ⟨.polynomial 12,[26, 98, 110, 32, 20, 104, 90],⟨areaIndex (2,4,8),true,(2202/15625)⟩⟩,
   .regular ⟨.polynomial 13,[141, 39, 13, 127, 28, 109, 95],⟨areaIndex (1,5,7),true,(104813/1000000)⟩⟩, .regular ⟨.polynomial 14,[27, 125, 8, 6, 140, 16, 99],⟨areaIndex (5,7,9),true,(129447/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[29, 101, 12, 48, 61, 103, 50],⟨areaIndex (0,8,9),true,(18203/125000)⟩⟩, .regular ⟨.polynomial 16,[109, 49, 20, 104, 28, 102, 51],⟨areaIndex (5,8,9),true,(75247/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(75247/500000)⟩, ⟨areaIndex (0,8,9),true,(18203/125000)⟩, ⟨areaIndex (5,7,9),true,(129447/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(104813/1000000)⟩, ⟨areaIndex (2,4,8),true,(2202/15625)⟩, ⟨areaIndex (1,4,8),true,(73373/500000)⟩,
   ⟨areaIndex (2,4,7),true,(101633/1000000)⟩, ⟨areaIndex (0,2,7),true,(106377/1000000)⟩, ⟨areaIndex (0,3,7),true,(74921/500000)⟩,
   ⟨areaIndex (1,7,9),true,(174961/1000000)⟩, ⟨areaIndex (0,4,7),true,(93739/1000000)⟩, ⟨areaIndex (0,3,5),true,(27833/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[102, 39, 8],⟨areaIndex (1,3,7),false,(576013/1000000)⟩⟩, .regular ⟨.polynomial 18,[103, 16, 122],⟨areaIndex (0,1,8),false,(652891/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[41, 12, 122],⟨areaIndex (0,1,4),true,(341363/1000000)⟩⟩, .regular ⟨.polynomial 55,[42, 131, 12],⟨areaIndex (0,1,9),true,(84517/200000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 14, 10],⟨areaIndex (0,2,4),true,(301749/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 133, 56],⟨areaIndex (0,2,9),true,(360813/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 7, 111],⟨areaIndex (0,3,9),true,(93303/250000)⟩⟩, .regular ⟨.polynomial 56,[128, 12, 116],⟨areaIndex (1,3,4),true,(166373/500000)⟩⟩,
   .regular ⟨.polynomial 24,[128, 11, 55],⟨areaIndex (1,4,5),true,(80303/250000)⟩⟩, .regular ⟨.polynomial 25,[125, 13, 118],⟨areaIndex (2,3,4),true,(20433/62500)⟩⟩,
   .regular ⟨.polynomial 26,[16, 123, 57],⟨areaIndex (2,4,5),true,(19877/62500)⟩⟩, .regular ⟨.polynomial 27,[23, 116, 11],⟨areaIndex (3,5,9),true,(196173/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(196173/500000)⟩, ⟨areaIndex (2,4,5),true,(19877/62500)⟩, ⟨areaIndex (2,3,4),true,(20433/62500)⟩,
   ⟨areaIndex (1,4,5),true,(80303/250000)⟩, ⟨areaIndex (1,3,4),true,(166373/500000)⟩, ⟨areaIndex (0,3,9),true,(93303/250000)⟩,
   ⟨areaIndex (0,2,9),true,(360813/1000000)⟩, ⟨areaIndex (0,2,4),true,(301749/1000000)⟩, ⟨areaIndex (0,1,9),true,(84517/200000)⟩,
   ⟨areaIndex (0,1,4),true,(341363/1000000)⟩, ⟨areaIndex (0,1,8),false,(652891/1000000)⟩, ⟨areaIndex (1,3,7),false,(576013/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [31, 11] ⟨areaIndex (1,3,9),true,(125361/1000000)⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,4,5),false,(42067/62500)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,4),false,(42623/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[117, 38, 23, 54, 9, 139, 130],⟨areaIndex (2,7,9),true,(187909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[118, 137, 31, 43, 10, 140, 131],⟨areaIndex (2,8,9),true,(121287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[119, 138, 32, 44, 151, 8, 127],⟨areaIndex (4,5,8),true,(127883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[16, 58, 51, 57, 152, 9, 0],⟨areaIndex (4,5,7),true,(136201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,3, true⟩,[119, 28, 147, 58, 51, 12],⟨areaIndex (0,3,7),true,(153067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[120, 29, 148, 59, 34, 12, 128],⟨areaIndex (3,4,7),true,(164159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[118, 5, 149, 28, 32, 50, 9],⟨areaIndex (3,5,7),true,(118601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[21, 129, 62, 143, 54, 2],⟨areaIndex (0,3,8),true,(1377/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[22, 130, 63, 144, 20, 37, 33],⟨areaIndex (0,4,8),true,(27187/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(27187/200000)⟩, ⟨areaIndex (0,3,8),true,(1377/10000)⟩, ⟨areaIndex (3,5,7),true,(118601/500000)⟩,
   ⟨areaIndex (3,4,7),true,(164159/1000000)⟩, ⟨areaIndex (0,3,7),true,(153067/1000000)⟩, ⟨areaIndex (4,5,7),true,(136201/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(127883/1000000)⟩, ⟨areaIndex (2,8,9),true,(121287/1000000)⟩, ⟨areaIndex (2,7,9),true,(187909/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(42623/62500)⟩, ⟨areaIndex (2,4,5),false,(42067/62500)⟩, ⟨areaIndex (1,3,9),true,(125361/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[23, 131, 64, 145, 54, 2],⟨areaIndex (3,5,8),true,(39007/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[24, 132, 65, 146, 16, 135, 6],⟨areaIndex (4,5,8),true,(6841/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 135, 30, 142, 152, 49, 146],⟨areaIndex (1,7,8),true,(69131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[81, 5, 140, 49, 172, 59, 170],⟨areaIndex (0,1,7),true,(155219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[14, 9, 141, 34, 11, 131, 28],⟨areaIndex (7,8,9),true,(21481/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[114, 132, 134, 138, 61, 26, 25],⟨areaIndex (0,1,8),true,(400281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[115, 133, 135, 139, 52, 36, 14],⟨areaIndex (2,7,8),true,(141993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[116, 134, 136, 140, 9, 12, 33],⟨areaIndex (5,7,8),true,(144791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[116, 32, 137, 7, 12, 163, 160],⟨areaIndex (0,7,8),true,(104023/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 140],⟨areaIndex (0,1,3),true,(703873/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 141],⟨areaIndex (0,2,3),true,(703873/1000000)⟩⟩, .regular ⟨.polynomial 33,[142, 3],⟨areaIndex (1,3,5),true,(744641/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(744641/1000000)⟩, ⟨areaIndex (0,2,3),true,(703873/1000000)⟩, ⟨areaIndex (0,1,3),true,(703873/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(104023/1000000)⟩, ⟨areaIndex (5,7,8),true,(144791/1000000)⟩, ⟨areaIndex (2,7,8),true,(141993/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(400281/1000000)⟩, ⟨areaIndex (7,8,9),true,(21481/200000)⟩, ⟨areaIndex (0,1,7),true,(155219/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(69131/500000)⟩, ⟨areaIndex (4,5,8),true,(6841/50000)⟩, ⟨areaIndex (3,5,8),true,(39007/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[143, 4],⟨areaIndex (2,3,5),true,(744641/1000000)⟩⟩, .regular ⟨.polynomial 35,[139, 9, 17],⟨areaIndex (1,3,7),false,(572193/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 166, 47],⟨areaIndex (0,1,9),true,(21159/50000)⟩⟩, .regular ⟨.polynomial 39,[16, 40, 144],⟨areaIndex (0,3,9),true,(94081/250000)⟩⟩,
   .regular ⟨.polynomial 40,[161, 13, 147],⟨areaIndex (1,3,7),true,(162131/500000)⟩⟩, .regular ⟨.polynomial 41,[157, 10, 148],⟨areaIndex (2,3,7),true,(327993/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[48, 155, 23],⟨areaIndex (2,4,5),true,(165417/500000)⟩⟩, .regular ⟨.polynomial 57,[156, 27, 45],⟨areaIndex (2,5,9),true,(102589/250000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 149, 44],⟨areaIndex (3,5,9),true,(199761/500000)⟩⟩, .regular ⟨.polynomial 44,[152, 150, 16],⟨areaIndex (3,7,9),true,(58681/200000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 174, 18, 6, 146],⟨areaIndex (0,3,7),true,(154417/1000000)⟩⟩, .regular ⟨.polynomial 1,[192, 162, 12, 171, 144],⟨areaIndex (1,2,3),true,(21357/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(21357/200000)⟩, ⟨areaIndex (0,3,7),true,(154417/1000000)⟩, ⟨areaIndex (3,7,9),true,(58681/200000)⟩,
   ⟨areaIndex (3,5,9),true,(199761/500000)⟩, ⟨areaIndex (2,5,9),true,(102589/250000)⟩, ⟨areaIndex (2,4,5),true,(165417/500000)⟩,
   ⟨areaIndex (2,3,7),true,(327993/1000000)⟩, ⟨areaIndex (1,3,7),true,(162131/500000)⟩, ⟨areaIndex (0,3,9),true,(94081/250000)⟩,
   ⟨areaIndex (0,1,9),true,(21159/50000)⟩, ⟨areaIndex (1,3,7),false,(572193/1000000)⟩, ⟨areaIndex (2,3,5),true,(744641/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[14, 155, 1, 169, 10],⟨areaIndex (0,3,8),true,(279/2000)⟩⟩, .regular ⟨.polynomial 47,[14, 159, 60, 39, 103],⟨areaIndex (0,3,4),true,(112301/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 157, 171, 28, 12],⟨areaIndex (3,5,8),true,(159581/1000000)⟩⟩, .regular ⟨.polynomial 49,[191, 161, 185, 14, 37],⟨areaIndex (0,3,5),true,(57869/500000)⟩⟩,
   .regular ⟨.polynomial 50,[42, 183, 162, 59, 9, 5, 106],⟨areaIndex (0,4,7),true,(100753/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 179, 9, 12, 168, 56, 107],⟨areaIndex (1,7,9),true,(99209/500000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 194, 182, 17, 14, 167, 140],⟨areaIndex (0,3,7),true,(39007/250000)⟩⟩, .regular ⟨.polynomial 51,[21, 168, 3, 181, 198, 13, 147],⟨areaIndex (0,2,7),true,(3383/31250)⟩⟩,
   .regular ⟨.polynomial 52,[201, 35, 8, 3, 21, 176, 158],⟨areaIndex (2,4,7),true,(3247/31250)⟩⟩, .regular ⟨.polynomial 53,[23, 160, 44, 33, 18, 166, 152],⟨areaIndex (1,4,8),true,(156347/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 161, 14, 167, 173, 32, 142],⟨areaIndex (2,4,8),true,(146501/1000000)⟩⟩, .regular ⟨.polynomial 13,[204, 37, 11, 190, 25, 172, 158],⟨areaIndex (1,5,7),true,(21673/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(21673/200000)⟩, ⟨areaIndex (2,4,8),true,(146501/1000000)⟩, ⟨areaIndex (1,4,8),true,(156347/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(3247/31250)⟩, ⟨areaIndex (0,2,7),true,(3383/31250)⟩, ⟨areaIndex (0,3,7),true,(39007/250000)⟩,
   ⟨areaIndex (1,7,9),true,(99209/500000)⟩, ⟨areaIndex (0,4,7),true,(100753/1000000)⟩, ⟨areaIndex (0,3,5),true,(57869/500000)⟩,
   ⟨areaIndex (3,5,8),true,(159581/1000000)⟩, ⟨areaIndex (0,3,4),true,(112301/1000000)⟩, ⟨areaIndex (0,3,8),true,(279/2000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[24, 188, 8, 6, 203, 14, 162],⟨areaIndex (5,7,9),true,(33931/250000)⟩⟩, .regular ⟨.polynomial 15,[26, 164, 11, 44, 56, 166, 46],⟨areaIndex (0,8,9),true,(157109/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[172, 45, 19, 167, 25, 165, 47],⟨areaIndex (5,8,9),true,(81601/500000)⟩⟩, .regular ⟨.polynomial 17,[165, 35, 8],⟨areaIndex (1,3,7),false,(35577/62500)⟩⟩,
   .regular ⟨.polynomial 18,[166, 15, 185],⟨areaIndex (0,1,8),false,(647979/1000000)⟩⟩, .regular ⟨.polynomial 54,[37, 12, 185],⟨areaIndex (0,1,4),true,(87243/250000)⟩⟩,
   .regular ⟨.polynomial 55,[38, 194, 12],⟨areaIndex (0,1,9),true,(446637/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 14, 10],⟨areaIndex (0,2,4),true,(312913/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 196, 52],⟨areaIndex (0,2,9),true,(77833/200000)⟩⟩, .regular ⟨.polynomial 23,[20, 7, 174],⟨areaIndex (0,3,9),true,(389609/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[191, 12, 179],⟨areaIndex (1,3,4),true,(342347/1000000)⟩⟩, .regular ⟨.polynomial 24,[191, 11, 52],⟨areaIndex (1,4,5),true,(168783/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(168783/500000)⟩, ⟨areaIndex (1,3,4),true,(342347/1000000)⟩, ⟨areaIndex (0,3,9),true,(389609/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(77833/200000)⟩, ⟨areaIndex (0,2,4),true,(312913/1000000)⟩, ⟨areaIndex (0,1,9),true,(446637/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(87243/250000)⟩, ⟨areaIndex (0,1,8),false,(647979/1000000)⟩, ⟨areaIndex (1,3,7),false,(35577/62500)⟩,
   ⟨areaIndex (5,8,9),true,(81601/500000)⟩, ⟨areaIndex (0,8,9),true,(157109/1000000)⟩, ⟨areaIndex (5,7,9),true,(33931/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[188, 13, 181],⟨areaIndex (2,3,4),true,(332501/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 186, 54],⟨areaIndex (2,4,5),true,(66621/200000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 179, 11],⟨areaIndex (3,5,9),true,(415783/1000000)⟩⟩, .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [29, 11] ⟨areaIndex (1,3,9),true,(4067/31250)⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,4,5),false,(667499/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,4),false,(133379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[180, 37, 23, 50, 9, 202, 193],⟨areaIndex (2,7,9),true,(202071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[181, 200, 30, 49, 10, 203, 194],⟨areaIndex (2,8,9),true,(62141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[15, 53, 47, 52, 214, 8, 54],⟨areaIndex (4,5,7),true,(71379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,3, true⟩,[181, 27, 209, 53, 47, 11],⟨areaIndex (0,3,7),true,(39247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[182, 28, 210, 54, 32, 11, 190],⟨areaIndex (3,4,7),true,(6849/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[180, 4, 211, 27, 31, 46, 8],⟨areaIndex (3,5,7),true,(123409/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(123409/500000)⟩, ⟨areaIndex (3,4,7),true,(6849/40000)⟩, ⟨areaIndex (0,3,7),true,(39247/250000)⟩,
   ⟨areaIndex (4,5,7),true,(71379/500000)⟩, ⟨areaIndex (2,8,9),true,(62141/500000)⟩, ⟨areaIndex (2,7,9),true,(202071/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(133379/200000)⟩, ⟨areaIndex (2,4,5),false,(667499/1000000)⟩, ⟨areaIndex (1,3,9),true,(4067/31250)⟩,
   ⟨areaIndex (3,5,9),true,(415783/1000000)⟩, ⟨areaIndex (2,4,5),true,(66621/200000)⟩, ⟨areaIndex (2,3,4),true,(332501/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[20, 191, 57, 205, 18, 34, 31],⟨areaIndex (0,4,8),true,(144111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[21, 192, 58, 206, 13, 195, 4],⟨areaIndex (4,5,8),true,(70543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 195, 27, 202, 212, 45, 206],⟨areaIndex (1,7,8),true,(71901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[141, 3, 200, 45, 232, 53, 230],⟨areaIndex (0,1,7),true,(38909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[142, 4, 201, 46, 142],⟨areaIndex (2,3,7),false,(283591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 196, 58, 205, 54, 7],⟨areaIndex (0,3,8),true,(70577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 197, 59, 206, 53, 6],⟨areaIndex (3,5,8),true,(20321/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[14, 10, 204, 34, 11, 194, 28],⟨areaIndex (7,8,9),true,(55309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[177, 195, 197, 201, 58, 26, 25],⟨areaIndex (0,1,8),true,(204809/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[178, 196, 198, 202, 51, 36, 14],⟨areaIndex (2,7,8),true,(9193/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[179, 197, 199, 203, 10, 13, 33],⟨areaIndex (5,7,8),true,(151553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[179, 32, 200, 4, 13, 226, 223],⟨areaIndex (0,7,8),true,(52867/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(52867/500000)⟩, ⟨areaIndex (5,7,8),true,(151553/1000000)⟩, ⟨areaIndex (2,7,8),true,(9193/62500)⟩,
   ⟨areaIndex (0,1,8),true,(204809/500000)⟩, ⟨areaIndex (7,8,9),true,(55309/500000)⟩, ⟨areaIndex (3,5,8),true,(20321/125000)⟩,
   ⟨areaIndex (0,3,8),true,(70577/500000)⟩, ⟨areaIndex (2,3,7),false,(283591/500000)⟩, ⟨areaIndex (0,1,7),true,(38909/250000)⟩,
   ⟨areaIndex (1,7,8),true,(71901/500000)⟩, ⟨areaIndex (4,5,8),true,(70543/500000)⟩, ⟨areaIndex (0,4,8),true,(144111/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[0, 203],⟨areaIndex (0,1,3),true,(44099/62500)⟩⟩, .regular ⟨.polynomial 32,[1, 204],⟨areaIndex (0,2,3),true,(44099/62500)⟩⟩,
   .regular ⟨.polynomial 33,[205, 3],⟨areaIndex (1,3,5),true,(751403/1000000)⟩⟩, .regular ⟨.polynomial 34,[206, 4],⟨areaIndex (2,3,5),true,(751403/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 228, 46],⟨areaIndex (0,1,9),true,(223527/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 39, 206],⟨areaIndex (0,3,9),true,(391263/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[223, 15, 209],⟨areaIndex (1,3,7),true,(164901/500000)⟩⟩, .regular ⟨.polynomial 41,[219, 9, 210],⟨areaIndex (2,3,7),true,(10409/31250)⟩⟩,
   .regular ⟨.polynomial 42,[47, 217, 23],⟨areaIndex (2,4,5),true,(169831/500000)⟩⟩, .regular ⟨.polynomial 57,[218, 26, 44],⟨areaIndex (2,5,9),true,(86159/200000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 211, 43],⟨areaIndex (3,5,9),true,(41877/100000)⟩⟩, .regular ⟨.polynomial 44,[214, 212, 15],⟨areaIndex (3,7,9),true,(148309/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(148309/500000)⟩, ⟨areaIndex (3,5,9),true,(41877/100000)⟩, ⟨areaIndex (2,5,9),true,(86159/200000)⟩,
   ⟨areaIndex (2,4,5),true,(169831/500000)⟩, ⟨areaIndex (2,3,7),true,(10409/31250)⟩, ⟨areaIndex (1,3,7),true,(164901/500000)⟩,
   ⟨areaIndex (0,3,9),true,(391263/1000000)⟩, ⟨areaIndex (0,1,9),true,(223527/500000)⟩, ⟨areaIndex (2,3,5),true,(751403/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(751403/1000000)⟩, ⟨areaIndex (0,2,3),true,(44099/62500)⟩, ⟨areaIndex (0,1,3),true,(44099/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[11, 236, 20, 6, 208],⟨areaIndex (0,3,7),true,(157709/1000000)⟩⟩, .regular ⟨.polynomial 1,[254, 224, 11, 233, 206],⟨areaIndex (1,2,3),true,(53507/500000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 220, 58, 37, 164],⟨areaIndex (0,3,4),true,(14347/125000)⟩⟩, .regular ⟨.polynomial 60,[13, 218, 2, 227, 22],⟨areaIndex (0,3,8),true,(8847/62500)⟩⟩,
   .regular ⟨.polynomial 61,[12, 219, 228, 28, 23],⟨areaIndex (3,5,8),true,(40919/250000)⟩⟩, .regular ⟨.polynomial 49,[253, 223, 247, 13, 36],⟨areaIndex (0,3,5),true,(117647/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[41, 245, 224, 58, 9, 5, 168],⟨areaIndex (0,4,7),true,(104253/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 241, 9, 12, 230, 55, 169],⟨areaIndex (1,7,9),true,(42139/200000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 256, 244, 16, 14, 229, 202],⟨areaIndex (0,3,7),true,(19847/125000)⟩⟩, .regular ⟨.polynomial 51,[20, 230, 3, 243, 260, 13, 209],⟨areaIndex (0,2,7),true,(54539/500000)⟩⟩,
   .regular ⟨.polynomial 52,[263, 35, 8, 3, 20, 238, 220],⟨areaIndex (2,4,7),true,(105283/1000000)⟩⟩, .regular ⟨.polynomial 53,[22, 222, 43, 34, 18, 228, 214],⟨areaIndex (1,4,8),true,(161599/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(161599/1000000)⟩, ⟨areaIndex (2,4,7),true,(105283/1000000)⟩, ⟨areaIndex (0,2,7),true,(54539/500000)⟩,
   ⟨areaIndex (0,3,7),true,(19847/125000)⟩, ⟨areaIndex (1,7,9),true,(42139/200000)⟩, ⟨areaIndex (0,4,7),true,(104253/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(117647/1000000)⟩, ⟨areaIndex (3,5,8),true,(40919/250000)⟩, ⟨areaIndex (0,3,8),true,(8847/62500)⟩,
   ⟨areaIndex (0,3,4),true,(14347/125000)⟩, ⟨areaIndex (1,2,3),true,(53507/500000)⟩, ⟨areaIndex (0,3,7),true,(157709/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 59,[20, 223, 14, 229, 235, 34, 204],⟨areaIndex (2,4,8),true,(15007/100000)⟩⟩, .regular ⟨.polynomial 13,[266, 37, 11, 252, 24, 234, 220],⟨areaIndex (1,5,7),true,(2739/25000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 250, 8, 6, 265, 14, 224],⟨areaIndex (5,7,9),true,(138849/1000000)⟩⟩, .regular ⟨.polynomial 15,[25, 226, 12, 43, 55, 228, 45],⟨areaIndex (0,8,9),true,(163421/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[234, 44, 19, 229, 24, 227, 46],⟨areaIndex (5,8,9),true,(84741/500000)⟩⟩, .regular ⟨.polynomial 17,[227, 37, 8],⟨areaIndex (1,3,7),false,(566067/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[228, 14, 247],⟨areaIndex (0,1,8),false,(645927/1000000)⟩⟩, .regular ⟨.polynomial 54,[39, 12, 247],⟨areaIndex (0,1,4),true,(352889/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 256, 12],⟨areaIndex (0,1,9),true,(459331/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 257, 50],⟨areaIndex (0,2,9),true,(404149/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 6, 235],⟨areaIndex (0,3,9),true,(397973/1000000)⟩⟩, .regular ⟨.polynomial 56,[252, 11, 240],⟨areaIndex (1,3,4),true,(347599/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(347599/1000000)⟩, ⟨areaIndex (0,3,9),true,(397973/1000000)⟩, ⟨areaIndex (0,2,9),true,(404149/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(459331/1000000)⟩, ⟨areaIndex (0,1,4),true,(352889/1000000)⟩, ⟨areaIndex (0,1,8),false,(645927/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(566067/1000000)⟩, ⟨areaIndex (5,8,9),true,(84741/500000)⟩, ⟨areaIndex (0,8,9),true,(163421/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(138849/1000000)⟩, ⟨areaIndex (1,5,7),true,(2739/25000)⟩, ⟨areaIndex (2,4,8),true,(15007/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[252, 10, 51],⟨areaIndex (1,4,5),true,(172659/500000)⟩⟩, .regular ⟨.polynomial 25,[249, 12, 242],⟨areaIndex (2,3,4),true,(33607/100000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 247, 53],⟨areaIndex (2,4,5),true,(341041/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 240, 10],⟨areaIndex (3,5,9),true,(213079/500000)⟩⟩,
   .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [28, 10] ⟨areaIndex (1,3,9),true,(132487/1000000)⟩, .regular ⟨.polynomial 62,[27],⟨areaIndex (1,2,5),true,(53507/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(66393/100000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(658959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[242, 37, 23, 52, 10, 264, 255],⟨areaIndex (2,7,9),true,(209547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[243, 262, 29, 48, 281, 3, 195],⟨areaIndex (2,5,8),false,(159589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[244, 263, 30, 49, 12, 266, 257],⟨areaIndex (2,8,9),true,(15733/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[16, 56, 47, 55, 277, 10, 57],⟨areaIndex (4,5,7),true,(145889/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(145889/1000000)⟩, ⟨areaIndex (2,8,9),true,(15733/125000)⟩, ⟨areaIndex (2,5,8),false,(159589/250000)⟩,
   ⟨areaIndex (2,7,9),true,(209547/1000000)⟩, ⟨areaIndex (2,3,4),false,(658959/1000000)⟩, ⟨areaIndex (2,4,5),false,(66393/100000)⟩,
   ⟨areaIndex (1,2,5),true,(53507/500000)⟩, ⟨areaIndex (1,3,9),true,(132487/1000000)⟩, ⟨areaIndex (3,5,9),true,(213079/500000)⟩,
   ⟨areaIndex (2,4,5),true,(341041/1000000)⟩, ⟨areaIndex (2,3,4),true,(33607/100000)⟩, ⟨areaIndex (1,4,5),true,(172659/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,0,3, true⟩,[244, 28, 272, 56, 47, 13],⟨areaIndex (0,3,7),true,(159011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[245, 29, 273, 57, 34, 13, 253],⟨areaIndex (3,4,7),true,(173629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[243, 5, 274, 28, 32, 46, 10],⟨areaIndex (3,5,7),true,(251063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[21, 254, 60, 268, 19, 36, 32],⟨areaIndex (0,4,8),true,(5911/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[22, 255, 61, 269, 15, 258, 4],⟨areaIndex (4,5,8),true,(71571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 258, 28, 265, 275, 46, 269],⟨areaIndex (1,7,8),true,(9183/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[204, 3, 263, 46, 295, 53, 293],⟨areaIndex (0,1,7),true,(155811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[205, 4, 264, 47, 205],⟨areaIndex (2,3,7),false,(562937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 259, 58, 268, 54, 7],⟨areaIndex (0,3,8),true,(28567/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 260, 59, 269, 53, 6],⟨areaIndex (3,5,8),true,(41403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[15, 10, 267, 35, 11, 257, 29],⟨areaIndex (7,8,9),true,(112349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[240, 258, 260, 264, 58, 27, 26],⟨areaIndex (0,1,8),true,(25901/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(25901/62500)⟩, ⟨areaIndex (7,8,9),true,(112349/1000000)⟩, ⟨areaIndex (3,5,8),true,(41403/250000)⟩,
   ⟨areaIndex (0,3,8),true,(28567/200000)⟩, ⟨areaIndex (2,3,7),false,(562937/1000000)⟩, ⟨areaIndex (0,1,7),true,(155811/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(9183/62500)⟩, ⟨areaIndex (4,5,8),true,(71571/500000)⟩, ⟨areaIndex (0,4,8),true,(5911/40000)⟩,
   ⟨areaIndex (3,5,7),true,(251063/1000000)⟩, ⟨areaIndex (3,4,7),true,(173629/1000000)⟩, ⟨areaIndex (0,3,7),true,(159011/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[241, 259, 261, 265, 52, 37, 15],⟨areaIndex (2,7,8),true,(74891/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[242, 260, 262, 266, 10, 13, 34],⟨areaIndex (5,7,8),true,(154829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[242, 33, 263, 4, 13, 289, 286],⟨areaIndex (0,7,8),true,(53321/500000)⟩⟩, .regular ⟨.polynomial 31,[0, 266],⟨areaIndex (0,1,3),true,(176623/250000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 267],⟨areaIndex (0,2,3),true,(176623/250000)⟩⟩, .regular ⟨.polynomial 33,[268, 3],⟨areaIndex (1,3,5),true,(754679/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[269, 4],⟨areaIndex (2,3,5),true,(754679/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 291, 47],⟨areaIndex (0,1,9),true,(229753/500000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 40, 269],⟨areaIndex (0,3,9),true,(49907/125000)⟩⟩, .regular ⟨.polynomial 40,[286, 15, 272],⟨areaIndex (1,3,7),true,(5202/15625)⟩⟩,
   .regular ⟨.polynomial 41,[282, 9, 273],⟨areaIndex (2,3,7),true,(167891/500000)⟩⟩, .regular ⟨.polynomial 42,[48, 280, 23],⟨areaIndex (2,4,5),true,(86043/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(86043/250000)⟩, ⟨areaIndex (2,3,7),true,(167891/500000)⟩, ⟨areaIndex (1,3,7),true,(5202/15625)⟩,
   ⟨areaIndex (0,3,9),true,(49907/125000)⟩, ⟨areaIndex (0,1,9),true,(229753/500000)⟩, ⟨areaIndex (2,3,5),true,(754679/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(754679/1000000)⟩, ⟨areaIndex (0,2,3),true,(176623/250000)⟩, ⟨areaIndex (0,1,3),true,(176623/250000)⟩,
   ⟨areaIndex (0,7,8),true,(53321/500000)⟩, ⟨areaIndex (5,7,8),true,(154829/1000000)⟩, ⟨areaIndex (2,7,8),true,(74891/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 57,[281, 27, 45],⟨areaIndex (2,5,9),true,(110349/250000)⟩⟩, .regular ⟨.polynomial 43,[15, 274, 44],⟨areaIndex (3,5,9),true,(214047/500000)⟩⟩,
   .regular ⟨.polynomial 44,[277, 275, 15],⟨areaIndex (3,7,9),true,(298349/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 299, 20, 6, 271],⟨areaIndex (0,3,7),true,(39863/250000)⟩⟩,
   .regular ⟨.polynomial 1,[317, 287, 11, 296, 269],⟨areaIndex (1,2,3),true,(1674/15625)⟩⟩, .regular ⟨.polynomial 47,[12, 283, 59, 39, 227],⟨areaIndex (0,3,4),true,(1813/15625)⟩⟩,
   .regular ⟨.polynomial 60,[13, 281, 2, 290, 22],⟨areaIndex (0,3,8),true,(71529/500000)⟩⟩, .regular ⟨.polynomial 61,[12, 282, 291, 28, 23],⟨areaIndex (3,5,8),true,(166153/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[316, 286, 310, 13, 37],⟨areaIndex (0,3,5),true,(59369/500000)⟩⟩, .regular ⟨.polynomial 50,[43, 308, 287, 59, 9, 5, 231],⟨areaIndex (0,4,7),true,(106149/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 304, 9, 12, 293, 56, 232],⟨areaIndex (1,7,9),true,(217149/1000000)⟩⟩, .regular ⟨.polynomial 63,[286, 319, 20, 16, 4, 292, 37],⟨areaIndex (0,3,7),true,(32093/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(32093/200000)⟩, ⟨areaIndex (1,7,9),true,(217149/1000000)⟩, ⟨areaIndex (0,4,7),true,(106149/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(59369/500000)⟩, ⟨areaIndex (3,5,8),true,(166153/1000000)⟩, ⟨areaIndex (0,3,8),true,(71529/500000)⟩,
   ⟨areaIndex (0,3,4),true,(1813/15625)⟩, ⟨areaIndex (1,2,3),true,(1674/15625)⟩, ⟨areaIndex (0,3,7),true,(39863/250000)⟩,
   ⟨areaIndex (3,7,9),true,(298349/1000000)⟩, ⟨areaIndex (3,5,9),true,(214047/500000)⟩, ⟨areaIndex (2,5,9),true,(110349/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 51,[20, 293, 3, 306, 323, 13, 272],⟨areaIndex (0,2,7),true,(109521/1000000)⟩⟩, .regular ⟨.polynomial 64,[8, 37, 18, 301, 43, 35, 273],⟨areaIndex (2,4,7),true,(105891/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 285, 45, 34, 18, 291, 277],⟨areaIndex (1,4,8),true,(164249/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 286, 14, 292, 298, 34, 267],⟨areaIndex (2,4,8),true,(151877/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[329, 37, 11, 315, 24, 297, 283],⟨areaIndex (1,5,7),true,(22021/200000)⟩⟩, .regular ⟨.polynomial 14,[23, 313, 8, 6, 328, 14, 287],⟨areaIndex (5,7,9),true,(140509/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[296, 43, 18, 291, 23, 289, 46],⟨areaIndex (5,8,9),true,(86423/500000)⟩⟩, .regular ⟨.polynomial 17,[289, 36, 7],⟨areaIndex (1,3,7),false,(564203/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[290, 13, 309],⟨areaIndex (0,1,8),false,(644421/1000000)⟩⟩, .regular ⟨.polynomial 54,[38, 11, 309],⟨areaIndex (0,1,4),true,(4437/12500)⟩⟩,
   .regular ⟨.polynomial 55,[39, 318, 11],⟨areaIndex (0,1,9),true,(11649/25000)⟩⟩, .regular ⟨.polynomial 20,[10, 13, 9],⟨areaIndex (0,2,4),true,(321561/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(321561/1000000)⟩, ⟨areaIndex (0,1,9),true,(11649/25000)⟩, ⟨areaIndex (0,1,4),true,(4437/12500)⟩,
   ⟨areaIndex (0,1,8),false,(644421/1000000)⟩, ⟨areaIndex (1,3,7),false,(564203/1000000)⟩, ⟨areaIndex (5,8,9),true,(86423/500000)⟩,
   ⟨areaIndex (5,7,9),true,(140509/1000000)⟩, ⟨areaIndex (1,5,7),true,(22021/200000)⟩, ⟨areaIndex (2,4,8),true,(151877/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(164249/1000000)⟩, ⟨areaIndex (2,4,7),true,(105891/1000000)⟩, ⟨areaIndex (0,2,7),true,(109521/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 22,[11, 320, 51],⟨areaIndex (0,2,9),true,(103017/250000)⟩⟩, .regular ⟨.polynomial 56,[314, 10, 302],⟨areaIndex (1,3,4),true,(350249/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[314, 9, 50],⟨areaIndex (1,4,5),true,(174497/500000)⟩⟩, .regular ⟨.polynomial 25,[311, 11, 304],⟨areaIndex (2,3,4),true,(337877/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 309, 52],⟨areaIndex (2,4,5),true,(17239/50000)⟩⟩, .regular ⟨.polynomial 27,[21, 302, 10],⟨areaIndex (3,5,9),true,(431999/1000000)⟩⟩,
   .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [27, 10] ⟨areaIndex (1,3,9),true,(33451/250000)⟩, .regular ⟨.polynomial 62,[26],⟨areaIndex (1,2,5),true,(1674/15625)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(662123/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(32761/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[304, 36, 22, 51, 9, 326, 317],⟨areaIndex (2,7,9),true,(106823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[305, 324, 28, 47, 343, 3, 257],⟨areaIndex (2,5,8),false,(318301/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(318301/500000)⟩, ⟨areaIndex (2,7,9),true,(106823/500000)⟩, ⟨areaIndex (2,3,4),false,(32761/50000)⟩,
   ⟨areaIndex (2,4,5),false,(662123/1000000)⟩, ⟨areaIndex (1,2,5),true,(1674/15625)⟩, ⟨areaIndex (1,3,9),true,(33451/250000)⟩,
   ⟨areaIndex (3,5,9),true,(431999/1000000)⟩, ⟨areaIndex (2,4,5),true,(17239/50000)⟩, ⟨areaIndex (2,3,4),true,(337877/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(174497/500000)⟩, ⟨areaIndex (1,3,4),true,(350249/1000000)⟩, ⟨areaIndex (0,2,9),true,(103017/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[306, 325, 29, 48, 11, 328, 319],⟨areaIndex (2,8,9),true,(126701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[16, 55, 46, 54, 339, 10, 56],⟨areaIndex (4,5,7),true,(73743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[306, 27, 334, 55, 32, 12, 314],⟨areaIndex (3,4,7),true,(87419/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[304, 4, 335, 26, 30, 44, 9],⟨areaIndex (3,5,7),true,(253393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[20, 315, 58, 329, 18, 34, 30],⟨areaIndex (0,4,8),true,(29947/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[21, 316, 59, 330, 14, 319, 3],⟨areaIndex (4,5,8),true,(144177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 319, 26, 326, 336, 44, 330],⟨areaIndex (1,7,8),true,(74307/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[265, 3, 324, 44, 356, 51, 354],⟨areaIndex (0,1,7),true,(2436/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[266, 4, 325, 45, 266],⟨areaIndex (2,3,7),false,(560607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[0, 320, 56, 329, 50, 5],⟨areaIndex (3,5,8),true,(16723/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[13, 8, 327, 32, 9, 317, 27],⟨areaIndex (7,8,9),true,(28319/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[300, 318, 320, 324, 55, 25, 24],⟨areaIndex (0,1,8),true,(416941/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(416941/1000000)⟩, ⟨areaIndex (7,8,9),true,(28319/250000)⟩, ⟨areaIndex (3,5,8),true,(16723/100000)⟩,
   ⟨areaIndex (2,3,7),false,(560607/1000000)⟩, ⟨areaIndex (0,1,7),true,(2436/15625)⟩, ⟨areaIndex (1,7,8),true,(74307/500000)⟩,
   ⟨areaIndex (4,5,8),true,(144177/1000000)⟩, ⟨areaIndex (0,4,8),true,(29947/200000)⟩, ⟨areaIndex (3,5,7),true,(253393/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(87419/500000)⟩, ⟨areaIndex (4,5,7),true,(73743/500000)⟩, ⟨areaIndex (2,8,9),true,(126701/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[301, 319, 321, 325, 49, 34, 13],⟨areaIndex (2,7,8),true,(151137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[302, 320, 322, 326, 9, 11, 31],⟨areaIndex (5,7,8),true,(156571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[302, 31, 323, 4, 38, 349, 346],⟨areaIndex (0,7,8),true,(107219/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 326],⟨areaIndex (0,1,3),true,(707069/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 327],⟨areaIndex (0,2,3),true,(707069/1000000)⟩⟩, .regular ⟨.polynomial 33,[328, 3],⟨areaIndex (1,3,5),true,(756421/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[329, 4],⟨areaIndex (2,3,5),true,(756421/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 351, 44],⟨areaIndex (0,1,9),true,(466053/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[345, 13, 331],⟨areaIndex (1,3,7),true,(167307/500000)⟩⟩, .regular ⟨.polynomial 41,[341, 8, 332],⟨areaIndex (2,3,7),true,(337137/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[44, 339, 20],⟨areaIndex (2,4,5),true,(346377/1000000)⟩⟩, .regular ⟨.polynomial 57,[340, 24, 41],⟨areaIndex (2,5,9),true,(89431/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(89431/200000)⟩, ⟨areaIndex (2,4,5),true,(346377/1000000)⟩, ⟨areaIndex (2,3,7),true,(337137/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(167307/500000)⟩, ⟨areaIndex (0,1,9),true,(466053/1000000)⟩, ⟨areaIndex (2,3,5),true,(756421/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(756421/1000000)⟩, ⟨areaIndex (0,2,3),true,(707069/1000000)⟩, ⟨areaIndex (0,1,3),true,(707069/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(107219/1000000)⟩, ⟨areaIndex (5,7,8),true,(156571/1000000)⟩, ⟨areaIndex (2,7,8),true,(151137/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[14, 333, 41],⟨areaIndex (3,5,9),true,(108269/250000)⟩⟩, .regular ⟨.polynomial 44,[336, 334, 14],⟨areaIndex (3,7,9),true,(74819/250000)⟩⟩,
   .regular ⟨.polynomial 1,[375, 345, 9, 354, 327],⟨areaIndex (1,2,3),true,(107213/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 341, 54, 35, 285],⟨areaIndex (0,3,4),true,(29183/250000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 339, 52, 348, 19],⟨areaIndex (0,3,8),true,(35979/250000)⟩⟩, .regular ⟨.polynomial 61,[10, 340, 349, 25, 20],⟨areaIndex (3,5,8),true,(167519/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[374, 344, 368, 11, 33],⟨areaIndex (0,3,5),true,(119307/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 363, 6, 23, 36, 366, 325],⟨areaIndex (0,3,7),true,(160601/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 367, 346, 55, 9, 0, 290],⟨areaIndex (0,4,7),true,(53603/500000)⟩⟩, .regular ⟨.polynomial 58,[8, 363, 9, 12, 352, 52, 291],⟨areaIndex (1,7,9),true,(220661/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[345, 378, 19, 15, 5, 351, 34],⟨areaIndex (0,3,7),true,(16201/100000)⟩⟩, .regular ⟨.polynomial 51,[19, 352, 4, 365, 382, 13, 331],⟨areaIndex (0,2,7),true,(27439/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(27439/250000)⟩, ⟨areaIndex (0,3,7),true,(16201/100000)⟩, ⟨areaIndex (1,7,9),true,(220661/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(53603/500000)⟩, ⟨areaIndex (0,3,7),true,(160601/1000000)⟩, ⟨areaIndex (0,3,5),true,(119307/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(167519/1000000)⟩, ⟨areaIndex (0,3,8),true,(35979/250000)⟩, ⟨areaIndex (0,3,4),true,(29183/250000)⟩,
   ⟨areaIndex (1,2,3),true,(107213/1000000)⟩, ⟨areaIndex (3,7,9),true,(74819/250000)⟩, ⟨areaIndex (3,5,9),true,(108269/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 64,[9, 34, 17, 360, 40, 33, 332],⟨areaIndex (2,4,7),true,(106393/1000000)⟩⟩, .regular ⟨.polynomial 53,[21, 344, 42, 32, 17, 350, 336],⟨areaIndex (1,4,8),true,(33137/200000)⟩⟩,
   .regular ⟨.polynomial 59,[19, 345, 14, 351, 357, 32, 326],⟨areaIndex (2,4,8),true,(30569/200000)⟩⟩, .regular ⟨.polynomial 13,[388, 35, 12, 374, 23, 356, 342],⟨areaIndex (1,5,7),true,(55207/500000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 372, 9, 6, 387, 14, 346],⟨areaIndex (5,7,9),true,(141407/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 348, 13, 40, 53, 350, 43],⟨areaIndex (0,8,9),true,(168573/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[356, 41, 19, 351, 23, 349, 44],⟨areaIndex (5,8,9),true,(174511/1000000)⟩⟩, .regular ⟨.polynomial 17,[349, 35, 8],⟨areaIndex (1,3,7),false,(112513/200000)⟩⟩,
   .regular ⟨.polynomial 18,[350, 15, 369],⟨areaIndex (0,1,8),false,(643563/1000000)⟩⟩, .regular ⟨.polynomial 54,[37, 12, 369],⟨areaIndex (0,1,4),true,(35611/100000)⟩⟩,
   .regular ⟨.polynomial 55,[38, 378, 12],⟨areaIndex (0,1,9),true,(93913/200000)⟩⟩, .regular ⟨.polynomial 20,[11, 14, 10],⟨areaIndex (0,2,4),true,(64671/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(64671/200000)⟩, ⟨areaIndex (0,1,9),true,(93913/200000)⟩, ⟨areaIndex (0,1,4),true,(35611/100000)⟩,
   ⟨areaIndex (0,1,8),false,(643563/1000000)⟩, ⟨areaIndex (1,3,7),false,(112513/200000)⟩, ⟨areaIndex (5,8,9),true,(174511/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(168573/1000000)⟩, ⟨areaIndex (5,7,9),true,(141407/1000000)⟩, ⟨areaIndex (1,5,7),true,(55207/500000)⟩,
   ⟨areaIndex (2,4,8),true,(30569/200000)⟩, ⟨areaIndex (1,4,8),true,(33137/200000)⟩, ⟨areaIndex (2,4,7),true,(106393/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 22,[12, 380, 49],⟨areaIndex (0,2,9),true,(208201/500000)⟩⟩, .regular ⟨.polynomial 56,[374, 11, 362],⟨areaIndex (1,3,4),true,(70337/200000)⟩⟩,
   .regular ⟨.polynomial 24,[374, 10, 48],⟨areaIndex (1,4,5),true,(3509/10000)⟩⟩, .regular ⟨.polynomial 25,[371, 12, 364],⟨areaIndex (2,3,4),true,(67769/200000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 369, 50],⟨areaIndex (2,4,5),true,(346879/1000000)⟩⟩, .regular ⟨.polynomial 27,[23, 362, 10],⟨areaIndex (3,5,9),true,(43503/100000)⟩⟩,
   .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [28, 10] ⟨areaIndex (1,3,9),true,(134699/1000000)⟩, .regular ⟨.polynomial 62,[28],⟨areaIndex (1,2,5),true,(107213/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(132231/200000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(653121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[364, 37, 23, 50, 9, 386, 377],⟨areaIndex (2,7,9),true,(6747/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[365, 384, 30, 47, 403, 3, 317],⟨areaIndex (2,5,8),false,(635601/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(635601/1000000)⟩, ⟨areaIndex (2,7,9),true,(6747/31250)⟩, ⟨areaIndex (2,3,4),false,(653121/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(132231/200000)⟩, ⟨areaIndex (1,2,5),true,(107213/1000000)⟩, ⟨areaIndex (1,3,9),true,(134699/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(43503/100000)⟩, ⟨areaIndex (2,4,5),true,(346879/1000000)⟩, ⟨areaIndex (2,3,4),true,(67769/200000)⟩,
   ⟨areaIndex (1,4,5),true,(3509/10000)⟩, ⟨areaIndex (1,3,4),true,(70337/200000)⟩, ⟨areaIndex (0,2,9),true,(208201/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[366, 385, 31, 48, 11, 388, 379],⟨areaIndex (2,8,9),true,(127159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[16, 54, 46, 53, 399, 10, 55],⟨areaIndex (4,5,7),true,(37091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[366, 28, 394, 54, 34, 12, 374],⟨areaIndex (3,4,7),true,(87753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[364, 4, 395, 27, 32, 44, 9],⟨areaIndex (3,5,7),true,(50923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[20, 375, 57, 389, 18, 36, 31],⟨areaIndex (0,4,8),true,(150869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[21, 376, 58, 390, 14, 379, 3],⟨areaIndex (4,5,8),true,(72393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 379, 27, 386, 396, 45, 390],⟨areaIndex (1,7,8),true,(149543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[325, 3, 384, 45, 416, 51, 414],⟨areaIndex (0,1,7),true,(38991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[326, 4, 385, 46, 326],⟨areaIndex (2,3,7),false,(111877/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 380, 56, 389, 52, 34],⟨areaIndex (0,3,8),true,(144487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 381, 57, 390, 51, 6],⟨areaIndex (3,5,8),true,(21011/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[14, 9, 388, 34, 10, 378, 28],⟨areaIndex (7,8,9),true,(56891/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(56891/500000)⟩, ⟨areaIndex (3,5,8),true,(21011/125000)⟩, ⟨areaIndex (0,3,8),true,(144487/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(111877/200000)⟩, ⟨areaIndex (0,1,7),true,(38991/250000)⟩, ⟨areaIndex (1,7,8),true,(149543/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(72393/500000)⟩, ⟨areaIndex (0,4,8),true,(150869/1000000)⟩, ⟨areaIndex (3,5,7),true,(50923/200000)⟩,
   ⟨areaIndex (3,4,7),true,(87753/500000)⟩, ⟨areaIndex (4,5,7),true,(37091/250000)⟩, ⟨areaIndex (2,8,9),true,(127159/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[361, 379, 381, 385, 56, 26, 25],⟨areaIndex (0,1,8),true,(52293/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[362, 380, 382, 386, 51, 36, 14],⟨areaIndex (2,7,8),true,(151989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[363, 381, 383, 387, 10, 12, 33],⟨areaIndex (5,7,8),true,(157509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[363, 32, 384, 4, 40, 410, 407],⟨areaIndex (0,7,8),true,(21537/200000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 387],⟨areaIndex (0,1,3),true,(141507/200000)⟩⟩, .regular ⟨.polynomial 32,[1, 388],⟨areaIndex (0,2,3),true,(141507/200000)⟩⟩,
   .regular ⟨.polynomial 33,[389, 3],⟨areaIndex (1,3,5),true,(757359/1000000)⟩⟩, .regular ⟨.polynomial 34,[390, 4],⟨areaIndex (2,3,5),true,(757359/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[386, 12, 59],⟨areaIndex (0,3,7),false,(389901/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 413, 47],⟨areaIndex (0,1,9),true,(3757/8000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 40, 391],⟨areaIndex (0,3,9),true,(20303/50000)⟩⟩, .regular ⟨.polynomial 40,[408, 16, 394],⟨areaIndex (1,3,7),true,(335543/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(335543/1000000)⟩, ⟨areaIndex (0,3,9),true,(20303/50000)⟩, ⟨areaIndex (0,1,9),true,(3757/8000)⟩,
   ⟨areaIndex (0,3,7),false,(389901/1000000)⟩, ⟨areaIndex (2,3,5),true,(757359/1000000)⟩, ⟨areaIndex (1,3,5),true,(757359/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(141507/200000)⟩, ⟨areaIndex (0,1,3),true,(141507/200000)⟩, ⟨areaIndex (0,7,8),true,(21537/200000)⟩,
   ⟨areaIndex (5,7,8),true,(157509/1000000)⟩, ⟨areaIndex (2,7,8),true,(151989/1000000)⟩, ⟨areaIndex (0,1,8),true,(52293/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[404, 10, 395],⟨areaIndex (2,3,7),true,(337989/1000000)⟩⟩, .regular ⟨.polynomial 42,[48, 402, 23],⟨areaIndex (2,4,5),true,(347757/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[403, 27, 45],⟨areaIndex (2,5,9),true,(450311/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 396, 44],⟨areaIndex (3,5,9),true,(435599/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[399, 397, 16],⟨areaIndex (3,7,9),true,(149891/500000)⟩⟩, .regular ⟨.polynomial 66,[58, 421, 6, 424, 8],⟨areaIndex (0,5,9),true,(125311/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[439, 409, 12, 418, 391],⟨areaIndex (1,2,3),true,(26819/250000)⟩⟩, .regular ⟨.polynomial 47,[13, 405, 60, 39, 349],⟨areaIndex (0,3,4),true,(117119/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 403, 57, 412, 23],⟨areaIndex (0,3,8),true,(28913/200000)⟩⟩, .regular ⟨.polynomial 61,[13, 404, 413, 29, 24],⟨areaIndex (3,5,8),true,(42061/250000)⟩⟩,
   .regular ⟨.polynomial 49,[438, 408, 432, 14, 37],⟨areaIndex (0,3,5),true,(119613/1000000)⟩⟩, .regular ⟨.polynomial 50,[43, 430, 409, 59, 9, 60, 353],⟨areaIndex (0,4,7),true,(54057/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(54057/500000)⟩, ⟨areaIndex (0,3,5),true,(119613/1000000)⟩, ⟨areaIndex (3,5,8),true,(42061/250000)⟩,
   ⟨areaIndex (0,3,8),true,(28913/200000)⟩, ⟨areaIndex (0,3,4),true,(117119/1000000)⟩, ⟨areaIndex (1,2,3),true,(26819/250000)⟩,
   ⟨areaIndex (0,5,9),true,(125311/1000000)⟩, ⟨areaIndex (3,7,9),true,(149891/500000)⟩, ⟨areaIndex (3,5,9),true,(435599/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(450311/1000000)⟩, ⟨areaIndex (2,4,5),true,(347757/1000000)⟩, ⟨areaIndex (2,3,7),true,(337989/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 67,[431, 41, 428, 17, 6, 12, 402],⟨areaIndex (5,7,9),true,(70989/500000)⟩⟩, .regular ⟨.polynomial 58,[9, 427, 10, 13, 416, 57, 355],⟨areaIndex (1,7,9),true,(222577/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[409, 442, 22, 18, 5, 415, 38],⟨areaIndex (0,3,7),true,(163073/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 416, 4, 429, 446, 14, 395],⟨areaIndex (0,2,7),true,(10991/100000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 38, 20, 424, 44, 37, 396],⟨areaIndex (2,4,7),true,(106673/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 408, 46, 36, 19, 414, 400],⟨areaIndex (1,4,8),true,(33307/200000)⟩⟩,
   .regular ⟨.polynomial 59,[22, 409, 15, 415, 421, 36, 390],⟨areaIndex (2,4,8),true,(76689/500000)⟩⟩, .regular ⟨.polynomial 13,[452, 39, 12, 438, 26, 420, 406],⟨areaIndex (1,5,7),true,(22119/200000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 411, 12, 43, 56, 413, 46],⟨areaIndex (0,8,9),true,(84797/500000)⟩⟩, .regular ⟨.polynomial 16,[419, 44, 19, 414, 25, 412, 47],⟨areaIndex (5,8,9),true,(175467/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[412, 38, 7],⟨areaIndex (1,3,7),false,(280721/500000)⟩⟩, .regular ⟨.polynomial 18,[413, 14, 432],⟨areaIndex (0,1,8),false,(321457/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(321457/500000)⟩, ⟨areaIndex (1,3,7),false,(280721/500000)⟩, ⟨areaIndex (5,8,9),true,(175467/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(84797/500000)⟩, ⟨areaIndex (1,5,7),true,(22119/200000)⟩, ⟨areaIndex (2,4,8),true,(76689/500000)⟩,
   ⟨areaIndex (1,4,8),true,(33307/200000)⟩, ⟨areaIndex (2,4,7),true,(106673/1000000)⟩, ⟨areaIndex (0,2,7),true,(10991/100000)⟩,
   ⟨areaIndex (0,3,7),true,(163073/1000000)⟩, ⟨areaIndex (1,7,9),true,(222577/1000000)⟩, ⟨areaIndex (5,7,9),true,(70989/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 54,[40, 12, 432],⟨areaIndex (0,1,4),true,(178539/500000)⟩⟩, .regular ⟨.polynomial 55,[41, 441, 11],⟨areaIndex (0,1,9),true,(471541/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 14, 9],⟨areaIndex (0,2,4),true,(324697/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 443, 52],⟨areaIndex (0,2,9),true,(209407/500000)⟩⟩,
   .regular ⟨.polynomial 56,[437, 10, 425],⟨areaIndex (1,3,4),true,(70507/200000)⟩⟩, .regular ⟨.polynomial 24,[437, 9, 51],⟨areaIndex (1,4,5),true,(351959/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[434, 11, 427],⟨areaIndex (2,3,4),true,(169689/500000)⟩⟩, .regular ⟨.polynomial 26,[14, 432, 53],⟨areaIndex (2,4,5),true,(348037/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 425, 10],⟨areaIndex (3,5,9),true,(436711/1000000)⟩⟩, .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [28, 10] ⟨areaIndex (1,3,9),true,(27051/200000)⟩,
   .regular ⟨.polynomial 62,[27],⟨areaIndex (1,2,5),true,(26819/250000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(330311/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(330311/500000)⟩, ⟨areaIndex (1,2,5),true,(26819/250000)⟩, ⟨areaIndex (1,3,9),true,(27051/200000)⟩,
   ⟨areaIndex (3,5,9),true,(436711/1000000)⟩, ⟨areaIndex (2,4,5),true,(348037/1000000)⟩, ⟨areaIndex (2,3,4),true,(169689/500000)⟩,
   ⟨areaIndex (1,4,5),true,(351959/1000000)⟩, ⟨areaIndex (1,3,4),true,(70507/200000)⟩, ⟨areaIndex (0,2,9),true,(209407/500000)⟩,
   ⟨areaIndex (0,2,4),true,(324697/1000000)⟩, ⟨areaIndex (0,1,9),true,(471541/1000000)⟩, ⟨areaIndex (0,1,4),true,(178539/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(651963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[427, 37, 22, 53, 9, 449, 440],⟨areaIndex (2,7,9),true,(43433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[428, 447, 29, 49, 466, 3, 380],⟨areaIndex (2,5,8),false,(634843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[429, 448, 30, 50, 11, 451, 442],⟨areaIndex (2,8,9),true,(127413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[16, 57, 48, 56, 462, 10, 58],⟨areaIndex (4,5,7),true,(148937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[429, 27, 457, 57, 33, 12, 437],⟨areaIndex (3,4,7),true,(43971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[427, 4, 458, 26, 31, 46, 9],⟨areaIndex (3,5,7),true,(127647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[20, 438, 60, 452, 18, 35, 31],⟨areaIndex (0,4,8),true,(18969/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[21, 439, 61, 453, 14, 442, 3],⟨areaIndex (4,5,8),true,(3629/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 442, 26, 449, 459, 45, 453],⟨areaIndex (1,7,8),true,(150059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[388, 3, 447, 45, 479, 53, 477],⟨areaIndex (0,1,7),true,(156011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[389, 4, 448, 46, 389],⟨areaIndex (2,3,7),false,(279353/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(279353/500000)⟩, ⟨areaIndex (0,1,7),true,(156011/1000000)⟩, ⟨areaIndex (1,7,8),true,(150059/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(3629/25000)⟩, ⟨areaIndex (0,4,8),true,(18969/125000)⟩, ⟨areaIndex (3,5,7),true,(127647/500000)⟩,
   ⟨areaIndex (3,4,7),true,(43971/250000)⟩, ⟨areaIndex (4,5,7),true,(148937/1000000)⟩, ⟨areaIndex (2,8,9),true,(127413/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(634843/1000000)⟩, ⟨areaIndex (2,7,9),true,(43433/200000)⟩, ⟨areaIndex (2,3,4),false,(651963/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 443, 58, 452, 54, 33],⟨areaIndex (0,3,8),true,(144917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 444, 59, 453, 53, 6],⟨areaIndex (3,5,8),true,(84281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[14, 9, 451, 33, 10, 441, 28],⟨areaIndex (7,8,9),true,(57037/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[424, 442, 444, 448, 58, 26, 25],⟨areaIndex (0,1,8),true,(419379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[425, 443, 445, 449, 51, 35, 14],⟨areaIndex (2,7,8),true,(152477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[426, 444, 446, 450, 10, 12, 40],⟨areaIndex (5,7,8),true,(31619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[426, 32, 447, 4, 39, 473, 470],⟨areaIndex (0,7,8),true,(107993/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 450],⟨areaIndex (0,1,3),true,(707843/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 451],⟨areaIndex (0,2,3),true,(707843/1000000)⟩⟩, .regular ⟨.polynomial 33,[452, 3],⟨areaIndex (1,3,5),true,(151589/200000)⟩⟩,
   .regular ⟨.polynomial 34,[453, 4],⟨areaIndex (2,3,5),true,(151589/200000)⟩⟩, .regular ⟨.polynomial 35,[449, 12, 59],⟨areaIndex (0,3,7),false,(15557/40000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(15557/40000)⟩, ⟨areaIndex (2,3,5),true,(151589/200000)⟩, ⟨areaIndex (1,3,5),true,(151589/200000)⟩,
   ⟨areaIndex (0,2,3),true,(707843/1000000)⟩, ⟨areaIndex (0,1,3),true,(707843/1000000)⟩, ⟨areaIndex (0,7,8),true,(107993/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(31619/200000)⟩, ⟨areaIndex (2,7,8),true,(152477/1000000)⟩, ⟨areaIndex (0,1,8),true,(419379/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(57037/500000)⟩, ⟨areaIndex (3,5,8),true,(84281/500000)⟩, ⟨areaIndex (0,3,8),true,(144917/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 37,[13, 476, 46],⟨areaIndex (0,1,9),true,(117897/250000)⟩⟩, .regular ⟨.polynomial 39,[12, 40, 454],⟨areaIndex (0,3,9),true,(407511/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[471, 16, 457],⟨areaIndex (1,3,7),true,(336059/1000000)⟩⟩, .regular ⟨.polynomial 41,[467, 10, 458],⟨areaIndex (2,3,7),true,(338477/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[47, 465, 23],⟨areaIndex (2,4,5),true,(34861/100000)⟩⟩, .regular ⟨.polynomial 57,[466, 27, 52],⟨areaIndex (2,5,9),true,(452143/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 459, 44],⟨areaIndex (3,5,9),true,(437029/1000000)⟩⟩, .regular ⟨.polynomial 44,[462, 460, 16],⟨areaIndex (3,7,9),true,(150037/500000)⟩⟩,
   .regular ⟨.polynomial 66,[57, 484, 6, 487, 8],⟨areaIndex (0,5,9),true,(63023/500000)⟩⟩, .regular ⟨.polynomial 1,[502, 472, 12, 481, 454],⟨areaIndex (1,2,3),true,(107317/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 468, 59, 39, 412],⟨areaIndex (0,3,4),true,(23467/200000)⟩⟩, .regular ⟨.polynomial 60,[14, 466, 56, 475, 23],⟨areaIndex (0,3,8),true,(144969/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(144969/1000000)⟩, ⟨areaIndex (0,3,4),true,(23467/200000)⟩, ⟨areaIndex (1,2,3),true,(107317/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(63023/500000)⟩, ⟨areaIndex (3,7,9),true,(150037/500000)⟩, ⟨areaIndex (3,5,9),true,(437029/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(452143/1000000)⟩, ⟨areaIndex (2,4,5),true,(34861/100000)⟩, ⟨areaIndex (2,3,7),true,(338477/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(336059/1000000)⟩, ⟨areaIndex (0,3,9),true,(407511/1000000)⟩, ⟨areaIndex (0,1,9),true,(117897/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 68,[35, 444, 475, 470, 13],⟨areaIndex (3,4,9),false,(346987/500000)⟩⟩, .regular ⟨.polynomial 61,[14, 468, 477, 30, 25],⟨areaIndex (3,5,8),true,(168659/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[502, 472, 496, 15, 38],⟨areaIndex (0,3,5),true,(7487/62500)⟩⟩, .regular ⟨.polynomial 50,[44, 494, 473, 59, 10, 60, 417],⟨areaIndex (0,4,7),true,(54373/500000)⟩⟩,
   .regular ⟨.polynomial 67,[495, 42, 492, 18, 7, 13, 466],⟨areaIndex (5,7,9),true,(35613/250000)⟩⟩, .regular ⟨.polynomial 58,[10, 491, 11, 14, 480, 57, 419],⟨areaIndex (1,7,9),true,(223677/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[473, 506, 23, 19, 6, 479, 39],⟨areaIndex (0,3,7),true,(81897/500000)⟩⟩, .regular ⟨.polynomial 51,[23, 480, 4, 493, 510, 15, 459],⟨areaIndex (0,2,7),true,(55001/500000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 39, 21, 488, 45, 38, 460],⟨areaIndex (2,4,7),true,(106849/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 472, 47, 37, 20, 478, 464],⟨areaIndex (1,4,8),true,(167067/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 473, 16, 479, 485, 37, 454],⟨areaIndex (2,4,8),true,(30739/200000)⟩⟩, .regular ⟨.polynomial 13,[516, 40, 13, 502, 27, 484, 470],⟨areaIndex (1,5,7),true,(110701/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(110701/1000000)⟩, ⟨areaIndex (2,4,8),true,(30739/200000)⟩, ⟨areaIndex (1,4,8),true,(167067/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(106849/1000000)⟩, ⟨areaIndex (0,2,7),true,(55001/500000)⟩, ⟨areaIndex (0,3,7),true,(81897/500000)⟩,
   ⟨areaIndex (1,7,9),true,(223677/1000000)⟩, ⟨areaIndex (5,7,9),true,(35613/250000)⟩, ⟨areaIndex (0,4,7),true,(54373/500000)⟩,
   ⟨areaIndex (0,3,5),true,(7487/62500)⟩, ⟨areaIndex (3,5,8),true,(168659/1000000)⟩, ⟨areaIndex (3,4,9),false,(346987/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 15,[27, 475, 13, 44, 57, 477, 47],⟨areaIndex (0,8,9),true,(85109/500000)⟩⟩, .regular ⟨.polynomial 16,[483, 45, 20, 478, 26, 476, 48],⟨areaIndex (5,8,9),true,(8801/50000)⟩⟩,
   .regular ⟨.polynomial 17,[476, 39, 7],⟨areaIndex (1,3,7),false,(280337/500000)⟩⟩, .regular ⟨.polynomial 18,[477, 15, 496],⟨areaIndex (0,1,8),false,(64251/100000)⟩⟩,
   .regular ⟨.polynomial 54,[41, 12, 496],⟨areaIndex (0,1,4),true,(357757/1000000)⟩⟩, .regular ⟨.polynomial 55,[42, 505, 11],⟨areaIndex (0,1,9),true,(29543/62500)⟩⟩,
   .regular ⟨.polynomial 20,[10, 14, 9],⟨areaIndex (0,2,4),true,(325597/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 507, 53],⟨areaIndex (0,2,9),true,(420167/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 477, 508],⟨areaIndex (2,7,9),false,(245499/500000)⟩⟩, .regular ⟨.polynomial 56,[502, 11, 490],⟨areaIndex (1,3,4),true,(353067/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[502, 10, 53],⟨areaIndex (1,4,5),true,(176319/500000)⟩⟩, .regular ⟨.polynomial 25,[499, 12, 492],⟨areaIndex (2,3,4),true,(67939/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(67939/200000)⟩, ⟨areaIndex (1,4,5),true,(176319/500000)⟩, ⟨areaIndex (1,3,4),true,(353067/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(245499/500000)⟩, ⟨areaIndex (0,2,9),true,(420167/1000000)⟩, ⟨areaIndex (0,2,4),true,(325597/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(29543/62500)⟩, ⟨areaIndex (0,1,4),true,(357757/1000000)⟩, ⟨areaIndex (0,1,8),false,(64251/100000)⟩,
   ⟨areaIndex (1,3,7),false,(280337/500000)⟩, ⟨areaIndex (5,8,9),true,(8801/50000)⟩, ⟨areaIndex (0,8,9),true,(85109/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 26,[15, 497, 55],⟨areaIndex (2,4,5),true,(174393/500000)⟩⟩, .regular ⟨.polynomial 69,[498, 59, 20],⟨areaIndex (2,5,9),true,(452617/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 491, 12],⟨areaIndex (3,5,9),true,(437679/1000000)⟩⟩, .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [31, 12] ⟨areaIndex (1,3,9),true,(33903/250000)⟩,
   .regular ⟨.polynomial 62,[30],⟨areaIndex (1,2,5),true,(107317/1000000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (2,4,5),false,(132061/200000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,4),false,(325607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[493, 40, 24, 56, 11, 515, 506],⟨areaIndex (2,7,9),true,(13617/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[494, 513, 32, 52, 532, 3, 446],⟨areaIndex (2,5,8),false,(634371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[495, 514, 33, 53, 13, 517, 508],⟨areaIndex (2,8,9),true,(31889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[18, 60, 51, 59, 528, 11, 61],⟨areaIndex (4,5,7),true,(29861/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[495, 29, 523, 60, 36, 13, 503],⟨areaIndex (3,4,7),true,(22013/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(22013/125000)⟩, ⟨areaIndex (4,5,7),true,(29861/200000)⟩, ⟨areaIndex (2,8,9),true,(31889/250000)⟩,
   ⟨areaIndex (2,5,8),false,(634371/1000000)⟩, ⟨areaIndex (2,7,9),true,(13617/62500)⟩, ⟨areaIndex (2,3,4),false,(325607/500000)⟩,
   ⟨areaIndex (2,4,5),false,(132061/200000)⟩, ⟨areaIndex (1,2,5),true,(107317/1000000)⟩, ⟨areaIndex (1,3,9),true,(33903/250000)⟩,
   ⟨areaIndex (3,5,9),true,(437679/1000000)⟩, ⟨areaIndex (2,5,9),true,(452617/1000000)⟩, ⟨areaIndex (2,4,5),true,(174393/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[493, 4, 524, 28, 33, 49, 9],⟨areaIndex (3,5,7),true,(127847/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[22, 504, 63, 518, 20, 38, 33],⟨areaIndex (0,4,8),true,(38087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,9, true⟩,[23, 505, 64, 519, 20, 493, 526],⟨areaIndex (0,8,9),false,(427007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[24, 506, 65, 520, 16, 509, 4],⟨areaIndex (4,5,8),true,(72703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 509, 29, 516, 526, 49, 520],⟨areaIndex (1,7,8),true,(30073/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[455, 4, 514, 49, 546, 57, 544],⟨areaIndex (0,1,7),true,(156043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[456, 5, 515, 50, 456],⟨areaIndex (2,3,7),false,(279153/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 510, 62, 519, 58, 36],⟨areaIndex (0,3,8),true,(145193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[1, 511, 63, 520, 491, 23],⟨areaIndex (2,8,9),false,(408791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[2, 512, 64, 521, 58, 8],⟨areaIndex (3,5,8),true,(168847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[16, 11, 519, 37, 12, 509, 32],⟨areaIndex (7,8,9),true,(114247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[46, 510, 512, 516, 63, 30, 29],⟨areaIndex (0,1,8),true,(210037/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(210037/500000)⟩, ⟨areaIndex (7,8,9),true,(114247/1000000)⟩, ⟨areaIndex (3,5,8),true,(168847/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(408791/1000000)⟩, ⟨areaIndex (0,3,8),true,(145193/1000000)⟩, ⟨areaIndex (2,3,7),false,(279153/500000)⟩,
   ⟨areaIndex (0,1,7),true,(156043/1000000)⟩, ⟨areaIndex (1,7,8),true,(30073/200000)⟩, ⟨areaIndex (4,5,8),true,(72703/500000)⟩,
   ⟨areaIndex (0,8,9),false,(427007/1000000)⟩, ⟨areaIndex (0,4,8),true,(38087/250000)⟩, ⟨areaIndex (3,5,7),true,(127847/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[47, 511, 513, 517, 61, 23, 22],⟨areaIndex (2,5,8),true,(104383/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[48, 512, 514, 518, 57, 40, 17],⟨areaIndex (2,7,8),true,(152767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[49, 513, 515, 519, 13, 15, 45],⟨areaIndex (5,7,8),true,(79273/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[495, 37, 516, 5, 44, 542, 539],⟨areaIndex (0,7,8),true,(21639/200000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 519],⟨areaIndex (0,1,3),true,(141609/200000)⟩⟩, .regular ⟨.polynomial 32,[1, 520],⟨areaIndex (0,2,3),true,(141609/200000)⟩⟩,
   .regular ⟨.polynomial 33,[521, 3],⟨areaIndex (1,3,5),true,(189599/250000)⟩⟩, .regular ⟨.polynomial 34,[522, 4],⟨areaIndex (2,3,5),true,(189599/250000)⟩⟩,
   .regular ⟨.polynomial 35,[518, 14, 65],⟨areaIndex (0,3,7),false,(388377/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 545, 51],⟨areaIndex (0,1,9),true,(5909/12500)⟩⟩,
   .regular ⟨.polynomial 39,[14, 45, 523],⟨areaIndex (0,3,9),true,(408411/1000000)⟩⟩, .regular ⟨.polynomial 40,[540, 18, 526],⟨areaIndex (1,3,7),true,(67273/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(67273/200000)⟩, ⟨areaIndex (0,3,9),true,(408411/1000000)⟩, ⟨areaIndex (0,1,9),true,(5909/12500)⟩,
   ⟨areaIndex (0,3,7),false,(388377/1000000)⟩, ⟨areaIndex (2,3,5),true,(189599/250000)⟩, ⟨areaIndex (1,3,5),true,(189599/250000)⟩,
   ⟨areaIndex (0,2,3),true,(141609/200000)⟩, ⟨areaIndex (0,1,3),true,(141609/200000)⟩, ⟨areaIndex (0,7,8),true,(21639/200000)⟩,
   ⟨areaIndex (5,7,8),true,(79273/500000)⟩, ⟨areaIndex (2,7,8),true,(152767/1000000)⟩, ⟨areaIndex (2,5,8),true,(104383/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 41,[536, 10, 527],⟨areaIndex (2,3,7),true,(338767/1000000)⟩⟩, .regular ⟨.polynomial 42,[52, 534, 26],⟨areaIndex (2,4,5),true,(174577/500000)⟩⟩,
   .regular ⟨.polynomial 57,[535, 30, 57],⟨areaIndex (2,5,9),true,(113331/250000)⟩⟩, .regular ⟨.polynomial 43,[17, 528, 49],⟨areaIndex (3,5,9),true,(437867/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[531, 529, 17],⟨areaIndex (3,7,9),true,(300247/1000000)⟩⟩, .regular ⟨.polynomial 66,[62, 553, 6, 556, 8],⟨areaIndex (0,5,9),true,(63241/500000)⟩⟩,
   .regular ⟨.polynomial 1,[571, 541, 12, 550, 523],⟨areaIndex (1,2,3),true,(6709/62500)⟩⟩, .regular ⟨.polynomial 47,[13, 537, 64, 43, 481],⟨areaIndex (0,3,4),true,(23493/200000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 535, 61, 544, 25],⟨areaIndex (0,3,8),true,(72613/500000)⟩⟩, .regular ⟨.polynomial 68,[38, 513, 544, 539, 13],⟨areaIndex (3,4,9),false,(692751/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 537, 546, 33, 27],⟨areaIndex (3,5,8),true,(84461/500000)⟩⟩, .regular ⟨.polynomial 49,[571, 541, 565, 15, 41],⟨areaIndex (0,3,5),true,(59957/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(59957/500000)⟩, ⟨areaIndex (3,5,8),true,(84461/500000)⟩, ⟨areaIndex (3,4,9),false,(692751/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(72613/500000)⟩, ⟨areaIndex (0,3,4),true,(23493/200000)⟩, ⟨areaIndex (1,2,3),true,(6709/62500)⟩,
   ⟨areaIndex (0,5,9),true,(63241/500000)⟩, ⟨areaIndex (3,7,9),true,(300247/1000000)⟩, ⟨areaIndex (3,5,9),true,(437867/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(113331/250000)⟩, ⟨areaIndex (2,4,5),true,(174577/500000)⟩, ⟨areaIndex (2,3,7),true,(338767/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 50,[48, 563, 542, 64, 10, 65, 486],⟨areaIndex (0,4,7),true,(109163/1000000)⟩⟩, .regular ⟨.polynomial 67,[564, 45, 561, 18, 7, 13, 535],⟨areaIndex (5,7,9),true,(35687/250000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 560, 11, 14, 549, 62, 488],⟨areaIndex (1,7,9),true,(44873/200000)⟩⟩, .regular ⟨.polynomial 63,[542, 575, 23, 19, 6, 548, 42],⟨areaIndex (0,3,7),true,(10267/62500)⟩⟩,
   .regular ⟨.polynomial 51,[23, 549, 4, 562, 579, 15, 528],⟨areaIndex (0,2,7),true,(5503/50000)⟩⟩, .regular ⟨.polynomial 64,[10, 42, 21, 557, 48, 41, 529],⟨areaIndex (2,4,7),true,(106967/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 541, 50, 40, 20, 547, 533],⟨areaIndex (1,4,8),true,(167399/1000000)⟩⟩, .regular ⟨.polynomial 59,[23, 542, 16, 548, 554, 39, 523],⟨areaIndex (2,4,8),true,(38477/250000)⟩⟩,
   .regular ⟨.polynomial 13,[585, 43, 13, 571, 27, 553, 539],⟨areaIndex (1,5,7),true,(55383/500000)⟩⟩, .regular ⟨.polynomial 15,[27, 544, 13, 47, 62, 546, 50],⟨areaIndex (0,8,9),true,(85311/500000)⟩⟩,
   .regular ⟨.polynomial 16,[552, 48, 20, 547, 26, 545, 51],⟨areaIndex (5,8,9),true,(35277/200000)⟩⟩, .regular ⟨.polynomial 17,[545, 41, 7],⟨areaIndex (1,3,7),false,(140041/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(140041/250000)⟩, ⟨areaIndex (5,8,9),true,(35277/200000)⟩, ⟨areaIndex (0,8,9),true,(85311/500000)⟩,
   ⟨areaIndex (1,5,7),true,(55383/500000)⟩, ⟨areaIndex (2,4,8),true,(38477/250000)⟩, ⟨areaIndex (1,4,8),true,(167399/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(106967/1000000)⟩, ⟨areaIndex (0,2,7),true,(5503/50000)⟩, ⟨areaIndex (0,3,7),true,(10267/62500)⟩,
   ⟨areaIndex (1,7,9),true,(44873/200000)⟩, ⟨areaIndex (5,7,9),true,(35687/250000)⟩, ⟨areaIndex (0,4,7),true,(109163/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 18,[546, 15, 565],⟨areaIndex (0,1,8),false,(642253/1000000)⟩⟩, .regular ⟨.polynomial 54,[43, 12, 565],⟨areaIndex (0,1,4),true,(179103/500000)⟩⟩,
   .regular ⟨.polynomial 55,[44, 574, 11],⟨areaIndex (0,1,9),true,(7397/15625)⟩⟩, .regular ⟨.polynomial 20,[10, 14, 9],⟨areaIndex (0,2,4),true,(32619/100000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 576, 56],⟨areaIndex (0,2,9),true,(105233/250000)⟩⟩, .regular ⟨.polynomial 56,[570, 10, 558],⟨areaIndex (1,3,4),true,(353399/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[570, 9, 55],⟨areaIndex (1,4,5),true,(353071/1000000)⟩⟩, .regular ⟨.polynomial 25,[567, 11, 560],⟨areaIndex (2,3,4),true,(84977/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 565, 57],⟨areaIndex (2,4,5),true,(43659/125000)⟩⟩, .regular ⟨.polynomial 69,[566, 61, 19],⟨areaIndex (2,5,9),true,(22681/50000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 559, 11],⟨areaIndex (3,5,9),true,(438307/1000000)⟩⟩, .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [30, 11] ⟨areaIndex (1,3,9),true,(849/6250)⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(849/6250)⟩, ⟨areaIndex (3,5,9),true,(438307/1000000)⟩, ⟨areaIndex (2,5,9),true,(22681/50000)⟩,
   ⟨areaIndex (2,4,5),true,(43659/125000)⟩, ⟨areaIndex (2,3,4),true,(84977/250000)⟩, ⟨areaIndex (1,4,5),true,(353071/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(353399/1000000)⟩, ⟨areaIndex (0,2,9),true,(105233/250000)⟩, ⟨areaIndex (0,2,4),true,(32619/100000)⟩,
   ⟨areaIndex (0,1,9),true,(7397/15625)⟩, ⟨areaIndex (0,1,4),true,(179103/500000)⟩, ⟨areaIndex (0,1,8),false,(642253/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 62,[29],⟨areaIndex (1,2,5),true,(6709/62500)⟩⟩, .regular ⟨.polynomial 29,[41],⟨areaIndex (3,4,5),false,(60401/250000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (2,4,5),false,(165023/250000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (2,3,4),false,(81341/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[562, 40, 24, 58, 11, 584, 575],⟨areaIndex (2,7,9),true,(109139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[563, 582, 32, 53, 606, 560],⟨areaIndex (0,2,8),false,(640631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[564, 583, 33, 54, 602, 5, 516],⟨areaIndex (2,5,8),false,(63407/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[565, 584, 34, 55, 14, 587, 578],⟨areaIndex (2,8,9),true,(127637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[19, 63, 52, 62, 598, 13, 64],⟨areaIndex (4,5,7),true,(18693/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[565, 30, 593, 63, 37, 15, 573],⟨areaIndex (3,4,7),true,(176239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,8,9, false⟩,[4, 56, 54, 29, 67, 61],⟨areaIndex (7,8,9),false,(87643/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[564, 6, 595, 30, 35, 51, 12],⟨areaIndex (3,5,7),true,(255967/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(255967/1000000)⟩, ⟨areaIndex (7,8,9),false,(87643/250000)⟩, ⟨areaIndex (3,4,7),true,(176239/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(18693/125000)⟩, ⟨areaIndex (2,8,9),true,(127637/1000000)⟩, ⟨areaIndex (2,5,8),false,(63407/100000)⟩,
   ⟨areaIndex (0,2,8),false,(640631/1000000)⟩, ⟨areaIndex (2,7,9),true,(109139/500000)⟩, ⟨areaIndex (2,3,4),false,(81341/125000)⟩,
   ⟨areaIndex (2,4,5),false,(165023/250000)⟩, ⟨areaIndex (3,4,5),false,(60401/250000)⟩, ⟨areaIndex (1,2,5),true,(6709/62500)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[24, 575, 67, 589, 22, 40, 35],⟨areaIndex (0,4,8),true,(76369/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[25, 576, 68, 590, 596, 9, 31],⟨areaIndex (2,4,8),false,(200729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[26, 577, 69, 591, 19, 580, 5],⟨areaIndex (4,5,8),true,(29113/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 580, 31, 587, 597, 51, 591],⟨areaIndex (1,7,8),true,(150559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[526, 4, 585, 51, 617, 59, 615],⟨areaIndex (0,1,7),true,(4877/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[527, 5, 586, 52, 527],⟨areaIndex (2,3,7),false,(558033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[528, 43, 65, 590, 15, 16],⟨areaIndex (4,5,8),false,(399761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[1, 582, 65, 591, 61, 39],⟨areaIndex (0,3,8),true,(145377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[2, 583, 66, 592, 60, 8],⟨areaIndex (3,5,8),true,(3381/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[18, 12, 590, 39, 13, 580, 34],⟨areaIndex (7,8,9),true,(114359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, false⟩,[15, 67, 68, 591, 8, 3],⟨areaIndex (4,7,8),false,(342167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[49, 582, 584, 588, 66, 33, 32],⟨areaIndex (0,1,8),true,(105159/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(105159/250000)⟩, ⟨areaIndex (4,7,8),false,(342167/1000000)⟩, ⟨areaIndex (7,8,9),true,(114359/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(3381/20000)⟩, ⟨areaIndex (0,3,8),true,(145377/1000000)⟩, ⟨areaIndex (4,5,8),false,(399761/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(558033/1000000)⟩, ⟨areaIndex (0,1,7),true,(4877/31250)⟩, ⟨areaIndex (1,7,8),true,(150559/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(29113/200000)⟩, ⟨areaIndex (2,4,8),false,(200729/500000)⟩, ⟨areaIndex (0,4,8),true,(76369/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[50, 583, 585, 589, 64, 27, 26],⟨areaIndex (2,5,8),true,(104551/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[51, 584, 586, 590, 60, 43, 20],⟨areaIndex (2,7,8),true,(38257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[52, 585, 587, 591, 14, 17, 48],⟨areaIndex (5,7,8),true,(158859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[567, 40, 588, 6, 47, 614, 611],⟨areaIndex (0,7,8),true,(108329/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 591],⟨areaIndex (0,1,3),true,(708179/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 592],⟨areaIndex (0,2,3),true,(708179/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[593, 3],⟨areaIndex (1,3,5),true,(758709/1000000)⟩⟩, .regular ⟨.polynomial 34,[594, 4],⟨areaIndex (2,3,5),true,(758709/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[590, 15, 68],⟨areaIndex (0,3,7),false,(7761/20000)⟩⟩, .regular ⟨.polynomial 37,[16, 617, 54],⟨areaIndex (0,1,9),true,(473429/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[590, 17, 618],⟨areaIndex (1,7,9),false,(553131/1000000)⟩⟩, .regular ⟨.polynomial 38,[54, 619, 30],⟨areaIndex (0,2,9),true,(210669/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(210669/500000)⟩, ⟨areaIndex (1,7,9),false,(553131/1000000)⟩, ⟨areaIndex (0,1,9),true,(473429/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(7761/20000)⟩, ⟨areaIndex (2,3,5),true,(758709/1000000)⟩, ⟨areaIndex (1,3,5),true,(758709/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(708179/1000000)⟩, ⟨areaIndex (0,1,3),true,(708179/1000000)⟩, ⟨areaIndex (0,7,8),true,(108329/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(158859/1000000)⟩, ⟨areaIndex (2,7,8),true,(38257/250000)⟩, ⟨areaIndex (2,5,8),true,(104551/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 39,[16, 50, 597],⟨areaIndex (0,3,9),true,(408999/1000000)⟩⟩, .regular ⟨.polynomial 40,[614, 21, 600],⟨areaIndex (1,3,7),true,(336559/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[610, 12, 601],⟨areaIndex (2,3,7),true,(84757/250000)⟩⟩, .regular ⟨.polynomial 42,[57, 608, 30],⟨areaIndex (2,4,5),true,(349511/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[609, 35, 62],⟨areaIndex (2,5,9),true,(227013/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 602, 54],⟨areaIndex (3,5,9),true,(87687/200000)⟩⟩,
   .regular ⟨.polynomial 44,[605, 603, 20],⟨areaIndex (3,7,9),true,(300359/1000000)⟩⟩, .regular ⟨.polynomial 66,[67, 627, 6, 630, 10],⟨areaIndex (0,5,9),true,(126759/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[645, 615, 14, 624, 597],⟨areaIndex (1,2,3),true,(53681/500000)⟩⟩, .regular ⟨.polynomial 47,[15, 611, 69, 49, 555],⟨areaIndex (0,3,4),true,(7347/62500)⟩⟩,
   .regular ⟨.polynomial 60,[16, 609, 66, 618, 28],⟨areaIndex (0,3,8),true,(145399/1000000)⟩⟩, .regular ⟨.polynomial 68,[43, 587, 618, 613, 15],⟨areaIndex (3,4,9),false,(34597/50000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(34597/50000)⟩, ⟨areaIndex (0,3,8),true,(145399/1000000)⟩, ⟨areaIndex (0,3,4),true,(7347/62500)⟩,
   ⟨areaIndex (1,2,3),true,(53681/500000)⟩, ⟨areaIndex (0,5,9),true,(126759/1000000)⟩, ⟨areaIndex (3,7,9),true,(300359/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(87687/200000)⟩, ⟨areaIndex (2,5,9),true,(227013/500000)⟩, ⟨areaIndex (2,4,5),true,(349511/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(84757/250000)⟩, ⟨areaIndex (1,3,7),true,(336559/1000000)⟩, ⟨areaIndex (0,3,9),true,(408999/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 61,[16, 611, 620, 36, 30],⟨areaIndex (3,5,8),true,(84551/500000)⟩⟩, .regular ⟨.polynomial 49,[645, 615, 639, 17, 46],⟨areaIndex (0,3,5),true,(29999/250000)⟩⟩,
   .regular ⟨.polynomial 70,[598, 47, 49, 616, 18],⟨areaIndex (1,4,5),false,(422287/500000)⟩⟩, .regular ⟨.polynomial 71,[11, 9, 10, 617, 561],⟨areaIndex (4,5,9),true,(13469/62500)⟩⟩,
   .regular ⟨.polynomial 72,[56, 8, 618, 16, 12, 15, 562],⟨areaIndex (0,4,9),true,(248313/1000000)⟩⟩, .regular ⟨.polynomial 67,[640, 53, 637, 22, 9, 15, 611],⟨areaIndex (5,7,9),true,(142939/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 636, 13, 16, 625, 69, 564],⟨areaIndex (1,7,9),true,(224787/1000000)⟩⟩, .regular ⟨.polynomial 63,[618, 651, 27, 23, 8, 624, 48],⟨areaIndex (0,3,7),true,(164589/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[62, 15, 620, 55, 56, 16, 566],⟨areaIndex (1,4,9),true,(262269/1000000)⟩⟩, .regular ⟨.polynomial 51,[28, 626, 7, 639, 656, 18, 605],⟨areaIndex (0,2,7),true,(22021/200000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 49, 26, 634, 57, 48, 606],⟨areaIndex (2,4,7),true,(21409/200000)⟩⟩, .regular ⟨.polynomial 53,[30, 618, 59, 46, 25, 624, 610],⟨areaIndex (1,4,8),true,(167613/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(167613/1000000)⟩, ⟨areaIndex (2,4,7),true,(21409/200000)⟩, ⟨areaIndex (0,2,7),true,(22021/200000)⟩,
   ⟨areaIndex (1,4,9),true,(262269/1000000)⟩, ⟨areaIndex (0,3,7),true,(164589/1000000)⟩, ⟨areaIndex (1,7,9),true,(224787/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(142939/1000000)⟩, ⟨areaIndex (0,4,9),true,(248313/1000000)⟩, ⟨areaIndex (4,5,9),true,(13469/62500)⟩,
   ⟨areaIndex (1,4,5),false,(422287/500000)⟩, ⟨areaIndex (0,3,5),true,(29999/250000)⟩, ⟨areaIndex (3,5,8),true,(84551/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 59,[28, 619, 19, 625, 631, 45, 600],⟨areaIndex (2,4,8),true,(154041/1000000)⟩⟩, .regular ⟨.polynomial 13,[662, 49, 16, 648, 32, 630, 616],⟨areaIndex (1,5,7),true,(11081/100000)⟩⟩,
   .regular ⟨.polynomial 74,[66, 8, 628, 57, 22, 19, 572],⟨areaIndex (4,7,9),true,(47923/250000)⟩⟩, .regular ⟨.polynomial 15,[33, 622, 17, 55, 71, 624, 59],⟨areaIndex (0,8,9),true,(34177/200000)⟩⟩,
   .regular ⟨.polynomial 16,[630, 56, 24, 625, 32, 623, 60],⟨areaIndex (5,8,9),true,(11039/62500)⟩⟩, .regular ⟨.polynomial 17,[623, 48, 27],⟨areaIndex (0,3,7),false,(24241/62500)⟩⟩,
   .regular ⟨.polynomial 17,[624, 10, 28],⟨areaIndex (0,1,7),false,(379331/1000000)⟩⟩, .regular ⟨.polynomial 17,[625, 50, 11],⟨areaIndex (1,3,7),false,(279913/500000)⟩⟩,
   .regular ⟨.polynomial 18,[626, 21, 645],⟨areaIndex (0,1,8),false,(4013/6250)⟩⟩, .regular ⟨.polynomial 22,[11, 653, 64],⟨areaIndex (0,2,9),true,(421383/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 623, 654],⟨areaIndex (2,7,9),false,(98179/200000)⟩⟩, .regular ⟨.polynomial 23,[24, 7, 632],⟨areaIndex (0,3,9),true,(102321/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(102321/250000)⟩, ⟨areaIndex (2,7,9),false,(98179/200000)⟩, ⟨areaIndex (0,2,9),true,(421383/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(4013/6250)⟩, ⟨areaIndex (1,3,7),false,(279913/500000)⟩, ⟨areaIndex (0,1,7),false,(379331/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(24241/62500)⟩, ⟨areaIndex (5,8,9),true,(11039/62500)⟩, ⟨areaIndex (0,8,9),true,(34177/200000)⟩,
   ⟨areaIndex (4,7,9),true,(47923/250000)⟩, ⟨areaIndex (1,5,7),true,(11081/100000)⟩, ⟨areaIndex (2,4,8),true,(154041/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 56,[649, 12, 637],⟨areaIndex (1,3,4),true,(353613/1000000)⟩⟩, .regular ⟨.polynomial 75,[5, 650, 636],⟨areaIndex (1,7,8),false,(186913/500000)⟩⟩,
   .regular ⟨.polynomial 24,[650, 12, 65],⟨areaIndex (1,4,5),true,(176677/500000)⟩⟩, .regular ⟨.polynomial 76,[13, 20, 21],⟨areaIndex (1,5,9),true,(59817/125000)⟩⟩,
   .regular ⟨.polynomial 25,[648, 15, 641],⟨areaIndex (2,3,4),true,(340041/1000000)⟩⟩, .regular ⟨.polynomial 77,[587, 38, 646],⟨areaIndex (3,5,7),false,(118743/250000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 647, 69],⟨areaIndex (2,4,5),true,(349589/1000000)⟩⟩, .regular ⟨.polynomial 69,[648, 74, 25],⟨areaIndex (2,5,9),true,(454217/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[31, 641, 15],⟨areaIndex (3,5,9),true,(219363/500000)⟩⟩, .regular ⟨.polynomial 78,[58, 640, 70],⟨areaIndex (4,7,9),false,(599739/1000000)⟩⟩,
   .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [39, 14] ⟨areaIndex (1,3,9),true,(13599/100000)⟩, .regular ⟨.polynomial 62,[38],⟨areaIndex (1,2,5),true,(53681/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(53681/500000)⟩, ⟨areaIndex (1,3,9),true,(13599/100000)⟩, ⟨areaIndex (4,7,9),false,(599739/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(219363/500000)⟩, ⟨areaIndex (2,5,9),true,(454217/1000000)⟩, ⟨areaIndex (2,4,5),true,(349589/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(118743/250000)⟩, ⟨areaIndex (2,3,4),true,(340041/1000000)⟩, ⟨areaIndex (1,5,9),true,(59817/125000)⟩,
   ⟨areaIndex (1,4,5),true,(176677/500000)⟩, ⟨areaIndex (1,7,8),false,(186913/500000)⟩, ⟨areaIndex (1,3,4),true,(353613/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 29,[52],⟨areaIndex (3,4,5),false,(241291/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(659959/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(650411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[645, 49, 31, 70, 644, 639],⟨areaIndex (0,4,7),false,(59347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[646, 50, 32, 71, 18, 668, 659],⟨areaIndex (2,7,9),true,(218523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[647, 666, 42, 65, 685, 5, 599],⟨areaIndex (2,5,8),false,(158467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[648, 667, 43, 66, 20, 670, 661],⟨areaIndex (2,8,9),true,(25537/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[22, 75, 63, 74, 681, 16, 76],⟨areaIndex (4,5,7),true,(74851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[648, 37, 676, 75, 46, 19, 656],⟨areaIndex (3,4,7),true,(22041/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[646, 4, 677, 35, 43, 61, 12],⟨areaIndex (3,5,7),true,(128077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[26, 657, 78, 671, 677, 7, 35],⟨areaIndex (2,4,8),false,(401083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[27, 658, 79, 672, 20, 661, 3],⟨areaIndex (4,5,8),true,(14567/100000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(14567/100000)⟩, ⟨areaIndex (2,4,8),false,(401083/1000000)⟩, ⟨areaIndex (3,5,7),true,(128077/500000)⟩,
   ⟨areaIndex (3,4,7),true,(22041/125000)⟩, ⟨areaIndex (4,5,7),true,(74851/500000)⟩, ⟨areaIndex (2,8,9),true,(25537/200000)⟩,
   ⟨areaIndex (2,5,8),false,(158467/250000)⟩, ⟨areaIndex (2,7,9),true,(218523/1000000)⟩, ⟨areaIndex (0,4,7),false,(59347/125000)⟩,
   ⟨areaIndex (2,3,4),false,(650411/1000000)⟩, ⟨areaIndex (2,4,5),false,(659959/1000000)⟩, ⟨areaIndex (3,4,5),false,(241291/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,5,9, true⟩,[28, 659, 80, 673, 20, 636, 42],⟨areaIndex (5,8,9),false,(444351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 662, 36, 669, 679, 59, 673],⟨areaIndex (1,7,8),true,(150683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[608, 4, 667, 59, 699, 69, 697],⟨areaIndex (0,1,7),true,(156077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[609, 5, 668, 60, 609],⟨areaIndex (2,3,7),false,(278923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[610, 6, 669, 61, 13, 15],⟨areaIndex (3,4,7),false,(107699/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[611, 52, 76, 673, 15, 16],⟨areaIndex (4,5,8),false,(399249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,1,3, true⟩,[2, 665, 76, 674, 57, 34],⟨areaIndex (1,3,8),false,(295027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[3, 666, 77, 675, 646, 32],⟨areaIndex (2,8,9),false,(51083/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[4, 667, 78, 676, 72, 10],⟨areaIndex (3,5,8),true,(16919/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[57, 664, 666, 670, 73, 26, 25],⟨areaIndex (2,5,8),true,(418639/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(418639/1000000)⟩, ⟨areaIndex (3,5,8),true,(16919/100000)⟩, ⟨areaIndex (2,8,9),false,(51083/125000)⟩,
   ⟨areaIndex (1,3,8),false,(295027/1000000)⟩, ⟨areaIndex (4,5,8),false,(399249/1000000)⟩, ⟨areaIndex (3,4,7),false,(107699/250000)⟩,
   ⟨areaIndex (2,3,7),false,(278923/500000)⟩, ⟨areaIndex (0,1,7),true,(156077/1000000)⟩, ⟨areaIndex (1,7,8),true,(150683/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(444351/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(708179/1000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(156077/1000000)⟩, ⟨areaIndex (0,1,7),false,(379331/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(708179/1000000)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),false,(67408415137/125000000000)⟩, ⟨areaIndex (0,2,9),true,(421383/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(7347/62500)⟩, ⟨areaIndex (0,3,7),true,(164589/1000000)⟩, ⟨areaIndex (0,3,7),false,(24241/62500)⟩,
   ⟨areaIndex (0,3,9),true,(102321/250000)⟩, ⟨areaIndex (0,3,9),false,(779399/1000000)⟩, ⟨areaIndex (0,4,7),false,(59347/125000)⟩,
   ⟨areaIndex (0,4,9),true,(248313/1000000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(126759/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(153083/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(53681/500000)⟩,
   ⟨areaIndex (1,2,3),false,(826277/1250000)⟩, ⟨areaIndex (1,2,5),true,(53681/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(758709/1000000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩,
   ⟨areaIndex (1,3,7),true,(336559/1000000)⟩, ⟨areaIndex (1,3,7),false,(279913/500000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),false,(295027/1000000)⟩, ⟨areaIndex (1,3,9),true,(13599/100000)⟩, ⟨areaIndex (1,4,5),true,(176677/500000)⟩,
   ⟨areaIndex (1,4,5),false,(422287/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(262269/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(11081/100000)⟩, ⟨areaIndex (1,5,9),true,(59817/125000)⟩, ⟨areaIndex (1,5,9),false,(233978313841/250000000000)⟩,
   ⟨areaIndex (1,7,8),true,(150683/1000000)⟩, ⟨areaIndex (1,7,8),false,(186913/500000)⟩, ⟨areaIndex (1,7,9),true,(224787/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(553131/1000000)⟩, ⟨areaIndex (2,3,4),true,(340041/1000000)⟩, ⟨areaIndex (2,3,4),false,(650411/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(758709/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(84757/250000)⟩,
   ⟨areaIndex (2,3,7),false,(278923/500000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(349589/1000000)⟩, ⟨areaIndex (2,4,8),true,(154041/1000000)⟩, ⟨areaIndex (2,4,8),false,(401083/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(418639/1000000)⟩, ⟨areaIndex (2,5,8),false,(158467/250000)⟩,
   ⟨areaIndex (2,5,9),true,(454217/1000000)⟩, ⟨areaIndex (2,8,9),true,(25537/200000)⟩, ⟨areaIndex (2,8,9),false,(51083/125000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(22041/125000)⟩, ⟨areaIndex (3,4,7),false,(107699/250000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),false,(34597/50000)⟩, ⟨areaIndex (3,5,7),true,(128077/500000)⟩,
   ⟨areaIndex (3,5,7),false,(118743/250000)⟩, ⟨areaIndex (3,5,8),true,(16919/100000)⟩, ⟨areaIndex (3,5,9),true,(219363/500000)⟩,
   ⟨areaIndex (3,5,9),false,(164010139/200000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(14567/100000)⟩,
   ⟨areaIndex (4,5,8),false,(399249/1000000)⟩, ⟨areaIndex (4,5,9),true,(13469/62500)⟩, ⟨areaIndex (4,7,9),true,(47923/250000)⟩,
   ⟨areaIndex (4,7,9),false,(599739/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(142939/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(11039/62500)⟩, ⟨areaIndex (5,8,9),false,(444351/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hsub : exported.all (state53.contains) = true := by decide +kernel
  intro e he
  exact hb54 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmpmStage0
