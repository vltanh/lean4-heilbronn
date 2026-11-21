module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((3981/31250),(61393/100000)), ((106577/1000000),(11893/40000)), ((93/250),(881577/1000000)), ((52047/125000),(907/1000)), ((106577/1000000),(11893/40000)), ((9474/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((294559/1000000),(728773/1000000)), ((38559/200000),(128423/200000)), ((224401/500000),(907/1000)), ((350083/1000000),(172057/200000)), ((278811/500000),(1)), ((3/25),(294767/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(105913331/125000000)⟩, ⟨areaIndex (2,4,9),false,(392237941441/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(868738661/1000000000)⟩, ⟨areaIndex (1,5,9),false,(478126882559/500000000000)⟩,
   ⟨areaIndex (1,3,4),false,(893423/1000000)⟩, ⟨areaIndex (0,5,9),false,(27269/31250)⟩, ⟨areaIndex (0,4,9),false,(1093507283/1250000000)⟩,
   ⟨areaIndex (0,3,5),false,(27269/31250)⟩, ⟨areaIndex (0,3,4),false,(105226119029/125000000000)⟩, ⟨areaIndex (0,1,8),false,(5040656083/8000000000)⟩,
   ⟨areaIndex (0,1,4),false,(11893/40000)⟩, ⟨areaIndex (0,1,3),false,(2804268151/4000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(106577/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(106577/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(28107/40000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(103994523897/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(20904885761/100000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(106577/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (105913331/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (392237941441/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (868738661/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (478126882559/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (893423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (27269/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1093507283/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (27269/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (105226119029/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (5040656083/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (11893/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (2804268151/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (106577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (106577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (28107/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (103994523897/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (20904885761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (106577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 8 2 3 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 1 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 1 3 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 7 1 3 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 1 2 3 4

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,5,8) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,4,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,4,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 0 3 1 5 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 3 4 5 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 3 5 0 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 3 5 1 2 4 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,3,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,1,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 7 0 1 3 4

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .six 0 7 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 41, 25],⟨areaIndex (1,4,8),false,(707423/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 36, 32],⟨areaIndex (3,4,7),false,(682739/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 36, 27],⟨areaIndex (2,4,8),false,(682739/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 46, 66, 50, 16],⟨areaIndex (1,2,4),true,(107351/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 46, 66, 51, 17],⟨areaIndex (1,2,5),true,(104399/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 43, 46, 44, 4],⟨areaIndex (1,3,7),true,(104601/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 39, 50, 42, 8],⟨areaIndex (1,2,3),true,(19/200)⟩⟩, .regular ⟨.polynomial 7,[0, 31, 50, 40, 11],⟨areaIndex (1,3,9),true,(26433/250000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 29, 2, 33, 6],⟨areaIndex (1,3,8),true,(109963/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 35, 52, 40, 13],⟨areaIndex (1,4,7),true,(54849/500000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 48, 36, 55, 41, 1, 9],⟨areaIndex (2,3,7),true,(142369/1000000)⟩⟩, .regular ⟨.polynomial 11,[67, 41, 33, 70, 65, 43, 15],⟨areaIndex (0,5,8),true,(12339/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(12339/100000)⟩, ⟨areaIndex (2,3,7),true,(142369/1000000)⟩, ⟨areaIndex (1,4,7),true,(54849/500000)⟩,
   ⟨areaIndex (1,3,8),true,(109963/1000000)⟩, ⟨areaIndex (1,3,9),true,(26433/250000)⟩, ⟨areaIndex (1,2,3),true,(19/200)⟩,
   ⟨areaIndex (1,3,7),true,(104601/1000000)⟩, ⟨areaIndex (1,2,5),true,(104399/1000000)⟩, ⟨areaIndex (1,2,4),true,(107351/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(682739/1000000)⟩, ⟨areaIndex (3,4,7),false,(682739/1000000)⟩, ⟨areaIndex (1,4,8),false,(707423/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 43, 35, 8, 6, 44, 16],⟨areaIndex (1,5,7),true,(60801/500000)⟩⟩, .regular ⟨.polynomial 13,[34, 9, 51, 49, 4, 44, 10],⟨areaIndex (1,3,7),true,(24827/200000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 60, 54, 3, 56, 45, 20],⟨areaIndex (2,5,7),true,(19781/200000)⟩⟩, .regular ⟨.polynomial 15,[74, 37, 45, 71, 72, 42, 18],⟨areaIndex (0,4,8),true,(25529/200000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 33, 52, 54, 12, 37, 22],⟨areaIndex (2,7,8),true,(11663/125000)⟩⟩, .regular ⟨.polynomial 17,[78, 72, 3],⟨areaIndex (0,1,3),true,(62027/200000)⟩⟩,
   .regular ⟨.polynomial 18,[76, 73, 7],⟨areaIndex (0,2,3),true,(328369/1000000)⟩⟩, .regular ⟨.polynomial 19,[77, 68, 2],⟨areaIndex (0,2,8),true,(34913/125000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 8, 42],⟨areaIndex (0,3,5),true,(30939/100000)⟩⟩, .regular ⟨.polynomial 21,[11, 59, 38],⟨areaIndex (1,4,8),true,(147849/500000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 5, 39],⟨areaIndex (2,4,8),true,(34913/125000)⟩⟩, .regular ⟨.polynomial 23,[8, 51, 37],⟨areaIndex (2,5,9),true,(56981/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(56981/200000)⟩, ⟨areaIndex (2,4,8),true,(34913/125000)⟩, ⟨areaIndex (1,4,8),true,(147849/500000)⟩,
   ⟨areaIndex (0,3,5),true,(30939/100000)⟩, ⟨areaIndex (0,2,8),true,(34913/125000)⟩, ⟨areaIndex (0,2,3),true,(328369/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(62027/200000)⟩, ⟨areaIndex (2,7,8),true,(11663/125000)⟩, ⟨areaIndex (0,4,8),true,(25529/200000)⟩,
   ⟨areaIndex (2,5,7),true,(19781/200000)⟩, ⟨areaIndex (1,3,7),true,(24827/200000)⟩, ⟨areaIndex (1,5,7),true,(60801/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[36, 63, 74, 86, 78, 17, 45],⟨areaIndex (3,7,9),true,(30583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[37, 64, 75, 87, 78, 66, 45],⟨areaIndex (4,5,7),true,(95003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[37, 52, 11, 81, 9, 70],⟨areaIndex (1,3,8),true,(111891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[38, 53, 12, 82, 9, 64],⟨areaIndex (2,3,8),true,(112947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[38, 51, 17, 83, 92, 35, 69],⟨areaIndex (1,4,8),false,(680269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[39, 52, 18, 84, 89, 34, 62],⟨areaIndex (2,4,8),false,(25997/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[39, 47, 79, 82, 95, 27, 75],⟨areaIndex (1,2,7),true,(3781/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[39, 46, 80, 82, 16, 51, 47],⟨areaIndex (4,7,8),true,(24173/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[39, 58, 11, 5, 46, 45],⟨areaIndex (0,1,8),false,(577527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[40, 59, 12, 6, 96, 13, 86],⟨areaIndex (0,5,8),true,(164619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[41, 60, 13, 7, 79, 68, 64],⟨areaIndex (2,8,9),true,(58147/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(58147/500000)⟩, ⟨areaIndex (0,5,8),true,(164619/1000000)⟩, ⟨areaIndex (0,1,8),false,(577527/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(24173/250000)⟩, ⟨areaIndex (1,2,7),true,(3781/40000)⟩, ⟨areaIndex (2,4,8),false,(25997/40000)⟩,
   ⟨areaIndex (1,4,8),false,(680269/1000000)⟩, ⟨areaIndex (2,3,8),true,(112947/1000000)⟩, ⟨areaIndex (1,3,8),true,(111891/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(95003/1000000)⟩, ⟨areaIndex (3,7,9),true,(30583/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 3, 74, 26, 29, 72, 7],⟨areaIndex (2,3,7),true,(179783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[7, 4, 75, 27, 81, 66, 1],⟨areaIndex (2,7,9),true,(15273/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[43, 52, 75, 25, 16, 57, 53],⟨areaIndex (4,7,8),true,(112713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[43, 65, 70, 2, 34, 81, 79],⟨areaIndex (1,5,7),true,(167967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[44, 66, 71, 3, 44],⟨areaIndex (3,4,7),false,(148989/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[45, 67, 72, 4, 16, 68],⟨areaIndex (3,5,7),false,(602957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[11, 3, 25, 73, 106, 105, 102],⟨areaIndex (0,1,7),true,(30391/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[44, 57, 5, 28, 20, 62, 58],⟨areaIndex (4,7,8),true,(14181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 0, 65, 69, 87, 30],⟨areaIndex (1,3,8),true,(5161/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 1, 66, 70, 81, 8],⟨areaIndex (2,3,8),true,(27271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[46, 61, 66, 71, 69, 19, 60],⟨areaIndex (5,7,8),true,(118193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 0, 68, 69, 80, 23, 9],⟨areaIndex (2,8,9),true,(1271/10000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(1271/10000)⟩, ⟨areaIndex (5,7,8),true,(118193/1000000)⟩, ⟨areaIndex (2,3,8),true,(27271/200000)⟩,
   ⟨areaIndex (1,3,8),true,(5161/40000)⟩, ⟨areaIndex (4,7,8),true,(14181/125000)⟩, ⟨areaIndex (0,1,7),true,(30391/250000)⟩,
   ⟨areaIndex (3,5,7),false,(602957/1000000)⟩, ⟨areaIndex (3,4,7),false,(148989/250000)⟩, ⟨areaIndex (1,5,7),true,(167967/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(112713/1000000)⟩, ⟨areaIndex (2,7,9),true,(15273/125000)⟩, ⟨areaIndex (2,3,7),true,(179783/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[5, 97, 86],⟨areaIndex (0,1,8),true,(76891/250000)⟩⟩, .regular ⟨.polynomial 26,[103, 14, 71],⟨areaIndex (0,3,5),true,(350619/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[105, 98, 24],⟨areaIndex (0,3,9),true,(77083/250000)⟩⟩, .regular ⟨.polynomial 0,[57, 6, 76],⟨areaIndex (1,4,8),false,(335699/500000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 90, 5],⟨areaIndex (1,5,8),true,(9479/25000)⟩⟩, .regular ⟨.polynomial 2,[57, 7, 78],⟨areaIndex (2,4,8),false,(79923/125000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 37, 10],⟨areaIndex (2,4,8),true,(37469/125000)⟩⟩, .regular ⟨.polynomial 30,[80, 76, 11],⟨areaIndex (3,4,7),true,(37431/125000)⟩⟩,
   .regular ⟨.polynomial 31,[78, 77, 9],⟨areaIndex (3,5,7),true,(304193/1000000)⟩⟩, .regular ⟨.polynomial 3,[121, 100, 120, 50, 70],⟨areaIndex (1,2,4),true,(21531/200000)⟩⟩,
   .regular ⟨.polynomial 4,[122, 100, 120, 51, 71],⟨areaIndex (1,2,5),true,(13083/125000)⟩⟩, .regular ⟨.polynomial 6,[1, 92, 103, 95, 61],⟨areaIndex (1,2,3),true,(23759/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(23759/250000)⟩, ⟨areaIndex (1,2,5),true,(13083/125000)⟩, ⟨areaIndex (1,2,4),true,(21531/200000)⟩,
   ⟨areaIndex (3,5,7),true,(304193/1000000)⟩, ⟨areaIndex (3,4,7),true,(37431/125000)⟩, ⟨areaIndex (2,4,8),true,(37469/125000)⟩,
   ⟨areaIndex (2,4,8),false,(79923/125000)⟩, ⟨areaIndex (1,5,8),true,(9479/25000)⟩, ⟨areaIndex (1,4,8),false,(335699/500000)⟩,
   ⟨areaIndex (0,3,9),true,(77083/250000)⟩, ⟨areaIndex (0,3,5),true,(350619/1000000)⟩, ⟨areaIndex (0,1,8),true,(76891/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[0, 84, 103, 93, 64],⟨areaIndex (1,3,9),true,(105743/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 115, 99, 11, 8, 116, 74],⟨areaIndex (5,7,8),true,(11909/100000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 95, 76, 98, 80, 25, 37],⟨areaIndex (4,7,9),true,(19867/200000)⟩⟩, .regular ⟨.polynomial 13,[84, 5, 101, 99, 18, 94, 9],⟨areaIndex (1,3,7),true,(135369/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[91, 32, 104, 27, 106, 95, 70],⟨areaIndex (2,5,7),true,(103527/1000000)⟩⟩, .regular ⟨.polynomial 34,[124, 8, 96, 15, 123, 92, 40],⟨areaIndex (0,4,7),true,(57799/500000)⟩⟩,
   .regular ⟨.polynomial 15,[125, 88, 11, 16, 46, 93, 41],⟨areaIndex (0,4,8),true,(41487/250000)⟩⟩, .regular ⟨.polynomial 35,[9, 10, 98, 109, 35, 94, 42],⟨areaIndex (1,4,7),true,(116957/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 24, 104, 106, 10, 89, 74],⟨areaIndex (2,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[127, 118, 0],⟨areaIndex (0,2,8),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 36,[124, 3, 95],⟨areaIndex (0,3,4),true,(87987/250000)⟩⟩, .regular ⟨.polynomial 21,[3, 109, 27],⟨areaIndex (1,4,8),true,(64681/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(64681/200000)⟩, ⟨areaIndex (0,3,4),true,(87987/250000)⟩, ⟨areaIndex (0,2,8),true,(56303/200000)⟩,
   ⟨areaIndex (2,7,8),true,(19103/200000)⟩, ⟨areaIndex (1,4,7),true,(116957/1000000)⟩, ⟨areaIndex (0,4,8),true,(41487/250000)⟩,
   ⟨areaIndex (0,4,7),true,(57799/500000)⟩, ⟨areaIndex (2,5,7),true,(103527/1000000)⟩, ⟨areaIndex (1,3,7),true,(135369/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(19867/200000)⟩, ⟨areaIndex (5,7,8),true,(11909/100000)⟩, ⟨areaIndex (1,3,9),true,(105743/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[103, 3, 28],⟨areaIndex (2,4,8),true,(301963/1000000)⟩⟩, .regular ⟨.polynomial 37,[104, 35, 10],⟨areaIndex (2,4,9),true,(314519/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 5, 12],⟨areaIndex (2,5,8),true,(79533/250000)⟩⟩, .regular ⟨.polynomial 23,[10, 37, 89],⟨areaIndex (2,5,9),true,(318711/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[98, 97, 14],⟨areaIndex (3,5,7),true,(30509/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[43, 115, 126, 34, 140, 25],⟨areaIndex (1,4,7),false,(109501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[44, 116, 127, 35, 27, 17, 98],⟨areaIndex (3,7,9),true,(129727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[45, 117, 128, 36, 131, 119, 98],⟨areaIndex (4,5,7),true,(47593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[88, 17, 128, 14, 144, 22, 124],⟨areaIndex (1,2,7),true,(94557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[87, 106, 9, 36, 94, 93],⟨areaIndex (0,1,8),false,(71223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[88, 107, 10, 37, 144, 32, 134],⟨areaIndex (0,5,8),true,(93127/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[31, 39, 121, 15, 23, 119, 37],⟨areaIndex (2,3,7),true,(463/2500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(463/2500)⟩, ⟨areaIndex (0,5,8),true,(93127/500000)⟩, ⟨areaIndex (0,1,8),false,(71223/125000)⟩,
   ⟨areaIndex (1,2,7),true,(94557/1000000)⟩, ⟨areaIndex (4,5,7),true,(47593/500000)⟩, ⟨areaIndex (3,7,9),true,(129727/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(109501/250000)⟩, ⟨areaIndex (3,5,7),true,(30509/100000)⟩, ⟨areaIndex (2,5,9),true,(318711/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(79533/250000)⟩, ⟨areaIndex (2,4,9),true,(314519/1000000)⟩, ⟨areaIndex (2,4,8),true,(301963/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[32, 40, 122, 16, 128, 10, 36],⟨areaIndex (2,7,9),true,(16203/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[90, 99, 122, 45, 13, 104, 100],⟨areaIndex (4,7,8),true,(115407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[90, 30, 117, 2, 27, 128, 126],⟨areaIndex (1,5,7),true,(168161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[91, 31, 118, 3, 91],⟨areaIndex (3,4,7),false,(590539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[92, 32, 119, 4, 63, 115],⟨areaIndex (3,5,7),false,(298361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[64, 111, 14, 43, 93, 121],⟨areaIndex (2,4,8),false,(633037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 4, 21, 121, 154, 153, 41],⟨areaIndex (0,1,7),true,(12657/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[92, 105, 6, 26, 18, 110, 106],⟨areaIndex (4,7,8),true,(23187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 113, 117, 135, 28],⟨areaIndex (1,3,8),true,(131977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[93, 108, 113, 118, 16, 13, 107],⟨areaIndex (5,7,8),true,(60857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 0, 115, 116, 100, 134, 16],⟨areaIndex (1,4,8),false,(333297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 116, 117, 128, 19, 10],⟨areaIndex (2,8,9),true,(26777/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(26777/200000)⟩, ⟨areaIndex (1,4,8),false,(333297/500000)⟩, ⟨areaIndex (5,7,8),true,(60857/500000)⟩,
   ⟨areaIndex (1,3,8),true,(131977/1000000)⟩, ⟨areaIndex (4,7,8),true,(23187/200000)⟩, ⟨areaIndex (0,1,7),true,(12657/100000)⟩,
   ⟨areaIndex (2,4,8),false,(633037/1000000)⟩, ⟨areaIndex (3,5,7),false,(298361/500000)⟩, ⟨areaIndex (3,4,7),false,(590539/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(168161/1000000)⟩, ⟨areaIndex (4,7,8),true,(115407/1000000)⟩, ⟨areaIndex (2,7,9),true,(16203/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[27, 117],⟨areaIndex (2,3,4),true,(139073/200000)⟩⟩, .regular ⟨.polynomial 41,[6, 152, 33],⟨areaIndex (0,1,3),true,(354939/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 147, 136],⟨areaIndex (0,1,8),true,(31257/100000)⟩⟩, .regular ⟨.polynomial 26,[153, 16, 121],⟨areaIndex (0,3,5),true,(186127/500000)⟩⟩,
   .regular ⟨.polynomial 27,[155, 148, 21],⟨areaIndex (0,3,9),true,(315727/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 139, 7],⟨areaIndex (1,5,8),true,(3063/8000)⟩⟩,
   .regular ⟨.polynomial 29,[133, 33, 10],⟨areaIndex (2,4,8),true,(6089/20000)⟩⟩, .regular ⟨.polynomial 30,[128, 124, 11],⟨areaIndex (3,4,7),true,(60387/200000)⟩⟩,
   .regular ⟨.polynomial 31,[126, 125, 10],⟨areaIndex (3,5,7),true,(153857/500000)⟩⟩, .regular ⟨.polynomial 3,[169, 148, 168, 45, 118],⟨areaIndex (1,2,4),true,(5383/50000)⟩⟩,
   .regular ⟨.polynomial 4,[170, 148, 168, 46, 119],⟨areaIndex (1,2,5),true,(104669/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 140, 151, 10, 109],⟨areaIndex (1,2,3),true,(95199/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(95199/1000000)⟩, ⟨areaIndex (1,2,5),true,(104669/1000000)⟩, ⟨areaIndex (1,2,4),true,(5383/50000)⟩,
   ⟨areaIndex (3,5,7),true,(153857/500000)⟩, ⟨areaIndex (3,4,7),true,(60387/200000)⟩, ⟨areaIndex (2,4,8),true,(6089/20000)⟩,
   ⟨areaIndex (1,5,8),true,(3063/8000)⟩, ⟨areaIndex (0,3,9),true,(315727/1000000)⟩, ⟨areaIndex (0,3,5),true,(186127/500000)⟩,
   ⟨areaIndex (0,1,8),true,(31257/100000)⟩, ⟨areaIndex (0,1,3),true,(354939/1000000)⟩, ⟨areaIndex (2,3,4),true,(139073/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[0, 132, 151, 141, 112],⟨areaIndex (1,3,9),true,(26449/250000)⟩⟩, .regular ⟨.polynomial 42,[12, 130, 25, 134, 21],⟨areaIndex (2,3,8),true,(69337/500000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 164, 148, 10, 8, 165, 123],⟨areaIndex (5,7,8),true,(61239/500000)⟩⟩, .regular ⟨.polynomial 33,[31, 144, 125, 14, 129, 27, 86],⟨areaIndex (4,7,9),true,(100049/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[133, 6, 150, 15, 19, 143, 22],⟨areaIndex (1,3,7),true,(137361/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 144, 42, 32, 176, 29, 119],⟨areaIndex (0,2,7),true,(3009/31250)⟩⟩,
   .regular ⟨.polynomial 14,[141, 33, 154, 30, 156, 145, 120],⟨areaIndex (2,5,7),true,(6511/62500)⟩⟩, .regular ⟨.polynomial 34,[174, 10, 146, 15, 1, 142, 90],⟨areaIndex (0,4,7),true,(23793/200000)⟩⟩,
   .regular ⟨.polynomial 15,[175, 138, 13, 16, 46, 143, 91],⟨areaIndex (0,4,8),true,(175253/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 12, 148, 159, 36, 144, 92],⟨areaIndex (1,4,7),true,(5869/50000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 26, 21, 156, 12, 139, 124],⟨areaIndex (2,7,8),true,(95943/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 168, 0],⟨areaIndex (0,2,8),true,(285231/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(285231/1000000)⟩, ⟨areaIndex (2,7,8),true,(95943/1000000)⟩, ⟨areaIndex (1,4,7),true,(5869/50000)⟩,
   ⟨areaIndex (0,4,8),true,(175253/1000000)⟩, ⟨areaIndex (0,4,7),true,(23793/200000)⟩, ⟨areaIndex (2,5,7),true,(6511/62500)⟩,
   ⟨areaIndex (0,2,7),true,(3009/31250)⟩, ⟨areaIndex (1,3,7),true,(137361/1000000)⟩, ⟨areaIndex (4,7,9),true,(100049/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(61239/500000)⟩, ⟨areaIndex (2,3,8),true,(69337/500000)⟩, ⟨areaIndex (1,3,9),true,(26449/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[174, 3, 145],⟨areaIndex (0,3,4),true,(361253/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 159, 29],⟨areaIndex (1,4,8),true,(65263/200000)⟩⟩,
   .regular ⟨.polynomial 22,[153, 3, 30],⟨areaIndex (2,4,8),true,(152439/500000)⟩⟩, .regular ⟨.polynomial 37,[154, 38, 11],⟨areaIndex (2,4,9),true,(322673/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 5, 13],⟨areaIndex (2,5,8),true,(322597/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 40, 139],⟨areaIndex (2,5,9),true,(817/2500)⟩⟩,
   .regular ⟨.polynomial 39,[148, 147, 15],⟨areaIndex (3,5,7),true,(154239/500000)⟩⟩, .support 44 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 32] ⟨areaIndex (0,1,4),true,(108897/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[46, 166, 177, 37, 0, 33],⟨areaIndex (1,4,7),false,(215609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[47, 167, 178, 38, 28, 20, 149],⟨areaIndex (3,7,9),true,(65721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[138, 18, 178, 14, 194, 24, 174],⟨areaIndex (1,2,7),true,(47279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[137, 27, 13, 18, 193, 31, 183],⟨areaIndex (0,5,7),true,(129689/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(129689/1000000)⟩, ⟨areaIndex (1,2,7),true,(47279/500000)⟩, ⟨areaIndex (3,7,9),true,(65721/500000)⟩,
   ⟨areaIndex (1,4,7),false,(215609/500000)⟩, ⟨areaIndex (0,1,4),true,(108897/1000000)⟩, ⟨areaIndex (3,5,7),true,(154239/500000)⟩,
   ⟨areaIndex (2,5,9),true,(817/2500)⟩, ⟨areaIndex (2,5,8),true,(322597/1000000)⟩, ⟨areaIndex (2,4,9),true,(322673/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(152439/500000)⟩, ⟨areaIndex (1,4,8),true,(65263/200000)⟩, ⟨areaIndex (0,3,4),true,(361253/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[138, 157, 10, 39, 145, 144],⟨areaIndex (0,1,8),false,(11369/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[139, 158, 11, 40, 195, 33, 185],⟨areaIndex (0,5,8),true,(38999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[39, 42, 172, 16, 26, 37, 24],⟨areaIndex (2,3,7),true,(93293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 43, 173, 17, 179, 11, 39],⟨areaIndex (2,7,9),true,(66121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[140, 32, 167, 1, 29, 178, 176],⟨areaIndex (1,5,7),true,(168167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[141, 33, 168, 2, 141],⟨areaIndex (3,4,7),false,(589153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[142, 34, 169, 3, 113, 165],⟨areaIndex (3,5,7),false,(595127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[114, 161, 14, 29, 143, 171],⟨areaIndex (2,4,8),false,(630543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 48, 21, 171, 204, 12, 41],⟨areaIndex (0,1,7),true,(127803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[142, 155, 5, 26, 18, 160, 156],⟨areaIndex (4,7,8),true,(23251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 163, 167, 185, 29],⟨areaIndex (1,3,8),true,(66301/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 32, 164, 165, 149, 183, 14],⟨areaIndex (1,4,8),false,(332463/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(332463/500000)⟩, ⟨areaIndex (1,3,8),true,(66301/500000)⟩, ⟨areaIndex (4,7,8),true,(23251/200000)⟩,
   ⟨areaIndex (0,1,7),true,(127803/1000000)⟩, ⟨areaIndex (2,4,8),false,(630543/1000000)⟩, ⟨areaIndex (3,5,7),false,(595127/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(589153/1000000)⟩, ⟨areaIndex (1,5,7),true,(168167/1000000)⟩, ⟨areaIndex (2,7,9),true,(66121/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93293/500000)⟩, ⟨areaIndex (0,5,8),true,(38999/200000)⟩, ⟨areaIndex (0,1,8),false,(11369/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 33, 165, 166, 177, 18, 8],⟨areaIndex (2,8,9),true,(33917/250000)⟩⟩, .regular ⟨.polynomial 40,[26, 166],⟨areaIndex (2,3,4),true,(695793/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 201, 33],⟨areaIndex (0,1,3),true,(89541/250000)⟩⟩, .regular ⟨.polynomial 25,[6, 196, 185],⟨areaIndex (0,1,8),true,(313803/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[202, 14, 170],⟨areaIndex (0,3,5),true,(76199/200000)⟩⟩, .regular ⟨.polynomial 27,[204, 197, 19],⟨areaIndex (0,3,9),true,(158721/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 188, 39],⟨areaIndex (1,5,8),true,(76729/200000)⟩⟩, .regular ⟨.polynomial 29,[182, 32, 9],⟨areaIndex (2,4,8),true,(152599/500000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 173, 10],⟨areaIndex (3,4,7),true,(60451/200000)⟩⟩, .regular ⟨.polynomial 3,[217, 196, 25, 45, 166],⟨areaIndex (1,2,4),true,(27/250)⟩⟩,
   .regular ⟨.polynomial 4,[218, 196, 216, 46, 167],⟨areaIndex (1,2,5),true,(104691/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 188, 199, 9, 157],⟨areaIndex (1,2,3),true,(9529/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(9529/100000)⟩, ⟨areaIndex (1,2,5),true,(104691/1000000)⟩, ⟨areaIndex (1,2,4),true,(27/250)⟩,
   ⟨areaIndex (3,4,7),true,(60451/200000)⟩, ⟨areaIndex (2,4,8),true,(152599/500000)⟩, ⟨areaIndex (1,5,8),true,(76729/200000)⟩,
   ⟨areaIndex (0,3,9),true,(158721/500000)⟩, ⟨areaIndex (0,3,5),true,(76199/200000)⟩, ⟨areaIndex (0,1,8),true,(313803/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(89541/250000)⟩, ⟨areaIndex (2,3,4),true,(695793/1000000)⟩, ⟨areaIndex (2,8,9),true,(33917/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 7,[0, 180, 199, 189, 160],⟨areaIndex (1,3,9),true,(4233/40000)⟩⟩, .regular ⟨.polynomial 42,[11, 178, 22, 182, 19],⟨areaIndex (2,3,8),true,(69643/500000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 212, 196, 9, 7, 213, 171],⟨areaIndex (5,7,8),true,(123741/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 27, 186, 45, 191, 214, 134],⟨areaIndex (0,4,7),true,(12029/100000)⟩⟩,
   .regular ⟨.polynomial 13,[181, 6, 198, 14, 17, 191, 20],⟨areaIndex (1,3,7),true,(13811/100000)⟩⟩, .regular ⟨.polynomial 43,[14, 192, 40, 30, 33, 26, 167],⟨areaIndex (0,2,7),true,(98259/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[189, 31, 202, 27, 204, 193, 168],⟨areaIndex (2,5,7),true,(52171/500000)⟩⟩, .regular ⟨.polynomial 15,[222, 185, 11, 14, 43, 190, 138],⟨areaIndex (0,4,8),true,(178883/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 37, 195, 206, 33, 191, 139],⟨areaIndex (1,4,7),true,(117587/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 23, 19, 203, 11, 186, 171],⟨areaIndex (2,7,8),true,(96069/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 180, 193, 30, 198, 36, 141],⟨areaIndex (4,7,9),true,(25087/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 216, 1],⟨areaIndex (0,2,8),true,(8979/31250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(8979/31250)⟩, ⟨areaIndex (4,7,9),true,(25087/250000)⟩, ⟨areaIndex (2,7,8),true,(96069/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(117587/1000000)⟩, ⟨areaIndex (0,4,8),true,(178883/1000000)⟩, ⟨areaIndex (2,5,7),true,(52171/500000)⟩,
   ⟨areaIndex (0,2,7),true,(98259/1000000)⟩, ⟨areaIndex (1,3,7),true,(13811/100000)⟩, ⟨areaIndex (0,4,7),true,(12029/100000)⟩,
   ⟨areaIndex (5,7,8),true,(123741/1000000)⟩, ⟨areaIndex (2,3,8),true,(69643/500000)⟩, ⟨areaIndex (1,3,9),true,(4233/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[222, 4, 193],⟨areaIndex (0,3,4),true,(364883/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 207, 27],⟨areaIndex (1,4,8),true,(163421/500000)⟩⟩,
   .regular ⟨.polynomial 22,[201, 4, 28],⟨areaIndex (2,4,8),true,(76331/250000)⟩⟩, .regular ⟨.polynomial 37,[202, 35, 4],⟨areaIndex (2,4,9),true,(32559/100000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 6, 13],⟨areaIndex (2,5,8),true,(40519/125000)⟩⟩, .regular ⟨.polynomial 23,[10, 37, 187],⟨areaIndex (2,5,9),true,(20599/62500)⟩⟩,
   .regular ⟨.polynomial 39,[196, 195, 15],⟨areaIndex (3,5,7),true,(309741/1000000)⟩⟩, .support 44 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [27, 31] ⟨areaIndex (0,1,4),true,(54919/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[43, 214, 225, 35, 0, 32],⟨areaIndex (1,4,7),false,(429389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[44, 215, 226, 36, 27, 20, 197],⟨areaIndex (3,7,9),true,(131817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[186, 11, 226, 18, 242, 24, 222],⟨areaIndex (1,2,7),true,(47297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[185, 26, 14, 18, 241, 30, 231],⟨areaIndex (0,5,7),true,(16363/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(16363/125000)⟩, ⟨areaIndex (1,2,7),true,(47297/500000)⟩, ⟨areaIndex (3,7,9),true,(131817/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(429389/1000000)⟩, ⟨areaIndex (0,1,4),true,(54919/500000)⟩, ⟨areaIndex (3,5,7),true,(309741/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(20599/62500)⟩, ⟨areaIndex (2,5,8),true,(40519/125000)⟩, ⟨areaIndex (2,4,9),true,(32559/100000)⟩,
   ⟨areaIndex (2,4,8),true,(76331/250000)⟩, ⟨areaIndex (1,4,8),true,(163421/500000)⟩, ⟨areaIndex (0,3,4),true,(364883/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[186, 205, 10, 37, 193, 192],⟨areaIndex (0,1,8),false,(568167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[187, 206, 11, 38, 243, 32, 233],⟨areaIndex (0,5,8),true,(198357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[38, 40, 220, 17, 26, 36, 24],⟨areaIndex (2,3,7),true,(187059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[39, 41, 221, 18, 227, 11, 38],⟨areaIndex (2,7,9),true,(33269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[188, 31, 215, 1, 29, 226, 224],⟨areaIndex (1,5,7),true,(168183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[189, 32, 216, 2, 189],⟨areaIndex (3,4,7),false,(14717/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[190, 33, 217, 3, 161, 213],⟨areaIndex (3,5,7),false,(297291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[162, 209, 14, 29, 191, 219],⟨areaIndex (2,4,8),false,(125977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 46, 22, 219, 252, 12, 40],⟨areaIndex (0,1,7),true,(16021/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[190, 203, 5, 26, 18, 208, 204],⟨areaIndex (4,7,8),true,(7269/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 211, 215, 233, 29],⟨areaIndex (1,3,8),true,(132827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 32, 212, 213, 197, 231, 14],⟨areaIndex (1,4,8),false,(66443/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(66443/100000)⟩, ⟨areaIndex (1,3,8),true,(132827/1000000)⟩, ⟨areaIndex (4,7,8),true,(7269/62500)⟩,
   ⟨areaIndex (0,1,7),true,(16021/125000)⟩, ⟨areaIndex (2,4,8),false,(125977/200000)⟩, ⟨areaIndex (3,5,7),false,(297291/500000)⟩,
   ⟨areaIndex (3,4,7),false,(14717/25000)⟩, ⟨areaIndex (1,5,7),true,(168183/1000000)⟩, ⟨areaIndex (2,7,9),true,(33269/250000)⟩,
   ⟨areaIndex (2,3,7),true,(187059/1000000)⟩, ⟨areaIndex (0,5,8),true,(198357/1000000)⟩, ⟨areaIndex (0,1,8),false,(568167/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 33, 213, 214, 225, 18, 8],⟨areaIndex (2,8,9),true,(136273/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 214],⟨areaIndex (2,3,4),true,(695919/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 249, 33],⟨areaIndex (0,1,3),true,(179639/500000)⟩⟩, .regular ⟨.polynomial 25,[6, 244, 233],⟨areaIndex (0,1,8),true,(39271/125000)⟩⟩,
   .regular ⟨.polynomial 26,[250, 14, 218],⟨areaIndex (0,3,5),true,(384357/1000000)⟩⟩, .regular ⟨.polynomial 27,[252, 245, 19],⟨areaIndex (0,3,9),true,(317817/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 236, 39],⟨areaIndex (1,5,8),true,(96231/250000)⟩⟩, .regular ⟨.polynomial 29,[230, 33, 9],⟨areaIndex (2,4,8),true,(305373/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[225, 221, 10],⟨areaIndex (3,4,7),true,(9447/31250)⟩⟩, .regular ⟨.polynomial 3,[265, 244, 25, 45, 214],⟨areaIndex (1,2,4),true,(54071/500000)⟩⟩,
   .regular ⟨.polynomial 4,[266, 244, 264, 46, 215],⟨areaIndex (1,2,5),true,(104703/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 236, 247, 9, 205],⟨areaIndex (1,2,3),true,(95321/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(95321/1000000)⟩, ⟨areaIndex (1,2,5),true,(104703/1000000)⟩, ⟨areaIndex (1,2,4),true,(54071/500000)⟩,
   ⟨areaIndex (3,4,7),true,(9447/31250)⟩, ⟨areaIndex (2,4,8),true,(305373/1000000)⟩, ⟨areaIndex (1,5,8),true,(96231/250000)⟩,
   ⟨areaIndex (0,3,9),true,(317817/1000000)⟩, ⟨areaIndex (0,3,5),true,(384357/1000000)⟩, ⟨areaIndex (0,1,8),true,(39271/125000)⟩,
   ⟨areaIndex (0,1,3),true,(179639/500000)⟩, ⟨areaIndex (2,3,4),true,(695919/1000000)⟩, ⟨areaIndex (2,8,9),true,(136273/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 7,[0, 228, 247, 237, 208],⟨areaIndex (1,3,9),true,(21167/200000)⟩⟩, .regular ⟨.polynomial 42,[11, 226, 22, 230, 19],⟨areaIndex (2,3,8),true,(139493/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 260, 244, 9, 7, 261, 219],⟨areaIndex (5,7,8),true,(124359/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 27, 234, 45, 239, 262, 182],⟨areaIndex (0,4,7),true,(60721/500000)⟩⟩,
   .regular ⟨.polynomial 13,[229, 6, 246, 14, 17, 239, 20],⟨areaIndex (1,3,7),true,(138327/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 240, 40, 30, 33, 26, 215],⟨areaIndex (0,2,7),true,(24757/250000)⟩⟩,
   .regular ⟨.polynomial 14,[237, 31, 250, 27, 252, 241, 216],⟨areaIndex (2,5,7),true,(52201/500000)⟩⟩, .regular ⟨.polynomial 15,[270, 233, 11, 14, 43, 238, 186],⟨areaIndex (0,4,8),true,(180303/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 37, 243, 254, 33, 239, 187],⟨areaIndex (1,4,7),true,(117789/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 23, 19, 251, 11, 234, 219],⟨areaIndex (2,7,8),true,(48053/500000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 228, 241, 30, 246, 36, 189],⟨areaIndex (4,7,9),true,(10049/100000)⟩⟩, .regular ⟨.polynomial 19,[5, 264, 1],⟨areaIndex (0,2,8),true,(144067/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(144067/500000)⟩, ⟨areaIndex (4,7,9),true,(10049/100000)⟩, ⟨areaIndex (2,7,8),true,(48053/500000)⟩,
   ⟨areaIndex (1,4,7),true,(117789/1000000)⟩, ⟨areaIndex (0,4,8),true,(180303/1000000)⟩, ⟨areaIndex (2,5,7),true,(52201/500000)⟩,
   ⟨areaIndex (0,2,7),true,(24757/250000)⟩, ⟨areaIndex (1,3,7),true,(138327/1000000)⟩, ⟨areaIndex (0,4,7),true,(60721/500000)⟩,
   ⟨areaIndex (5,7,8),true,(124359/1000000)⟩, ⟨areaIndex (2,3,8),true,(139493/1000000)⟩, ⟨areaIndex (1,3,9),true,(21167/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[270, 4, 241],⟨areaIndex (0,3,4),true,(366303/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 255, 27],⟨areaIndex (1,4,8),true,(327093/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[249, 4, 28],⟨areaIndex (2,4,8),true,(30541/100000)⟩⟩, .regular ⟨.polynomial 37,[250, 35, 4],⟨areaIndex (2,4,9),true,(163283/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 6, 13],⟨areaIndex (2,5,8),true,(324867/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 37, 235],⟨areaIndex (2,5,9),true,(165239/500000)⟩⟩,
   .regular ⟨.polynomial 39,[244, 243, 15],⟨areaIndex (3,5,7),true,(310359/1000000)⟩⟩, .support 44 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [27, 31] ⟨areaIndex (0,1,4),true,(55059/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[43, 262, 273, 35, 0, 32],⟨areaIndex (1,4,7),false,(107223/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[44, 263, 274, 36, 27, 20, 245],⟨areaIndex (3,7,9),true,(131899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[234, 11, 274, 18, 290, 24, 270],⟨areaIndex (1,2,7),true,(94609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[233, 26, 14, 18, 289, 30, 279],⟨areaIndex (0,5,7),true,(32853/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(32853/250000)⟩, ⟨areaIndex (1,2,7),true,(94609/1000000)⟩, ⟨areaIndex (3,7,9),true,(131899/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(107223/250000)⟩, ⟨areaIndex (0,1,4),true,(55059/500000)⟩, ⟨areaIndex (3,5,7),true,(310359/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(165239/500000)⟩, ⟨areaIndex (2,5,8),true,(324867/1000000)⟩, ⟨areaIndex (2,4,9),true,(163283/500000)⟩,
   ⟨areaIndex (2,4,8),true,(30541/100000)⟩, ⟨areaIndex (1,4,8),true,(327093/1000000)⟩, ⟨areaIndex (0,3,4),true,(366303/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[234, 253, 10, 37, 241, 240],⟨areaIndex (0,1,8),false,(284033/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[235, 254, 11, 38, 291, 32, 281],⟨areaIndex (0,5,8),true,(199669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[38, 40, 268, 17, 26, 36, 24],⟨areaIndex (2,3,7),true,(187217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[39, 41, 269, 18, 275, 11, 38],⟨areaIndex (2,7,9),true,(133363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[236, 31, 263, 1, 29, 274, 272],⟨areaIndex (1,5,7),true,(2628/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[237, 32, 264, 2, 237],⟨areaIndex (3,4,7),false,(294261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[238, 33, 265, 3, 209, 261],⟨areaIndex (3,5,7),false,(743/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[210, 257, 14, 29, 239, 267],⟨areaIndex (2,4,8),false,(629663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 46, 22, 267, 300, 12, 40],⟨areaIndex (0,1,7),true,(64139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[238, 251, 5, 26, 18, 256, 252],⟨areaIndex (4,7,8),true,(58157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 259, 263, 281, 29],⟨areaIndex (1,3,8),true,(132897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 32, 260, 261, 245, 279, 14],⟨areaIndex (1,4,8),false,(664283/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(664283/1000000)⟩, ⟨areaIndex (1,3,8),true,(132897/1000000)⟩, ⟨areaIndex (4,7,8),true,(58157/500000)⟩,
   ⟨areaIndex (0,1,7),true,(64139/500000)⟩, ⟨areaIndex (2,4,8),false,(629663/1000000)⟩, ⟨areaIndex (3,5,7),false,(743/1250)⟩,
   ⟨areaIndex (3,4,7),false,(294261/500000)⟩, ⟨areaIndex (1,5,7),true,(2628/15625)⟩, ⟨areaIndex (2,7,9),true,(133363/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(187217/1000000)⟩, ⟨areaIndex (0,5,8),true,(199669/1000000)⟩, ⟨areaIndex (0,1,8),false,(284033/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 33, 261, 262, 273, 18, 8],⟨areaIndex (2,8,9),true,(136471/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 262],⟨areaIndex (2,3,4),true,(173989/250000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 297, 33],⟨areaIndex (0,1,3),true,(71921/200000)⟩⟩, .regular ⟨.polynomial 25,[6, 292, 281],⟨areaIndex (0,1,8),true,(157139/500000)⟩⟩,
   .regular ⟨.polynomial 26,[298, 14, 266],⟨areaIndex (0,3,5),true,(385669/1000000)⟩⟩, .regular ⟨.polynomial 27,[300, 293, 19],⟨areaIndex (0,3,9),true,(317899/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 284, 39],⟨areaIndex (1,5,8),true,(385551/1000000)⟩⟩, .regular ⟨.polynomial 29,[278, 33, 9],⟨areaIndex (2,4,8),true,(15271/50000)⟩⟩,
   .regular ⟨.polynomial 30,[273, 269, 10],⟨areaIndex (3,4,7),true,(151157/500000)⟩⟩, .regular ⟨.polynomial 3,[313, 292, 25, 45, 262],⟨areaIndex (1,2,4),true,(21637/200000)⟩⟩,
   .regular ⟨.polynomial 4,[314, 292, 312, 46, 263],⟨areaIndex (1,2,5),true,(104707/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 284, 295, 9, 253],⟨areaIndex (1,2,3),true,(95331/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(95331/1000000)⟩, ⟨areaIndex (1,2,5),true,(104707/1000000)⟩, ⟨areaIndex (1,2,4),true,(21637/200000)⟩,
   ⟨areaIndex (3,4,7),true,(151157/500000)⟩, ⟨areaIndex (2,4,8),true,(15271/50000)⟩, ⟨areaIndex (1,5,8),true,(385551/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(317899/1000000)⟩, ⟨areaIndex (0,3,5),true,(385669/1000000)⟩, ⟨areaIndex (0,1,8),true,(157139/500000)⟩,
   ⟨areaIndex (0,1,3),true,(71921/200000)⟩, ⟨areaIndex (2,3,4),true,(173989/250000)⟩, ⟨areaIndex (2,8,9),true,(136471/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[0, 276, 295, 285, 256],⟨areaIndex (1,3,9),true,(52919/500000)⟩⟩, .regular ⟨.polynomial 42,[11, 274, 22, 278, 19],⟨areaIndex (2,3,8),true,(139561/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 308, 292, 9, 7, 309, 267],⟨areaIndex (5,7,8),true,(124617/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 27, 282, 45, 287, 310, 230],⟨areaIndex (0,4,7),true,(30479/250000)⟩⟩,
   .regular ⟨.polynomial 13,[277, 6, 294, 14, 17, 287, 20],⟨areaIndex (1,3,7),true,(69199/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 288, 40, 30, 33, 26, 263],⟨areaIndex (0,2,7),true,(99297/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[285, 31, 298, 27, 300, 289, 264],⟨areaIndex (2,5,7),true,(52211/500000)⟩⟩, .regular ⟨.polynomial 15,[318, 281, 11, 14, 43, 286, 234],⟨areaIndex (0,4,8),true,(180847/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 37, 291, 302, 33, 287, 235],⟨areaIndex (1,4,7),true,(117879/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 23, 19, 299, 11, 282, 267],⟨areaIndex (2,7,8),true,(96117/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 276, 289, 30, 294, 36, 237],⟨areaIndex (4,7,9),true,(100533/1000000)⟩⟩, .regular ⟨.polynomial 36,[317, 3, 288],⟨areaIndex (0,3,4),true,(366847/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(366847/1000000)⟩, ⟨areaIndex (4,7,9),true,(100533/1000000)⟩, ⟨areaIndex (2,7,8),true,(96117/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(117879/1000000)⟩, ⟨areaIndex (0,4,8),true,(180847/1000000)⟩, ⟨areaIndex (2,5,7),true,(52211/500000)⟩,
   ⟨areaIndex (0,2,7),true,(99297/1000000)⟩, ⟨areaIndex (1,3,7),true,(69199/500000)⟩, ⟨areaIndex (0,4,7),true,(30479/250000)⟩,
   ⟨areaIndex (5,7,8),true,(124617/1000000)⟩, ⟨areaIndex (2,3,8),true,(139561/1000000)⟩, ⟨areaIndex (1,3,9),true,(52919/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[3, 302, 26],⟨areaIndex (1,4,8),true,(327193/1000000)⟩⟩, .regular ⟨.polynomial 22,[296, 3, 27],⟨areaIndex (2,4,8),true,(305431/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[297, 34, 3],⟨areaIndex (2,4,9),true,(20431/62500)⟩⟩, .regular ⟨.polynomial 38,[8, 5, 12],⟨areaIndex (2,5,8),true,(81289/250000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 36, 282],⟨areaIndex (2,5,9),true,(66157/200000)⟩⟩, .regular ⟨.polynomial 39,[291, 290, 14],⟨areaIndex (3,5,7),true,(310617/1000000)⟩⟩,
   .support 44 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [26, 30] ⟨areaIndex (0,1,4),true,(55101/500000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[42, 309, 320, 34, 0, 31],⟨areaIndex (1,4,7),false,(214369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[43, 310, 321, 35, 26, 19, 292],⟨areaIndex (3,7,9),true,(1649/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[281, 10, 321, 17, 337, 23, 317],⟨areaIndex (1,2,7),true,(47307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[280, 25, 13, 17, 336, 29, 326],⟨areaIndex (0,5,7),true,(65807/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[281, 300, 10, 36, 288, 287],⟨areaIndex (0,1,8),false,(284017/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(284017/500000)⟩, ⟨areaIndex (0,5,7),true,(65807/500000)⟩, ⟨areaIndex (1,2,7),true,(47307/500000)⟩,
   ⟨areaIndex (3,7,9),true,(1649/12500)⟩, ⟨areaIndex (1,4,7),false,(214369/500000)⟩, ⟨areaIndex (0,1,4),true,(55101/500000)⟩,
   ⟨areaIndex (3,5,7),true,(310617/1000000)⟩, ⟨areaIndex (2,5,9),true,(66157/200000)⟩, ⟨areaIndex (2,5,8),true,(81289/250000)⟩,
   ⟨areaIndex (2,4,9),true,(20431/62500)⟩, ⟨areaIndex (2,4,8),true,(305431/1000000)⟩, ⟨areaIndex (1,4,8),true,(327193/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[282, 301, 11, 37, 338, 31, 328],⟨areaIndex (0,5,8),true,(100091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 39, 315, 16, 25, 35, 23],⟨areaIndex (2,3,7),true,(187267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 40, 316, 17, 322, 11, 37],⟨areaIndex (2,7,9),true,(133459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[283, 30, 310, 1, 28, 321, 319],⟨areaIndex (1,5,7),true,(84097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[284, 31, 311, 2, 284],⟨areaIndex (3,4,7),false,(73559/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[285, 32, 312, 3, 256, 308],⟨areaIndex (3,5,7),false,(594343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[257, 304, 14, 28, 286, 314],⟨areaIndex (2,4,8),false,(62959/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 45, 21, 314, 347, 12, 39],⟨areaIndex (0,1,7),true,(16039/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[285, 298, 5, 25, 18, 303, 299],⟨areaIndex (4,7,8),true,(29079/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 306, 310, 328, 28],⟨areaIndex (1,3,8),true,(3323/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 31, 307, 308, 292, 326, 14],⟨areaIndex (1,4,8),false,(166059/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 32, 308, 309, 320, 18, 8],⟨areaIndex (2,8,9),true,(68269/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(68269/500000)⟩, ⟨areaIndex (1,4,8),false,(166059/250000)⟩, ⟨areaIndex (1,3,8),true,(3323/25000)⟩,
   ⟨areaIndex (4,7,8),true,(29079/250000)⟩, ⟨areaIndex (0,1,7),true,(16039/125000)⟩, ⟨areaIndex (2,4,8),false,(62959/100000)⟩,
   ⟨areaIndex (3,5,7),false,(594343/1000000)⟩, ⟨areaIndex (3,4,7),false,(73559/125000)⟩, ⟨areaIndex (1,5,7),true,(84097/500000)⟩,
   ⟨areaIndex (2,7,9),true,(133459/1000000)⟩, ⟨areaIndex (2,3,7),true,(187267/1000000)⟩, ⟨areaIndex (0,5,8),true,(100091/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[26, 309],⟨areaIndex (2,3,4),true,(695967/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 344, 32],⟨areaIndex (0,1,3),true,(35971/100000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 339, 328],⟨areaIndex (0,1,8),true,(39289/125000)⟩⟩, .regular ⟨.polynomial 26,[345, 14, 313],⟨areaIndex (0,3,5),true,(193091/500000)⟩⟩,
   .regular ⟨.polynomial 27,[347, 340, 19],⟨areaIndex (0,3,9),true,(1987/6250)⟩⟩, .regular ⟨.polynomial 28,[13, 331, 38],⟨areaIndex (1,5,8),true,(385811/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[319, 315, 9],⟨areaIndex (3,4,7),true,(75579/250000)⟩⟩, .regular ⟨.polynomial 3,[359, 338, 24, 43, 308],⟨areaIndex (1,2,4),true,(54099/500000)⟩⟩,
   .regular ⟨.polynomial 4,[360, 338, 358, 44, 309],⟨areaIndex (1,2,5),true,(26177/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 330, 341, 8, 299],⟨areaIndex (1,2,3),true,(47667/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 322, 341, 331, 302],⟨areaIndex (1,3,9),true,(105839/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 320, 21, 324, 18],⟨areaIndex (2,3,8),true,(139583/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(139583/1000000)⟩, ⟨areaIndex (1,3,9),true,(105839/1000000)⟩, ⟨areaIndex (1,2,3),true,(47667/500000)⟩,
   ⟨areaIndex (1,2,5),true,(26177/250000)⟩, ⟨areaIndex (1,2,4),true,(54099/500000)⟩, ⟨areaIndex (3,4,7),true,(75579/250000)⟩,
   ⟨areaIndex (1,5,8),true,(385811/1000000)⟩, ⟨areaIndex (0,3,9),true,(1987/6250)⟩, ⟨areaIndex (0,3,5),true,(193091/500000)⟩,
   ⟨areaIndex (0,1,8),true,(39289/125000)⟩, ⟨areaIndex (0,1,3),true,(35971/100000)⟩, ⟨areaIndex (2,3,4),true,(695967/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[20, 354, 338, 8, 6, 355, 313],⟨areaIndex (5,7,8),true,(1559/12500)⟩⟩, .regular ⟨.polynomial 45,[12, 26, 328, 43, 333, 356, 276],⟨areaIndex (0,4,7),true,(1221/10000)⟩⟩,
   .regular ⟨.polynomial 13,[323, 6, 340, 13, 16, 333, 19],⟨areaIndex (1,3,7),true,(138421/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 334, 39, 29, 32, 25, 309],⟨areaIndex (0,2,7),true,(99391/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[331, 30, 344, 26, 346, 335, 310],⟨areaIndex (2,5,7),true,(104429/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 35, 336, 347, 31, 332, 280],⟨areaIndex (1,4,7),true,(23583/200000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 21, 17, 344, 10, 327, 312],⟨areaIndex (2,7,8),true,(2403/25000)⟩⟩, .regular ⟨.polynomial 46,[18, 321, 334, 28, 339, 34, 282],⟨areaIndex (4,7,9),true,(100547/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 346, 23],⟨areaIndex (1,4,8),true,(327231/1000000)⟩⟩, .regular ⟨.polynomial 37,[340, 30, 1],⟨areaIndex (2,4,9),true,(163503/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 3, 9],⟨areaIndex (2,5,8),true,(325269/1000000)⟩⟩, .regular ⟨.polynomial 39,[333, 332, 10],⟨areaIndex (3,5,7),true,(971/3125)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(971/3125)⟩, ⟨areaIndex (2,5,8),true,(325269/1000000)⟩, ⟨areaIndex (2,4,9),true,(163503/500000)⟩,
   ⟨areaIndex (1,4,8),true,(327231/1000000)⟩, ⟨areaIndex (4,7,9),true,(100547/1000000)⟩, ⟨areaIndex (2,7,8),true,(2403/25000)⟩,
   ⟨areaIndex (1,4,7),true,(23583/200000)⟩, ⟨areaIndex (2,5,7),true,(104429/1000000)⟩, ⟨areaIndex (0,2,7),true,(99391/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(138421/1000000)⟩, ⟨areaIndex (0,4,7),true,(1221/10000)⟩, ⟨areaIndex (5,7,8),true,(1559/12500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.support 44 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 25] ⟨areaIndex (0,1,4),true,(27557/250000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[37, 351, 362, 29, 0, 26],⟨areaIndex (1,4,7),false,(428689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[38, 352, 363, 30, 21, 15, 334],⟨areaIndex (3,7,9),true,(65963/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[323, 7, 363, 13, 379, 19, 359],⟨areaIndex (1,2,7),true,(18923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[322, 21, 10, 13, 378, 24, 368],⟨areaIndex (0,5,7),true,(65847/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[323, 342, 8, 31, 330, 329],⟨areaIndex (0,1,8),false,(568023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[324, 343, 9, 32, 380, 26, 370],⟨areaIndex (0,5,8),true,(100191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[32, 34, 357, 13, 21, 30, 19],⟨areaIndex (2,3,7),true,(187283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[33, 35, 358, 14, 364, 10, 32],⟨areaIndex (2,7,9),true,(33373/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[325, 26, 352, 1, 24, 363, 361],⟨areaIndex (1,5,7),true,(33639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[326, 27, 353, 2, 326],⟨areaIndex (3,4,7),false,(73557/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[327, 28, 354, 3, 298, 350],⟨areaIndex (3,5,7),false,(148581/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(148581/250000)⟩, ⟨areaIndex (3,4,7),false,(73557/125000)⟩, ⟨areaIndex (1,5,7),true,(33639/200000)⟩,
   ⟨areaIndex (2,7,9),true,(33373/250000)⟩, ⟨areaIndex (2,3,7),true,(187283/1000000)⟩, ⟨areaIndex (0,5,8),true,(100191/500000)⟩,
   ⟨areaIndex (0,1,8),false,(568023/1000000)⟩, ⟨areaIndex (0,5,7),true,(65847/500000)⟩, ⟨areaIndex (1,2,7),true,(18923/200000)⟩,
   ⟨areaIndex (3,7,9),true,(65963/500000)⟩, ⟨areaIndex (1,4,7),false,(428689/1000000)⟩, ⟨areaIndex (0,1,4),true,(27557/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[299, 346, 13, 24, 328, 356],⟨areaIndex (2,4,8),false,(314783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 40, 18, 356, 389, 12, 34],⟨areaIndex (0,1,7),true,(64161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 41, 347, 351, 369, 23],⟨areaIndex (1,3,8),true,(132927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 42, 348, 352, 38, 7],⟨areaIndex (2,3,8),true,(139589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 27, 349, 350, 334, 368, 14],⟨areaIndex (1,4,8),false,(664221/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 350],⟨areaIndex (2,3,4),true,(69597/100000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 379, 368],⟨areaIndex (0,1,8),true,(157161/500000)⟩⟩, .regular ⟨.polynomial 26,[385, 12, 353],⟨areaIndex (0,3,5),true,(193191/500000)⟩⟩,
   .regular ⟨.polynomial 27,[387, 380, 17],⟨areaIndex (0,3,9),true,(158963/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 371, 32],⟨areaIndex (1,5,8),true,(77183/200000)⟩⟩,
   .regular ⟨.polynomial 3,[398, 377, 21, 36, 347],⟨areaIndex (1,2,4),true,(54101/500000)⟩⟩, .regular ⟨.polynomial 4,[399, 377, 397, 37, 348],⟨areaIndex (1,2,5),true,(104709/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(104709/1000000)⟩, ⟨areaIndex (1,2,4),true,(54101/500000)⟩, ⟨areaIndex (1,5,8),true,(77183/200000)⟩,
   ⟨areaIndex (0,3,9),true,(158963/500000)⟩, ⟨areaIndex (0,3,5),true,(193191/500000)⟩, ⟨areaIndex (0,1,8),true,(157161/500000)⟩,
   ⟨areaIndex (2,3,4),true,(69597/100000)⟩, ⟨areaIndex (1,4,8),false,(664221/1000000)⟩, ⟨areaIndex (2,3,8),true,(139589/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(132927/1000000)⟩, ⟨areaIndex (0,1,7),true,(64161/500000)⟩, ⟨areaIndex (2,4,8),false,(314783/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 32,[14, 390, 374, 4, 2, 391, 349],⟨areaIndex (5,7,8),true,(3119/25000)⟩⟩, .regular ⟨.polynomial 45,[7, 20, 364, 33, 369, 392, 312],⟨areaIndex (0,4,7),true,(30543/250000)⟩⟩,
   .regular ⟨.polynomial 13,[359, 3, 376, 8, 11, 369, 13],⟨areaIndex (1,3,7),true,(138429/1000000)⟩⟩, .regular ⟨.polynomial 14,[366, 23, 379, 19, 381, 370, 345],⟨areaIndex (2,5,7),true,(104431/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 28, 371, 382, 24, 367, 315],⟨areaIndex (1,4,7),true,(117929/1000000)⟩⟩, .regular ⟨.polynomial 16,[43, 56, 11, 379, 6, 362, 347],⟨areaIndex (2,7,8),true,(96121/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 356, 369, 21, 374, 27, 317],⟨areaIndex (4,7,9),true,(100551/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 381, 58],⟨areaIndex (1,4,8),true,(65449/200000)⟩⟩,
   .regular ⟨.polynomial 22,[375, 2, 59],⟨areaIndex (2,4,8),true,(305437/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 3, 8],⟨areaIndex (2,5,8),true,(5083/15625)⟩⟩,
   .regular ⟨.polynomial 39,[368, 367, 9],⟨areaIndex (3,5,7),true,(7769/25000)⟩⟩, .support 44 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [16, 18] ⟨areaIndex (0,1,4),true,(27559/250000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(27559/250000)⟩, ⟨areaIndex (3,5,7),true,(7769/25000)⟩, ⟨areaIndex (2,5,8),true,(5083/15625)⟩,
   ⟨areaIndex (2,4,8),true,(305437/1000000)⟩, ⟨areaIndex (1,4,8),true,(65449/200000)⟩, ⟨areaIndex (4,7,9),true,(100551/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(96121/1000000)⟩, ⟨areaIndex (1,4,7),true,(117929/1000000)⟩, ⟨areaIndex (2,5,7),true,(104431/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(138429/1000000)⟩, ⟨areaIndex (0,4,7),true,(30543/250000)⟩, ⟨areaIndex (5,7,8),true,(3119/25000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[30, 386, 397, 22, 0, 19],⟨areaIndex (1,4,7),false,(428673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[31, 387, 398, 23, 16, 50, 369],⟨areaIndex (3,7,9),true,(16491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[358, 7, 398, 12, 414, 15, 394],⟨areaIndex (1,2,7),true,(11827/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[357, 376, 7, 24, 364, 363],⟨areaIndex (0,1,8),false,(28401/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[358, 377, 8, 25, 414, 20, 404],⟨areaIndex (0,5,8),true,(10023/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[24, 68, 391, 12, 55, 23, 25],⟨areaIndex (2,3,7),true,(23411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[358, 59, 385, 0, 18, 396, 394],⟨areaIndex (1,5,7),true,(42049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[359, 60, 386, 1, 359],⟨areaIndex (3,4,7),false,(588451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[360, 61, 387, 2, 331, 383],⟨areaIndex (3,5,7),false,(297159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[332, 379, 11, 29, 361, 389],⟨areaIndex (2,4,8),false,(629559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 73, 16, 389, 422, 10, 27],⟨areaIndex (0,1,7),true,(5133/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 74, 380, 384, 402, 20],⟨areaIndex (1,3,8),true,(132929/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(132929/1000000)⟩, ⟨areaIndex (0,1,7),true,(5133/40000)⟩, ⟨areaIndex (2,4,8),false,(629559/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(297159/500000)⟩, ⟨areaIndex (3,4,7),false,(588451/1000000)⟩, ⟨areaIndex (1,5,7),true,(42049/250000)⟩,
   ⟨areaIndex (2,3,7),true,(23411/125000)⟩, ⟨areaIndex (0,5,8),true,(10023/50000)⟩, ⟨areaIndex (0,1,8),false,(28401/50000)⟩,
   ⟨areaIndex (1,2,7),true,(11827/125000)⟩, ⟨areaIndex (3,7,9),true,(16491/125000)⟩, ⟨areaIndex (1,4,7),false,(428673/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[3, 23, 381, 382, 366, 400, 11],⟨areaIndex (1,4,8),false,(664217/1000000)⟩⟩, .regular ⟨.polynomial 40,[19, 382],⟨areaIndex (2,3,4),true,(695971/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 383],⟨areaIndex (2,3,5),true,(695971/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 412, 401],⟨areaIndex (0,1,8),true,(12573/40000)⟩⟩,
   .regular ⟨.polynomial 26,[418, 11, 386],⟨areaIndex (0,3,5),true,(19323/50000)⟩⟩, .regular ⟨.polynomial 27,[420, 413, 15],⟨areaIndex (0,3,9),true,(39741/125000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 404, 29],⟨areaIndex (1,5,8),true,(96489/250000)⟩⟩, .regular ⟨.polynomial 3,[431, 410, 19, 69, 380],⟨areaIndex (1,2,4),true,(108203/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 401, 412, 6, 370],⟨areaIndex (1,2,3),true,(19067/200000)⟩⟩, .regular ⟨.polynomial 42,[7, 390, 15, 394, 13],⟨areaIndex (2,3,8),true,(17449/125000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 424, 408, 5, 3, 425, 383],⟨areaIndex (5,7,8),true,(15597/125000)⟩⟩, .regular ⟨.polynomial 13,[392, 3, 409, 9, 11, 402, 13],⟨areaIndex (1,3,7),true,(138431/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(138431/1000000)⟩, ⟨areaIndex (5,7,8),true,(15597/125000)⟩, ⟨areaIndex (2,3,8),true,(17449/125000)⟩,
   ⟨areaIndex (1,2,3),true,(19067/200000)⟩, ⟨areaIndex (1,2,4),true,(108203/1000000)⟩, ⟨areaIndex (1,5,8),true,(96489/250000)⟩,
   ⟨areaIndex (0,3,9),true,(39741/125000)⟩, ⟨areaIndex (0,3,5),true,(19323/50000)⟩, ⟨areaIndex (0,1,8),true,(12573/40000)⟩,
   ⟨areaIndex (2,3,5),true,(695971/1000000)⟩, ⟨areaIndex (2,3,4),true,(695971/1000000)⟩, ⟨areaIndex (1,4,8),false,(664217/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 35,[4, 25, 403, 414, 21, 399, 347],⟨areaIndex (1,4,7),true,(58967/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 411, 88],⟨areaIndex (1,4,8),true,(1309/4000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 32, 3],⟨areaIndex (2,5,8),true,(20333/62500)⟩⟩, .support 44 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [11, 14] ⟨areaIndex (0,1,4),true,(55119/500000)⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (3,4,5),false,(304029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[25, 415, 426, 18, 1, 16],⟨areaIndex (1,4,7),false,(428669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[384, 403, 4, 18, 391, 390],⟨areaIndex (0,1,8),false,(568019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[385, 404, 5, 19, 441, 14, 431],⟨areaIndex (0,5,8),true,(20049/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[19, 95, 418, 7, 11, 18, 10],⟨areaIndex (2,3,7),true,(18729/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[385, 86, 412, 0, 385],⟨areaIndex (3,4,7),false,(588449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[386, 87, 413, 1, 357, 409],⟨areaIndex (3,5,7),false,(148579/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[358, 405, 8, 13, 387, 415],⟨areaIndex (2,4,8),false,(157389/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(157389/250000)⟩, ⟨areaIndex (3,5,7),false,(148579/250000)⟩, ⟨areaIndex (3,4,7),false,(588449/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(18729/100000)⟩, ⟨areaIndex (0,5,8),true,(20049/100000)⟩, ⟨areaIndex (0,1,8),false,(568019/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(428669/1000000)⟩, ⟨areaIndex (3,4,5),false,(304029/1000000)⟩, ⟨areaIndex (0,1,4),true,(55119/500000)⟩,
   ⟨areaIndex (2,5,8),true,(20333/62500)⟩, ⟨areaIndex (1,4,8),true,(1309/4000)⟩, ⟨areaIndex (1,4,7),true,(58967/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 99, 42, 415, 448, 8, 20],⟨areaIndex (0,1,7),true,(64163/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 100, 406, 410, 428, 13],⟨areaIndex (1,3,8),true,(13293/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[3, 15, 407, 408, 392, 426, 8],⟨areaIndex (1,4,8),false,(132843/200000)⟩⟩, .regular ⟨.polynomial 25,[2, 436, 425],⟨areaIndex (0,1,8),true,(157163/500000)⟩⟩,
   .regular ⟨.polynomial 26,[442, 8, 410],⟨areaIndex (0,3,5),true,(38649/100000)⟩⟩, .regular ⟨.polynomial 3,[453, 432, 13, 20, 402],⟨areaIndex (1,2,4),true,(27051/250000)⟩⟩,
   .regular ⟨.polynomial 13,[411, 0, 428, 28, 4, 421, 6],⟨areaIndex (1,3,7),true,(2163/15625)⟩⟩, .regular ⟨.polynomial 17,[6, 446, 0],⟨areaIndex (0,1,3),true,(179879/500000)⟩⟩,
   .support 44 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [4, 5] ⟨areaIndex (0,1,4),true,(110239/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[14, 431, 442, 8, 0, 6],⟨areaIndex (1,4,7),false,(428667/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(428667/1000000)⟩, ⟨areaIndex (0,1,4),true,(110239/1000000)⟩, ⟨areaIndex (0,1,3),true,(179879/500000)⟩,
   ⟨areaIndex (1,3,7),true,(2163/15625)⟩, ⟨areaIndex (1,2,4),true,(27051/250000)⟩, ⟨areaIndex (0,3,5),true,(38649/100000)⟩,
   ⟨areaIndex (0,1,8),true,(157163/500000)⟩, ⟨areaIndex (1,4,8),false,(132843/200000)⟩, ⟨areaIndex (1,3,8),true,(13293/100000)⟩,
   ⟨areaIndex (0,1,7),true,(64163/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(179879/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(38649/100000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(39741/125000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(2163/15625)⟩, ⟨areaIndex (1,4,7),false,(428667/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(695971/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(305437/1000000)⟩, ⟨areaIndex (3,4,5),false,(304029/1000000)⟩, ⟨areaIndex (3,4,7),true,(75579/250000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmpStage1
