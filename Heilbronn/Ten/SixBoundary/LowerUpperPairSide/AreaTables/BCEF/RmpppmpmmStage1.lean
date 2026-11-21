module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(334733/500000)), ((21139/200000),(518687/1000000)), ((93717/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((237271/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((51321/200000),(181481/250000)), ((212863/1000000),(624617/1000000)), ((293937/1000000),(907/1000)), ((467977/1000000),(879731/1000000)), ((71/100),(1)), ((119863/1000000),(109661/200000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(191284319/200000000)⟩,
   ⟨areaIndex (2,3,4),false,(86055623/100000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(341283723871/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(189967/250000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191284319/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (86055623/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (341283723871/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (189967/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 2 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 0 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 1 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,8,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,2,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,4,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,4,9) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 4 1 3 5 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 4 1 3 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 1 5 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 7 1 3 5 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 8 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,2,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,5,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (1,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,3,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 38, 24],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 0,[7, 42, 25],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 43, 23],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 31, 24],⟨areaIndex (2,3,8),false,(292211/500000)⟩⟩,
   .regular ⟨.polynomial 3,[53, 44, 49, 48, 8],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 4,[49, 41, 47, 43, 4],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 38, 51, 39, 15],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 6,[2, 30, 51, 39, 10],⟨areaIndex (1,3,9),true,(26951/250000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 29, 49, 41, 13],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩, .regular ⟨.polynomial 8,[57, 30, 52, 37, 11],⟨areaIndex (1,5,8),true,(211491/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 26, 44, 34, 8],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 10,[44, 47, 32, 58, 39, 53, 7],⟨areaIndex (1,5,7),true,(84817/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(84817/500000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (1,5,8),true,(211491/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,3,9),true,(26951/250000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩,
   ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (2,3,8),false,(292211/500000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[28, 71, 62, 37, 66, 33, 12],⟨areaIndex (0,4,8),true,(19123/200000)⟩⟩, .regular ⟨.polynomial 12,[29, 56, 47, 38, 50, 34, 13],⟨areaIndex (1,4,8),true,(71511/500000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 30, 7, 38, 46, 33, 14],⟨areaIndex (2,4,8),true,(2039/20000)⟩⟩, .regular ⟨.polynomial 14,[72, 2, 39],⟨areaIndex (0,3,4),true,(56323/200000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 2, 40],⟨areaIndex (1,3,8),false,(658283/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 2, 41],⟨areaIndex (2,3,4),true,(400001/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[42, 7, 34],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[54],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(599999/1000000)⟩⟩, .regular ⟨.polynomial 20,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(599999/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩,
   ⟨areaIndex (2,3,4),true,(400001/1000000)⟩, ⟨areaIndex (1,3,8),false,(658283/1000000)⟩, ⟨areaIndex (0,3,4),true,(56323/200000)⟩,
   ⟨areaIndex (2,4,8),true,(2039/20000)⟩, ⟨areaIndex (1,4,8),true,(71511/500000)⟩, ⟨areaIndex (0,4,8),true,(19123/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[38, 54, 79, 85, 74, 50, 40],⟨areaIndex (7,8,9),true,(113439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[38, 46, 78, 82, 85, 57, 18],⟨areaIndex (2,8,9),true,(23579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[36, 1, 77, 78, 90, 72, 71],⟨areaIndex (1,2,7),true,(28941/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[35, 57, 21, 0, 61, 1, 43],⟨areaIndex (7,8,9),true,(115469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[35, 55, 64, 1, 67, 59, 47],⟨areaIndex (4,5,7),true,(15009/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[35, 53, 15, 70, 91, 88, 85],⟨areaIndex (0,5,8),true,(61373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[36, 54, 16, 71, 22, 11],⟨areaIndex (3,8,9),true,(50117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[36, 53, 19, 73, 76, 63, 24],⟨areaIndex (2,7,9),true,(9417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[37, 53, 22, 73, 77, 64, 25],⟨areaIndex (2,8,9),true,(96511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[16, 53, 69, 75, 96, 17, 20],⟨areaIndex (0,4,7),true,(30829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[17, 54, 70, 76, 96, 93, 4],⟨areaIndex (0,5,7),true,(123479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[18, 55, 71, 77, 79, 21],⟨areaIndex (1,4,7),true,(118251/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(118251/1000000)⟩, ⟨areaIndex (0,5,7),true,(123479/1000000)⟩, ⟨areaIndex (0,4,7),true,(30829/250000)⟩,
   ⟨areaIndex (2,8,9),true,(96511/1000000)⟩, ⟨areaIndex (2,7,9),true,(9417/100000)⟩, ⟨areaIndex (3,8,9),true,(50117/500000)⟩,
   ⟨areaIndex (0,5,8),true,(61373/500000)⟩, ⟨areaIndex (4,5,7),true,(15009/125000)⟩, ⟨areaIndex (7,8,9),true,(115469/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(28941/250000)⟩, ⟨areaIndex (2,8,9),true,(23579/250000)⟩, ⟨areaIndex (7,8,9),true,(113439/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 60, 21, 27, 96, 48, 47],⟨areaIndex (0,8,9),false,(148293/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 61, 22, 28, 46, 45],⟨areaIndex (1,2,8),false,(26569/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[17, 59, 66, 29, 33, 43],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 10, 68, 69, 21, 72],⟨areaIndex (2,3,7),true,(16957/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 11, 69, 70, 16, 18],⟨areaIndex (3,4,7),false,(13623/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 59, 61, 65, 100, 97, 6],⟨areaIndex (0,5,8),true,(25989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[43, 58, 11, 66, 18, 74],⟨areaIndex (2,3,8),false,(257651/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[44, 59, 12, 67, 3, 73, 11],⟨areaIndex (2,7,8),true,(103417/1000000)⟩⟩,
   .support 21 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [88, 45] ⟨areaIndex (1,4,9),true,(160391/500000)⟩, .regular ⟨.polynomial 22,[1, 65],⟨areaIndex (2,3,5),true,(703267/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[103, 4, 67],⟨areaIndex (0,3,5),true,(63189/200000)⟩⟩, .regular ⟨.polynomial 24,[99, 98, 19],⟨areaIndex (0,8,9),true,(301469/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(301469/1000000)⟩, ⟨areaIndex (0,3,5),true,(63189/200000)⟩, ⟨areaIndex (2,3,5),true,(703267/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(160391/500000)⟩, ⟨areaIndex (2,7,8),true,(103417/1000000)⟩, ⟨areaIndex (2,3,8),false,(257651/500000)⟩,
   ⟨areaIndex (0,5,8),true,(25989/200000)⟩, ⟨areaIndex (3,4,7),false,(13623/25000)⟩, ⟨areaIndex (2,3,7),true,(16957/100000)⟩,
   ⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (1,2,8),false,(26569/40000)⟩, ⟨areaIndex (0,8,9),false,(148293/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[21, 12, 78],⟨areaIndex (1,2,4),true,(65403/200000)⟩⟩, .regular ⟨.polynomial 26,[22, 85, 5],⟨areaIndex (1,2,8),true,(312181/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[86, 85, 22],⟨areaIndex (1,8,9),true,(301469/1000000)⟩⟩, .regular ⟨.polynomial 28,[81, 80, 22],⟨areaIndex (2,4,5),true,(38259/125000)⟩⟩,
   .regular ⟨.polynomial 29,[81, 8, 67],⟨areaIndex (2,5,8),true,(289417/1000000)⟩⟩, .regular ⟨.polynomial 30,[77, 22, 69],⟨areaIndex (3,4,9),true,(143117/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 46, 99, 98, 58],⟨areaIndex (1,2,3),true,(11159/100000)⟩⟩, .regular ⟨.polynomial 4,[99, 91, 97, 41, 16],⟨areaIndex (1,4,7),true,(135689/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[36, 88, 101, 10, 65],⟨areaIndex (2,5,9),true,(539/5000)⟩⟩, .regular ⟨.polynomial 6,[2, 3, 101, 89, 33],⟨areaIndex (1,3,9),true,(66909/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 79, 99, 12, 63],⟨areaIndex (2,3,8),true,(652/3125)⟩⟩, .regular ⟨.polynomial 9,[100, 75, 8, 83, 57],⟨areaIndex (3,8,9),true,(25839/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(25839/250000)⟩, ⟨areaIndex (2,3,8),true,(652/3125)⟩, ⟨areaIndex (1,3,9),true,(66909/500000)⟩,
   ⟨areaIndex (2,5,9),true,(539/5000)⟩, ⟨areaIndex (1,4,7),true,(135689/1000000)⟩, ⟨areaIndex (1,2,3),true,(11159/100000)⟩,
   ⟨areaIndex (3,4,9),true,(143117/500000)⟩, ⟨areaIndex (2,5,8),true,(289417/1000000)⟩, ⟨areaIndex (2,4,5),true,(38259/125000)⟩,
   ⟨areaIndex (1,8,9),true,(301469/1000000)⟩, ⟨areaIndex (1,2,8),true,(312181/1000000)⟩, ⟨areaIndex (1,2,4),true,(65403/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[14, 96, 81, 33, 7, 102, 17],⟨areaIndex (1,5,7),true,(200049/1000000)⟩⟩, .regular ⟨.polynomial 31,[104, 46, 82, 12, 102, 9, 37],⟨areaIndex (1,5,8),true,(258751/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[104, 47, 98, 44, 103, 92, 70],⟨areaIndex (3,7,8),true,(93607/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 48, 99, 11, 1, 93, 71],⟨areaIndex (5,7,8),true,(93987/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[107, 20, 85, 37, 105, 93, 61],⟨areaIndex (2,3,7),true,(43873/250000)⟩⟩, .regular ⟨.polynomial 12,[81, 108, 14, 90, 20, 86, 65],⟨areaIndex (1,4,8),true,(75181/500000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 82, 9, 90, 98, 85, 66],⟨areaIndex (2,4,8),true,(25819/250000)⟩⟩, .regular ⟨.polynomial 35,[92, 34, 15, 7, 21, 83, 43],⟨areaIndex (5,8,9),true,(147037/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 12, 98],⟨areaIndex (1,2,4),true,(344453/1000000)⟩⟩, .regular ⟨.polynomial 37,[111, 105, 6],⟨areaIndex (1,3,8),true,(279607/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 3, 94],⟨areaIndex (2,3,4),true,(101229/250000)⟩⟩, .regular ⟨.polynomial 38,[100, 27, 7],⟨areaIndex (2,5,8),true,(72601/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(72601/250000)⟩, ⟨areaIndex (2,3,4),true,(101229/250000)⟩, ⟨areaIndex (1,3,8),true,(279607/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(344453/1000000)⟩, ⟨areaIndex (5,8,9),true,(147037/1000000)⟩, ⟨areaIndex (2,4,8),true,(25819/250000)⟩,
   ⟨areaIndex (1,4,8),true,(75181/500000)⟩, ⟨areaIndex (2,3,7),true,(43873/250000)⟩, ⟨areaIndex (5,7,8),true,(93987/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(93607/1000000)⟩, ⟨areaIndex (1,5,8),true,(258751/1000000)⟩, ⟨areaIndex (1,5,7),true,(200049/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 39,[93, 9, 8],⟨areaIndex (3,5,7),true,(140297/500000)⟩⟩, .regular ⟨.polynomial 40,[94, 13, 5],⟨areaIndex (3,5,9),true,(343393/1000000)⟩⟩,
   .support 41 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 51] ⟨areaIndex (1,2,5),true,(35607/250000)⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [25, 36] ⟨areaIndex (1,2,3),true,(68557/500000)⟩,
   .regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(296733/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(148771/250000)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(86741/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[93, 109, 45, 140, 31, 46, 95],⟨areaIndex (7,8,9),true,(5821/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[43, 0, 131, 132, 144, 30, 125],⟨areaIndex (1,2,7),true,(120491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[89, 111, 25, 0, 30, 48, 97],⟨areaIndex (7,8,9),true,(118601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[44, 38, 118, 1, 121, 30, 101],⟨areaIndex (4,5,7),true,(124809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[89, 107, 17, 13, 145, 36, 139],⟨areaIndex (0,5,8),true,(32621/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(32621/250000)⟩, ⟨areaIndex (4,5,7),true,(124809/1000000)⟩, ⟨areaIndex (7,8,9),true,(118601/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(120491/1000000)⟩, ⟨areaIndex (7,8,9),true,(5821/50000)⟩, ⟨areaIndex (2,3,4),false,(86741/125000)⟩,
   ⟨areaIndex (2,4,5),false,(148771/250000)⟩, ⟨areaIndex (3,4,5),false,(296733/1000000)⟩, ⟨areaIndex (1,2,3),true,(68557/500000)⟩,
   ⟨areaIndex (1,2,5),true,(35607/250000)⟩, ⟨areaIndex (3,5,9),true,(343393/1000000)⟩, ⟨areaIndex (3,5,7),true,(140297/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[89, 11, 23, 126, 129, 116, 27],⟨areaIndex (2,7,9),true,(9439/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[90, 106, 23, 15, 90],⟨areaIndex (1,5,8),false,(154391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[91, 107, 24, 16, 10, 40],⟨areaIndex (2,3,8),true,(52867/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[92, 108, 25, 17, 132, 119, 30],⟨areaIndex (2,8,9),true,(97179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[93, 109, 26, 18, 30, 14],⟨areaIndex (3,8,9),true,(3423/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[50, 26, 125, 131, 151, 42, 5],⟨areaIndex (0,5,7),true,(67609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[51, 27, 126, 132, 134, 24],⟨areaIndex (1,4,7),true,(136879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 115, 24, 4, 151, 103, 102],⟨areaIndex (0,8,9),false,(735877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 116, 25, 5, 101, 100],⟨areaIndex (1,2,8),false,(659713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[72, 114, 21, 6, 17, 98],⟨areaIndex (1,3,8),false,(11151/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 11, 123, 124, 15, 17],⟨areaIndex (3,4,7),false,(523407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 113, 32, 119, 48, 151, 5],⟨areaIndex (0,5,8),true,(70057/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(70057/500000)⟩, ⟨areaIndex (3,4,7),false,(523407/1000000)⟩, ⟨areaIndex (1,3,8),false,(11151/20000)⟩,
   ⟨areaIndex (1,2,8),false,(659713/1000000)⟩, ⟨areaIndex (0,8,9),false,(735877/1000000)⟩, ⟨areaIndex (1,4,7),true,(136879/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(67609/500000)⟩, ⟨areaIndex (3,8,9),true,(3423/31250)⟩, ⟨areaIndex (2,8,9),true,(97179/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(52867/250000)⟩, ⟨areaIndex (1,5,8),false,(154391/250000)⟩, ⟨areaIndex (2,7,9),true,(9439/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[97, 112, 7, 120, 17, 128],⟨areaIndex (2,3,8),false,(99097/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[98, 113, 8, 121, 32, 127, 12],⟨areaIndex (2,7,8),true,(1303/12500)⟩⟩,
   .regular ⟨.polynomial 22,[0, 35],⟨areaIndex (2,3,5),true,(704697/1000000)⟩⟩, .regular ⟨.polynomial 23,[156, 3, 120],⟨areaIndex (0,3,5),true,(163057/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 9, 130],⟨areaIndex (1,2,4),true,(35037/100000)⟩⟩, .regular ⟨.polynomial 26,[20, 137, 3],⟨areaIndex (1,2,8),true,(317731/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 137, 119],⟨areaIndex (1,4,9),true,(322879/1000000)⟩⟩, .regular ⟨.polynomial 27,[139, 138, 21],⟨areaIndex (1,8,9),true,(304601/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 37, 128],⟨areaIndex (2,3,4),true,(6371/15625)⟩⟩, .regular ⟨.polynomial 28,[135, 134, 22],⟨areaIndex (2,4,5),true,(310809/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[135, 8, 42],⟨areaIndex (2,5,8),true,(291227/1000000)⟩⟩, .regular ⟨.polynomial 30,[131, 18, 123],⟨areaIndex (3,4,9),true,(18471/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(18471/62500)⟩, ⟨areaIndex (2,5,8),true,(291227/1000000)⟩, ⟨areaIndex (2,4,5),true,(310809/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(6371/15625)⟩, ⟨areaIndex (1,8,9),true,(304601/1000000)⟩, ⟨areaIndex (1,4,9),true,(322879/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(317731/1000000)⟩, ⟨areaIndex (1,2,4),true,(35037/100000)⟩, ⟨areaIndex (0,3,5),true,(163057/500000)⟩,
   ⟨areaIndex (2,3,5),true,(704697/1000000)⟩, ⟨areaIndex (2,7,8),true,(1303/12500)⟩, ⟨areaIndex (2,3,8),false,(99097/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 45,[129, 19, 40],⟨areaIndex (3,5,9),true,(349573/1000000)⟩⟩, .regular ⟨.polynomial 4,[153, 145, 151, 43, 15],⟨areaIndex (1,4,7),true,(3521/25000)⟩⟩,
   .regular ⟨.polynomial 5,[35, 142, 155, 11, 119],⟨areaIndex (2,5,9),true,(113519/1000000)⟩⟩, .regular ⟨.polynomial 6,[35, 3, 155, 143, 32],⟨areaIndex (1,3,9),true,(37851/250000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 133, 42, 13, 117],⟨areaIndex (2,3,8),true,(6621/31250)⟩⟩, .regular ⟨.polynomial 46,[43, 4, 1, 134, 118],⟨areaIndex (3,8,9),true,(112933/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 150, 135, 33, 7, 156, 17],⟨areaIndex (1,5,7),true,(41909/200000)⟩⟩, .regular ⟨.polynomial 31,[158, 48, 136, 14, 45, 9, 36],⟨areaIndex (1,5,8),true,(137739/500000)⟩⟩,
   .regular ⟨.polynomial 32,[158, 49, 152, 11, 46, 146, 124],⟨areaIndex (3,7,8),true,(94767/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 50, 153, 11, 1, 147, 125],⟨areaIndex (5,7,8),true,(49083/500000)⟩⟩,
   .regular ⟨.polynomial 34,[161, 20, 139, 37, 48, 147, 32],⟨areaIndex (2,3,7),true,(177393/1000000)⟩⟩, .regular ⟨.polynomial 12,[135, 162, 15, 144, 16, 140, 119],⟨areaIndex (1,4,8),true,(1887/12500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(1887/12500)⟩, ⟨areaIndex (2,3,7),true,(177393/1000000)⟩, ⟨areaIndex (5,7,8),true,(49083/500000)⟩,
   ⟨areaIndex (3,7,8),true,(94767/1000000)⟩, ⟨areaIndex (1,5,8),true,(137739/500000)⟩, ⟨areaIndex (1,5,7),true,(41909/200000)⟩,
   ⟨areaIndex (3,8,9),true,(112933/1000000)⟩, ⟨areaIndex (2,3,8),true,(6621/31250)⟩, ⟨areaIndex (1,3,9),true,(37851/250000)⟩,
   ⟨areaIndex (2,5,9),true,(113519/1000000)⟩, ⟨areaIndex (1,4,7),true,(3521/25000)⟩, ⟨areaIndex (3,5,9),true,(349573/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[21, 136, 9, 144, 152, 139, 120],⟨areaIndex (2,4,8),true,(104093/1000000)⟩⟩, .regular ⟨.polynomial 35,[146, 33, 15, 7, 22, 137, 42],⟨areaIndex (5,8,9),true,(158049/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 12, 152],⟨areaIndex (1,2,4),true,(354331/1000000)⟩⟩, .regular ⟨.polynomial 37,[165, 159, 6],⟨areaIndex (1,3,8),true,(280767/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 3, 148],⟨areaIndex (2,3,4),true,(81793/200000)⟩⟩, .regular ⟨.polynomial 38,[154, 27, 7],⟨areaIndex (2,5,8),true,(147703/500000)⟩⟩,
   .regular ⟨.polynomial 39,[147, 9, 8],⟨areaIndex (3,5,7),true,(285933/1000000)⟩⟩, .regular ⟨.polynomial 40,[148, 13, 5],⟨areaIndex (3,5,9),true,(181991/500000)⟩⟩,
   .support 41 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 50] ⟨areaIndex (1,2,5),true,(74107/500000)⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [27, 35] ⟨areaIndex (1,2,3),true,(72281/500000)⟩,
   .regular ⟨.polynomial 19,[31],⟨areaIndex (3,4,5),false,(295303/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(118207/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(118207/200000)⟩, ⟨areaIndex (3,4,5),false,(295303/1000000)⟩, ⟨areaIndex (1,2,3),true,(72281/500000)⟩,
   ⟨areaIndex (1,2,5),true,(74107/500000)⟩, ⟨areaIndex (3,5,9),true,(181991/500000)⟩, ⟨areaIndex (3,5,7),true,(285933/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(147703/500000)⟩, ⟨areaIndex (2,3,4),true,(81793/200000)⟩, ⟨areaIndex (1,3,8),true,(280767/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(354331/1000000)⟩, ⟨areaIndex (5,8,9),true,(158049/1000000)⟩, ⟨areaIndex (2,4,8),true,(104093/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(689191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 51, 184, 185, 197, 31, 178],⟨areaIndex (1,2,7),true,(121401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[142, 164, 24, 0, 30, 46, 150],⟨areaIndex (7,8,9),true,(119121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[42, 37, 171, 1, 174, 29, 154],⟨areaIndex (4,5,7),true,(12571/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[141, 9, 21, 178, 181, 168, 25],⟨areaIndex (2,7,9),true,(94927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[142, 158, 21, 13, 142],⟨areaIndex (1,5,8),false,(154101/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[143, 159, 22, 14, 8, 39],⟨areaIndex (2,3,8),true,(213397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[144, 160, 23, 15, 184, 171, 28],⟨areaIndex (2,8,9),true,(49409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[145, 161, 24, 16, 28, 12],⟨areaIndex (3,8,9),true,(29357/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 24, 177, 183, 203, 41, 45],⟨areaIndex (0,5,7),true,(69871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[48, 25, 178, 184, 186, 22],⟨areaIndex (1,4,7),true,(7047/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 167, 22, 4, 203, 155, 154],⟨areaIndex (0,8,9),false,(29391/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(29391/40000)⟩, ⟨areaIndex (1,4,7),true,(7047/50000)⟩, ⟨areaIndex (0,5,7),true,(69871/500000)⟩,
   ⟨areaIndex (3,8,9),true,(29357/250000)⟩, ⟨areaIndex (2,8,9),true,(49409/500000)⟩, ⟨areaIndex (2,3,8),true,(213397/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(154101/250000)⟩, ⟨areaIndex (2,7,9),true,(94927/1000000)⟩, ⟨areaIndex (4,5,7),true,(12571/100000)⟩,
   ⟨areaIndex (7,8,9),true,(119121/1000000)⟩, ⟨areaIndex (1,2,7),true,(121401/1000000)⟩, ⟨areaIndex (2,3,4),false,(689191/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 168, 23, 5, 153, 152],⟨areaIndex (1,2,8),false,(658817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 169, 24, 6, 22, 189],⟨areaIndex (1,4,8),true,(152633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[125, 167, 20, 7, 16, 151],⟨areaIndex (1,3,8),false,(275663/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 176, 177, 14, 16],⟨areaIndex (3,4,7),false,(32423/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 166, 31, 172, 48, 204, 6],⟨areaIndex (0,5,8),true,(14317/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[150, 165, 8, 173, 16, 181],⟨areaIndex (2,3,8),false,(246009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[151, 166, 9, 174, 31, 180, 13],⟨areaIndex (2,7,8),true,(104567/1000000)⟩⟩, .regular ⟨.polynomial 47,[187, 33],⟨areaIndex (1,3,5),true,(21813/31250)⟩⟩,
   .regular ⟨.polynomial 22,[1, 35],⟨areaIndex (2,3,5),true,(88273/125000)⟩⟩, .regular ⟨.polynomial 23,[210, 4, 174],⟨areaIndex (0,3,5),true,(32917/100000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 11, 184],⟨areaIndex (1,2,4),true,(355341/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 191, 4],⟨areaIndex (1,2,8),true,(39871/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(39871/125000)⟩, ⟨areaIndex (1,2,4),true,(355341/1000000)⟩, ⟨areaIndex (0,3,5),true,(32917/100000)⟩,
   ⟨areaIndex (2,3,5),true,(88273/125000)⟩, ⟨areaIndex (1,3,5),true,(21813/31250)⟩, ⟨areaIndex (2,7,8),true,(104567/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(246009/500000)⟩, ⟨areaIndex (0,5,8),true,(14317/100000)⟩, ⟨areaIndex (3,4,7),false,(32423/62500)⟩,
   ⟨areaIndex (1,3,8),false,(275663/500000)⟩, ⟨areaIndex (1,4,8),true,(152633/1000000)⟩, ⟨areaIndex (1,2,8),false,(658817/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[192, 191, 21],⟨areaIndex (1,8,9),true,(305121/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 36, 181],⟨areaIndex (2,3,4),true,(41049/100000)⟩⟩,
   .regular ⟨.polynomial 28,[188, 187, 22],⟨areaIndex (2,4,5),true,(31171/100000)⟩⟩, .regular ⟨.polynomial 29,[188, 8, 41],⟨areaIndex (2,5,8),true,(295733/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[184, 19, 176],⟨areaIndex (3,4,9),true,(75857/250000)⟩⟩, .regular ⟨.polynomial 45,[182, 20, 39],⟨areaIndex (3,5,9),true,(368477/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[206, 198, 204, 16, 15],⟨areaIndex (1,4,7),true,(142813/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 195, 208, 10, 172],⟨areaIndex (2,5,9),true,(57247/500000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 3, 208, 196, 31],⟨areaIndex (1,3,9),true,(78647/500000)⟩⟩, .regular ⟨.polynomial 7,[35, 186, 41, 12, 170],⟨areaIndex (2,3,8),true,(213819/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 4, 1, 187, 171],⟨areaIndex (3,8,9),true,(14907/125000)⟩⟩, .regular ⟨.polynomial 48,[12, 191, 211, 46, 34],⟨areaIndex (1,4,8),true,(152769/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(152769/1000000)⟩, ⟨areaIndex (3,8,9),true,(14907/125000)⟩, ⟨areaIndex (2,3,8),true,(213819/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(78647/500000)⟩, ⟨areaIndex (2,5,9),true,(57247/500000)⟩, ⟨areaIndex (1,4,7),true,(142813/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(368477/1000000)⟩, ⟨areaIndex (3,4,9),true,(75857/250000)⟩, ⟨areaIndex (2,5,8),true,(295733/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(31171/100000)⟩, ⟨areaIndex (2,3,4),true,(41049/100000)⟩, ⟨areaIndex (1,8,9),true,(305121/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[15, 204, 189, 34, 8, 210, 18],⟨areaIndex (1,5,7),true,(106163/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 48, 190, 14, 45, 10, 36],⟨areaIndex (1,5,8),true,(140181/500000)⟩⟩,
   .regular ⟨.polynomial 32,[212, 49, 206, 12, 46, 200, 178],⟨areaIndex (3,7,8),true,(95333/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 50, 207, 12, 1, 201, 179],⟨areaIndex (5,7,8),true,(99453/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 21, 193, 38, 48, 201, 34],⟨areaIndex (2,3,7),true,(11193/62500)⟩⟩, .regular ⟨.polynomial 13,[20, 189, 9, 197, 205, 192, 173],⟨areaIndex (2,4,8),true,(52187/500000)⟩⟩,
   .regular ⟨.polynomial 35,[199, 34, 15, 7, 21, 190, 41],⟨areaIndex (5,8,9),true,(32513/200000)⟩⟩, .regular ⟨.polynomial 36,[41, 12, 205],⟨areaIndex (1,2,4),true,(178607/500000)⟩⟩,
   .regular ⟨.polynomial 37,[218, 212, 5],⟨areaIndex (1,3,8),true,(281333/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 3, 201],⟨areaIndex (2,3,4),true,(411193/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[207, 27, 6],⟨areaIndex (2,5,8),true,(14851/50000)⟩⟩, .regular ⟨.polynomial 39,[200, 8, 7],⟨areaIndex (3,5,7),true,(143893/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(143893/500000)⟩, ⟨areaIndex (2,5,8),true,(14851/50000)⟩, ⟨areaIndex (2,3,4),true,(411193/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(281333/1000000)⟩, ⟨areaIndex (1,2,4),true,(178607/500000)⟩, ⟨areaIndex (5,8,9),true,(32513/200000)⟩,
   ⟨areaIndex (2,4,8),true,(52187/500000)⟩, ⟨areaIndex (2,3,7),true,(11193/62500)⟩, ⟨areaIndex (5,7,8),true,(99453/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(95333/1000000)⟩, ⟨areaIndex (1,5,8),true,(140181/500000)⟩, ⟨areaIndex (1,5,7),true,(106163/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[201, 13, 5],⟨areaIndex (3,5,9),true,(374821/1000000)⟩⟩, .support 41 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,5),true,(75417/500000)⟩,
   .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 35] ⟨areaIndex (1,2,3),true,(73533/500000)⟩, .regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(36727/125000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(588807/1000000)⟩⟩, .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(68829/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 51, 237, 238, 250, 30, 231],⟨areaIndex (1,2,7),true,(76/625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[195, 217, 24, 0, 30, 47, 203],⟨areaIndex (7,8,9),true,(14937/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 37, 224, 1, 227, 29, 207],⟨areaIndex (4,5,7),true,(1967/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[194, 9, 20, 231, 234, 221, 25],⟨areaIndex (2,7,9),true,(47509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[195, 211, 20, 13, 195],⟨areaIndex (1,5,8),false,(307919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[196, 212, 21, 14, 8, 38],⟨areaIndex (2,3,8),true,(107229/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(107229/500000)⟩, ⟨areaIndex (1,5,8),false,(307919/500000)⟩, ⟨areaIndex (2,7,9),true,(47509/500000)⟩,
   ⟨areaIndex (4,5,7),true,(1967/15625)⟩, ⟨areaIndex (7,8,9),true,(14937/125000)⟩, ⟨areaIndex (1,2,7),true,(76/625)⟩,
   ⟨areaIndex (2,3,4),false,(68829/100000)⟩, ⟨areaIndex (2,4,5),false,(588807/1000000)⟩, ⟨areaIndex (3,4,5),false,(36727/125000)⟩,
   ⟨areaIndex (1,2,3),true,(73533/500000)⟩, ⟨areaIndex (1,2,5),true,(75417/500000)⟩, ⟨areaIndex (3,5,9),true,(374821/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[197, 213, 22, 15, 237, 224, 28],⟨areaIndex (2,8,9),true,(99107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[198, 214, 23, 16, 28, 12],⟨areaIndex (3,8,9),true,(121269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 23, 230, 236, 256, 40, 45],⟨areaIndex (0,5,7),true,(141301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[48, 24, 231, 237, 239, 27],⟨areaIndex (1,4,7),true,(35709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 220, 22, 4, 256, 208, 207],⟨areaIndex (0,8,9),false,(734547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 221, 23, 5, 206, 205],⟨areaIndex (1,2,8),false,(658631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 222, 24, 6, 22, 242],⟨areaIndex (1,4,8),true,(30701/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 223, 25, 7, 13],⟨areaIndex (2,3,8),false,(122729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[179, 221, 21, 8, 17, 205],⟨areaIndex (1,3,8),false,(549307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 12, 230, 231, 15, 17],⟨areaIndex (3,4,7),false,(64659/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 220, 31, 226, 48, 258, 7],⟨areaIndex (0,5,8),true,(9009/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[204, 219, 9, 227, 30, 233, 13],⟨areaIndex (2,7,8),true,(52403/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(52403/500000)⟩, ⟨areaIndex (0,5,8),true,(9009/62500)⟩, ⟨areaIndex (3,4,7),false,(64659/125000)⟩,
   ⟨areaIndex (1,3,8),false,(549307/1000000)⟩, ⟨areaIndex (2,3,8),false,(122729/250000)⟩, ⟨areaIndex (1,4,8),true,(30701/200000)⟩,
   ⟨areaIndex (1,2,8),false,(658631/1000000)⟩, ⟨areaIndex (0,8,9),false,(734547/1000000)⟩, ⟨areaIndex (1,4,7),true,(35709/250000)⟩,
   ⟨areaIndex (0,5,7),true,(141301/1000000)⟩, ⟨areaIndex (3,8,9),true,(121269/1000000)⟩, ⟨areaIndex (2,8,9),true,(99107/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[240, 32],⟨areaIndex (1,3,5),true,(699303/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 34],⟨areaIndex (2,3,5),true,(706989/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[263, 3, 227],⟨areaIndex (0,3,5),true,(10317/31250)⟩⟩, .regular ⟨.polynomial 25,[20, 11, 237],⟨areaIndex (1,2,4),true,(89359/250000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 244, 4],⟨areaIndex (1,2,8),true,(159703/500000)⟩⟩, .regular ⟨.polynomial 27,[245, 244, 21],⟨areaIndex (1,8,9),true,(38187/125000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 36, 234],⟨areaIndex (2,3,4),true,(51479/125000)⟩⟩, .regular ⟨.polynomial 28,[241, 240, 22],⟨areaIndex (2,4,5),true,(19493/62500)⟩⟩,
   .regular ⟨.polynomial 29,[241, 8, 40],⟨areaIndex (2,5,8),true,(297259/1000000)⟩⟩, .regular ⟨.polynomial 30,[237, 19, 229],⟨areaIndex (3,4,9),true,(307269/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[235, 20, 39],⟨areaIndex (3,5,9),true,(188417/500000)⟩⟩, .regular ⟨.polynomial 4,[259, 251, 257, 16, 14],⟨areaIndex (1,4,7),true,(71743/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(71743/500000)⟩, ⟨areaIndex (3,5,9),true,(188417/500000)⟩, ⟨areaIndex (3,4,9),true,(307269/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(297259/1000000)⟩, ⟨areaIndex (2,4,5),true,(19493/62500)⟩, ⟨areaIndex (2,3,4),true,(51479/125000)⟩,
   ⟨areaIndex (1,8,9),true,(38187/125000)⟩, ⟨areaIndex (1,2,8),true,(159703/500000)⟩, ⟨areaIndex (1,2,4),true,(89359/250000)⟩,
   ⟨areaIndex (0,3,5),true,(10317/31250)⟩, ⟨areaIndex (2,3,5),true,(706989/1000000)⟩, ⟨areaIndex (1,3,5),true,(699303/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 5,[34, 248, 261, 10, 225],⟨areaIndex (2,5,9),true,(114953/1000000)⟩⟩, .regular ⟨.polynomial 6,[34, 3, 261, 249, 31],⟨areaIndex (1,3,9),true,(6377/40000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 239, 41, 12, 223],⟨areaIndex (2,3,8),true,(107343/500000)⟩⟩, .regular ⟨.polynomial 46,[42, 4, 1, 240, 224],⟨areaIndex (3,8,9),true,(122041/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 244, 264, 46, 34],⟨areaIndex (1,4,8),true,(30707/200000)⟩⟩, .regular ⟨.polynomial 10,[15, 257, 242, 34, 8, 263, 21],⟨areaIndex (1,5,7),true,(106641/500000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 48, 243, 14, 45, 10, 36],⟨areaIndex (1,5,8),true,(281821/1000000)⟩⟩, .regular ⟨.polynomial 32,[265, 49, 259, 12, 46, 253, 231],⟨areaIndex (3,7,8),true,(19119/200000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 50, 260, 12, 1, 254, 232],⟨areaIndex (5,7,8),true,(19971/200000)⟩⟩, .regular ⟨.polynomial 34,[20, 21, 246, 38, 48, 254, 34],⟨areaIndex (2,3,7),true,(89929/500000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 242, 9, 250, 258, 245, 226],⟨areaIndex (2,4,8),true,(52259/500000)⟩⟩, .regular ⟨.polynomial 35,[252, 34, 15, 7, 21, 243, 41],⟨areaIndex (5,8,9),true,(82109/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(82109/500000)⟩, ⟨areaIndex (2,4,8),true,(52259/500000)⟩, ⟨areaIndex (2,3,7),true,(89929/500000)⟩,
   ⟨areaIndex (5,7,8),true,(19971/200000)⟩, ⟨areaIndex (3,7,8),true,(19119/200000)⟩, ⟨areaIndex (1,5,8),true,(281821/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(106641/500000)⟩, ⟨areaIndex (1,4,8),true,(30707/200000)⟩, ⟨areaIndex (3,8,9),true,(122041/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(107343/500000)⟩, ⟨areaIndex (1,3,9),true,(6377/40000)⟩, ⟨areaIndex (2,5,9),true,(114953/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[41, 12, 258],⟨areaIndex (1,2,4),true,(179043/500000)⟩⟩, .regular ⟨.polynomial 37,[271, 265, 5],⟨areaIndex (1,3,8),true,(56319/200000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 3, 254],⟨areaIndex (2,3,4),true,(103051/250000)⟩⟩, .regular ⟨.polynomial 38,[260, 27, 6],⟨areaIndex (2,5,8),true,(297661/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[253, 8, 7],⟨areaIndex (3,5,7),true,(5769/20000)⟩⟩, .regular ⟨.polynomial 40,[254, 13, 5],⟨areaIndex (3,5,9),true,(379259/1000000)⟩⟩,
   .support 41 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,5),true,(75991/500000)⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 34] ⟨areaIndex (1,2,3),true,(73949/500000)⟩,
   .regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(293011/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(146949/250000)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(43007/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 51, 290, 291, 303, 30, 284],⟨areaIndex (1,2,7),true,(1901/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(1901/15625)⟩, ⟨areaIndex (2,3,4),false,(43007/62500)⟩, ⟨areaIndex (2,4,5),false,(146949/250000)⟩,
   ⟨areaIndex (3,4,5),false,(293011/1000000)⟩, ⟨areaIndex (1,2,3),true,(73949/500000)⟩, ⟨areaIndex (1,2,5),true,(75991/500000)⟩,
   ⟨areaIndex (3,5,9),true,(379259/1000000)⟩, ⟨areaIndex (3,5,7),true,(5769/20000)⟩, ⟨areaIndex (2,5,8),true,(297661/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(103051/250000)⟩, ⟨areaIndex (1,3,8),true,(56319/200000)⟩, ⟨areaIndex (1,2,4),true,(179043/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[248, 270, 24, 0, 30, 47, 256],⟨areaIndex (7,8,9),true,(119599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 37, 277, 1, 280, 29, 260],⟨areaIndex (4,5,7),true,(125927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[247, 9, 20, 284, 287, 274, 25],⟨areaIndex (2,7,9),true,(95061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[248, 264, 20, 13, 248],⟨areaIndex (1,5,8),false,(76947/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[249, 265, 21, 14, 8, 38],⟨areaIndex (2,3,8),true,(214951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[250, 266, 22, 15, 290, 277, 28],⟨areaIndex (2,8,9),true,(99243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[251, 267, 23, 16, 28, 12],⟨areaIndex (3,8,9),true,(122831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[46, 23, 283, 289, 309, 40, 44],⟨areaIndex (0,5,7),true,(8863/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[47, 24, 284, 290, 292, 27],⟨areaIndex (1,4,7),true,(143491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 273, 22, 4, 309, 261, 260],⟨areaIndex (0,8,9),false,(73449/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 274, 23, 5, 259, 258],⟨areaIndex (1,2,8),false,(658583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 275, 24, 6, 22, 295],⟨areaIndex (1,4,8),true,(9613/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(9613/62500)⟩, ⟨areaIndex (1,2,8),false,(658583/1000000)⟩, ⟨areaIndex (0,8,9),false,(73449/100000)⟩,
   ⟨areaIndex (1,4,7),true,(143491/1000000)⟩, ⟨areaIndex (0,5,7),true,(8863/62500)⟩, ⟨areaIndex (3,8,9),true,(122831/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(99243/1000000)⟩, ⟨areaIndex (2,3,8),true,(214951/1000000)⟩, ⟨areaIndex (1,5,8),false,(76947/125000)⟩,
   ⟨areaIndex (2,7,9),true,(95061/1000000)⟩, ⟨areaIndex (4,5,7),true,(125927/1000000)⟩, ⟨areaIndex (7,8,9),true,(119599/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 276, 25, 7, 13],⟨areaIndex (2,3,8),false,(245297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[232, 274, 21, 8, 17, 258],⟨areaIndex (1,3,8),false,(274261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 12, 283, 284, 15, 17],⟨areaIndex (3,4,7),false,(516729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 273, 31, 279, 48, 311, 7],⟨areaIndex (0,5,8),true,(28893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[257, 272, 9, 280, 30, 286, 13],⟨areaIndex (2,7,8),true,(20983/200000)⟩⟩, .regular ⟨.polynomial 47,[293, 32],⟨areaIndex (1,3,5),true,(139941/200000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 34],⟨areaIndex (2,3,5),true,(4421/6250)⟩⟩, .regular ⟨.polynomial 23,[316, 3, 280],⟨areaIndex (0,3,5),true,(66093/200000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 11, 290],⟨areaIndex (1,2,4),true,(71631/200000)⟩⟩, .regular ⟨.polynomial 26,[21, 297, 4],⟨areaIndex (1,2,8),true,(319579/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[298, 297, 21],⟨areaIndex (1,8,9),true,(305599/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 36, 287],⟨areaIndex (2,3,4),true,(412469/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(412469/1000000)⟩, ⟨areaIndex (1,8,9),true,(305599/1000000)⟩, ⟨areaIndex (1,2,8),true,(319579/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(71631/200000)⟩, ⟨areaIndex (0,3,5),true,(66093/200000)⟩, ⟨areaIndex (2,3,5),true,(4421/6250)⟩,
   ⟨areaIndex (1,3,5),true,(139941/200000)⟩, ⟨areaIndex (2,7,8),true,(20983/200000)⟩, ⟨areaIndex (0,5,8),true,(28893/200000)⟩,
   ⟨areaIndex (3,4,7),false,(516729/1000000)⟩, ⟨areaIndex (1,3,8),false,(274261/500000)⟩, ⟨areaIndex (2,3,8),false,(245297/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[294, 293, 22],⟨areaIndex (2,4,5),true,(311927/1000000)⟩⟩, .regular ⟨.polynomial 29,[294, 8, 40],⟨areaIndex (2,5,8),true,(29777/100000)⟩⟩,
   .regular ⟨.polynomial 30,[290, 19, 282],⟨areaIndex (3,4,9),true,(308831/1000000)⟩⟩, .regular ⟨.polynomial 45,[288, 20, 39],⟨areaIndex (3,5,9),true,(380049/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[312, 304, 310, 16, 14],⟨areaIndex (1,4,7),true,(71871/500000)⟩⟩, .regular ⟨.polynomial 5,[34, 301, 314, 10, 278],⟨areaIndex (2,5,9),true,(28789/250000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 3, 314, 302, 31],⟨areaIndex (1,3,9),true,(160173/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 292, 41, 12, 276],⟨areaIndex (2,3,8),true,(215057/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 4, 1, 293, 277],⟨areaIndex (3,8,9),true,(61563/500000)⟩⟩, .regular ⟨.polynomial 48,[12, 297, 317, 46, 34],⟨areaIndex (1,4,8),true,(153817/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 310, 295, 34, 8, 316, 21],⟨areaIndex (1,5,7),true,(213601/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 48, 296, 14, 45, 10, 36],⟨areaIndex (1,5,8),true,(282333/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(282333/1000000)⟩, ⟨areaIndex (1,5,7),true,(213601/1000000)⟩, ⟨areaIndex (1,4,8),true,(153817/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(61563/500000)⟩, ⟨areaIndex (2,3,8),true,(215057/1000000)⟩, ⟨areaIndex (1,3,9),true,(160173/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(28789/250000)⟩, ⟨areaIndex (1,4,7),true,(71871/500000)⟩, ⟨areaIndex (3,5,9),true,(380049/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(308831/1000000)⟩, ⟨areaIndex (2,5,8),true,(29777/100000)⟩, ⟨areaIndex (2,4,5),true,(311927/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[318, 49, 312, 12, 46, 306, 284],⟨areaIndex (3,7,8),true,(2393/25000)⟩⟩, .regular ⟨.polynomial 33,[2, 50, 313, 12, 1, 307, 285],⟨areaIndex (5,7,8),true,(25001/250000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 21, 299, 38, 48, 307, 34],⟨areaIndex (2,3,7),true,(180177/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 295, 9, 303, 311, 298, 279],⟨areaIndex (2,4,8),true,(13073/125000)⟩⟩,
   .regular ⟨.polynomial 35,[305, 34, 15, 7, 21, 296, 41],⟨areaIndex (5,8,9),true,(41207/250000)⟩⟩, .regular ⟨.polynomial 36,[41, 12, 311],⟨areaIndex (1,2,4),true,(179203/500000)⟩⟩,
   .regular ⟨.polynomial 37,[324, 318, 5],⟨areaIndex (1,3,8),true,(7043/25000)⟩⟩, .regular ⟨.polynomial 16,[11, 3, 307],⟨areaIndex (2,3,4),true,(412641/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[313, 27, 6],⟨areaIndex (2,5,8),true,(297919/1000000)⟩⟩, .regular ⟨.polynomial 39,[306, 8, 7],⟨areaIndex (3,5,7),true,(72181/250000)⟩⟩,
   .regular ⟨.polynomial 40,[307, 13, 5],⟨areaIndex (3,5,9),true,(190477/500000)⟩⟩, .support 41 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,5),true,(19059/125000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(19059/125000)⟩, ⟨areaIndex (3,5,9),true,(190477/500000)⟩, ⟨areaIndex (3,5,7),true,(72181/250000)⟩,
   ⟨areaIndex (2,5,8),true,(297919/1000000)⟩, ⟨areaIndex (2,3,4),true,(412641/1000000)⟩, ⟨areaIndex (1,3,8),true,(7043/25000)⟩,
   ⟨areaIndex (1,2,4),true,(179203/500000)⟩, ⟨areaIndex (5,8,9),true,(41207/250000)⟩, ⟨areaIndex (2,4,8),true,(13073/125000)⟩,
   ⟨areaIndex (2,3,7),true,(180177/1000000)⟩, ⟨areaIndex (5,7,8),true,(25001/250000)⟩, ⟨areaIndex (3,7,8),true,(2393/25000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 34] ⟨areaIndex (1,2,3),true,(2316/15625)⟩, .regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(1829/6250)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(587359/1000000)⟩⟩, .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(688073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 51, 343, 344, 356, 30, 337],⟨areaIndex (1,2,7),true,(121689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[301, 323, 24, 0, 30, 47, 309],⟨areaIndex (7,8,9),true,(119639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 37, 330, 1, 333, 29, 313],⟨areaIndex (4,5,7),true,(125937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[300, 9, 20, 337, 340, 327, 25],⟨areaIndex (2,7,9),true,(2377/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[301, 317, 20, 13, 301],⟨areaIndex (1,5,8),false,(615451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[302, 318, 21, 14, 8, 38],⟨areaIndex (2,3,8),true,(215177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[303, 319, 22, 15, 343, 330, 28],⟨areaIndex (2,8,9),true,(99303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[304, 320, 23, 16, 28, 12],⟨areaIndex (3,8,9),true,(123431/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(123431/1000000)⟩, ⟨areaIndex (2,8,9),true,(99303/1000000)⟩, ⟨areaIndex (2,3,8),true,(215177/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(615451/1000000)⟩, ⟨areaIndex (2,7,9),true,(2377/25000)⟩, ⟨areaIndex (4,5,7),true,(125937/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(119639/1000000)⟩, ⟨areaIndex (1,2,7),true,(121689/1000000)⟩, ⟨areaIndex (2,3,4),false,(688073/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(587359/1000000)⟩, ⟨areaIndex (3,4,5),false,(1829/6250)⟩, ⟨areaIndex (1,2,3),true,(2316/15625)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[46, 23, 336, 342, 362, 40, 44],⟨areaIndex (0,5,7),true,(141987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[47, 24, 337, 343, 345, 27],⟨areaIndex (1,4,7),true,(2246/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 326, 22, 4, 362, 314, 313],⟨areaIndex (0,8,9),false,(734473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 327, 23, 5, 312, 311],⟨areaIndex (1,2,8),false,(658569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 328, 24, 6, 22, 348],⟨areaIndex (1,4,8),true,(153927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 329, 25, 7, 13],⟨areaIndex (2,3,8),false,(490489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[285, 327, 21, 8, 17, 311],⟨areaIndex (1,3,8),false,(548207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 12, 336, 337, 15, 17],⟨areaIndex (3,4,7),false,(129129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 326, 31, 332, 48, 364, 7],⟨areaIndex (0,5,8),true,(2259/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[310, 325, 9, 333, 30, 339, 13],⟨areaIndex (2,7,8),true,(328/3125)⟩⟩,
   .regular ⟨.polynomial 47,[346, 32],⟨areaIndex (1,3,5),true,(349927/500000)⟩⟩, .regular ⟨.polynomial 22,[1, 34],⟨areaIndex (2,3,5),true,(70753/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(70753/100000)⟩, ⟨areaIndex (1,3,5),true,(349927/500000)⟩, ⟨areaIndex (2,7,8),true,(328/3125)⟩,
   ⟨areaIndex (0,5,8),true,(2259/15625)⟩, ⟨areaIndex (3,4,7),false,(129129/250000)⟩, ⟨areaIndex (1,3,8),false,(548207/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(490489/1000000)⟩, ⟨areaIndex (1,4,8),true,(153927/1000000)⟩, ⟨areaIndex (1,2,8),false,(658569/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(734473/1000000)⟩, ⟨areaIndex (1,4,7),true,(2246/15625)⟩, ⟨areaIndex (0,5,7),true,(141987/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[369, 3, 333],⟨areaIndex (0,3,5),true,(20661/62500)⟩⟩, .regular ⟨.polynomial 25,[20, 11, 343],⟨areaIndex (1,2,4),true,(358433/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 350, 4],⟨areaIndex (1,2,8),true,(319649/1000000)⟩⟩, .regular ⟨.polynomial 27,[351, 350, 21],⟨areaIndex (1,8,9),true,(305639/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 36, 340],⟨areaIndex (2,3,4),true,(412761/1000000)⟩⟩, .regular ⟨.polynomial 28,[347, 346, 22],⟨areaIndex (2,4,5),true,(311937/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[347, 8, 40],⟨areaIndex (2,5,8),true,(74491/250000)⟩⟩, .regular ⟨.polynomial 30,[343, 19, 335],⟨areaIndex (3,4,9),true,(309431/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[341, 20, 39],⟨areaIndex (3,5,9),true,(381259/1000000)⟩⟩, .regular ⟨.polynomial 4,[365, 357, 363, 16, 14],⟨areaIndex (1,4,7),true,(28769/200000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 354, 367, 10, 331],⟨areaIndex (2,5,9),true,(23049/200000)⟩⟩, .regular ⟨.polynomial 6,[34, 3, 367, 355, 31],⟨areaIndex (1,3,9),true,(80229/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(80229/500000)⟩, ⟨areaIndex (2,5,9),true,(23049/200000)⟩, ⟨areaIndex (1,4,7),true,(28769/200000)⟩,
   ⟨areaIndex (3,5,9),true,(381259/1000000)⟩, ⟨areaIndex (3,4,9),true,(309431/1000000)⟩, ⟨areaIndex (2,5,8),true,(74491/250000)⟩,
   ⟨areaIndex (2,4,5),true,(311937/1000000)⟩, ⟨areaIndex (2,3,4),true,(412761/1000000)⟩, ⟨areaIndex (1,8,9),true,(305639/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(319649/1000000)⟩, ⟨areaIndex (1,2,4),true,(358433/1000000)⟩, ⟨areaIndex (0,3,5),true,(20661/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 7,[35, 345, 41, 12, 329],⟨areaIndex (2,3,8),true,(8609/40000)⟩⟩, .regular ⟨.polynomial 46,[42, 4, 1, 346, 330],⟨areaIndex (3,8,9),true,(24709/200000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 350, 370, 46, 34],⟨areaIndex (1,4,8),true,(15393/100000)⟩⟩, .regular ⟨.polynomial 10,[15, 363, 348, 34, 8, 369, 21],⟨areaIndex (1,5,7),true,(213721/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 48, 349, 14, 45, 10, 36],⟨areaIndex (1,5,8),true,(282537/1000000)⟩⟩, .regular ⟨.polynomial 32,[371, 49, 365, 12, 46, 359, 337],⟨areaIndex (3,7,8),true,(47889/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 50, 366, 12, 1, 360, 338],⟨areaIndex (5,7,8),true,(3127/31250)⟩⟩, .regular ⟨.polynomial 34,[20, 21, 352, 38, 48, 360, 34],⟨areaIndex (2,3,7),true,(22539/125000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 348, 9, 356, 364, 351, 332],⟨areaIndex (2,4,8),true,(52307/500000)⟩⟩, .regular ⟨.polynomial 35,[358, 34, 15, 7, 21, 349, 41],⟨areaIndex (5,8,9),true,(8253/50000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 12, 364],⟨areaIndex (1,2,4),true,(179267/500000)⟩⟩, .regular ⟨.polynomial 37,[377, 371, 5],⟨areaIndex (1,3,8),true,(140889/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(140889/500000)⟩, ⟨areaIndex (1,2,4),true,(179267/500000)⟩, ⟨areaIndex (5,8,9),true,(8253/50000)⟩,
   ⟨areaIndex (2,4,8),true,(52307/500000)⟩, ⟨areaIndex (2,3,7),true,(22539/125000)⟩, ⟨areaIndex (5,7,8),true,(3127/31250)⟩,
   ⟨areaIndex (3,7,8),true,(47889/500000)⟩, ⟨areaIndex (1,5,8),true,(282537/1000000)⟩, ⟨areaIndex (1,5,7),true,(213721/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(15393/100000)⟩, ⟨areaIndex (3,8,9),true,(24709/200000)⟩, ⟨areaIndex (2,3,8),true,(8609/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 16,[11, 3, 360],⟨areaIndex (2,3,4),true,(412839/1000000)⟩⟩, .regular ⟨.polynomial 38,[366, 27, 6],⟨areaIndex (2,5,8),true,(37253/125000)⟩⟩,
   .regular ⟨.polynomial 39,[359, 8, 7],⟨areaIndex (3,5,7),true,(144421/500000)⟩⟩, .regular ⟨.polynomial 40,[360, 13, 5],⟨areaIndex (3,5,9),true,(76321/200000)⟩⟩,
   .support 41 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,5),true,(3817/25000)⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 34] ⟨areaIndex (1,2,3),true,(74177/500000)⟩,
   .regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(29247/100000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(587161/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(688063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 51, 396, 397, 409, 30, 390],⟨areaIndex (1,2,7),true,(60849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[354, 376, 24, 0, 30, 47, 362],⟨areaIndex (7,8,9),true,(14957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 37, 383, 1, 386, 29, 366],⟨areaIndex (4,5,7),true,(6297/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(6297/50000)⟩, ⟨areaIndex (7,8,9),true,(14957/125000)⟩, ⟨areaIndex (1,2,7),true,(60849/500000)⟩,
   ⟨areaIndex (2,3,4),false,(688063/1000000)⟩, ⟨areaIndex (2,4,5),false,(587161/1000000)⟩, ⟨areaIndex (3,4,5),false,(29247/100000)⟩,
   ⟨areaIndex (1,2,3),true,(74177/500000)⟩, ⟨areaIndex (1,2,5),true,(3817/25000)⟩, ⟨areaIndex (3,5,9),true,(76321/200000)⟩,
   ⟨areaIndex (3,5,7),true,(144421/500000)⟩, ⟨areaIndex (2,5,8),true,(37253/125000)⟩, ⟨areaIndex (2,3,4),true,(412839/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[353, 9, 20, 390, 393, 380, 25],⟨areaIndex (2,7,9),true,(95089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[354, 370, 20, 13, 354],⟨areaIndex (1,5,8),false,(615393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[355, 371, 21, 14, 8, 38],⟨areaIndex (2,3,8),true,(215279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[356, 372, 22, 15, 396, 383, 28],⟨areaIndex (2,8,9),true,(9933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[357, 373, 23, 16, 28, 12],⟨areaIndex (3,8,9),true,(61833/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[46, 23, 389, 395, 415, 40, 44],⟨areaIndex (0,5,7),true,(35513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[47, 24, 390, 396, 398, 27],⟨areaIndex (1,4,7),true,(71923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 379, 22, 4, 415, 367, 366],⟨areaIndex (0,8,9),false,(367233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 380, 23, 5, 365, 364],⟨areaIndex (1,2,8),false,(658563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 381, 24, 6, 22, 401],⟨areaIndex (1,4,8),true,(19247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 382, 25, 7, 13],⟨areaIndex (2,3,8),false,(490449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[338, 380, 21, 8, 17, 364],⟨areaIndex (1,3,8),false,(548079/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(548079/1000000)⟩, ⟨areaIndex (2,3,8),false,(490449/1000000)⟩, ⟨areaIndex (1,4,8),true,(19247/125000)⟩,
   ⟨areaIndex (1,2,8),false,(658563/1000000)⟩, ⟨areaIndex (0,8,9),false,(367233/500000)⟩, ⟨areaIndex (1,4,7),true,(71923/500000)⟩,
   ⟨areaIndex (0,5,7),true,(35513/250000)⟩, ⟨areaIndex (3,8,9),true,(61833/500000)⟩, ⟨areaIndex (2,8,9),true,(9933/100000)⟩,
   ⟨areaIndex (2,3,8),true,(215279/1000000)⟩, ⟨areaIndex (1,5,8),false,(615393/1000000)⟩, ⟨areaIndex (2,7,9),true,(95089/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 12, 389, 390, 15, 17],⟨areaIndex (3,4,7),false,(64553/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 379, 31, 385, 48, 417, 7],⟨areaIndex (0,5,8),true,(144617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[363, 378, 9, 386, 30, 392, 13],⟨areaIndex (2,7,8),true,(5249/50000)⟩⟩, .regular ⟨.polynomial 47,[399, 32],⟨areaIndex (1,3,5),true,(349957/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 34],⟨areaIndex (2,3,5),true,(88451/125000)⟩⟩, .regular ⟨.polynomial 23,[422, 3, 386],⟨areaIndex (0,3,5),true,(330617/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 11, 396],⟨areaIndex (1,2,4),true,(22409/62500)⟩⟩, .regular ⟨.polynomial 26,[21, 403, 4],⟨areaIndex (1,2,8),true,(159839/500000)⟩⟩,
   .regular ⟨.polynomial 27,[404, 403, 21],⟨areaIndex (1,8,9),true,(38207/125000)⟩⟩, .regular ⟨.polynomial 44,[18, 36, 393],⟨areaIndex (2,3,4),true,(412893/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[400, 399, 22],⟨areaIndex (2,4,5),true,(15597/50000)⟩⟩, .regular ⟨.polynomial 29,[400, 8, 40],⟨areaIndex (2,5,8),true,(74511/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(74511/250000)⟩, ⟨areaIndex (2,4,5),true,(15597/50000)⟩, ⟨areaIndex (2,3,4),true,(412893/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(38207/125000)⟩, ⟨areaIndex (1,2,8),true,(159839/500000)⟩, ⟨areaIndex (1,2,4),true,(22409/62500)⟩,
   ⟨areaIndex (0,3,5),true,(330617/1000000)⟩, ⟨areaIndex (2,3,5),true,(88451/125000)⟩, ⟨areaIndex (1,3,5),true,(349957/500000)⟩,
   ⟨areaIndex (2,7,8),true,(5249/50000)⟩, ⟨areaIndex (0,5,8),true,(144617/1000000)⟩, ⟨areaIndex (3,4,7),false,(64553/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 30,[396, 19, 388],⟨areaIndex (3,4,9),true,(154833/500000)⟩⟩, .regular ⟨.polynomial 45,[394, 20, 39],⟨areaIndex (3,5,9),true,(190863/500000)⟩⟩,
   .regular ⟨.polynomial 4,[418, 410, 416, 16, 14],⟨areaIndex (1,4,7),true,(143887/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 407, 420, 10, 384],⟨areaIndex (2,5,9),true,(115283/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 3, 420, 408, 31],⟨areaIndex (1,3,9),true,(160569/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 398, 41, 12, 382],⟨areaIndex (2,3,8),true,(215301/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 4, 1, 399, 383],⟨areaIndex (3,8,9),true,(12371/100000)⟩⟩, .regular ⟨.polynomial 10,[14, 415, 400, 33, 7, 421, 20],⟨areaIndex (1,5,7),true,(21377/100000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 47, 401, 13, 44, 9, 35],⟨areaIndex (1,5,8),true,(4416/15625)⟩⟩, .regular ⟨.polynomial 32,[423, 48, 417, 11, 45, 411, 389],⟨areaIndex (3,7,8),true,(19161/200000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 49, 418, 11, 1, 412, 390],⟨areaIndex (5,7,8),true,(100089/1000000)⟩⟩, .regular ⟨.polynomial 34,[19, 20, 404, 37, 47, 412, 33],⟨areaIndex (2,3,7),true,(45093/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(45093/250000)⟩, ⟨areaIndex (5,7,8),true,(100089/1000000)⟩, ⟨areaIndex (3,7,8),true,(19161/200000)⟩,
   ⟨areaIndex (1,5,8),true,(4416/15625)⟩, ⟨areaIndex (1,5,7),true,(21377/100000)⟩, ⟨areaIndex (3,8,9),true,(12371/100000)⟩,
   ⟨areaIndex (2,3,8),true,(215301/1000000)⟩, ⟨areaIndex (1,3,9),true,(160569/1000000)⟩, ⟨areaIndex (2,5,9),true,(115283/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(143887/1000000)⟩, ⟨areaIndex (3,5,9),true,(190863/500000)⟩, ⟨areaIndex (3,4,9),true,(154833/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[19, 400, 8, 408, 416, 403, 384],⟨areaIndex (2,4,8),true,(104627/1000000)⟩⟩, .regular ⟨.polynomial 35,[410, 33, 14, 6, 20, 401, 40],⟨areaIndex (5,8,9),true,(5161/31250)⟩⟩,
   .regular ⟨.polynomial 36,[40, 11, 416],⟨areaIndex (1,2,4),true,(71717/200000)⟩⟩, .regular ⟨.polynomial 37,[429, 423, 5],⟨areaIndex (1,3,8),true,(56361/200000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 3, 412],⟨areaIndex (2,3,4),true,(6452/15625)⟩⟩, .regular ⟨.polynomial 38,[418, 26, 6],⟨areaIndex (2,5,8),true,(298069/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[411, 8, 7],⟨areaIndex (3,5,7),true,(144447/500000)⟩⟩, .regular ⟨.polynomial 40,[412, 12, 5],⟨areaIndex (3,5,9),true,(190931/500000)⟩⟩,
   .support 41 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 48] ⟨areaIndex (1,2,5),true,(152771/1000000)⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [25, 33] ⟨areaIndex (1,2,3),true,(18551/125000)⟩,
   .regular ⟨.polynomial 19,[29],⟨areaIndex (3,4,5),false,(36549/125000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(9173/15625)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(9173/15625)⟩, ⟨areaIndex (3,4,5),false,(36549/125000)⟩, ⟨areaIndex (1,2,3),true,(18551/125000)⟩,
   ⟨areaIndex (1,2,5),true,(152771/1000000)⟩, ⟨areaIndex (3,5,9),true,(190931/500000)⟩, ⟨areaIndex (3,5,7),true,(144447/500000)⟩,
   ⟨areaIndex (2,5,8),true,(298069/1000000)⟩, ⟨areaIndex (2,3,4),true,(6452/15625)⟩, ⟨areaIndex (1,3,8),true,(56361/200000)⟩,
   ⟨areaIndex (1,2,4),true,(71717/200000)⟩, ⟨areaIndex (5,8,9),true,(5161/31250)⟩, ⟨areaIndex (2,4,8),true,(104627/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 20,[25],⟨areaIndex (2,3,4),false,(34403/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 50, 448, 449, 461, 29, 442],⟨areaIndex (1,2,7),true,(60851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[406, 428, 23, 0, 29, 46, 414],⟨areaIndex (7,8,9),true,(119663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[42, 36, 435, 1, 438, 28, 418],⟨areaIndex (4,5,7),true,(125941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[405, 9, 20, 442, 445, 432, 24],⟨areaIndex (2,7,9),true,(23773/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[406, 422, 20, 13, 406],⟨areaIndex (1,5,8),false,(307683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[407, 423, 21, 14, 8, 37],⟨areaIndex (2,3,8),true,(8613/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[408, 424, 22, 15, 448, 435, 27],⟨areaIndex (2,8,9),true,(99341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[409, 425, 23, 16, 27, 12],⟨areaIndex (3,8,9),true,(1547/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[45, 23, 441, 447, 467, 39, 43],⟨areaIndex (0,5,7),true,(71039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[9, 430, 21, 3, 466, 418, 417],⟨areaIndex (0,8,9),false,(11476/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 431, 22, 4, 416, 415],⟨areaIndex (1,2,8),false,(658561/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(658561/1000000)⟩, ⟨areaIndex (0,8,9),false,(11476/15625)⟩, ⟨areaIndex (0,5,7),true,(71039/500000)⟩,
   ⟨areaIndex (3,8,9),true,(1547/12500)⟩, ⟨areaIndex (2,8,9),true,(99341/1000000)⟩, ⟨areaIndex (2,3,8),true,(8613/40000)⟩,
   ⟨areaIndex (1,5,8),false,(307683/500000)⟩, ⟨areaIndex (2,7,9),true,(23773/250000)⟩, ⟨areaIndex (4,5,7),true,(125941/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(119663/1000000)⟩, ⟨areaIndex (1,2,7),true,(60851/500000)⟩, ⟨areaIndex (2,3,4),false,(34403/50000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 432, 23, 5, 21, 452],⟨areaIndex (1,4,8),true,(153997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 433, 24, 6, 12],⟨areaIndex (2,3,8),false,(490433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[389, 431, 20, 7, 16, 415],⟨areaIndex (1,3,8),false,(68503/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 440, 441, 14, 16],⟨areaIndex (3,4,7),false,(16137/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 430, 30, 436, 46, 468, 6],⟨areaIndex (0,5,8),true,(144633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[414, 429, 8, 437, 29, 443, 12],⟨areaIndex (2,7,8),true,(26247/250000)⟩⟩,
   .regular ⟨.polynomial 47,[450, 31],⟨areaIndex (1,3,5),true,(699939/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 33],⟨areaIndex (2,3,5),true,(707643/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[473, 3, 437],⟨areaIndex (0,3,5),true,(330633/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 42, 447],⟨areaIndex (1,2,4),true,(358589/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 454, 4],⟨areaIndex (1,2,8),true,(31969/100000)⟩⟩, .regular ⟨.polynomial 44,[16, 34, 443],⟨areaIndex (2,3,4),true,(51619/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(51619/125000)⟩, ⟨areaIndex (1,2,8),true,(31969/100000)⟩, ⟨areaIndex (1,2,4),true,(358589/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(330633/1000000)⟩, ⟨areaIndex (2,3,5),true,(707643/1000000)⟩, ⟨areaIndex (1,3,5),true,(699939/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(26247/250000)⟩, ⟨areaIndex (0,5,8),true,(144633/1000000)⟩, ⟨areaIndex (3,4,7),false,(16137/31250)⟩,
   ⟨areaIndex (1,3,8),false,(68503/125000)⟩, ⟨areaIndex (2,3,8),false,(490433/1000000)⟩, ⟨areaIndex (1,4,8),true,(153997/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 28,[450, 449, 20],⟨areaIndex (2,4,5),true,(311941/1000000)⟩⟩, .regular ⟨.polynomial 29,[450, 7, 38],⟨areaIndex (2,5,8),true,(298077/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[446, 17, 438],⟨areaIndex (3,4,9),true,(968/3125)⟩⟩, .regular ⟨.polynomial 45,[444, 18, 37],⟨areaIndex (3,5,9),true,(47739/125000)⟩⟩,
   .regular ⟨.polynomial 4,[468, 460, 466, 15, 13],⟨areaIndex (1,4,7),true,(28781/200000)⟩⟩, .regular ⟨.polynomial 5,[32, 457, 470, 9, 434],⟨areaIndex (2,5,9),true,(1153/10000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 3, 470, 458, 29],⟨areaIndex (1,3,9),true,(32123/200000)⟩⟩, .regular ⟨.polynomial 7,[33, 448, 39, 11, 432],⟨areaIndex (2,3,8),true,(43067/200000)⟩⟩,
   .regular ⟨.polynomial 46,[40, 4, 1, 449, 433],⟨areaIndex (3,8,9),true,(61889/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 465, 450, 31, 7, 471, 19],⟨areaIndex (1,5,7),true,(213791/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 45, 451, 12, 42, 9, 33],⟨areaIndex (1,5,8),true,(282661/1000000)⟩⟩, .regular ⟨.polynomial 32,[473, 46, 467, 11, 43, 461, 439],⟨areaIndex (3,7,8),true,(95817/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(95817/1000000)⟩, ⟨areaIndex (1,5,8),true,(282661/1000000)⟩, ⟨areaIndex (1,5,7),true,(213791/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(61889/500000)⟩, ⟨areaIndex (2,3,8),true,(43067/200000)⟩, ⟨areaIndex (1,3,9),true,(32123/200000)⟩,
   ⟨areaIndex (2,5,9),true,(1153/10000)⟩, ⟨areaIndex (1,4,7),true,(28781/200000)⟩, ⟨areaIndex (3,5,9),true,(47739/125000)⟩,
   ⟨areaIndex (3,4,9),true,(968/3125)⟩, ⟨areaIndex (2,5,8),true,(298077/1000000)⟩, ⟨areaIndex (2,4,5),true,(311941/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 33,[2, 47, 468, 11, 1, 462, 440],⟨areaIndex (5,7,8),true,(1001/10000)⟩⟩, .regular ⟨.polynomial 34,[18, 19, 454, 35, 45, 462, 31],⟨areaIndex (2,3,7),true,(90199/500000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 450, 8, 458, 466, 453, 434],⟨areaIndex (2,4,8),true,(104633/1000000)⟩⟩, .regular ⟨.polynomial 35,[460, 31, 14, 6, 19, 451, 38],⟨areaIndex (5,8,9),true,(16519/100000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 11, 466],⟨areaIndex (1,2,4),true,(358607/1000000)⟩⟩, .regular ⟨.polynomial 37,[479, 473, 5],⟨areaIndex (1,3,8),true,(281817/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 3, 462],⟨areaIndex (2,3,4),true,(51621/125000)⟩⟩, .regular ⟨.polynomial 17,[463, 10, 455],⟨areaIndex (3,4,9),true,(154889/500000)⟩⟩,
   .regular ⟨.polynomial 39,[461, 8, 7],⟨areaIndex (3,5,7),true,(288917/1000000)⟩⟩, .regular ⟨.polynomial 40,[462, 12, 5],⟨areaIndex (3,5,9),true,(23873/62500)⟩⟩,
   .support 41 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 46] ⟨areaIndex (1,2,5),true,(38203/250000)⟩, .support 42 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 32] ⟨areaIndex (1,2,3),true,(148431/1000000)⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(148431/1000000)⟩, ⟨areaIndex (1,2,5),true,(38203/250000)⟩, ⟨areaIndex (3,5,9),true,(23873/62500)⟩,
   ⟨areaIndex (3,5,7),true,(288917/1000000)⟩, ⟨areaIndex (3,4,9),true,(154889/500000)⟩, ⟨areaIndex (2,3,4),true,(51621/125000)⟩,
   ⟨areaIndex (1,3,8),true,(281817/1000000)⟩, ⟨areaIndex (1,2,4),true,(358607/1000000)⟩, ⟨areaIndex (5,8,9),true,(16519/100000)⟩,
   ⟨areaIndex (2,4,8),true,(104633/1000000)⟩, ⟨areaIndex (2,3,7),true,(90199/500000)⟩, ⟨areaIndex (5,7,8),true,(1001/10000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 19,[28],⟨areaIndex (3,4,5),false,(292357/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(73379/125000)⟩⟩,
   .regular ⟨.polynomial 20,[25],⟨areaIndex (2,3,4),false,(688059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[40, 48, 498, 499, 511, 28, 492],⟨areaIndex (1,2,7),true,(15213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[40, 34, 484, 0, 487, 27, 467],⟨areaIndex (4,5,7),true,(62971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[454, 8, 19, 491, 494, 481, 23],⟨areaIndex (2,7,9),true,(47547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[455, 471, 19, 12, 455],⟨areaIndex (1,5,8),false,(307677/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[456, 472, 20, 13, 7, 35],⟨areaIndex (2,3,8),true,(107673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[457, 473, 21, 14, 497, 484, 26],⟨areaIndex (2,8,9),true,(49673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[458, 474, 22, 15, 26, 11],⟨areaIndex (3,8,9),true,(123799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[43, 22, 490, 496, 516, 37, 41],⟨areaIndex (0,5,7),true,(17761/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 479, 20, 3, 8],⟨areaIndex (2,3,8),false,(245213/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(245213/500000)⟩, ⟨areaIndex (0,5,7),true,(17761/125000)⟩, ⟨areaIndex (3,8,9),true,(123799/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(49673/500000)⟩, ⟨areaIndex (2,3,8),true,(107673/500000)⟩, ⟨areaIndex (1,5,8),false,(307677/500000)⟩,
   ⟨areaIndex (2,7,9),true,(47547/500000)⟩, ⟨areaIndex (4,5,7),true,(62971/500000)⟩, ⟨areaIndex (1,2,7),true,(15213/125000)⟩,
   ⟨areaIndex (2,3,4),false,(688059/1000000)⟩, ⟨areaIndex (2,4,5),false,(73379/125000)⟩, ⟨areaIndex (3,4,5),false,(292357/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 7, 485, 486, 9, 11],⟨areaIndex (3,4,7),false,(258183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 486, 487, 489, 17, 15],⟨areaIndex (3,7,9),true,(86561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 476, 26, 482, 41, 514, 3],⟨areaIndex (0,5,8),true,(144639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[460, 475, 5, 483, 25, 489, 9],⟨areaIndex (2,7,8),true,(3281/31250)⟩⟩,
   .regular ⟨.polynomial 47,[496, 27],⟨areaIndex (1,3,5),true,(13999/20000)⟩⟩, .regular ⟨.polynomial 22,[1, 29],⟨areaIndex (2,3,5),true,(707659/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[519, 3, 483],⟨areaIndex (0,3,5),true,(330639/1000000)⟩⟩, .regular ⟨.polynomial 49,[521, 514, 5],⟨areaIndex (0,3,9),true,(179561/500000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 39, 494],⟨areaIndex (1,2,4),true,(358609/1000000)⟩⟩, .regular ⟨.polynomial 26,[17, 501, 5],⟨areaIndex (1,2,8),true,(19981/62500)⟩⟩,
   .regular ⟨.polynomial 44,[14, 31, 490],⟨areaIndex (2,3,4),true,(412979/1000000)⟩⟩, .regular ⟨.polynomial 28,[497, 496, 18],⟨areaIndex (2,4,5),true,(155971/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(155971/500000)⟩, ⟨areaIndex (2,3,4),true,(412979/1000000)⟩, ⟨areaIndex (1,2,8),true,(19981/62500)⟩,
   ⟨areaIndex (1,2,4),true,(358609/1000000)⟩, ⟨areaIndex (0,3,9),true,(179561/500000)⟩, ⟨areaIndex (0,3,5),true,(330639/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(707659/1000000)⟩, ⟨areaIndex (1,3,5),true,(13999/20000)⟩, ⟨areaIndex (2,7,8),true,(3281/31250)⟩,
   ⟨areaIndex (0,5,8),true,(144639/1000000)⟩, ⟨areaIndex (3,7,9),true,(86561/500000)⟩, ⟨areaIndex (3,4,7),false,(258183/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 29,[497, 8, 35],⟨areaIndex (2,5,8),true,(74523/250000)⟩⟩, .regular ⟨.polynomial 30,[493, 15, 485],⟨areaIndex (3,4,9),true,(309799/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[491, 16, 34],⟨areaIndex (3,5,9),true,(381989/1000000)⟩⟩, .regular ⟨.polynomial 5,[28, 503, 516, 9, 480],⟨areaIndex (2,5,9),true,(28827/250000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 2, 516, 504, 25],⟨areaIndex (1,3,9),true,(80317/500000)⟩⟩, .regular ⟨.polynomial 46,[35, 2, 0, 494, 478],⟨areaIndex (3,8,9),true,(61903/500000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 510, 495, 26, 5, 516, 18],⟨areaIndex (1,5,7),true,(1069/5000)⟩⟩, .regular ⟨.polynomial 31,[14, 40, 496, 10, 37, 7, 28],⟨areaIndex (1,5,8),true,(282677/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[518, 41, 512, 9, 38, 506, 484],⟨areaIndex (3,7,8),true,(47911/500000)⟩⟩, .regular ⟨.polynomial 33,[2, 42, 513, 9, 1, 507, 485],⟨areaIndex (5,7,8),true,(20021/200000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 18, 499, 30, 40, 507, 27],⟨areaIndex (2,3,7),true,(18041/100000)⟩⟩, .regular ⟨.polynomial 35,[504, 26, 11, 5, 17, 495, 32],⟨areaIndex (5,8,9),true,(82603/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(82603/500000)⟩, ⟨areaIndex (2,3,7),true,(18041/100000)⟩, ⟨areaIndex (5,7,8),true,(20021/200000)⟩,
   ⟨areaIndex (3,7,8),true,(47911/500000)⟩, ⟨areaIndex (1,5,8),true,(282677/1000000)⟩, ⟨areaIndex (1,5,7),true,(1069/5000)⟩,
   ⟨areaIndex (3,8,9),true,(61903/500000)⟩, ⟨areaIndex (1,3,9),true,(80317/500000)⟩, ⟨areaIndex (2,5,9),true,(28827/250000)⟩,
   ⟨areaIndex (3,5,9),true,(381989/1000000)⟩, ⟨areaIndex (3,4,9),true,(309799/1000000)⟩, ⟨areaIndex (2,5,8),true,(74523/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 37,[522, 516, 3],⟨areaIndex (1,3,8),true,(140911/500000)⟩⟩, .regular ⟨.polynomial 39,[502, 4, 3],⟨areaIndex (3,5,7),true,(288927/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[503, 8, 2],⟨areaIndex (3,5,9),true,(95503/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[488, 1, 8, 525, 528, 515, 11],⟨areaIndex (2,7,9),true,(19019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[489, 505, 8, 3, 11, 1],⟨areaIndex (3,8,9),true,(24763/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[486, 501, 0, 509, 6, 515, 1],⟨areaIndex (2,7,8),true,(52497/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(52497/500000)⟩, ⟨areaIndex (3,8,9),true,(24763/200000)⟩, ⟨areaIndex (2,7,9),true,(19019/200000)⟩,
   ⟨areaIndex (3,5,9),true,(95503/250000)⟩, ⟨areaIndex (3,5,7),true,(288927/1000000)⟩, ⟨areaIndex (1,3,8),true,(140911/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(330639/1000000)⟩, ⟨areaIndex (0,3,9),true,(179561/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,8),true,(19981/62500)⟩, ⟨areaIndex (1,3,5),true,(13999/20000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(52497/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmStage1
