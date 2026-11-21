module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(636669/1000000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((241597/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(700081/1000000)), ((76939/200000),(907/1000)), ((201187/500000),(871227/1000000)), ((71/100),(1)), ((119863/1000000),(568489/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,7),false,(139058310957/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩, ⟨areaIndex (1,5,9),false,(190878288971/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,8),false,(392119860483/500000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(874986591987/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (139058310957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (962179783/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (433157209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190878288971/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (392119860483/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (874986591987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 0 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 8 2 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 1 3 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 0 1 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,4,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 7 1 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 7 2 3 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,1,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 7 0 1 3 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 45, 27],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[8, 46, 25],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 39, 26],⟨areaIndex (2,5,8),false,(38809/50000)⟩⟩, .regular ⟨.polynomial 3,[54, 47, 51, 50, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 44, 49, 46, 3],⟨areaIndex (1,3,7),true,(25833/250000)⟩⟩, .regular ⟨.polynomial 5,[68, 29, 63, 43, 16],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 32, 53, 42, 10],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩, .regular ⟨.polynomial 7,[54, 29, 2, 34, 9],⟨areaIndex (1,3,8),true,(13331/125000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 33, 54, 41, 11],⟨areaIndex (1,5,7),true,(18809/200000)⟩⟩, .regular ⟨.polynomial 9,[69, 50, 33, 76, 67, 52, 17],⟨areaIndex (0,5,8),true,(109023/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 50, 35, 59, 43, 2, 8],⟨areaIndex (2,3,7),true,(62429/500000)⟩⟩, .regular ⟨.polynomial 11,[33, 61, 51, 49, 3, 44, 8],⟨areaIndex (1,3,7),true,(53537/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(53537/500000)⟩, ⟨areaIndex (2,3,7),true,(62429/500000)⟩, ⟨areaIndex (0,5,8),true,(109023/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18809/200000)⟩, ⟨areaIndex (1,3,8),true,(13331/125000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩,
   ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (1,3,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(38809/50000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[79, 36, 53, 72, 76, 41, 19],⟨areaIndex (0,4,8),true,(22949/200000)⟩⟩, .regular ⟨.polynomial 13,[36, 47, 45, 41, 49, 33, 16],⟨areaIndex (4,7,9),true,(14607/125000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 32, 46, 41, 50, 33, 14],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 15,[44, 45, 50, 36, 53, 33, 19],⟨areaIndex (5,8,9),true,(28609/250000)⟩⟩,
   .regular ⟨.polynomial 16,[81, 75, 4],⟨areaIndex (0,1,3),true,(146537/500000)⟩⟩, .regular ⟨.polynomial 17,[78, 76, 6],⟨areaIndex (0,2,3),true,(155429/500000)⟩⟩,
   .regular ⟨.polynomial 18,[76, 8, 42],⟨areaIndex (0,3,5),true,(295023/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 59, 36],⟨areaIndex (1,5,8),true,(56009/200000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 5, 47],⟨areaIndex (2,3,4),true,(317587/1000000)⟩⟩, .regular ⟨.polynomial 21,[45, 42, 5],⟨areaIndex (3,5,9),true,(75109/250000)⟩⟩,
   .regular ⟨.polynomial 22,[18],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 23,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (3,5,9),true,(75109/250000)⟩,
   ⟨areaIndex (2,3,4),true,(317587/1000000)⟩, ⟨areaIndex (1,5,8),true,(56009/200000)⟩, ⟨areaIndex (0,3,5),true,(295023/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(155429/500000)⟩, ⟨areaIndex (0,1,3),true,(146537/500000)⟩, ⟨areaIndex (5,8,9),true,(28609/250000)⟩,
   ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (4,7,9),true,(14607/125000)⟩, ⟨areaIndex (0,4,8),true,(22949/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(682413/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[61],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[41, 61, 83, 88, 79, 57, 45],⟨areaIndex (7,8,9),true,(113439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[41, 59, 82, 89, 85, 63, 47],⟨areaIndex (4,5,7),true,(115057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[41, 56, 16, 87, 12, 76],⟨areaIndex (1,3,8),true,(21629/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[41, 54, 20, 88, 97, 38, 73],⟨areaIndex (1,4,8),false,(27319/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[42, 55, 21, 89, 97, 38],⟨areaIndex (1,5,8),false,(771091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[43, 56, 22, 90, 14, 70],⟨areaIndex (2,3,8),true,(53089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[44, 57, 23, 91, 95, 9],⟨areaIndex (2,5,8),false,(705497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 20, 87, 90, 102, 85, 82],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[44, 51, 88, 90, 22, 54, 53],⟨areaIndex (4,7,8),true,(95297/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(95297/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (2,5,8),false,(705497/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(53089/500000)⟩, ⟨areaIndex (1,5,8),false,(771091/1000000)⟩, ⟨areaIndex (1,4,8),false,(27319/40000)⟩,
   ⟨areaIndex (1,3,8),true,(21629/200000)⟩, ⟨areaIndex (4,5,7),true,(115057/1000000)⟩, ⟨areaIndex (7,8,9),true,(113439/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(682413/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[44, 64, 78, 24, 102, 17, 93],⟨areaIndex (0,5,7),true,(14251/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 64, 78, 7, 103, 18, 94],⟨areaIndex (0,5,8),true,(6241/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[45, 62, 18, 8, 86, 74, 70],⟨areaIndex (2,8,9),true,(56657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[8, 3, 79, 81, 86, 9],⟨areaIndex (1,3,7),true,(109227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 57, 80, 31, 36, 78, 7],⟨areaIndex (2,3,7),true,(17329/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[9, 58, 81, 32, 89, 73, 2],⟨areaIndex (2,7,9),true,(11791/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[47, 58, 81, 33, 83, 61, 60],⟨areaIndex (4,7,8),true,(27781/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[16, 70, 28, 10, 58, 57],⟨areaIndex (0,2,8),false,(7579/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[20, 69, 77, 3, 20],⟨areaIndex (3,5,7),false,(64071/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 16, 78, 79, 18, 20],⟨areaIndex (3,4,7),false,(113237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[12, 63, 77, 79, 114, 112, 110],⟨areaIndex (0,1,7),true,(58759/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 4, 69, 74, 94, 7],⟨areaIndex (1,3,8),true,(26387/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(26387/200000)⟩, ⟨areaIndex (0,1,7),true,(58759/500000)⟩, ⟨areaIndex (3,4,7),false,(113237/200000)⟩,
   ⟨areaIndex (3,5,7),false,(64071/100000)⟩, ⟨areaIndex (0,2,8),false,(7579/10000)⟩, ⟨areaIndex (4,7,8),true,(27781/250000)⟩,
   ⟨areaIndex (2,7,9),true,(11791/100000)⟩, ⟨areaIndex (2,3,7),true,(17329/100000)⟩, ⟨areaIndex (1,3,7),true,(109227/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(56657/500000)⟩, ⟨areaIndex (0,5,8),true,(6241/40000)⟩, ⟨areaIndex (0,5,7),true,(14251/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[49, 66, 69, 75, 7, 82, 6],⟨areaIndex (2,7,8),true,(107097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[50, 67, 70, 76, 74, 20, 65],⟨areaIndex (5,7,8),true,(1511/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 72, 74, 88, 9],⟨areaIndex (2,3,8),true,(1967/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 73, 75, 87, 83, 9],⟨areaIndex (2,8,9),true,(123613/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 74],⟨areaIndex (2,3,5),true,(706947/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 107, 93],⟨areaIndex (0,1,8),true,(151759/500000)⟩⟩,
   .regular ⟨.polynomial 27,[112, 16, 78],⟨areaIndex (0,3,5),true,(13681/40000)⟩⟩, .regular ⟨.polynomial 28,[109, 108, 27],⟨areaIndex (0,8,9),true,(299439/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 98, 90],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 0,[65, 9, 84],⟨areaIndex (1,4,8),false,(66937/100000)⟩⟩,
   .regular ⟨.polynomial 30,[100, 98, 15],⟨areaIndex (1,4,8),true,(74281/250000)⟩⟩, .regular ⟨.polynomial 2,[35, 8, 83],⟨areaIndex (2,5,8),false,(43007/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(43007/62500)⟩, ⟨areaIndex (1,4,8),true,(74281/250000)⟩, ⟨areaIndex (1,4,8),false,(66937/100000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,8,9),true,(299439/1000000)⟩, ⟨areaIndex (0,3,5),true,(13681/40000)⟩,
   ⟨areaIndex (0,1,8),true,(151759/500000)⟩, ⟨areaIndex (2,3,5),true,(706947/1000000)⟩, ⟨areaIndex (2,8,9),true,(123613/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1967/15625)⟩, ⟨areaIndex (5,7,8),true,(1511/12500)⟩, ⟨areaIndex (2,7,8),true,(107097/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 31,[94, 93, 31],⟨areaIndex (2,4,5),true,(301057/1000000)⟩⟩, .regular ⟨.polynomial 32,[94, 19, 77],⟨areaIndex (2,5,9),true,(30391/100000)⟩⟩,
   .regular ⟨.polynomial 33,[89, 84, 19],⟨areaIndex (3,4,7),true,(74281/250000)⟩⟩, .regular ⟨.polynomial 34,[87, 85, 13],⟨areaIndex (3,5,7),true,(959/3125)⟩⟩,
   .regular ⟨.polynomial 3,[7, 57, 112, 111, 70],⟨areaIndex (1,2,3),true,(26983/250000)⟩⟩, .regular ⟨.polynomial 4,[112, 105, 17, 107, 7],⟨areaIndex (1,3,7),true,(1793/15625)⟩⟩,
   .regular ⟨.polynomial 6,[1, 92, 113, 102, 39],⟨areaIndex (1,3,9),true,(65641/500000)⟩⟩, .regular ⟨.polynomial 7,[114, 89, 1, 94, 21],⟨areaIndex (1,3,8),true,(132843/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 90, 27, 92, 23],⟨areaIndex (2,3,8),true,(127767/1000000)⟩⟩, .regular ⟨.polynomial 8,[46, 5, 115, 102, 45],⟨areaIndex (1,5,7),true,(52697/500000)⟩⟩,
   .regular ⟨.polynomial 36,[117, 33, 99, 23, 113, 129, 77],⟨areaIndex (0,4,7),true,(100871/1000000)⟩⟩, .regular ⟨.polynomial 11,[93, 48, 111, 18, 3, 104, 11],⟨areaIndex (1,3,7),true,(63587/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(63587/500000)⟩, ⟨areaIndex (0,4,7),true,(100871/1000000)⟩, ⟨areaIndex (1,5,7),true,(52697/500000)⟩,
   ⟨areaIndex (2,3,8),true,(127767/1000000)⟩, ⟨areaIndex (1,3,8),true,(132843/1000000)⟩, ⟨areaIndex (1,3,9),true,(65641/500000)⟩,
   ⟨areaIndex (1,3,7),true,(1793/15625)⟩, ⟨areaIndex (1,2,3),true,(26983/250000)⟩, ⟨areaIndex (3,5,7),true,(959/3125)⟩,
   ⟨areaIndex (3,4,7),true,(74281/250000)⟩, ⟨areaIndex (2,5,9),true,(30391/100000)⟩, ⟨areaIndex (2,4,5),true,(301057/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[50, 106, 10, 9, 108, 43, 48],⟨areaIndex (4,7,9),true,(1777/12500)⟩⟩, .regular ⟨.polynomial 14,[20, 91, 11, 100, 109, 92, 73],⟨areaIndex (2,4,8),true,(126099/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[103, 22, 13, 95, 21, 92, 47],⟨areaIndex (5,8,9),true,(36491/250000)⟩⟩, .regular ⟨.polynomial 37,[82, 7, 99],⟨areaIndex (1,5,8),false,(95541/125000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 2, 103],⟨areaIndex (2,3,4),true,(173433/500000)⟩⟩, .regular ⟨.polynomial 38,[53, 8, 101],⟨areaIndex (2,5,8),false,(686233/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[102, 99, 3],⟨areaIndex (3,5,9),true,(82991/250000)⟩⟩, .regular ⟨.polynomial 22,[14],⟨areaIndex (1,2,5),true,(26983/250000)⟩⟩,
   .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(293053/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(326567/500000)⟩⟩,
   .regular ⟨.polynomial 24,[21],⟨areaIndex (2,3,4),false,(698943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[97, 117, 12, 144, 27, 31, 101],⟨areaIndex (7,8,9),true,(59667/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(59667/500000)⟩, ⟨areaIndex (2,3,4),false,(698943/1000000)⟩, ⟨areaIndex (2,4,5),false,(326567/500000)⟩,
   ⟨areaIndex (3,4,5),false,(293053/1000000)⟩, ⟨areaIndex (1,2,5),true,(26983/250000)⟩, ⟨areaIndex (3,5,9),true,(82991/250000)⟩,
   ⟨areaIndex (2,5,8),false,(686233/1000000)⟩, ⟨areaIndex (2,3,4),true,(173433/500000)⟩, ⟨areaIndex (1,5,8),false,(95541/125000)⟩,
   ⟨areaIndex (5,8,9),true,(36491/250000)⟩, ⟨areaIndex (2,4,8),true,(126099/1000000)⟩, ⟨areaIndex (4,7,9),true,(1777/12500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[40, 35, 138, 145, 141, 23, 103],⟨areaIndex (4,5,7),true,(11853/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[95, 12, 138, 14, 153, 28, 133],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[94, 23, 128, 14, 152, 31, 143],⟨areaIndex (0,5,7),true,(7431/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[95, 114, 28, 19, 153, 32, 144],⟨areaIndex (0,5,8),true,(21967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 38, 128, 18, 23, 35, 19],⟨areaIndex (2,3,7),true,(2868/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[13, 39, 129, 19, 137, 27, 37],⟨areaIndex (2,7,9),true,(122883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[95, 106, 129, 20, 31, 109, 108],⟨areaIndex (4,7,8),true,(11289/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[8, 118, 17, 22, 106, 105],⟨areaIndex (0,2,8),false,(753319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[68, 28, 125, 3, 68],⟨areaIndex (3,5,7),false,(39403/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 126, 127, 10, 12],⟨areaIndex (3,4,7),false,(270813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 44, 45, 127, 162, 160, 40],⟨areaIndex (0,1,7),true,(121529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 4, 117, 122, 142, 23],⟨areaIndex (1,3,8),true,(140999/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(140999/1000000)⟩, ⟨areaIndex (0,1,7),true,(121529/1000000)⟩, ⟨areaIndex (3,4,7),false,(270813/500000)⟩,
   ⟨areaIndex (3,5,7),false,(39403/62500)⟩, ⟨areaIndex (0,2,8),false,(753319/1000000)⟩, ⟨areaIndex (4,7,8),true,(11289/100000)⟩,
   ⟨areaIndex (2,7,9),true,(122883/1000000)⟩, ⟨areaIndex (2,3,7),true,(2868/15625)⟩, ⟨areaIndex (0,5,8),true,(21967/125000)⟩,
   ⟨areaIndex (0,5,7),true,(7431/62500)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (4,5,7),true,(11853/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[97, 114, 117, 123, 7, 130, 6],⟨areaIndex (2,7,8),true,(54569/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[98, 115, 118, 124, 33, 12, 113],⟨areaIndex (5,7,8),true,(62541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 120, 122, 45, 9],⟨areaIndex (2,3,8),true,(131361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 121, 123, 135, 37, 9],⟨areaIndex (2,8,9),true,(3213/25000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 122],⟨areaIndex (2,3,5),true,(177247/250000)⟩⟩, .regular ⟨.polynomial 26,[6, 155, 141],⟨areaIndex (0,1,8),true,(307529/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[160, 14, 126],⟨areaIndex (0,3,5),true,(45217/125000)⟩⟩, .regular ⟨.polynomial 28,[157, 156, 19],⟨areaIndex (0,8,9),true,(152667/500000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 146, 138],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 1,[112, 9, 129],⟨areaIndex (1,5,8),false,(189043/250000)⟩⟩,
   .regular ⟨.polynomial 30,[148, 146, 15],⟨areaIndex (1,4,8),true,(29889/100000)⟩⟩, .regular ⟨.polynomial 2,[83, 8, 131],⟨areaIndex (2,5,8),false,(682639/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(682639/1000000)⟩, ⟨areaIndex (1,4,8),true,(29889/100000)⟩, ⟨areaIndex (1,5,8),false,(189043/250000)⟩,
   ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,8,9),true,(152667/500000)⟩, ⟨areaIndex (0,3,5),true,(45217/125000)⟩,
   ⟨areaIndex (0,1,8),true,(307529/1000000)⟩, ⟨areaIndex (2,3,5),true,(177247/250000)⟩, ⟨areaIndex (2,8,9),true,(3213/25000)⟩,
   ⟨areaIndex (2,3,8),true,(131361/1000000)⟩, ⟨areaIndex (5,7,8),true,(62541/500000)⟩, ⟨areaIndex (2,7,8),true,(54569/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[142, 141, 23],⟨areaIndex (2,4,5),true,(30453/100000)⟩⟩, .regular ⟨.polynomial 32,[142, 19, 125],⟨areaIndex (2,5,9),true,(308883/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[137, 132, 19],⟨areaIndex (3,4,7),true,(29889/100000)⟩⟩, .regular ⟨.polynomial 34,[135, 133, 13],⟨areaIndex (3,5,7),true,(155541/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 45, 160, 159, 118],⟨areaIndex (1,2,3),true,(29079/250000)⟩⟩, .regular ⟨.polynomial 6,[0, 139, 160, 149, 30],⟨areaIndex (1,3,9),true,(34693/250000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 136, 25, 138, 21],⟨areaIndex (2,3,8),true,(65831/500000)⟩⟩, .regular ⟨.polynomial 8,[35, 3, 161, 148, 91],⟨areaIndex (1,5,7),true,(54089/500000)⟩⟩,
   .regular ⟨.polynomial 36,[163, 29, 145, 21, 159, 175, 123],⟨areaIndex (0,4,7),true,(52337/500000)⟩⟩, .regular ⟨.polynomial 39,[38, 31, 7, 45, 153, 1, 93],⟨areaIndex (1,7,9),true,(96393/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[140, 38, 158, 17, 22, 151, 10],⟨areaIndex (1,3,7),true,(130503/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 153, 9, 8, 155, 34, 95],⟨areaIndex (4,7,9),true,(7399/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(7399/50000)⟩, ⟨areaIndex (1,3,7),true,(130503/1000000)⟩, ⟨areaIndex (1,7,9),true,(96393/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(52337/500000)⟩, ⟨areaIndex (1,5,7),true,(54089/500000)⟩, ⟨areaIndex (2,3,8),true,(65831/500000)⟩,
   ⟨areaIndex (1,3,9),true,(34693/250000)⟩, ⟨areaIndex (1,2,3),true,(29079/250000)⟩, ⟨areaIndex (3,5,7),true,(155541/500000)⟩,
   ⟨areaIndex (3,4,7),true,(29889/100000)⟩, ⟨areaIndex (2,5,9),true,(308883/1000000)⟩, ⟨areaIndex (2,4,5),true,(30453/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[19, 138, 10, 147, 156, 139, 120],⟨areaIndex (2,4,8),true,(126901/1000000)⟩⟩, .regular ⟨.polynomial 15,[150, 21, 12, 142, 20, 139, 38],⟨areaIndex (5,8,9),true,(151957/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 162, 24],⟨areaIndex (1,5,8),true,(16313/50000)⟩⟩, .regular ⟨.polynomial 20,[8, 2, 150],⟨areaIndex (2,3,4),true,(351563/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[148, 145, 2],⟨areaIndex (3,5,9),true,(337957/1000000)⟩⟩, .regular ⟨.polynomial 22,[12],⟨areaIndex (1,2,5),true,(29079/250000)⟩⟩,
   .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(72753/250000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(648437/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (2,3,4),false,(69547/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[143, 163, 12, 190, 25, 29, 147],⟨areaIndex (7,8,9),true,(60363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[38, 33, 184, 191, 187, 21, 149],⟨areaIndex (4,5,7),true,(59557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[141, 11, 184, 14, 199, 26, 179],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (4,5,7),true,(59557/500000)⟩, ⟨areaIndex (7,8,9),true,(60363/500000)⟩,
   ⟨areaIndex (2,3,4),false,(69547/100000)⟩, ⟨areaIndex (2,4,5),false,(648437/1000000)⟩, ⟨areaIndex (3,4,5),false,(72753/250000)⟩,
   ⟨areaIndex (1,2,5),true,(29079/250000)⟩, ⟨areaIndex (3,5,9),true,(337957/1000000)⟩, ⟨areaIndex (2,3,4),true,(351563/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(16313/50000)⟩, ⟨areaIndex (5,8,9),true,(151957/1000000)⟩, ⟨areaIndex (2,4,8),true,(126901/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[140, 21, 174, 13, 198, 29, 189],⟨areaIndex (0,5,7),true,(60473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[141, 160, 26, 37, 199, 30, 190],⟨areaIndex (0,5,8),true,(36563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[141, 158, 11, 38, 8, 110],⟨areaIndex (2,5,8),false,(170433/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[29, 37, 175, 19, 22, 34, 20],⟨areaIndex (2,3,7),true,(95701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[30, 38, 176, 20, 184, 26, 36],⟨areaIndex (2,7,9),true,(15579/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[142, 153, 19, 21, 30, 156, 155],⟨areaIndex (4,7,8),true,(56531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[9, 165, 17, 23, 153, 152],⟨areaIndex (0,2,8),false,(15051/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[115, 27, 172, 3, 115],⟨areaIndex (3,5,7),false,(311299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 173, 174, 11, 13],⟨areaIndex (3,4,7),false,(537717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 43, 44, 174, 209, 207, 39],⟨areaIndex (0,1,7),true,(24453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 4, 164, 169, 189, 23],⟨areaIndex (1,3,8),true,(713/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[144, 161, 164, 170, 7, 177, 6],⟨areaIndex (2,7,8),true,(4417/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(4417/40000)⟩, ⟨areaIndex (1,3,8),true,(713/5000)⟩, ⟨areaIndex (0,1,7),true,(24453/200000)⟩,
   ⟨areaIndex (3,4,7),false,(537717/1000000)⟩, ⟨areaIndex (3,5,7),false,(311299/500000)⟩, ⟨areaIndex (0,2,8),false,(15051/20000)⟩,
   ⟨areaIndex (4,7,8),true,(56531/500000)⟩, ⟨areaIndex (2,7,9),true,(15579/125000)⟩, ⟨areaIndex (2,3,7),true,(95701/500000)⟩,
   ⟨areaIndex (2,5,8),false,(170433/250000)⟩, ⟨areaIndex (0,5,8),true,(36563/200000)⟩, ⟨areaIndex (0,5,7),true,(60473/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[145, 162, 165, 171, 32, 13, 160],⟨areaIndex (5,7,8),true,(125723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 167, 169, 44, 9],⟨areaIndex (2,3,8),true,(67247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 168, 170, 182, 36, 9],⟨areaIndex (2,8,9),true,(32493/250000)⟩⟩, .regular ⟨.polynomial 25,[3, 169],⟨areaIndex (2,3,5),true,(28411/40000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 207, 29],⟨areaIndex (0,1,3),true,(43221/125000)⟩⟩, .regular ⟨.polynomial 26,[7, 203, 189],⟨areaIndex (0,1,8),true,(61653/200000)⟩⟩,
   .regular ⟨.polynomial 27,[208, 16, 174],⟨areaIndex (0,3,5),true,(73763/200000)⟩⟩, .regular ⟨.polynomial 28,[205, 204, 21],⟨areaIndex (0,8,9),true,(153363/500000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 194, 186],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 1,[160, 10, 177],⟨areaIndex (1,5,8),false,(754571/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[196, 194, 16],⟨areaIndex (1,4,8),true,(149531/500000)⟩⟩, .regular ⟨.polynomial 2,[131, 9, 179],⟨areaIndex (2,5,8),false,(339753/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(339753/500000)⟩, ⟨areaIndex (1,4,8),true,(149531/500000)⟩, ⟨areaIndex (1,5,8),false,(754571/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,8,9),true,(153363/500000)⟩, ⟨areaIndex (0,3,5),true,(73763/200000)⟩,
   ⟨areaIndex (0,1,8),true,(61653/200000)⟩, ⟨areaIndex (0,1,3),true,(43221/125000)⟩, ⟨areaIndex (2,3,5),true,(28411/40000)⟩,
   ⟨areaIndex (2,8,9),true,(32493/250000)⟩, ⟨areaIndex (2,3,8),true,(67247/500000)⟩, ⟨areaIndex (5,7,8),true,(125723/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[190, 189, 25],⟨areaIndex (2,4,5),true,(152557/500000)⟩⟩, .regular ⟨.polynomial 32,[190, 20, 173],⟨areaIndex (2,5,9),true,(38829/125000)⟩⟩,
   .regular ⟨.polynomial 33,[185, 180, 20],⟨areaIndex (3,4,7),true,(149531/500000)⟩⟩, .regular ⟨.polynomial 34,[183, 181, 14],⟨areaIndex (3,5,7),true,(311723/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 46, 208, 207, 166],⟨areaIndex (1,2,3),true,(118869/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 187, 208, 197, 32],⟨areaIndex (1,3,9),true,(140489/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 184, 26, 186, 22],⟨areaIndex (2,3,8),true,(134687/1000000)⟩⟩, .regular ⟨.polynomial 8,[37, 3, 209, 196, 139],⟨areaIndex (1,5,7),true,(3473/31250)⟩⟩,
   .regular ⟨.polynomial 36,[211, 31, 193, 22, 207, 223, 171],⟨areaIndex (0,4,7),true,(5309/50000)⟩⟩, .regular ⟨.polynomial 39,[40, 33, 7, 46, 201, 1, 141],⟨areaIndex (1,7,9),true,(98921/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[188, 40, 206, 18, 23, 199, 10],⟨areaIndex (1,3,7),true,(132647/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 200, 16, 35, 233, 31, 174],⟨areaIndex (0,2,7),true,(23317/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(23317/250000)⟩, ⟨areaIndex (1,3,7),true,(132647/1000000)⟩, ⟨areaIndex (1,7,9),true,(98921/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(5309/50000)⟩, ⟨areaIndex (1,5,7),true,(3473/31250)⟩, ⟨areaIndex (2,3,8),true,(134687/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(140489/1000000)⟩, ⟨areaIndex (1,2,3),true,(118869/1000000)⟩, ⟨areaIndex (3,5,7),true,(311723/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(149531/500000)⟩, ⟨areaIndex (2,5,9),true,(38829/125000)⟩, ⟨areaIndex (2,4,5),true,(152557/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[43, 202, 10, 9, 204, 37, 144],⟨areaIndex (4,7,9),true,(149289/1000000)⟩⟩, .regular ⟨.polynomial 14,[21, 187, 11, 196, 205, 188, 169],⟨areaIndex (2,4,8),true,(127247/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[199, 23, 13, 191, 22, 188, 41],⟨areaIndex (5,8,9),true,(3829/25000)⟩⟩, .regular ⟨.polynomial 20,[8, 1, 198],⟨areaIndex (2,3,4),true,(177467/500000)⟩⟩,
   .regular ⟨.polynomial 38,[148, 9, 196],⟨areaIndex (2,5,8),false,(679313/1000000)⟩⟩, .regular ⟨.polynomial 21,[197, 194, 2],⟨areaIndex (3,5,9),true,(8479/25000)⟩⟩,
   .regular ⟨.polynomial 22,[13],⟨areaIndex (1,2,5),true,(118869/1000000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(11589/40000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(322533/500000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (2,3,4),false,(347443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[192, 212, 13, 10, 26, 31, 196],⟨areaIndex (7,8,9),true,(969/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[40, 35, 233, 11, 236, 22, 198],⟨areaIndex (4,5,7),true,(119213/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(119213/1000000)⟩, ⟨areaIndex (7,8,9),true,(969/8000)⟩, ⟨areaIndex (2,3,4),false,(347443/500000)⟩,
   ⟨areaIndex (2,4,5),false,(322533/500000)⟩, ⟨areaIndex (3,4,5),false,(11589/40000)⟩, ⟨areaIndex (1,2,5),true,(118869/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(8479/25000)⟩, ⟨areaIndex (2,5,8),false,(679313/1000000)⟩, ⟨areaIndex (2,3,4),true,(177467/500000)⟩,
   ⟨areaIndex (5,8,9),true,(3829/25000)⟩, ⟨areaIndex (2,4,8),true,(127247/1000000)⟩, ⟨areaIndex (4,7,9),true,(149289/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[190, 11, 233, 15, 248, 27, 228],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[189, 22, 223, 14, 247, 30, 238],⟨areaIndex (0,5,7),true,(60841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[190, 209, 27, 39, 248, 31, 239],⟨areaIndex (0,5,8),true,(92617/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[29, 38, 223, 19, 22, 35, 20],⟨areaIndex (2,3,7),true,(24261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[30, 39, 224, 20, 232, 26, 37],⟨areaIndex (2,7,9),true,(31317/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[190, 201, 19, 21, 30, 204, 203],⟨areaIndex (4,7,8),true,(113079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[8, 213, 16, 23, 201, 200],⟨areaIndex (0,2,8),false,(376161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[163, 27, 220, 3, 163],⟨areaIndex (3,5,7),false,(77489/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 221, 222, 10, 12],⟨areaIndex (3,4,7),false,(536291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 44, 45, 222, 257, 255, 39],⟨areaIndex (0,1,7),true,(12247/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 4, 212, 217, 237, 23],⟨areaIndex (1,3,8),true,(143351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[192, 209, 212, 218, 7, 225, 6],⟨areaIndex (2,7,8),true,(11087/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(11087/100000)⟩, ⟨areaIndex (1,3,8),true,(143351/1000000)⟩, ⟨areaIndex (0,1,7),true,(12247/100000)⟩,
   ⟨areaIndex (3,4,7),false,(536291/1000000)⟩, ⟨areaIndex (3,5,7),false,(77489/125000)⟩, ⟨areaIndex (0,2,8),false,(376161/500000)⟩,
   ⟨areaIndex (4,7,8),true,(113079/1000000)⟩, ⟨areaIndex (2,7,9),true,(31317/250000)⟩, ⟨areaIndex (2,3,7),true,(24261/125000)⟩,
   ⟨areaIndex (0,5,8),true,(92617/500000)⟩, ⟨areaIndex (0,5,7),true,(60841/500000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[193, 210, 213, 219, 32, 12, 208],⟨areaIndex (5,7,8),true,(62911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 215, 217, 45, 9],⟨areaIndex (2,3,8),true,(135673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 216, 218, 230, 36, 9],⟨areaIndex (2,8,9),true,(13049/100000)⟩⟩, .regular ⟨.polynomial 25,[3, 217],⟨areaIndex (2,3,5),true,(2221/3125)⟩⟩,
   .regular ⟨.polynomial 40,[6, 255, 29],⟨areaIndex (0,1,3),true,(348117/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 251, 237],⟨areaIndex (0,1,8),true,(30847/100000)⟩⟩,
   .regular ⟨.polynomial 27,[256, 15, 222],⟨areaIndex (0,3,5),true,(185617/500000)⟩⟩, .regular ⟨.polynomial 28,[253, 252, 20],⟨areaIndex (0,8,9),true,(2457/8000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 242, 234],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 1,[208, 10, 225],⟨areaIndex (1,5,8),false,(37691/50000)⟩⟩,
   .regular ⟨.polynomial 30,[244, 242, 16],⟨areaIndex (1,4,8),true,(299079/1000000)⟩⟩, .regular ⟨.polynomial 2,[179, 9, 227],⟨areaIndex (2,5,8),false,(678327/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(678327/1000000)⟩, ⟨areaIndex (1,4,8),true,(299079/1000000)⟩, ⟨areaIndex (1,5,8),false,(37691/50000)⟩,
   ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,8,9),true,(2457/8000)⟩, ⟨areaIndex (0,3,5),true,(185617/500000)⟩,
   ⟨areaIndex (0,1,8),true,(30847/100000)⟩, ⟨areaIndex (0,1,3),true,(348117/1000000)⟩, ⟨areaIndex (2,3,5),true,(2221/3125)⟩,
   ⟨areaIndex (2,8,9),true,(13049/100000)⟩, ⟨areaIndex (2,3,8),true,(135673/1000000)⟩, ⟨areaIndex (5,7,8),true,(62911/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[238, 237, 24],⟨areaIndex (2,4,5),true,(305213/1000000)⟩⟩, .regular ⟨.polynomial 32,[238, 20, 221],⟨areaIndex (2,5,9),true,(77817/250000)⟩⟩,
   .regular ⟨.polynomial 33,[233, 228, 20],⟨areaIndex (3,4,7),true,(299079/1000000)⟩⟩, .regular ⟨.polynomial 34,[231, 229, 14],⟨areaIndex (3,5,7),true,(155911/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 46, 256, 255, 214],⟨areaIndex (1,2,3),true,(2389/20000)⟩⟩, .regular ⟨.polynomial 6,[0, 235, 256, 245, 31],⟨areaIndex (1,3,9),true,(140841/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 232, 26, 234, 22],⟨areaIndex (2,3,8),true,(6787/50000)⟩⟩, .regular ⟨.polynomial 8,[36, 3, 257, 244, 187],⟨areaIndex (1,5,7),true,(56013/500000)⟩⟩,
   .regular ⟨.polynomial 36,[259, 30, 241, 22, 255, 271, 219],⟨areaIndex (0,4,7),true,(21343/200000)⟩⟩, .regular ⟨.polynomial 39,[39, 32, 7, 46, 249, 1, 189],⟨areaIndex (1,7,9),true,(100001/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[236, 39, 254, 18, 23, 247, 10],⟨areaIndex (1,3,7),true,(8337/62500)⟩⟩, .regular ⟨.polynomial 41,[18, 248, 16, 34, 281, 31, 222],⟨areaIndex (0,2,7),true,(94031/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(94031/1000000)⟩, ⟨areaIndex (1,3,7),true,(8337/62500)⟩, ⟨areaIndex (1,7,9),true,(100001/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(21343/200000)⟩, ⟨areaIndex (1,5,7),true,(56013/500000)⟩, ⟨areaIndex (2,3,8),true,(6787/50000)⟩,
   ⟨areaIndex (1,3,9),true,(140841/1000000)⟩, ⟨areaIndex (1,2,3),true,(2389/20000)⟩, ⟨areaIndex (3,5,7),true,(155911/500000)⟩,
   ⟨areaIndex (3,4,7),true,(299079/1000000)⟩, ⟨areaIndex (2,5,9),true,(77817/250000)⟩, ⟨areaIndex (2,4,5),true,(305213/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 13,[42, 250, 10, 9, 252, 36, 192],⟨areaIndex (4,7,9),true,(74819/500000)⟩⟩, .regular ⟨.polynomial 14,[21, 235, 11, 244, 253, 236, 217],⟨areaIndex (2,4,8),true,(127371/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 0, 245],⟨areaIndex (2,3,4),true,(356111/1000000)⟩⟩, .regular ⟨.polynomial 38,[195, 8, 243],⟨areaIndex (2,5,8),false,(33913/50000)⟩⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (1,2,5),true,(2389/20000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(904/3125)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(643889/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(694787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[238, 258, 11, 8, 24, 29, 242],⟨areaIndex (7,8,9),true,(121257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[38, 33, 279, 9, 282, 20, 244],⟨areaIndex (4,5,7),true,(119233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[236, 9, 279, 13, 294, 25, 274],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[235, 20, 269, 12, 293, 28, 284],⟨areaIndex (0,5,7),true,(121933/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(121933/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(119233/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(121257/1000000)⟩, ⟨areaIndex (2,3,4),false,(694787/1000000)⟩, ⟨areaIndex (2,4,5),false,(643889/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(904/3125)⟩, ⟨areaIndex (1,2,5),true,(2389/20000)⟩, ⟨areaIndex (2,5,8),false,(33913/50000)⟩,
   ⟨areaIndex (2,3,4),true,(356111/1000000)⟩, ⟨areaIndex (2,4,8),true,(127371/1000000)⟩, ⟨areaIndex (4,7,9),true,(74819/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[236, 255, 25, 37, 294, 29, 285],⟨areaIndex (0,5,8),true,(2907/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 36, 269, 17, 20, 33, 18],⟨areaIndex (2,3,7),true,(3044/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[28, 37, 270, 18, 278, 24, 35],⟨areaIndex (2,7,9),true,(125499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[236, 247, 17, 19, 28, 250, 249],⟨areaIndex (4,7,8),true,(113081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[8, 259, 14, 21, 247, 246],⟨areaIndex (0,2,8),false,(376131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[209, 25, 266, 3, 209],⟨areaIndex (3,5,7),false,(38699/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 8, 267, 268, 10, 12],⟨areaIndex (3,4,7),false,(535867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[15, 42, 43, 268, 303, 301, 37],⟨areaIndex (0,1,7),true,(7659/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 4, 258, 263, 283, 21],⟨areaIndex (1,3,8),true,(71797/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[238, 255, 258, 264, 7, 271, 6],⟨areaIndex (2,7,8),true,(55499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[239, 256, 259, 265, 30, 12, 254],⟨areaIndex (5,7,8),true,(62919/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 261, 263, 43, 9],⟨areaIndex (2,3,8),true,(136009/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(136009/1000000)⟩, ⟨areaIndex (5,7,8),true,(62919/500000)⟩, ⟨areaIndex (2,7,8),true,(55499/500000)⟩,
   ⟨areaIndex (1,3,8),true,(71797/500000)⟩, ⟨areaIndex (0,1,7),true,(7659/62500)⟩, ⟨areaIndex (3,4,7),false,(535867/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(38699/62500)⟩, ⟨areaIndex (0,2,8),false,(376131/500000)⟩, ⟨areaIndex (4,7,8),true,(113081/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(125499/1000000)⟩, ⟨areaIndex (2,3,7),true,(3044/15625)⟩, ⟨areaIndex (0,5,8),true,(2907/15625)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 262, 264, 276, 34, 9],⟨areaIndex (2,8,9),true,(16333/125000)⟩⟩, .regular ⟨.polynomial 25,[3, 263],⟨areaIndex (2,3,5),true,(11107/15625)⟩⟩,
   .regular ⟨.polynomial 40,[6, 301, 27],⟨areaIndex (0,1,3),true,(43617/125000)⟩⟩, .regular ⟨.polynomial 26,[7, 297, 283],⟨areaIndex (0,1,8),true,(4821/15625)⟩⟩,
   .regular ⟨.polynomial 27,[302, 15, 268],⟨areaIndex (0,3,5),true,(23253/62500)⟩⟩, .regular ⟨.polynomial 28,[299, 298, 20],⟨areaIndex (0,8,9),true,(307257/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 288, 280],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 1,[254, 10, 271],⟨areaIndex (1,5,8),false,(753577/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[290, 288, 16],⟨areaIndex (1,4,8),true,(299081/1000000)⟩⟩, .regular ⟨.polynomial 2,[225, 9, 273],⟨areaIndex (2,5,8),false,(677991/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[284, 283, 24],⟨areaIndex (2,4,5),true,(305233/1000000)⟩⟩, .regular ⟨.polynomial 32,[284, 20, 267],⟨areaIndex (2,5,9),true,(311499/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(311499/1000000)⟩, ⟨areaIndex (2,4,5),true,(305233/1000000)⟩, ⟨areaIndex (2,5,8),false,(677991/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(299081/1000000)⟩, ⟨areaIndex (1,5,8),false,(753577/1000000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩,
   ⟨areaIndex (0,8,9),true,(307257/1000000)⟩, ⟨areaIndex (0,3,5),true,(23253/62500)⟩, ⟨areaIndex (0,1,8),true,(4821/15625)⟩,
   ⟨areaIndex (0,1,3),true,(43617/125000)⟩, ⟨areaIndex (2,3,5),true,(11107/15625)⟩, ⟨areaIndex (2,8,9),true,(16333/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[279, 274, 20],⟨areaIndex (3,4,7),true,(299081/1000000)⟩⟩, .regular ⟨.polynomial 34,[277, 275, 14],⟨areaIndex (3,5,7),true,(155919/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 44, 302, 301, 260],⟨areaIndex (1,2,3),true,(119569/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 281, 302, 291, 31],⟨areaIndex (1,3,9),true,(140909/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 278, 26, 280, 22],⟨areaIndex (2,3,8),true,(34007/250000)⟩⟩, .regular ⟨.polynomial 8,[36, 3, 303, 290, 233],⟨areaIndex (1,5,7),true,(28057/250000)⟩⟩,
   .regular ⟨.polynomial 36,[305, 30, 287, 22, 301, 317, 265],⟨areaIndex (0,4,7),true,(53449/500000)⟩⟩, .regular ⟨.polynomial 11,[281, 38, 299, 17, 22, 292, 9],⟨areaIndex (1,3,7),true,(33397/250000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 293, 15, 33, 326, 30, 267],⟨areaIndex (0,2,7),true,(94271/1000000)⟩⟩, .regular ⟨.polynomial 14,[19, 279, 9, 288, 297, 280, 261],⟨areaIndex (2,4,8),true,(31853/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 0, 289],⟨areaIndex (2,3,4),true,(8911/25000)⟩⟩, .regular ⟨.polynomial 38,[239, 6, 287],⟨areaIndex (2,5,8),false,(169493/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(169493/250000)⟩, ⟨areaIndex (2,3,4),true,(8911/25000)⟩, ⟨areaIndex (2,4,8),true,(31853/250000)⟩,
   ⟨areaIndex (0,2,7),true,(94271/1000000)⟩, ⟨areaIndex (1,3,7),true,(33397/250000)⟩, ⟨areaIndex (0,4,7),true,(53449/500000)⟩,
   ⟨areaIndex (1,5,7),true,(28057/250000)⟩, ⟨areaIndex (2,3,8),true,(34007/250000)⟩, ⟨areaIndex (1,3,9),true,(140909/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(119569/1000000)⟩, ⟨areaIndex (3,5,7),true,(155919/500000)⟩, ⟨areaIndex (3,4,7),true,(299081/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 22,[9],⟨areaIndex (1,2,5),true,(119569/1000000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (3,4,5),false,(4518/15625)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(16089/25000)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (2,3,4),false,(694767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[282, 302, 9, 7, 22, 27, 286],⟨areaIndex (7,8,9),true,(60651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[36, 31, 323, 8, 326, 18, 288],⟨areaIndex (4,5,7),true,(119237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[278, 17, 312, 10, 336, 25, 327],⟨areaIndex (0,5,7),true,(61009/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[279, 298, 22, 34, 337, 26, 328],⟨areaIndex (0,5,8),true,(186321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[24, 33, 312, 14, 17, 30, 15],⟨areaIndex (2,3,7),true,(19499/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[25, 34, 313, 15, 321, 21, 32],⟨areaIndex (2,7,9),true,(62787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[6, 301, 12, 17, 289, 288],⟨areaIndex (0,2,8),false,(376123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[251, 21, 308, 2, 10, 321],⟨areaIndex (1,5,7),true,(112269/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(112269/1000000)⟩, ⟨areaIndex (0,2,8),false,(376123/500000)⟩, ⟨areaIndex (2,7,9),true,(62787/500000)⟩,
   ⟨areaIndex (2,3,7),true,(19499/100000)⟩, ⟨areaIndex (0,5,8),true,(186321/1000000)⟩, ⟨areaIndex (0,5,7),true,(61009/500000)⟩,
   ⟨areaIndex (4,5,7),true,(119237/1000000)⟩, ⟨areaIndex (7,8,9),true,(60651/500000)⟩, ⟨areaIndex (2,3,4),false,(694767/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(16089/25000)⟩, ⟨areaIndex (3,4,5),false,(4518/15625)⟩, ⟨areaIndex (1,2,5),true,(119569/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[252, 22, 309, 3, 252],⟨areaIndex (3,5,7),false,(61901/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 7, 310, 311, 9, 11],⟨areaIndex (3,4,7),false,(535753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[14, 39, 40, 311, 346, 344, 34],⟨areaIndex (0,1,7),true,(61283/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 47, 301, 306, 326, 19],⟨areaIndex (1,3,8),true,(71829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[281, 298, 301, 307, 7, 314, 6],⟨areaIndex (2,7,8),true,(13879/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[282, 299, 302, 308, 27, 11, 297],⟨areaIndex (5,7,8),true,(125841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 304, 306, 40, 9],⟨areaIndex (2,3,8),true,(136093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 305, 307, 319, 31, 9],⟨areaIndex (2,8,9),true,(130721/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 306],⟨areaIndex (2,3,5),true,(355441/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 344, 25],⟨areaIndex (0,1,3),true,(174577/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 340, 326],⟨areaIndex (0,1,8),true,(154283/500000)⟩⟩, .regular ⟨.polynomial 27,[345, 15, 311],⟨areaIndex (0,3,5),true,(372321/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(372321/1000000)⟩, ⟨areaIndex (0,1,8),true,(154283/500000)⟩, ⟨areaIndex (0,1,3),true,(174577/500000)⟩,
   ⟨areaIndex (2,3,5),true,(355441/500000)⟩, ⟨areaIndex (2,8,9),true,(130721/1000000)⟩, ⟨areaIndex (2,3,8),true,(136093/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125841/1000000)⟩, ⟨areaIndex (2,7,8),true,(13879/125000)⟩, ⟨areaIndex (1,3,8),true,(71829/500000)⟩,
   ⟨areaIndex (0,1,7),true,(61283/500000)⟩, ⟨areaIndex (3,4,7),false,(535753/1000000)⟩, ⟨areaIndex (3,5,7),false,(61901/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[342, 341, 19],⟨areaIndex (0,8,9),true,(153651/500000)⟩⟩, .regular ⟨.polynomial 1,[296, 9, 313],⟨areaIndex (1,5,8),false,(753513/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[266, 7, 314],⟨areaIndex (2,5,8),false,(677907/1000000)⟩⟩, .regular ⟨.polynomial 31,[325, 324, 21],⟨areaIndex (2,4,5),true,(305237/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[325, 18, 308],⟨areaIndex (2,5,9),true,(155787/500000)⟩⟩, .regular ⟨.polynomial 34,[317, 315, 11],⟨areaIndex (3,5,7),true,(311841/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[47, 38, 342, 341, 300],⟨areaIndex (1,2,3),true,(14949/125000)⟩⟩, .regular ⟨.polynomial 6,[0, 321, 342, 331, 27],⟨areaIndex (1,3,9),true,(70461/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 318, 23, 320, 19],⟨areaIndex (2,3,8),true,(68049/500000)⟩⟩, .regular ⟨.polynomial 36,[344, 26, 326, 18, 340, 356, 304],⟨areaIndex (0,4,7),true,(1337/12500)⟩⟩,
   .regular ⟨.polynomial 11,[320, 33, 338, 13, 18, 331, 7],⟨areaIndex (1,3,7),true,(26727/200000)⟩⟩, .regular ⟨.polynomial 41,[13, 332, 11, 72, 365, 26, 306],⟨areaIndex (0,2,7),true,(4717/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(4717/50000)⟩, ⟨areaIndex (1,3,7),true,(26727/200000)⟩, ⟨areaIndex (0,4,7),true,(1337/12500)⟩,
   ⟨areaIndex (2,3,8),true,(68049/500000)⟩, ⟨areaIndex (1,3,9),true,(70461/500000)⟩, ⟨areaIndex (1,2,3),true,(14949/125000)⟩,
   ⟨areaIndex (3,5,7),true,(311841/1000000)⟩, ⟨areaIndex (2,5,9),true,(155787/500000)⟩, ⟨areaIndex (2,4,5),true,(305237/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(677907/1000000)⟩, ⟨areaIndex (1,5,8),false,(753513/1000000)⟩, ⟨areaIndex (0,8,9),true,(153651/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 14,[15, 318, 7, 327, 336, 319, 300],⟨areaIndex (2,4,8),true,(1991/15625)⟩⟩, .regular ⟨.polynomial 20,[4, 0, 328],⟨areaIndex (2,3,4),true,(178261/500000)⟩⟩,
   .regular ⟨.polynomial 38,[278, 5, 326],⟨areaIndex (2,5,8),false,(338951/500000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (1,2,5),true,(14949/125000)⟩⟩,
   .regular ⟨.polynomial 23,[19],⟨areaIndex (3,4,5),false,(144559/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(321739/500000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (2,3,4),false,(694763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[321, 341, 9, 7, 18, 23, 325],⟨areaIndex (7,8,9),true,(121317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[33, 27, 362, 8, 365, 16, 327],⟨areaIndex (4,5,7),true,(59619/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[317, 56, 351, 10, 375, 21, 366],⟨areaIndex (0,5,7),true,(61023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[318, 337, 61, 30, 376, 22, 367],⟨areaIndex (0,5,8),true,(46603/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[21, 29, 351, 35, 16, 26, 14],⟨areaIndex (2,3,7),true,(195029/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(195029/1000000)⟩, ⟨areaIndex (0,5,8),true,(46603/250000)⟩, ⟨areaIndex (0,5,7),true,(61023/500000)⟩,
   ⟨areaIndex (4,5,7),true,(59619/500000)⟩, ⟨areaIndex (7,8,9),true,(121317/1000000)⟩, ⟨areaIndex (2,3,4),false,(694763/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(321739/500000)⟩, ⟨areaIndex (3,4,5),false,(144559/500000)⟩, ⟨areaIndex (1,2,5),true,(14949/125000)⟩,
   ⟨areaIndex (2,5,8),false,(338951/500000)⟩, ⟨areaIndex (2,3,4),true,(178261/500000)⟩, ⟨areaIndex (2,4,8),true,(1991/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[22, 30, 352, 36, 360, 19, 28],⟨areaIndex (2,7,9),true,(125597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[6, 340, 12, 16, 328, 327],⟨areaIndex (0,2,8),false,(752243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[290, 20, 347, 2, 10, 360],⟨areaIndex (1,5,7),true,(112277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[291, 21, 348, 3, 291],⟨areaIndex (3,5,7),false,(618971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 7, 349, 350, 9, 11],⟨areaIndex (3,4,7),false,(21429/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[14, 35, 36, 350, 385, 383, 30],⟨areaIndex (0,1,7),true,(122573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 86, 340, 345, 365, 19],⟨areaIndex (1,3,8),true,(71837/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[320, 337, 340, 346, 7, 353, 6],⟨areaIndex (2,7,8),true,(347/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 38, 342, 344, 35, 8],⟨areaIndex (2,3,8),true,(8507/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 39, 343, 345, 357, 28, 8],⟨areaIndex (2,8,9),true,(65369/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 344],⟨areaIndex (2,3,5),true,(71089/100000)⟩⟩, .regular ⟨.polynomial 40,[5, 382, 24],⟨areaIndex (0,1,3),true,(43651/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(43651/125000)⟩, ⟨areaIndex (2,3,5),true,(71089/100000)⟩, ⟨areaIndex (2,8,9),true,(65369/500000)⟩,
   ⟨areaIndex (2,3,8),true,(8507/62500)⟩, ⟨areaIndex (2,7,8),true,(347/3125)⟩, ⟨areaIndex (1,3,8),true,(71837/500000)⟩,
   ⟨areaIndex (0,1,7),true,(122573/1000000)⟩, ⟨areaIndex (3,4,7),false,(21429/40000)⟩, ⟨areaIndex (3,5,7),false,(618971/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(112277/1000000)⟩, ⟨areaIndex (0,2,8),false,(752243/1000000)⟩, ⟨areaIndex (2,7,9),true,(125597/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[6, 378, 364],⟨areaIndex (0,1,8),true,(308573/1000000)⟩⟩, .regular ⟨.polynomial 27,[383, 14, 349],⟨areaIndex (0,3,5),true,(93103/250000)⟩⟩,
   .regular ⟨.polynomial 28,[380, 379, 18],⟨areaIndex (0,8,9),true,(307317/1000000)⟩⟩, .regular ⟨.polynomial 1,[334, 8, 351],⟨areaIndex (1,5,8),false,(753497/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[304, 7, 352],⟨areaIndex (2,5,8),false,(10592/15625)⟩⟩, .regular ⟨.polynomial 31,[363, 362, 20],⟨areaIndex (2,4,5),true,(152619/500000)⟩⟩,
   .regular ⟨.polynomial 32,[363, 17, 346],⟨areaIndex (2,5,9),true,(311597/1000000)⟩⟩, .regular ⟨.polynomial 3,[84, 35, 379, 378, 337],⟨areaIndex (1,2,3),true,(29899/250000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 354, 20, 356, 16],⟨areaIndex (2,3,8),true,(136113/1000000)⟩⟩, .regular ⟨.polynomial 36,[380, 23, 362, 15, 376, 392, 340],⟨areaIndex (0,4,7),true,(5349/50000)⟩⟩,
   .regular ⟨.polynomial 11,[356, 30, 374, 11, 15, 367, 5],⟨areaIndex (1,3,7),true,(26729/200000)⟩⟩, .regular ⟨.polynomial 41,[11, 368, 9, 108, 401, 23, 342],⟨areaIndex (0,2,7),true,(94359/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(94359/1000000)⟩, ⟨areaIndex (1,3,7),true,(26729/200000)⟩, ⟨areaIndex (0,4,7),true,(5349/50000)⟩,
   ⟨areaIndex (2,3,8),true,(136113/1000000)⟩, ⟨areaIndex (1,2,3),true,(29899/250000)⟩, ⟨areaIndex (2,5,9),true,(311597/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(152619/500000)⟩, ⟨areaIndex (2,5,8),false,(10592/15625)⟩, ⟨areaIndex (1,5,8),false,(753497/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(307317/1000000)⟩, ⟨areaIndex (0,3,5),true,(93103/250000)⟩, ⟨areaIndex (0,1,8),true,(308573/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 14,[13, 354, 5, 363, 372, 355, 336],⟨areaIndex (2,4,8),true,(31857/250000)⟩⟩, .regular ⟨.polynomial 20,[4, 0, 364],⟨areaIndex (2,3,4),true,(356541/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[314, 5, 362],⟨areaIndex (2,5,8),false,(677887/1000000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (3,4,5),false,(28911/100000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,5),false,(643459/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (2,3,4),false,(347381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[356, 376, 8, 6, 15, 20, 360],⟨areaIndex (7,8,9),true,(121321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[29, 23, 397, 7, 400, 13, 362],⟨areaIndex (4,5,7),true,(119239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[352, 91, 386, 9, 410, 18, 401],⟨areaIndex (0,5,7),true,(15257/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[353, 372, 96, 26, 411, 19, 402],⟨areaIndex (0,5,8),true,(186443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 64, 386, 31, 14, 23, 13],⟨areaIndex (2,3,7),true,(195037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 65, 387, 32, 395, 16, 25],⟨areaIndex (2,7,9),true,(125603/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(125603/1000000)⟩, ⟨areaIndex (2,3,7),true,(195037/1000000)⟩, ⟨areaIndex (0,5,8),true,(186443/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(15257/125000)⟩, ⟨areaIndex (4,5,7),true,(119239/1000000)⟩, ⟨areaIndex (7,8,9),true,(121321/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(347381/500000)⟩, ⟨areaIndex (2,4,5),false,(643459/1000000)⟩, ⟨areaIndex (3,4,5),false,(28911/100000)⟩,
   ⟨areaIndex (2,5,8),false,(677887/1000000)⟩, ⟨areaIndex (2,3,4),true,(356541/1000000)⟩, ⟨areaIndex (2,4,8),true,(31857/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[324, 54, 381, 1, 324],⟨areaIndex (3,5,7),false,(618963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 5, 382, 383, 7, 9],⟨areaIndex (3,4,7),false,(267859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 68, 30, 383, 418, 416, 25],⟨areaIndex (0,1,7),true,(61287/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 119, 373, 378, 398, 16],⟨areaIndex (1,3,8),true,(71839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[353, 370, 373, 379, 5, 386, 4],⟨areaIndex (2,7,8),true,(55521/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[354, 371, 374, 380, 59, 9, 369],⟨areaIndex (5,7,8),true,(62921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 0, 376, 378, 390, 23, 6],⟨areaIndex (2,8,9),true,(130743/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 377],⟨areaIndex (2,3,5),true,(177723/250000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 415, 21],⟨areaIndex (0,1,3),true,(349219/1000000)⟩⟩, .regular ⟨.polynomial 27,[415, 11, 381],⟨areaIndex (0,3,5),true,(372443/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[412, 411, 15],⟨areaIndex (0,8,9),true,(307321/1000000)⟩⟩, .regular ⟨.polynomial 31,[393, 392, 15],⟨areaIndex (2,4,5),true,(305239/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(305239/1000000)⟩, ⟨areaIndex (0,8,9),true,(307321/1000000)⟩, ⟨areaIndex (0,3,5),true,(372443/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(349219/1000000)⟩, ⟨areaIndex (2,3,5),true,(177723/250000)⟩, ⟨areaIndex (2,8,9),true,(130743/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(62921/500000)⟩, ⟨areaIndex (2,7,8),true,(55521/500000)⟩, ⟨areaIndex (1,3,8),true,(71839/500000)⟩,
   ⟨areaIndex (0,1,7),true,(61287/500000)⟩, ⟨areaIndex (3,4,7),false,(267859/500000)⟩, ⟨areaIndex (3,5,7),false,(618963/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[393, 12, 376],⟨areaIndex (2,5,9),true,(311603/1000000)⟩⟩, .regular ⟨.polynomial 34,[385, 383, 7],⟨areaIndex (3,5,7),true,(155921/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 384, 15, 386, 13],⟨areaIndex (2,3,8),true,(136117/1000000)⟩⟩, .regular ⟨.polynomial 36,[410, 18, 392, 12, 406, 422, 370],⟨areaIndex (0,4,7),true,(106987/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 397, 6, 137, 430, 17, 371],⟨areaIndex (0,2,7),true,(18873/200000)⟩⟩, .regular ⟨.polynomial 14,[9, 383, 4, 392, 401, 384, 365],⟨areaIndex (2,4,8),true,(127429/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[395, 11, 6, 387, 10, 384, 24],⟨areaIndex (5,8,9),true,(153519/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 1, 394],⟨areaIndex (2,3,4),true,(178273/500000)⟩⟩,
   .regular ⟨.polynomial 21,[392, 389, 1],⟨areaIndex (3,5,9),true,(339519/1000000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (2,4,5),false,(321727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[384, 404, 6, 5, 11, 15, 388],⟨areaIndex (7,8,9),true,(121323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[379, 398, 122, 19, 437, 13, 428],⟨areaIndex (0,5,8),true,(186453/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(186453/1000000)⟩, ⟨areaIndex (7,8,9),true,(121323/1000000)⟩, ⟨areaIndex (2,4,5),false,(321727/500000)⟩,
   ⟨areaIndex (3,5,9),true,(339519/1000000)⟩, ⟨areaIndex (2,3,4),true,(178273/500000)⟩, ⟨areaIndex (5,8,9),true,(153519/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(127429/1000000)⟩, ⟨areaIndex (0,2,7),true,(18873/200000)⟩, ⟨areaIndex (0,4,7),true,(106987/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(136117/1000000)⟩, ⟨areaIndex (3,5,7),true,(155921/500000)⟩, ⟨areaIndex (2,5,9),true,(311603/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[2, 28, 405, 406, 408, 398, 3],⟨areaIndex (3,7,9),true,(155513/1000000)⟩⟩, .regular ⟨.polynomial 27,[431, 1, 397],⟨areaIndex (0,3,5),true,(372453/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[433, 427, 1],⟨areaIndex (0,3,9),true,(341513/1000000)⟩⟩, .regular ⟨.polynomial 28,[429, 428, 4],⟨areaIndex (0,8,9),true,(307323/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(307323/1000000)⟩, ⟨areaIndex (0,3,9),true,(341513/1000000)⟩, ⟨areaIndex (0,3,5),true,(372453/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(155513/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(372453/1000000)⟩, ⟨areaIndex (0,3,9),true,(341513/1000000)⟩, ⟨areaIndex (0,8,9),true,(307323/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(299081/1000000)⟩, ⟨areaIndex (3,5,7),true,(155921/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmpStage0
