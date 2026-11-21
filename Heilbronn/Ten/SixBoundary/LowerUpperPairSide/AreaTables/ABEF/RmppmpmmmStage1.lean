module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(636669/1000000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((241597/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(28043/40000)), ((76939/200000),(907/1000)), ((400887/1000000),(871227/1000000)), ((71/100),(1)), ((119863/1000000),(568671/1000000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,7),false,(139058310957/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,8),false,(392119860483/500000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(874986591987/1000000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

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

def relation13 : Relation := .six 4 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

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

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,8,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,2,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 7 1 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 4 3 5 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 7 0 1 3 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 8 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,3,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 41, 25],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 42, 23],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 36, 24],⟨areaIndex (2,5,8),false,(38809/50000)⟩⟩, .regular ⟨.polynomial 3,[50, 43, 47, 46, 8],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 40, 45, 42, 3],⟨areaIndex (1,3,7),true,(25833/250000)⟩⟩, .regular ⟨.polynomial 5,[51, 38, 49, 40, 13],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 30, 49, 39, 10],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩, .regular ⟨.polynomial 7,[50, 28, 2, 32, 9],⟨areaIndex (1,3,8),true,(13331/125000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 31, 50, 38, 11],⟨areaIndex (1,5,7),true,(18809/200000)⟩⟩, .regular ⟨.polynomial 9,[64, 46, 31, 70, 62, 48, 16],⟨areaIndex (0,5,8),true,(109023/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 46, 33, 55, 40, 2, 8],⟨areaIndex (2,3,7),true,(62429/500000)⟩⟩, .regular ⟨.polynomial 11,[32, 57, 47, 46, 3, 41, 8],⟨areaIndex (1,3,7),true,(53537/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(53537/500000)⟩, ⟨areaIndex (2,3,7),true,(62429/500000)⟩, ⟨areaIndex (0,5,8),true,(109023/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18809/200000)⟩, ⟨areaIndex (1,3,8),true,(13331/125000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩,
   ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (1,3,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(38809/50000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 34, 49, 67, 70, 39, 18],⟨areaIndex (0,4,8),true,(22949/200000)⟩⟩, .regular ⟨.polynomial 13,[48, 29, 7, 38, 46, 32, 13],⟨areaIndex (2,4,8),true,(2039/20000)⟩⟩,
   .regular ⟨.polynomial 14,[73, 68, 2],⟨areaIndex (0,1,3),true,(146537/500000)⟩⟩, .regular ⟨.polynomial 15,[71, 69, 4],⟨areaIndex (0,2,3),true,(155429/500000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 6, 38],⟨areaIndex (0,3,5),true,(295023/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 53, 32],⟨areaIndex (1,5,8),true,(56009/200000)⟩⟩,
   .regular ⟨.polynomial 18,[14],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 19,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[55],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 20,[53],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[35, 53, 73, 78, 70, 50, 38],⟨areaIndex (7,8,9),true,(113439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[35, 52, 73, 79, 75, 55, 42],⟨areaIndex (4,5,7),true,(115057/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(115057/1000000)⟩, ⟨areaIndex (7,8,9),true,(113439/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(56009/200000)⟩, ⟨areaIndex (0,3,5),true,(295023/1000000)⟩, ⟨areaIndex (0,2,3),true,(155429/500000)⟩,
   ⟨areaIndex (0,1,3),true,(146537/500000)⟩, ⟨areaIndex (2,4,8),true,(2039/20000)⟩, ⟨areaIndex (0,4,8),true,(22949/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[35, 49, 11, 77, 9, 67],⟨areaIndex (1,3,8),true,(21629/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[35, 47, 15, 78, 86, 32, 64],⟨areaIndex (1,4,8),false,(27319/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[36, 48, 16, 79, 86, 32],⟨areaIndex (1,5,8),false,(771091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[37, 49, 17, 80, 11, 62],⟨areaIndex (2,3,8),true,(53089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[38, 50, 18, 81, 85, 8],⟨areaIndex (2,5,8),false,(705497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[38, 46, 78, 80, 91, 76, 73],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[37, 56, 68, 18, 90, 13, 82],⟨areaIndex (0,5,7),true,(14251/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[38, 56, 68, 6, 91, 14, 83],⟨areaIndex (0,5,8),true,(6241/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[38, 54, 14, 7, 76, 65, 26],⟨areaIndex (2,8,9),true,(94361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[7, 51, 69, 71, 76, 8],⟨areaIndex (1,3,7),true,(109227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 49, 70, 25, 30, 69, 6],⟨areaIndex (2,3,7),true,(17329/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[8, 50, 71, 26, 79, 29, 2],⟨areaIndex (2,7,9),true,(94669/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(94669/1000000)⟩, ⟨areaIndex (2,3,7),true,(17329/100000)⟩, ⟨areaIndex (1,3,7),true,(109227/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(94361/1000000)⟩, ⟨areaIndex (0,5,8),true,(6241/40000)⟩, ⟨areaIndex (0,5,7),true,(14251/125000)⟩,
   ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (2,5,8),false,(705497/1000000)⟩, ⟨areaIndex (2,3,8),true,(53089/500000)⟩,
   ⟨areaIndex (1,5,8),false,(771091/1000000)⟩, ⟨areaIndex (1,4,8),false,(27319/40000)⟩, ⟨areaIndex (1,3,8),true,(21629/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[14, 61, 22, 8, 50, 49],⟨areaIndex (0,2,8),false,(7579/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[17, 60, 67, 2, 18, 79],⟨areaIndex (1,5,7),true,(25571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[18, 61, 68, 3, 16, 17],⟨areaIndex (3,4,7),false,(567783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[19, 62, 69, 4, 19],⟨areaIndex (3,5,7),false,(64071/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 55, 69, 70, 102, 100, 98],⟨areaIndex (0,1,7),true,(58759/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 59, 62, 66, 84, 7],⟨areaIndex (1,3,8),true,(32891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[43, 58, 62, 67, 7, 73, 6],⟨areaIndex (2,7,8),true,(51991/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 58, 64, 65, 78, 8],⟨areaIndex (2,3,8),true,(1967/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 59, 65, 66, 77, 38, 8],⟨areaIndex (2,8,9),true,(95051/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 66],⟨areaIndex (2,3,5),true,(87979/125000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 96, 82],⟨areaIndex (0,1,8),true,(151759/500000)⟩⟩, .regular ⟨.polynomial 23,[100, 15, 69],⟨areaIndex (0,3,5),true,(13681/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(13681/40000)⟩, ⟨areaIndex (0,1,8),true,(151759/500000)⟩, ⟨areaIndex (2,3,5),true,(87979/125000)⟩,
   ⟨areaIndex (2,8,9),true,(95051/1000000)⟩, ⟨areaIndex (2,3,8),true,(1967/15625)⟩, ⟨areaIndex (2,7,8),true,(51991/500000)⟩,
   ⟨areaIndex (1,3,8),true,(32891/250000)⟩, ⟨areaIndex (0,1,7),true,(58759/500000)⟩, ⟨areaIndex (3,5,7),false,(64071/100000)⟩,
   ⟨areaIndex (3,4,7),false,(567783/1000000)⟩, ⟨areaIndex (1,5,7),true,(25571/250000)⟩, ⟨areaIndex (0,2,8),false,(7579/10000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[98, 97, 25],⟨areaIndex (0,8,9),true,(299439/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 87, 80],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[57, 8, 75],⟨areaIndex (1,4,8),false,(669741/1000000)⟩⟩, .regular ⟨.polynomial 2,[31, 7, 73],⟨areaIndex (2,5,8),false,(43007/62500)⟩⟩,
   .regular ⟨.polynomial 26,[83, 82, 28],⟨areaIndex (2,4,5),true,(301057/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 46, 97, 96, 58],⟨areaIndex (1,2,3),true,(26983/250000)⟩⟩,
   .regular ⟨.polynomial 4,[97, 90, 12, 92, 3],⟨areaIndex (1,3,7),true,(114637/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 88, 99, 9, 63],⟨areaIndex (2,5,9),true,(26969/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 80, 99, 89, 34],⟨areaIndex (1,3,9),true,(65641/500000)⟩⟩, .regular ⟨.polynomial 7,[100, 78, 2, 82, 18],⟨areaIndex (1,3,8),true,(2649/20000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 79, 23, 80, 18],⟨areaIndex (2,3,8),true,(25463/200000)⟩⟩, .regular ⟨.polynomial 28,[102, 28, 86, 18, 98, 113, 65],⟨areaIndex (0,4,7),true,(100871/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(100871/1000000)⟩, ⟨areaIndex (2,3,8),true,(25463/200000)⟩, ⟨areaIndex (1,3,8),true,(2649/20000)⟩,
   ⟨areaIndex (1,3,9),true,(65641/500000)⟩, ⟨areaIndex (2,5,9),true,(26969/250000)⟩, ⟨areaIndex (1,3,7),true,(114637/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(26983/250000)⟩, ⟨areaIndex (2,4,5),true,(301057/1000000)⟩, ⟨areaIndex (2,5,8),false,(43007/62500)⟩,
   ⟨areaIndex (1,4,8),false,(669741/1000000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,8,9),true,(299439/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[81, 41, 96, 14, 2, 90, 8],⟨areaIndex (1,3,7),true,(1267/10000)⟩⟩, .regular ⟨.polynomial 13,[15, 77, 5, 86, 94, 80, 61],⟨areaIndex (2,4,8),true,(103349/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[68, 4, 84],⟨areaIndex (1,5,8),false,(764721/1000000)⟩⟩, .regular ⟨.polynomial 30,[43, 4, 85],⟨areaIndex (2,5,8),false,(137337/200000)⟩⟩,
   .regular ⟨.polynomial 18,[10],⟨areaIndex (1,2,5),true,(26983/250000)⟩⟩, .regular ⟨.polynomial 19,[19],⟨areaIndex (3,4,5),false,(37021/125000)⟩⟩,
   .regular ⟨.polynomial 20,[13],⟨areaIndex (2,3,4),false,(698943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[80, 98, 7, 123, 18, 22, 83],⟨areaIndex (7,8,9),true,(11593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[31, 25, 118, 124, 120, 15, 87],⟨areaIndex (4,5,7),true,(11853/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[78, 86, 118, 9, 131, 19, 113],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[77, 96, 108, 9, 130, 22, 122],⟨areaIndex (0,5,7),true,(7431/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[78, 96, 108, 13, 131, 23, 123],⟨areaIndex (0,5,8),true,(170689/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(170689/1000000)⟩, ⟨areaIndex (0,5,7),true,(7431/62500)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (4,5,7),true,(11853/100000)⟩, ⟨areaIndex (7,8,9),true,(11593/100000)⟩, ⟨areaIndex (2,3,4),false,(698943/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(37021/125000)⟩, ⟨areaIndex (1,2,5),true,(26983/250000)⟩, ⟨areaIndex (2,5,8),false,(137337/200000)⟩,
   ⟨areaIndex (1,5,8),false,(764721/1000000)⟩, ⟨areaIndex (2,4,8),true,(103349/1000000)⟩, ⟨areaIndex (1,3,7),true,(1267/10000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 87, 108, 34, 18, 26, 13],⟨areaIndex (2,3,7),true,(182993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[10, 88, 109, 35, 117, 17, 28],⟨areaIndex (2,7,9),true,(95083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[7, 99, 12, 15, 88, 87],⟨areaIndex (0,2,8),false,(753337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[55, 98, 105, 2, 10, 117],⟨areaIndex (1,5,7),true,(2609/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[56, 99, 106, 3, 9, 10],⟨areaIndex (3,4,7),false,(273007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[57, 100, 107, 4, 57],⟨areaIndex (3,5,7),false,(631007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[14, 93, 35, 108, 140, 138, 31],⟨areaIndex (0,1,7),true,(121511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 97, 100, 104, 122, 18],⟨areaIndex (1,3,8),true,(27957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[81, 96, 100, 105, 7, 111, 6],⟨areaIndex (2,7,8),true,(52669/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 96, 102, 103, 35, 8],⟨areaIndex (2,3,8),true,(130703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 97, 103, 104, 115, 26, 8],⟨areaIndex (2,8,9),true,(95499/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 104],⟨areaIndex (2,3,5),true,(176297/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(176297/250000)⟩, ⟨areaIndex (2,8,9),true,(95499/1000000)⟩, ⟨areaIndex (2,3,8),true,(130703/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52669/500000)⟩, ⟨areaIndex (1,3,8),true,(27957/200000)⟩, ⟨areaIndex (0,1,7),true,(121511/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(631007/1000000)⟩, ⟨areaIndex (3,4,7),false,(273007/500000)⟩, ⟨areaIndex (1,5,7),true,(2609/25000)⟩,
   ⟨areaIndex (0,2,8),false,(753337/1000000)⟩, ⟨areaIndex (2,7,9),true,(95083/1000000)⟩, ⟨areaIndex (2,3,7),true,(182993/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[5, 134, 120],⟨areaIndex (0,1,8),true,(307511/1000000)⟩⟩, .regular ⟨.polynomial 23,[138, 13, 107],⟨areaIndex (0,3,5),true,(356689/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[136, 135, 18],⟨areaIndex (0,8,9),true,(30193/100000)⟩⟩, .regular ⟨.polynomial 25,[17, 125, 118],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 1,[94, 8, 110],⟨areaIndex (1,5,8),false,(378693/500000)⟩⟩, .regular ⟨.polynomial 2,[69, 7, 111],⟨areaIndex (2,5,8),false,(683297/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[121, 120, 21],⟨areaIndex (2,4,5),true,(30453/100000)⟩⟩, .regular ⟨.polynomial 3,[3, 34, 135, 134, 96],⟨areaIndex (1,2,3),true,(29079/250000)⟩⟩,
   .regular ⟨.polynomial 5,[27, 125, 136, 8, 100],⟨areaIndex (2,5,9),true,(54481/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 117, 136, 126, 26],⟨areaIndex (1,3,9),true,(34693/250000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 115, 21, 116, 16],⟨areaIndex (2,3,8),true,(130903/1000000)⟩⟩, .regular ⟨.polynomial 28,[138, 24, 122, 16, 134, 149, 101],⟨areaIndex (0,4,7),true,(3271/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(3271/31250)⟩, ⟨areaIndex (2,3,8),true,(130903/1000000)⟩, ⟨areaIndex (1,3,9),true,(34693/250000)⟩,
   ⟨areaIndex (2,5,9),true,(54481/500000)⟩, ⟨areaIndex (1,2,3),true,(29079/250000)⟩, ⟨areaIndex (2,4,5),true,(30453/100000)⟩,
   ⟨areaIndex (2,5,8),false,(683297/1000000)⟩, ⟨areaIndex (1,5,8),false,(378693/500000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,8,9),true,(30193/100000)⟩, ⟨areaIndex (0,3,5),true,(356689/1000000)⟩, ⟨areaIndex (0,1,8),true,(307511/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[119, 34, 117, 5, 118, 127, 29],⟨areaIndex (5,7,8),true,(23537/250000)⟩⟩, .regular ⟨.polynomial 11,[118, 32, 133, 13, 17, 127, 7],⟨areaIndex (1,3,7),true,(64847/500000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 114, 5, 123, 131, 117, 98],⟨areaIndex (2,4,8),true,(25907/250000)⟩⟩, .regular ⟨.polynomial 17,[23, 135, 2],⟨areaIndex (1,5,8),true,(72877/250000)⟩⟩,
   .regular ⟨.polynomial 32,[122, 121, 3],⟨areaIndex (3,5,7),true,(70037/250000)⟩⟩, .regular ⟨.polynomial 18,[9],⟨areaIndex (1,2,5),true,(29079/250000)⟩⟩,
   .regular ⟨.polynomial 19,[18],⟨areaIndex (3,4,5),false,(73703/250000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,3,4),false,(69547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[117, 135, 8, 160, 17, 21, 120],⟨areaIndex (7,8,9),true,(29067/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[30, 24, 155, 161, 157, 14, 124],⟨areaIndex (4,5,7),true,(119113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[115, 123, 155, 10, 168, 18, 150],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[114, 133, 145, 9, 167, 21, 159],⟨areaIndex (0,5,7),true,(120421/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(120421/1000000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (4,5,7),true,(119113/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(29067/250000)⟩, ⟨areaIndex (2,3,4),false,(69547/100000)⟩, ⟨areaIndex (3,4,5),false,(73703/250000)⟩,
   ⟨areaIndex (1,2,5),true,(29079/250000)⟩, ⟨areaIndex (3,5,7),true,(70037/250000)⟩, ⟨areaIndex (1,5,8),true,(72877/250000)⟩,
   ⟨areaIndex (2,4,8),true,(25907/250000)⟩, ⟨areaIndex (1,3,7),true,(64847/500000)⟩, ⟨areaIndex (5,7,8),true,(23537/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[115, 133, 145, 28, 168, 22, 160],⟨areaIndex (0,5,8),true,(5477/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[115, 131, 9, 29, 7, 89],⟨areaIndex (2,5,8),false,(170711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[21, 13, 146, 34, 18, 26, 15],⟨areaIndex (2,3,7),true,(190633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[22, 14, 147, 35, 155, 18, 28],⟨areaIndex (2,7,9),true,(11913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[8, 137, 13, 17, 126, 125],⟨areaIndex (0,2,8),false,(376291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[93, 12, 143, 2, 11, 155],⟨areaIndex (1,5,7),true,(53543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[94, 13, 144, 3, 10, 11],⟨areaIndex (3,4,7),false,(10799/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[95, 14, 145, 4, 95],⟨areaIndex (3,5,7),false,(623367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 19, 35, 146, 178, 176, 31],⟨areaIndex (0,1,7),true,(24443/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 135, 138, 142, 160, 19],⟨areaIndex (1,3,8),true,(141871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[119, 134, 138, 143, 7, 149, 6],⟨areaIndex (2,7,8),true,(13299/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 22, 140, 141, 35, 8],⟨areaIndex (2,3,8),true,(133647/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(133647/1000000)⟩, ⟨areaIndex (2,7,8),true,(13299/125000)⟩, ⟨areaIndex (1,3,8),true,(141871/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24443/200000)⟩, ⟨areaIndex (3,5,7),false,(623367/1000000)⟩, ⟨areaIndex (3,4,7),false,(10799/20000)⟩,
   ⟨areaIndex (1,5,7),true,(53543/500000)⟩, ⟨areaIndex (0,2,8),false,(376291/500000)⟩, ⟨areaIndex (2,7,9),true,(11913/125000)⟩,
   ⟨areaIndex (2,3,7),true,(190633/1000000)⟩, ⟨areaIndex (2,5,8),false,(170711/250000)⟩, ⟨areaIndex (0,5,8),true,(5477/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 23, 141, 142, 153, 27, 8],⟨areaIndex (2,8,9),true,(3829/40000)⟩⟩, .regular ⟨.polynomial 21,[2, 142],⟨areaIndex (2,3,5),true,(353121/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 172, 158],⟨areaIndex (0,1,8),true,(61643/200000)⟩⟩, .regular ⟨.polynomial 23,[176, 14, 145],⟨areaIndex (0,3,5),true,(22579/62500)⟩⟩,
   .regular ⟨.polynomial 24,[174, 173, 19],⟨areaIndex (0,8,9),true,(75567/250000)⟩⟩, .regular ⟨.polynomial 25,[18, 163, 156],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[132, 8, 148],⟨areaIndex (1,5,8),false,(7553/10000)⟩⟩, .regular ⟨.polynomial 2,[107, 7, 149],⟨areaIndex (2,5,8),false,(680353/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[159, 158, 22],⟨areaIndex (2,4,5),true,(305113/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 35, 173, 172, 134],⟨areaIndex (1,2,3),true,(118869/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[28, 163, 174, 8, 138],⟨areaIndex (2,5,9),true,(110227/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 155, 174, 164, 27],⟨areaIndex (1,3,9),true,(140489/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(140489/1000000)⟩, ⟨areaIndex (2,5,9),true,(110227/1000000)⟩, ⟨areaIndex (1,2,3),true,(118869/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(305113/1000000)⟩, ⟨areaIndex (2,5,8),false,(680353/1000000)⟩, ⟨areaIndex (1,5,8),false,(7553/10000)⟩,
   ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,8,9),true,(75567/250000)⟩, ⟨areaIndex (0,3,5),true,(22579/62500)⟩,
   ⟨areaIndex (0,1,8),true,(61643/200000)⟩, ⟨areaIndex (2,3,5),true,(353121/500000)⟩, ⟨areaIndex (2,8,9),true,(3829/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[10, 153, 21, 154, 16],⟨areaIndex (2,3,8),true,(33451/250000)⟩⟩, .regular ⟨.polynomial 28,[176, 25, 160, 16, 172, 187, 139],⟨areaIndex (0,4,7),true,(105807/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 35, 155, 5, 156, 165, 30],⟨areaIndex (5,7,8),true,(94979/1000000)⟩⟩, .regular ⟨.polynomial 11,[156, 33, 171, 13, 17, 165, 7],⟨areaIndex (1,3,7),true,(131831/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 152, 5, 161, 169, 155, 136],⟨areaIndex (2,4,8),true,(103893/1000000)⟩⟩, .regular ⟨.polynomial 30,[117, 4, 159],⟨areaIndex (2,5,8),false,(170049/250000)⟩⟩,
   .regular ⟨.polynomial 32,[160, 159, 3],⟨areaIndex (3,5,7),true,(280979/1000000)⟩⟩, .regular ⟨.polynomial 18,[9],⟨areaIndex (1,2,5),true,(118869/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18],⟨areaIndex (3,4,5),false,(146879/500000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,3,4),false,(694887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[155, 173, 8, 198, 17, 21, 158],⟨areaIndex (7,8,9),true,(116337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[30, 24, 193, 199, 195, 14, 162],⟨areaIndex (4,5,7),true,(119211/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(119211/1000000)⟩, ⟨areaIndex (7,8,9),true,(116337/1000000)⟩, ⟨areaIndex (2,3,4),false,(694887/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(146879/500000)⟩, ⟨areaIndex (1,2,5),true,(118869/1000000)⟩, ⟨areaIndex (3,5,7),true,(280979/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(170049/250000)⟩, ⟨areaIndex (2,4,8),true,(103893/1000000)⟩, ⟨areaIndex (1,3,7),true,(131831/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(94979/1000000)⟩, ⟨areaIndex (0,4,7),true,(105807/1000000)⟩, ⟨areaIndex (2,3,8),true,(33451/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[153, 161, 193, 10, 206, 18, 188],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[152, 171, 183, 9, 205, 21, 197],⟨areaIndex (0,5,7),true,(120897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[153, 171, 183, 28, 206, 22, 198],⟨areaIndex (0,5,8),true,(176691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 12, 183, 33, 17, 25, 14],⟨areaIndex (2,3,7),true,(193309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[21, 13, 184, 34, 192, 17, 27],⟨areaIndex (2,7,9),true,(95507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[7, 174, 12, 16, 163, 162],⟨areaIndex (0,2,8),false,(752359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[130, 11, 180, 2, 10, 192],⟨areaIndex (1,5,7),true,(6749/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[131, 12, 181, 3, 9, 10],⟨areaIndex (3,4,7),false,(16817/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[132, 13, 182, 4, 132],⟨areaIndex (3,5,7),false,(620691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[15, 18, 34, 183, 215, 213, 30],⟨areaIndex (0,1,7),true,(4897/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 172, 175, 179, 197, 18],⟨areaIndex (1,3,8),true,(35679/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[156, 171, 175, 180, 7, 186, 6],⟨areaIndex (2,7,8),true,(106777/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(106777/1000000)⟩, ⟨areaIndex (1,3,8),true,(35679/250000)⟩, ⟨areaIndex (0,1,7),true,(4897/40000)⟩,
   ⟨areaIndex (3,5,7),false,(620691/1000000)⟩, ⟨areaIndex (3,4,7),false,(16817/31250)⟩, ⟨areaIndex (1,5,7),true,(6749/62500)⟩,
   ⟨areaIndex (0,2,8),false,(752359/1000000)⟩, ⟨areaIndex (2,7,9),true,(95507/1000000)⟩, ⟨areaIndex (2,3,7),true,(193309/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(176691/1000000)⟩, ⟨areaIndex (0,5,7),true,(120897/1000000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 21, 177, 178, 34, 8],⟨areaIndex (2,3,8),true,(67391/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 22, 178, 179, 190, 26, 8],⟨areaIndex (2,8,9),true,(23989/250000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 179],⟨areaIndex (2,3,5),true,(706627/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 209, 195],⟨areaIndex (0,1,8),true,(12337/40000)⟩⟩,
   .regular ⟨.polynomial 23,[213, 13, 182],⟨areaIndex (0,3,5),true,(362691/1000000)⟩⟩, .regular ⟨.polynomial 24,[211, 210, 18],⟨areaIndex (0,8,9),true,(302337/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 200, 193],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 1,[169, 8, 185],⟨areaIndex (1,5,8),false,(150891/200000)⟩⟩,
   .regular ⟨.polynomial 2,[144, 7, 186],⟨areaIndex (2,5,8),false,(339609/500000)⟩⟩, .regular ⟨.polynomial 26,[196, 195, 21],⟨areaIndex (2,4,5),true,(305211/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 34, 210, 209, 171],⟨areaIndex (1,2,3),true,(2389/20000)⟩⟩, .regular ⟨.polynomial 5,[27, 200, 211, 8, 175],⟨areaIndex (2,5,9),true,(110621/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(110621/1000000)⟩, ⟨areaIndex (1,2,3),true,(2389/20000)⟩, ⟨areaIndex (2,4,5),true,(305211/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(339609/500000)⟩, ⟨areaIndex (1,5,8),false,(150891/200000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(302337/1000000)⟩, ⟨areaIndex (0,3,5),true,(362691/1000000)⟩, ⟨areaIndex (0,1,8),true,(12337/40000)⟩,
   ⟨areaIndex (2,3,5),true,(706627/1000000)⟩, ⟨areaIndex (2,8,9),true,(23989/250000)⟩, ⟨areaIndex (2,3,8),true,(67391/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 6,[1, 192, 211, 201, 26],⟨areaIndex (1,3,9),true,(3521/25000)⟩⟩, .regular ⟨.polynomial 27,[10, 190, 21, 191, 16],⟨areaIndex (2,3,8),true,(3371/25000)⟩⟩,
   .regular ⟨.polynomial 28,[213, 24, 197, 16, 209, 224, 176],⟨areaIndex (0,4,7),true,(106161/1000000)⟩⟩, .regular ⟨.polynomial 31,[32, 34, 192, 5, 193, 202, 29],⟨areaIndex (5,7,8),true,(95303/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[193, 32, 208, 13, 17, 202, 7],⟨areaIndex (1,3,7),true,(132569/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 189, 5, 198, 206, 192, 173],⟨areaIndex (2,4,8),true,(51991/500000)⟩⟩,
   .regular ⟨.polynomial 30,[154, 4, 196],⟨areaIndex (2,5,8),false,(16979/25000)⟩⟩, .regular ⟨.polynomial 32,[197, 196, 3],⟨areaIndex (3,5,7),true,(281303/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (1,2,5),true,(2389/20000)⟩⟩, .regular ⟨.polynomial 19,[18],⟨areaIndex (3,4,5),false,(293373/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,3,4),false,(694789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[192, 210, 8, 235, 17, 21, 195],⟨areaIndex (7,8,9),true,(58187/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(58187/500000)⟩, ⟨areaIndex (2,3,4),false,(694789/1000000)⟩, ⟨areaIndex (3,4,5),false,(293373/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(2389/20000)⟩, ⟨areaIndex (3,5,7),true,(281303/1000000)⟩, ⟨areaIndex (2,5,8),false,(16979/25000)⟩,
   ⟨areaIndex (2,4,8),true,(51991/500000)⟩, ⟨areaIndex (1,3,7),true,(132569/1000000)⟩, ⟨areaIndex (5,7,8),true,(95303/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(106161/1000000)⟩, ⟨areaIndex (2,3,8),true,(3371/25000)⟩, ⟨areaIndex (1,3,9),true,(3521/25000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[30, 24, 230, 236, 232, 14, 199],⟨areaIndex (4,5,7),true,(119231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[190, 198, 230, 10, 243, 18, 225],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[189, 208, 220, 9, 242, 21, 234],⟨areaIndex (0,5,7),true,(24209/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[190, 208, 220, 28, 243, 22, 235],⟨areaIndex (0,5,8),true,(11071/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 12, 220, 33, 17, 25, 14],⟨areaIndex (2,3,7),true,(12127/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[21, 13, 221, 34, 229, 17, 27],⟨areaIndex (2,7,9),true,(19119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[7, 211, 12, 16, 200, 199],⟨areaIndex (0,2,8),false,(752299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[167, 11, 217, 2, 10, 229],⟨areaIndex (1,5,7),true,(54103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[168, 12, 218, 3, 9, 10],⟨areaIndex (3,4,7),false,(21507/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[169, 13, 219, 4, 169],⟨areaIndex (3,5,7),false,(9687/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[15, 18, 34, 220, 252, 250, 30],⟨areaIndex (0,1,7),true,(61249/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 209, 212, 216, 234, 18],⟨areaIndex (1,3,8),true,(142969/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(142969/1000000)⟩, ⟨areaIndex (0,1,7),true,(61249/500000)⟩, ⟨areaIndex (3,5,7),false,(9687/15625)⟩,
   ⟨areaIndex (3,4,7),false,(21507/40000)⟩, ⟨areaIndex (1,5,7),true,(54103/500000)⟩, ⟨areaIndex (0,2,8),false,(752299/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19119/200000)⟩, ⟨areaIndex (2,3,7),true,(12127/62500)⟩, ⟨areaIndex (0,5,8),true,(11071/62500)⟩,
   ⟨areaIndex (0,5,7),true,(24209/200000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(119231/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[193, 208, 212, 217, 7, 223, 6],⟨areaIndex (2,7,8),true,(53443/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 21, 214, 215, 34, 8],⟨areaIndex (2,3,8),true,(27021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 22, 215, 216, 227, 26, 8],⟨areaIndex (2,8,9),true,(3001/31250)⟩⟩, .regular ⟨.polynomial 21,[2, 216],⟨areaIndex (2,3,5),true,(44171/62500)⟩⟩,
   .regular ⟨.polynomial 33,[5, 250, 23],⟨areaIndex (0,1,3),true,(348067/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 247, 233],⟨areaIndex (0,1,8),true,(154249/500000)⟩⟩,
   .regular ⟨.polynomial 23,[251, 14, 220],⟨areaIndex (0,3,5),true,(5674/15625)⟩⟩, .regular ⟨.polynomial 24,[249, 248, 19],⟨areaIndex (0,8,9),true,(151187/500000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 238, 231],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 1,[207, 9, 223],⟨areaIndex (1,5,8),false,(377101/500000)⟩⟩,
   .regular ⟨.polynomial 2,[182, 8, 224],⟨areaIndex (2,5,8),false,(135779/200000)⟩⟩, .regular ⟨.polynomial 26,[234, 233, 22],⟨areaIndex (2,4,5),true,(305231/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(305231/1000000)⟩, ⟨areaIndex (2,5,8),false,(135779/200000)⟩, ⟨areaIndex (1,5,8),false,(377101/500000)⟩,
   ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(151187/500000)⟩, ⟨areaIndex (0,3,5),true,(5674/15625)⟩,
   ⟨areaIndex (0,1,8),true,(154249/500000)⟩, ⟨areaIndex (0,1,3),true,(348067/1000000)⟩, ⟨areaIndex (2,3,5),true,(44171/62500)⟩,
   ⟨areaIndex (2,8,9),true,(3001/31250)⟩, ⟨areaIndex (2,3,8),true,(27021/200000)⟩, ⟨areaIndex (2,7,8),true,(53443/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 3,[3, 35, 248, 247, 209],⟨areaIndex (1,2,3),true,(119569/1000000)⟩⟩, .regular ⟨.polynomial 5,[28, 238, 249, 9, 213],⟨areaIndex (2,5,9),true,(110713/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 230, 249, 239, 27],⟨areaIndex (1,3,9),true,(35227/250000)⟩⟩, .regular ⟨.polynomial 27,[11, 228, 22, 229, 17],⟨areaIndex (2,3,8),true,(67561/500000)⟩⟩,
   .regular ⟨.polynomial 28,[251, 25, 235, 17, 247, 262, 214],⟨areaIndex (0,4,7),true,(106271/1000000)⟩⟩, .regular ⟨.polynomial 31,[33, 35, 230, 5, 231, 240, 30],⟨areaIndex (5,7,8),true,(23851/250000)⟩⟩,
   .regular ⟨.polynomial 11,[231, 33, 246, 14, 18, 240, 7],⟨areaIndex (1,3,7),true,(132761/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 241, 12, 29, 271, 26, 217],⟨areaIndex (0,2,7),true,(93081/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 228, 6, 237, 245, 231, 212],⟨areaIndex (2,4,8),true,(20801/200000)⟩⟩, .regular ⟨.polynomial 30,[193, 5, 235],⟨areaIndex (2,5,8),false,(339439/500000)⟩⟩,
   .regular ⟨.polynomial 32,[236, 235, 4],⟨areaIndex (3,5,7),true,(70351/250000)⟩⟩, .regular ⟨.polynomial 18,[10],⟨areaIndex (1,2,5),true,(119569/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(119569/1000000)⟩, ⟨areaIndex (3,5,7),true,(70351/250000)⟩, ⟨areaIndex (2,5,8),false,(339439/500000)⟩,
   ⟨areaIndex (2,4,8),true,(20801/200000)⟩, ⟨areaIndex (0,2,7),true,(93081/1000000)⟩, ⟨areaIndex (1,3,7),true,(132761/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(23851/250000)⟩, ⟨areaIndex (0,4,7),true,(106271/1000000)⟩, ⟨areaIndex (2,3,8),true,(67561/500000)⟩,
   ⟨areaIndex (1,3,9),true,(35227/250000)⟩, ⟨areaIndex (2,5,9),true,(110713/1000000)⟩, ⟨areaIndex (1,2,3),true,(119569/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[20],⟨areaIndex (3,4,5),false,(18329/62500)⟩⟩, .regular ⟨.polynomial 20,[13],⟨areaIndex (2,3,4),false,(694769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[231, 249, 9, 6, 18, 23, 234],⟨areaIndex (7,8,9),true,(29097/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[32, 26, 269, 7, 271, 15, 238],⟨areaIndex (4,5,7),true,(29809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[227, 246, 258, 9, 280, 21, 272],⟨areaIndex (0,5,7),true,(121091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[228, 246, 258, 29, 281, 22, 273],⟨areaIndex (0,5,8),true,(7091/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 12, 258, 34, 17, 26, 14],⟨areaIndex (2,3,7),true,(194203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[21, 13, 259, 35, 267, 17, 28],⟨areaIndex (2,7,9),true,(95619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[6, 249, 11, 16, 238, 237],⟨areaIndex (0,2,8),false,(188071/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[205, 10, 255, 2, 9, 267],⟨areaIndex (1,5,7),true,(108257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[206, 11, 256, 3, 8, 9],⟨areaIndex (3,4,7),false,(268781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[207, 12, 257, 4, 207],⟨areaIndex (3,5,7),false,(619797/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(619797/1000000)⟩, ⟨areaIndex (3,4,7),false,(268781/500000)⟩, ⟨areaIndex (1,5,7),true,(108257/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(188071/250000)⟩, ⟨areaIndex (2,7,9),true,(95619/1000000)⟩, ⟨areaIndex (2,3,7),true,(194203/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(7091/40000)⟩, ⟨areaIndex (0,5,7),true,(121091/1000000)⟩, ⟨areaIndex (4,5,7),true,(29809/250000)⟩,
   ⟨areaIndex (7,8,9),true,(29097/250000)⟩, ⟨areaIndex (2,3,4),false,(694769/1000000)⟩, ⟨areaIndex (3,4,5),false,(18329/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[14, 18, 35, 258, 290, 288, 30],⟨areaIndex (0,1,7),true,(122521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 247, 250, 254, 272, 18],⟨areaIndex (1,3,8),true,(17879/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[231, 246, 250, 255, 7, 261, 6],⟨areaIndex (2,7,8),true,(3341/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 21, 252, 253, 35, 8],⟨areaIndex (2,3,8),true,(27037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 22, 253, 254, 265, 26, 8],⟨areaIndex (2,8,9),true,(1921/20000)⟩⟩, .regular ⟨.polynomial 21,[2, 254],⟨areaIndex (2,3,5),true,(353381/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 288, 23],⟨areaIndex (0,1,3),true,(174141/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 285, 271],⟨areaIndex (0,1,8),true,(308521/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[289, 14, 258],⟨areaIndex (0,3,5),true,(14531/40000)⟩⟩, .regular ⟨.polynomial 24,[287, 286, 18],⟨areaIndex (0,8,9),true,(75597/250000)⟩⟩,
   .regular ⟨.polynomial 1,[244, 8, 260],⟨areaIndex (1,5,8),false,(754139/1000000)⟩⟩, .regular ⟨.polynomial 2,[219, 7, 261],⟨areaIndex (2,5,8),false,(135763/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(135763/200000)⟩, ⟨areaIndex (1,5,8),false,(754139/1000000)⟩, ⟨areaIndex (0,8,9),true,(75597/250000)⟩,
   ⟨areaIndex (0,3,5),true,(14531/40000)⟩, ⟨areaIndex (0,1,8),true,(308521/1000000)⟩, ⟨areaIndex (0,1,3),true,(174141/500000)⟩,
   ⟨areaIndex (2,3,5),true,(353381/500000)⟩, ⟨areaIndex (2,8,9),true,(1921/20000)⟩, ⟨areaIndex (2,3,8),true,(27037/200000)⟩,
   ⟨areaIndex (2,7,8),true,(3341/31250)⟩, ⟨areaIndex (1,3,8),true,(17879/125000)⟩, ⟨areaIndex (0,1,7),true,(122521/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[271, 270, 20],⟨areaIndex (2,4,5),true,(76309/250000)⟩⟩, .regular ⟨.polynomial 3,[40, 34, 285, 284, 246],⟨areaIndex (1,2,3),true,(14949/125000)⟩⟩,
   .regular ⟨.polynomial 5,[26, 275, 286, 8, 250],⟨areaIndex (2,5,9),true,(110733/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 267, 286, 276, 25],⟨areaIndex (1,3,9),true,(140921/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 265, 21, 266, 16],⟨areaIndex (2,3,8),true,(135189/1000000)⟩⟩, .regular ⟨.polynomial 28,[288, 24, 272, 16, 284, 299, 251],⟨areaIndex (0,4,7),true,(53153/500000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 33, 267, 5, 268, 277, 28],⟨areaIndex (5,7,8),true,(11929/125000)⟩⟩, .regular ⟨.polynomial 11,[268, 31, 283, 13, 17, 277, 7],⟨areaIndex (1,3,7),true,(66403/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 278, 11, 66, 308, 25, 254],⟨areaIndex (0,2,7),true,(46567/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 265, 6, 274, 282, 268, 249],⟨areaIndex (2,4,8),true,(10401/100000)⟩⟩,
   .regular ⟨.polynomial 30,[230, 5, 272],⟨areaIndex (2,5,8),false,(678811/1000000)⟩⟩, .regular ⟨.polynomial 32,[273, 272, 4],⟨areaIndex (3,5,7),true,(35179/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(35179/125000)⟩, ⟨areaIndex (2,5,8),false,(678811/1000000)⟩, ⟨areaIndex (2,4,8),true,(10401/100000)⟩,
   ⟨areaIndex (0,2,7),true,(46567/500000)⟩, ⟨areaIndex (1,3,7),true,(66403/500000)⟩, ⟨areaIndex (5,7,8),true,(11929/125000)⟩,
   ⟨areaIndex (0,4,7),true,(53153/500000)⟩, ⟨areaIndex (2,3,8),true,(135189/1000000)⟩, ⟨areaIndex (1,3,9),true,(140921/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(110733/1000000)⟩, ⟨areaIndex (1,2,3),true,(14949/125000)⟩, ⟨areaIndex (2,4,5),true,(76309/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 18,[10],⟨areaIndex (1,2,5),true,(14949/125000)⟩⟩, .regular ⟨.polynomial 19,[19],⟨areaIndex (3,4,5),false,(146619/500000)⟩⟩,
   .regular ⟨.polynomial 20,[13],⟨areaIndex (2,3,4),false,(173691/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[268, 286, 9, 6, 17, 22, 271],⟨areaIndex (7,8,9),true,(14549/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[31, 25, 306, 7, 308, 15, 275],⟨areaIndex (4,5,7),true,(119237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[264, 283, 295, 9, 317, 20, 309],⟨areaIndex (0,5,7),true,(60553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[265, 283, 295, 28, 318, 21, 310],⟨areaIndex (0,5,8),true,(88659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 12, 295, 33, 17, 25, 14],⟨areaIndex (2,3,7),true,(607/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[21, 13, 296, 34, 304, 17, 27],⟨areaIndex (2,7,9),true,(11953/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[241, 9, 291, 1, 8, 303],⟨areaIndex (1,5,7),true,(108267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[242, 10, 292, 2, 7, 8],⟨areaIndex (3,4,7),false,(537537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[243, 11, 293, 3, 243],⟨areaIndex (3,5,7),false,(7747/12500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(7747/12500)⟩, ⟨areaIndex (3,4,7),false,(537537/1000000)⟩, ⟨areaIndex (1,5,7),true,(108267/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(11953/125000)⟩, ⟨areaIndex (2,3,7),true,(607/3125)⟩, ⟨areaIndex (0,5,8),true,(88659/500000)⟩,
   ⟨areaIndex (0,5,7),true,(60553/500000)⟩, ⟨areaIndex (4,5,7),true,(119237/1000000)⟩, ⟨areaIndex (7,8,9),true,(14549/125000)⟩,
   ⟨areaIndex (2,3,4),false,(173691/250000)⟩, ⟨areaIndex (3,4,5),false,(146619/500000)⟩, ⟨areaIndex (1,2,5),true,(14949/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 17, 33, 294, 326, 324, 28],⟨areaIndex (0,1,7),true,(122527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 283, 286, 290, 308, 17],⟨areaIndex (1,3,8),true,(71523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[267, 282, 286, 291, 6, 297, 5],⟨areaIndex (2,7,8),true,(53459/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 20, 288, 289, 33, 7],⟨areaIndex (2,3,8),true,(67601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 21, 289, 290, 301, 25, 7],⟨areaIndex (2,8,9),true,(48027/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 290],⟨areaIndex (2,3,5),true,(44173/62500)⟩⟩,
   .regular ⟨.polynomial 33,[5, 324, 22],⟨areaIndex (0,1,3),true,(348333/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 321, 307],⟨areaIndex (0,1,8),true,(308527/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[325, 13, 294],⟨areaIndex (0,3,5),true,(181659/500000)⟩⟩, .regular ⟨.polynomial 24,[323, 322, 17],⟨areaIndex (0,8,9),true,(37799/125000)⟩⟩,
   .regular ⟨.polynomial 1,[280, 8, 296],⟨areaIndex (1,5,8),false,(6033/8000)⟩⟩, .regular ⟨.polynomial 2,[255, 7, 297],⟨areaIndex (2,5,8),false,(339399/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(339399/500000)⟩, ⟨areaIndex (1,5,8),false,(6033/8000)⟩, ⟨areaIndex (0,8,9),true,(37799/125000)⟩,
   ⟨areaIndex (0,3,5),true,(181659/500000)⟩, ⟨areaIndex (0,1,8),true,(308527/1000000)⟩, ⟨areaIndex (0,1,3),true,(348333/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(44173/62500)⟩, ⟨areaIndex (2,8,9),true,(48027/500000)⟩, ⟨areaIndex (2,3,8),true,(67601/500000)⟩,
   ⟨areaIndex (2,7,8),true,(53459/500000)⟩, ⟨areaIndex (1,3,8),true,(71523/500000)⟩, ⟨areaIndex (0,1,7),true,(122527/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 26,[307, 306, 19],⟨areaIndex (2,4,5),true,(305237/1000000)⟩⟩, .regular ⟨.polynomial 3,[76, 33, 321, 320, 282],⟨areaIndex (1,2,3),true,(29899/250000)⟩⟩,
   .regular ⟨.polynomial 5,[25, 311, 322, 8, 286],⟨areaIndex (2,5,9),true,(110737/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 300, 19, 301, 15],⟨areaIndex (2,3,8),true,(135203/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[323, 22, 307, 15, 319, 334, 286],⟨areaIndex (0,4,7),true,(106317/1000000)⟩⟩, .regular ⟨.polynomial 31,[29, 31, 302, 4, 303, 312, 26],⟨areaIndex (5,7,8),true,(95439/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[303, 29, 318, 12, 16, 312, 6],⟨areaIndex (1,3,7),true,(26563/200000)⟩⟩, .regular ⟨.polynomial 34,[12, 313, 10, 101, 343, 23, 289],⟨areaIndex (0,2,7),true,(93147/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 300, 5, 309, 317, 303, 284],⟨areaIndex (2,4,8),true,(26003/250000)⟩⟩, .regular ⟨.polynomial 35,[312, 16, 8, 305, 15, 301, 30],⟨areaIndex (5,8,9),true,(148323/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 1, 311],⟨areaIndex (2,3,4),true,(66443/200000)⟩⟩, .regular ⟨.polynomial 30,[267, 7, 309],⟨areaIndex (2,5,8),false,(678797/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(678797/1000000)⟩, ⟨areaIndex (2,3,4),true,(66443/200000)⟩, ⟨areaIndex (5,8,9),true,(148323/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(26003/250000)⟩, ⟨areaIndex (0,2,7),true,(93147/1000000)⟩, ⟨areaIndex (1,3,7),true,(26563/200000)⟩,
   ⟨areaIndex (5,7,8),true,(95439/1000000)⟩, ⟨areaIndex (0,4,7),true,(106317/1000000)⟩, ⟨areaIndex (2,3,8),true,(135203/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(110737/1000000)⟩, ⟨areaIndex (1,2,3),true,(29899/250000)⟩, ⟨areaIndex (2,4,5),true,(305237/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[310, 309, 6],⟨areaIndex (3,5,7),true,(281439/1000000)⟩⟩, .regular ⟨.polynomial 37,[311, 309, 3],⟨areaIndex (3,5,9),true,(334323/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(133557/200000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (2,3,4),false,(694763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[305, 323, 11, 8, 18, 23, 308],⟨areaIndex (7,8,9),true,(116393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[300, 319, 331, 10, 353, 20, 345],⟨areaIndex (0,5,7),true,(12111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[301, 319, 331, 28, 354, 21, 346],⟨areaIndex (0,5,8),true,(44333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 13, 331, 33, 17, 25, 15],⟨areaIndex (2,3,7),true,(194247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[21, 14, 332, 34, 340, 17, 27],⟨areaIndex (2,7,9),true,(153/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[277, 8, 327, 1, 277],⟨areaIndex (3,5,7),false,(619753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 41, 328, 329, 331, 322, 8],⟨areaIndex (3,7,9),true,(152511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 17, 32, 329, 361, 359, 27],⟨areaIndex (0,1,7),true,(3829/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(3829/31250)⟩, ⟨areaIndex (3,7,9),true,(152511/1000000)⟩, ⟨areaIndex (3,5,7),false,(619753/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(153/1600)⟩, ⟨areaIndex (2,3,7),true,(194247/1000000)⟩, ⟨areaIndex (0,5,8),true,(44333/250000)⟩,
   ⟨areaIndex (0,5,7),true,(12111/100000)⟩, ⟨areaIndex (7,8,9),true,(116393/1000000)⟩, ⟨areaIndex (2,3,4),false,(694763/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(133557/200000)⟩, ⟨areaIndex (3,5,9),true,(334323/1000000)⟩, ⟨areaIndex (3,5,7),true,(281439/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 18, 321, 322, 333, 21, 3],⟨areaIndex (2,8,9),true,(19211/200000)⟩⟩, .regular ⟨.polynomial 33,[1, 355, 18],⟨areaIndex (0,1,3),true,(348343/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[355, 7, 324],⟨areaIndex (0,3,5),true,(90833/250000)⟩⟩, .regular ⟨.polynomial 38,[357, 352, 4],⟨areaIndex (0,3,9),true,(338511/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[354, 353, 11],⟨areaIndex (0,8,9),true,(302393/1000000)⟩⟩, .regular ⟨.polynomial 28,[348, 11, 332, 5, 344, 359, 311],⟨areaIndex (0,4,7),true,(1329/12500)⟩⟩,
   .regular ⟨.polynomial 31,[17, 21, 327, 29, 328, 337, 14],⟨areaIndex (5,7,8),true,(95441/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 337, 4, 125, 367, 11, 313],⟨areaIndex (0,2,7),true,(1863/20000)⟩⟩,
   .regular ⟨.polynomial 32,[330, 329, 1],⟨areaIndex (3,5,7),true,(281441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[322, 340, 3, 1, 4, 8, 325],⟨areaIndex (7,8,9),true,(58197/500000)⟩⟩,
   .regular ⟨.polynomial 24,[360, 359, 0],⟨areaIndex (0,8,9),true,(151197/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(151197/500000)⟩, ⟨areaIndex (7,8,9),true,(58197/500000)⟩, ⟨areaIndex (3,5,7),true,(281441/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1863/20000)⟩, ⟨areaIndex (5,7,8),true,(95441/1000000)⟩, ⟨areaIndex (0,4,7),true,(1329/12500)⟩,
   ⟨areaIndex (0,8,9),true,(302393/1000000)⟩, ⟨areaIndex (0,3,9),true,(338511/1000000)⟩, ⟨areaIndex (0,3,5),true,(90833/250000)⟩,
   ⟨areaIndex (0,1,3),true,(348343/1000000)⟩, ⟨areaIndex (2,8,9),true,(19211/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(338511/1000000)⟩, ⟨areaIndex (0,8,9),true,(151197/500000)⟩, ⟨areaIndex (3,5,7),true,(281441/1000000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmStage1
