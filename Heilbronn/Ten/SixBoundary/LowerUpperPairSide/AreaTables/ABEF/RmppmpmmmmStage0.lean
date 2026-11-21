module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmmStage0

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(365083884889/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,4,5),false,(369677080617/500000000000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(187841/250000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(874986591987/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(511010182611/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(793623989593/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(132116671407/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (365083884889/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (369677080617/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (187841/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (874986591987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (511010182611/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (793623989593/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (132116671407/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 2 1 3 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 3 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 7 1 2 3 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 7 2 3 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 2 3 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 9 0 3 4 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 9 1 3 7 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 1 3 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (3,5,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (4,5,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (5,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,1,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,5) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 4 3 5 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 8 2 3 5 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 0 1 2 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 8 9 1 2 3 4

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,1,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,1,3,7,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,4,9) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨9,2,3,4,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 5 2 4 8 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (3,5,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (4,5,8,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (0,2,3) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 7 1 2 5 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 9 0 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,8,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (5,8,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (1,3,5) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,3,5,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 8 3 5 7 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,3,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 26],⟨areaIndex (7,8,9),false,(214257/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 48, 32],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 27, 19],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 32, 20],⟨areaIndex (3,7,9),false,(442107/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 32, 20],⟨areaIndex (3,8,9),false,(442107/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 33, 29],⟨areaIndex (5,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 52, 56, 55, 11],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 49, 54, 52, 5],⟨areaIndex (1,3,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 47, 58, 48, 17],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[50, 45, 49, 47, 12],⟨areaIndex (2,3,7),true,(122389/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 37, 58, 49, 14],⟨areaIndex (1,3,9),true,(7003/50000)⟩⟩, .regular ⟨.polynomial 9,[59, 37, 3, 39, 8],⟨areaIndex (1,3,8),true,(14757/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(14757/125000)⟩, ⟨areaIndex (1,3,9),true,(7003/50000)⟩, ⟨areaIndex (2,3,7),true,(122389/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (1,3,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,8,9),false,(442107/1000000)⟩, ⟨areaIndex (3,7,9),false,(442107/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (7,8,9),false,(214257/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[52, 38, 2, 40, 9],⟨areaIndex (2,3,8),true,(120877/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 40, 52, 42, 17],⟨areaIndex (3,7,9),true,(115243/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[42, 0, 41, 40, 11],⟨areaIndex (3,8,9),true,(119819/1000000)⟩⟩, .regular ⟨.polynomial 13,[81, 42, 74, 58, 22],⟨areaIndex (0,5,9),true,(102409/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 43, 64, 7, 20],⟨areaIndex (1,5,9),true,(71573/500000)⟩⟩, .regular ⟨.polynomial 15,[65, 34, 0, 46, 18],⟨areaIndex (1,5,7),true,(8021/62500)⟩⟩,
   .regular ⟨.polynomial 16,[58, 35, 9, 47, 19],⟨areaIndex (2,5,7),true,(57711/500000)⟩⟩, .regular ⟨.polynomial 17,[51, 36, 48, 39, 15],⟨areaIndex (4,5,7),true,(58689/500000)⟩⟩,
   .regular ⟨.polynomial 18,[77, 36, 73, 48, 15],⟨areaIndex (0,5,8),true,(58689/500000)⟩⟩, .regular ⟨.polynomial 19,[71, 48, 4, 60, 27],⟨areaIndex (2,5,9),true,(55299/500000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 22, 52, 39, 49],⟨areaIndex (4,7,9),false,(5347/12500)⟩⟩, .regular ⟨.polynomial 21,[71, 84, 50, 90, 12, 87, 36],⟨areaIndex (1,5,9),true,(162413/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(162413/1000000)⟩, ⟨areaIndex (4,7,9),false,(5347/12500)⟩, ⟨areaIndex (2,5,9),true,(55299/500000)⟩,
   ⟨areaIndex (0,5,8),true,(58689/500000)⟩, ⟨areaIndex (4,5,7),true,(58689/500000)⟩, ⟨areaIndex (2,5,7),true,(57711/500000)⟩,
   ⟨areaIndex (1,5,7),true,(8021/62500)⟩, ⟨areaIndex (1,5,9),true,(71573/500000)⟩, ⟨areaIndex (0,5,9),true,(102409/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(119819/1000000)⟩, ⟨areaIndex (3,7,9),true,(115243/1000000)⟩, ⟨areaIndex (2,3,8),true,(120877/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[53, 61, 41, 65, 51, 62, 27],⟨areaIndex (3,7,9),true,(157483/1000000)⟩⟩, .regular ⟨.polynomial 23,[64, 70, 14, 63, 75, 57, 2],⟨areaIndex (1,2,3),true,(111327/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[53, 64, 4, 58, 65, 6, 30],⟨areaIndex (4,7,9),true,(110493/1000000)⟩⟩, .regular ⟨.polynomial 25,[67, 46, 5, 58, 66, 50, 28],⟨areaIndex (2,4,8),true,(102537/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[88, 45, 60, 12, 86, 50, 29],⟨areaIndex (0,4,7),true,(98839/1000000)⟩⟩, .regular ⟨.polynomial 27,[55, 5, 71, 56, 17, 46, 23],⟨areaIndex (1,3,7),true,(144283/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[57, 72, 6, 56, 19, 48, 37],⟨areaIndex (7,8,9),true,(93591/1000000)⟩⟩, .regular ⟨.polynomial 29,[88, 10, 59],⟨areaIndex (0,3,5),true,(151689/500000)⟩⟩,
   .regular ⟨.polynomial 30,[87, 86, 1],⟨areaIndex (0,8,9),true,(279591/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 75, 51],⟨areaIndex (1,5,8),true,(9823/31250)⟩⟩,
   .regular ⟨.polynomial 32,[21, 6, 65],⟨areaIndex (2,3,4),true,(158207/500000)⟩⟩, .regular ⟨.polynomial 33,[73, 16, 15],⟨areaIndex (2,4,5),true,(1629/5000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(1629/5000)⟩, ⟨areaIndex (2,3,4),true,(158207/500000)⟩, ⟨areaIndex (1,5,8),true,(9823/31250)⟩,
   ⟨areaIndex (0,8,9),true,(279591/1000000)⟩, ⟨areaIndex (0,3,5),true,(151689/500000)⟩, ⟨areaIndex (7,8,9),true,(93591/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(144283/1000000)⟩, ⟨areaIndex (0,4,7),true,(98839/1000000)⟩, ⟨areaIndex (2,4,8),true,(102537/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(110493/1000000)⟩, ⟨areaIndex (1,2,3),true,(111327/1000000)⟩, ⟨areaIndex (3,7,9),true,(157483/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[17, 71, 54],⟨areaIndex (2,5,8),true,(150711/500000)⟩⟩, .regular ⟨.polynomial 35,[68, 22, 56],⟨areaIndex (3,4,9),true,(305819/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[39, 13, 55],⟨areaIndex (3,5,7),false,(70453/125000)⟩⟩, .regular ⟨.polynomial 37,[19, 12, 56],⟨areaIndex (4,5,9),true,(320871/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[58, 57, 9],⟨areaIndex (5,8,9),true,(279591/1000000)⟩⟩, .regular ⟨.polynomial 39,[15],⟨areaIndex (1,2,5),true,(111327/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 40,[83],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 41,[9],⟨areaIndex (2,4,5),false,(341793/500000)⟩⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (2,3,4),false,(3371/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[58, 84, 17, 109, 13, 80, 65],⟨areaIndex (7,8,9),true,(3547/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[58, 75, 26, 104, 62, 61],⟨areaIndex (0,1,8),false,(679903/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(679903/1000000)⟩, ⟨areaIndex (7,8,9),true,(3547/31250)⟩, ⟨areaIndex (2,3,4),false,(3371/5000)⟩,
   ⟨areaIndex (2,4,5),false,(341793/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(111327/1000000)⟩, ⟨areaIndex (5,8,9),true,(279591/1000000)⟩, ⟨areaIndex (4,5,9),true,(320871/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(70453/125000)⟩, ⟨areaIndex (3,4,9),true,(305819/1000000)⟩, ⟨areaIndex (2,5,8),true,(150711/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[59, 76, 27, 105, 114, 55],⟨areaIndex (1,5,8),false,(771091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[59, 2, 103, 104, 105, 72, 9],⟨areaIndex (4,5,7),true,(30301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[58, 81, 94, 38, 116, 18, 106],⟨areaIndex (0,5,8),true,(19829/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[58, 80, 33, 21, 101, 90, 29],⟨areaIndex (2,7,9),true,(23891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[59, 80, 18, 40, 102, 91, 30],⟨areaIndex (2,8,9),true,(47549/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[4, 71, 95, 35, 27, 93, 40],⟨areaIndex (2,3,7),true,(183191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[11, 82, 17, 41, 11],⟨areaIndex (2,5,8),false,(693123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 5, 36, 93, 9, 11],⟨areaIndex (3,4,7),false,(510271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 37, 94, 95, 18, 83],⟨areaIndex (3,7,9),true,(105349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[12, 7, 38, 95, 4, 76, 16],⟨areaIndex (7,8,9),true,(118757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 76, 93, 39, 125, 124, 123],⟨areaIndex (0,1,7),true,(123973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 80, 85, 90, 108, 29],⟨areaIndex (1,3,8),true,(76391/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(76391/500000)⟩, ⟨areaIndex (0,1,7),true,(123973/1000000)⟩, ⟨areaIndex (7,8,9),true,(118757/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(105349/500000)⟩, ⟨areaIndex (3,4,7),false,(510271/1000000)⟩, ⟨areaIndex (2,5,8),false,(693123/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(183191/1000000)⟩, ⟨areaIndex (2,8,9),true,(47549/500000)⟩, ⟨areaIndex (2,7,9),true,(23891/250000)⟩,
   ⟨areaIndex (0,5,8),true,(19829/125000)⟩, ⟨areaIndex (4,5,7),true,(30301/250000)⟩, ⟨areaIndex (1,5,8),false,(771091/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[62, 79, 45, 91, 6, 98, 8],⟨areaIndex (2,7,8),true,(105429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[22, 79, 87, 89, 88, 4],⟨areaIndex (3,8,9),true,(74639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[63, 79, 5, 91, 102, 40],⟨areaIndex (2,5,7),true,(58591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[64, 80, 6, 92, 64],⟨areaIndex (3,5,7),false,(510409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[65, 81, 7, 93, 26, 64],⟨areaIndex (4,7,9),false,(90397/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[66, 24, 3, 93, 66],⟨areaIndex (5,8,9),false,(571829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[66, 83, 39, 16, 118, 24, 116],⟨areaIndex (1,2,7),true,(119463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 9, 84, 85, 131, 129, 128],⟨areaIndex (0,2,7),true,(493/4000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 94],⟨areaIndex (2,3,5),true,(705279/1000000)⟩⟩, .regular ⟨.polynomial 0,[95, 11],⟨areaIndex (3,5,9),true,(718607/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 125, 112],⟨areaIndex (0,1,8),true,(309973/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 126, 10],⟨areaIndex (0,2,8),true,(321679/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(321679/1000000)⟩, ⟨areaIndex (0,1,8),true,(309973/1000000)⟩, ⟨areaIndex (3,5,9),true,(718607/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(705279/1000000)⟩, ⟨areaIndex (0,2,7),true,(493/4000)⟩, ⟨areaIndex (1,2,7),true,(119463/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(571829/1000000)⟩, ⟨areaIndex (4,7,9),false,(90397/250000)⟩, ⟨areaIndex (3,5,7),false,(510409/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(58591/500000)⟩, ⟨areaIndex (3,8,9),true,(74639/500000)⟩, ⟨areaIndex (2,7,8),true,(105429/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[129, 21, 100],⟨areaIndex (0,3,5),true,(43079/125000)⟩⟩, .regular ⟨.polynomial 46,[6, 118, 111],⟨areaIndex (1,2,4),true,(305463/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[81, 14, 102],⟨areaIndex (1,5,8),false,(744389/1000000)⟩⟩, .regular ⟨.polynomial 48,[113, 12, 25],⟨areaIndex (2,4,5),true,(165693/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 65, 126, 125, 81],⟨areaIndex (1,2,3),true,(120009/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 7, 125, 116, 34],⟨areaIndex (1,3,9),true,(166241/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 104, 24, 106, 14],⟨areaIndex (2,3,8),true,(32377/200000)⟩⟩, .regular ⟨.polynomial 12,[107, 22, 9, 105, 15],⟨areaIndex (3,8,9),true,(6773/40000)⟩⟩,
   .regular ⟨.polynomial 49,[146, 11, 7, 38, 87],⟨areaIndex (0,2,5),true,(104989/1000000)⟩⟩, .regular ⟨.polynomial 14,[39, 11, 129, 59, 38],⟨areaIndex (1,5,9),true,(43207/250000)⟩⟩,
   .regular ⟨.polynomial 15,[130, 99, 0, 111, 83],⟨areaIndex (1,5,7),true,(34627/250000)⟩⟩, .regular ⟨.polynomial 16,[14, 100, 61, 112, 84],⟨areaIndex (2,5,7),true,(11847/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(11847/100000)⟩, ⟨areaIndex (1,5,7),true,(34627/250000)⟩, ⟨areaIndex (1,5,9),true,(43207/250000)⟩,
   ⟨areaIndex (0,2,5),true,(104989/1000000)⟩, ⟨areaIndex (3,8,9),true,(6773/40000)⟩, ⟨areaIndex (2,3,8),true,(32377/200000)⟩,
   ⟨areaIndex (1,3,9),true,(166241/1000000)⟩, ⟨areaIndex (1,2,3),true,(120009/1000000)⟩, ⟨areaIndex (2,4,5),true,(165693/500000)⟩,
   ⟨areaIndex (1,5,8),false,(744389/1000000)⟩, ⟨areaIndex (1,2,4),true,(305463/1000000)⟩, ⟨areaIndex (0,3,5),true,(43079/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[116, 101, 113, 57, 80],⟨areaIndex (4,5,7),true,(64209/500000)⟩⟩, .regular ⟨.polynomial 19,[135, 15, 3, 124, 91],⟨areaIndex (2,5,9),true,(11777/100000)⟩⟩,
   .regular ⟨.polynomial 50,[115, 58, 112, 10, 114, 124, 40],⟨areaIndex (5,7,8),true,(25243/250000)⟩⟩, .regular ⟨.polynomial 23,[126, 132, 9, 125, 137, 119, 22],⟨areaIndex (1,2,3),true,(69217/500000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 126, 2, 120, 127, 3, 45],⟨areaIndex (4,7,9),true,(123077/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 108, 3, 120, 128, 112, 90],⟨areaIndex (2,4,8),true,(20929/200000)⟩⟩,
   .regular ⟨.polynomial 27,[116, 8, 132, 20, 30, 107, 24],⟨areaIndex (1,3,7),true,(169827/1000000)⟩⟩, .regular ⟨.polynomial 51,[48, 90, 5, 117, 130, 4, 21],⟨areaIndex (2,7,8),false,(242119/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 134, 5],⟨areaIndex (1,5,8),true,(1039/3125)⟩⟩, .regular ⟨.polynomial 32,[14, 3, 124],⟨areaIndex (2,3,4),true,(35953/100000)⟩⟩,
   .regular ⟨.polynomial 52,[51, 15, 122],⟨areaIndex (2,5,8),false,(130423/200000)⟩⟩, .regular ⟨.polynomial 33,[133, 11, 10],⟨areaIndex (2,4,5),true,(21243/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(21243/62500)⟩, ⟨areaIndex (2,5,8),false,(130423/200000)⟩, ⟨areaIndex (2,3,4),true,(35953/100000)⟩,
   ⟨areaIndex (1,5,8),true,(1039/3125)⟩, ⟨areaIndex (2,7,8),false,(242119/1000000)⟩, ⟨areaIndex (1,3,7),true,(169827/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(20929/200000)⟩, ⟨areaIndex (4,7,9),true,(123077/1000000)⟩, ⟨areaIndex (1,2,3),true,(69217/500000)⟩,
   ⟨areaIndex (5,7,8),true,(25243/250000)⟩, ⟨areaIndex (2,5,9),true,(11777/100000)⟩, ⟨areaIndex (4,5,7),true,(64209/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[127, 16, 115],⟨areaIndex (3,4,9),true,(14213/40000)⟩⟩, .regular ⟨.polynomial 53,[125, 123, 10],⟨areaIndex (3,5,7),true,(71743/250000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 99, 115],⟨areaIndex (3,7,9),false,(86827/200000)⟩⟩, .regular ⟨.polynomial 37,[14, 10, 116],⟨areaIndex (4,5,9),true,(68899/200000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 117, 42],⟨areaIndex (5,8,9),true,(312729/1000000)⟩⟩, .regular ⟨.polynomial 39,[13],⟨areaIndex (1,2,5),true,(69217/500000)⟩⟩,
   .regular ⟨.polynomial 40,[33],⟨areaIndex (3,4,5),false,(294721/1000000)⟩⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (2,4,5),false,(64047/100000)⟩⟩,
   .regular ⟨.polynomial 41,[8],⟨areaIndex (2,3,4),false,(41257/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[57, 147, 160, 46, 171, 30],⟨areaIndex (1,5,7),false,(528027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[114, 137, 150, 46, 172, 33, 162],⟨areaIndex (0,5,8),true,(85751/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[114, 9, 24, 16, 157, 146, 21],⟨areaIndex (2,7,9),true,(3039/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(3039/31250)⟩, ⟨areaIndex (0,5,8),true,(85751/500000)⟩, ⟨areaIndex (1,5,7),false,(528027/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(41257/62500)⟩, ⟨areaIndex (2,4,5),false,(64047/100000)⟩, ⟨areaIndex (3,4,5),false,(294721/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(69217/500000)⟩, ⟨areaIndex (5,8,9),true,(312729/1000000)⟩, ⟨areaIndex (4,5,9),true,(68899/200000)⟩,
   ⟨areaIndex (3,7,9),false,(86827/200000)⟩, ⟨areaIndex (3,5,7),true,(71743/250000)⟩, ⟨areaIndex (3,4,9),true,(14213/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[115, 136, 15, 48, 158, 147, 22],⟨areaIndex (2,8,9),true,(96821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[34, 22, 151, 26, 21, 40, 30],⟨areaIndex (2,3,7),true,(13351/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[35, 23, 152, 27, 32, 40, 30],⟨areaIndex (3,7,9),true,(14739/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 26, 27, 149, 6, 8],⟨areaIndex (3,4,7),false,(60619/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[8, 27, 28, 150, 3, 131, 11],⟨areaIndex (7,8,9),true,(15709/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[18, 26, 52, 29, 180, 179, 42],⟨areaIndex (0,1,7),true,(132417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 135, 140, 145, 163, 23],⟨areaIndex (1,3,8),true,(165657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[117, 134, 35, 146, 5, 153, 7],⟨areaIndex (2,7,8),true,(27433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[52, 29, 142, 144, 123, 10],⟨areaIndex (1,5,8),false,(725549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[53, 30, 143, 145, 156, 31, 9],⟨areaIndex (2,8,9),true,(98287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[54, 31, 144, 146, 48, 7],⟨areaIndex (3,8,9),true,(173903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[120, 136, 8, 21, 50, 33],⟨areaIndex (2,5,7),true,(122081/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(122081/1000000)⟩, ⟨areaIndex (3,8,9),true,(173903/1000000)⟩, ⟨areaIndex (2,8,9),true,(98287/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(725549/1000000)⟩, ⟨areaIndex (2,7,8),true,(27433/250000)⟩, ⟨areaIndex (1,3,8),true,(165657/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(132417/1000000)⟩, ⟨areaIndex (7,8,9),true,(15709/125000)⟩, ⟨areaIndex (3,4,7),false,(60619/125000)⟩,
   ⟨areaIndex (3,7,9),true,(14739/62500)⟩, ⟨areaIndex (2,3,7),true,(13351/62500)⟩, ⟨areaIndex (2,8,9),true,(96821/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[121, 137, 9, 22, 121],⟨areaIndex (3,5,7),false,(485283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, false⟩,[122, 138, 10, 23, 154, 21],⟨areaIndex (4,5,7),true,(66029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[123, 139, 11, 24, 25, 122],⟨areaIndex (4,7,9),false,(348783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[124, 22, 4, 151, 124],⟨areaIndex (5,8,9),false,(136801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[124, 141, 35, 2, 50, 22, 174],⟨areaIndex (1,2,7),true,(127719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 12, 142, 38, 44, 53, 186],⟨areaIndex (0,2,7),true,(67309/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 152],⟨areaIndex (2,3,5),true,(354791/500000)⟩⟩, .regular ⟨.polynomial 0,[153, 14],⟨areaIndex (3,5,9),true,(362761/500000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 183, 12],⟨areaIndex (0,2,8),true,(6747/20000)⟩⟩, .regular ⟨.polynomial 45,[186, 22, 157],⟨areaIndex (0,3,5),true,(178751/500000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 175, 168],⟨areaIndex (1,2,4),true,(313719/1000000)⟩⟩, .regular ⟨.polynomial 48,[169, 11, 9],⟨areaIndex (2,4,5),true,(347139/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(347139/1000000)⟩, ⟨areaIndex (1,2,4),true,(313719/1000000)⟩, ⟨areaIndex (0,3,5),true,(178751/500000)⟩,
   ⟨areaIndex (0,2,8),true,(6747/20000)⟩, ⟨areaIndex (3,5,9),true,(362761/500000)⟩, ⟨areaIndex (2,3,5),true,(354791/500000)⟩,
   ⟨areaIndex (0,2,7),true,(67309/500000)⟩, ⟨areaIndex (1,2,7),true,(127719/1000000)⟩, ⟨areaIndex (5,8,9),false,(136801/250000)⟩,
   ⟨areaIndex (4,7,9),false,(348783/1000000)⟩, ⟨areaIndex (4,5,7),true,(66029/500000)⟩, ⟨areaIndex (3,5,7),false,(485283/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 8,[44, 4, 180, 171, 89],⟨areaIndex (1,3,9),true,(36379/200000)⟩⟩, .regular ⟨.polynomial 10,[6, 159, 23, 161, 12],⟨areaIndex (2,3,8),true,(88461/500000)⟩⟩,
   .regular ⟨.polynomial 12,[162, 23, 6, 160, 13],⟨areaIndex (3,8,9),true,(184233/1000000)⟩⟩, .regular ⟨.polynomial 49,[201, 8, 5, 33, 142],⟨areaIndex (0,2,5),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 8, 184, 50, 93],⟨areaIndex (1,5,9),true,(12553/62500)⟩⟩, .regular ⟨.polynomial 15,[185, 154, 0, 39, 138],⟨areaIndex (1,5,7),true,(75039/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 155, 52, 40, 139],⟨areaIndex (2,5,7),true,(122573/1000000)⟩⟩, .regular ⟨.polynomial 17,[171, 156, 41, 50, 40],⟨areaIndex (4,5,7),true,(141123/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[190, 12, 3, 179, 146],⟨areaIndex (2,5,9),true,(24477/200000)⟩⟩, .regular ⟨.polynomial 50,[43, 51, 167, 9, 169, 179, 36],⟨areaIndex (5,7,8),true,(107501/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[181, 187, 9, 180, 192, 174, 19],⟨areaIndex (1,2,3),true,(147691/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 181, 2, 175, 182, 3, 100],⟨areaIndex (4,7,9),true,(31627/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(31627/250000)⟩, ⟨areaIndex (1,2,3),true,(147691/1000000)⟩, ⟨areaIndex (5,7,8),true,(107501/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(24477/200000)⟩, ⟨areaIndex (4,5,7),true,(141123/1000000)⟩, ⟨areaIndex (2,5,7),true,(122573/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(75039/500000)⟩, ⟨areaIndex (1,5,9),true,(12553/62500)⟩, ⟨areaIndex (0,2,5),true,(116627/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(184233/1000000)⟩, ⟨areaIndex (2,3,8),true,(88461/500000)⟩, ⟨areaIndex (1,3,9),true,(36379/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[17, 163, 3, 175, 183, 167, 145],⟨areaIndex (2,4,8),true,(1651/15625)⟩⟩, .regular ⟨.polynomial 27,[171, 8, 187, 17, 30, 162, 21],⟨areaIndex (1,3,7),true,(37119/200000)⟩⟩,
   .regular ⟨.polynomial 54,[213, 33, 196, 201, 207, 188, 54],⟨areaIndex (0,1,9),true,(23943/200000)⟩⟩, .regular ⟨.polynomial 51,[104, 146, 6, 173, 186, 5, 19],⟨areaIndex (2,7,8),false,(238383/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 167, 197, 30, 17, 13, 43],⟨areaIndex (1,8,9),true,(211697/1000000)⟩⟩, .regular ⟨.polynomial 56,[35, 207, 3],⟨areaIndex (0,1,3),true,(102753/250000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 5, 181],⟨areaIndex (2,3,4),true,(187793/500000)⟩⟩, .regular ⟨.polynomial 33,[189, 12, 11],⟨areaIndex (2,4,5),true,(44587/125000)⟩⟩,
   .regular ⟨.polynomial 35,[183, 17, 171],⟨areaIndex (3,4,9),true,(370233/1000000)⟩⟩, .regular ⟨.polynomial 53,[181, 179, 11],⟨areaIndex (3,5,7),true,(293501/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 155, 171],⟨areaIndex (3,7,9),false,(213803/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 172, 42],⟨areaIndex (5,8,9),true,(326173/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(326173/1000000)⟩, ⟨areaIndex (3,7,9),false,(213803/500000)⟩, ⟨areaIndex (3,5,7),true,(293501/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(370233/1000000)⟩, ⟨areaIndex (2,4,5),true,(44587/125000)⟩, ⟨areaIndex (2,3,4),true,(187793/500000)⟩,
   ⟨areaIndex (0,1,3),true,(102753/250000)⟩, ⟨areaIndex (1,8,9),true,(211697/1000000)⟩, ⟨areaIndex (2,7,8),false,(238383/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(23943/200000)⟩, ⟨areaIndex (1,3,7),true,(37119/200000)⟩, ⟨areaIndex (2,4,8),true,(1651/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[13],⟨areaIndex (1,2,5),true,(147691/1000000)⟩⟩, .regular ⟨.polynomial 41,[6],⟨areaIndex (2,4,5),false,(312207/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (2,3,4),false,(80413/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[167, 190, 203, 44, 225, 29, 215],⟨areaIndex (0,5,8),true,(175517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[167, 6, 22, 14, 167],⟨areaIndex (1,5,7),false,(20443/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[168, 7, 23, 15, 211, 200, 20],⟨areaIndex (2,7,9),true,(98507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[45, 20, 204, 24, 19, 35, 28],⟨areaIndex (2,3,7),true,(225759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[46, 21, 205, 25, 30, 35, 28],⟨areaIndex (3,7,9),true,(12603/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[6, 24, 25, 202, 46, 183, 8],⟨areaIndex (7,8,9),true,(128923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[167, 184, 30, 196, 2, 203, 3],⟨areaIndex (2,7,8),true,(13941/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[45, 24, 192, 194, 173, 5],⟨areaIndex (1,5,8),false,(3543/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[46, 25, 193, 195, 206, 26, 5],⟨areaIndex (2,8,9),true,(49843/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(49843/500000)⟩, ⟨areaIndex (1,5,8),false,(3543/5000)⟩, ⟨areaIndex (2,7,8),true,(13941/125000)⟩,
   ⟨areaIndex (7,8,9),true,(128923/1000000)⟩, ⟨areaIndex (3,7,9),true,(12603/50000)⟩, ⟨areaIndex (2,3,7),true,(225759/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(98507/1000000)⟩, ⟨areaIndex (1,5,7),false,(20443/40000)⟩, ⟨areaIndex (0,5,8),true,(175517/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(80413/125000)⟩, ⟨areaIndex (2,4,5),false,(312207/500000)⟩, ⟨areaIndex (1,2,5),true,(147691/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[47, 26, 194, 196, 40, 4],⟨areaIndex (3,8,9),true,(11709/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[170, 186, 5, 15, 19, 235, 22],⟨areaIndex (0,1,7),true,(138959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[171, 187, 6, 16, 43, 29],⟨areaIndex (2,5,7),true,(125181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[172, 188, 7, 17, 172],⟨areaIndex (3,5,7),false,(469047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[173, 189, 8, 18, 19, 172],⟨areaIndex (4,7,9),false,(42653/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[174, 17, 4, 201, 174],⟨areaIndex (5,8,9),false,(533763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[174, 191, 30, 34, 43, 17, 224],⟨areaIndex (1,2,7),true,(32647/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 10, 192, 33, 39, 46, 236],⟨areaIndex (0,2,7),true,(141281/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 202],⟨areaIndex (2,3,5),true,(355689/500000)⟩⟩, .regular ⟨.polynomial 0,[203, 12],⟨areaIndex (3,5,9),true,(728773/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 233, 12],⟨areaIndex (0,2,8),true,(345809/1000000)⟩⟩, .regular ⟨.polynomial 45,[236, 19, 207],⟨areaIndex (0,3,5),true,(361517/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(361517/1000000)⟩, ⟨areaIndex (0,2,8),true,(345809/1000000)⟩, ⟨areaIndex (3,5,9),true,(728773/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(355689/500000)⟩, ⟨areaIndex (0,2,7),true,(141281/1000000)⟩, ⟨areaIndex (1,2,7),true,(32647/250000)⟩,
   ⟨areaIndex (5,8,9),false,(533763/1000000)⟩, ⟨areaIndex (4,7,9),false,(42653/125000)⟩, ⟨areaIndex (3,5,7),false,(469047/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(125181/1000000)⟩, ⟨areaIndex (0,1,7),true,(138959/1000000)⟩, ⟨areaIndex (3,8,9),true,(11709/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[5, 225, 218],⟨areaIndex (1,2,4),true,(79147/250000)⟩⟩, .regular ⟨.polynomial 48,[219, 10, 41],⟨areaIndex (2,4,5),true,(44913/125000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 4, 230, 221, 139],⟨areaIndex (1,3,9),true,(189829/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 209, 20, 211, 11],⟨areaIndex (2,3,8),true,(18581/100000)⟩⟩,
   .regular ⟨.polynomial 12,[212, 20, 6, 210, 12],⟨areaIndex (3,8,9),true,(97237/500000)⟩⟩, .regular ⟨.polynomial 49,[251, 8, 5, 28, 192],⟨areaIndex (0,2,5),true,(120737/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 8, 234, 45, 143],⟨areaIndex (1,5,9),true,(212313/1000000)⟩⟩, .regular ⟨.polynomial 15,[235, 204, 0, 33, 188],⟨areaIndex (1,5,7),true,(77911/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 205, 47, 34, 189],⟨areaIndex (2,5,7),true,(62693/500000)⟩⟩, .regular ⟨.polynomial 17,[221, 206, 35, 45, 34],⟨areaIndex (4,5,7),true,(18439/125000)⟩⟩,
   .regular ⟨.polynomial 57,[232, 5, 41, 216, 189],⟨areaIndex (1,3,8),true,(176301/1000000)⟩⟩, .regular ⟨.polynomial 19,[241, 13, 4, 230, 197],⟨areaIndex (2,5,9),true,(12433/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(12433/100000)⟩, ⟨areaIndex (1,3,8),true,(176301/1000000)⟩, ⟨areaIndex (4,5,7),true,(18439/125000)⟩,
   ⟨areaIndex (2,5,7),true,(62693/500000)⟩, ⟨areaIndex (1,5,7),true,(77911/500000)⟩, ⟨areaIndex (1,5,9),true,(212313/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(120737/1000000)⟩, ⟨areaIndex (3,8,9),true,(97237/500000)⟩, ⟨areaIndex (2,3,8),true,(18581/100000)⟩,
   ⟨areaIndex (1,3,9),true,(189829/1000000)⟩, ⟨areaIndex (2,4,5),true,(44913/125000)⟩, ⟨areaIndex (1,2,4),true,(79147/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 50,[38, 47, 218, 10, 220, 230, 33],⟨areaIndex (5,7,8),true,(28399/250000)⟩⟩, .regular ⟨.polynomial 23,[232, 238, 10, 231, 243, 225, 20],⟨areaIndex (1,2,3),true,(49/320)⟩⟩,
   .regular ⟨.polynomial 24,[16, 232, 2, 226, 233, 4, 151],⟨areaIndex (4,7,9),true,(25619/200000)⟩⟩, .regular ⟨.polynomial 25,[18, 214, 3, 226, 234, 218, 196],⟨areaIndex (2,4,8),true,(106091/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[222, 9, 238, 18, 5, 213, 22],⟨areaIndex (1,3,7),true,(194687/1000000)⟩⟩, .regular ⟨.polynomial 54,[264, 32, 247, 252, 258, 239, 49],⟨areaIndex (0,1,9),true,(6143/50000)⟩⟩,
   .regular ⟨.polynomial 51,[155, 197, 6, 224, 237, 5, 20],⟨areaIndex (2,7,8),false,(118147/500000)⟩⟩, .regular ⟨.polynomial 55,[5, 218, 248, 31, 18, 14, 40],⟨areaIndex (1,8,9),true,(28173/125000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 258, 3],⟨areaIndex (0,1,3),true,(213323/500000)⟩⟩, .regular ⟨.polynomial 32,[17, 5, 232],⟨areaIndex (2,3,4),true,(384901/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[240, 13, 12],⟨areaIndex (2,4,5),true,(182949/500000)⟩⟩, .regular ⟨.polynomial 35,[234, 18, 222],⟨areaIndex (3,4,9),true,(190237/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(190237/500000)⟩, ⟨areaIndex (2,4,5),true,(182949/500000)⟩, ⟨areaIndex (2,3,4),true,(384901/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(213323/500000)⟩, ⟨areaIndex (1,8,9),true,(28173/125000)⟩, ⟨areaIndex (2,7,8),false,(118147/500000)⟩,
   ⟨areaIndex (0,1,9),true,(6143/50000)⟩, ⟨areaIndex (1,3,7),true,(194687/1000000)⟩, ⟨areaIndex (2,4,8),true,(106091/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(25619/200000)⟩, ⟨areaIndex (1,2,3),true,(49/320)⟩, ⟨areaIndex (5,7,8),true,(28399/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[232, 230, 11],⟨areaIndex (3,5,7),true,(74899/250000)⟩⟩, .regular ⟨.polynomial 36,[0, 206, 222],⟨areaIndex (3,7,9),false,(421511/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 223, 41],⟨areaIndex (5,8,9),true,(335519/1000000)⟩⟩, .regular ⟨.polynomial 39,[13],⟨areaIndex (1,2,5),true,(49/320)⟩⟩,
   .regular ⟨.polynomial 40,[31],⟨areaIndex (3,4,5),false,(144311/500000)⟩⟩, .regular ⟨.polynomial 41,[7],⟨areaIndex (2,4,5),false,(615099/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7],⟨areaIndex (2,3,4),false,(317051/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[219, 242, 255, 20, 277, 31, 267],⟨areaIndex (0,5,8),true,(17677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[219, 7, 24, 15, 219],⟨areaIndex (1,5,7),false,(30993/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[220, 8, 25, 16, 263, 252, 21],⟨areaIndex (2,7,9),true,(2479/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[47, 21, 256, 26, 20, 37, 30],⟨areaIndex (2,3,7),true,(11679/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[48, 22, 257, 27, 32, 37, 30],⟨areaIndex (3,7,9),true,(261583/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(261583/1000000)⟩, ⟨areaIndex (2,3,7),true,(11679/50000)⟩, ⟨areaIndex (2,7,9),true,(2479/25000)⟩,
   ⟨areaIndex (1,5,7),false,(30993/62500)⟩, ⟨areaIndex (0,5,8),true,(17677/100000)⟩, ⟨areaIndex (2,3,4),false,(317051/500000)⟩,
   ⟨areaIndex (2,4,5),false,(615099/1000000)⟩, ⟨areaIndex (3,4,5),false,(144311/500000)⟩, ⟨areaIndex (1,2,5),true,(49/320)⟩,
   ⟨areaIndex (5,8,9),true,(335519/1000000)⟩, ⟨areaIndex (3,7,9),false,(421511/1000000)⟩, ⟨areaIndex (3,5,7),true,(74899/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 26, 27, 254, 6],⟨areaIndex (4,5,7),false,(396713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[7, 27, 28, 255, 49, 236, 10],⟨areaIndex (7,8,9),true,(131271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[220, 237, 33, 249, 3, 256, 4],⟨areaIndex (2,7,8),true,(14083/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[47, 26, 245, 247, 226, 6],⟨areaIndex (1,5,8),false,(347921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[48, 27, 246, 248, 259, 28, 6],⟨areaIndex (2,8,9),true,(100433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[49, 28, 247, 249, 43, 5],⟨areaIndex (3,8,9),true,(98181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[50, 29, 248, 250, 13, 5],⟨areaIndex (4,5,8),false,(291877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[224, 240, 7, 18, 22, 289, 25],⟨areaIndex (0,1,7),true,(71051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[225, 241, 8, 19, 181, 263],⟨areaIndex (2,3,7),false,(435383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[226, 242, 9, 20, 48, 33],⟨areaIndex (2,5,7),true,(63509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[227, 243, 10, 21, 227],⟨areaIndex (3,5,7),false,(114881/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[228, 244, 11, 22, 23, 227],⟨areaIndex (4,7,9),false,(83647/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(83647/250000)⟩, ⟨areaIndex (3,5,7),false,(114881/250000)⟩, ⟨areaIndex (2,5,7),true,(63509/500000)⟩,
   ⟨areaIndex (2,3,7),false,(435383/1000000)⟩, ⟨areaIndex (0,1,7),true,(71051/500000)⟩, ⟨areaIndex (4,5,8),false,(291877/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(98181/500000)⟩, ⟨areaIndex (2,8,9),true,(100433/1000000)⟩, ⟨areaIndex (1,5,8),false,(347921/500000)⟩,
   ⟨areaIndex (2,7,8),true,(14083/125000)⟩, ⟨areaIndex (7,8,9),true,(131271/1000000)⟩, ⟨areaIndex (4,5,7),false,(396713/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[229, 21, 6, 256, 229],⟨areaIndex (5,8,9),false,(104949/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[229, 246, 34, 39, 48, 21, 279],⟨areaIndex (1,2,7),true,(5281/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 12, 247, 37, 44, 51, 291],⟨areaIndex (0,2,7),true,(144743/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 257],⟨areaIndex (2,3,5),true,(356257/500000)⟩⟩,
   .regular ⟨.polynomial 0,[258, 14],⟨areaIndex (3,5,9),true,(731121/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 288, 14],⟨areaIndex (0,2,8),true,(350407/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[291, 22, 262],⟨areaIndex (0,3,5),true,(36277/100000)⟩⟩, .regular ⟨.polynomial 46,[5, 280, 273],⟨areaIndex (1,2,4),true,(12721/40000)⟩⟩,
   .regular ⟨.polynomial 48,[274, 10, 46],⟨areaIndex (2,4,5),true,(36753/100000)⟩⟩, .regular ⟨.polynomial 58,[268, 15, 256],⟨areaIndex (3,4,9),true,(191181/500000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 5, 286, 277, 195],⟨areaIndex (1,3,9),true,(194591/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 265, 24, 267, 12],⟨areaIndex (2,3,8),true,(191473/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(191473/1000000)⟩, ⟨areaIndex (1,3,9),true,(194591/1000000)⟩, ⟨areaIndex (3,4,9),true,(191181/500000)⟩,
   ⟨areaIndex (2,4,5),true,(36753/100000)⟩, ⟨areaIndex (1,2,4),true,(12721/40000)⟩, ⟨areaIndex (0,3,5),true,(36277/100000)⟩,
   ⟨areaIndex (0,2,8),true,(350407/1000000)⟩, ⟨areaIndex (3,5,9),true,(731121/1000000)⟩, ⟨areaIndex (2,3,5),true,(356257/500000)⟩,
   ⟨areaIndex (0,2,7),true,(144743/1000000)⟩, ⟨areaIndex (1,2,7),true,(5281/40000)⟩, ⟨areaIndex (5,8,9),false,(104949/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[268, 24, 7, 266, 13],⟨areaIndex (3,8,9),true,(100453/500000)⟩⟩, .regular ⟨.polynomial 49,[307, 9, 6, 33, 248],⟨areaIndex (0,2,5),true,(61511/500000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 9, 290, 50, 199],⟨areaIndex (1,5,9),true,(54641/250000)⟩⟩, .regular ⟨.polynomial 15,[291, 260, 0, 38, 244],⟨areaIndex (1,5,7),true,(4991/31250)⟩⟩,
   .regular ⟨.polynomial 16,[12, 261, 52, 39, 245],⟨areaIndex (2,5,7),true,(31787/250000)⟩⟩, .regular ⟨.polynomial 17,[277, 262, 40, 50, 39],⟨areaIndex (4,5,7),true,(76301/500000)⟩⟩,
   .regular ⟨.polynomial 57,[288, 5, 46, 272, 245],⟨areaIndex (1,3,8),true,(92517/500000)⟩⟩, .regular ⟨.polynomial 19,[297, 14, 4, 286, 253],⟨areaIndex (2,5,9),true,(62733/500000)⟩⟩,
   .regular ⟨.polynomial 59,[287, 53, 34, 10, 42],⟨areaIndex (2,4,9),true,(29553/250000)⟩⟩, .regular ⟨.polynomial 50,[44, 53, 275, 12, 277, 287, 38],⟨areaIndex (5,7,8),true,(29417/250000)⟩⟩,
   .regular ⟨.polynomial 60,[269, 18, 29, 283, 1, 278, 251],⟨areaIndex (2,4,8),true,(106371/1000000)⟩⟩, .regular ⟨.polynomial 23,[290, 296, 12, 289, 301, 283, 23],⟨areaIndex (1,2,3),true,(78743/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(78743/500000)⟩, ⟨areaIndex (2,4,8),true,(106371/1000000)⟩, ⟨areaIndex (5,7,8),true,(29417/250000)⟩,
   ⟨areaIndex (2,4,9),true,(29553/250000)⟩, ⟨areaIndex (2,5,9),true,(62733/500000)⟩, ⟨areaIndex (1,3,8),true,(92517/500000)⟩,
   ⟨areaIndex (4,5,7),true,(76301/500000)⟩, ⟨areaIndex (2,5,7),true,(31787/250000)⟩, ⟨areaIndex (1,5,7),true,(4991/31250)⟩,
   ⟨areaIndex (1,5,9),true,(54641/250000)⟩, ⟨areaIndex (0,2,5),true,(61511/500000)⟩, ⟨areaIndex (3,8,9),true,(100453/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 24,[19, 290, 4, 284, 291, 6, 209],⟨areaIndex (4,7,9),true,(129207/1000000)⟩⟩, .regular ⟨.polynomial 27,[279, 10, 295, 20, 6, 270, 24],⟨areaIndex (1,3,7),true,(40221/200000)⟩⟩,
   .regular ⟨.polynomial 54,[321, 36, 304, 309, 315, 296, 55],⟨areaIndex (0,1,9),true,(12487/100000)⟩⟩, .regular ⟨.polynomial 55,[3, 274, 304, 34, 19, 14, 44],⟨areaIndex (1,8,9),true,(233779/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[32, 314, 2],⟨areaIndex (0,1,3),true,(436207/1000000)⟩⟩, .regular ⟨.polynomial 31,[37, 299, 7],⟨areaIndex (1,5,7),false,(242587/500000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 7, 289],⟨areaIndex (2,3,4),true,(97711/250000)⟩⟩, .regular ⟨.polynomial 33,[297, 14, 13],⟨areaIndex (2,4,5),true,(1491/4000)⟩⟩,
   .regular ⟨.polynomial 35,[291, 19, 279],⟨areaIndex (3,4,9),true,(193453/500000)⟩⟩, .regular ⟨.polynomial 53,[289, 287, 11],⟨areaIndex (3,5,7),true,(75917/250000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 263, 279],⟨areaIndex (3,7,9),false,(417439/1000000)⟩⟩, .regular ⟨.polynomial 61,[291, 264, 22],⟨areaIndex (5,8,9),false,(520201/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(520201/1000000)⟩, ⟨areaIndex (3,7,9),false,(417439/1000000)⟩, ⟨areaIndex (3,5,7),true,(75917/250000)⟩,
   ⟨areaIndex (3,4,9),true,(193453/500000)⟩, ⟨areaIndex (2,4,5),true,(1491/4000)⟩, ⟨areaIndex (2,3,4),true,(97711/250000)⟩,
   ⟨areaIndex (1,5,7),false,(242587/500000)⟩, ⟨areaIndex (0,1,3),true,(436207/1000000)⟩, ⟨areaIndex (1,8,9),true,(233779/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(12487/100000)⟩, ⟨areaIndex (1,3,7),true,(40221/200000)⟩, ⟨areaIndex (4,7,9),true,(129207/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 62,[41, 283, 0],⟨areaIndex (4,5,9),false,(359539/500000)⟩⟩, .regular ⟨.polynomial 38,[15, 282, 47],⟨areaIndex (5,8,9),true,(341939/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14],⟨areaIndex (1,2,5),true,(78743/500000)⟩⟩, .regular ⟨.polynomial 40,[35],⟨areaIndex (3,4,5),false,(143743/500000)⟩⟩,
   .regular ⟨.polynomial 41,[9],⟨areaIndex (2,4,5),false,(152289/250000)⟩⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (2,3,4),false,(2509/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[278, 301, 314, 23, 336, 35, 326],⟨areaIndex (0,5,8),true,(177161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[278, 9, 27, 17, 321, 310, 23],⟨areaIndex (2,7,9),true,(99593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[52, 22, 314, 28, 20, 40, 32],⟨areaIndex (2,3,7),true,(119733/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[53, 23, 315, 29, 34, 40, 32],⟨areaIndex (3,7,9),true,(66937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 28, 29, 312, 5],⟨areaIndex (4,5,7),false,(24313/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[6, 29, 30, 313, 54, 294, 9],⟨areaIndex (7,8,9),true,(132867/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(132867/1000000)⟩, ⟨areaIndex (4,5,7),false,(24313/62500)⟩, ⟨areaIndex (3,7,9),true,(66937/250000)⟩,
   ⟨areaIndex (2,3,7),true,(119733/500000)⟩, ⟨areaIndex (2,7,9),true,(99593/1000000)⟩, ⟨areaIndex (0,5,8),true,(177161/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(2509/4000)⟩, ⟨areaIndex (2,4,5),false,(152289/250000)⟩, ⟨areaIndex (3,4,5),false,(143743/500000)⟩,
   ⟨areaIndex (1,2,5),true,(78743/500000)⟩, ⟨areaIndex (5,8,9),true,(341939/1000000)⟩, ⟨areaIndex (4,5,9),false,(359539/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[278, 295, 35, 307, 3, 314, 4],⟨areaIndex (2,7,8),true,(11351/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[50, 27, 303, 305, 284, 19],⟨areaIndex (1,5,8),false,(343787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, false⟩,[51, 28, 304, 306, 53, 33],⟨areaIndex (2,7,8),false,(116711/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[52, 29, 305, 307, 318, 31, 7],⟨areaIndex (2,8,9),true,(12613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[53, 30, 306, 308, 47, 6],⟨areaIndex (3,8,9),true,(101077/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[54, 31, 307, 309, 13, 6],⟨areaIndex (4,5,8),false,(71071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[283, 299, 8, 20, 25, 348, 27],⟨areaIndex (0,1,7),true,(72047/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[284, 300, 9, 21, 240, 322],⟨areaIndex (2,3,7),false,(430381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[285, 301, 10, 22, 52, 36],⟨areaIndex (2,5,7),true,(64097/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[286, 302, 11, 23, 286],⟨areaIndex (3,5,7),false,(453359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[287, 303, 12, 24, 25, 21],⟨areaIndex (4,7,9),false,(162257/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[288, 21, 6, 315, 288],⟨areaIndex (5,8,9),false,(518953/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(518953/1000000)⟩, ⟨areaIndex (4,7,9),false,(162257/500000)⟩, ⟨areaIndex (3,5,7),false,(453359/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(64097/500000)⟩, ⟨areaIndex (2,3,7),false,(430381/1000000)⟩, ⟨areaIndex (0,1,7),true,(72047/500000)⟩,
   ⟨areaIndex (4,5,8),false,(71071/250000)⟩, ⟨areaIndex (3,8,9),true,(101077/500000)⟩, ⟨areaIndex (2,8,9),true,(12613/125000)⟩,
   ⟨areaIndex (2,7,8),false,(116711/500000)⟩, ⟨areaIndex (1,5,8),false,(343787/500000)⟩, ⟨areaIndex (2,7,8),true,(11351/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[23, 305, 35, 42, 52, 21, 338],⟨areaIndex (1,2,7),true,(13369/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 13, 306, 39, 47, 55, 350],⟨areaIndex (0,2,7),true,(29363/200000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 316],⟨areaIndex (2,3,5),true,(8917/12500)⟩⟩, .regular ⟨.polynomial 0,[317, 15],⟨areaIndex (3,5,9),true,(732717/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 347, 15],⟨areaIndex (0,2,8),true,(14133/40000)⟩⟩, .regular ⟨.polynomial 45,[350, 22, 321],⟨areaIndex (0,3,5),true,(363161/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 339, 332],⟨areaIndex (1,2,4),true,(31969/100000)⟩⟩, .regular ⟨.polynomial 48,[333, 10, 49],⟨areaIndex (2,4,5),true,(93449/250000)⟩⟩,
   .regular ⟨.polynomial 58,[327, 15, 315],⟨areaIndex (3,4,9),true,(194077/500000)⟩⟩, .regular ⟨.polynomial 63,[45, 0, 346, 336, 27],⟨areaIndex (1,3,9),true,(6261/31250)⟩⟩,
   .regular ⟨.polynomial 10,[7, 324, 25, 326, 12],⟨areaIndex (2,3,8),true,(97729/500000)⟩⟩, .regular ⟨.polynomial 12,[327, 25, 7, 325, 13],⟨areaIndex (3,8,9),true,(20523/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(20523/100000)⟩, ⟨areaIndex (2,3,8),true,(97729/500000)⟩, ⟨areaIndex (1,3,9),true,(6261/31250)⟩,
   ⟨areaIndex (3,4,9),true,(194077/500000)⟩, ⟨areaIndex (2,4,5),true,(93449/250000)⟩, ⟨areaIndex (1,2,4),true,(31969/100000)⟩,
   ⟨areaIndex (0,3,5),true,(363161/1000000)⟩, ⟨areaIndex (0,2,8),true,(14133/40000)⟩, ⟨areaIndex (3,5,9),true,(732717/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(8917/12500)⟩, ⟨areaIndex (0,2,7),true,(29363/200000)⟩, ⟨areaIndex (1,2,7),true,(13369/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[366, 9, 6, 33, 307],⟨areaIndex (0,2,5),true,(124761/1000000)⟩⟩, .regular ⟨.polynomial 14,[34, 9, 349, 53, 258],⟨areaIndex (1,5,9),true,(111613/500000)⟩⟩,
   .regular ⟨.polynomial 15,[350, 319, 0, 40, 303],⟨areaIndex (1,5,7),true,(10159/62500)⟩⟩, .regular ⟨.polynomial 16,[12, 320, 55, 41, 304],⟨areaIndex (2,5,7),true,(12829/100000)⟩⟩,
   .regular ⟨.polynomial 17,[336, 321, 42, 51, 41],⟨areaIndex (4,5,7),true,(156149/1000000)⟩⟩, .regular ⟨.polynomial 57,[347, 5, 49, 331, 304],⟨areaIndex (1,3,8),true,(38111/200000)⟩⟩,
   .regular ⟨.polynomial 19,[356, 14, 4, 345, 312],⟨areaIndex (2,5,9),true,(31573/250000)⟩⟩, .regular ⟨.polynomial 59,[346, 54, 35, 10, 44],⟨areaIndex (2,4,9),true,(121391/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[46, 57, 334, 12, 336, 346, 38],⟨areaIndex (5,7,8),true,(120707/1000000)⟩⟩, .regular ⟨.polynomial 60,[328, 18, 29, 342, 1, 337, 310],⟨areaIndex (2,4,8),true,(21377/200000)⟩⟩,
   .regular ⟨.polynomial 23,[349, 355, 12, 348, 360, 342, 23],⟨areaIndex (1,2,3),true,(82013/500000)⟩⟩, .regular ⟨.polynomial 24,[19, 349, 4, 343, 350, 6, 268],⟨areaIndex (4,7,9),true,(32497/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(32497/250000)⟩, ⟨areaIndex (1,2,3),true,(82013/500000)⟩, ⟨areaIndex (2,4,8),true,(21377/200000)⟩,
   ⟨areaIndex (5,7,8),true,(120707/1000000)⟩, ⟨areaIndex (2,4,9),true,(121391/1000000)⟩, ⟨areaIndex (2,5,9),true,(31573/250000)⟩,
   ⟨areaIndex (1,3,8),true,(38111/200000)⟩, ⟨areaIndex (4,5,7),true,(156149/1000000)⟩, ⟨areaIndex (2,5,7),true,(12829/100000)⟩,
   ⟨areaIndex (1,5,7),true,(10159/62500)⟩, ⟨areaIndex (1,5,9),true,(111613/500000)⟩, ⟨areaIndex (0,2,5),true,(124761/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 27,[338, 10, 354, 20, 6, 329, 24],⟨areaIndex (1,3,7),true,(10273/50000)⟩⟩, .regular ⟨.polynomial 54,[380, 37, 363, 368, 374, 355, 34],⟨areaIndex (0,1,9),true,(63521/500000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 333, 363, 34, 19, 14, 44],⟨areaIndex (1,8,9),true,(3007/12500)⟩⟩, .regular ⟨.polynomial 56,[32, 373, 2],⟨areaIndex (0,1,3),true,(221277/500000)⟩⟩,
   .regular ⟨.polynomial 31,[38, 358, 7],⟨areaIndex (1,5,7),false,(473867/1000000)⟩⟩, .regular ⟨.polynomial 32,[18, 7, 348],⟨areaIndex (2,3,4),true,(395343/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[356, 14, 13],⟨areaIndex (2,4,5),true,(377439/1000000)⟩⟩, .regular ⟨.polynomial 35,[350, 19, 338],⟨areaIndex (3,4,9),true,(39123/100000)⟩⟩,
   .regular ⟨.polynomial 53,[348, 346, 11],⟨areaIndex (3,5,7),true,(306707/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 322, 338],⟨areaIndex (3,7,9),false,(259/625)⟩⟩,
   .regular ⟨.polynomial 61,[350, 323, 22],⟨areaIndex (5,8,9),false,(515877/1000000)⟩⟩, .regular ⟨.polynomial 62,[41, 342, 0],⟨areaIndex (4,5,9),false,(707161/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(707161/1000000)⟩, ⟨areaIndex (5,8,9),false,(515877/1000000)⟩, ⟨areaIndex (3,7,9),false,(259/625)⟩,
   ⟨areaIndex (3,5,7),true,(306707/1000000)⟩, ⟨areaIndex (3,4,9),true,(39123/100000)⟩, ⟨areaIndex (2,4,5),true,(377439/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(395343/1000000)⟩, ⟨areaIndex (1,5,7),false,(473867/1000000)⟩, ⟨areaIndex (0,1,3),true,(221277/500000)⟩,
   ⟨areaIndex (1,8,9),true,(3007/12500)⟩, ⟨areaIndex (0,1,9),true,(63521/500000)⟩, ⟨areaIndex (1,3,7),true,(10273/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 38,[15, 341, 48],⟨areaIndex (5,8,9),true,(173287/500000)⟩⟩, .regular ⟨.polynomial 39,[14],⟨areaIndex (1,2,5),true,(82013/500000)⟩⟩,
   .regular ⟨.polynomial 40,[35],⟨areaIndex (3,4,5),false,(3583/12500)⟩⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (2,4,5),false,(604657/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9],⟨areaIndex (2,3,4),false,(622561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[337, 360, 373, 23, 395, 35, 385],⟨areaIndex (0,5,8),true,(177283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[337, 9, 27, 17, 380, 369, 23],⟨areaIndex (2,7,9),true,(24977/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[53, 22, 373, 28, 20, 40, 32],⟨areaIndex (2,3,7),true,(122879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[54, 23, 374, 29, 34, 40, 32],⟨areaIndex (3,7,9),true,(273511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 28, 29, 371, 5],⟨areaIndex (4,5,7),false,(383367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[6, 29, 30, 372, 54, 353, 9],⟨areaIndex (7,8,9),true,(67021/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[337, 354, 35, 366, 3, 373, 4],⟨areaIndex (2,7,8),true,(28599/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(28599/250000)⟩, ⟨areaIndex (7,8,9),true,(67021/500000)⟩, ⟨areaIndex (4,5,7),false,(383367/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(273511/1000000)⟩, ⟨areaIndex (2,3,7),true,(122879/500000)⟩, ⟨areaIndex (2,7,9),true,(24977/250000)⟩,
   ⟨areaIndex (0,5,8),true,(177283/1000000)⟩, ⟨areaIndex (2,3,4),false,(622561/1000000)⟩, ⟨areaIndex (2,4,5),false,(604657/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(3583/12500)⟩, ⟨areaIndex (1,2,5),true,(82013/500000)⟩, ⟨areaIndex (5,8,9),true,(173287/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[50, 27, 362, 364, 343, 19],⟨areaIndex (1,5,8),false,(34057/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, false⟩,[51, 28, 363, 365, 53, 33],⟨areaIndex (2,7,8),false,(56873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[52, 29, 364, 366, 377, 31, 7],⟨areaIndex (2,8,9),true,(50623/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[53, 30, 365, 367, 47, 6],⟨areaIndex (3,8,9),true,(206413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[54, 31, 366, 368, 13, 6],⟨areaIndex (4,5,8),false,(69743/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[342, 358, 8, 20, 25, 407, 27],⟨areaIndex (0,1,7),true,(36439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[343, 359, 9, 21, 299, 381],⟨areaIndex (2,3,7),false,(53331/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[344, 360, 10, 22, 52, 36],⟨areaIndex (2,5,7),true,(12907/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[345, 361, 11, 23, 345],⟨areaIndex (3,5,7),false,(111899/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[346, 362, 12, 24, 25, 21],⟨areaIndex (4,7,9),false,(31527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[347, 21, 6, 374, 347],⟨areaIndex (5,8,9),false,(257347/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[23, 364, 35, 42, 52, 21, 397],⟨areaIndex (1,2,7),true,(33967/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(33967/250000)⟩, ⟨areaIndex (5,8,9),false,(257347/500000)⟩, ⟨areaIndex (4,7,9),false,(31527/100000)⟩,
   ⟨areaIndex (3,5,7),false,(111899/250000)⟩, ⟨areaIndex (2,5,7),true,(12907/100000)⟩, ⟨areaIndex (2,3,7),false,(53331/125000)⟩,
   ⟨areaIndex (0,1,7),true,(36439/250000)⟩, ⟨areaIndex (4,5,8),false,(69743/250000)⟩, ⟨areaIndex (3,8,9),true,(206413/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(50623/500000)⟩, ⟨areaIndex (2,7,8),false,(56873/250000)⟩, ⟨areaIndex (1,5,8),false,(34057/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 13, 365, 39, 47, 55, 409],⟨areaIndex (0,2,7),true,(148309/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 375],⟨areaIndex (2,3,5),true,(357123/500000)⟩⟩,
   .regular ⟨.polynomial 0,[376, 15],⟨areaIndex (3,5,9),true,(183473/250000)⟩⟩, .regular ⟨.polynomial 64,[2, 409, 19],⟨areaIndex (0,2,3),true,(487067/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 407, 16],⟨areaIndex (0,2,8),true,(71141/200000)⟩⟩, .regular ⟨.polynomial 45,[410, 23, 381],⟨areaIndex (0,3,5),true,(363283/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 399, 392],⟨areaIndex (1,2,4),true,(80467/250000)⟩⟩, .regular ⟨.polynomial 48,[393, 11, 50],⟨areaIndex (2,4,5),true,(378219/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[387, 16, 375],⟨areaIndex (3,4,9),true,(392413/1000000)⟩⟩, .regular ⟨.polynomial 63,[46, 0, 406, 396, 28],⟨areaIndex (1,3,9),true,(10353/50000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 384, 26, 386, 13],⟨areaIndex (2,3,8),true,(99733/500000)⟩⟩, .regular ⟨.polynomial 12,[387, 26, 8, 385, 14],⟨areaIndex (3,8,9),true,(104657/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(104657/500000)⟩, ⟨areaIndex (2,3,8),true,(99733/500000)⟩, ⟨areaIndex (1,3,9),true,(10353/50000)⟩,
   ⟨areaIndex (3,4,9),true,(392413/1000000)⟩, ⟨areaIndex (2,4,5),true,(378219/1000000)⟩, ⟨areaIndex (1,2,4),true,(80467/250000)⟩,
   ⟨areaIndex (0,3,5),true,(363283/1000000)⟩, ⟨areaIndex (0,2,8),true,(71141/200000)⟩, ⟨areaIndex (0,2,3),true,(487067/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(183473/250000)⟩, ⟨areaIndex (2,3,5),true,(357123/500000)⟩, ⟨areaIndex (0,2,7),true,(148309/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[426, 10, 6, 34, 367],⟨areaIndex (0,2,5),true,(127263/1000000)⟩⟩, .regular ⟨.polynomial 14,[35, 10, 409, 54, 318],⟨areaIndex (1,5,9),true,(229353/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[410, 379, 0, 41, 363],⟨areaIndex (1,5,7),true,(82843/500000)⟩⟩, .regular ⟨.polynomial 16,[13, 380, 56, 42, 364],⟨areaIndex (2,5,7),true,(129171/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[396, 381, 43, 52, 42],⟨areaIndex (4,5,7),true,(7941/50000)⟩⟩, .regular ⟨.polynomial 57,[407, 5, 50, 391, 364],⟨areaIndex (1,3,8),true,(195271/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[416, 15, 4, 405, 372],⟨areaIndex (2,5,9),true,(127257/1000000)⟩⟩, .regular ⟨.polynomial 59,[406, 55, 36, 10, 45],⟨areaIndex (2,4,9),true,(123779/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[47, 58, 394, 12, 396, 406, 39],⟨areaIndex (5,7,8),true,(123049/1000000)⟩⟩, .regular ⟨.polynomial 60,[388, 19, 30, 402, 1, 397, 370],⟨areaIndex (2,4,8),true,(53649/500000)⟩⟩,
   .regular ⟨.polynomial 65,[44, 37, 3, 57, 420, 49, 27],⟨areaIndex (1,5,9),true,(23329/100000)⟩⟩, .regular ⟨.polynomial 23,[410, 416, 13, 409, 421, 403, 25],⟨areaIndex (1,2,3),true,(85407/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(85407/500000)⟩, ⟨areaIndex (1,5,9),true,(23329/100000)⟩, ⟨areaIndex (2,4,8),true,(53649/500000)⟩,
   ⟨areaIndex (5,7,8),true,(123049/1000000)⟩, ⟨areaIndex (2,4,9),true,(123779/1000000)⟩, ⟨areaIndex (2,5,9),true,(127257/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(195271/1000000)⟩, ⟨areaIndex (4,5,7),true,(7941/50000)⟩, ⟨areaIndex (2,5,7),true,(129171/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(82843/500000)⟩, ⟨areaIndex (1,5,9),true,(229353/1000000)⟩, ⟨areaIndex (0,2,5),true,(127263/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 24,[21, 410, 5, 404, 411, 7, 329],⟨areaIndex (4,7,9),true,(3267/25000)⟩⟩, .regular ⟨.polynomial 27,[399, 2, 415, 22, 7, 390, 26],⟨areaIndex (1,3,7),true,(210043/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[441, 39, 424, 429, 435, 416, 36],⟨areaIndex (0,1,9),true,(65417/500000)⟩⟩, .regular ⟨.polynomial 66,[23, 392, 21, 44, 14, 42, 332],⟨areaIndex (0,7,9),true,(25667/200000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 395, 425, 37, 21, 16, 47],⟨areaIndex (1,8,9),true,(246597/1000000)⟩⟩, .regular ⟨.polynomial 56,[35, 435, 3],⟨areaIndex (0,1,3),true,(448799/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[41, 420, 9],⟨areaIndex (1,5,7),false,(465091/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 9, 410],⟨areaIndex (2,3,4),true,(99941/250000)⟩⟩,
   .regular ⟨.polynomial 33,[418, 16, 15],⟨areaIndex (2,4,5),true,(380991/1000000)⟩⟩, .regular ⟨.polynomial 35,[412, 21, 400],⟨areaIndex (3,4,9),true,(197657/500000)⟩⟩,
   .regular ⟨.polynomial 53,[410, 408, 13],⟨areaIndex (3,5,7),true,(309049/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 384, 400],⟨areaIndex (3,7,9),false,(206029/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(206029/500000)⟩, ⟨areaIndex (3,5,7),true,(309049/1000000)⟩, ⟨areaIndex (3,4,9),true,(197657/500000)⟩,
   ⟨areaIndex (2,4,5),true,(380991/1000000)⟩, ⟨areaIndex (2,3,4),true,(99941/250000)⟩, ⟨areaIndex (1,5,7),false,(465091/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(448799/1000000)⟩, ⟨areaIndex (1,8,9),true,(246597/1000000)⟩, ⟨areaIndex (0,7,9),true,(25667/200000)⟩,
   ⟨areaIndex (0,1,9),true,(65417/500000)⟩, ⟨areaIndex (1,3,7),true,(210043/1000000)⟩, ⟨areaIndex (4,7,9),true,(3267/25000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 61,[412, 385, 24],⟨areaIndex (5,8,9),false,(511793/1000000)⟩⟩, .regular ⟨.polynomial 62,[44, 404, 0],⟨areaIndex (4,5,9),false,(139553/200000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 403, 51],⟨areaIndex (5,8,9),true,(350091/1000000)⟩⟩, .regular ⟨.polynomial 39,[15],⟨areaIndex (1,2,5),true,(85407/500000)⟩⟩,
   .regular ⟨.polynomial 40,[38],⟨areaIndex (3,4,5),false,(142877/500000)⟩⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (2,4,5),false,(150059/250000)⟩⟩,
   .regular ⟨.polynomial 41,[9],⟨areaIndex (2,3,4),false,(619009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[399, 422, 435, 25, 457, 37, 447],⟨areaIndex (0,5,8),true,(177321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[399, 9, 29, 18, 442, 431, 25],⟨areaIndex (2,7,9),true,(50133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[56, 24, 435, 30, 21, 43, 34],⟨areaIndex (2,3,7),true,(251981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[57, 25, 436, 31, 36, 43, 34],⟨areaIndex (3,7,9),true,(279539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 30, 31, 433, 5],⟨areaIndex (4,5,7),false,(75613/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(75613/200000)⟩, ⟨areaIndex (3,7,9),true,(279539/1000000)⟩, ⟨areaIndex (2,3,7),true,(251981/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(50133/500000)⟩, ⟨areaIndex (0,5,8),true,(177321/1000000)⟩, ⟨areaIndex (2,3,4),false,(619009/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(150059/250000)⟩, ⟨areaIndex (3,4,5),false,(142877/500000)⟩, ⟨areaIndex (1,2,5),true,(85407/500000)⟩,
   ⟨areaIndex (5,8,9),true,(350091/1000000)⟩, ⟨areaIndex (4,5,9),false,(139553/200000)⟩, ⟨areaIndex (5,8,9),false,(511793/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[6, 31, 32, 434, 57, 415, 9],⟨areaIndex (7,8,9),true,(27003/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[399, 416, 37, 428, 3, 435, 4],⟨areaIndex (2,7,8),true,(57639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[53, 29, 424, 426, 405, 19],⟨areaIndex (1,5,8),false,(675337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, false⟩,[54, 30, 425, 427, 56, 35],⟨areaIndex (2,7,8),false,(44503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[55, 31, 426, 428, 439, 33, 7],⟨areaIndex (2,8,9),true,(101627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[56, 32, 427, 429, 50, 6],⟨areaIndex (3,8,9),true,(210567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[57, 33, 428, 430, 13, 6],⟨areaIndex (4,5,8),false,(54827/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[404, 420, 8, 20, 25, 469, 28],⟨areaIndex (0,1,7),true,(148007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[405, 421, 9, 21, 361, 443],⟨areaIndex (2,3,7),false,(105943/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[406, 422, 10, 22, 55, 38],⟨areaIndex (2,5,7),true,(129901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[407, 423, 11, 23, 407],⟨areaIndex (3,5,7),false,(13799/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[408, 424, 12, 24, 25, 21],⟨areaIndex (4,7,9),false,(308013/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(308013/1000000)⟩, ⟨areaIndex (3,5,7),false,(13799/31250)⟩, ⟨areaIndex (2,5,7),true,(129901/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(105943/250000)⟩, ⟨areaIndex (0,1,7),true,(148007/1000000)⟩, ⟨areaIndex (4,5,8),false,(54827/200000)⟩,
   ⟨areaIndex (3,8,9),true,(210567/1000000)⟩, ⟨areaIndex (2,8,9),true,(101627/1000000)⟩, ⟨areaIndex (2,7,8),false,(44503/200000)⟩,
   ⟨areaIndex (1,5,8),false,(675337/1000000)⟩, ⟨areaIndex (2,7,8),true,(57639/500000)⟩, ⟨areaIndex (7,8,9),true,(27003/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[409, 21, 6, 436, 409],⟨areaIndex (3,8,9),false,(46377/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[410, 22, 7, 437, 410],⟨areaIndex (5,8,9),false,(25527/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[24, 427, 37, 45, 55, 22, 460],⟨areaIndex (1,2,7),true,(138077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 14, 428, 42, 50, 58, 472],⟨areaIndex (0,2,7),true,(29983/200000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 438],⟨areaIndex (2,3,5),true,(89391/125000)⟩⟩, .regular ⟨.polynomial 0,[439, 16],⟨areaIndex (3,5,9),true,(146973/200000)⟩⟩,
   .regular ⟨.polynomial 64,[2, 472, 20],⟨areaIndex (0,2,3),true,(30931/62500)⟩⟩, .regular ⟨.polynomial 45,[472, 23, 443],⟨areaIndex (0,3,5),true,(363321/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[471, 40, 19],⟨areaIndex (0,8,9),true,(7127/20000)⟩⟩, .regular ⟨.polynomial 46,[6, 462, 455],⟨areaIndex (1,2,4),true,(324077/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[456, 12, 53],⟨areaIndex (2,4,5),true,(381721/1000000)⟩⟩, .regular ⟨.polynomial 58,[450, 17, 438],⟨areaIndex (3,4,9),true,(396567/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(396567/1000000)⟩, ⟨areaIndex (2,4,5),true,(381721/1000000)⟩, ⟨areaIndex (1,2,4),true,(324077/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(7127/20000)⟩, ⟨areaIndex (0,3,5),true,(363321/1000000)⟩, ⟨areaIndex (0,2,3),true,(30931/62500)⟩,
   ⟨areaIndex (3,5,9),true,(146973/200000)⟩, ⟨areaIndex (2,3,5),true,(89391/125000)⟩, ⟨areaIndex (0,2,7),true,(29983/200000)⟩,
   ⟨areaIndex (1,2,7),true,(138077/1000000)⟩, ⟨areaIndex (5,8,9),false,(25527/50000)⟩, ⟨areaIndex (3,8,9),false,(46377/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 68,[51, 437, 23],⟨areaIndex (5,8,9),true,(43883/125000)⟩⟩, .regular ⟨.polynomial 63,[49, 1, 470, 460, 30],⟨areaIndex (1,3,9),true,(106849/500000)⟩⟩,
   .regular ⟨.polynomial 69,[31, 423, 461, 455, 9],⟨areaIndex (3,4,9),false,(692591/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 449, 29, 451, 16],⟨areaIndex (2,3,8),true,(40737/200000)⟩⟩,
   .regular ⟨.polynomial 12,[452, 29, 10, 450, 17],⟨areaIndex (3,8,9),true,(106823/500000)⟩⟩, .regular ⟨.polynomial 49,[491, 12, 9, 37, 432],⟨areaIndex (0,2,5),true,(129843/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 12, 474, 59, 383],⟨areaIndex (1,5,9),true,(29471/125000)⟩⟩, .regular ⟨.polynomial 15,[475, 444, 0, 44, 428],⟨areaIndex (1,5,7),true,(168781/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[34, 445, 35, 45, 44],⟨areaIndex (2,5,7),true,(16509/125000)⟩⟩, .regular ⟨.polynomial 17,[461, 446, 46, 56, 45],⟨areaIndex (4,5,7),true,(160981/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[487, 9, 13, 458, 21],⟨areaIndex (0,5,8),true,(88661/500000)⟩⟩, .regular ⟨.polynomial 57,[473, 6, 54, 457, 430],⟨areaIndex (1,3,8),true,(49943/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(49943/250000)⟩, ⟨areaIndex (0,5,8),true,(88661/500000)⟩, ⟨areaIndex (4,5,7),true,(160981/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(16509/125000)⟩, ⟨areaIndex (1,5,7),true,(168781/1000000)⟩, ⟨areaIndex (1,5,9),true,(29471/125000)⟩,
   ⟨areaIndex (0,2,5),true,(129843/1000000)⟩, ⟨areaIndex (3,8,9),true,(106823/500000)⟩, ⟨areaIndex (2,3,8),true,(40737/200000)⟩,
   ⟨areaIndex (3,4,9),false,(692591/1000000)⟩, ⟨areaIndex (1,3,9),true,(106849/500000)⟩, ⟨areaIndex (5,8,9),true,(43883/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 19,[482, 18, 5, 471, 438],⟨areaIndex (2,5,9),true,(128233/1000000)⟩⟩, .regular ⟨.polynomial 59,[472, 60, 40, 13, 49],⟨areaIndex (2,4,9),true,(12599/100000)⟩⟩,
   .regular ⟨.polynomial 50,[51, 64, 460, 15, 462, 472, 43],⟨areaIndex (5,7,8),true,(31223/250000)⟩⟩, .regular ⟨.polynomial 60,[454, 22, 34, 468, 1, 463, 436],⟨areaIndex (2,4,8),true,(21539/200000)⟩⟩,
   .regular ⟨.polynomial 65,[48, 41, 3, 62, 486, 53, 31],⟨areaIndex (1,5,9),true,(122029/500000)⟩⟩, .regular ⟨.polynomial 23,[476, 482, 15, 475, 487, 469, 29],⟨areaIndex (1,2,3),true,(88421/500000)⟩⟩,
   .regular ⟨.polynomial 24,[24, 476, 5, 470, 477, 8, 395],⟨areaIndex (4,7,9),true,(131301/1000000)⟩⟩, .regular ⟨.polynomial 27,[465, 2, 481, 25, 7, 456, 29],⟨areaIndex (1,3,7),true,(214711/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[507, 43, 490, 495, 501, 482, 40],⟨areaIndex (0,1,9),true,(16771/125000)⟩⟩, .regular ⟨.polynomial 66,[26, 458, 25, 48, 15, 46, 398],⟨areaIndex (0,7,9),true,(65463/500000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 461, 491, 41, 24, 17, 51],⟨areaIndex (1,8,9),true,(6309/25000)⟩⟩, .regular ⟨.polynomial 56,[39, 501, 3],⟨areaIndex (0,1,3),true,(227859/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(227859/500000)⟩, ⟨areaIndex (1,8,9),true,(6309/25000)⟩, ⟨areaIndex (0,7,9),true,(65463/500000)⟩,
   ⟨areaIndex (0,1,9),true,(16771/125000)⟩, ⟨areaIndex (1,3,7),true,(214711/1000000)⟩, ⟨areaIndex (4,7,9),true,(131301/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(88421/500000)⟩, ⟨areaIndex (1,5,9),true,(122029/500000)⟩, ⟨areaIndex (2,4,8),true,(21539/200000)⟩,
   ⟨areaIndex (5,7,8),true,(31223/250000)⟩, ⟨areaIndex (2,4,9),true,(12599/100000)⟩, ⟨areaIndex (2,5,9),true,(128233/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 29,[501, 13, 472],⟨areaIndex (0,3,5),true,(181661/500000)⟩⟩, .regular ⟨.polynomial 31,[46, 487, 10],⟨areaIndex (1,5,7),false,(91489/200000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 10, 477],⟨areaIndex (2,3,4),true,(20219/50000)⟩⟩, .regular ⟨.polynomial 33,[485, 18, 17],⟨areaIndex (2,4,5),true,(386053/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[479, 23, 467],⟨areaIndex (3,4,9),true,(199823/500000)⟩⟩, .regular ⟨.polynomial 53,[477, 475, 14],⟨areaIndex (3,5,7),true,(77723/250000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 451, 467],⟨areaIndex (3,7,9),false,(82043/200000)⟩⟩, .regular ⟨.polynomial 61,[479, 452, 26],⟨areaIndex (5,8,9),false,(507461/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[49, 471, 0],⟨areaIndex (4,5,9),false,(172149/250000)⟩⟩, .regular ⟨.polynomial 38,[18, 470, 56],⟨areaIndex (5,8,9),true,(352907/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16],⟨areaIndex (1,2,5),true,(88421/500000)⟩⟩, .regular ⟨.polynomial 40,[42],⟨areaIndex (3,4,5),false,(35609/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(35609/125000)⟩, ⟨areaIndex (1,2,5),true,(88421/500000)⟩, ⟨areaIndex (5,8,9),true,(352907/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(172149/250000)⟩, ⟨areaIndex (5,8,9),false,(507461/1000000)⟩, ⟨areaIndex (3,7,9),false,(82043/200000)⟩,
   ⟨areaIndex (3,5,7),true,(77723/250000)⟩, ⟨areaIndex (3,4,9),true,(199823/500000)⟩, ⟨areaIndex (2,4,5),true,(386053/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(20219/50000)⟩, ⟨areaIndex (1,5,7),false,(91489/200000)⟩, ⟨areaIndex (0,3,5),true,(181661/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 41,[9],⟨areaIndex (2,4,5),false,(29781/50000)⟩⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (2,3,4),false,(613947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[466, 490, 503, 18, 508, 497, 24],⟨areaIndex (2,7,9),true,(2523/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[467, 490, 503, 27, 525, 14, 515],⟨areaIndex (0,5,8),true,(177333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[61, 25, 502, 32, 22, 47, 36],⟨areaIndex (2,3,7),true,(257677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[62, 26, 503, 33, 39, 47, 36],⟨areaIndex (3,7,9),true,(35679/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 32, 33, 500, 5],⟨areaIndex (4,5,7),false,(92637/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[6, 33, 34, 501, 62, 482, 9],⟨areaIndex (7,8,9),true,(135913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[41, 483, 39, 495, 3, 502, 5],⟨areaIndex (2,7,8),true,(7261/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[58, 30, 491, 493, 472, 19],⟨areaIndex (1,5,8),false,(669429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, false⟩,[59, 31, 492, 494, 61, 37],⟨areaIndex (2,7,8),false,(217453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[60, 32, 493, 495, 506, 34, 8],⟨areaIndex (2,8,9),true,(12761/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(12761/125000)⟩, ⟨areaIndex (2,7,8),false,(217453/1000000)⟩, ⟨areaIndex (1,5,8),false,(669429/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(7261/62500)⟩, ⟨areaIndex (7,8,9),true,(135913/1000000)⟩, ⟨areaIndex (4,5,7),false,(92637/250000)⟩,
   ⟨areaIndex (3,7,9),true,(35679/125000)⟩, ⟨areaIndex (2,3,7),true,(257677/1000000)⟩, ⟨areaIndex (0,5,8),true,(177333/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2523/25000)⟩, ⟨areaIndex (2,3,4),false,(613947/1000000)⟩, ⟨areaIndex (2,4,5),false,(29781/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[61, 33, 494, 496, 54, 6],⟨areaIndex (3,8,9),true,(214887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[62, 34, 495, 497, 13, 6],⟨areaIndex (4,5,8),false,(134137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[471, 487, 8, 20, 26, 536, 29],⟨areaIndex (0,1,7),true,(37539/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[472, 488, 9, 21, 56, 45, 532],⟨areaIndex (0,2,7),true,(37957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,5, true⟩,[473, 489, 10, 22, 520, 35],⟨areaIndex (1,5,7),true,(539/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[474, 490, 11, 23, 430, 512],⟨areaIndex (2,3,7),false,(105377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[475, 491, 12, 24, 475],⟨areaIndex (3,5,7),false,(17427/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[476, 492, 13, 25, 26, 22],⟨areaIndex (4,7,9),false,(301319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[477, 22, 7, 504, 477],⟨areaIndex (3,8,9),false,(1841/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[478, 23, 8, 505, 478],⟨areaIndex (5,8,9),false,(25311/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[25, 495, 39, 48, 60, 23, 528],⟨areaIndex (1,2,7),true,(28039/200000)⟩⟩, .regular ⟨.polynomial 42,[14, 505],⟨areaIndex (2,3,5),true,(358013/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(358013/500000)⟩, ⟨areaIndex (1,2,7),true,(28039/200000)⟩, ⟨areaIndex (5,8,9),false,(25311/50000)⟩,
   ⟨areaIndex (3,8,9),false,(1841/5000)⟩, ⟨areaIndex (4,7,9),false,(301319/1000000)⟩, ⟨areaIndex (3,5,7),false,(17427/40000)⟩,
   ⟨areaIndex (2,3,7),false,(105377/250000)⟩, ⟨areaIndex (1,5,7),true,(539/3125)⟩, ⟨areaIndex (0,2,7),true,(37957/250000)⟩,
   ⟨areaIndex (0,1,7),true,(37539/250000)⟩, ⟨areaIndex (4,5,8),false,(134137/500000)⟩, ⟨areaIndex (3,8,9),true,(214887/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 0,[506, 16],⟨areaIndex (3,5,9),true,(735763/1000000)⟩⟩, .regular ⟨.polynomial 64,[9, 539, 20],⟨areaIndex (0,2,3),true,(100501/200000)⟩⟩,
   .regular ⟨.polynomial 45,[539, 22, 510],⟨areaIndex (0,3,5),true,(363333/1000000)⟩⟩, .regular ⟨.polynomial 67,[538, 41, 19],⟨areaIndex (0,8,9),true,(359839/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 529, 522],⟨areaIndex (1,2,4),true,(65239/200000)⟩⟩, .regular ⟨.polynomial 71,[45, 12, 35],⟨areaIndex (1,3,5),true,(698083/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[517, 17, 505],⟨areaIndex (3,4,9),true,(400887/1000000)⟩⟩, .regular ⟨.polynomial 68,[52, 504, 23],⟨areaIndex (5,8,9),true,(70761/200000)⟩⟩,
   .regular ⟨.polynomial 63,[50, 1, 537, 527, 30],⟨areaIndex (1,3,9),true,(110299/500000)⟩⟩, .regular ⟨.polynomial 69,[31, 490, 528, 522, 9],⟨areaIndex (3,4,9),false,(685967/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 516, 29, 518, 15],⟨areaIndex (2,3,8),true,(25981/125000)⟩⟩, .regular ⟨.polynomial 12,[519, 29, 10, 517, 16],⟨areaIndex (3,8,9),true,(108993/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(108993/500000)⟩, ⟨areaIndex (2,3,8),true,(25981/125000)⟩, ⟨areaIndex (3,4,9),false,(685967/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(110299/500000)⟩, ⟨areaIndex (5,8,9),true,(70761/200000)⟩, ⟨areaIndex (3,4,9),true,(400887/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(698083/1000000)⟩, ⟨areaIndex (1,2,4),true,(65239/200000)⟩, ⟨areaIndex (0,8,9),true,(359839/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(363333/1000000)⟩, ⟨areaIndex (0,2,3),true,(100501/200000)⟩, ⟨areaIndex (3,5,9),true,(735763/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 49,[558, 12, 9, 37, 499],⟨areaIndex (0,2,5),true,(132141/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 510, 56, 43, 494],⟨areaIndex (1,5,7),true,(172947/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[33, 511, 35, 44, 43],⟨areaIndex (2,5,7),true,(67451/500000)⟩⟩, .regular ⟨.polynomial 17,[527, 512, 45, 56, 44],⟨areaIndex (4,5,7),true,(81381/500000)⟩⟩,
   .regular ⟨.polynomial 18,[553, 8, 12, 524, 19],⟨areaIndex (0,5,8),true,(45063/250000)⟩⟩, .regular ⟨.polynomial 57,[539, 5, 54, 523, 496],⟨areaIndex (1,3,8),true,(204157/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[548, 17, 61, 537, 504],⟨areaIndex (2,5,9),true,(129447/1000000)⟩⟩, .regular ⟨.polynomial 59,[538, 60, 40, 12, 48],⟨areaIndex (2,4,9),true,(16049/125000)⟩⟩,
   .regular ⟨.polynomial 50,[50, 64, 526, 52, 528, 538, 42],⟨areaIndex (5,7,8),true,(127101/1000000)⟩⟩, .regular ⟨.polynomial 60,[520, 21, 33, 534, 1, 529, 502],⟨areaIndex (2,4,8),true,(27031/250000)⟩⟩,
   .regular ⟨.polynomial 65,[47, 40, 3, 62, 552, 52, 28],⟨areaIndex (1,5,9),true,(63571/250000)⟩⟩, .regular ⟨.polynomial 23,[542, 548, 14, 541, 553, 535, 27],⟨areaIndex (1,2,3),true,(182901/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(182901/1000000)⟩, ⟨areaIndex (1,5,9),true,(63571/250000)⟩, ⟨areaIndex (2,4,8),true,(27031/250000)⟩,
   ⟨areaIndex (5,7,8),true,(127101/1000000)⟩, ⟨areaIndex (2,4,9),true,(16049/125000)⟩, ⟨areaIndex (2,5,9),true,(129447/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(204157/1000000)⟩, ⟨areaIndex (0,5,8),true,(45063/250000)⟩, ⟨areaIndex (4,5,7),true,(81381/500000)⟩,
   ⟨areaIndex (2,5,7),true,(67451/500000)⟩, ⟨areaIndex (1,5,7),true,(172947/1000000)⟩, ⟨areaIndex (0,2,5),true,(132141/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 24,[23, 542, 5, 536, 543, 8, 461],⟨areaIndex (4,7,9),true,(131949/1000000)⟩⟩, .regular ⟨.polynomial 27,[531, 2, 547, 24, 7, 522, 27],⟨areaIndex (1,3,7),true,(3428/15625)⟩⟩,
   .regular ⟨.polynomial 54,[573, 42, 556, 561, 567, 548, 39],⟨areaIndex (0,1,9),true,(5507/40000)⟩⟩, .regular ⟨.polynomial 66,[25, 524, 24, 48, 14, 45, 464],⟨areaIndex (0,7,9),true,(4173/31250)⟩⟩,
   .regular ⟨.polynomial 55,[4, 527, 557, 40, 23, 16, 50],⟨areaIndex (1,8,9),true,(129461/500000)⟩⟩, .regular ⟨.polynomial 56,[38, 567, 3],⟨areaIndex (0,1,3),true,(115637/250000)⟩⟩,
   .regular ⟨.polynomial 29,[567, 13, 538],⟨areaIndex (0,3,5),true,(91563/250000)⟩⟩, .regular ⟨.polynomial 72,[5, 17, 61],⟨areaIndex (1,3,5),true,(703231/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[46, 554, 11],⟨areaIndex (1,5,7),false,(28083/62500)⟩⟩, .regular ⟨.polynomial 32,[22, 11, 544],⟨areaIndex (2,3,4),true,(102243/250000)⟩⟩,
   .regular ⟨.polynomial 33,[552, 19, 18],⟨areaIndex (2,4,5),true,(48833/125000)⟩⟩, .regular ⟨.polynomial 53,[543, 541, 14],⟨areaIndex (3,5,7),true,(313101/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(313101/1000000)⟩, ⟨areaIndex (2,4,5),true,(48833/125000)⟩, ⟨areaIndex (2,3,4),true,(102243/250000)⟩,
   ⟨areaIndex (1,5,7),false,(28083/62500)⟩, ⟨areaIndex (1,3,5),true,(703231/1000000)⟩, ⟨areaIndex (0,3,5),true,(91563/250000)⟩,
   ⟨areaIndex (0,1,3),true,(115637/250000)⟩, ⟨areaIndex (1,8,9),true,(129461/500000)⟩, ⟨areaIndex (0,7,9),true,(4173/31250)⟩,
   ⟨areaIndex (0,1,9),true,(5507/40000)⟩, ⟨areaIndex (1,3,7),true,(3428/15625)⟩, ⟨areaIndex (4,7,9),true,(131949/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 36,[0, 517, 533],⟨areaIndex (3,7,9),false,(204003/500000)⟩⟩, .regular ⟨.polynomial 61,[545, 518, 25],⟨areaIndex (5,8,9),false,(503121/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[48, 537, 0],⟨areaIndex (4,5,9),false,(135679/200000)⟩⟩, .regular ⟨.polynomial 38,[18, 536, 55],⟨areaIndex (5,8,9),true,(178007/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16],⟨areaIndex (1,2,5),true,(182901/1000000)⟩⟩, .regular ⟨.polynomial 40,[41],⟨areaIndex (3,4,5),false,(141987/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8],⟨areaIndex (2,4,5),false,(147757/250000)⟩⟩, .regular ⟨.polynomial 41,[8],⟨areaIndex (2,3,4),false,(76167/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[532, 556, 569, 18, 574, 563, 24],⟨areaIndex (2,7,9),true,(50841/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[59, 24, 567, 31, 21, 45, 34],⟨areaIndex (2,3,7),true,(26341/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[60, 25, 568, 32, 37, 45, 34],⟨areaIndex (3,7,9),true,(290413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 31, 32, 565, 3, 5],⟨areaIndex (3,4,7),false,(419059/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(419059/1000000)⟩, ⟨areaIndex (3,7,9),true,(290413/1000000)⟩, ⟨areaIndex (2,3,7),true,(26341/100000)⟩,
   ⟨areaIndex (2,7,9),true,(50841/500000)⟩, ⟨areaIndex (2,3,4),false,(76167/125000)⟩, ⟨areaIndex (2,4,5),false,(147757/250000)⟩,
   ⟨areaIndex (3,4,5),false,(141987/500000)⟩, ⟨areaIndex (1,2,5),true,(182901/1000000)⟩, ⟨areaIndex (5,8,9),true,(178007/500000)⟩,
   ⟨areaIndex (4,5,9),false,(135679/200000)⟩, ⟨areaIndex (5,8,9),false,(503121/1000000)⟩, ⟨areaIndex (3,7,9),false,(204003/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[5, 32, 33, 566, 60, 547, 8],⟨areaIndex (7,8,9),true,(17111/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 550, 555, 560, 568, 29, 4],⟨areaIndex (2,8,9),true,(102781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[40, 549, 38, 561, 4, 568, 5],⟨areaIndex (2,7,8),true,(733/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[56, 30, 557, 559, 538, 18],⟨areaIndex (1,5,8),false,(331679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[57, 31, 558, 560, 51, 5],⟨areaIndex (3,8,9),true,(219049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,7,9, true⟩,[58, 32, 559, 561, 16, 550],⟨areaIndex (7,8,9),false,(213967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[535, 551, 7, 18, 24, 600, 27],⟨areaIndex (0,1,7),true,(152397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[536, 552, 8, 19, 53, 42, 596],⟨areaIndex (0,2,7),true,(76871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,5, true⟩,[537, 553, 9, 20, 24, 33],⟨areaIndex (1,5,7),true,(17813/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[538, 554, 10, 21, 494, 576],⟨areaIndex (2,3,7),false,(209397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[539, 555, 11, 22, 539],⟨areaIndex (3,5,7),false,(215347/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[540, 19, 6, 567, 540],⟨areaIndex (3,8,9),false,(365093/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(365093/1000000)⟩, ⟨areaIndex (3,5,7),false,(215347/500000)⟩, ⟨areaIndex (2,3,7),false,(209397/500000)⟩,
   ⟨areaIndex (1,5,7),true,(17813/100000)⟩, ⟨areaIndex (0,2,7),true,(76871/500000)⟩, ⟨areaIndex (0,1,7),true,(152397/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(213967/1000000)⟩, ⟨areaIndex (3,8,9),true,(219049/1000000)⟩, ⟨areaIndex (1,5,8),false,(331679/500000)⟩,
   ⟨areaIndex (2,7,8),true,(733/6250)⟩, ⟨areaIndex (2,8,9),true,(102781/1000000)⟩, ⟨areaIndex (7,8,9),true,(17111/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[541, 20, 7, 568, 541],⟨areaIndex (5,8,9),false,(251029/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[22, 558, 36, 45, 56, 20, 591],⟨areaIndex (1,2,7),true,(71227/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 568],⟨areaIndex (2,3,5),true,(71713/100000)⟩⟩, .regular ⟨.polynomial 0,[569, 14],⟨areaIndex (3,5,9),true,(368369/500000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 602, 18],⟨areaIndex (0,2,3),true,(63769/125000)⟩⟩, .regular ⟨.polynomial 67,[600, 37, 16],⟨areaIndex (0,8,9),true,(11357/31250)⟩⟩,
   .regular ⟨.polynomial 46,[4, 591, 584],⟨areaIndex (1,2,4),true,(164227/500000)⟩⟩, .regular ⟨.polynomial 71,[41, 10, 31],⟨areaIndex (1,3,5),true,(710623/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[579, 15, 567],⟨areaIndex (3,4,9),true,(405049/1000000)⟩⟩, .regular ⟨.polynomial 68,[48, 566, 20],⟨areaIndex (5,8,9),true,(356989/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[46, 1, 599, 589, 26],⟨areaIndex (1,3,9),true,(227503/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 577, 25, 579, 12],⟨areaIndex (2,3,8),true,(13233/62500)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(13233/62500)⟩, ⟨areaIndex (1,3,9),true,(227503/1000000)⟩, ⟨areaIndex (5,8,9),true,(356989/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(405049/1000000)⟩, ⟨areaIndex (1,3,5),true,(710623/1000000)⟩, ⟨areaIndex (1,2,4),true,(164227/500000)⟩,
   ⟨areaIndex (0,8,9),true,(11357/31250)⟩, ⟨areaIndex (0,2,3),true,(63769/125000)⟩, ⟨areaIndex (3,5,9),true,(368369/500000)⟩,
   ⟨areaIndex (2,3,5),true,(71713/100000)⟩, ⟨areaIndex (1,2,7),true,(71227/500000)⟩, ⟨areaIndex (5,8,9),false,(251029/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 12,[580, 25, 8, 578, 13],⟨areaIndex (3,8,9),true,(221793/1000000)⟩⟩, .regular ⟨.polynomial 49,[619, 10, 42, 32, 560],⟨areaIndex (0,2,5),true,(4219/31250)⟩⟩,
   .regular ⟨.polynomial 15,[6, 571, 51, 38, 555],⟨areaIndex (1,5,7),true,(89487/500000)⟩⟩, .regular ⟨.polynomial 73,[593, 28, 30, 587, 17],⟨areaIndex (4,7,9),true,(132231/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[30, 573, 31, 40, 39],⟨areaIndex (2,5,7),true,(138071/1000000)⟩⟩, .regular ⟨.polynomial 17,[589, 574, 41, 1, 40],⟨areaIndex (4,5,7),true,(165067/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[615, 8, 12, 586, 18],⟨areaIndex (0,5,8),true,(18351/100000)⟩⟩, .regular ⟨.polynomial 57,[601, 6, 50, 585, 25],⟨areaIndex (1,3,8),true,(208941/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[610, 16, 57, 599, 566],⟨areaIndex (2,5,9),true,(130927/1000000)⟩⟩, .regular ⟨.polynomial 59,[600, 5, 36, 12, 44],⟨areaIndex (2,4,9),true,(26217/200000)⟩⟩,
   .regular ⟨.polynomial 74,[46, 53, 579, 2, 18, 604, 45],⟨areaIndex (1,5,8),true,(1657/4000)⟩⟩, .regular ⟨.polynomial 50,[47, 61, 589, 48, 591, 601, 39],⟨areaIndex (5,7,8),true,(129377/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(129377/1000000)⟩, ⟨areaIndex (1,5,8),true,(1657/4000)⟩, ⟨areaIndex (2,4,9),true,(26217/200000)⟩,
   ⟨areaIndex (2,5,9),true,(130927/1000000)⟩, ⟨areaIndex (1,3,8),true,(208941/1000000)⟩, ⟨areaIndex (0,5,8),true,(18351/100000)⟩,
   ⟨areaIndex (4,5,7),true,(165067/1000000)⟩, ⟨areaIndex (2,5,7),true,(138071/1000000)⟩, ⟨areaIndex (4,7,9),true,(132231/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(89487/500000)⟩, ⟨areaIndex (0,2,5),true,(4219/31250)⟩, ⟨areaIndex (3,8,9),true,(221793/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 60,[583, 21, 34, 597, 2, 592, 565],⟨areaIndex (2,4,8),true,(108637/1000000)⟩⟩, .regular ⟨.polynomial 65,[44, 38, 4, 59, 615, 49, 27],⟨areaIndex (1,5,9),true,(5299/20000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 604, 5, 598, 605, 8, 523],⟨areaIndex (4,7,9),true,(132741/1000000)⟩⟩, .regular ⟨.polynomial 27,[593, 1, 609, 23, 7, 584, 26],⟨areaIndex (1,3,7),true,(224253/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 585, 57, 43, 14, 41, 525],⟨areaIndex (0,7,9),true,(34149/250000)⟩⟩, .regular ⟨.polynomial 56,[34, 627, 1],⟨areaIndex (0,1,3),true,(9393/20000)⟩⟩,
   .regular ⟨.polynomial 29,[627, 11, 598],⟨areaIndex (0,3,5),true,(36951/100000)⟩⟩, .regular ⟨.polynomial 75,[629, 2, 44],⟨areaIndex (0,3,9),true,(520009/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[4, 17, 56],⟨areaIndex (1,3,5),true,(89541/125000)⟩⟩, .regular ⟨.polynomial 32,[21, 8, 604],⟨areaIndex (2,3,4),true,(82673/200000)⟩⟩,
   .regular ⟨.polynomial 33,[612, 17, 16],⟨areaIndex (2,4,5),true,(198069/500000)⟩⟩, .regular ⟨.polynomial 53,[603, 601, 11],⟨areaIndex (3,5,7),true,(315377/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(315377/1000000)⟩, ⟨areaIndex (2,4,5),true,(198069/500000)⟩, ⟨areaIndex (2,3,4),true,(82673/200000)⟩,
   ⟨areaIndex (1,3,5),true,(89541/125000)⟩, ⟨areaIndex (0,3,9),true,(520009/1000000)⟩, ⟨areaIndex (0,3,5),true,(36951/100000)⟩,
   ⟨areaIndex (0,1,3),true,(9393/20000)⟩, ⟨areaIndex (0,7,9),true,(34149/250000)⟩, ⟨areaIndex (1,3,7),true,(224253/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(132741/1000000)⟩, ⟨areaIndex (1,5,9),true,(5299/20000)⟩, ⟨areaIndex (2,4,8),true,(108637/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 36,[0, 577, 593],⟨areaIndex (3,7,9),false,(40573/100000)⟩⟩, .regular ⟨.polynomial 37,[19, 10, 594],⟨areaIndex (4,5,9),true,(48851/125000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 595, 49],⟨areaIndex (5,8,9),true,(71853/200000)⟩⟩, .regular ⟨.polynomial 40,[36],⟨areaIndex (3,4,5),false,(28287/100000)⟩⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (2,4,5),false,(117327/200000)⟩⟩, .regular ⟨.polynomial 41,[6],⟨areaIndex (2,3,4),false,(301931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[50, 18, 624, 27, 31, 38, 29],⟨areaIndex (3,7,9),true,(295099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[2, 25, 26, 621, 1, 3],⟨areaIndex (3,4,7),false,(8217/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[0, 605, 610, 615, 0],⟨areaIndex (3,4,8),false,(4497/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[46, 21, 611, 613, 41, 2],⟨areaIndex (3,8,9),true,(44561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,5, true⟩,[587, 603, 3, 10, 13, 20],⟨areaIndex (1,5,7),true,(184469/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(184469/1000000)⟩, ⟨areaIndex (3,8,9),true,(44561/200000)⟩, ⟨areaIndex (3,4,8),false,(4497/20000)⟩,
   ⟨areaIndex (3,4,7),false,(8217/20000)⟩, ⟨areaIndex (3,7,9),true,(295099/1000000)⟩, ⟨areaIndex (2,3,4),false,(301931/500000)⟩,
   ⟨areaIndex (2,4,5),false,(117327/200000)⟩, ⟨areaIndex (3,4,5),false,(28287/100000)⟩, ⟨areaIndex (5,8,9),true,(71853/200000)⟩,
   ⟨areaIndex (4,5,9),true,(48851/125000)⟩, ⟨areaIndex (3,7,9),false,(40573/100000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(9393/20000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(36951/100000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(520009/1000000)⟩, ⟨areaIndex (0,7,9),true,(34149/250000)⟩,
   ⟨areaIndex (1,2,4),true,(164227/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(224253/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(184469/1000000)⟩, ⟨areaIndex (1,5,8),true,(1657/4000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(301931/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(198069/500000)⟩,
   ⟨areaIndex (2,5,7),true,(138071/1000000)⟩, ⟨areaIndex (3,4,5),false,(28287/100000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),false,(8217/20000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(4497/20000)⟩,
   ⟨areaIndex (3,5,7),true,(315377/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(368369/500000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(295099/1000000)⟩, ⟨areaIndex (3,7,9),false,(40573/100000)⟩,
   ⟨areaIndex (3,8,9),true,(44561/200000)⟩, ⟨areaIndex (4,5,9),true,(48851/125000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(71853/200000)⟩]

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
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmmStage0
