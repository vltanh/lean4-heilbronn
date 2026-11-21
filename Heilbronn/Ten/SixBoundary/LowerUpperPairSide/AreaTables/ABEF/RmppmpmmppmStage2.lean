module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(69773/125000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((24301/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(700847/1000000)), ((78211/200000),(907/1000)), ((199947/500000),(174127/200000)), ((159939/200000),(1)), ((119863/1000000),(116761/200000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(161153073/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(38240410779/40000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(258424945803/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(580770884317/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(54105760177/62500000000)⟩,
   ⟨areaIndex (0,1,9),false,(573059629463/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(687682875953/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(511010182611/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(14607663771/25000000000)⟩, ⟨areaIndex (0,1,3),false,(47544226003/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (161153073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (962179783/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38240410779/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (258424945803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (580770884317/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (54105760177/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (573059629463/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (687682875953/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (14607663771/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (47544226003/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,3,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,4,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 1 4 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 3 2 4 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 5 1 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 7 1 4 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 2 0 4 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 8 2 3 5 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 9 0 1 3 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (4,5,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,1,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,5,8) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,4,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (4,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 3 1 4 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 8 0 3 7 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 9 1 3 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 8 1 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,7,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,4,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 4 3 5 7 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (3,5,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,4,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,1,3) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 7 1 2 4 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,3,4,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 59],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 46],⟨areaIndex (7,8,9),false,(58891/200000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 60, 29],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 60, 29],⟨areaIndex (0,4,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 55, 37],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 53, 31],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 6,[80, 58, 77, 62, 28],⟨areaIndex (1,2,5),true,(48107/500000)⟩⟩, .regular ⟨.polynomial 7,[81, 54, 79, 61, 16],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 58, 62, 61, 12],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 41, 61, 52, 11],⟨areaIndex (1,3,9),true,(48209/500000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 39, 72, 57, 20],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 11,[83, 37, 72, 59, 15],⟨areaIndex (0,4,8),true,(227501/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(227501/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (1,3,9),true,(48209/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (1,2,5),true,(48107/500000)⟩,
   ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (0,4,8),false,(508137/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(58891/200000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 38, 60, 47, 16],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 47, 65, 52, 15],⟨areaIndex (1,5,7),true,(94977/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[79, 41, 72, 50, 11],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 15,[82, 41, 72, 55, 11],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 47, 61, 3, 15],⟨areaIndex (1,3,8),true,(25229/200000)⟩⟩, .regular ⟨.polynomial 17,[65, 41, 63, 43, 11],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 44, 75, 65, 28],⟨areaIndex (1,8,9),true,(230123/1000000)⟩⟩, .regular ⟨.polynomial 19,[67, 82, 45, 92, 66, 83, 13],⟨areaIndex (0,3,4),true,(161141/500000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 85, 59, 0, 61, 86, 37],⟨areaIndex (4,5,7),true,(94567/1000000)⟩⟩, .regular ⟨.polynomial 21,[69, 81, 47, 92, 2, 83, 25],⟨areaIndex (0,5,8),true,(60321/500000)⟩⟩,
   .regular ⟨.polynomial 22,[70, 80, 48, 92, 69, 81, 16],⟨areaIndex (0,4,7),true,(11863/62500)⟩⟩, .regular ⟨.polynomial 23,[11, 77, 49, 97, 80, 78, 33],⟨areaIndex (1,2,8),true,(122307/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(122307/1000000)⟩, ⟨areaIndex (0,4,7),true,(11863/62500)⟩, ⟨areaIndex (0,5,8),true,(60321/500000)⟩,
   ⟨areaIndex (4,5,7),true,(94567/1000000)⟩, ⟨areaIndex (0,3,4),true,(161141/500000)⟩, ⟨areaIndex (1,8,9),true,(230123/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (1,3,8),true,(25229/200000)⟩, ⟨areaIndex (2,8,9),true,(51063/500000)⟩,
   ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,5,7),true,(94977/1000000)⟩, ⟨areaIndex (3,4,8),true,(101183/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[68, 69, 58, 0, 63, 7, 19],⟨areaIndex (2,3,7),true,(429/3125)⟩⟩, .regular ⟨.polynomial 25,[98, 51, 89, 72, 94, 60, 35],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[94, 91, 1],⟨areaIndex (0,2,3),true,(4041/12500)⟩⟩, .regular ⟨.polynomial 27,[91, 5, 60],⟨areaIndex (0,3,5),true,(153321/500000)⟩⟩,
   .regular ⟨.polynomial 28,[93, 86, 13],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 39, 87],⟨areaIndex (4,7,9),false,(597329/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 40, 56],⟨areaIndex (0,8,9),false,(139909/250000)⟩⟩, .regular ⟨.polynomial 31,[35, 12, 57],⟨areaIndex (1,4,8),false,(285591/500000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 77, 57],⟨areaIndex (1,5,8),true,(280977/1000000)⟩⟩, .regular ⟨.polynomial 33,[74, 72, 12],⟨areaIndex (2,4,5),true,(280567/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[74, 18, 60],⟨areaIndex (2,4,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 35,[17, 61, 59],⟨areaIndex (4,5,9),true,(57071/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(57071/200000)⟩, ⟨areaIndex (2,4,9),true,(144063/500000)⟩, ⟨areaIndex (2,4,5),true,(280567/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(280977/1000000)⟩, ⟨areaIndex (1,4,8),false,(285591/500000)⟩, ⟨areaIndex (0,8,9),false,(139909/250000)⟩,
   ⟨areaIndex (4,7,9),false,(597329/1000000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,5),true,(153321/500000)⟩,
   ⟨areaIndex (0,2,3),true,(4041/12500)⟩, ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (2,3,7),true,(429/3125)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [105, 5] ⟨areaIndex (0,1,9),true,(31593/250000)⟩, .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [106, 5] ⟨areaIndex (0,1,4),true,(123223/1000000)⟩,
   .regular ⟨.polynomial 38,[29],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 39,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 39,[84],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 40,[7],⟨areaIndex (2,3,4),false,(719433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[61, 87, 101, 112, 13, 32, 72],⟨areaIndex (3,7,9),true,(2397/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,5, true⟩,[57, 30, 31, 107, 54, 2],⟨areaIndex (4,5,8),false,(403713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[57, 77, 22, 108, 17, 88],⟨areaIndex (2,3,8),true,(107491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[55, 72, 103, 22, 119, 100, 99],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[56, 72, 103, 34, 67, 64],⟨areaIndex (0,1,8),false,(519659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[57, 73, 104, 35, 9, 51],⟨areaIndex (1,4,8),false,(503297/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(503297/1000000)⟩, ⟨areaIndex (0,1,8),false,(519659/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(107491/1000000)⟩, ⟨areaIndex (4,5,8),false,(403713/1000000)⟩, ⟨areaIndex (3,7,9),true,(2397/20000)⟩,
   ⟨areaIndex (2,3,4),false,(719433/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (0,1,4),true,(123223/1000000)⟩, ⟨areaIndex (0,1,9),true,(31593/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[58, 74, 105, 36, 119, 53, 51],⟨areaIndex (1,5,8),false,(728267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[59, 75, 106, 37, 12, 96],⟨areaIndex (1,8,9),true,(58337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[19, 73, 108, 109, 112, 32, 14],⟨areaIndex (4,5,7),true,(126021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[59, 38, 99, 25, 122, 23, 113],⟨areaIndex (0,5,8),true,(3193/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[60, 39, 100, 26, 106, 95, 17],⟨areaIndex (2,8,9),true,(15233/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[60, 86, 20, 27, 14, 13],⟨areaIndex (2,5,8),false,(86391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[6, 82, 99, 103, 107, 28],⟨areaIndex (1,3,7),true,(152683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[7, 83, 100, 104, 109, 20, 2],⟨areaIndex (2,7,9),true,(134389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[8, 84, 101, 105, 61, 12],⟨areaIndex (4,5,7),false,(27801/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[61, 83, 7, 105, 19, 118],⟨areaIndex (0,4,8),true,(57331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[62, 84, 8, 106, 21, 68],⟨areaIndex (0,8,9),false,(500889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[63, 85, 9, 107, 48, 23],⟨areaIndex (4,5,8),true,(100133/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(100133/1000000)⟩, ⟨areaIndex (0,8,9),false,(500889/1000000)⟩, ⟨areaIndex (0,4,8),true,(57331/250000)⟩,
   ⟨areaIndex (4,5,7),false,(27801/62500)⟩, ⟨areaIndex (2,7,9),true,(134389/1000000)⟩, ⟨areaIndex (1,3,7),true,(152683/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(86391/125000)⟩, ⟨areaIndex (2,8,9),true,(15233/125000)⟩, ⟨areaIndex (0,5,8),true,(3193/20000)⟩,
   ⟨areaIndex (4,5,7),true,(126021/1000000)⟩, ⟨areaIndex (1,8,9),true,(58337/250000)⟩, ⟨areaIndex (1,5,8),false,(728267/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 85, 105, 46, 51, 104, 15],⟨areaIndex (2,3,7),true,(44427/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[21, 95, 100, 0, 22, 113],⟨areaIndex (1,5,7),true,(25571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[22, 96, 101, 1, 20, 21],⟨areaIndex (3,4,7),false,(282331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[23, 97, 102, 2, 23],⟨areaIndex (3,5,7),false,(159073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 89, 102, 103, 138, 135, 133],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 93, 96, 52, 118, 10],⟨areaIndex (1,3,8),true,(141661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 94, 97, 53, 109, 31, 10],⟨areaIndex (2,8,9),true,(132553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 95, 98, 54, 26, 10],⟨areaIndex (4,5,8),false,(87173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 93, 99, 101, 112, 7],⟨areaIndex (2,3,8),true,(7963/62500)⟩⟩, .regular ⟨.polynomial 41,[4, 128, 114],⟨areaIndex (0,1,8),true,(76007/250000)⟩⟩,
   .regular ⟨.polynomial 42,[134, 12, 57],⟨areaIndex (0,3,4),true,(423507/1000000)⟩⟩, .regular ⟨.polynomial 43,[135, 19, 104],⟨areaIndex (0,3,5),true,(6913/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(6913/20000)⟩, ⟨areaIndex (0,3,4),true,(423507/1000000)⟩, ⟨areaIndex (0,1,8),true,(76007/250000)⟩,
   ⟨areaIndex (2,3,8),true,(7963/62500)⟩, ⟨areaIndex (4,5,8),false,(87173/250000)⟩, ⟨areaIndex (2,8,9),true,(132553/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(141661/1000000)⟩, ⟨areaIndex (0,1,7),true,(29507/250000)⟩, ⟨areaIndex (3,5,7),false,(159073/250000)⟩,
   ⟨areaIndex (3,4,7),false,(282331/500000)⟩, ⟨areaIndex (1,5,7),true,(25571/250000)⟩, ⟨areaIndex (2,3,7),true,(44427/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[137, 130, 29],⟨areaIndex (0,3,9),true,(6117/20000)⟩⟩, .regular ⟨.polynomial 45,[27, 122, 114],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 119, 99],⟨areaIndex (1,5,8),true,(72071/250000)⟩⟩, .regular ⟨.polynomial 47,[116, 114, 24],⟨areaIndex (2,4,5),true,(312021/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[116, 9, 102],⟨areaIndex (2,4,9),true,(318553/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 103, 101],⟨areaIndex (4,5,9),true,(286133/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 68, 132, 131, 82],⟨areaIndex (1,2,3),true,(6523/62500)⟩⟩, .regular ⟨.polynomial 50,[132, 124, 13, 128, 31],⟨areaIndex (1,3,7),true,(77207/500000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 112, 132, 123, 40],⟨areaIndex (1,3,9),true,(3227/31250)⟩⟩, .regular ⟨.polynomial 51,[134, 112, 1, 68, 18],⟨areaIndex (1,3,8),true,(141971/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 4, 144, 129, 92],⟨areaIndex (1,4,5),true,(113391/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 109, 131, 5, 87],⟨areaIndex (4,5,8),true,(101057/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(101057/1000000)⟩, ⟨areaIndex (1,4,5),true,(113391/1000000)⟩, ⟨areaIndex (1,3,8),true,(141971/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3227/31250)⟩, ⟨areaIndex (1,3,7),true,(77207/500000)⟩, ⟨areaIndex (1,2,3),true,(6523/62500)⟩,
   ⟨areaIndex (4,5,9),true,(286133/1000000)⟩, ⟨areaIndex (2,4,9),true,(318553/1000000)⟩, ⟨areaIndex (2,4,5),true,(312021/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(72071/250000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,3,9),true,(6117/20000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[133, 148, 129, 13, 132, 149, 106],⟨areaIndex (4,7,8),true,(48627/500000)⟩⟩, .regular ⟨.polynomial 22,[133, 143, 111, 20, 132, 144, 79],⟨areaIndex (0,4,7),true,(38853/200000)⟩⟩,
   .regular ⟨.polynomial 54,[151, 36, 144, 4, 13, 131, 39],⟨areaIndex (3,7,9),true,(7619/62500)⟩⟩, .regular ⟨.polynomial 55,[7, 113, 118, 134, 132, 122, 57],⟨areaIndex (1,3,8),true,(146571/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[123, 133, 135, 119, 7, 3, 96],⟨areaIndex (7,8,9),true,(9307/100000)⟩⟩, .regular ⟨.polynomial 28,[154, 147, 2],⟨areaIndex (0,3,9),true,(4811/15625)⟩⟩,
   .regular ⟨.polynomial 57,[149, 148, 1],⟨areaIndex (0,8,9),true,(27907/100000)⟩⟩, .regular ⟨.polynomial 58,[140, 136, 6],⟨areaIndex (1,4,8),true,(141627/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 96, 118],⟨areaIndex (1,8,9),false,(518051/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 119, 117],⟨areaIndex (4,5,9),true,(287057/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [24, 35] ⟨areaIndex (0,1,9),true,(155167/1000000)⟩, .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 47] ⟨areaIndex (0,1,4),true,(154451/1000000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(154451/1000000)⟩, ⟨areaIndex (0,1,9),true,(155167/1000000)⟩, ⟨areaIndex (4,5,9),true,(287057/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(518051/1000000)⟩, ⟨areaIndex (1,4,8),true,(141627/500000)⟩, ⟨areaIndex (0,8,9),true,(27907/100000)⟩,
   ⟨areaIndex (0,3,9),true,(4811/15625)⟩, ⟨areaIndex (7,8,9),true,(9307/100000)⟩, ⟨areaIndex (1,3,8),true,(146571/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(7619/62500)⟩, ⟨areaIndex (0,4,7),true,(38853/200000)⟩, ⟨areaIndex (4,7,8),true,(48627/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[17],⟨areaIndex (1,2,5),true,(6523/62500)⟩⟩, .regular ⟨.polynomial 40,[21],⟨areaIndex (2,3,4),false,(687979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 143, 157, 33, 8, 17, 128],⟨areaIndex (3,7,9),true,(8331/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[52, 144, 158, 34, 160, 146, 125],⟨areaIndex (4,7,9),true,(154057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[110, 0, 158, 14, 174, 26, 154],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[111, 127, 10, 43, 122, 119],⟨areaIndex (0,1,8),false,(129909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[112, 128, 11, 44, 6, 106],⟨areaIndex (1,4,8),false,(249963/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[113, 129, 12, 45, 174, 108, 106],⟨areaIndex (1,5,8),false,(364119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[114, 130, 13, 46, 9, 151],⟨areaIndex (1,8,9),true,(118223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[46, 16, 163, 164, 167, 21, 11],⟨areaIndex (4,5,7),true,(65263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[114, 93, 14, 18, 177, 34, 168],⟨areaIndex (0,5,8),true,(86511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[114, 140, 32, 19, 10, 67],⟨areaIndex (2,5,8),false,(2711/4000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(2711/4000)⟩, ⟨areaIndex (0,5,8),true,(86511/500000)⟩, ⟨areaIndex (4,5,7),true,(65263/500000)⟩,
   ⟨areaIndex (1,8,9),true,(118223/500000)⟩, ⟨areaIndex (1,5,8),false,(364119/500000)⟩, ⟨areaIndex (1,4,8),false,(249963/500000)⟩,
   ⟨areaIndex (0,1,8),false,(129909/250000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (4,7,9),true,(154057/500000)⟩,
   ⟨areaIndex (3,7,9),true,(8331/62500)⟩, ⟨areaIndex (2,3,4),false,(687979/1000000)⟩, ⟨areaIndex (1,2,5),true,(6523/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 23, 153, 157, 161, 20],⟨areaIndex (1,3,7),true,(156369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 24, 154, 158, 163, 32, 42],⟨areaIndex (2,7,9),true,(142317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[7, 25, 155, 159, 115, 42],⟨areaIndex (4,5,7),false,(21681/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[115, 137, 6, 19, 15, 172],⟨areaIndex (0,4,8),true,(7371/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[116, 138, 7, 20, 17, 122],⟨areaIndex (0,8,9),false,(123427/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[117, 139, 8, 21, 166, 148],⟨areaIndex (3,4,8),true,(813/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[118, 140, 9, 22, 31, 20],⟨areaIndex (4,5,8),true,(102711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 140, 160, 53, 36, 159, 46],⟨areaIndex (2,3,7),true,(182903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[76, 150, 155, 0, 19, 168],⟨areaIndex (1,5,7),true,(3227/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[77, 151, 156, 1, 19, 76],⟨areaIndex (3,4,7),false,(67551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[78, 152, 157, 2, 78],⟨areaIndex (3,5,7),false,(631097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 144, 157, 158, 193, 190, 49],⟨areaIndex (0,1,7),true,(30489/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30489/250000)⟩, ⟨areaIndex (3,5,7),false,(631097/1000000)⟩, ⟨areaIndex (3,4,7),false,(67551/125000)⟩,
   ⟨areaIndex (1,5,7),true,(3227/31250)⟩, ⟨areaIndex (2,3,7),true,(182903/1000000)⟩, ⟨areaIndex (4,5,8),true,(102711/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(813/8000)⟩, ⟨areaIndex (0,8,9),false,(123427/250000)⟩, ⟨areaIndex (0,4,8),true,(7371/31250)⟩,
   ⟨areaIndex (4,5,7),false,(21681/50000)⟩, ⟨areaIndex (2,7,9),true,(142317/1000000)⟩, ⟨areaIndex (1,3,7),true,(156369/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 35, 151, 6, 173, 11],⟨areaIndex (1,3,8),true,(148837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 36, 152, 7, 164, 44, 11],⟨areaIndex (2,8,9),true,(14109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 37, 153, 8, 81, 11],⟨areaIndex (4,5,8),false,(336031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 148, 154, 156, 167, 7],⟨areaIndex (2,3,8),true,(64611/500000)⟩⟩,
   .regular ⟨.polynomial 0,[183, 39],⟨areaIndex (0,4,9),true,(43569/62500)⟩⟩, .regular ⟨.polynomial 41,[5, 184, 170],⟨areaIndex (0,1,8),true,(76989/250000)⟩⟩,
   .regular ⟨.polynomial 42,[190, 14, 12],⟨areaIndex (0,3,4),true,(430497/1000000)⟩⟩, .regular ⟨.polynomial 43,[191, 20, 160],⟨areaIndex (0,3,5),true,(179511/500000)⟩⟩,
   .regular ⟨.polynomial 44,[193, 186, 29],⟨areaIndex (0,3,9),true,(4989/15625)⟩⟩, .regular ⟨.polynomial 45,[28, 178, 170],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 47,[171, 169, 24],⟨areaIndex (2,4,5),true,(158263/500000)⟩⟩, .regular ⟨.polynomial 48,[171, 9, 157],⟨areaIndex (2,4,9),true,(32709/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(32709/100000)⟩, ⟨areaIndex (2,4,5),true,(158263/500000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,3,9),true,(4989/15625)⟩, ⟨areaIndex (0,3,5),true,(179511/500000)⟩, ⟨areaIndex (0,3,4),true,(430497/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(76989/250000)⟩, ⟨areaIndex (0,4,9),true,(43569/62500)⟩, ⟨areaIndex (2,3,8),true,(64611/500000)⟩,
   ⟨areaIndex (4,5,8),false,(336031/1000000)⟩, ⟨areaIndex (2,8,9),true,(14109/100000)⟩, ⟨areaIndex (1,3,8),true,(148837/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[17, 158, 156],⟨areaIndex (4,5,9),true,(288711/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 52, 187, 186, 137],⟨areaIndex (1,2,3),true,(53447/500000)⟩⟩,
   .regular ⟨.polynomial 50,[187, 179, 13, 183, 31],⟨areaIndex (1,3,7),true,(15679/100000)⟩⟩, .regular ⟨.polynomial 59,[1, 170, 188, 178, 37],⟨areaIndex (1,3,9),true,(108263/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[189, 167, 1, 22, 18],⟨areaIndex (1,3,8),true,(37229/250000)⟩⟩, .regular ⟨.polynomial 10,[41, 4, 199, 184, 147],⟨areaIndex (1,4,5),true,(30999/250000)⟩⟩,
   .regular ⟨.polynomial 11,[42, 164, 13, 46, 142],⟨areaIndex (0,4,8),true,(47371/200000)⟩⟩, .regular ⟨.polynomial 52,[1, 165, 47, 6, 143],⟨areaIndex (4,5,8),true,(52169/500000)⟩⟩,
   .regular ⟨.polynomial 53,[189, 204, 185, 13, 48, 205, 162],⟨areaIndex (4,7,8),true,(98629/1000000)⟩⟩, .regular ⟨.polynomial 22,[49, 199, 167, 21, 188, 200, 48],⟨areaIndex (0,4,7),true,(197329/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[176, 182, 173, 11, 175, 183, 44],⟨areaIndex (5,7,8),true,(93073/1000000)⟩⟩, .regular ⟨.polynomial 56,[178, 188, 190, 174, 7, 2, 151],⟨areaIndex (7,8,9),true,(93781/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(93781/1000000)⟩, ⟨areaIndex (5,7,8),true,(93073/1000000)⟩, ⟨areaIndex (0,4,7),true,(197329/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(98629/1000000)⟩, ⟨areaIndex (4,5,8),true,(52169/500000)⟩, ⟨areaIndex (0,4,8),true,(47371/200000)⟩,
   ⟨areaIndex (1,4,5),true,(30999/250000)⟩, ⟨areaIndex (1,3,8),true,(37229/250000)⟩, ⟨areaIndex (1,3,9),true,(108263/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(15679/100000)⟩, ⟨areaIndex (1,2,3),true,(53447/500000)⟩, ⟨areaIndex (4,5,9),true,(288711/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 57,[203, 202, 0],⟨areaIndex (0,8,9),true,(279781/1000000)⟩⟩, .regular ⟨.polynomial 58,[194, 190, 4],⟨areaIndex (1,4,8),true,(284629/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 150, 172],⟨areaIndex (1,8,9),false,(129169/250000)⟩⟩, .regular ⟨.polynomial 32,[30, 192, 4],⟨areaIndex (1,5,8),true,(289337/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[181, 179, 5],⟨areaIndex (3,5,7),true,(279073/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 175, 173],⟨areaIndex (4,5,9),true,(145169/500000)⟩⟩,
   .support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [24, 37] ⟨areaIndex (0,1,9),true,(159333/1000000)⟩, .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 48] ⟨areaIndex (0,1,4),true,(78731/500000)⟩,
   .regular ⟨.polynomial 38,[18],⟨areaIndex (1,2,5),true,(53447/500000)⟩⟩, .regular ⟨.polynomial 40,[22],⟨areaIndex (2,3,4),false,(341737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[52, 199, 213, 34, 25, 18, 184],⟨areaIndex (3,7,9),true,(17029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[53, 200, 214, 35, 30, 202, 181],⟨areaIndex (4,7,9),true,(308679/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(308679/1000000)⟩, ⟨areaIndex (3,7,9),true,(17029/125000)⟩, ⟨areaIndex (2,3,4),false,(341737/500000)⟩,
   ⟨areaIndex (1,2,5),true,(53447/500000)⟩, ⟨areaIndex (0,1,4),true,(78731/500000)⟩, ⟨areaIndex (0,1,9),true,(159333/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(145169/500000)⟩, ⟨areaIndex (3,5,7),true,(279073/1000000)⟩, ⟨areaIndex (1,5,8),true,(289337/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(129169/250000)⟩, ⟨areaIndex (1,4,8),true,(284629/1000000)⟩, ⟨areaIndex (0,8,9),true,(279781/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[166, 0, 214, 14, 230, 26, 210],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[167, 183, 12, 18, 178, 175],⟨areaIndex (0,1,8),false,(519539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[168, 184, 13, 19, 6, 162],⟨areaIndex (1,4,8),false,(99777/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[169, 185, 14, 20, 230, 164, 162],⟨areaIndex (1,5,8),false,(36397/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[170, 186, 15, 21, 9, 207],⟨areaIndex (1,8,9),true,(237447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[48, 17, 219, 220, 223, 21, 11],⟨areaIndex (4,5,7),true,(33077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[170, 48, 16, 25, 233, 34, 224],⟨areaIndex (0,5,8),true,(88833/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[170, 196, 15, 26, 10, 123],⟨areaIndex (2,5,8),false,(135073/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 23, 209, 213, 217, 27],⟨areaIndex (1,3,7),true,(39283/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 24, 210, 214, 219, 33, 43],⟨areaIndex (2,7,9),true,(72801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[7, 25, 211, 215, 171, 43],⟨areaIndex (4,5,7),false,(430939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[171, 193, 6, 21, 15, 42],⟨areaIndex (0,4,8),true,(1489/6250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(1489/6250)⟩, ⟨areaIndex (4,5,7),false,(430939/1000000)⟩, ⟨areaIndex (2,7,9),true,(72801/500000)⟩,
   ⟨areaIndex (1,3,7),true,(39283/250000)⟩, ⟨areaIndex (2,5,8),false,(135073/200000)⟩, ⟨areaIndex (0,5,8),true,(88833/500000)⟩,
   ⟨areaIndex (4,5,7),true,(33077/250000)⟩, ⟨areaIndex (1,8,9),true,(237447/1000000)⟩, ⟨areaIndex (1,5,8),false,(36397/50000)⟩,
   ⟨areaIndex (1,4,8),false,(99777/200000)⟩, ⟨areaIndex (0,1,8),false,(519539/1000000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[172, 194, 7, 22, 17, 178],⟨areaIndex (0,8,9),false,(245961/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[173, 195, 8, 23, 222, 204],⟨areaIndex (3,4,8),true,(12721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[174, 196, 9, 24, 32, 20],⟨areaIndex (4,5,8),true,(105299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 28, 216, 54, 37, 215, 47],⟨areaIndex (2,3,7),true,(46267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[132, 23, 211, 0, 19, 224],⟨areaIndex (1,5,7),true,(104049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[133, 24, 212, 1, 19, 132],⟨areaIndex (3,4,7),false,(536373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[134, 25, 213, 2, 134],⟨areaIndex (3,5,7),false,(157233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 32, 213, 214, 249, 246, 49],⟨areaIndex (0,1,7),true,(613/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 35, 207, 6, 229, 11],⟨areaIndex (1,3,8),true,(150143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 36, 208, 7, 220, 45, 11],⟨areaIndex (2,8,9),true,(8973/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 37, 209, 8, 137, 11],⟨areaIndex (4,5,8),false,(166623/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 36, 210, 212, 223, 7],⟨areaIndex (2,3,8),true,(129987/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(129987/1000000)⟩, ⟨areaIndex (4,5,8),false,(166623/500000)⟩, ⟨areaIndex (2,8,9),true,(8973/62500)⟩,
   ⟨areaIndex (1,3,8),true,(150143/1000000)⟩, ⟨areaIndex (0,1,7),true,(613/5000)⟩, ⟨areaIndex (3,5,7),false,(157233/250000)⟩,
   ⟨areaIndex (3,4,7),false,(536373/1000000)⟩, ⟨areaIndex (1,5,7),true,(104049/1000000)⟩, ⟨areaIndex (2,3,7),true,(46267/250000)⟩,
   ⟨areaIndex (4,5,8),true,(105299/1000000)⟩, ⟨areaIndex (3,4,8),true,(12721/125000)⟩, ⟨areaIndex (0,8,9),false,(245961/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 0,[239, 39],⟨areaIndex (0,4,9),true,(698479/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 240, 226],⟨areaIndex (0,1,8),true,(1543/5000)⟩⟩,
   .regular ⟨.polynomial 42,[246, 14, 12],⟨areaIndex (0,3,4),true,(27063/62500)⟩⟩, .regular ⟨.polynomial 43,[247, 20, 216],⟨areaIndex (0,3,5),true,(181833/500000)⟩⟩,
   .regular ⟨.polynomial 44,[249, 242, 29],⟨areaIndex (0,3,9),true,(40279/125000)⟩⟩, .regular ⟨.polynomial 45,[28, 234, 226],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[227, 225, 24],⟨areaIndex (2,4,5),true,(79577/250000)⟩⟩, .regular ⟨.polynomial 48,[227, 9, 213],⟨areaIndex (2,4,9),true,(10299/31250)⟩⟩,
   .regular ⟨.polynomial 49,[17, 214, 212],⟨areaIndex (4,5,9),true,(291299/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 53, 243, 242, 193],⟨areaIndex (1,2,3),true,(54301/500000)⟩⟩,
   .regular ⟨.polynomial 50,[243, 235, 13, 239, 31],⟨areaIndex (1,3,7),true,(157361/1000000)⟩⟩, .regular ⟨.polynomial 59,[1, 226, 244, 234, 37],⟨areaIndex (1,3,9),true,(109209/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(109209/1000000)⟩, ⟨areaIndex (1,3,7),true,(157361/1000000)⟩, ⟨areaIndex (1,2,3),true,(54301/500000)⟩,
   ⟨areaIndex (4,5,9),true,(291299/1000000)⟩, ⟨areaIndex (2,4,9),true,(10299/31250)⟩, ⟨areaIndex (2,4,5),true,(79577/250000)⟩,
   ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,3,9),true,(40279/125000)⟩, ⟨areaIndex (0,3,5),true,(181833/500000)⟩,
   ⟨areaIndex (0,3,4),true,(27063/62500)⟩, ⟨areaIndex (0,1,8),true,(1543/5000)⟩, ⟨areaIndex (0,4,9),true,(698479/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 51,[245, 223, 1, 22, 18],⟨areaIndex (1,3,8),true,(150187/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 4, 255, 240, 203],⟨areaIndex (1,4,5),true,(62723/500000)⟩⟩,
   .regular ⟨.polynomial 11,[42, 220, 13, 48, 198],⟨areaIndex (0,4,8),true,(119339/500000)⟩⟩, .regular ⟨.polynomial 52,[1, 221, 49, 6, 199],⟨areaIndex (4,5,8),true,(26439/250000)⟩⟩,
   .regular ⟨.polynomial 53,[245, 260, 241, 13, 50, 261, 218],⟨areaIndex (4,7,8),true,(3097/31250)⟩⟩, .regular ⟨.polynomial 22,[51, 255, 223, 21, 244, 256, 50],⟨areaIndex (0,4,7),true,(198217/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[49, 238, 229, 11, 231, 239, 44],⟨areaIndex (5,7,8),true,(93939/1000000)⟩⟩, .regular ⟨.polynomial 56,[234, 244, 246, 230, 7, 2, 207],⟨areaIndex (7,8,9),true,(93943/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[259, 258, 0],⟨areaIndex (0,8,9),true,(279943/1000000)⟩⟩, .regular ⟨.polynomial 58,[250, 246, 4],⟨areaIndex (1,4,8),true,(17819/62500)⟩⟩,
   .regular ⟨.polynomial 31,[0, 206, 228],⟨areaIndex (1,8,9),false,(516201/1000000)⟩⟩, .regular ⟨.polynomial 32,[30, 248, 4],⟨areaIndex (1,5,8),true,(72747/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(72747/250000)⟩, ⟨areaIndex (1,8,9),false,(516201/1000000)⟩, ⟨areaIndex (1,4,8),true,(17819/62500)⟩,
   ⟨areaIndex (0,8,9),true,(279943/1000000)⟩, ⟨areaIndex (7,8,9),true,(93943/1000000)⟩, ⟨areaIndex (5,7,8),true,(93939/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(198217/1000000)⟩, ⟨areaIndex (4,7,8),true,(3097/31250)⟩, ⟨areaIndex (4,5,8),true,(26439/250000)⟩,
   ⟨areaIndex (0,4,8),true,(119339/500000)⟩, ⟨areaIndex (1,4,5),true,(62723/500000)⟩, ⟨areaIndex (1,3,8),true,(150187/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 61,[237, 235, 5],⟨areaIndex (3,5,7),true,(279939/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 231, 229],⟨areaIndex (4,5,9),true,(72939/250000)⟩⟩,
   .support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [24, 37] ⟨areaIndex (0,1,9),true,(32041/200000)⟩, .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 48] ⟨areaIndex (0,1,4),true,(31621/200000)⟩,
   .regular ⟨.polynomial 38,[18],⟨areaIndex (1,2,5),true,(54301/500000)⟩⟩, .regular ⟨.polynomial 40,[22],⟨areaIndex (2,3,4),false,(170423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[52, 255, 269, 34, 25, 18, 240],⟨areaIndex (3,7,9),true,(27387/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[53, 256, 270, 35, 30, 258, 237],⟨areaIndex (4,7,9),true,(61793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[222, 0, 270, 14, 286, 26, 266],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[223, 239, 12, 18, 234, 231],⟨areaIndex (0,1,8),false,(129879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[224, 240, 13, 19, 6, 218],⟨areaIndex (1,4,8),false,(498653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[225, 241, 14, 20, 286, 220, 218],⟨areaIndex (1,5,8),false,(11373/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(11373/15625)⟩, ⟨areaIndex (1,4,8),false,(498653/1000000)⟩, ⟨areaIndex (0,1,8),false,(129879/250000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (4,7,9),true,(61793/200000)⟩, ⟨areaIndex (3,7,9),true,(27387/200000)⟩,
   ⟨areaIndex (2,3,4),false,(170423/250000)⟩, ⟨areaIndex (1,2,5),true,(54301/500000)⟩, ⟨areaIndex (0,1,4),true,(31621/200000)⟩,
   ⟨areaIndex (0,1,9),true,(32041/200000)⟩, ⟨areaIndex (4,5,9),true,(72939/250000)⟩, ⟨areaIndex (3,5,7),true,(279939/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[226, 242, 15, 21, 9, 263],⟨areaIndex (1,8,9),true,(118833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[48, 17, 275, 276, 279, 21, 11],⟨areaIndex (4,5,7),true,(132987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[226, 48, 16, 25, 289, 34, 280],⟨areaIndex (0,5,8),true,(22411/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[226, 252, 15, 26, 10, 179],⟨areaIndex (2,5,8),false,(16851/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 23, 265, 269, 273, 27],⟨areaIndex (1,3,7),true,(78721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 24, 266, 270, 275, 33, 43],⟨areaIndex (2,7,9),true,(146551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[7, 25, 267, 271, 227, 43],⟨areaIndex (4,5,7),false,(430347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[227, 249, 6, 21, 15, 42],⟨areaIndex (0,4,8),true,(59779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[228, 250, 7, 22, 17, 234],⟨areaIndex (0,8,9),false,(122841/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[229, 251, 8, 23, 278, 260],⟨areaIndex (3,4,8),true,(50909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[230, 252, 9, 24, 32, 20],⟨areaIndex (4,5,8),true,(13257/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 28, 272, 54, 37, 271, 47],⟨areaIndex (2,3,7),true,(37291/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(37291/200000)⟩, ⟨areaIndex (4,5,8),true,(13257/125000)⟩, ⟨areaIndex (3,4,8),true,(50909/500000)⟩,
   ⟨areaIndex (0,8,9),false,(122841/250000)⟩, ⟨areaIndex (0,4,8),true,(59779/250000)⟩, ⟨areaIndex (4,5,7),false,(430347/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(146551/1000000)⟩, ⟨areaIndex (1,3,7),true,(78721/500000)⟩, ⟨areaIndex (2,5,8),false,(16851/25000)⟩,
   ⟨areaIndex (0,5,8),true,(22411/125000)⟩, ⟨areaIndex (4,5,7),true,(132987/1000000)⟩, ⟨areaIndex (1,8,9),true,(118833/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[188, 23, 267, 0, 19, 280],⟨areaIndex (1,5,7),true,(104679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[189, 24, 268, 1, 19, 188],⟨areaIndex (3,4,7),false,(267281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[190, 25, 269, 2, 190],⟨areaIndex (3,5,7),false,(125509/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 32, 269, 270, 305, 302, 49],⟨areaIndex (0,1,7),true,(122747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 35, 263, 6, 285, 11],⟨areaIndex (1,3,8),true,(75363/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 36, 264, 7, 276, 45, 11],⟨areaIndex (2,8,9),true,(36089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 37, 265, 8, 193, 11],⟨areaIndex (4,5,8),false,(13297/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 36, 266, 268, 279, 7],⟨areaIndex (2,3,8),true,(1631/12500)⟩⟩,
   .regular ⟨.polynomial 0,[295, 39],⟨areaIndex (0,4,9),true,(349477/500000)⟩⟩, .regular ⟨.polynomial 41,[5, 296, 282],⟨areaIndex (0,1,8),true,(308747/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[302, 14, 12],⟨areaIndex (0,3,4),true,(216967/500000)⟩⟩, .regular ⟨.polynomial 43,[303, 20, 272],⟨areaIndex (0,3,5),true,(45661/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(45661/125000)⟩, ⟨areaIndex (0,3,4),true,(216967/500000)⟩, ⟨areaIndex (0,1,8),true,(308747/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(349477/500000)⟩, ⟨areaIndex (2,3,8),true,(1631/12500)⟩, ⟨areaIndex (4,5,8),false,(13297/40000)⟩,
   ⟨areaIndex (2,8,9),true,(36089/250000)⟩, ⟨areaIndex (1,3,8),true,(75363/500000)⟩, ⟨areaIndex (0,1,7),true,(122747/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(125509/200000)⟩, ⟨areaIndex (3,4,7),false,(267281/500000)⟩, ⟨areaIndex (1,5,7),true,(104679/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[305, 298, 29],⟨areaIndex (0,3,9),true,(64587/200000)⟩⟩, .regular ⟨.polynomial 45,[28, 290, 282],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[283, 281, 24],⟨areaIndex (2,4,5),true,(318987/1000000)⟩⟩, .regular ⟨.polynomial 48,[283, 9, 269],⟨areaIndex (2,4,9),true,(82589/250000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 270, 268],⟨areaIndex (4,5,9),true,(36507/125000)⟩⟩, .regular ⟨.polynomial 8,[3, 53, 299, 298, 249],⟨areaIndex (1,2,3),true,(108923/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[299, 291, 13, 295, 31],⟨areaIndex (1,3,7),true,(157543/1000000)⟩⟩, .regular ⟨.polynomial 59,[1, 282, 300, 290, 37],⟨areaIndex (1,3,9),true,(54769/500000)⟩⟩,
   .regular ⟨.polynomial 51,[301, 279, 1, 22, 18],⟨areaIndex (1,3,8),true,(30149/200000)⟩⟩, .regular ⟨.polynomial 10,[41, 4, 311, 296, 259],⟨areaIndex (1,4,5),true,(25159/200000)⟩⟩,
   .regular ⟨.polynomial 11,[42, 276, 13, 48, 254],⟨areaIndex (0,4,8),true,(239267/1000000)⟩⟩, .regular ⟨.polynomial 52,[1, 277, 49, 6, 255],⟨areaIndex (4,5,8),true,(26547/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(26547/250000)⟩, ⟨areaIndex (0,4,8),true,(239267/1000000)⟩, ⟨areaIndex (1,4,5),true,(25159/200000)⟩,
   ⟨areaIndex (1,3,8),true,(30149/200000)⟩, ⟨areaIndex (1,3,9),true,(54769/500000)⟩, ⟨areaIndex (1,3,7),true,(157543/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108923/1000000)⟩, ⟨areaIndex (4,5,9),true,(36507/125000)⟩, ⟨areaIndex (2,4,9),true,(82589/250000)⟩,
   ⟨areaIndex (2,4,5),true,(318987/1000000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,3,9),true,(64587/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 53,[301, 316, 297, 13, 50, 317, 274],⟨areaIndex (4,7,8),true,(3971/40000)⟩⟩, .regular ⟨.polynomial 22,[51, 311, 279, 21, 300, 312, 50],⟨areaIndex (0,4,7),true,(12407/62500)⟩⟩,
   .regular ⟨.polynomial 60,[49, 294, 285, 11, 287, 295, 44],⟨areaIndex (5,7,8),true,(23599/250000)⟩⟩, .regular ⟨.polynomial 56,[290, 300, 302, 286, 7, 2, 263],⟨areaIndex (7,8,9),true,(47/500)⟩⟩,
   .regular ⟨.polynomial 57,[315, 314, 0],⟨areaIndex (0,8,9),true,(7/25)⟩⟩, .regular ⟨.polynomial 58,[306, 302, 4],⟨areaIndex (1,4,8),true,(11411/40000)⟩⟩,
   .regular ⟨.polynomial 32,[29, 303, 3],⟨areaIndex (1,5,8),true,(11683/40000)⟩⟩, .regular ⟨.polynomial 61,[292, 290, 4],⟨areaIndex (3,5,7),true,(70099/250000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 286, 284],⟨areaIndex (4,5,9),true,(73047/250000)⟩⟩, .support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [23, 36] ⟨areaIndex (0,1,9),true,(3209/20000)⟩,
   .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 47] ⟨areaIndex (0,1,4),true,(633/4000)⟩, .regular ⟨.polynomial 38,[17],⟨areaIndex (1,2,5),true,(108923/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(108923/1000000)⟩, ⟨areaIndex (0,1,4),true,(633/4000)⟩, ⟨areaIndex (0,1,9),true,(3209/20000)⟩,
   ⟨areaIndex (4,5,9),true,(73047/250000)⟩, ⟨areaIndex (3,5,7),true,(70099/250000)⟩, ⟨areaIndex (1,5,8),true,(11683/40000)⟩,
   ⟨areaIndex (1,4,8),true,(11411/40000)⟩, ⟨areaIndex (0,8,9),true,(7/25)⟩, ⟨areaIndex (7,8,9),true,(47/500)⟩,
   ⟨areaIndex (5,7,8),true,(23599/250000)⟩, ⟨areaIndex (0,4,7),true,(12407/62500)⟩, ⟨areaIndex (4,7,8),true,(3971/40000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[21],⟨areaIndex (2,3,4),false,(681013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[51, 310, 324, 33, 24, 17, 295],⟨areaIndex (3,7,9),true,(137121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[52, 311, 325, 34, 29, 313, 292],⟨areaIndex (4,7,9),true,(15453/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[277, 0, 325, 13, 341, 25, 321],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[278, 294, 11, 17, 289, 286],⟨areaIndex (0,1,8),false,(519509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[279, 295, 12, 18, 6, 273],⟨areaIndex (1,4,8),false,(24929/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[280, 296, 13, 19, 341, 275, 273],⟨areaIndex (1,5,8),false,(90981/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[281, 297, 14, 20, 9, 318],⟨areaIndex (1,8,9),true,(237737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[47, 16, 330, 331, 334, 20, 11],⟨areaIndex (4,5,7),true,(33299/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[281, 47, 15, 24, 344, 33, 335],⟨areaIndex (0,5,8),true,(179857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[281, 307, 15, 25, 10, 234],⟨areaIndex (2,5,8),false,(673499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 22, 320, 324, 328, 26],⟨areaIndex (1,3,7),true,(15757/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(15757/100000)⟩, ⟨areaIndex (2,5,8),false,(673499/1000000)⟩, ⟨areaIndex (0,5,8),true,(179857/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(33299/250000)⟩, ⟨areaIndex (1,8,9),true,(237737/1000000)⟩, ⟨areaIndex (1,5,8),false,(90981/125000)⟩,
   ⟨areaIndex (1,4,8),false,(24929/50000)⟩, ⟨areaIndex (0,1,8),false,(519509/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (4,7,9),true,(15453/50000)⟩, ⟨areaIndex (3,7,9),true,(137121/1000000)⟩, ⟨areaIndex (2,3,4),false,(681013/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 23, 321, 325, 330, 32, 42],⟨areaIndex (2,7,9),true,(146853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[7, 24, 322, 326, 282, 42],⟨areaIndex (4,5,7),false,(430171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[282, 304, 6, 20, 15, 41],⟨areaIndex (0,4,8),true,(29927/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[283, 305, 7, 21, 17, 289],⟨areaIndex (0,8,9),false,(49117/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[284, 306, 8, 22, 333, 315],⟨areaIndex (3,4,8),true,(25459/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[285, 307, 9, 23, 31, 20],⟨areaIndex (4,5,8),true,(53143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 27, 327, 53, 36, 326, 46],⟨areaIndex (2,3,7),true,(9339/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[243, 23, 322, 0, 19, 335],⟨areaIndex (1,5,7),true,(104833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[244, 24, 323, 1, 19, 243],⟨areaIndex (3,4,7),false,(266979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[245, 25, 324, 2, 245],⟨areaIndex (3,5,7),false,(31361/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 31, 324, 325, 360, 357, 48],⟨areaIndex (0,1,7),true,(122791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 34, 318, 6, 340, 11],⟨areaIndex (1,3,8),true,(75463/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(75463/500000)⟩, ⟨areaIndex (0,1,7),true,(122791/1000000)⟩, ⟨areaIndex (3,5,7),false,(31361/50000)⟩,
   ⟨areaIndex (3,4,7),false,(266979/500000)⟩, ⟨areaIndex (1,5,7),true,(104833/1000000)⟩, ⟨areaIndex (2,3,7),true,(9339/50000)⟩,
   ⟨areaIndex (4,5,8),true,(53143/500000)⟩, ⟨areaIndex (3,4,8),true,(25459/250000)⟩, ⟨areaIndex (0,8,9),false,(49117/100000)⟩,
   ⟨areaIndex (0,4,8),true,(29927/125000)⟩, ⟨areaIndex (4,5,7),false,(430171/1000000)⟩, ⟨areaIndex (2,7,9),true,(146853/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 35, 319, 7, 331, 44, 11],⟨areaIndex (2,8,9),true,(144611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 36, 320, 8, 248, 11],⟨areaIndex (4,5,8),false,(166081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 35, 321, 323, 334, 7],⟨areaIndex (2,3,8),true,(32649/250000)⟩⟩, .regular ⟨.polynomial 0,[350, 38],⟨areaIndex (0,4,9),true,(5593/8000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 351, 337],⟨areaIndex (0,1,8),true,(308791/1000000)⟩⟩, .regular ⟨.polynomial 42,[357, 14, 12],⟨areaIndex (0,3,4),true,(108563/250000)⟩⟩,
   .regular ⟨.polynomial 43,[358, 20, 327],⟨areaIndex (0,3,5),true,(365857/1000000)⟩⟩, .regular ⟨.polynomial 44,[360, 353, 29],⟨areaIndex (0,3,9),true,(323121/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[28, 345, 337],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 47,[338, 336, 24],⟨areaIndex (2,4,5),true,(79799/250000)⟩⟩,
   .regular ⟨.polynomial 48,[338, 9, 324],⟨areaIndex (2,4,9),true,(330611/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 325, 323],⟨areaIndex (4,5,9),true,(146143/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(146143/500000)⟩, ⟨areaIndex (2,4,9),true,(330611/1000000)⟩, ⟨areaIndex (2,4,5),true,(79799/250000)⟩,
   ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,3,9),true,(323121/1000000)⟩, ⟨areaIndex (0,3,5),true,(365857/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(108563/250000)⟩, ⟨areaIndex (0,1,8),true,(308791/1000000)⟩, ⟨areaIndex (0,4,9),true,(5593/8000)⟩,
   ⟨areaIndex (2,3,8),true,(32649/250000)⟩, ⟨areaIndex (4,5,8),false,(166081/500000)⟩, ⟨areaIndex (2,8,9),true,(144611/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 8,[3, 52, 354, 353, 304],⟨areaIndex (1,2,3),true,(54517/500000)⟩⟩, .regular ⟨.polynomial 50,[354, 346, 13, 350, 31],⟨areaIndex (1,3,7),true,(157603/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[1, 337, 355, 345, 37],⟨areaIndex (1,3,9),true,(109663/1000000)⟩⟩, .regular ⟨.polynomial 51,[356, 334, 1, 22, 18],⟨areaIndex (1,3,8),true,(37733/250000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 4, 366, 351, 314],⟨areaIndex (1,4,5),true,(25177/200000)⟩⟩, .regular ⟨.polynomial 11,[42, 331, 13, 47, 309],⟨areaIndex (0,4,8),true,(239471/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 332, 48, 6, 310],⟨areaIndex (4,5,8),true,(106327/1000000)⟩⟩, .regular ⟨.polynomial 53,[356, 371, 352, 13, 49, 372, 329],⟨areaIndex (4,7,8),true,(19867/200000)⟩⟩,
   .regular ⟨.polynomial 60,[48, 348, 339, 10, 341, 349, 43],⟨areaIndex (5,7,8),true,(94581/1000000)⟩⟩, .regular ⟨.polynomial 56,[344, 354, 356, 340, 6, 1, 317],⟨areaIndex (7,8,9),true,(47011/500000)⟩⟩,
   .regular ⟨.polynomial 57,[369, 368, 0],⟨areaIndex (0,8,9),true,(140011/500000)⟩⟩, .regular ⟨.polynomial 58,[360, 356, 3],⟨areaIndex (1,4,8),true,(57067/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(57067/200000)⟩, ⟨areaIndex (0,8,9),true,(140011/500000)⟩, ⟨areaIndex (7,8,9),true,(47011/500000)⟩,
   ⟨areaIndex (5,7,8),true,(94581/1000000)⟩, ⟨areaIndex (4,7,8),true,(19867/200000)⟩, ⟨areaIndex (4,5,8),true,(106327/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(239471/1000000)⟩, ⟨areaIndex (1,4,5),true,(25177/200000)⟩, ⟨areaIndex (1,3,8),true,(37733/250000)⟩,
   ⟨areaIndex (1,3,9),true,(109663/1000000)⟩, ⟨areaIndex (1,3,7),true,(157603/1000000)⟩, ⟨areaIndex (1,2,3),true,(54517/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 32,[28, 357, 3],⟨areaIndex (1,5,8),true,(146207/500000)⟩⟩, .regular ⟨.polynomial 61,[346, 344, 4],⟨areaIndex (3,5,7),true,(280581/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 340, 338],⟨areaIndex (4,5,9),true,(292327/1000000)⟩⟩, .support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [22, 35] ⟨areaIndex (0,1,9),true,(40133/250000)⟩,
   .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 46] ⟨areaIndex (0,1,4),true,(31659/200000)⟩, .regular ⟨.polynomial 38,[16],⟨areaIndex (1,2,5),true,(54517/500000)⟩⟩,
   .regular ⟨.polynomial 40,[20],⟨areaIndex (2,3,4),false,(170201/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[50, 364, 378, 32, 23, 16, 349],⟨areaIndex (3,7,9),true,(68589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[330, 346, 9, 14, 341, 338],⟨areaIndex (0,1,8),false,(259753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[331, 347, 10, 15, 4, 325],⟨areaIndex (1,4,8),false,(62319/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[332, 348, 11, 16, 393, 327, 325],⟨areaIndex (1,5,8),false,(727839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[333, 349, 12, 17, 7, 370],⟨areaIndex (1,8,9),true,(237763/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(237763/1000000)⟩, ⟨areaIndex (1,5,8),false,(727839/1000000)⟩, ⟨areaIndex (1,4,8),false,(62319/125000)⟩,
   ⟨areaIndex (0,1,8),false,(259753/500000)⟩, ⟨areaIndex (3,7,9),true,(68589/500000)⟩, ⟨areaIndex (2,3,4),false,(170201/250000)⟩,
   ⟨areaIndex (1,2,5),true,(54517/500000)⟩, ⟨areaIndex (0,1,4),true,(31659/200000)⟩, ⟨areaIndex (0,1,9),true,(40133/250000)⟩,
   ⟨areaIndex (4,5,9),true,(292327/1000000)⟩, ⟨areaIndex (3,5,7),true,(280581/1000000)⟩, ⟨areaIndex (1,5,8),true,(146207/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[44, 14, 382, 383, 386, 17, 9],⟨areaIndex (4,5,7),true,(8329/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[333, 44, 13, 21, 396, 30, 387],⟨areaIndex (0,5,8),true,(180057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[333, 359, 13, 22, 8, 286],⟨areaIndex (2,5,8),false,(673317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 19, 372, 376, 380, 23],⟨areaIndex (1,3,7),true,(157613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 20, 373, 377, 382, 29, 39],⟨areaIndex (2,7,9),true,(146951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[7, 21, 374, 378, 334, 39],⟨areaIndex (4,5,7),false,(430113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[334, 356, 6, 18, 13, 38],⟨areaIndex (0,4,8),true,(119761/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[335, 357, 7, 19, 15, 341],⟨areaIndex (0,8,9),false,(245551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[336, 358, 8, 20, 385, 367],⟨areaIndex (3,4,8),true,(50921/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[337, 359, 9, 21, 28, 18],⟨areaIndex (4,5,8),true,(2659/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 25, 379, 50, 33, 378, 43],⟨areaIndex (2,3,7),true,(186883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[295, 21, 374, 0, 17, 387],⟨areaIndex (1,5,7),true,(104889/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(104889/1000000)⟩, ⟨areaIndex (2,3,7),true,(186883/1000000)⟩, ⟨areaIndex (4,5,8),true,(2659/25000)⟩,
   ⟨areaIndex (3,4,8),true,(50921/500000)⟩, ⟨areaIndex (0,8,9),false,(245551/500000)⟩, ⟨areaIndex (0,4,8),true,(119761/500000)⟩,
   ⟨areaIndex (4,5,7),false,(430113/1000000)⟩, ⟨areaIndex (2,7,9),true,(146951/1000000)⟩, ⟨areaIndex (1,3,7),true,(157613/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(673317/1000000)⟩, ⟨areaIndex (0,5,8),true,(180057/1000000)⟩, ⟨areaIndex (4,5,7),true,(8329/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[296, 22, 375, 1, 17, 295],⟨areaIndex (3,4,7),false,(533771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[297, 23, 376, 2, 297],⟨areaIndex (3,5,7),false,(627117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 29, 376, 377, 412, 409, 45],⟨areaIndex (0,1,7),true,(24561/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 31, 370, 6, 392, 11],⟨areaIndex (1,3,8),true,(150989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 32, 371, 7, 383, 41, 11],⟨areaIndex (2,8,9),true,(144693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 33, 372, 8, 300, 11],⟨areaIndex (4,5,8),false,(332077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 33, 373, 375, 386, 7],⟨areaIndex (2,3,8),true,(16329/125000)⟩⟩, .regular ⟨.polynomial 0,[402, 35],⟨areaIndex (0,4,9),true,(139837/200000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 403, 389],⟨areaIndex (0,1,8),true,(61761/200000)⟩⟩, .regular ⟨.polynomial 42,[409, 14, 12],⟨areaIndex (0,3,4),true,(108591/250000)⟩⟩,
   .regular ⟨.polynomial 43,[410, 20, 379],⟨areaIndex (0,3,5),true,(366057/1000000)⟩⟩, .regular ⟨.polynomial 44,[412, 405, 27],⟨areaIndex (0,3,9),true,(161589/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(161589/500000)⟩, ⟨areaIndex (0,3,5),true,(366057/1000000)⟩, ⟨areaIndex (0,3,4),true,(108591/250000)⟩,
   ⟨areaIndex (0,1,8),true,(61761/200000)⟩, ⟨areaIndex (0,4,9),true,(139837/200000)⟩, ⟨areaIndex (2,3,8),true,(16329/125000)⟩,
   ⟨areaIndex (4,5,8),false,(332077/1000000)⟩, ⟨areaIndex (2,8,9),true,(144693/1000000)⟩, ⟨areaIndex (1,3,8),true,(150989/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24561/200000)⟩, ⟨areaIndex (3,5,7),false,(627117/1000000)⟩, ⟨areaIndex (3,4,7),false,(533771/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 47,[389, 387, 23],⟨areaIndex (2,4,5),true,(9977/31250)⟩⟩, .regular ⟨.polynomial 48,[389, 8, 375],⟨areaIndex (2,4,9),true,(330693/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 376, 374],⟨areaIndex (4,5,9),true,(7309/25000)⟩⟩, .regular ⟨.polynomial 8,[54, 48, 405, 404, 355],⟨areaIndex (1,2,3),true,(27269/250000)⟩⟩,
   .regular ⟨.polynomial 50,[405, 397, 12, 401, 30],⟨areaIndex (1,3,7),true,(19703/125000)⟩⟩, .regular ⟨.polynomial 59,[1, 388, 406, 396, 34],⟨areaIndex (1,3,9),true,(54851/500000)⟩⟩,
   .regular ⟨.polynomial 51,[407, 385, 1, 21, 17],⟨areaIndex (1,3,8),true,(150991/1000000)⟩⟩, .regular ⟨.polynomial 10,[38, 4, 417, 402, 365],⟨areaIndex (1,4,5),true,(125913/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[39, 382, 12, 44, 360],⟨areaIndex (0,4,8),true,(239541/1000000)⟩⟩, .regular ⟨.polynomial 52,[1, 383, 45, 6, 361],⟨areaIndex (4,5,8),true,(106373/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[407, 422, 403, 12, 46, 423, 380],⟨areaIndex (4,7,8),true,(24839/250000)⟩⟩, .regular ⟨.polynomial 60,[45, 399, 390, 10, 392, 400, 40],⟨areaIndex (5,7,8),true,(23661/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(23661/250000)⟩, ⟨areaIndex (4,7,8),true,(24839/250000)⟩, ⟨areaIndex (4,5,8),true,(106373/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(239541/1000000)⟩, ⟨areaIndex (1,4,5),true,(125913/1000000)⟩, ⟨areaIndex (1,3,8),true,(150991/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(54851/500000)⟩, ⟨areaIndex (1,3,7),true,(19703/125000)⟩, ⟨areaIndex (1,2,3),true,(27269/250000)⟩,
   ⟨areaIndex (4,5,9),true,(7309/25000)⟩, ⟨areaIndex (2,4,9),true,(330693/1000000)⟩, ⟨areaIndex (2,4,5),true,(9977/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 56,[395, 405, 407, 391, 6, 1, 368],⟨areaIndex (7,8,9),true,(23507/250000)⟩⟩, .regular ⟨.polynomial 57,[420, 419, 0],⟨areaIndex (0,8,9),true,(70007/250000)⟩⟩,
   .regular ⟨.polynomial 58,[411, 407, 3],⟨areaIndex (1,4,8),true,(71339/250000)⟩⟩, .regular ⟨.polynomial 32,[27, 408, 3],⟨areaIndex (1,5,8),true,(292533/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[397, 395, 4],⟨areaIndex (3,5,7),true,(70161/250000)⟩⟩, .regular ⟨.polynomial 35,[7, 391, 389],⟨areaIndex (4,5,9),true,(292373/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 34] ⟨areaIndex (0,1,9),true,(160559/1000000)⟩, .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 45] ⟨areaIndex (0,1,4),true,(158311/1000000)⟩,
   .regular ⟨.polynomial 38,[16],⟨areaIndex (1,2,5),true,(27269/250000)⟩⟩, .regular ⟨.polynomial 40,[20],⟨areaIndex (2,3,4),false,(21273/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[49, 415, 429, 31, 22, 16, 400],⟨areaIndex (3,7,9),true,(27439/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[381, 397, 9, 14, 392, 389],⟨areaIndex (0,1,8),false,(103901/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(103901/200000)⟩, ⟨areaIndex (3,7,9),true,(27439/200000)⟩, ⟨areaIndex (2,3,4),false,(21273/31250)⟩,
   ⟨areaIndex (1,2,5),true,(27269/250000)⟩, ⟨areaIndex (0,1,4),true,(158311/1000000)⟩, ⟨areaIndex (0,1,9),true,(160559/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(292373/1000000)⟩, ⟨areaIndex (3,5,7),true,(70161/250000)⟩, ⟨areaIndex (1,5,8),true,(292533/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(71339/250000)⟩, ⟨areaIndex (0,8,9),true,(70007/250000)⟩, ⟨areaIndex (7,8,9),true,(23507/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[382, 398, 10, 15, 4, 376],⟨areaIndex (1,4,8),false,(99709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[383, 399, 11, 16, 444, 378, 376],⟨areaIndex (1,5,8),false,(727837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[384, 400, 12, 17, 7, 421],⟨areaIndex (1,8,9),true,(237771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[43, 14, 433, 434, 437, 17, 9],⟨areaIndex (4,5,7),true,(133287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[384, 43, 13, 21, 447, 29, 438],⟨areaIndex (0,5,8),true,(180127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[384, 410, 13, 22, 8, 337],⟨areaIndex (2,5,8),false,(673259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 19, 423, 427, 431, 23],⟨areaIndex (1,3,7),true,(157627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 20, 424, 428, 433, 29, 38],⟨areaIndex (2,7,9),true,(73491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[7, 21, 425, 429, 385, 38],⟨areaIndex (4,5,7),false,(86019/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[385, 407, 6, 18, 13, 37],⟨areaIndex (0,4,8),true,(239559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[386, 408, 7, 19, 15, 392],⟨areaIndex (0,8,9),false,(491079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[387, 409, 8, 20, 436, 418],⟨areaIndex (3,4,8),true,(25461/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(25461/250000)⟩, ⟨areaIndex (0,8,9),false,(491079/1000000)⟩, ⟨areaIndex (0,4,8),true,(239559/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(86019/200000)⟩, ⟨areaIndex (2,7,9),true,(73491/500000)⟩, ⟨areaIndex (1,3,7),true,(157627/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(673259/1000000)⟩, ⟨areaIndex (0,5,8),true,(180127/1000000)⟩, ⟨areaIndex (4,5,7),true,(133287/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(237771/1000000)⟩, ⟨areaIndex (1,5,8),false,(727837/1000000)⟩, ⟨areaIndex (1,4,8),false,(99709/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[388, 410, 9, 21, 28, 18],⟨areaIndex (4,5,8),true,(6649/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 25, 430, 49, 33, 429, 42],⟨areaIndex (2,3,7),true,(186921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[346, 21, 425, 0, 17, 438],⟨areaIndex (1,5,7),true,(10491/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[347, 22, 426, 1, 17, 346],⟨areaIndex (3,4,7),false,(133427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[348, 23, 427, 2, 348],⟨areaIndex (3,5,7),false,(627079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 29, 427, 428, 463, 460, 44],⟨areaIndex (0,1,7),true,(12281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 31, 421, 6, 443, 11],⟨areaIndex (1,3,8),true,(15101/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 32, 422, 7, 434, 41, 11],⟨areaIndex (2,8,9),true,(144719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 33, 423, 8, 351, 11],⟨areaIndex (4,5,8),false,(332049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 33, 424, 426, 437, 7],⟨areaIndex (2,3,8),true,(65323/500000)⟩⟩,
   .regular ⟨.polynomial 0,[453, 35],⟨areaIndex (0,4,9),true,(349603/500000)⟩⟩, .regular ⟨.polynomial 41,[5, 454, 440],⟨areaIndex (0,1,8),true,(30881/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(30881/100000)⟩, ⟨areaIndex (0,4,9),true,(349603/500000)⟩, ⟨areaIndex (2,3,8),true,(65323/500000)⟩,
   ⟨areaIndex (4,5,8),false,(332049/1000000)⟩, ⟨areaIndex (2,8,9),true,(144719/1000000)⟩, ⟨areaIndex (1,3,8),true,(15101/100000)⟩,
   ⟨areaIndex (0,1,7),true,(12281/100000)⟩, ⟨areaIndex (3,5,7),false,(627079/1000000)⟩, ⟨areaIndex (3,4,7),false,(133427/250000)⟩,
   ⟨areaIndex (1,5,7),true,(10491/100000)⟩, ⟨areaIndex (2,3,7),true,(186921/1000000)⟩, ⟨areaIndex (4,5,8),true,(6649/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 42,[460, 14, 12],⟨areaIndex (0,3,4),true,(434403/1000000)⟩⟩, .regular ⟨.polynomial 43,[461, 20, 430],⟨areaIndex (0,3,5),true,(366127/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[463, 456, 27],⟨areaIndex (0,3,9),true,(64639/200000)⟩⟩, .regular ⟨.polynomial 47,[440, 438, 23],⟨areaIndex (2,4,5),true,(319287/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[440, 8, 426],⟨areaIndex (2,4,9),true,(330719/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 427, 425],⟨areaIndex (4,5,9),true,(9137/31250)⟩⟩,
   .regular ⟨.polynomial 8,[105, 48, 456, 455, 406],⟨areaIndex (1,2,3),true,(109089/1000000)⟩⟩, .regular ⟨.polynomial 59,[0, 438, 456, 446, 33],⟨areaIndex (1,3,9),true,(21943/200000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 2, 466, 451, 414],⟨areaIndex (1,4,5),true,(125923/1000000)⟩⟩, .regular ⟨.polynomial 11,[37, 431, 10, 42, 409],⟨areaIndex (0,4,8),true,(119783/500000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 432, 43, 4, 410],⟨areaIndex (4,5,8),true,(106389/1000000)⟩⟩, .regular ⟨.polynomial 53,[456, 471, 452, 10, 44, 472, 429],⟨areaIndex (4,7,8),true,(99363/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99363/1000000)⟩, ⟨areaIndex (4,5,8),true,(106389/1000000)⟩, ⟨areaIndex (0,4,8),true,(119783/500000)⟩,
   ⟨areaIndex (1,4,5),true,(125923/1000000)⟩, ⟨areaIndex (1,3,9),true,(21943/200000)⟩, ⟨areaIndex (1,2,3),true,(109089/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(9137/31250)⟩, ⟨areaIndex (2,4,9),true,(330719/1000000)⟩, ⟨areaIndex (2,4,5),true,(319287/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(64639/200000)⟩, ⟨areaIndex (0,3,5),true,(366127/1000000)⟩, ⟨areaIndex (0,3,4),true,(434403/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 60,[43, 448, 439, 8, 441, 449, 38],⟨areaIndex (5,7,8),true,(47333/500000)⟩⟩, .regular ⟨.polynomial 56,[444, 454, 456, 440, 5, 1, 417],⟨areaIndex (7,8,9),true,(94031/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[469, 468, 0],⟨areaIndex (0,8,9),true,(280031/1000000)⟩⟩, .regular ⟨.polynomial 58,[460, 456, 3],⟨areaIndex (1,4,8),true,(285363/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 416, 438],⟨areaIndex (1,8,9),false,(257971/500000)⟩⟩, .regular ⟨.polynomial 32,[26, 458, 4],⟨areaIndex (1,5,8),true,(9143/31250)⟩⟩,
   .regular ⟨.polynomial 61,[447, 445, 5],⟨areaIndex (3,5,7),true,(140333/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 441, 439],⟨areaIndex (4,5,9),true,(292389/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 33] ⟨areaIndex (0,1,9),true,(160569/1000000)⟩, .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 44] ⟨areaIndex (0,1,4),true,(31663/200000)⟩,
   .regular ⟨.polynomial 38,[15],⟨areaIndex (1,2,5),true,(109089/1000000)⟩⟩, .regular ⟨.polynomial 40,[19],⟨areaIndex (2,3,4),false,(680713/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(680713/1000000)⟩, ⟨areaIndex (1,2,5),true,(109089/1000000)⟩, ⟨areaIndex (0,1,4),true,(31663/200000)⟩,
   ⟨areaIndex (0,1,9),true,(160569/1000000)⟩, ⟨areaIndex (4,5,9),true,(292389/1000000)⟩, ⟨areaIndex (3,5,7),true,(140333/500000)⟩,
   ⟨areaIndex (1,5,8),true,(9143/31250)⟩, ⟨areaIndex (1,8,9),false,(257971/500000)⟩, ⟨areaIndex (1,4,8),true,(285363/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(280031/1000000)⟩, ⟨areaIndex (7,8,9),true,(94031/1000000)⟩, ⟨areaIndex (5,7,8),true,(47333/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[48, 465, 479, 30, 21, 16, 450],⟨areaIndex (3,7,9),true,(343/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[431, 447, 10, 15, 3, 425],⟨areaIndex (1,4,8),false,(498541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[432, 448, 11, 16, 493, 427, 425],⟨areaIndex (1,5,8),false,(145567/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[433, 449, 12, 17, 6, 470],⟨areaIndex (1,8,9),true,(118887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[41, 14, 482, 483, 486, 17, 8],⟨areaIndex (4,5,7),true,(26659/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[433, 41, 13, 34, 496, 27, 487],⟨areaIndex (0,5,8),true,(180151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[433, 459, 12, 35, 7, 386],⟨areaIndex (2,5,8),false,(16831/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 19, 472, 476, 480, 36],⟨areaIndex (1,3,7),true,(157631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 20, 473, 477, 482, 27, 36],⟨areaIndex (2,7,9),true,(146993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[7, 21, 474, 478, 434, 36],⟨areaIndex (4,5,7),false,(430089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[434, 456, 6, 18, 12, 35],⟨areaIndex (0,4,8),true,(59893/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[435, 457, 7, 19, 14, 441],⟨areaIndex (0,8,9),false,(491071/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(491071/1000000)⟩, ⟨areaIndex (0,4,8),true,(59893/250000)⟩, ⟨areaIndex (4,5,7),false,(430089/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(146993/1000000)⟩, ⟨areaIndex (1,3,7),true,(157631/1000000)⟩, ⟨areaIndex (2,5,8),false,(16831/25000)⟩,
   ⟨areaIndex (0,5,8),true,(180151/1000000)⟩, ⟨areaIndex (4,5,7),true,(26659/200000)⟩, ⟨areaIndex (1,8,9),true,(118887/500000)⟩,
   ⟨areaIndex (1,5,8),false,(145567/200000)⟩, ⟨areaIndex (1,4,8),false,(498541/1000000)⟩, ⟨areaIndex (3,7,9),true,(343/2500)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[436, 458, 8, 20, 485, 467],⟨areaIndex (3,4,8),true,(20369/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[437, 459, 9, 21, 28, 17],⟨areaIndex (4,5,8),true,(106393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 25, 479, 47, 31, 478, 40],⟨areaIndex (2,3,7),true,(186933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[395, 20, 474, 0, 16, 487],⟨areaIndex (1,5,7),true,(26229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[396, 21, 475, 1, 16, 395],⟨areaIndex (3,4,7),false,(66711/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[397, 22, 476, 2, 397],⟨areaIndex (3,5,7),false,(627067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 29, 476, 477, 512, 509, 42],⟨areaIndex (0,1,7),true,(122811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 31, 470, 6, 492, 11],⟨areaIndex (1,3,8),true,(18877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 32, 471, 7, 483, 39, 11],⟨areaIndex (2,8,9),true,(18091/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 33, 472, 8, 400, 11],⟨areaIndex (4,5,8),false,(332039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 33, 473, 475, 486, 7],⟨areaIndex (2,3,8),true,(2613/20000)⟩⟩, .regular ⟨.polynomial 0,[502, 35],⟨areaIndex (0,4,9),true,(699213/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(699213/1000000)⟩, ⟨areaIndex (2,3,8),true,(2613/20000)⟩, ⟨areaIndex (4,5,8),false,(332039/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(18091/125000)⟩, ⟨areaIndex (1,3,8),true,(18877/125000)⟩, ⟨areaIndex (0,1,7),true,(122811/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(627067/1000000)⟩, ⟨areaIndex (3,4,7),false,(66711/125000)⟩, ⟨areaIndex (1,5,7),true,(26229/250000)⟩,
   ⟨areaIndex (2,3,7),true,(186933/1000000)⟩, ⟨areaIndex (4,5,8),true,(106393/1000000)⟩, ⟨areaIndex (3,4,8),true,(20369/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 41,[5, 503, 489],⟨areaIndex (0,1,8),true,(308811/1000000)⟩⟩, .regular ⟨.polynomial 42,[509, 14, 12],⟨areaIndex (0,3,4),true,(434417/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[510, 20, 479],⟨areaIndex (0,3,5),true,(366151/1000000)⟩⟩, .regular ⟨.polynomial 44,[512, 505, 26],⟨areaIndex (0,3,9),true,(202/625)⟩⟩,
   .regular ⟨.polynomial 47,[489, 487, 23],⟨areaIndex (2,4,5),true,(63859/200000)⟩⟩, .regular ⟨.polynomial 48,[489, 8, 475],⟨areaIndex (2,4,9),true,(41341/125000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 476, 474],⟨areaIndex (4,5,9),true,(292393/1000000)⟩⟩, .regular ⟨.polynomial 8,[154, 47, 505, 504, 455],⟨areaIndex (1,2,3),true,(54547/500000)⟩⟩,
   .regular ⟨.polynomial 50,[505, 497, 12, 501, 30],⟨areaIndex (1,3,7),true,(2463/15625)⟩⟩, .regular ⟨.polynomial 59,[1, 488, 506, 496, 33],⟨areaIndex (1,3,9),true,(109719/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[507, 485, 1, 21, 17],⟨areaIndex (1,3,8),true,(151017/1000000)⟩⟩, .regular ⟨.polynomial 10,[37, 4, 517, 502, 465],⟨areaIndex (1,4,5),true,(62963/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(62963/500000)⟩, ⟨areaIndex (1,3,8),true,(151017/1000000)⟩, ⟨areaIndex (1,3,9),true,(109719/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(2463/15625)⟩, ⟨areaIndex (1,2,3),true,(54547/500000)⟩, ⟨areaIndex (4,5,9),true,(292393/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(41341/125000)⟩, ⟨areaIndex (2,4,5),true,(63859/200000)⟩, ⟨areaIndex (0,3,9),true,(202/625)⟩,
   ⟨areaIndex (0,3,5),true,(366151/1000000)⟩, ⟨areaIndex (0,3,4),true,(434417/1000000)⟩, ⟨areaIndex (0,1,8),true,(308811/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 11,[38, 482, 12, 44, 460],⟨areaIndex (0,4,8),true,(119787/500000)⟩⟩, .regular ⟨.polynomial 52,[1, 483, 45, 6, 461],⟨areaIndex (4,5,8),true,(53197/500000)⟩⟩,
   .regular ⟨.polynomial 53,[507, 522, 503, 12, 46, 523, 480],⟨areaIndex (4,7,8),true,(49683/500000)⟩⟩, .regular ⟨.polynomial 22,[47, 517, 485, 20, 506, 518, 46],⟨areaIndex (0,4,7),true,(198669/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[45, 500, 491, 11, 493, 501, 40],⟨areaIndex (5,7,8),true,(94673/1000000)⟩⟩, .regular ⟨.polynomial 56,[496, 506, 508, 492, 7, 2, 469],⟨areaIndex (7,8,9),true,(5877/62500)⟩⟩,
   .regular ⟨.polynomial 57,[521, 520, 0],⟨areaIndex (0,8,9),true,(8751/31250)⟩⟩, .regular ⟨.polynomial 58,[512, 508, 4],⟨areaIndex (1,4,8),true,(142683/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 468, 490],⟨areaIndex (1,8,9),false,(515939/1000000)⟩⟩, .regular ⟨.polynomial 32,[29, 510, 4],⟨areaIndex (1,5,8),true,(292589/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[33, 497, 7],⟨areaIndex (3,4,7),true,(294211/1000000)⟩⟩, .regular ⟨.polynomial 61,[500, 498, 6],⟨areaIndex (3,5,7),true,(280673/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(280673/1000000)⟩, ⟨areaIndex (3,4,7),true,(294211/1000000)⟩, ⟨areaIndex (1,5,8),true,(292589/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(515939/1000000)⟩, ⟨areaIndex (1,4,8),true,(142683/500000)⟩, ⟨areaIndex (0,8,9),true,(8751/31250)⟩,
   ⟨areaIndex (7,8,9),true,(5877/62500)⟩, ⟨areaIndex (5,7,8),true,(94673/1000000)⟩, ⟨areaIndex (0,4,7),true,(198669/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(49683/500000)⟩, ⟨areaIndex (4,5,8),true,(53197/500000)⟩, ⟨areaIndex (0,4,8),true,(119787/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 35,[10, 494, 492],⟨areaIndex (4,5,9),true,(146197/500000)⟩⟩, .support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [24, 37] ⟨areaIndex (0,1,9),true,(40143/250000)⟩,
   .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 48] ⟨areaIndex (0,1,4),true,(158317/1000000)⟩, .regular ⟨.polynomial 38,[19],⟨areaIndex (1,2,5),true,(54547/500000)⟩⟩,
   .regular ⟨.polynomial 40,[23],⟨areaIndex (2,3,4),false,(136141/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[101, 518, 532, 34, 25, 19, 503],⟨areaIndex (3,7,9),true,(68601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[484, 500, 11, 17, 484],⟨areaIndex (0,4,8),false,(101421/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[485, 501, 12, 18, 4, 479],⟨areaIndex (1,4,8),false,(24927/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[486, 502, 13, 19, 6, 523],⟨areaIndex (1,8,9),true,(9511/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[45, 15, 535, 536, 539, 19, 8],⟨areaIndex (4,5,7),true,(66649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[486, 11, 527, 25, 549, 31, 540],⟨areaIndex (0,5,7),true,(24281/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[487, 46, 15, 24, 550, 32, 541],⟨areaIndex (0,5,8),true,(563/3125)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(563/3125)⟩, ⟨areaIndex (0,5,7),true,(24281/200000)⟩, ⟨areaIndex (4,5,7),true,(66649/500000)⟩,
   ⟨areaIndex (1,8,9),true,(9511/40000)⟩, ⟨areaIndex (1,4,8),false,(24927/50000)⟩, ⟨areaIndex (0,4,8),false,(101421/200000)⟩,
   ⟨areaIndex (3,7,9),true,(68601/500000)⟩, ⟨areaIndex (2,3,4),false,(136141/200000)⟩, ⟨areaIndex (1,2,5),true,(54547/500000)⟩,
   ⟨areaIndex (0,1,4),true,(158317/1000000)⟩, ⟨areaIndex (0,1,9),true,(40143/250000)⟩, ⟨areaIndex (4,5,9),true,(146197/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[487, 513, 14, 25, 8, 440],⟨areaIndex (2,5,8),false,(673233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 22, 526, 530, 534, 26],⟨areaIndex (1,3,7),true,(157633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 23, 527, 531, 536, 32, 41],⟨areaIndex (2,7,9),true,(36749/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[7, 24, 528, 532, 488, 41],⟨areaIndex (4,5,7),false,(215043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,5,9, false⟩,[8, 25, 529, 533, 487, 15, 508],⟨areaIndex (5,7,9),false,(6593/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[489, 511, 8, 21, 559, 501, 500],⟨areaIndex (0,2,8),false,(663891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[490, 512, 9, 22, 15, 42],⟨areaIndex (0,4,8),true,(239577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[491, 513, 10, 23, 17, 497],⟨areaIndex (0,8,9),false,(122767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[492, 514, 11, 24, 494, 489],⟨areaIndex (3,8,9),false,(119169/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[493, 515, 12, 25, 33, 20],⟨areaIndex (4,5,8),true,(21279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[67, 29, 535, 54, 38, 534, 47],⟨areaIndex (2,3,7),true,(93469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[451, 23, 530, 0, 19, 543],⟨areaIndex (1,5,7),true,(104919/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(104919/1000000)⟩, ⟨areaIndex (2,3,7),true,(93469/500000)⟩, ⟨areaIndex (4,5,8),true,(21279/200000)⟩,
   ⟨areaIndex (3,8,9),false,(119169/250000)⟩, ⟨areaIndex (0,8,9),false,(122767/250000)⟩, ⟨areaIndex (0,4,8),true,(239577/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(663891/1000000)⟩, ⟨areaIndex (5,7,9),false,(6593/12500)⟩, ⟨areaIndex (4,5,7),false,(215043/500000)⟩,
   ⟨areaIndex (2,7,9),true,(36749/250000)⟩, ⟨areaIndex (1,3,7),true,(157633/1000000)⟩, ⟨areaIndex (2,5,8),false,(673233/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[452, 24, 531, 1, 19, 451],⟨areaIndex (3,4,7),false,(6671/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[453, 25, 532, 2, 453],⟨areaIndex (3,5,7),false,(313531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 33, 532, 533, 568, 565, 49],⟨areaIndex (0,1,7),true,(30703/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 36, 526, 62, 538, 45, 12],⟨areaIndex (2,8,9),true,(144731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 35, 527, 529, 540, 5],⟨areaIndex (2,3,8),true,(32663/250000)⟩⟩, .regular ⟨.polynomial 0,[556, 38],⟨areaIndex (0,4,9),true,(43701/62500)⟩⟩,
   .regular ⟨.polynomial 63,[3, 563, 16],⟨areaIndex (0,1,3),true,(74689/200000)⟩⟩, .regular ⟨.polynomial 41,[4, 558, 544],⟨areaIndex (0,1,8),true,(77203/250000)⟩⟩,
   .regular ⟨.polynomial 42,[564, 13, 67],⟨areaIndex (0,3,4),true,(217211/500000)⟩⟩, .regular ⟨.polynomial 43,[565, 21, 534],⟨areaIndex (0,3,5),true,(4577/12500)⟩⟩,
   .regular ⟨.polynomial 44,[567, 560, 28],⟨areaIndex (0,3,9),true,(161601/500000)⟩⟩, .regular ⟨.polynomial 47,[544, 542, 25],⟨areaIndex (2,4,5),true,(159649/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(159649/500000)⟩, ⟨areaIndex (0,3,9),true,(161601/500000)⟩, ⟨areaIndex (0,3,5),true,(4577/12500)⟩,
   ⟨areaIndex (0,3,4),true,(217211/500000)⟩, ⟨areaIndex (0,1,8),true,(77203/250000)⟩, ⟨areaIndex (0,1,3),true,(74689/200000)⟩,
   ⟨areaIndex (0,4,9),true,(43701/62500)⟩, ⟨areaIndex (2,3,8),true,(32663/250000)⟩, ⟨areaIndex (2,8,9),true,(144731/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30703/250000)⟩, ⟨areaIndex (3,5,7),false,(313531/500000)⟩, ⟨areaIndex (3,4,7),false,(6671/12500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 48,[544, 8, 530],⟨areaIndex (2,4,9),true,(330731/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 531, 529],⟨areaIndex (4,5,9),true,(58479/200000)⟩⟩,
   .regular ⟨.polynomial 8,[209, 52, 560, 559, 510],⟨areaIndex (1,2,3),true,(21819/200000)⟩⟩, .regular ⟨.polynomial 59,[0, 542, 560, 550, 34],⟨areaIndex (1,3,9),true,(109721/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 2, 570, 555, 518],⟨areaIndex (1,4,5),true,(125927/1000000)⟩⟩, .regular ⟨.polynomial 11,[38, 535, 11, 45, 513],⟨areaIndex (0,4,8),true,(119789/500000)⟩⟩,
   .regular ⟨.polynomial 53,[559, 574, 555, 9, 46, 575, 532],⟨areaIndex (4,7,8),true,(99367/1000000)⟩⟩, .regular ⟨.polynomial 64,[214, 569, 6, 16, 565, 51, 515],⟨areaIndex (0,2,7),true,(3043/31250)⟩⟩,
   .regular ⟨.polynomial 22,[48, 570, 538, 17, 559, 571, 47],⟨areaIndex (0,4,7),true,(198671/1000000)⟩⟩, .regular ⟨.polynomial 60,[45, 553, 544, 9, 546, 554, 40],⟨areaIndex (5,7,8),true,(3787/40000)⟩⟩,
   .regular ⟨.polynomial 65,[578, 4, 81],⟨areaIndex (0,3,4),true,(434423/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 525, 573],⟨areaIndex (4,7,9),false,(294233/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(294233/500000)⟩, ⟨areaIndex (0,3,4),true,(434423/1000000)⟩, ⟨areaIndex (5,7,8),true,(3787/40000)⟩,
   ⟨areaIndex (0,4,7),true,(198671/1000000)⟩, ⟨areaIndex (0,2,7),true,(3043/31250)⟩, ⟨areaIndex (4,7,8),true,(99367/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(119789/500000)⟩, ⟨areaIndex (1,4,5),true,(125927/1000000)⟩, ⟨areaIndex (1,3,9),true,(109721/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21819/200000)⟩, ⟨areaIndex (4,5,9),true,(58479/200000)⟩, ⟨areaIndex (2,4,9),true,(330731/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 58,[565, 561, 5],⟨areaIndex (1,4,8),true,(285367/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 521, 543],⟨areaIndex (1,8,9),false,(257969/500000)⟩⟩,
   .regular ⟨.polynomial 61,[551, 549, 4],⟨areaIndex (3,5,7),true,(11227/40000)⟩⟩, .support 36 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 31] ⟨areaIndex (0,1,9),true,(160573/1000000)⟩,
   .support 37 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 44] ⟨areaIndex (0,1,4),true,(79159/500000)⟩, .regular ⟨.polynomial 40,[17],⟨areaIndex (2,3,4),false,(340351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[150, 567, 581, 27, 596, 36],⟨areaIndex (0,2,7),false,(102387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[151, 568, 582, 28, 20, 15, 553],⟨areaIndex (3,7,9),true,(137203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[534, 550, 61, 14, 4, 571],⟨areaIndex (1,8,9),true,(14861/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,7, true⟩,[535, 551, 62, 15, 46, 41, 40],⟨areaIndex (5,7,8),false,(85581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[38, 64, 584, 585, 538, 37],⟨areaIndex (3,7,9),false,(579271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[531, 553, 2, 10, 6, 29],⟨areaIndex (0,4,8),true,(239579/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(239579/1000000)⟩, ⟨areaIndex (3,7,9),false,(579271/1000000)⟩, ⟨areaIndex (5,7,8),false,(85581/200000)⟩,
   ⟨areaIndex (1,8,9),true,(14861/62500)⟩, ⟨areaIndex (3,7,9),true,(137203/1000000)⟩, ⟨areaIndex (0,2,7),false,(102387/250000)⟩,
   ⟨areaIndex (2,3,4),false,(340351/500000)⟩, ⟨areaIndex (0,1,4),true,(79159/500000)⟩, ⟨areaIndex (0,1,9),true,(160573/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(11227/40000)⟩, ⟨areaIndex (1,8,9),false,(257969/500000)⟩, ⟨areaIndex (1,4,8),true,(285367/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[105, 14, 573, 36, 21, 572, 31],⟨areaIndex (2,3,7),true,(186939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[489, 10, 568, 0, 489],⟨areaIndex (2,3,7),false,(21333/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[490, 11, 569, 1, 8, 489],⟨areaIndex (3,4,7),false,(533677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[491, 12, 570, 2, 491],⟨areaIndex (3,5,7),false,(627061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[1, 21, 563, 99, 569, 0],⟨areaIndex (3,5,8),false,(384827/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(384827/1000000)⟩, ⟨areaIndex (3,5,7),false,(627061/1000000)⟩, ⟨areaIndex (3,4,7),false,(533677/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(21333/40000)⟩, ⟨areaIndex (2,3,7),true,(186939/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(74689/200000)⟩, ⟨areaIndex (0,1,3),false,(47544226003/62500000000)⟩, ⟨areaIndex (0,1,4),true,(79159/500000)⟩,
   ⟨areaIndex (0,1,4),false,(14607663771/25000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(511010182611/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(30703/250000)⟩, ⟨areaIndex (0,1,8),true,(77203/250000)⟩, ⟨areaIndex (0,1,8),false,(103901/200000)⟩,
   ⟨areaIndex (0,2,7),true,(3043/31250)⟩, ⟨areaIndex (0,2,7),false,(102387/250000)⟩, ⟨areaIndex (0,3,4),true,(434423/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(4577/12500)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(161601/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(239579/1000000)⟩, ⟨areaIndex (0,4,8),false,(101421/200000)⟩, ⟨areaIndex (0,4,9),true,(43701/62500)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,9),true,(109721/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),true,(125927/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(285367/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(14861/62500)⟩, ⟨areaIndex (1,8,9),false,(257969/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(186939/1000000)⟩, ⟨areaIndex (2,3,7),false,(21333/40000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(11227/40000)⟩, ⟨areaIndex (3,5,7),false,(627061/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(384827/1000000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(161153073/200000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(137203/1000000)⟩, ⟨areaIndex (3,7,9),false,(579271/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99367/1000000)⟩, ⟨areaIndex (4,7,9),false,(294233/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(3787/40000)⟩, ⟨areaIndex (5,7,8),false,(85581/200000)⟩, ⟨areaIndex (7,8,9),true,(5877/62500)⟩,
   ⟨areaIndex (7,8,9),false,(58891/200000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmppmStage2
