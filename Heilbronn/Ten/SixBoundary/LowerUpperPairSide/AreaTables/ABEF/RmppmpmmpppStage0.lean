module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(69783/125000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((60751/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(87809/125000)), ((97757/250000),(907/1000)), ((199853/500000),(174127/200000)), ((159939/200000),(1)), ((119863/1000000),(146043/250000))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(207723910767/250000000000)⟩, ⟨areaIndex (2,4,9),false,(96143947941/125000000000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(47802452977/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(145275974229/250000000000)⟩,
   ⟨areaIndex (0,2,8),false,(781724537067/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(13526588073/15625000000)⟩, ⟨areaIndex (0,1,9),false,(143326565631/250000000000)⟩,
   ⟨areaIndex (0,1,8),false,(687708987713/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(511010182611/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(11886580747/15625000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (207723910767/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (96143947941/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47802452977/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (145275974229/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (781724537067/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (13526588073/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (143326565631/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (687708987713/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (11886580747/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,5,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (2,5,9) 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨9,0,4,5,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 7 1 2 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 7 1 4 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 7 2 5 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 2 0 4 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 4 0 5 8 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 4 3 5 8 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 8 0 2 5 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 1 3 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 7 0 5 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 7 1 3 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 9 0 1 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 9 1 3 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 9 2 3 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 8 0 4 5 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,5,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,3,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,5,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,4,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,5,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (4,7,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (5,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def terms53 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,1,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,2,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,3,4) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,3,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,2,4) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,5,8) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (2,4,5) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 0 3 1 4 7 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 3 1 5 7 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 0 3 2 4 5 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 7 1 5 8 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 7 0 5 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 1 8 0 3 7 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 8 2 3 5 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 8 2 5 7 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,2,5,7)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,3,4,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,7,8,9)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (1,4,7,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (2,3,4,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,5,7,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def terms85 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms86 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms87 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms88 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause88 : Clause := [(terms88.index facts).getD []]

theorem clause88_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause88).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms88 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms88,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation89 : Relation := .fan (0,8,9) 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .fan (2,5,8) 7

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (3,5,7) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,0,1,5,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 7 8 1 2 5 9

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (0,2,7,8)

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (1,5,8,9)

def clause96 : Clause := [(relation96.index facts true).getD []]

def terms97 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms97 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms98 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause98 : Clause := [(terms98.index facts).getD []]

theorem clause98_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause98).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms98 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms98,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation99 : Relation := .fan (1,5,9) 8

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 5 7 0 1 2 8

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (0,1,7,8)

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (0,4,5,8)

def clause104 : Clause := [(relation104.index facts false).getD []]

def terms105 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause105 : Clause := [(terms105.index facts).getD []]

theorem clause105_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause105).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms105 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms105,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation106 : Relation := .affine (0,1,5,7)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (0,2,5,7)

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 0 8 2 4 5 7

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (0,1,5,8)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (1,4,5,8)

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .affine (2,3,5,7)

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .fan (2,3,5) 7

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 3 7 2 5 8 9

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .fan (1,4,8) 7

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨0,1,4,5,8⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .affine (0,4,8,9)

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .affine (1,3,4,8)

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .affine (3,4,7,8)

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .affine (3,5,7,9)

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .fan (5,7,9) 8

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 0 3 1 5 8 9

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .six 0 3 2 5 7 8

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .six 0 3 2 5 8 9

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .six 1 8 0 3 5 7

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .six 1 8 2 3 4 5

def clause132 : Clause := [(relation132.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   clause85_holds S hs,
   clause86_holds S hs,
   clause87_holds S hs,
   clause88_holds S hs,
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   clause97_holds S hs,
   clause98_holds S hs,
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   clause105_holds S hs,
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 53],⟨areaIndex (5,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 31],⟨areaIndex (7,8,9),false,(115523/500000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 54, 22],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 54, 19],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 47, 23],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 5,[5, 38, 22],⟨areaIndex (2,7,9),false,(28681/62500)⟩⟩,
   .regular ⟨.polynomial 5,[6, 39, 35],⟨areaIndex (5,7,9),false,(20153/31250)⟩⟩, .regular ⟨.polynomial 6,[7, 39, 23],⟨areaIndex (2,8,9),false,(28681/62500)⟩⟩,
   .regular ⟨.polynomial 7,[73, 62, 71, 68, 19],⟨areaIndex (0,2,5),true,(7979/62500)⟩⟩, .regular ⟨.polynomial 8,[74, 51, 73, 57, 14],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 56, 58, 57, 14],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 10,[76, 42, 2, 59, 19],⟨areaIndex (1,2,5),true,(131499/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(131499/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (0,2,5),true,(7979/62500)⟩, ⟨areaIndex (2,8,9),false,(28681/62500)⟩, ⟨areaIndex (5,7,9),false,(20153/31250)⟩,
   ⟨areaIndex (2,7,9),false,(28681/62500)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (0,5,8),false,(508137/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(115523/500000)⟩, ⟨areaIndex (5,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[76, 31, 67, 55, 16],⟨areaIndex (0,4,8),true,(227501/1000000)⟩⟩, .regular ⟨.polynomial 12,[76, 44, 67, 1, 16],⟨areaIndex (0,2,5),true,(40741/250000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 17, 77, 30, 68],⟨areaIndex (1,5,8),false,(85943/125000)⟩⟩, .regular ⟨.polynomial 14,[11, 15, 1, 31, 69],⟨areaIndex (2,5,8),false,(146633/250000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 33, 56, 49, 16],⟨areaIndex (1,5,7),true,(15229/125000)⟩⟩, .regular ⟨.polynomial 16,[53, 42, 48, 45, 19],⟨areaIndex (4,5,9),true,(18809/200000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 34, 50, 43, 18],⟨areaIndex (3,5,8),true,(21781/200000)⟩⟩, .regular ⟨.polynomial 18,[78, 39, 71, 46, 16],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 37, 72, 38, 18],⟨areaIndex (0,5,7),true,(18717/125000)⟩⟩, .regular ⟨.polynomial 20,[56, 38, 54, 41, 15],⟨areaIndex (4,5,7),true,(28271/250000)⟩⟩,
   .regular ⟨.polynomial 21,[63, 46, 61, 3, 21],⟨areaIndex (1,3,8),true,(128707/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 54, 77, 71, 26],⟨areaIndex (0,2,9),true,(137089/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(137089/1000000)⟩, ⟨areaIndex (1,3,8),true,(128707/1000000)⟩, ⟨areaIndex (4,5,7),true,(28271/250000)⟩,
   ⟨areaIndex (0,5,7),true,(18717/125000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (3,5,8),true,(21781/200000)⟩,
   ⟨areaIndex (4,5,9),true,(18809/200000)⟩, ⟨areaIndex (1,5,7),true,(15229/125000)⟩, ⟨areaIndex (2,5,8),false,(146633/250000)⟩,
   ⟨areaIndex (1,5,8),false,(85943/125000)⟩, ⟨areaIndex (0,2,5),true,(40741/250000)⟩, ⟨areaIndex (0,4,8),true,(227501/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[14, 43, 75, 66, 31],⟨areaIndex (1,8,9),true,(230123/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 41, 76, 56, 31],⟨areaIndex (2,8,9),true,(2931/12500)⟩⟩,
   .regular ⟨.polynomial 25,[83, 8, 80, 52, 33],⟨areaIndex (3,5,9),true,(103143/1000000)⟩⟩, .regular ⟨.polynomial 26,[82, 43, 78, 9, 33],⟨areaIndex (4,8,9),true,(103143/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[76, 54, 70, 65, 29],⟨areaIndex (1,3,9),true,(47579/500000)⟩⟩, .regular ⟨.polynomial 28,[17, 81, 60, 91, 77, 8, 32],⟨areaIndex (0,2,7),true,(47433/500000)⟩⟩,
   .regular ⟨.polynomial 29,[73, 82, 2, 92, 72, 83, 25],⟨areaIndex (0,4,7),true,(95807/500000)⟩⟩, .regular ⟨.polynomial 30,[63, 83, 47, 1, 62, 84, 23],⟨areaIndex (0,5,7),true,(108207/500000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 80, 4, 97, 83, 82, 39],⟨areaIndex (1,2,8),true,(123379/1000000)⟩⟩, .regular ⟨.polynomial 32,[49, 97, 84, 78, 87, 76, 37],⟨areaIndex (0,5,8),true,(10419/40000)⟩⟩,
   .regular ⟨.polynomial 33,[50, 81, 57, 79, 7, 77, 38],⟨areaIndex (3,5,8),true,(115339/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 74, 68, 96, 3, 2, 20],⟨areaIndex (0,2,7),true,(98617/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(98617/1000000)⟩, ⟨areaIndex (3,5,8),true,(115339/1000000)⟩, ⟨areaIndex (0,5,8),true,(10419/40000)⟩,
   ⟨areaIndex (1,2,8),true,(123379/1000000)⟩, ⟨areaIndex (0,5,7),true,(108207/500000)⟩, ⟨areaIndex (0,4,7),true,(95807/500000)⟩,
   ⟨areaIndex (0,2,7),true,(47433/500000)⟩, ⟨areaIndex (1,3,9),true,(47579/500000)⟩, ⟨areaIndex (4,8,9),true,(103143/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(103143/1000000)⟩, ⟨areaIndex (2,8,9),true,(2931/12500)⟩, ⟨areaIndex (1,8,9),true,(230123/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[60, 24, 75, 74, 13, 69, 20],⟨areaIndex (1,3,7),true,(75649/500000)⟩⟩, .regular ⟨.polynomial 36,[53, 1, 88, 70, 91, 67, 33],⟨areaIndex (2,7,9),true,(6129/31250)⟩⟩,
   .regular ⟨.polynomial 37,[85, 0, 64, 87, 9, 73, 42],⟨areaIndex (2,3,7),true,(85883/500000)⟩⟩, .regular ⟨.polynomial 38,[103, 55, 82, 93, 100, 21, 42],⟨areaIndex (0,4,8),true,(240253/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 56, 64, 80, 79, 13, 33],⟨areaIndex (1,3,8),true,(68387/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 57, 65, 72, 71, 14, 34],⟨areaIndex (2,3,8),true,(5589/40000)⟩⟩,
   .regular ⟨.polynomial 41,[98, 57, 24, 95, 96, 63, 49],⟨areaIndex (5,7,8),true,(18619/200000)⟩⟩, .regular ⟨.polynomial 42,[51, 49, 74],⟨areaIndex (0,2,5),false,(767241/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[103, 96, 24],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 44,[11, 51, 61],⟨areaIndex (0,8,9),false,(263331/500000)⟩⟩,
   .regular ⟨.polynomial 45,[50, 21, 18],⟨areaIndex (1,4,8),false,(561039/1000000)⟩⟩, .regular ⟨.polynomial 45,[90, 51, 19],⟨areaIndex (1,8,9),false,(256081/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(256081/500000)⟩, ⟨areaIndex (1,4,8),false,(561039/1000000)⟩, ⟨areaIndex (0,8,9),false,(263331/500000)⟩,
   ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,2,5),false,(767241/1000000)⟩, ⟨areaIndex (5,7,8),true,(18619/200000)⟩,
   ⟨areaIndex (2,3,8),true,(5589/40000)⟩, ⟨areaIndex (1,3,8),true,(68387/500000)⟩, ⟨areaIndex (0,4,8),true,(240253/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(85883/500000)⟩, ⟨areaIndex (2,7,9),true,(6129/31250)⟩, ⟨areaIndex (1,3,7),true,(75649/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[31, 87, 5],⟨areaIndex (1,5,8),true,(307927/1000000)⟩⟩, .regular ⟨.polynomial 47,[84, 82, 27],⟨areaIndex (2,4,5),true,(74771/250000)⟩⟩,
   .regular ⟨.polynomial 48,[83, 80, 7],⟨areaIndex (2,5,8),true,(55819/200000)⟩⟩, .regular ⟨.polynomial 49,[0, 51, 67],⟨areaIndex (2,8,9),false,(458801/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 76, 9],⟨areaIndex (3,5,7),true,(150717/500000)⟩⟩, .regular ⟨.polynomial 51,[74, 25, 68],⟨areaIndex (4,7,9),true,(289143/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 70, 69],⟨areaIndex (5,7,9),true,(55819/200000)⟩⟩, .support 53 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [116, 9] ⟨areaIndex (0,1,9),true,(33841/250000)⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [117, 9] ⟨areaIndex (0,1,4),true,(125989/1000000)⟩, .regular ⟨.polynomial 55,[85],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 55,[96],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 56,[9],⟨areaIndex (2,3,4),false,(175229/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(175229/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,1,4),true,(125989/1000000)⟩, ⟨areaIndex (0,1,9),true,(33841/250000)⟩, ⟨areaIndex (5,7,9),true,(55819/200000)⟩,
   ⟨areaIndex (4,7,9),true,(289143/1000000)⟩, ⟨areaIndex (3,5,7),true,(150717/500000)⟩, ⟨areaIndex (2,8,9),false,(458801/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(55819/200000)⟩, ⟨areaIndex (2,4,5),true,(74771/250000)⟩, ⟨areaIndex (1,5,8),true,(307927/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[72, 99, 113, 122, 15, 31, 83],⟨areaIndex (3,7,9),true,(119679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[70, 91, 114, 25, 117, 11, 83],⟨areaIndex (4,5,7),true,(117517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[69, 8, 114, 31, 127, 112, 110],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[70, 35, 114, 23, 128, 113, 111],⟨areaIndex (1,2,8),true,(151961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[71, 36, 115, 24, 8, 106],⟨areaIndex (1,8,9),true,(117929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[71, 81, 116, 31, 78, 76],⟨areaIndex (0,1,8),false,(492981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,4, false⟩,[72, 82, 117, 32, 9, 111, 70],⟨areaIndex (1,4,8),false,(939/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[73, 83, 118, 33, 130, 70],⟨areaIndex (1,5,8),false,(271069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[74, 84, 119, 34, 54, 68],⟨areaIndex (2,5,8),false,(462489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[2, 90, 108, 113, 116, 28],⟨areaIndex (1,3,7),true,(82281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[74, 42, 5, 113, 133, 126, 124],⟨areaIndex (0,5,8),true,(17531/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[3, 28, 110, 54, 84, 67],⟨areaIndex (0,5,7),false,(84541/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(84541/200000)⟩, ⟨areaIndex (0,5,8),true,(17531/62500)⟩, ⟨areaIndex (1,3,7),true,(82281/500000)⟩,
   ⟨areaIndex (2,5,8),false,(462489/1000000)⟩, ⟨areaIndex (1,5,8),false,(271069/500000)⟩, ⟨areaIndex (1,4,8),false,(939/2000)⟩,
   ⟨areaIndex (0,1,8),false,(492981/1000000)⟩, ⟨areaIndex (1,8,9),true,(117929/500000)⟩, ⟨areaIndex (1,2,8),true,(151961/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (4,5,7),true,(117517/1000000)⟩, ⟨areaIndex (3,7,9),true,(119679/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[4, 29, 111, 55, 61, 110, 30],⟨areaIndex (2,3,7),true,(211537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[5, 30, 112, 56, 121, 104, 47],⟨areaIndex (2,7,9),true,(227891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[77, 90, 9, 25, 121, 102, 100],⟨areaIndex (3,4,8),true,(75731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[17, 22, 108, 2, 15, 16],⟨areaIndex (3,4,7),false,(268471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 33, 106, 109, 141, 139, 137],⟨areaIndex (0,1,7),true,(130401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[77, 22, 3, 110, 65, 117],⟨areaIndex (1,5,7),true,(121847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[78, 23, 4, 111, 78],⟨areaIndex (5,7,9),false,(102001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[79, 95, 53, 28, 35, 87],⟨areaIndex (0,2,8),false,(618843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 101, 104, 5, 127, 10],⟨areaIndex (1,3,8),true,(166623/1000000)⟩⟩, .regular ⟨.polynomial 57,[4, 134, 120],⟨areaIndex (0,1,8),true,(316401/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[2, 135, 112],⟨areaIndex (0,2,7),false,(432843/1000000)⟩⟩, .regular ⟨.polynomial 59,[141, 43, 8],⟨areaIndex (0,3,4),true,(96943/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(96943/200000)⟩, ⟨areaIndex (0,2,7),false,(432843/1000000)⟩, ⟨areaIndex (0,1,8),true,(316401/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(166623/1000000)⟩, ⟨areaIndex (0,2,8),false,(618843/1000000)⟩, ⟨areaIndex (5,7,9),false,(102001/200000)⟩,
   ⟨areaIndex (1,5,7),true,(121847/1000000)⟩, ⟨areaIndex (0,1,7),true,(130401/1000000)⟩, ⟨areaIndex (3,4,7),false,(268471/500000)⟩,
   ⟨areaIndex (3,4,8),true,(75731/500000)⟩, ⟨areaIndex (2,7,9),true,(227891/1000000)⟩, ⟨areaIndex (2,3,7),true,(211537/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[142, 13, 49],⟨areaIndex (0,3,5),true,(97767/200000)⟩⟩, .regular ⟨.polynomial 61,[144, 137, 24],⟨areaIndex (0,3,9),true,(305679/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[23, 130, 121],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 63,[9, 126, 44],⟨areaIndex (1,5,8),true,(153971/500000)⟩⟩,
   .regular ⟨.polynomial 64,[123, 121, 26],⟨areaIndex (2,4,5),true,(303517/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 60, 137, 136, 93],⟨areaIndex (1,2,3),true,(25987/250000)⟩⟩,
   .regular ⟨.polynomial 65,[137, 129, 9, 134, 23],⟨areaIndex (1,3,7),true,(85237/500000)⟩⟩, .regular ⟨.polynomial 10,[156, 122, 77, 139, 99],⟨areaIndex (1,2,5),true,(34287/250000)⟩⟩,
   .regular ⟨.polynomial 66,[2, 118, 139, 129, 32],⟨areaIndex (1,3,9),true,(52937/500000)⟩⟩, .regular ⟨.polynomial 67,[140, 117, 2, 18, 17],⟨areaIndex (1,3,8),true,(16829/100000)⟩⟩,
   .regular ⟨.polynomial 68,[132, 120, 131, 122, 34],⟨areaIndex (3,5,9),true,(104421/1000000)⟩⟩, .regular ⟨.polynomial 12,[158, 126, 149, 3, 98],⟨areaIndex (0,2,5),true,(33413/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(33413/200000)⟩, ⟨areaIndex (3,5,9),true,(104421/1000000)⟩, ⟨areaIndex (1,3,8),true,(16829/100000)⟩,
   ⟨areaIndex (1,3,9),true,(52937/500000)⟩, ⟨areaIndex (1,2,5),true,(34287/250000)⟩, ⟨areaIndex (1,3,7),true,(85237/500000)⟩,
   ⟨areaIndex (1,2,3),true,(25987/250000)⟩, ⟨areaIndex (2,4,5),true,(303517/1000000)⟩, ⟨areaIndex (1,5,8),true,(153971/500000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,3,9),true,(305679/1000000)⟩, ⟨areaIndex (0,3,5),true,(97767/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[4, 41, 136, 129, 96],⟨areaIndex (1,5,7),true,(24749/200000)⟩⟩, .regular ⟨.polynomial 16,[8, 2, 128, 125, 39],⟨areaIndex (4,5,9),true,(106103/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[151, 24, 150, 128, 96],⟨areaIndex (0,2,7),true,(32291/250000)⟩⟩, .regular ⟨.polynomial 70,[152, 34, 150, 138, 33],⟨areaIndex (7,8,9),true,(97127/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 2, 154, 126, 107],⟨areaIndex (3,5,9),true,(55091/500000)⟩⟩, .regular ⟨.polynomial 26,[156, 117, 152, 3, 107],⟨areaIndex (4,8,9),true,(53483/500000)⟩⟩,
   .regular ⟨.polynomial 71,[146, 160, 141, 18, 145, 161, 116],⟨areaIndex (4,7,8),true,(26183/250000)⟩⟩, .regular ⟨.polynomial 72,[6, 161, 142, 18, 15, 162, 117],⟨areaIndex (5,7,8),true,(112533/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[15, 163, 137, 20, 139, 19, 114],⟨areaIndex (4,5,7),true,(137191/1000000)⟩⟩, .regular ⟨.polynomial 29,[148, 157, 3, 28, 147, 158, 57],⟨areaIndex (0,4,7),true,(101957/500000)⟩⟩,
   .regular ⟨.polynomial 74,[18, 158, 122, 29, 146, 159, 34],⟨areaIndex (1,8,9),true,(31141/125000)⟩⟩, .regular ⟨.polynomial 30,[56, 159, 123, 8, 138, 160, 35],⟨areaIndex (2,8,9),true,(242509/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(242509/1000000)⟩, ⟨areaIndex (1,8,9),true,(31141/125000)⟩, ⟨areaIndex (0,4,7),true,(101957/500000)⟩,
   ⟨areaIndex (4,5,7),true,(137191/1000000)⟩, ⟨areaIndex (5,7,8),true,(112533/1000000)⟩, ⟨areaIndex (4,7,8),true,(26183/250000)⟩,
   ⟨areaIndex (4,8,9),true,(53483/500000)⟩, ⟨areaIndex (3,5,9),true,(55091/500000)⟩, ⟨areaIndex (7,8,9),true,(97127/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(32291/250000)⟩, ⟨areaIndex (4,5,9),true,(106103/1000000)⟩, ⟨areaIndex (1,5,7),true,(24749/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[57, 160, 124, 9, 139, 161, 56],⟨areaIndex (0,5,7),true,(22343/100000)⟩⟩, .regular ⟨.polynomial 33,[125, 156, 132, 154, 8, 152, 113],⟨areaIndex (3,5,8),true,(23507/200000)⟩⟩,
   .regular ⟨.polynomial 75,[126, 33, 161, 13, 164, 149, 106],⟨areaIndex (1,7,9),true,(218827/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 150, 144, 29, 2, 47, 43],⟨areaIndex (0,2,7),true,(72781/500000)⟩⟩,
   .regular ⟨.polynomial 76,[171, 5, 164, 18, 26, 151, 46],⟨areaIndex (3,7,9),true,(13641/100000)⟩⟩, .regular ⟨.polynomial 77,[151, 152, 60, 49, 146, 19, 45],⟨areaIndex (2,3,7),true,(232411/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[147, 7, 59, 50, 145, 153, 46],⟨areaIndex (2,7,9),true,(240017/1000000)⟩⟩, .regular ⟨.polynomial 35,[139, 23, 154, 153, 21, 148, 46],⟨areaIndex (1,3,7),true,(50243/250000)⟩⟩,
   .regular ⟨.polynomial 38,[59, 132, 159, 170, 34, 18, 119],⟨areaIndex (0,4,8),true,(249897/1000000)⟩⟩, .regular ⟨.polynomial 40,[3, 133, 141, 148, 147, 16, 38],⟨areaIndex (2,3,8),true,(189023/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[35, 46, 151],⟨areaIndex (0,2,5),false,(190637/250000)⟩⟩, .regular ⟨.polynomial 80,[177, 2, 44],⟨areaIndex (0,3,4),true,(494359/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(494359/1000000)⟩, ⟨areaIndex (0,2,5),false,(190637/250000)⟩, ⟨areaIndex (2,3,8),true,(189023/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(249897/1000000)⟩, ⟨areaIndex (1,3,7),true,(50243/250000)⟩, ⟨areaIndex (2,7,9),true,(240017/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(232411/1000000)⟩, ⟨areaIndex (3,7,9),true,(13641/100000)⟩, ⟨areaIndex (0,2,7),true,(72781/500000)⟩,
   ⟨areaIndex (1,7,9),true,(218827/1000000)⟩, ⟨areaIndex (3,5,8),true,(23507/200000)⟩, ⟨areaIndex (0,5,7),true,(22343/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[179, 172, 7],⟨areaIndex (0,3,9),true,(32241/100000)⟩⟩, .regular ⟨.polynomial 81,[174, 173, 21],⟨areaIndex (0,8,9),true,(283127/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[166, 161, 19],⟨areaIndex (1,4,8),true,(72683/250000)⟩⟩, .regular ⟨.polynomial 46,[26, 162, 19],⟨areaIndex (1,5,8),true,(164639/500000)⟩⟩,
   .regular ⟨.polynomial 83,[6, 158, 49],⟨areaIndex (2,3,4),true,(86697/200000)⟩⟩, .regular ⟨.polynomial 47,[160, 158, 20],⟨areaIndex (2,4,5),true,(323191/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[57, 156, 22],⟨areaIndex (2,5,7),false,(64239/250000)⟩⟩, .regular ⟨.polynomial 48,[160, 157, 23],⟨areaIndex (2,5,8),true,(298533/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[161, 128, 13],⟨areaIndex (5,7,9),false,(497879/1000000)⟩⟩, .support 85 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [20, 2] ⟨areaIndex (0,2,5),true,(167309/1000000)⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [48, 63] ⟨areaIndex (0,1,4),true,(17119/100000)⟩, .regular ⟨.polynomial 56,[6],⟨areaIndex (2,4,5),false,(113303/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(113303/200000)⟩, ⟨areaIndex (0,1,4),true,(17119/100000)⟩, ⟨areaIndex (0,2,5),true,(167309/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(497879/1000000)⟩, ⟨areaIndex (2,5,8),true,(298533/1000000)⟩, ⟨areaIndex (2,5,7),false,(64239/250000)⟩,
   ⟨areaIndex (2,4,5),true,(323191/1000000)⟩, ⟨areaIndex (2,3,4),true,(86697/200000)⟩, ⟨areaIndex (1,5,8),true,(164639/500000)⟩,
   ⟨areaIndex (1,4,8),true,(72683/250000)⟩, ⟨areaIndex (0,8,9),true,(283127/1000000)⟩, ⟨areaIndex (0,3,9),true,(32241/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 56,[6],⟨areaIndex (2,3,4),false,(676809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[67, 172, 186, 56, 198, 53],⟨areaIndex (0,2,7),false,(91953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[68, 173, 187, 57, 147, 130],⟨areaIndex (0,5,7),false,(8277/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[69, 174, 188, 58, 5, 43, 66],⟨areaIndex (2,5,7),false,(230559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[70, 175, 189, 59, 15, 43, 159],⟨areaIndex (3,7,9),true,(69353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[71, 176, 190, 60, 192, 179, 35],⟨areaIndex (4,7,9),true,(328451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[72, 177, 191, 61, 67, 14],⟨areaIndex (5,7,8),true,(14379/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,9, true⟩,[73, 178, 192, 62, 193, 179, 155],⟨areaIndex (5,7,9),true,(63951/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[74, 179, 193, 63, 18, 33],⟨areaIndex (7,8,9),true,(12551/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[148, 3, 193, 35, 206, 54, 189],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[149, 40, 20, 25, 207, 55, 190],⟨areaIndex (1,2,8),true,(31831/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[149, 159, 21, 72, 156, 154],⟨areaIndex (0,1,8),false,(30793/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(30793/62500)⟩, ⟨areaIndex (1,2,8),true,(31831/200000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (7,8,9),true,(12551/125000)⟩, ⟨areaIndex (5,7,9),true,(63951/200000)⟩, ⟨areaIndex (5,7,8),true,(14379/125000)⟩,
   ⟨areaIndex (4,7,9),true,(328451/1000000)⟩, ⟨areaIndex (3,7,9),true,(69353/500000)⟩, ⟨areaIndex (2,5,7),false,(230559/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(8277/20000)⟩, ⟨areaIndex (0,2,7),false,(91953/250000)⟩, ⟨areaIndex (2,3,4),false,(676809/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[150, 160, 22, 73, 150],⟨areaIndex (0,5,8),false,(50401/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,4, false⟩,[151, 161, 23, 74, 14, 190, 149],⟨areaIndex (1,4,8),false,(230017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[152, 162, 24, 75, 209, 149],⟨areaIndex (1,5,8),false,(107531/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[153, 163, 25, 76, 17, 147],⟨areaIndex (2,5,8),false,(229067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[154, 164, 26, 77, 203, 50],⟨areaIndex (4,8,9),true,(107463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[153, 0, 42, 26, 212, 205, 203],⟨areaIndex (0,5,8),true,(14419/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 45, 183, 185, 17, 91],⟨areaIndex (3,4,7),false,(504831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 12, 181, 184, 216, 214, 69],⟨areaIndex (0,1,7),true,(138349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[152, 12, 37, 185, 60, 192],⟨areaIndex (1,5,7),true,(16307/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[153, 13, 38, 186, 153],⟨areaIndex (2,7,9),false,(418141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[154, 170, 46, 26, 35, 162],⟨areaIndex (0,2,8),false,(612007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[155, 171, 47, 27, 203, 158],⟨areaIndex (1,8,9),false,(495133/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(495133/1000000)⟩, ⟨areaIndex (0,2,8),false,(612007/1000000)⟩, ⟨areaIndex (2,7,9),false,(418141/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(16307/125000)⟩, ⟨areaIndex (0,1,7),true,(138349/1000000)⟩, ⟨areaIndex (3,4,7),false,(504831/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(14419/50000)⟩, ⟨areaIndex (4,8,9),true,(107463/1000000)⟩, ⟨areaIndex (2,5,8),false,(229067/500000)⟩,
   ⟨areaIndex (1,5,8),false,(107531/200000)⟩, ⟨areaIndex (1,4,8),false,(230017/500000)⟩, ⟨areaIndex (0,5,8),false,(50401/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[5, 53, 180, 81, 203, 40],⟨areaIndex (1,3,8),true,(37629/200000)⟩⟩, .regular ⟨.polynomial 86,[210, 54],⟨areaIndex (0,4,9),true,(352291/500000)⟩⟩,
   .regular ⟨.polynomial 0,[211, 19],⟨areaIndex (0,5,9),true,(357441/500000)⟩⟩, .regular ⟨.polynomial 87,[198, 18],⟨areaIndex (1,4,9),true,(350129/500000)⟩⟩,
   .regular ⟨.polynomial 88,[199, 19],⟨areaIndex (1,5,9),true,(350129/500000)⟩⟩, .regular ⟨.polynomial 1,[191, 20],⟨areaIndex (2,5,9),true,(350129/500000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 215, 201],⟨areaIndex (0,1,8),true,(324349/1000000)⟩⟩, .regular ⟨.polynomial 60,[221, 13, 53],⟨areaIndex (0,3,5),true,(99783/200000)⟩⟩,
   .regular ⟨.polynomial 61,[223, 216, 27],⟨areaIndex (0,3,9),true,(162353/500000)⟩⟩, .regular ⟨.polynomial 89,[218, 217, 24],⟨areaIndex (0,8,9),true,(35801/125000)⟩⟩,
   .regular ⟨.polynomial 62,[24, 210, 201],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 63,[14, 206, 28],⟨areaIndex (1,5,8),true,(42311/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(42311/125000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,8,9),true,(35801/125000)⟩,
   ⟨areaIndex (0,3,9),true,(162353/500000)⟩, ⟨areaIndex (0,3,5),true,(99783/200000)⟩, ⟨areaIndex (0,1,8),true,(324349/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(350129/500000)⟩, ⟨areaIndex (1,5,9),true,(350129/500000)⟩, ⟨areaIndex (1,4,9),true,(350129/500000)⟩,
   ⟨areaIndex (0,5,9),true,(357441/500000)⟩, ⟨areaIndex (0,4,9),true,(352291/500000)⟩, ⟨areaIndex (1,3,8),true,(37629/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 90,[201, 198, 29],⟨areaIndex (2,5,8),true,(37629/125000)⟩⟩, .regular ⟨.polynomial 6,[169, 0, 185],⟨areaIndex (2,8,9),false,(6826/15625)⟩⟩,
   .regular ⟨.polynomial 91,[60, 194, 31],⟨areaIndex (3,5,7),true,(325567/1000000)⟩⟩, .regular ⟨.polynomial 10,[236, 9, 41, 219, 179],⟨areaIndex (1,2,5),true,(27769/200000)⟩⟩,
   .regular ⟨.polynomial 12,[235, 10, 13, 0, 175],⟨areaIndex (0,2,5),true,(85969/500000)⟩⟩, .regular ⟨.polynomial 16,[47, 72, 11, 201, 115],⟨areaIndex (4,5,9),true,(55531/500000)⟩⟩,
   .regular ⟨.polynomial 92,[32, 34, 63, 207, 20],⟨areaIndex (1,5,7),true,(34101/250000)⟩⟩, .regular ⟨.polynomial 20,[210, 35, 208, 37, 21],⟨areaIndex (4,5,7),true,(144169/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[13, 192, 10, 8, 31],⟨areaIndex (1,8,9),true,(252197/1000000)⟩⟩, .regular ⟨.polynomial 70,[230, 0, 11, 216, 33],⟨areaIndex (7,8,9),true,(101667/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 4, 19, 204, 185],⟨areaIndex (3,5,9),true,(3641/31250)⟩⟩, .regular ⟨.polynomial 26,[21, 195, 13, 5, 185],⟨areaIndex (4,8,9),true,(11059/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(11059/100000)⟩, ⟨areaIndex (3,5,9),true,(3641/31250)⟩, ⟨areaIndex (7,8,9),true,(101667/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(252197/1000000)⟩, ⟨areaIndex (4,5,7),true,(144169/1000000)⟩, ⟨areaIndex (1,5,7),true,(34101/250000)⟩,
   ⟨areaIndex (4,5,9),true,(55531/500000)⟩, ⟨areaIndex (0,2,5),true,(85969/500000)⟩, ⟨areaIndex (1,2,5),true,(27769/200000)⟩,
   ⟨areaIndex (3,5,7),true,(325567/1000000)⟩, ⟨areaIndex (2,8,9),false,(6826/15625)⟩, ⟨areaIndex (2,5,8),true,(37629/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 71,[224, 238, 219, 60, 57, 239, 194],⟨areaIndex (4,7,8),true,(21469/200000)⟩⟩, .regular ⟨.polynomial 72,[6, 239, 220, 17, 13, 240, 195],⟨areaIndex (5,7,8),true,(119047/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[59, 234, 2, 30, 22, 235, 26],⟨areaIndex (0,4,7),true,(54259/250000)⟩⟩, .regular ⟨.polynomial 74,[15, 235, 199, 31, 22, 236, 48],⟨areaIndex (1,8,9),true,(52903/200000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 236, 200, 72, 22, 237, 49],⟨areaIndex (2,8,9),true,(257719/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 237, 201, 73, 23, 238, 15],⟨areaIndex (0,5,7),true,(122071/500000)⟩⟩,
   .regular ⟨.polynomial 33,[202, 233, 209, 231, 7, 63, 190],⟨areaIndex (3,5,8),true,(60519/500000)⟩⟩, .regular ⟨.polynomial 75,[203, 35, 21, 12, 28, 226, 42],⟨areaIndex (1,7,9),true,(234951/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 227, 221, 25, 2, 45, 41],⟨areaIndex (0,2,7),true,(79057/500000)⟩⟩, .regular ⟨.polynomial 76,[248, 5, 241, 32, 24, 228, 45],⟨areaIndex (3,7,9),true,(29347/200000)⟩⟩,
   .regular ⟨.polynomial 77,[228, 229, 19, 47, 223, 33, 43],⟨areaIndex (2,3,7),true,(778/3125)⟩⟩, .regular ⟨.polynomial 78,[224, 7, 51, 48, 29, 230, 44],⟨areaIndex (2,7,9),true,(65383/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(65383/250000)⟩, ⟨areaIndex (2,3,7),true,(778/3125)⟩, ⟨areaIndex (3,7,9),true,(29347/200000)⟩,
   ⟨areaIndex (0,2,7),true,(79057/500000)⟩, ⟨areaIndex (1,7,9),true,(234951/1000000)⟩, ⟨areaIndex (3,5,8),true,(60519/500000)⟩,
   ⟨areaIndex (0,5,7),true,(122071/500000)⟩, ⟨areaIndex (2,8,9),true,(257719/1000000)⟩, ⟨areaIndex (1,8,9),true,(52903/200000)⟩,
   ⟨areaIndex (0,4,7),true,(54259/250000)⟩, ⟨areaIndex (5,7,8),true,(119047/1000000)⟩, ⟨areaIndex (4,7,8),true,(21469/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[216, 20, 231, 230, 35, 225, 44],⟨areaIndex (1,3,7),true,(103629/500000)⟩⟩, .regular ⟨.polynomial 38,[62, 209, 70, 34, 30, 19, 196],⟨areaIndex (0,4,8),true,(10869/40000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 210, 218, 32, 224, 15, 65],⟨areaIndex (2,3,8),true,(19907/100000)⟩⟩, .regular ⟨.polynomial 94,[23, 17, 33, 234, 243, 13, 198],⟨areaIndex (2,7,8),true,(94463/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[62, 61, 229],⟨areaIndex (0,2,5),false,(344331/500000)⟩⟩, .regular ⟨.polynomial 95,[8, 250, 1],⟨areaIndex (0,2,8),true,(345577/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[256, 4, 123],⟨areaIndex (0,3,4),true,(516187/1000000)⟩⟩, .regular ⟨.polynomial 43,[258, 251, 9],⟨areaIndex (0,3,9),true,(66547/200000)⟩⟩,
   .regular ⟨.polynomial 44,[206, 34, 216],⟨areaIndex (0,5,8),false,(500729/1000000)⟩⟩, .regular ⟨.polynomial 81,[254, 253, 23],⟨areaIndex (0,8,9),true,(287667/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[56, 241, 21],⟨areaIndex (1,4,7),false,(259689/1000000)⟩⟩, .regular ⟨.polynomial 82,[247, 242, 22],⟨areaIndex (1,4,8),true,(58669/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(58669/200000)⟩, ⟨areaIndex (1,4,7),false,(259689/1000000)⟩, ⟨areaIndex (0,8,9),true,(287667/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(500729/1000000)⟩, ⟨areaIndex (0,3,9),true,(66547/200000)⟩, ⟨areaIndex (0,3,4),true,(516187/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(345577/1000000)⟩, ⟨areaIndex (0,2,5),false,(344331/500000)⟩, ⟨areaIndex (2,7,8),true,(94463/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(19907/100000)⟩, ⟨areaIndex (0,4,8),true,(10869/40000)⟩, ⟨areaIndex (1,3,7),true,(103629/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[29, 243, 22],⟨areaIndex (1,5,8),true,(348451/1000000)⟩⟩, .regular ⟨.polynomial 96,[0, 21, 221],⟨areaIndex (1,5,9),true,(352983/500000)⟩⟩,
   .regular ⟨.polynomial 83,[11, 240, 131],⟨areaIndex (2,3,4),true,(110883/250000)⟩⟩, .regular ⟨.polynomial 47,[242, 240, 31],⟨areaIndex (2,4,5),true,(330169/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[241, 12, 26],⟨areaIndex (2,5,8),true,(30651/100000)⟩⟩, .regular ⟨.polynomial 84,[242, 209, 17],⟨areaIndex (5,7,9),false,(119091/250000)⟩⟩,
   .support 85 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [24, 74] ⟨areaIndex (0,2,5),true,(94559/500000)⟩, .support 97 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [35, 8] ⟨areaIndex (1,4,5),true,(107571/1000000)⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [49, 66] ⟨areaIndex (0,1,4),true,(44623/250000)⟩, .regular ⟨.polynomial 56,[6],⟨areaIndex (2,4,5),false,(139117/250000)⟩⟩,
   .regular ⟨.polynomial 56,[6],⟨areaIndex (2,3,4),false,(669831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[71, 254, 268, 63, 280, 60],⟨areaIndex (0,2,7),false,(363407/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(363407/1000000)⟩, ⟨areaIndex (2,3,4),false,(669831/1000000)⟩, ⟨areaIndex (2,4,5),false,(139117/250000)⟩,
   ⟨areaIndex (0,1,4),true,(44623/250000)⟩, ⟨areaIndex (1,4,5),true,(107571/1000000)⟩, ⟨areaIndex (0,2,5),true,(94559/500000)⟩,
   ⟨areaIndex (5,7,9),false,(119091/250000)⟩, ⟨areaIndex (2,5,8),true,(30651/100000)⟩, ⟨areaIndex (2,4,5),true,(330169/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(110883/250000)⟩, ⟨areaIndex (1,5,9),true,(352983/500000)⟩, ⟨areaIndex (1,5,8),true,(348451/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[72, 255, 269, 64, 229, 15],⟨areaIndex (0,5,7),false,(82333/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[73, 256, 270, 65, 6, 45, 69],⟨areaIndex (2,5,7),false,(223273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,8, false⟩,[74, 257, 271, 66, 20, 75],⟨areaIndex (2,7,8),true,(95273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[75, 258, 272, 67, 61, 59, 39],⟨areaIndex (4,7,9),true,(167009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[76, 259, 273, 68, 70, 15],⟨areaIndex (5,7,8),true,(7513/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,9, true⟩,[77, 260, 274, 69, 62, 15, 237],⟨areaIndex (5,7,9),true,(32609/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[78, 261, 275, 70, 20, 38],⟨areaIndex (7,8,9),true,(10423/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[230, 3, 275, 40, 288, 56, 271],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[231, 44, 22, 30, 289, 57, 272],⟨areaIndex (1,2,8),true,(32179/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[231, 241, 23, 75, 238, 236],⟨areaIndex (0,1,8),false,(492367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[232, 242, 24, 76, 232],⟨areaIndex (0,5,8),false,(49947/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,4, false⟩,[233, 243, 25, 77, 14, 15, 231],⟨areaIndex (1,4,8),false,(453491/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(453491/1000000)⟩, ⟨areaIndex (0,5,8),false,(49947/100000)⟩, ⟨areaIndex (0,1,8),false,(492367/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(32179/200000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (7,8,9),true,(10423/100000)⟩,
   ⟨areaIndex (5,7,9),true,(32609/100000)⟩, ⟨areaIndex (5,7,8),true,(7513/62500)⟩, ⟨areaIndex (4,7,9),true,(167009/500000)⟩,
   ⟨areaIndex (2,7,8),true,(95273/1000000)⟩, ⟨areaIndex (2,5,7),false,(223273/1000000)⟩, ⟨areaIndex (0,5,7),false,(82333/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[234, 244, 26, 78, 291, 231],⟨areaIndex (1,5,8),false,(532723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[235, 245, 27, 79, 18, 229],⟨areaIndex (2,5,8),false,(451543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[236, 246, 28, 80, 72, 56],⟨areaIndex (4,8,9),true,(110749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[237, 247, 29, 81, 45, 21],⟨areaIndex (5,7,8),false,(30567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[236, 1, 48, 28, 295, 288, 73],⟨areaIndex (0,5,8),true,(148493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 57, 266, 268, 18, 174],⟨areaIndex (3,4,7),false,(12427/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[20, 58, 267, 269, 20],⟨areaIndex (4,5,7),false,(92617/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 14, 16, 268, 300, 298, 72],⟨areaIndex (0,1,7),true,(17581/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[236, 14, 44, 269, 236],⟨areaIndex (2,7,9),false,(205903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[237, 253, 52, 28, 40, 245],⟨areaIndex (0,2,8),false,(114381/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[238, 254, 53, 29, 286, 241],⟨areaIndex (1,8,9),false,(242977/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[5, 58, 263, 164, 286, 46],⟨areaIndex (1,3,8),true,(96497/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(96497/500000)⟩, ⟨areaIndex (1,8,9),false,(242977/500000)⟩, ⟨areaIndex (0,2,8),false,(114381/200000)⟩,
   ⟨areaIndex (2,7,9),false,(205903/500000)⟩, ⟨areaIndex (0,1,7),true,(17581/125000)⟩, ⟨areaIndex (4,5,7),false,(92617/250000)⟩,
   ⟨areaIndex (3,4,7),false,(12427/25000)⟩, ⟨areaIndex (0,5,8),true,(148493/500000)⟩, ⟨areaIndex (5,7,8),false,(30567/125000)⟩,
   ⟨areaIndex (4,8,9),true,(110749/1000000)⟩, ⟨areaIndex (2,5,8),false,(451543/1000000)⟩, ⟨areaIndex (1,5,8),false,(532723/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[6, 59, 264, 165, 181, 5],⟨areaIndex (4,5,8),false,(57447/200000)⟩⟩, .regular ⟨.polynomial 86,[294, 60],⟨areaIndex (0,4,9),true,(141439/200000)⟩⟩,
   .regular ⟨.polynomial 0,[295, 21],⟨areaIndex (0,5,9),true,(360029/500000)⟩⟩, .regular ⟨.polynomial 87,[282, 20],⟨areaIndex (1,4,9),true,(8801/12500)⟩⟩,
   .regular ⟨.polynomial 98,[25, 268],⟨areaIndex (2,3,5),true,(695123/1000000)⟩⟩, .regular ⟨.polynomial 1,[26, 22],⟨areaIndex (2,5,9),true,(706353/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 299, 285],⟨areaIndex (0,1,8),true,(40831/125000)⟩⟩, .regular ⟨.polynomial 58,[58, 300, 28],⟨areaIndex (0,2,8),true,(346387/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[306, 15, 61],⟨areaIndex (0,3,5),true,(31939/62500)⟩⟩, .regular ⟨.polynomial 89,[302, 301, 26],⟨areaIndex (0,8,9),true,(29023/100000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 294, 285],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 63,[76, 290, 30],⟨areaIndex (1,5,8),true,(87403/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(87403/250000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,8,9),true,(29023/100000)⟩,
   ⟨areaIndex (0,3,5),true,(31939/62500)⟩, ⟨areaIndex (0,2,8),true,(346387/1000000)⟩, ⟨areaIndex (0,1,8),true,(40831/125000)⟩,
   ⟨areaIndex (2,5,9),true,(706353/1000000)⟩, ⟨areaIndex (2,3,5),true,(695123/1000000)⟩, ⟨areaIndex (1,4,9),true,(8801/12500)⟩,
   ⟨areaIndex (0,5,9),true,(360029/500000)⟩, ⟨areaIndex (0,4,9),true,(141439/200000)⟩, ⟨areaIndex (4,5,8),false,(57447/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 99,[0, 68, 268],⟨areaIndex (1,5,9),true,(707127/1000000)⟩⟩, .regular ⟨.polynomial 90,[286, 34, 32],⟨areaIndex (2,5,8),true,(308481/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[254, 0, 270],⟨areaIndex (2,8,9),false,(85883/200000)⟩⟩, .regular ⟨.polynomial 91,[68, 279, 34],⟨areaIndex (3,5,7),true,(167123/500000)⟩⟩,
   .regular ⟨.polynomial 10,[321, 10, 45, 304, 264],⟨areaIndex (1,2,5),true,(143311/1000000)⟩⟩, .regular ⟨.polynomial 16,[49, 78, 11, 285, 199],⟨areaIndex (4,5,9),true,(114839/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[72, 297, 311, 83, 26],⟨areaIndex (0,1,7),true,(72363/500000)⟩⟩, .regular ⟨.polynomial 92,[35, 37, 71, 292, 22],⟨areaIndex (1,5,7),true,(72041/500000)⟩⟩,
   .regular ⟨.polynomial 20,[295, 38, 293, 40, 23],⟨areaIndex (4,5,7),true,(5963/40000)⟩⟩, .regular ⟨.polynomial 101,[13, 300, 314, 36, 35],⟨areaIndex (2,7,8),true,(95817/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[315, 78, 12, 301, 36],⟨areaIndex (7,8,9),true,(52391/500000)⟩⟩, .regular ⟨.polynomial 25,[63, 5, 20, 289, 270],⟨areaIndex (3,5,9),true,(119499/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(119499/1000000)⟩, ⟨areaIndex (7,8,9),true,(52391/500000)⟩, ⟨areaIndex (2,7,8),true,(95817/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(5963/40000)⟩, ⟨areaIndex (1,5,7),true,(72041/500000)⟩, ⟨areaIndex (0,1,7),true,(72363/500000)⟩,
   ⟨areaIndex (4,5,9),true,(114839/1000000)⟩, ⟨areaIndex (1,2,5),true,(143311/1000000)⟩, ⟨areaIndex (3,5,7),true,(167123/500000)⟩,
   ⟨areaIndex (2,8,9),false,(85883/200000)⟩, ⟨areaIndex (2,5,8),true,(308481/1000000)⟩, ⟨areaIndex (1,5,9),true,(707127/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 26,[22, 280, 14, 6, 270],⟨areaIndex (4,8,9),true,(56297/500000)⟩⟩, .regular ⟨.polynomial 71,[309, 323, 304, 66, 61, 324, 279],⟨areaIndex (4,7,8),true,(110333/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[6, 324, 305, 17, 14, 325, 280],⟨areaIndex (5,7,8),true,(4913/40000)⟩⟩, .regular ⟨.polynomial 29,[63, 319, 2, 8, 23, 320, 28],⟨areaIndex (0,4,7),true,(44883/200000)⟩⟩,
   .regular ⟨.polynomial 74,[16, 320, 284, 9, 15, 321, 51],⟨areaIndex (1,8,9),true,(10857/40000)⟩⟩, .regular ⟨.polynomial 30,[15, 321, 285, 80, 23, 322, 52],⟨areaIndex (2,8,9),true,(132491/500000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 322, 286, 81, 24, 323, 15],⟨areaIndex (0,5,7),true,(254029/1000000)⟩⟩, .regular ⟨.polynomial 75,[287, 12, 21, 11, 28, 310, 44],⟨areaIndex (1,7,9),true,(244743/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[61, 311, 305, 25, 1, 47, 43],⟨areaIndex (0,2,7),true,(83381/500000)⟩⟩, .regular ⟨.polynomial 76,[332, 4, 325, 33, 73, 312, 47],⟨areaIndex (3,7,9),true,(150569/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[29, 313, 18, 49, 307, 34, 45],⟨areaIndex (2,3,7),true,(255993/1000000)⟩⟩, .regular ⟨.polynomial 78,[308, 6, 53, 50, 29, 314, 46],⟨areaIndex (2,7,9),true,(134591/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(134591/500000)⟩, ⟨areaIndex (2,3,7),true,(255993/1000000)⟩, ⟨areaIndex (3,7,9),true,(150569/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(83381/500000)⟩, ⟨areaIndex (1,7,9),true,(244743/1000000)⟩, ⟨areaIndex (0,5,7),true,(254029/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(132491/500000)⟩, ⟨areaIndex (1,8,9),true,(10857/40000)⟩, ⟨areaIndex (0,4,7),true,(44883/200000)⟩,
   ⟨areaIndex (5,7,8),true,(4913/40000)⟩, ⟨areaIndex (4,7,8),true,(110333/1000000)⟩, ⟨areaIndex (4,8,9),true,(56297/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 35,[300, 19, 315, 31, 36, 309, 46],⟨areaIndex (1,3,7),true,(212433/1000000)⟩⟩, .regular ⟨.polynomial 102,[342, 10, 52, 6, 30, 310, 39],⟨areaIndex (1,5,7),true,(144557/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[65, 294, 74, 35, 31, 20, 281],⟨areaIndex (0,4,8),true,(55507/200000)⟩⟩, .regular ⟨.polynomial 39,[2, 295, 303, 26, 318, 15, 69],⟨areaIndex (1,3,8),true,(101427/500000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 296, 304, 34, 18, 16, 70],⟨areaIndex (2,3,8),true,(105957/500000)⟩⟩, .regular ⟨.polynomial 94,[24, 18, 35, 320, 329, 14, 284],⟨areaIndex (2,7,8),true,(19273/200000)⟩⟩,
   .regular ⟨.polynomial 103,[23, 335, 321],⟨areaIndex (0,1,8),true,(165363/500000)⟩⟩, .regular ⟨.polynomial 79,[67, 66, 316],⟨areaIndex (0,2,5),false,(85259/125000)⟩⟩,
   .regular ⟨.polynomial 95,[11, 337, 2],⟨areaIndex (0,2,8),true,(356127/1000000)⟩⟩, .regular ⟨.polynomial 80,[343, 6, 210],⟨areaIndex (0,3,4),true,(521997/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[345, 338, 12],⟨areaIndex (0,3,9),true,(336569/1000000)⟩⟩, .regular ⟨.polynomial 104,[8, 60, 46],⟨areaIndex (0,4,5),false,(50917/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(50917/100000)⟩, ⟨areaIndex (0,3,9),true,(336569/1000000)⟩, ⟨areaIndex (0,3,4),true,(521997/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(356127/1000000)⟩, ⟨areaIndex (0,2,5),false,(85259/125000)⟩, ⟨areaIndex (0,1,8),true,(165363/500000)⟩,
   ⟨areaIndex (2,7,8),true,(19273/200000)⟩, ⟨areaIndex (2,3,8),true,(105957/500000)⟩, ⟨areaIndex (1,3,8),true,(101427/500000)⟩,
   ⟨areaIndex (0,4,8),true,(55507/200000)⟩, ⟨areaIndex (1,5,7),true,(144557/1000000)⟩, ⟨areaIndex (1,3,7),true,(212433/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 44,[294, 38, 304],⟨areaIndex (0,5,8),false,(496907/1000000)⟩⟩, .regular ⟨.polynomial 81,[342, 341, 26],⟨areaIndex (0,8,9),true,(145391/500000)⟩⟩,
   .regular ⟨.polynomial 82,[62, 329, 24],⟨areaIndex (1,4,7),false,(125079/500000)⟩⟩, .regular ⟨.polynomial 82,[335, 330, 25],⟨areaIndex (1,4,8),true,(296333/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 331, 25],⟨areaIndex (1,5,8),true,(180191/500000)⟩⟩, .regular ⟨.polynomial 96,[0, 24, 309],⟨areaIndex (1,5,9),true,(724807/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[13, 328, 219],⟨areaIndex (2,3,4),true,(57047/125000)⟩⟩, .regular ⟨.polynomial 47,[330, 328, 34],⟨areaIndex (2,4,5),true,(13403/40000)⟩⟩,
   .regular ⟨.polynomial 48,[329, 14, 29],⟨areaIndex (2,5,8),true,(31219/100000)⟩⟩, .regular ⟨.polynomial 84,[330, 297, 21],⟨areaIndex (5,7,9),false,(234357/500000)⟩⟩,
   .support 85 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [27, 80] ⟨areaIndex (0,2,5),true,(99293/500000)⟩, .support 97 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [38, 8] ⟨areaIndex (1,4,5),true,(112621/1000000)⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(112621/1000000)⟩, ⟨areaIndex (0,2,5),true,(99293/500000)⟩, ⟨areaIndex (5,7,9),false,(234357/500000)⟩,
   ⟨areaIndex (2,5,8),true,(31219/100000)⟩, ⟨areaIndex (2,4,5),true,(13403/40000)⟩, ⟨areaIndex (2,3,4),true,(57047/125000)⟩,
   ⟨areaIndex (1,5,9),true,(724807/1000000)⟩, ⟨areaIndex (1,5,8),true,(180191/500000)⟩, ⟨areaIndex (1,4,8),true,(296333/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(125079/500000)⟩, ⟨areaIndex (0,8,9),true,(145391/500000)⟩, ⟨areaIndex (0,5,8),false,(496907/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 72] ⟨areaIndex (0,1,4),true,(46029/250000)⟩, .regular ⟨.polynomial 105,[13],⟨areaIndex (0,1,5),false,(50917/100000)⟩⟩,
   .regular ⟨.polynomial 55,[57],⟨areaIndex (3,4,5),false,(304877/1000000)⟩⟩, .regular ⟨.polynomial 56,[8],⟨areaIndex (2,4,5),false,(67953/125000)⟩⟩,
   .regular ⟨.polynomial 56,[8],⟨areaIndex (2,3,4),false,(26597/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[79, 344, 358, 46, 370, 67],⟨areaIndex (0,2,7),false,(338293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[80, 345, 359, 47, 4, 17],⟨areaIndex (0,5,7),false,(25587/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[81, 346, 360, 48, 8, 50, 77],⟨areaIndex (2,5,7),false,(216387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,8, false⟩,[82, 347, 361, 49, 23, 83],⟨areaIndex (2,7,8),true,(12207/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[83, 348, 362, 50, 67, 65, 44],⟨areaIndex (4,7,9),true,(168313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[84, 349, 363, 51, 77, 17],⟨areaIndex (5,7,8),true,(24833/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,9, true⟩,[85, 350, 364, 52, 68, 17, 327],⟨areaIndex (5,7,9),true,(165389/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(165389/500000)⟩, ⟨areaIndex (5,7,8),true,(24833/200000)⟩, ⟨areaIndex (4,7,9),true,(168313/500000)⟩,
   ⟨areaIndex (2,7,8),true,(12207/125000)⟩, ⟨areaIndex (2,5,7),false,(216387/1000000)⟩, ⟨areaIndex (0,5,7),false,(25587/62500)⟩,
   ⟨areaIndex (0,2,7),false,(338293/1000000)⟩, ⟨areaIndex (2,3,4),false,(26597/40000)⟩, ⟨areaIndex (2,4,5),false,(67953/125000)⟩,
   ⟨areaIndex (3,4,5),false,(304877/1000000)⟩, ⟨areaIndex (0,1,5),false,(50917/100000)⟩, ⟨areaIndex (0,1,4),true,(46029/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[86, 351, 365, 53, 22, 43],⟨areaIndex (7,8,9),true,(106191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[320, 3, 365, 45, 378, 62, 361],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[321, 49, 24, 35, 379, 63, 362],⟨areaIndex (1,2,8),true,(80851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[321, 331, 25, 82, 13, 326],⟨areaIndex (0,1,8),false,(491539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[322, 332, 26, 83, 322],⟨areaIndex (0,5,8),false,(99271/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,4, false⟩,[323, 333, 27, 84, 16, 17, 321],⟨areaIndex (1,4,8),false,(447683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[324, 334, 28, 85, 381, 321],⟨areaIndex (1,5,8),false,(529339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[325, 335, 29, 86, 20, 319],⟨areaIndex (2,5,8),false,(223801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[326, 336, 30, 87, 78, 62],⟨areaIndex (4,8,9),true,(56333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[327, 337, 31, 88, 50, 23],⟨areaIndex (5,7,8),false,(237491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[326, 1, 53, 30, 385, 378, 79],⟨areaIndex (0,5,8),true,(300779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[4, 12, 362, 45, 4],⟨areaIndex (1,5,7),false,(156087/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(156087/500000)⟩, ⟨areaIndex (0,5,8),true,(300779/1000000)⟩, ⟨areaIndex (5,7,8),false,(237491/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(56333/500000)⟩, ⟨areaIndex (2,5,8),false,(223801/500000)⟩, ⟨areaIndex (1,5,8),false,(529339/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(447683/1000000)⟩, ⟨areaIndex (0,5,8),false,(99271/200000)⟩, ⟨areaIndex (0,1,8),false,(491539/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(80851/500000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (7,8,9),true,(106191/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[20, 63, 357, 359, 19, 21],⟨areaIndex (3,4,7),false,(489579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[21, 64, 358, 360, 21],⟨areaIndex (4,5,7),false,(44703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[326, 14, 50, 359, 326],⟨areaIndex (2,7,9),false,(203559/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[327, 343, 57, 30, 43, 335],⟨areaIndex (0,2,8),false,(567793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[328, 344, 58, 31, 376, 331],⟨areaIndex (1,8,9),false,(479419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[329, 345, 59, 32, 84, 65],⟨areaIndex (3,5,8),true,(61351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[5, 64, 354, 255, 27, 4],⟨areaIndex (4,5,8),false,(277803/1000000)⟩⟩, .regular ⟨.polynomial 86,[384, 65],⟨areaIndex (0,4,9),true,(710183/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[385, 21],⟨areaIndex (0,5,9),true,(144803/200000)⟩⟩, .regular ⟨.polynomial 87,[372, 20],⟨areaIndex (1,4,9),true,(706041/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[25, 358],⟨areaIndex (2,3,5),true,(348753/500000)⟩⟩, .regular ⟨.polynomial 1,[26, 22],⟨areaIndex (2,5,9),true,(710697/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(710697/1000000)⟩, ⟨areaIndex (2,3,5),true,(348753/500000)⟩, ⟨areaIndex (1,4,9),true,(706041/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(144803/200000)⟩, ⟨areaIndex (0,4,9),true,(710183/1000000)⟩, ⟨areaIndex (4,5,8),false,(277803/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(61351/500000)⟩, ⟨areaIndex (1,8,9),false,(479419/1000000)⟩, ⟨areaIndex (0,2,8),false,(567793/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(203559/500000)⟩, ⟨areaIndex (4,5,7),false,(44703/125000)⟩, ⟨areaIndex (3,4,7),false,(489579/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 58,[63, 389, 27],⟨areaIndex (0,2,8),true,(178709/500000)⟩⟩, .regular ⟨.polynomial 60,[395, 14, 7],⟨areaIndex (0,3,5),true,(516481/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[391, 390, 25],⟨areaIndex (0,8,9),true,(292191/1000000)⟩⟩, .regular ⟨.polynomial 62,[25, 383, 374],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[62, 379, 29],⟨areaIndex (1,5,8),true,(180861/500000)⟩⟩, .regular ⟨.polynomial 99,[0, 72, 357],⟨areaIndex (1,5,9),true,(726147/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[375, 33, 31],⟨areaIndex (2,5,8),true,(314821/1000000)⟩⟩, .regular ⟨.polynomial 6,[343, 0, 359],⟨areaIndex (2,8,9),false,(16923/40000)⟩⟩,
   .regular ⟨.polynomial 91,[14, 368, 33],⟨areaIndex (3,5,7),true,(339867/1000000)⟩⟩, .regular ⟨.polynomial 10,[410, 9, 46, 393, 353],⟨areaIndex (1,2,5),true,(145521/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 82, 10, 374, 288],⟨areaIndex (4,5,9),true,(58509/500000)⟩⟩, .regular ⟨.polynomial 100,[76, 386, 400, 69, 25],⟨areaIndex (0,1,7),true,(156083/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(156083/1000000)⟩, ⟨areaIndex (4,5,9),true,(58509/500000)⟩, ⟨areaIndex (1,2,5),true,(145521/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(339867/1000000)⟩, ⟨areaIndex (2,8,9),false,(16923/40000)⟩, ⟨areaIndex (2,5,8),true,(314821/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(726147/1000000)⟩, ⟨areaIndex (1,5,8),true,(180861/500000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(292191/1000000)⟩, ⟨areaIndex (0,3,5),true,(516481/1000000)⟩, ⟨areaIndex (0,2,8),true,(178709/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 92,[34, 36, 76, 381, 21],⟨areaIndex (1,5,7),true,(149321/1000000)⟩⟩, .regular ⟨.polynomial 20,[384, 37, 382, 39, 22],⟨areaIndex (4,5,7),true,(76229/500000)⟩⟩,
   .regular ⟨.polynomial 101,[13, 389, 403, 35, 34],⟨areaIndex (2,7,8),true,(49109/500000)⟩⟩, .regular ⟨.polynomial 93,[68, 367, 12, 10, 34],⟨areaIndex (1,8,9),true,(137451/500000)⟩⟩,
   .regular ⟨.polynomial 70,[405, 0, 13, 391, 36],⟨areaIndex (7,8,9),true,(53647/500000)⟩⟩, .regular ⟨.polynomial 25,[66, 6, 20, 379, 360],⟨areaIndex (3,5,9),true,(121251/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 370, 15, 7, 360],⟨areaIndex (4,8,9),true,(113889/1000000)⟩⟩, .regular ⟨.polynomial 71,[399, 413, 394, 69, 63, 414, 369],⟨areaIndex (4,7,8),true,(111409/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[7, 414, 395, 18, 15, 415, 370],⟨areaIndex (5,7,8),true,(125613/1000000)⟩⟩, .regular ⟨.polynomial 29,[65, 409, 2, 9, 23, 410, 28],⟨areaIndex (0,4,7),true,(231523/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[17, 410, 374, 10, 16, 411, 51],⟨areaIndex (1,8,9),true,(282583/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 411, 375, 86, 23, 412, 52],⟨areaIndex (2,8,9),true,(54169/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(54169/200000)⟩, ⟨areaIndex (1,8,9),true,(282583/1000000)⟩, ⟨areaIndex (0,4,7),true,(231523/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125613/1000000)⟩, ⟨areaIndex (4,7,8),true,(111409/1000000)⟩, ⟨areaIndex (4,8,9),true,(113889/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(121251/1000000)⟩, ⟨areaIndex (7,8,9),true,(53647/500000)⟩, ⟨areaIndex (1,8,9),true,(137451/500000)⟩,
   ⟨areaIndex (2,7,8),true,(49109/500000)⟩, ⟨areaIndex (4,5,7),true,(76229/500000)⟩, ⟨areaIndex (1,5,7),true,(149321/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 30,[17, 412, 376, 87, 24, 413, 16],⟨areaIndex (0,5,7),true,(131043/500000)⟩⟩, .regular ⟨.polynomial 75,[377, 13, 22, 12, 28, 400, 44],⟨areaIndex (1,7,9),true,(252801/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[63, 401, 395, 79, 1, 47, 43],⟨areaIndex (0,2,7),true,(173057/1000000)⟩⟩, .regular ⟨.polynomial 76,[422, 4, 415, 83, 76, 402, 47],⟨areaIndex (3,7,9),true,(38881/250000)⟩⟩,
   .regular ⟨.polynomial 77,[29, 403, 19, 49, 397, 84, 45],⟨areaIndex (2,3,7),true,(262007/1000000)⟩⟩, .regular ⟨.polynomial 78,[398, 6, 53, 50, 29, 404, 46],⟨areaIndex (2,7,9),true,(55111/200000)⟩⟩,
   .regular ⟨.polynomial 35,[390, 20, 405, 31, 86, 399, 46],⟨areaIndex (1,3,7),true,(108653/500000)⟩⟩, .regular ⟨.polynomial 102,[432, 10, 52, 6, 84, 400, 39],⟨areaIndex (1,5,7),true,(18673/125000)⟩⟩,
   .regular ⟨.polynomial 38,[67, 384, 76, 35, 85, 21, 371],⟨areaIndex (0,4,8),true,(141401/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 385, 393, 27, 408, 15, 71],⟨areaIndex (1,3,8),true,(211253/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 386, 394, 34, 19, 16, 72],⟨areaIndex (2,3,8),true,(218407/1000000)⟩⟩, .regular ⟨.polynomial 106,[23, 10, 47],⟨areaIndex (0,1,5),true,(21199/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(21199/200000)⟩, ⟨areaIndex (2,3,8),true,(218407/1000000)⟩, ⟨areaIndex (1,3,8),true,(211253/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(141401/500000)⟩, ⟨areaIndex (1,5,7),true,(18673/125000)⟩, ⟨areaIndex (1,3,7),true,(108653/500000)⟩,
   ⟨areaIndex (2,7,9),true,(55111/200000)⟩, ⟨areaIndex (2,3,7),true,(262007/1000000)⟩, ⟨areaIndex (3,7,9),true,(38881/250000)⟩,
   ⟨areaIndex (0,2,7),true,(173057/1000000)⟩, ⟨areaIndex (1,7,9),true,(252801/1000000)⟩, ⟨areaIndex (0,5,7),true,(131043/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 103,[24, 425, 411],⟨areaIndex (0,1,8),true,(342083/1000000)⟩⟩, .regular ⟨.polynomial 107,[10, 12, 65],⟨areaIndex (0,2,5),true,(54689/250000)⟩⟩,
   .regular ⟨.polynomial 79,[68, 67, 407],⟨areaIndex (0,2,5),false,(130937/200000)⟩⟩, .regular ⟨.polynomial 95,[12, 428, 24],⟨areaIndex (0,2,8),true,(14571/40000)⟩⟩,
   .regular ⟨.polynomial 80,[434, 7, 301],⟨areaIndex (0,3,4),true,(16477/31250)⟩⟩, .regular ⟨.polynomial 43,[436, 429, 13],⟨areaIndex (0,3,9),true,(85381/250000)⟩⟩,
   .regular ⟨.polynomial 104,[9, 61, 47],⟨areaIndex (0,4,5),false,(122839/250000)⟩⟩, .regular ⟨.polynomial 44,[385, 40, 395],⟨areaIndex (0,5,8),false,(247473/500000)⟩⟩,
   .regular ⟨.polynomial 81,[433, 432, 27],⟨areaIndex (0,8,9),true,(146647/500000)⟩⟩, .regular ⟨.polynomial 82,[63, 420, 25],⟨areaIndex (1,4,7),false,(121637/500000)⟩⟩,
   .regular ⟨.polynomial 82,[426, 421, 26],⟨areaIndex (1,4,8),true,(297409/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 422, 26],⟨areaIndex (1,5,8),true,(367997/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(367997/1000000)⟩, ⟨areaIndex (1,4,8),true,(297409/1000000)⟩, ⟨areaIndex (1,4,7),false,(121637/500000)⟩,
   ⟨areaIndex (0,8,9),true,(146647/500000)⟩, ⟨areaIndex (0,5,8),false,(247473/500000)⟩, ⟨areaIndex (0,4,5),false,(122839/250000)⟩,
   ⟨areaIndex (0,3,9),true,(85381/250000)⟩, ⟨areaIndex (0,3,4),true,(16477/31250)⟩, ⟨areaIndex (0,2,8),true,(14571/40000)⟩,
   ⟨areaIndex (0,2,5),false,(130937/200000)⟩, ⟨areaIndex (0,2,5),true,(54689/250000)⟩, ⟨areaIndex (0,1,8),true,(342083/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 96,[0, 25, 400],⟨areaIndex (1,5,9),true,(37179/50000)⟩⟩, .regular ⟨.polynomial 83,[14, 419, 310],⟨areaIndex (2,3,4),true,(462869/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[421, 419, 36],⟨areaIndex (2,4,5),true,(169229/500000)⟩⟩, .regular ⟨.polynomial 48,[420, 36, 30],⟨areaIndex (2,5,8),true,(316831/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[421, 388, 22],⟨areaIndex (5,7,9),false,(462341/1000000)⟩⟩, .support 97 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [39, 7] ⟨areaIndex (1,4,5),true,(58101/500000)⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 72] ⟨areaIndex (0,1,4),true,(192381/1000000)⟩, .regular ⟨.polynomial 105,[19],⟨areaIndex (0,4,5),true,(21199/200000)⟩⟩,
   .regular ⟨.polynomial 105,[13],⟨areaIndex (0,1,5),false,(122839/250000)⟩⟩, .regular ⟨.polynomial 55,[58],⟨areaIndex (3,4,5),false,(151247/500000)⟩⟩,
   .regular ⟨.polynomial 56,[8],⟨areaIndex (2,4,5),false,(537131/1000000)⟩⟩, .regular ⟨.polynomial 56,[8],⟨areaIndex (2,3,4),false,(330771/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(330771/500000)⟩, ⟨areaIndex (2,4,5),false,(537131/1000000)⟩, ⟨areaIndex (3,4,5),false,(151247/500000)⟩,
   ⟨areaIndex (0,1,5),false,(122839/250000)⟩, ⟨areaIndex (0,4,5),true,(21199/200000)⟩, ⟨areaIndex (0,1,4),true,(192381/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(58101/500000)⟩, ⟨areaIndex (5,7,9),false,(462341/1000000)⟩, ⟨areaIndex (2,5,8),true,(316831/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(169229/500000)⟩, ⟨areaIndex (2,3,4),true,(462869/1000000)⟩, ⟨areaIndex (1,5,9),true,(37179/50000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[80, 435, 449, 48, 461, 68],⟨areaIndex (0,2,7),false,(335343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[81, 436, 450, 49, 4, 17],⟨areaIndex (0,5,7),false,(400623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[82, 437, 451, 50, 24, 52, 78],⟨areaIndex (2,5,7),false,(209307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,8, false⟩,[83, 438, 452, 51, 23, 84],⟨areaIndex (2,7,8),true,(19903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[84, 439, 453, 52, 68, 66, 45],⟨areaIndex (4,7,9),true,(42343/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[85, 440, 454, 53, 78, 17],⟨areaIndex (5,7,8),true,(126533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,9, true⟩,[86, 441, 455, 54, 69, 17, 418],⟨areaIndex (5,7,9),true,(335479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[87, 442, 456, 55, 22, 44],⟨areaIndex (7,8,9),true,(27239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[411, 3, 456, 46, 469, 64, 452],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[412, 50, 24, 36, 470, 65, 453],⟨areaIndex (1,2,8),true,(2536/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[412, 422, 25, 83, 13, 417],⟨areaIndex (0,1,8),false,(485419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[413, 423, 26, 84, 413],⟨areaIndex (0,5,8),false,(493843/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(493843/1000000)⟩, ⟨areaIndex (0,1,8),false,(485419/1000000)⟩, ⟨areaIndex (1,2,8),true,(2536/15625)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (7,8,9),true,(27239/250000)⟩, ⟨areaIndex (5,7,9),true,(335479/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(126533/1000000)⟩, ⟨areaIndex (4,7,9),true,(42343/125000)⟩, ⟨areaIndex (2,7,8),true,(19903/200000)⟩,
   ⟨areaIndex (2,5,7),false,(209307/1000000)⟩, ⟨areaIndex (0,5,7),false,(400623/1000000)⟩, ⟨areaIndex (0,2,7),false,(335343/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,1,4, false⟩,[414, 424, 27, 85, 17, 18, 412],⟨areaIndex (1,4,8),false,(221371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[415, 425, 28, 86, 37, 412],⟨areaIndex (1,5,8),false,(262619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[416, 426, 29, 87, 36, 410],⟨areaIndex (2,5,8),false,(443099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[417, 427, 30, 88, 79, 64],⟨areaIndex (4,8,9),true,(28509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[418, 428, 31, 89, 51, 23],⟨areaIndex (5,7,8),false,(115863/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[417, 1, 54, 30, 41, 21, 80],⟨areaIndex (0,5,8),true,(155761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 64, 447, 449, 18, 20],⟨areaIndex (3,4,7),false,(96967/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[20, 65, 448, 450, 20],⟨areaIndex (4,5,7),false,(351131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[416, 13, 50, 449, 416],⟨areaIndex (2,7,9),false,(402417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[417, 433, 57, 29, 42, 425],⟨areaIndex (0,2,8),false,(553351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[418, 434, 58, 30, 83, 64],⟨areaIndex (3,5,8),true,(7769/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 63, 443, 344, 25, 3],⟨areaIndex (4,5,8),false,(136301/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(136301/500000)⟩, ⟨areaIndex (3,5,8),true,(7769/62500)⟩, ⟨areaIndex (0,2,8),false,(553351/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(402417/1000000)⟩, ⟨areaIndex (4,5,7),false,(351131/1000000)⟩, ⟨areaIndex (3,4,7),false,(96967/200000)⟩,
   ⟨areaIndex (0,5,8),true,(155761/500000)⟩, ⟨areaIndex (5,7,8),false,(115863/500000)⟩, ⟨areaIndex (4,8,9),true,(28509/250000)⟩,
   ⟨areaIndex (2,5,8),false,(443099/1000000)⟩, ⟨areaIndex (1,5,8),false,(262619/500000)⟩, ⟨areaIndex (1,4,8),false,(221371/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 86,[473, 64],⟨areaIndex (0,4,9),true,(711259/1000000)⟩⟩, .regular ⟨.polynomial 0,[474, 19],⟨areaIndex (0,5,9),true,(726383/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[22, 446],⟨areaIndex (2,3,5),true,(139873/200000)⟩⟩, .regular ⟨.polynomial 1,[23, 19],⟨areaIndex (2,5,9),true,(715321/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[61, 477, 24],⟨areaIndex (0,2,8),true,(91393/250000)⟩⟩, .regular ⟨.polynomial 89,[478, 477, 21],⟨areaIndex (0,8,9),true,(73739/250000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 470, 461],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 63,[59, 466, 25],⟨areaIndex (1,5,8),true,(368917/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 69, 444],⟨areaIndex (1,5,9),true,(1489/2000)⟩⟩, .regular ⟨.polynomial 90,[462, 29, 27],⟨areaIndex (2,5,8),true,(39881/125000)⟩⟩,
   .regular ⟨.polynomial 6,[430, 0, 446],⟨areaIndex (2,8,9),false,(13089/31250)⟩⟩, .regular ⟨.polynomial 91,[12, 455, 29],⟨areaIndex (3,5,7),true,(343837/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(343837/1000000)⟩, ⟨areaIndex (2,8,9),false,(13089/31250)⟩, ⟨areaIndex (2,5,8),true,(39881/125000)⟩,
   ⟨areaIndex (1,5,9),true,(1489/2000)⟩, ⟨areaIndex (1,5,8),true,(368917/1000000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩,
   ⟨areaIndex (0,8,9),true,(73739/250000)⟩, ⟨areaIndex (0,2,8),true,(91393/250000)⟩, ⟨areaIndex (2,5,9),true,(715321/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(139873/200000)⟩, ⟨areaIndex (0,5,9),true,(726383/1000000)⟩, ⟨areaIndex (0,4,9),true,(711259/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 10,[497, 8, 58, 480, 440],⟨areaIndex (1,2,5),true,(149489/1000000)⟩⟩, .regular ⟨.polynomial 16,[46, 79, 9, 461, 375],⟨areaIndex (4,5,9),true,(1853/15625)⟩⟩,
   .regular ⟨.polynomial 100,[73, 473, 487, 66, 21],⟨areaIndex (0,1,7),true,(165137/1000000)⟩⟩, .regular ⟨.polynomial 92,[30, 32, 73, 468, 18],⟨areaIndex (1,5,7),true,(154273/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[11, 475, 489, 30, 29],⟨areaIndex (2,7,8),true,(50567/500000)⟩⟩, .regular ⟨.polynomial 108,[23, 476, 490, 9, 30],⟨areaIndex (5,7,8),true,(130363/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[65, 454, 12, 10, 30],⟨areaIndex (1,8,9),true,(142381/500000)⟩⟩, .regular ⟨.polynomial 70,[492, 0, 13, 478, 32],⟨areaIndex (7,8,9),true,(55533/500000)⟩⟩,
   .regular ⟨.polynomial 25,[62, 6, 18, 466, 447],⟨areaIndex (3,5,9),true,(122771/1000000)⟩⟩, .regular ⟨.polynomial 26,[20, 457, 15, 7, 447],⟨areaIndex (4,8,9),true,(57449/500000)⟩⟩,
   .regular ⟨.polynomial 71,[486, 500, 481, 65, 59, 501, 456],⟨areaIndex (4,7,8),true,(14023/125000)⟩⟩, .regular ⟨.polynomial 74,[15, 495, 459, 8, 14, 496, 45],⟨areaIndex (1,8,9),true,(296801/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(296801/1000000)⟩, ⟨areaIndex (4,7,8),true,(14023/125000)⟩, ⟨areaIndex (4,8,9),true,(57449/500000)⟩,
   ⟨areaIndex (3,5,9),true,(122771/1000000)⟩, ⟨areaIndex (7,8,9),true,(55533/500000)⟩, ⟨areaIndex (1,8,9),true,(142381/500000)⟩,
   ⟨areaIndex (5,7,8),true,(130363/1000000)⟩, ⟨areaIndex (2,7,8),true,(50567/500000)⟩, ⟨areaIndex (1,5,7),true,(154273/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(165137/1000000)⟩, ⟨areaIndex (4,5,9),true,(1853/15625)⟩, ⟨areaIndex (1,2,5),true,(149489/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 30,[14, 496, 460, 81, 20, 497, 46],⟨areaIndex (2,8,9),true,(280289/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 497, 461, 82, 21, 498, 14],⟨areaIndex (0,5,7),true,(268093/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[59, 499, 479, 77, 481, 32, 28],⟨areaIndex (4,5,7),true,(156769/1000000)⟩⟩, .regular ⟨.polynomial 33,[463, 494, 470, 57, 6, 64, 451],⟨areaIndex (3,5,8),true,(62541/500000)⟩⟩,
   .regular ⟨.polynomial 75,[464, 13, 22, 12, 26, 487, 40],⟨areaIndex (1,7,9),true,(4063/15625)⟩⟩, .regular ⟨.polynomial 34,[75, 488, 482, 76, 3, 43, 39],⟨areaIndex (0,2,7),true,(182147/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[509, 6, 502, 80, 72, 489, 43],⟨areaIndex (3,7,9),true,(10173/62500)⟩⟩, .regular ⟨.polynomial 77,[28, 490, 19, 45, 484, 81, 41],⟨areaIndex (2,3,7),true,(53497/200000)⟩⟩,
   .regular ⟨.polynomial 78,[485, 8, 49, 46, 28, 491, 42],⟨areaIndex (2,7,9),true,(2263/8000)⟩⟩, .regular ⟨.polynomial 35,[477, 20, 492, 30, 83, 486, 42],⟨areaIndex (1,3,7),true,(89/400)⟩⟩,
   .regular ⟨.polynomial 102,[519, 16, 48, 8, 81, 487, 36],⟨areaIndex (1,5,7),true,(158037/1000000)⟩⟩, .regular ⟨.polynomial 38,[64, 471, 72, 33, 82, 21, 458],⟨areaIndex (0,4,8),true,(287111/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(287111/1000000)⟩, ⟨areaIndex (1,5,7),true,(158037/1000000)⟩, ⟨areaIndex (1,3,7),true,(89/400)⟩,
   ⟨areaIndex (2,7,9),true,(2263/8000)⟩, ⟨areaIndex (2,3,7),true,(53497/200000)⟩, ⟨areaIndex (3,7,9),true,(10173/62500)⟩,
   ⟨areaIndex (0,2,7),true,(182147/1000000)⟩, ⟨areaIndex (1,7,9),true,(4063/15625)⟩, ⟨areaIndex (3,5,8),true,(62541/500000)⟩,
   ⟨areaIndex (4,5,7),true,(156769/1000000)⟩, ⟨areaIndex (0,5,7),true,(268093/1000000)⟩, ⟨areaIndex (2,8,9),true,(280289/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 39,[2, 472, 480, 27, 495, 15, 67],⟨areaIndex (1,3,8),true,(219207/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 473, 481, 33, 20, 16, 68],⟨areaIndex (2,3,8),true,(112273/500000)⟩⟩,
   .regular ⟨.polynomial 110,[85, 44, 48],⟨areaIndex (0,1,5),true,(128367/1000000)⟩⟩, .regular ⟨.polynomial 103,[24, 512, 498],⟨areaIndex (0,1,8),true,(351137/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[10, 14, 61],⟨areaIndex (0,2,5),true,(240933/1000000)⟩⟩, .regular ⟨.polynomial 79,[64, 63, 494],⟨areaIndex (0,2,5),false,(321483/500000)⟩⟩,
   .regular ⟨.polynomial 95,[12, 515, 25],⟨areaIndex (0,2,8),true,(376281/1000000)⟩⟩, .regular ⟨.polynomial 43,[522, 515, 12],⟨areaIndex (0,3,9),true,(10899/31250)⟩⟩,
   .regular ⟨.polynomial 104,[8, 56, 44],⟨areaIndex (0,4,5),false,(239667/500000)⟩⟩, .regular ⟨.polynomial 44,[471, 39, 481],⟨areaIndex (0,5,8),false,(492181/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[519, 518, 26],⟨areaIndex (0,8,9),true,(148533/500000)⟩⟩, .regular ⟨.polynomial 111,[84, 57, 47],⟨areaIndex (1,4,5),false,(500431/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(500431/1000000)⟩, ⟨areaIndex (0,8,9),true,(148533/500000)⟩, ⟨areaIndex (0,5,8),false,(492181/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(239667/500000)⟩, ⟨areaIndex (0,3,9),true,(10899/31250)⟩, ⟨areaIndex (0,2,8),true,(376281/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(321483/500000)⟩, ⟨areaIndex (0,2,5),true,(240933/1000000)⟩, ⟨areaIndex (0,1,8),true,(351137/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(128367/1000000)⟩, ⟨areaIndex (2,3,8),true,(112273/500000)⟩, ⟨areaIndex (1,3,8),true,(219207/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 82,[512, 507, 25],⟨areaIndex (1,4,8),true,(37273/125000)⟩⟩, .regular ⟨.polynomial 46,[14, 508, 31],⟨areaIndex (1,5,8),true,(1907/5000)⟩⟩,
   .regular ⟨.polynomial 96,[0, 26, 486],⟨areaIndex (1,5,9),true,(771201/1000000)⟩⟩, .regular ⟨.polynomial 83,[13, 505, 396],⟨areaIndex (2,3,4),true,(29313/62500)⟩⟩,
   .regular ⟨.polynomial 112,[20, 505, 40],⟨areaIndex (2,3,5),true,(352161/500000)⟩⟩, .regular ⟨.polynomial 47,[508, 506, 26],⟨areaIndex (2,4,5),true,(342769/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[507, 37, 36],⟨areaIndex (2,5,8),true,(324497/1000000)⟩⟩, .regular ⟨.polynomial 84,[508, 475, 22],⟨areaIndex (5,7,9),false,(455021/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 476, 492],⟨areaIndex (2,8,9),false,(413399/1000000)⟩⟩, .regular ⟨.polynomial 50,[29, 501, 39],⟨areaIndex (3,5,7),true,(69689/200000)⟩⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [18, 69] ⟨areaIndex (0,1,4),true,(199169/1000000)⟩, .regular ⟨.polynomial 105,[20],⟨areaIndex (0,4,5),true,(128367/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(128367/1000000)⟩, ⟨areaIndex (0,1,4),true,(199169/1000000)⟩, ⟨areaIndex (3,5,7),true,(69689/200000)⟩,
   ⟨areaIndex (2,8,9),false,(413399/1000000)⟩, ⟨areaIndex (5,7,9),false,(455021/1000000)⟩, ⟨areaIndex (2,5,8),true,(324497/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(342769/1000000)⟩, ⟨areaIndex (2,3,5),true,(352161/500000)⟩, ⟨areaIndex (2,3,4),true,(29313/62500)⟩,
   ⟨areaIndex (1,5,9),true,(771201/1000000)⟩, ⟨areaIndex (1,5,8),true,(1907/5000)⟩, ⟨areaIndex (1,4,8),true,(37273/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 105,[15],⟨areaIndex (0,1,5),false,(239667/500000)⟩⟩, .regular ⟨.polynomial 55,[8],⟨areaIndex (3,4,5),false,(147839/500000)⟩⟩,
   .regular ⟨.polynomial 56,[10],⟨areaIndex (2,4,5),false,(33187/62500)⟩⟩, .regular ⟨.polynomial 56,[9],⟨areaIndex (2,3,4),false,(657231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[77, 523, 537, 49, 549, 66],⟨areaIndex (0,2,7),false,(20219/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[78, 524, 538, 50, 4, 19],⟨areaIndex (0,5,7),false,(15817/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[79, 525, 539, 51, 25, 53, 75],⟨areaIndex (2,5,7),false,(49629/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,8, false⟩,[80, 526, 540, 52, 24, 81],⟨areaIndex (2,7,8),true,(20637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[81, 527, 541, 53, 74, 18],⟨areaIndex (5,7,8),true,(66377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,9, true⟩,[82, 528, 542, 54, 67, 18, 505],⟨areaIndex (5,7,9),true,(172141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[83, 529, 543, 55, 23, 46],⟨areaIndex (7,8,9),true,(113777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[498, 49, 24, 35, 556, 64, 539],⟨areaIndex (1,2,8),true,(40799/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(40799/250000)⟩, ⟨areaIndex (7,8,9),true,(113777/1000000)⟩, ⟨areaIndex (5,7,9),true,(172141/500000)⟩,
   ⟨areaIndex (5,7,8),true,(66377/500000)⟩, ⟨areaIndex (2,7,8),true,(20637/200000)⟩, ⟨areaIndex (2,5,7),false,(49629/250000)⟩,
   ⟨areaIndex (0,5,7),false,(15817/40000)⟩, ⟨areaIndex (0,2,7),false,(20219/62500)⟩, ⟨areaIndex (2,3,4),false,(657231/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(33187/62500)⟩, ⟨areaIndex (3,4,5),false,(147839/500000)⟩, ⟨areaIndex (0,1,5),false,(239667/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[498, 508, 25, 78, 11, 503],⟨areaIndex (0,1,8),false,(48101/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[499, 509, 26, 79, 499],⟨areaIndex (0,5,8),false,(490071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[500, 510, 27, 80, 35, 497],⟨areaIndex (1,5,8),false,(64847/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[501, 511, 28, 81, 74, 61],⟨areaIndex (4,8,9),true,(57591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[502, 512, 29, 82, 50, 20],⟨areaIndex (5,7,8),false,(112517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[501, 1, 53, 28, 38, 17, 75],⟨areaIndex (0,5,8),true,(4097/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[3, 9, 537, 43, 3],⟨areaIndex (1,5,7),false,(146511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,4,5, true⟩,[4, 10, 538, 44, 31, 79],⟨areaIndex (4,5,7),false,(85329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,2, true⟩,[503, 516, 56, 30, 565, 38, 508],⟨areaIndex (0,2,8),false,(68337/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 54, 534, 536, 17, 19],⟨areaIndex (3,4,7),false,(239399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[502, 12, 49, 535, 502],⟨areaIndex (2,7,9),false,(196807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,8,9, false⟩,[503, 13, 50, 536, 26, 519],⟨areaIndex (7,8,9),false,(194727/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(194727/1000000)⟩, ⟨areaIndex (2,7,9),false,(196807/500000)⟩, ⟨areaIndex (3,4,7),false,(239399/500000)⟩,
   ⟨areaIndex (0,2,8),false,(68337/125000)⟩, ⟨areaIndex (4,5,7),false,(85329/250000)⟩, ⟨areaIndex (1,5,7),false,(146511/500000)⟩,
   ⟨areaIndex (0,5,8),true,(4097/12500)⟩, ⟨areaIndex (5,7,8),false,(112517/500000)⟩, ⟨areaIndex (4,8,9),true,(57591/500000)⟩,
   ⟨areaIndex (1,5,8),false,(64847/125000)⟩, ⟨areaIndex (0,5,8),false,(490071/1000000)⟩, ⟨areaIndex (0,1,8),false,(48101/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[504, 520, 59, 29, 31, 63],⟨areaIndex (3,5,8),true,(126779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[3, 62, 529, 430, 23, 5],⟨areaIndex (4,5,8),false,(264327/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[559, 63],⟨areaIndex (0,4,9),true,(356017/500000)⟩⟩, .regular ⟨.polynomial 0,[560, 18],⟨areaIndex (0,5,9),true,(183151/250000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 17],⟨areaIndex (2,5,9),true,(180953/250000)⟩⟩, .regular ⟨.polynomial 58,[59, 562, 21],⟨areaIndex (0,2,8),true,(94583/250000)⟩⟩,
   .regular ⟨.polynomial 89,[563, 562, 19],⟨areaIndex (0,8,9),true,(299777/1000000)⟩⟩, .regular ⟨.polynomial 63,[56, 550, 22],⟨areaIndex (1,5,8),true,(383791/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 68, 528],⟨areaIndex (1,5,9),true,(96699/125000)⟩⟩, .regular ⟨.polynomial 113,[61, 546, 35],⟨areaIndex (2,3,5),true,(70893/100000)⟩⟩,
   .regular ⟨.polynomial 90,[547, 26, 25],⟨areaIndex (2,5,8),true,(328939/1000000)⟩⟩, .regular ⟨.polynomial 6,[515, 0, 531],⟨areaIndex (2,8,9),false,(408957/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(408957/1000000)⟩, ⟨areaIndex (2,5,8),true,(328939/1000000)⟩, ⟨areaIndex (2,3,5),true,(70893/100000)⟩,
   ⟨areaIndex (1,5,9),true,(96699/125000)⟩, ⟨areaIndex (1,5,8),true,(383791/1000000)⟩, ⟨areaIndex (0,8,9),true,(299777/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(94583/250000)⟩, ⟨areaIndex (2,5,9),true,(180953/250000)⟩, ⟨areaIndex (0,5,9),true,(183151/250000)⟩,
   ⟨areaIndex (0,4,9),true,(356017/500000)⟩, ⟨areaIndex (4,5,8),false,(264327/1000000)⟩, ⟨areaIndex (3,5,8),true,(126779/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 91,[11, 540, 27],⟨areaIndex (3,5,7),true,(352533/1000000)⟩⟩, .regular ⟨.polynomial 16,[43, 76, 8, 545, 459],⟨areaIndex (4,5,9),true,(120613/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[72, 557, 571, 63, 21],⟨areaIndex (0,1,7),true,(176107/1000000)⟩⟩, .regular ⟨.polynomial 69,[572, 66, 571, 31, 15],⟨areaIndex (0,2,7),true,(184379/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[115, 30, 71, 553, 17],⟨areaIndex (1,5,7),true,(162003/1000000)⟩⟩, .regular ⟨.polynomial 101,[11, 560, 574, 29, 28],⟨areaIndex (2,7,8),true,(1047/10000)⟩⟩,
   .regular ⟨.polynomial 114,[66, 561, 575, 53, 29],⟨areaIndex (4,7,8),true,(56581/500000)⟩⟩, .regular ⟨.polynomial 108,[25, 562, 576, 11, 30],⟨areaIndex (5,7,8),true,(137573/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[64, 540, 13, 12, 30],⟨areaIndex (1,8,9),true,(1507/5000)⟩⟩, .regular ⟨.polynomial 70,[578, 0, 14, 564, 32],⟨areaIndex (7,8,9),true,(116233/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[62, 8, 18, 552, 533],⟨areaIndex (3,5,9),true,(25041/200000)⟩⟩, .regular ⟨.polynomial 26,[20, 543, 16, 9, 533],⟨areaIndex (4,8,9),true,(58159/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(58159/500000)⟩, ⟨areaIndex (3,5,9),true,(25041/200000)⟩, ⟨areaIndex (7,8,9),true,(116233/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(1507/5000)⟩, ⟨areaIndex (5,7,8),true,(137573/1000000)⟩, ⟨areaIndex (4,7,8),true,(56581/500000)⟩,
   ⟨areaIndex (2,7,8),true,(1047/10000)⟩, ⟨areaIndex (1,5,7),true,(162003/1000000)⟩, ⟨areaIndex (0,2,7),true,(184379/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(176107/1000000)⟩, ⟨areaIndex (4,5,9),true,(120613/1000000)⟩, ⟨areaIndex (3,5,7),true,(352533/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 74,[16, 580, 544, 9, 15, 581, 42],⟨areaIndex (1,8,9),true,(313623/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 581, 545, 9, 20, 582, 43],⟨areaIndex (2,8,9),true,(3637/12500)⟩⟩,
   .regular ⟨.polynomial 30,[15, 582, 546, 10, 21, 583, 14],⟨areaIndex (0,5,7),true,(70333/250000)⟩⟩, .regular ⟨.polynomial 109,[57, 584, 564, 75, 566, 33, 30],⟨areaIndex (4,5,7),true,(81453/500000)⟩⟩,
   .regular ⟨.polynomial 75,[548, 13, 21, 11, 24, 571, 38],⟨areaIndex (1,7,9),true,(135771/500000)⟩⟩, .regular ⟨.polynomial 34,[72, 572, 566, 73, 2, 41, 38],⟨areaIndex (0,2,7),true,(2433/12500)⟩⟩,
   .regular ⟨.polynomial 76,[593, 5, 586, 77, 70, 573, 41],⟨areaIndex (3,7,9),true,(3409/20000)⟩⟩, .regular ⟨.polynomial 77,[21, 574, 18, 43, 568, 78, 40],⟨areaIndex (2,3,7),true,(69321/250000)⟩⟩,
   .regular ⟨.polynomial 78,[569, 7, 46, 44, 27, 575, 41],⟨areaIndex (2,7,9),true,(147141/500000)⟩⟩, .regular ⟨.polynomial 115,[22, 2, 553, 1, 28, 561, 21],⟨areaIndex (3,5,7),true,(91189/250000)⟩⟩,
   .regular ⟨.polynomial 102,[603, 14, 46, 7, 78, 571, 37],⟨areaIndex (1,5,7),true,(167117/1000000)⟩⟩, .regular ⟨.polynomial 38,[60, 555, 70, 31, 79, 21, 542],⟨areaIndex (0,4,8),true,(146083/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(146083/500000)⟩, ⟨areaIndex (1,5,7),true,(167117/1000000)⟩, ⟨areaIndex (3,5,7),true,(91189/250000)⟩,
   ⟨areaIndex (2,7,9),true,(147141/500000)⟩, ⟨areaIndex (2,3,7),true,(69321/250000)⟩, ⟨areaIndex (3,7,9),true,(3409/20000)⟩,
   ⟨areaIndex (0,2,7),true,(2433/12500)⟩, ⟨areaIndex (1,7,9),true,(135771/500000)⟩, ⟨areaIndex (4,5,7),true,(81453/500000)⟩,
   ⟨areaIndex (0,5,7),true,(70333/250000)⟩, ⟨areaIndex (2,8,9),true,(3637/12500)⟩, ⟨areaIndex (1,8,9),true,(313623/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 106,[21, 9, 41],⟨areaIndex (0,1,5),true,(164417/1000000)⟩⟩, .regular ⟨.polynomial 103,[22, 594, 580],⟨areaIndex (0,1,8),true,(362107/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[8, 11, 55],⟨areaIndex (0,2,5),true,(17341/62500)⟩⟩, .regular ⟨.polynomial 79,[58, 57, 576],⟨areaIndex (0,2,5),false,(625929/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[10, 597, 22],⟨areaIndex (0,2,8),true,(19617/50000)⟩⟩, .regular ⟨.polynomial 43,[604, 597, 10],⟨areaIndex (0,3,9),true,(7129/20000)⟩⟩,
   .regular ⟨.polynomial 104,[6, 52, 40],⟨areaIndex (0,4,5),false,(57779/125000)⟩⟩, .regular ⟨.polynomial 44,[553, 36, 563],⟨areaIndex (0,5,8),false,(1523/3125)⟩⟩,
   .regular ⟨.polynomial 81,[601, 600, 22],⟨areaIndex (0,8,9),true,(302233/1000000)⟩⟩, .regular ⟨.polynomial 111,[80, 54, 43],⟨areaIndex (1,4,5),false,(484919/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[594, 589, 27],⟨areaIndex (1,4,8),true,(149581/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 590, 27],⟨areaIndex (1,5,8),true,(39769/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(39769/100000)⟩, ⟨areaIndex (1,4,8),true,(149581/500000)⟩, ⟨areaIndex (1,4,5),false,(484919/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(302233/1000000)⟩, ⟨areaIndex (0,5,8),false,(1523/3125)⟩, ⟨areaIndex (0,4,5),false,(57779/125000)⟩,
   ⟨areaIndex (0,3,9),true,(7129/20000)⟩, ⟨areaIndex (0,2,8),true,(19617/50000)⟩, ⟨areaIndex (0,2,5),false,(625929/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(17341/62500)⟩, ⟨areaIndex (0,1,8),true,(362107/1000000)⟩, ⟨areaIndex (0,1,5),true,(164417/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 96,[0, 23, 568],⟨areaIndex (1,5,9),true,(804313/1000000)⟩⟩, .regular ⟨.polynomial 112,[17, 586, 15],⟨areaIndex (2,3,5),true,(2297/3125)⟩⟩,
   .regular ⟨.polynomial 47,[589, 587, 22],⟨areaIndex (2,4,5),true,(174453/500000)⟩⟩, .regular ⟨.polynomial 48,[588, 33, 31],⟨areaIndex (2,5,8),true,(335273/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[589, 556, 19],⟨areaIndex (5,7,9),false,(221807/500000)⟩⟩, .regular ⟨.polynomial 49,[1, 557, 573],⟨areaIndex (2,8,9),false,(402623/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[17],⟨areaIndex (0,4,5),true,(164417/1000000)⟩⟩, .regular ⟨.polynomial 105,[12],⟨areaIndex (0,1,5),false,(57779/125000)⟩⟩,
   .regular ⟨.polynomial 55,[6],⟨areaIndex (3,4,5),false,(828/3125)⟩⟩, .regular ⟨.polynomial 56,[6],⟨areaIndex (2,3,4),false,(325547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[69, 601, 615, 43, 2, 14],⟨areaIndex (0,5,7),false,(194137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,8, false⟩,[70, 602, 616, 44, 18, 71],⟨areaIndex (2,7,8),true,(107409/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(107409/1000000)⟩, ⟨areaIndex (0,5,7),false,(194137/500000)⟩, ⟨areaIndex (2,3,4),false,(325547/500000)⟩,
   ⟨areaIndex (3,4,5),false,(828/3125)⟩, ⟨areaIndex (0,1,5),false,(57779/125000)⟩, ⟨areaIndex (0,4,5),true,(164417/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(402623/1000000)⟩, ⟨areaIndex (5,7,9),false,(221807/500000)⟩, ⟨areaIndex (2,5,8),true,(335273/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(174453/500000)⟩, ⟨areaIndex (2,3,5),true,(2297/3125)⟩, ⟨areaIndex (1,5,9),true,(804313/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[71, 603, 617, 45, 24, 13],⟨areaIndex (4,7,8),true,(114329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[72, 604, 618, 46, 67, 13],⟨areaIndex (5,7,8),true,(7013/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,9, true⟩,[73, 605, 619, 47, 58, 13, 582],⟨areaIndex (5,7,9),true,(35419/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[74, 606, 620, 48, 18, 38],⟨areaIndex (7,8,9),true,(119071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[575, 40, 19, 28, 633, 141, 616],⟨areaIndex (1,2,8),true,(164417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[575, 585, 20, 71, 9, 580],⟨areaIndex (0,1,8),false,(237293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[576, 586, 21, 72, 576],⟨areaIndex (0,5,8),false,(60613/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[577, 587, 22, 73, 30, 574],⟨areaIndex (1,5,8),false,(254677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[578, 588, 23, 74, 29, 572],⟨areaIndex (2,5,8),false,(214229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[579, 589, 24, 75, 66, 55],⟨areaIndex (4,8,9),true,(23331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[580, 590, 25, 76, 43, 17],⟨areaIndex (5,7,8),false,(214679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[579, 1, 46, 24, 34, 16, 67],⟨areaIndex (0,5,8),true,(177243/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(177243/500000)⟩, ⟨areaIndex (5,7,8),false,(214679/1000000)⟩, ⟨areaIndex (4,8,9),true,(23331/200000)⟩,
   ⟨areaIndex (2,5,8),false,(214229/500000)⟩, ⟨areaIndex (1,5,8),false,(254677/500000)⟩, ⟨areaIndex (0,5,8),false,(60613/125000)⟩,
   ⟨areaIndex (0,1,8),false,(237293/500000)⟩, ⟨areaIndex (1,2,8),true,(164417/1000000)⟩, ⟨areaIndex (7,8,9),true,(119071/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(35419/100000)⟩, ⟨areaIndex (5,7,8),true,(7013/50000)⟩, ⟨areaIndex (4,7,8),true,(114329/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[4, 10, 615, 37, 4],⟨areaIndex (1,5,7),false,(138047/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,4,5, true⟩,[5, 11, 616, 38, 27, 71],⟨areaIndex (4,5,7),false,(162003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,2, true⟩,[581, 594, 49, 26, 643, 34, 586],⟨areaIndex (0,2,8),false,(537349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[521, 41, 612, 43, 17, 18],⟨areaIndex (3,4,7),false,(466287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[7, 14, 16, 613, 7],⟨areaIndex (2,5,7),false,(180789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[581, 14, 44, 614, 581],⟨areaIndex (2,7,9),false,(191853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,8,9, false⟩,[582, 15, 45, 615, 24, 598],⟨areaIndex (7,8,9),false,(91011/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[583, 599, 53, 27, 631, 586],⟨areaIndex (1,8,9),false,(452859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[584, 600, 54, 28, 30, 57],⟨areaIndex (3,5,8),true,(16599/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[5, 20, 609, 510, 24, 7],⟨areaIndex (4,5,8),false,(244907/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[639, 21],⟨areaIndex (0,4,9),true,(714179/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 38, 603],⟨areaIndex (0,5,9),true,(749719/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(749719/1000000)⟩, ⟨areaIndex (0,4,9),true,(714179/1000000)⟩, ⟨areaIndex (4,5,8),false,(244907/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(16599/125000)⟩, ⟨areaIndex (1,8,9),false,(452859/1000000)⟩, ⟨areaIndex (7,8,9),false,(91011/500000)⟩,
   ⟨areaIndex (2,7,9),false,(191853/500000)⟩, ⟨areaIndex (2,5,7),false,(180789/1000000)⟩, ⟨areaIndex (3,4,7),false,(466287/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(537349/1000000)⟩, ⟨areaIndex (4,5,7),false,(162003/500000)⟩, ⟨areaIndex (1,5,7),false,(138047/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 89,[641, 640, 20],⟨areaIndex (0,8,9),true,(305071/1000000)⟩⟩, .regular ⟨.polynomial 116,[633, 628, 24],⟨areaIndex (1,4,8),true,(300329/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[51, 629, 24],⟨areaIndex (1,5,8),true,(400377/1000000)⟩⟩, .regular ⟨.polynomial 99,[0, 62, 607],⟨areaIndex (1,5,9),true,(807/1000)⟩⟩,
   .regular ⟨.polynomial 90,[625, 28, 26],⟨areaIndex (2,5,8),true,(340669/1000000)⟩⟩, .regular ⟨.polynomial 5,[626, 56, 26],⟨areaIndex (2,5,9),true,(23171/31250)⟩⟩,
   .regular ⟨.polynomial 6,[594, 1, 610],⟨areaIndex (2,8,9),false,(397227/1000000)⟩⟩, .regular ⟨.polynomial 91,[10, 619, 29],⟨areaIndex (3,5,7),true,(91513/250000)⟩⟩,
   .regular ⟨.polynomial 117,[55, 56, 54, 37, 25],⟨areaIndex (0,1,4),true,(44369/200000)⟩⟩, .regular ⟨.polynomial 10,[662, 3, 54, 645, 605],⟨areaIndex (1,2,5),true,(163069/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 71, 4, 626, 540],⟨areaIndex (4,5,9),true,(124191/1000000)⟩⟩, .regular ⟨.polynomial 17,[45, 615, 6, 72, 599],⟨areaIndex (3,5,8),true,(26721/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(26721/200000)⟩, ⟨areaIndex (4,5,9),true,(124191/1000000)⟩, ⟨areaIndex (1,2,5),true,(163069/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(44369/200000)⟩, ⟨areaIndex (3,5,7),true,(91513/250000)⟩, ⟨areaIndex (2,8,9),false,(397227/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(23171/31250)⟩, ⟨areaIndex (2,5,8),true,(340669/1000000)⟩, ⟨areaIndex (1,5,9),true,(807/1000)⟩,
   ⟨areaIndex (1,5,8),true,(400377/1000000)⟩, ⟨areaIndex (1,4,8),true,(300329/1000000)⟩, ⟨areaIndex (0,8,9),true,(305071/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 100,[69, 639, 653, 61, 25],⟨areaIndex (0,1,7),true,(19427/100000)⟩⟩, .regular ⟨.polynomial 69,[654, 64, 653, 37, 18],⟨areaIndex (0,2,7),true,(102617/500000)⟩⟩,
   .regular ⟨.polynomial 92,[197, 35, 69, 635, 20],⟨areaIndex (1,5,7),true,(34389/200000)⟩⟩, .regular ⟨.polynomial 114,[63, 642, 656, 13, 33],⟨areaIndex (4,7,8),true,(23221/200000)⟩⟩,
   .regular ⟨.polynomial 118,[62, 30, 15, 14, 20],⟨areaIndex (0,4,8),true,(59119/200000)⟩⟩, .regular ⟨.polynomial 108,[29, 644, 658, 14, 35],⟨areaIndex (5,7,8),true,(147923/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[64, 622, 17, 15, 35],⟨areaIndex (1,8,9),true,(16067/50000)⟩⟩, .regular ⟨.polynomial 70,[660, 0, 18, 646, 37],⟨areaIndex (7,8,9),true,(122751/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[39, 2, 647, 15, 36],⟨areaIndex (2,7,8),true,(109949/1000000)⟩⟩, .regular ⟨.polynomial 21,[18, 633, 648, 9, 34],⟨areaIndex (1,3,8),true,(231323/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[64, 11, 22, 636, 617],⟨areaIndex (3,5,9),true,(25903/200000)⟩⟩, .regular ⟨.polynomial 26,[24, 627, 22, 12, 617],⟨areaIndex (4,8,9),true,(11851/100000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(11851/100000)⟩, ⟨areaIndex (3,5,9),true,(25903/200000)⟩, ⟨areaIndex (1,3,8),true,(231323/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(109949/1000000)⟩, ⟨areaIndex (7,8,9),true,(122751/1000000)⟩, ⟨areaIndex (1,8,9),true,(16067/50000)⟩,
   ⟨areaIndex (5,7,8),true,(147923/1000000)⟩, ⟨areaIndex (0,4,8),true,(59119/200000)⟩, ⟨areaIndex (4,7,8),true,(23221/200000)⟩,
   ⟨areaIndex (1,5,7),true,(34389/200000)⟩, ⟨areaIndex (0,2,7),true,(102617/500000)⟩, ⟨areaIndex (0,1,7),true,(19427/100000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 74,[21, 664, 628, 11, 20, 665, 49],⟨areaIndex (1,8,9),true,(83931/250000)⟩⟩, .regular ⟨.polynomial 30,[20, 665, 629, 11, 19, 666, 50],⟨areaIndex (2,8,9),true,(154177/500000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 666, 630, 12, 20, 667, 19],⟨areaIndex (0,5,7),true,(75351/250000)⟩⟩, .regular ⟨.polynomial 109,[60, 668, 648, 10, 650, 39, 36],⟨areaIndex (4,5,7),true,(5403/31250)⟩⟩,
   .regular ⟨.polynomial 75,[632, 15, 27, 13, 28, 655, 45],⟨areaIndex (1,7,9),true,(11569/40000)⟩⟩, .regular ⟨.polynomial 34,[74, 656, 650, 75, 2, 48, 45],⟨areaIndex (0,2,7),true,(42813/200000)⟩⟩,
   .regular ⟨.polynomial 76,[677, 5, 670, 8, 72, 657, 48],⟨areaIndex (3,7,9),true,(22621/125000)⟩⟩, .regular ⟨.polynomial 77,[65, 658, 23, 50, 652, 9, 47],⟨areaIndex (2,3,7),true,(147301/500000)⟩⟩,
   .regular ⟨.polynomial 78,[653, 7, 53, 51, 26, 659, 48],⟨areaIndex (2,7,9),true,(311009/1000000)⟩⟩, .regular ⟨.polynomial 35,[645, 23, 660, 67, 11, 654, 48],⟨areaIndex (1,3,7),true,(245151/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[29, 3, 638, 2, 28, 646, 27],⟨areaIndex (3,5,7),true,(39777/100000)⟩⟩, .regular ⟨.polynomial 102,[688, 17, 54, 8, 81, 656, 44],⟨areaIndex (1,5,7),true,(90247/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(90247/500000)⟩, ⟨areaIndex (3,5,7),true,(39777/100000)⟩, ⟨areaIndex (1,3,7),true,(245151/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(311009/1000000)⟩, ⟨areaIndex (2,3,7),true,(147301/500000)⟩, ⟨areaIndex (3,7,9),true,(22621/125000)⟩,
   ⟨areaIndex (0,2,7),true,(42813/200000)⟩, ⟨areaIndex (1,7,9),true,(11569/40000)⟩, ⟨areaIndex (4,5,7),true,(5403/31250)⟩,
   ⟨areaIndex (0,5,7),true,(75351/250000)⟩, ⟨areaIndex (2,8,9),true,(154177/500000)⟩, ⟨areaIndex (1,8,9),true,(83931/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 38,[27, 640, 34, 36, 82, 25, 627],⟨areaIndex (0,4,8),true,(304131/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 641, 649, 33, 664, 14, 68],⟨areaIndex (1,3,8),true,(123863/500000)⟩⟩,
   .regular ⟨.polynomial 106,[25, 11, 49],⟨areaIndex (0,1,5),true,(10979/50000)⟩⟩, .regular ⟨.polynomial 107,[9, 12, 46],⟨areaIndex (0,2,5),true,(8367/25000)⟩⟩,
   .regular ⟨.polynomial 43,[687, 680, 9],⟨areaIndex (0,3,9),true,(45871/125000)⟩⟩, .regular ⟨.polynomial 104,[4, 58, 43],⟨areaIndex (0,4,5),false,(5321/12500)⟩⟩,
   .regular ⟨.polynomial 120,[5, 41, 18],⟨areaIndex (0,4,9),true,(22741/31250)⟩⟩, .regular ⟨.polynomial 44,[55, 42, 647],⟨areaIndex (0,5,9),true,(752557/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[685, 684, 24],⟨areaIndex (0,8,9),true,(308751/1000000)⟩⟩, .regular ⟨.polynomial 121,[7, 43, 558],⟨areaIndex (1,3,4),true,(699517/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[678, 673, 30],⟨areaIndex (1,4,8),true,(60421/200000)⟩⟩, .regular ⟨.polynomial 45,[0, 22, 23],⟨areaIndex (1,4,9),true,(756339/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(756339/1000000)⟩, ⟨areaIndex (1,4,8),true,(60421/200000)⟩, ⟨areaIndex (1,3,4),true,(699517/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(308751/1000000)⟩, ⟨areaIndex (0,5,9),true,(752557/1000000)⟩, ⟨areaIndex (0,4,9),true,(22741/31250)⟩,
   ⟨areaIndex (0,4,5),false,(5321/12500)⟩, ⟨areaIndex (0,3,9),true,(45871/125000)⟩, ⟨areaIndex (0,2,5),true,(8367/25000)⟩,
   ⟨areaIndex (0,1,5),true,(10979/50000)⟩, ⟨areaIndex (1,3,8),true,(123863/500000)⟩, ⟨areaIndex (0,4,8),true,(304131/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 46,[12, 675, 30],⟨areaIndex (1,5,8),true,(421417/1000000)⟩⟩, .regular ⟨.polynomial 96,[0, 24, 653],⟨areaIndex (1,5,9),true,(850141/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[18, 671, 15],⟨areaIndex (2,3,5),true,(196343/250000)⟩⟩, .regular ⟨.polynomial 47,[674, 672, 23],⟨areaIndex (2,4,5),true,(22431/62500)⟩⟩,
   .regular ⟨.polynomial 48,[673, 31, 34],⟨areaIndex (2,5,8),true,(43859/125000)⟩⟩, .regular ⟨.polynomial 84,[674, 641, 20],⟨areaIndex (5,7,9),false,(426887/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 642, 658],⟨areaIndex (2,8,9),false,(24189/62500)⟩⟩, .regular ⟨.polynomial 122,[63, 667, 39],⟨areaIndex (3,4,8),false,(128591/500000)⟩⟩,
   .regular ⟨.polynomial 123,[21, 25, 2],⟨areaIndex (3,5,9),true,(151851/1000000)⟩⟩, .regular ⟨.polynomial 105,[18],⟨areaIndex (0,4,5),true,(10979/50000)⟩⟩,
   .regular ⟨.polynomial 105,[16],⟨areaIndex (0,1,5),false,(5321/12500)⟩⟩, .regular ⟨.polynomial 55,[8],⟨areaIndex (3,4,5),false,(53657/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(53657/250000)⟩, ⟨areaIndex (0,1,5),false,(5321/12500)⟩, ⟨areaIndex (0,4,5),true,(10979/50000)⟩,
   ⟨areaIndex (3,5,9),true,(151851/1000000)⟩, ⟨areaIndex (3,4,8),false,(128591/500000)⟩, ⟨areaIndex (2,8,9),false,(24189/62500)⟩,
   ⟨areaIndex (5,7,9),false,(426887/1000000)⟩, ⟨areaIndex (2,5,8),true,(43859/125000)⟩, ⟨areaIndex (2,4,5),true,(22431/62500)⟩,
   ⟨areaIndex (2,3,5),true,(196343/250000)⟩, ⟨areaIndex (1,5,9),true,(850141/1000000)⟩, ⟨areaIndex (1,5,8),true,(421417/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 56,[8],⟨areaIndex (2,3,4),false,(40069/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[79, 688, 702, 48, 24, 14],⟨areaIndex (4,7,8),true,(59399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[80, 689, 703, 49, 19, 14, 38],⟨areaIndex (4,7,9),true,(181439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[81, 690, 704, 50, 75, 14],⟨areaIndex (5,7,8),true,(76023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,9, true⟩,[82, 691, 705, 51, 20, 14, 668],⟨areaIndex (5,7,9),true,(46327/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[660, 41, 20, 28, 718, 226, 701],⟨areaIndex (1,2,8),true,(165957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[660, 670, 21, 78, 7, 665],⟨areaIndex (0,1,8),false,(460941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[661, 671, 22, 79, 661],⟨areaIndex (0,5,8),false,(239193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[662, 672, 23, 80, 29, 659],⟨areaIndex (1,5,8),false,(99289/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[663, 673, 24, 81, 29, 657],⟨areaIndex (2,5,8),false,(208129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[664, 674, 25, 82, 27, 59],⟨areaIndex (4,8,9),true,(6023/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[665, 675, 26, 83, 44, 17],⟨areaIndex (5,7,8),false,(200181/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(200181/1000000)⟩, ⟨areaIndex (4,8,9),true,(6023/50000)⟩, ⟨areaIndex (2,5,8),false,(208129/500000)⟩,
   ⟨areaIndex (1,5,8),false,(99289/200000)⟩, ⟨areaIndex (0,5,8),false,(239193/500000)⟩, ⟨areaIndex (0,1,8),false,(460941/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(165957/1000000)⟩, ⟨areaIndex (5,7,9),true,(46327/125000)⟩, ⟨areaIndex (5,7,8),true,(76023/500000)⟩,
   ⟨areaIndex (4,7,9),true,(181439/500000)⟩, ⟨areaIndex (4,7,8),true,(59399/500000)⟩, ⟨areaIndex (2,3,4),false,(40069/62500)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[664, 1, 47, 25, 33, 14, 28],⟨areaIndex (0,5,8),true,(49953/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[4, 9, 700, 37, 14, 5],⟨areaIndex (0,5,7),false,(372627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,8, false⟩,[5, 10, 701, 38, 8, 21],⟨areaIndex (2,7,8),true,(116557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[666, 679, 50, 26, 29, 691, 689],⟨areaIndex (3,4,8),true,(151999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, true⟩,[6, 12, 1, 697, 15, 16, 20],⟨areaIndex (3,4,7),false,(435911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,8, true⟩,[665, 12, 44, 698, 7, 51],⟨areaIndex (2,7,8),false,(29897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[666, 13, 45, 699, 666],⟨areaIndex (2,7,9),false,(4591/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, false⟩,[667, 14, 46, 700, 27, 68],⟨areaIndex (4,5,7),true,(173983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,8,9, false⟩,[668, 15, 47, 701, 25, 684],⟨areaIndex (7,8,9),false,(16403/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,7, true⟩,[669, 685, 55, 28, 51, 7, 721],⟨areaIndex (0,7,8),false,(22067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[670, 686, 56, 29, 718, 673],⟨areaIndex (1,8,9),false,(43491/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[671, 687, 57, 30, 32, 26],⟨areaIndex (3,5,8),true,(38007/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(38007/250000)⟩, ⟨areaIndex (1,8,9),false,(43491/100000)⟩, ⟨areaIndex (0,7,8),false,(22067/200000)⟩,
   ⟨areaIndex (7,8,9),false,(16403/100000)⟩, ⟨areaIndex (4,5,7),true,(173983/1000000)⟩, ⟨areaIndex (2,7,9),false,(4591/12500)⟩,
   ⟨areaIndex (2,7,8),false,(29897/200000)⟩, ⟨areaIndex (3,4,7),false,(435911/1000000)⟩, ⟨areaIndex (3,4,8),true,(151999/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(116557/1000000)⟩, ⟨areaIndex (0,5,7),false,(372627/1000000)⟩, ⟨areaIndex (0,5,8),true,(49953/125000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,7,9, false⟩,[7, 22, 696, 8, 53, 21],⟨areaIndex (7,8,9),true,(126737/1000000)⟩⟩, .regular ⟨.polynomial 60,[731, 12, 1],⟨areaIndex (0,3,5),true,(161163/250000)⟩⟩,
   .regular ⟨.polynomial 116,[718, 713, 24],⟨areaIndex (1,4,8),true,(152399/500000)⟩⟩, .regular ⟨.polynomial 63,[51, 714, 23],⟨areaIndex (1,5,8),true,(21277/50000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 63, 692],⟨areaIndex (1,5,9),true,(106783/125000)⟩⟩, .regular ⟨.polynomial 64,[712, 710, 9],⟨areaIndex (2,4,5),true,(359983/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[711, 15, 26],⟨areaIndex (2,5,8),true,(361603/1000000)⟩⟩, .regular ⟨.polynomial 5,[712, 58, 26],⟨areaIndex (2,5,9),true,(6197/8000)⟩⟩,
   .regular ⟨.polynomial 6,[680, 1, 696],⟨areaIndex (2,8,9),false,(376293/1000000)⟩⟩, .regular ⟨.polynomial 124,[29, 697, 8],⟨areaIndex (5,7,9),true,(371783/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[43, 698, 3, 37, 682],⟨areaIndex (3,5,8),true,(153989/1000000)⟩⟩, .regular ⟨.polynomial 125,[65, 722, 736, 278, 17],⟨areaIndex (0,1,7),true,(204707/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(204707/1000000)⟩, ⟨areaIndex (3,5,8),true,(153989/1000000)⟩, ⟨areaIndex (5,7,9),true,(371783/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(376293/1000000)⟩, ⟨areaIndex (2,5,9),true,(6197/8000)⟩, ⟨areaIndex (2,5,8),true,(361603/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(359983/1000000)⟩, ⟨areaIndex (1,5,9),true,(106783/125000)⟩, ⟨areaIndex (1,5,8),true,(21277/50000)⟩,
   ⟨areaIndex (1,4,8),true,(152399/500000)⟩, ⟨areaIndex (0,3,5),true,(161163/250000)⟩, ⟨areaIndex (7,8,9),true,(126737/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 126,[0, 708, 743, 723, 14],⟨areaIndex (1,3,7),true,(250933/1000000)⟩⟩, .regular ⟨.polynomial 100,[70, 724, 738, 61, 25],⟨areaIndex (0,1,7),true,(223879/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[739, 65, 738, 23, 17],⟨areaIndex (0,2,7),true,(15151/62500)⟩⟩, .regular ⟨.polynomial 127,[2, 722, 731, 67, 22],⟨areaIndex (1,2,7),true,(116387/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[0, 6, 71, 721, 21],⟨areaIndex (1,5,7),true,(191049/1000000)⟩⟩, .regular ⟨.polynomial 108,[28, 728, 742, 13, 34],⟨areaIndex (5,7,8),true,(83243/500000)⟩⟩,
   .regular ⟨.polynomial 119,[36, 0, 729, 11, 33],⟨areaIndex (2,7,8),true,(61697/500000)⟩⟩, .regular ⟨.polynomial 119,[34, 25, 730, 12, 1],⟨areaIndex (1,2,8),false,(243757/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 716, 731, 9, 32],⟨areaIndex (1,3,8),true,(269237/1000000)⟩⟩, .regular ⟨.polynomial 72,[4, 751, 732, 19, 17, 752, 33],⟨areaIndex (0,1,3),true,(292973/500000)⟩⟩,
   .regular ⟨.polynomial 128,[18, 65, 710, 0, 17, 752, 23],⟨areaIndex (0,3,5),true,(83379/125000)⟩⟩, .regular ⟨.polynomial 129,[728, 753, 4, 0, 16, 754, 35],⟨areaIndex (0,2,3),true,(124473/200000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(124473/200000)⟩, ⟨areaIndex (0,3,5),true,(83379/125000)⟩, ⟨areaIndex (0,1,3),true,(292973/500000)⟩,
   ⟨areaIndex (1,3,8),true,(269237/1000000)⟩, ⟨areaIndex (1,2,8),false,(243757/1000000)⟩, ⟨areaIndex (2,7,8),true,(61697/500000)⟩,
   ⟨areaIndex (5,7,8),true,(83243/500000)⟩, ⟨areaIndex (1,5,7),true,(191049/1000000)⟩, ⟨areaIndex (1,2,7),true,(116387/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(15151/62500)⟩, ⟨areaIndex (0,1,7),true,(223879/1000000)⟩, ⟨areaIndex (1,3,7),true,(250933/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 130,[17, 67, 712, 0, 16, 754, 15],⟨areaIndex (0,3,5),true,(139581/200000)⟩⟩, .regular ⟨.polynomial 74,[21, 749, 713, 11, 20, 750, 35],⟨areaIndex (1,8,9),true,(46911/125000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 750, 714, 11, 18, 751, 17],⟨areaIndex (0,5,7),true,(42591/125000)⟩⟩, .regular ⟨.polynomial 131,[2, 738, 0, 6, 758, 23, 44],⟨areaIndex (3,5,7),true,(425687/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[759, 2, 752, 7, 71, 739, 45],⟨areaIndex (3,7,9),true,(2551/12500)⟩⟩, .regular ⟨.polynomial 132,[52, 44, 53, 9, 23, 8, 26],⟨areaIndex (2,3,5),false,(897871/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[63, 741, 2, 48, 735, 9, 45],⟨areaIndex (2,3,7),true,(67973/200000)⟩⟩, .regular ⟨.polynomial 115,[24, 2, 719, 0, 23, 727, 22],⟨areaIndex (3,5,7),true,(117889/250000)⟩⟩,
   .regular ⟨.polynomial 112,[1, 737, 0],⟨areaIndex (2,3,5),true,(904421/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(904421/1000000)⟩, ⟨areaIndex (3,5,7),true,(117889/250000)⟩, ⟨areaIndex (2,3,7),true,(67973/200000)⟩,
   ⟨areaIndex (2,3,5),false,(897871/1000000)⟩, ⟨areaIndex (3,7,9),true,(2551/12500)⟩, ⟨areaIndex (3,5,7),true,(425687/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(42591/125000)⟩, ⟨areaIndex (1,8,9),true,(46911/125000)⟩, ⟨areaIndex (0,3,5),true,(139581/200000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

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
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (2,3,5)) (low := (904421/1000000))
    (high := (897871/1000000)) hb59
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmpppStage0
