module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmppmStage0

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
   Bracket.fact (5,8,9) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (1,5,9),false,(47802452977/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(13526588073/15625000000)⟩, ⟨areaIndex (0,1,9),false,(143326565631/250000000000)⟩, ⟨areaIndex (0,1,8),false,(687708987713/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(14607677041/25000000000)⟩, ⟨areaIndex (0,1,3),false,(11886580747/15625000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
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
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (14607677041/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 2 4 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 5 1 4 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 1 4 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 2 0 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 8 2 3 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 9 0 1 3 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,4,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 3 1 4 7 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 8 0 3 7 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 9 1 3 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 8 1 3 4 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,4,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 3 5 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 50],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 50, 19],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 44, 26],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 42, 20],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 47, 65, 51, 17],⟨areaIndex (1,2,5),true,(9621/100000)⟩⟩, .regular ⟨.polynomial 5,[69, 43, 67, 50, 11],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 47, 51, 50, 8],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 30, 50, 41, 7],⟨areaIndex (1,3,9),true,(48209/500000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 28, 61, 46, 15],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 9,[71, 26, 61, 48, 11],⟨areaIndex (0,4,8),true,(227501/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 27, 49, 36, 12],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 36, 54, 41, 11],⟨areaIndex (1,5,7),true,(1484/15625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(1484/15625)⟩, ⟨areaIndex (3,4,8),true,(101183/1000000)⟩, ⟨areaIndex (0,4,8),true,(227501/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (1,3,9),true,(48209/500000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (1,2,5),true,(9621/100000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩,
   ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 30, 61, 39, 10],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 35, 49, 2, 12],⟨areaIndex (1,3,8),true,(25229/200000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 29, 51, 31, 10],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 15,[9, 32, 63, 53, 22],⟨areaIndex (1,8,9),true,(230123/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 70, 33, 79, 54, 71, 12],⟨areaIndex (0,3,4),true,(161141/500000)⟩⟩, .regular ⟨.polynomial 17,[50, 73, 47, 0, 49, 74, 26],⟨areaIndex (4,5,7),true,(47283/500000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 69, 35, 79, 2, 71, 20],⟨areaIndex (0,5,8),true,(60321/500000)⟩⟩, .regular ⟨.polynomial 19,[58, 68, 36, 79, 57, 69, 15],⟨areaIndex (0,4,7),true,(11863/62500)⟩⟩,
   .regular ⟨.polynomial 20,[10, 65, 37, 84, 68, 66, 27],⟨areaIndex (1,2,8),true,(122307/1000000)⟩⟩, .regular ⟨.polynomial 21,[56, 57, 46, 0, 51, 7, 18],⟨areaIndex (2,3,7),true,(429/3125)⟩⟩,
   .regular ⟨.polynomial 22,[85, 39, 77, 60, 81, 48, 29],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 23,[81, 79, 1],⟨areaIndex (0,2,3),true,(4041/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(4041/12500)⟩, ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (2,3,7),true,(429/3125)⟩,
   ⟨areaIndex (1,2,8),true,(122307/1000000)⟩, ⟨areaIndex (0,4,7),true,(11863/62500)⟩, ⟨areaIndex (0,5,8),true,(60321/500000)⟩,
   ⟨areaIndex (4,5,7),true,(47283/500000)⟩, ⟨areaIndex (0,3,4),true,(161141/500000)⟩, ⟨areaIndex (1,8,9),true,(230123/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (1,3,8),true,(25229/200000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[79, 5, 48],⟨areaIndex (0,3,5),true,(153321/500000)⟩⟩, .regular ⟨.polynomial 25,[81, 74, 12],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 33, 75],⟨areaIndex (4,7,9),false,(597329/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 34, 44],⟨areaIndex (0,8,9),false,(139909/250000)⟩⟩,
   .regular ⟨.polynomial 28,[30, 12, 45],⟨areaIndex (1,4,8),false,(285591/500000)⟩⟩, .regular ⟨.polynomial 29,[17, 65, 45],⟨areaIndex (1,5,8),true,(17561/62500)⟩⟩,
   .regular ⟨.polynomial 30,[62, 60, 12],⟨areaIndex (2,4,5),true,(140283/500000)⟩⟩, .regular ⟨.polynomial 31,[16, 48, 46],⟨areaIndex (4,5,9),true,(57071/200000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [91, 4] ⟨areaIndex (0,1,9),true,(31593/250000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [92, 4] ⟨areaIndex (0,1,4),true,(123223/1000000)⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 35,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (0,1,4),true,(123223/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(31593/250000)⟩, ⟨areaIndex (4,5,9),true,(57071/200000)⟩, ⟨areaIndex (2,4,5),true,(140283/500000)⟩,
   ⟨areaIndex (1,5,8),true,(17561/62500)⟩, ⟨areaIndex (1,4,8),false,(285591/500000)⟩, ⟨areaIndex (0,8,9),false,(139909/250000)⟩,
   ⟨areaIndex (4,7,9),false,(597329/1000000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,5),true,(153321/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[71],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,3,4),false,(359717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[49, 74, 88, 98, 12, 30, 59],⟨areaIndex (3,7,9),true,(119849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[47, 63, 20, 94, 15, 74],⟨areaIndex (2,3,8),true,(107491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[47, 58, 89, 20, 104, 86, 85],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[48, 58, 89, 31, 53, 51],⟨areaIndex (0,1,8),false,(519723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[49, 59, 90, 32, 8, 44],⟨areaIndex (1,4,8),false,(503297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[50, 60, 91, 33, 104, 46, 44],⟨areaIndex (1,5,8),false,(72829/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[51, 61, 92, 34, 11, 82],⟨areaIndex (1,8,9),true,(58337/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[17, 59, 94, 95, 98, 30, 13],⟨areaIndex (4,5,7),true,(126021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[51, 35, 85, 23, 107, 21, 99],⟨areaIndex (0,5,8),true,(3193/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[51, 71, 17, 24, 12, 11],⟨areaIndex (2,5,8),false,(86391/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(86391/125000)⟩, ⟨areaIndex (0,5,8),true,(3193/20000)⟩, ⟨areaIndex (4,5,7),true,(126021/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(58337/250000)⟩, ⟨areaIndex (1,5,8),false,(72829/100000)⟩, ⟨areaIndex (1,4,8),false,(503297/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(519723/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (2,3,8),true,(107491/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(119849/1000000)⟩, ⟨areaIndex (2,3,4),false,(359717/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 67, 84, 88, 92, 25],⟨areaIndex (1,3,7),true,(152683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[51, 66, 4, 88, 15, 101],⟨areaIndex (0,4,8),true,(57331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[52, 67, 5, 89, 17, 57],⟨areaIndex (0,8,9),false,(500889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[53, 68, 6, 90, 42, 19],⟨areaIndex (4,5,8),true,(100133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 68, 88, 40, 45, 87, 12],⟨areaIndex (2,3,7),true,(88853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[17, 78, 83, 0, 18, 96],⟨areaIndex (1,5,7),true,(25571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[18, 79, 84, 1, 16, 17],⟨areaIndex (3,4,7),false,(70583/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[19, 80, 85, 2, 19],⟨areaIndex (3,5,7),false,(318147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 72, 85, 86, 120, 117, 115],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 76, 79, 46, 101, 8],⟨areaIndex (1,3,8),true,(141661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 74, 80, 82, 93, 5],⟨areaIndex (2,3,8),true,(127407/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 109, 95],⟨areaIndex (0,1,8),true,(76007/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(76007/250000)⟩, ⟨areaIndex (2,3,8),true,(127407/1000000)⟩, ⟨areaIndex (1,3,8),true,(141661/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29507/250000)⟩, ⟨areaIndex (3,5,7),false,(318147/500000)⟩, ⟨areaIndex (3,4,7),false,(70583/125000)⟩,
   ⟨areaIndex (1,5,7),true,(25571/250000)⟩, ⟨areaIndex (2,3,7),true,(88853/500000)⟩, ⟨areaIndex (4,5,8),true,(100133/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(500889/1000000)⟩, ⟨areaIndex (0,4,8),true,(57331/250000)⟩, ⟨areaIndex (1,3,7),true,(152683/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[115, 10, 49],⟨areaIndex (0,3,4),true,(423507/1000000)⟩⟩, .regular ⟨.polynomial 39,[116, 14, 85],⟨areaIndex (0,3,5),true,(6913/20000)⟩⟩,
   .regular ⟨.polynomial 40,[118, 111, 23],⟨areaIndex (0,3,9),true,(305849/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 103, 95],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 100, 80],⟨areaIndex (1,5,8),true,(72071/250000)⟩⟩, .regular ⟨.polynomial 43,[97, 95, 19],⟨areaIndex (2,4,5),true,(312021/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 83, 81],⟨areaIndex (4,5,9),true,(286133/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 59, 112, 111, 69],⟨areaIndex (1,2,3),true,(6523/62500)⟩⟩,
   .regular ⟨.polynomial 45,[112, 104, 10, 108, 25],⟨areaIndex (1,3,7),true,(77207/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 92, 112, 103, 33],⟨areaIndex (1,3,9),true,(3227/31250)⟩⟩,
   .regular ⟨.polynomial 46,[114, 92, 1, 59, 15],⟨areaIndex (1,3,8),true,(141971/1000000)⟩⟩, .regular ⟨.polynomial 8,[37, 4, 124, 109, 78],⟨areaIndex (1,4,5),true,(113391/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(113391/1000000)⟩, ⟨areaIndex (1,3,8),true,(141971/1000000)⟩, ⟨areaIndex (1,3,9),true,(3227/31250)⟩,
   ⟨areaIndex (1,3,7),true,(77207/500000)⟩, ⟨areaIndex (1,2,3),true,(6523/62500)⟩, ⟨areaIndex (4,5,9),true,(286133/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(312021/1000000)⟩, ⟨areaIndex (1,5,8),true,(72071/250000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(305849/1000000)⟩, ⟨areaIndex (0,3,5),true,(6913/20000)⟩, ⟨areaIndex (0,3,4),true,(423507/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[0, 89, 111, 5, 74],⟨areaIndex (4,5,8),true,(101057/1000000)⟩⟩, .regular ⟨.polynomial 48,[113, 128, 109, 12, 112, 129, 86],⟨areaIndex (4,7,8),true,(389/4000)⟩⟩,
   .regular ⟨.polynomial 19,[113, 123, 91, 17, 112, 124, 70],⟨areaIndex (0,4,7),true,(38853/200000)⟩⟩, .regular ⟨.polynomial 49,[131, 30, 124, 4, 12, 111, 33],⟨areaIndex (3,7,9),true,(121889/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 93, 98, 114, 112, 102, 49],⟨areaIndex (1,3,8),true,(146571/1000000)⟩⟩, .regular ⟨.polynomial 51,[103, 113, 115, 99, 7, 3, 82],⟨areaIndex (7,8,9),true,(9307/100000)⟩⟩,
   .regular ⟨.polynomial 25,[134, 127, 2],⟨areaIndex (0,3,9),true,(307889/1000000)⟩⟩, .regular ⟨.polynomial 52,[129, 128, 1],⟨areaIndex (0,8,9),true,(27907/100000)⟩⟩,
   .regular ⟨.polynomial 53,[120, 116, 6],⟨areaIndex (1,4,8),true,(1133/4000)⟩⟩, .regular ⟨.polynomial 28,[0, 83, 98],⟨areaIndex (1,8,9),false,(103611/200000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 99, 97],⟨areaIndex (4,5,9),true,(287057/1000000)⟩⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [23, 32] ⟨areaIndex (0,1,9),true,(155167/1000000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(155167/1000000)⟩, ⟨areaIndex (4,5,9),true,(287057/1000000)⟩, ⟨areaIndex (1,8,9),false,(103611/200000)⟩,
   ⟨areaIndex (1,4,8),true,(1133/4000)⟩, ⟨areaIndex (0,8,9),true,(27907/100000)⟩, ⟨areaIndex (0,3,9),true,(307889/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(9307/100000)⟩, ⟨areaIndex (1,3,8),true,(146571/1000000)⟩, ⟨areaIndex (3,7,9),true,(121889/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(38853/200000)⟩, ⟨areaIndex (4,7,8),true,(389/4000)⟩, ⟨areaIndex (4,5,8),true,(101057/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 41] ⟨areaIndex (0,1,4),true,(154451/1000000)⟩, .regular ⟨.polynomial 34,[17],⟨areaIndex (1,2,5),true,(6523/62500)⟩⟩,
   .regular ⟨.polynomial 36,[20],⟨areaIndex (2,3,4),false,(687979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[45, 123, 137, 30, 8, 17, 108],⟨areaIndex (3,7,9),true,(133289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[46, 124, 138, 31, 140, 126, 105],⟨areaIndex (4,7,9),true,(308087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[96, 0, 138, 14, 153, 25, 134],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[97, 107, 10, 40, 102, 100],⟨areaIndex (0,1,8),false,(5197/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[98, 108, 11, 41, 6, 93],⟨areaIndex (1,4,8),false,(249963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[99, 109, 12, 42, 153, 95, 93],⟨areaIndex (1,5,8),false,(36413/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[100, 110, 13, 43, 9, 131],⟨areaIndex (1,8,9),true,(118223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[43, 16, 143, 144, 147, 21, 11],⟨areaIndex (4,5,7),true,(65263/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[100, 84, 14, 18, 156, 33, 148],⟨areaIndex (0,5,8),true,(8651/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(8651/50000)⟩, ⟨areaIndex (4,5,7),true,(65263/500000)⟩, ⟨areaIndex (1,8,9),true,(118223/500000)⟩,
   ⟨areaIndex (1,5,8),false,(36413/50000)⟩, ⟨areaIndex (1,4,8),false,(249963/500000)⟩, ⟨areaIndex (0,1,8),false,(5197/10000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (4,7,9),true,(308087/1000000)⟩, ⟨areaIndex (3,7,9),true,(133289/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(687979/1000000)⟩, ⟨areaIndex (1,2,5),true,(6523/62500)⟩, ⟨areaIndex (0,1,4),true,(154451/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[100, 120, 31, 19, 10, 60],⟨areaIndex (2,5,8),false,(2711/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 23, 133, 137, 141, 20],⟨areaIndex (1,3,7),true,(156369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[100, 115, 4, 17, 13, 150],⟨areaIndex (0,4,8),true,(235869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[101, 116, 5, 18, 15, 106],⟨areaIndex (0,8,9),false,(30857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[102, 117, 6, 19, 144, 126],⟨areaIndex (3,4,8),true,(813/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[103, 118, 7, 20, 29, 18],⟨areaIndex (4,5,8),true,(10271/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 118, 138, 48, 34, 137, 43],⟨areaIndex (2,3,7),true,(1829/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[67, 128, 133, 0, 17, 146],⟨areaIndex (1,5,7),true,(3227/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[68, 129, 134, 1, 17, 67],⟨areaIndex (3,4,7),false,(540409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[69, 130, 135, 2, 69],⟨areaIndex (3,5,7),false,(6311/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 122, 135, 136, 170, 167, 46],⟨areaIndex (0,1,7),true,(30489/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 33, 129, 6, 151, 9],⟨areaIndex (1,3,8),true,(148837/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(148837/1000000)⟩, ⟨areaIndex (0,1,7),true,(30489/250000)⟩, ⟨areaIndex (3,5,7),false,(6311/10000)⟩,
   ⟨areaIndex (3,4,7),false,(540409/1000000)⟩, ⟨areaIndex (1,5,7),true,(3227/31250)⟩, ⟨areaIndex (2,3,7),true,(1829/10000)⟩,
   ⟨areaIndex (4,5,8),true,(10271/100000)⟩, ⟨areaIndex (3,4,8),true,(813/8000)⟩, ⟨areaIndex (0,8,9),false,(30857/62500)⟩,
   ⟨areaIndex (0,4,8),true,(235869/1000000)⟩, ⟨areaIndex (1,3,7),true,(156369/1000000)⟩, ⟨areaIndex (2,5,8),false,(2711/4000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 124, 130, 132, 143, 5],⟨areaIndex (2,3,8),true,(129221/1000000)⟩⟩, .regular ⟨.polynomial 0,[159, 35],⟨areaIndex (0,4,9),true,(6971/10000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 160, 146],⟨areaIndex (0,1,8),true,(76989/250000)⟩⟩, .regular ⟨.polynomial 38,[166, 12, 10],⟨areaIndex (0,3,4),true,(215247/500000)⟩⟩,
   .regular ⟨.polynomial 39,[167, 16, 136],⟨areaIndex (0,3,5),true,(17951/50000)⟩⟩, .regular ⟨.polynomial 40,[169, 162, 25],⟨areaIndex (0,3,9),true,(319289/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 154, 146],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 43,[147, 145, 20],⟨areaIndex (2,4,5),true,(158263/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 133, 131],⟨areaIndex (4,5,9),true,(28871/100000)⟩⟩, .regular ⟨.polynomial 6,[2, 47, 162, 161, 119],⟨areaIndex (1,2,3),true,(53447/500000)⟩⟩,
   .regular ⟨.polynomial 45,[162, 154, 10, 158, 26],⟨areaIndex (1,3,7),true,(15679/100000)⟩⟩, .regular ⟨.polynomial 54,[1, 145, 163, 153, 32],⟨areaIndex (1,3,9),true,(108263/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(108263/1000000)⟩, ⟨areaIndex (1,3,7),true,(15679/100000)⟩, ⟨areaIndex (1,2,3),true,(53447/500000)⟩,
   ⟨areaIndex (4,5,9),true,(28871/100000)⟩, ⟨areaIndex (2,4,5),true,(158263/500000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,3,9),true,(319289/1000000)⟩, ⟨areaIndex (0,3,5),true,(17951/50000)⟩, ⟨areaIndex (0,3,4),true,(215247/500000)⟩,
   ⟨areaIndex (0,1,8),true,(76989/250000)⟩, ⟨areaIndex (0,4,9),true,(6971/10000)⟩, ⟨areaIndex (2,3,8),true,(129221/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[164, 142, 1, 19, 15],⟨areaIndex (1,3,8),true,(37229/250000)⟩⟩, .regular ⟨.polynomial 8,[36, 4, 174, 159, 128],⟨areaIndex (1,4,5),true,(30999/250000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 139, 12, 41, 124],⟨areaIndex (0,4,8),true,(236851/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 140, 42, 6, 125],⟨areaIndex (4,5,8),true,(6521/62500)⟩⟩,
   .regular ⟨.polynomial 48,[164, 179, 160, 12, 43, 180, 137],⟨areaIndex (4,7,8),true,(98623/1000000)⟩⟩, .regular ⟨.polynomial 19,[44, 174, 142, 18, 163, 175, 43],⟨areaIndex (0,4,7),true,(98663/500000)⟩⟩,
   .regular ⟨.polynomial 55,[151, 157, 148, 10, 150, 158, 39],⟨areaIndex (5,7,8),true,(93073/1000000)⟩⟩, .regular ⟨.polynomial 51,[153, 163, 165, 149, 7, 2, 132],⟨areaIndex (7,8,9),true,(4689/50000)⟩⟩,
   .regular ⟨.polynomial 52,[178, 177, 0],⟨areaIndex (0,8,9),true,(13989/50000)⟩⟩, .regular ⟨.polynomial 53,[169, 165, 4],⟨areaIndex (1,4,8),true,(284623/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 132, 147],⟨areaIndex (1,8,9),false,(258341/500000)⟩⟩, .regular ⟨.polynomial 29,[27, 167, 4],⟨areaIndex (1,5,8),true,(289337/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(289337/1000000)⟩, ⟨areaIndex (1,8,9),false,(258341/500000)⟩, ⟨areaIndex (1,4,8),true,(284623/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(13989/50000)⟩, ⟨areaIndex (7,8,9),true,(4689/50000)⟩, ⟨areaIndex (5,7,8),true,(93073/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(98663/500000)⟩, ⟨areaIndex (4,7,8),true,(98623/1000000)⟩, ⟨areaIndex (4,5,8),true,(6521/62500)⟩,
   ⟨areaIndex (0,4,8),true,(236851/1000000)⟩, ⟨areaIndex (1,4,5),true,(30999/250000)⟩, ⟨areaIndex (1,3,8),true,(37229/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 56,[156, 154, 5],⟨areaIndex (3,5,7),true,(279073/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 150, 148],⟨areaIndex (4,5,9),true,(9073/31250)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [23, 34] ⟨areaIndex (0,1,9),true,(39833/250000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 43] ⟨areaIndex (0,1,4),true,(78731/500000)⟩,
   .regular ⟨.polynomial 34,[18],⟨areaIndex (1,2,5),true,(53447/500000)⟩⟩, .regular ⟨.polynomial 36,[21],⟨areaIndex (2,3,4),false,(341737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[47, 174, 188, 31, 24, 18, 159],⟨areaIndex (3,7,9),true,(5449/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[48, 175, 189, 32, 29, 177, 156],⟨areaIndex (4,7,9),true,(308651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[147, 0, 189, 14, 204, 25, 185],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[148, 158, 12, 18, 153, 151],⟨areaIndex (0,1,8),false,(259803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[149, 159, 13, 19, 6, 144],⟨areaIndex (1,4,8),false,(249443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[150, 160, 14, 20, 204, 146, 144],⟨areaIndex (1,5,8),false,(727963/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(727963/1000000)⟩, ⟨areaIndex (1,4,8),false,(249443/500000)⟩, ⟨areaIndex (0,1,8),false,(259803/500000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (4,7,9),true,(308651/1000000)⟩, ⟨areaIndex (3,7,9),true,(5449/40000)⟩,
   ⟨areaIndex (2,3,4),false,(341737/500000)⟩, ⟨areaIndex (1,2,5),true,(53447/500000)⟩, ⟨areaIndex (0,1,4),true,(78731/500000)⟩,
   ⟨areaIndex (0,1,9),true,(39833/250000)⟩, ⟨areaIndex (4,5,9),true,(9073/31250)⟩, ⟨areaIndex (3,5,7),true,(279073/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[151, 161, 15, 21, 9, 182],⟨areaIndex (1,8,9),true,(118723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[45, 17, 194, 195, 198, 21, 11],⟨areaIndex (4,5,7),true,(132307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[151, 45, 16, 25, 207, 33, 199],⟨areaIndex (0,5,8),true,(177663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[151, 171, 15, 26, 10, 111],⟨areaIndex (2,5,8),false,(135073/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 23, 184, 188, 192, 27],⟨areaIndex (1,3,7),true,(39283/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[151, 166, 4, 19, 13, 39],⟨areaIndex (0,4,8),true,(119117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[152, 167, 5, 20, 15, 157],⟨areaIndex (0,8,9),false,(61491/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[153, 168, 6, 21, 195, 177],⟨areaIndex (3,4,8),true,(12721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[154, 169, 7, 22, 30, 18],⟨areaIndex (4,5,8),true,(105297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 26, 189, 49, 35, 188, 44],⟨areaIndex (2,3,7),true,(92533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[118, 21, 184, 0, 17, 197],⟨areaIndex (1,5,7),true,(104049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[119, 22, 185, 1, 17, 118],⟨areaIndex (3,4,7),false,(536373/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(536373/1000000)⟩, ⟨areaIndex (1,5,7),true,(104049/1000000)⟩, ⟨areaIndex (2,3,7),true,(92533/500000)⟩,
   ⟨areaIndex (4,5,8),true,(105297/1000000)⟩, ⟨areaIndex (3,4,8),true,(12721/125000)⟩, ⟨areaIndex (0,8,9),false,(61491/125000)⟩,
   ⟨areaIndex (0,4,8),true,(119117/500000)⟩, ⟨areaIndex (1,3,7),true,(39283/250000)⟩, ⟨areaIndex (2,5,8),false,(135073/200000)⟩,
   ⟨areaIndex (0,5,8),true,(177663/1000000)⟩, ⟨areaIndex (4,5,7),true,(132307/1000000)⟩, ⟨areaIndex (1,8,9),true,(118723/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[120, 23, 186, 2, 120],⟨areaIndex (3,5,7),false,(314467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 30, 186, 187, 221, 218, 46],⟨areaIndex (0,1,7),true,(613/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 33, 180, 6, 202, 9],⟨areaIndex (1,3,8),true,(150143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 32, 181, 183, 194, 5],⟨areaIndex (2,3,8),true,(64993/500000)⟩⟩,
   .regular ⟨.polynomial 0,[210, 35],⟨areaIndex (0,4,9),true,(698473/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 211, 197],⟨areaIndex (0,1,8),true,(1543/5000)⟩⟩,
   .regular ⟨.polynomial 38,[217, 12, 10],⟨areaIndex (0,3,4),true,(216501/500000)⟩⟩, .regular ⟨.polynomial 39,[218, 16, 187],⟨areaIndex (0,3,5),true,(363663/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[220, 213, 25],⟨areaIndex (0,3,9),true,(12889/40000)⟩⟩, .regular ⟨.polynomial 41,[24, 205, 197],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[198, 196, 20],⟨areaIndex (2,4,5),true,(318307/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 184, 182],⟨areaIndex (4,5,9),true,(291297/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(291297/1000000)⟩, ⟨areaIndex (2,4,5),true,(318307/1000000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(12889/40000)⟩, ⟨areaIndex (0,3,5),true,(363663/1000000)⟩, ⟨areaIndex (0,3,4),true,(216501/500000)⟩,
   ⟨areaIndex (0,1,8),true,(1543/5000)⟩, ⟨areaIndex (0,4,9),true,(698473/1000000)⟩, ⟨areaIndex (2,3,8),true,(64993/500000)⟩,
   ⟨areaIndex (1,3,8),true,(150143/1000000)⟩, ⟨areaIndex (0,1,7),true,(613/5000)⟩, ⟨areaIndex (3,5,7),false,(314467/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 6,[2, 48, 213, 212, 170],⟨areaIndex (1,2,3),true,(54301/500000)⟩⟩, .regular ⟨.polynomial 45,[213, 205, 10, 209, 26],⟨areaIndex (1,3,7),true,(157361/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 196, 214, 204, 32],⟨areaIndex (1,3,9),true,(109209/1000000)⟩⟩, .regular ⟨.polynomial 46,[215, 193, 1, 19, 15],⟨areaIndex (1,3,8),true,(150187/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 4, 225, 210, 179],⟨areaIndex (1,4,5),true,(62723/500000)⟩⟩, .regular ⟨.polynomial 9,[37, 190, 12, 43, 175],⟨areaIndex (0,4,8),true,(238671/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 191, 44, 6, 176],⟨areaIndex (4,5,8),true,(105753/1000000)⟩⟩, .regular ⟨.polynomial 48,[215, 230, 211, 12, 45, 231, 188],⟨areaIndex (4,7,8),true,(49549/500000)⟩⟩,
   .regular ⟨.polynomial 19,[46, 225, 193, 18, 214, 226, 45],⟨areaIndex (0,4,7),true,(99107/500000)⟩⟩, .regular ⟨.polynomial 55,[44, 208, 199, 10, 201, 209, 39],⟨areaIndex (5,7,8),true,(93939/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[204, 214, 216, 200, 7, 2, 183],⟨areaIndex (7,8,9),true,(46971/500000)⟩⟩, .regular ⟨.polynomial 52,[229, 228, 0],⟨areaIndex (0,8,9),true,(139971/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(139971/500000)⟩, ⟨areaIndex (7,8,9),true,(46971/500000)⟩, ⟨areaIndex (5,7,8),true,(93939/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(99107/500000)⟩, ⟨areaIndex (4,7,8),true,(49549/500000)⟩, ⟨areaIndex (4,5,8),true,(105753/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(238671/1000000)⟩, ⟨areaIndex (1,4,5),true,(62723/500000)⟩, ⟨areaIndex (1,3,8),true,(150187/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(109209/1000000)⟩, ⟨areaIndex (1,3,7),true,(157361/1000000)⟩, ⟨areaIndex (1,2,3),true,(54301/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 53,[220, 216, 4],⟨areaIndex (1,4,8),true,(142549/500000)⟩⟩, .regular ⟨.polynomial 28,[0, 183, 198],⟨areaIndex (1,8,9),false,(516207/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[27, 218, 4],⟨areaIndex (1,5,8),true,(72747/250000)⟩⟩, .regular ⟨.polynomial 56,[207, 205, 5],⟨areaIndex (3,5,7),true,(279939/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 201, 199],⟨areaIndex (4,5,9),true,(291753/1000000)⟩⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [23, 34] ⟨areaIndex (0,1,9),true,(40051/250000)⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 43] ⟨areaIndex (0,1,4),true,(31621/200000)⟩, .regular ⟨.polynomial 34,[18],⟨areaIndex (1,2,5),true,(54301/500000)⟩⟩,
   .regular ⟨.polynomial 36,[21],⟨areaIndex (2,3,4),false,(681693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[47, 225, 239, 31, 24, 18, 210],⟨areaIndex (3,7,9),true,(4279/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[48, 226, 240, 32, 29, 228, 207],⟨areaIndex (4,7,9),true,(38617/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[198, 0, 240, 14, 255, 25, 236],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (4,7,9),true,(38617/125000)⟩, ⟨areaIndex (3,7,9),true,(4279/31250)⟩,
   ⟨areaIndex (2,3,4),false,(681693/1000000)⟩, ⟨areaIndex (1,2,5),true,(54301/500000)⟩, ⟨areaIndex (0,1,4),true,(31621/200000)⟩,
   ⟨areaIndex (0,1,9),true,(40051/250000)⟩, ⟨areaIndex (4,5,9),true,(291753/1000000)⟩, ⟨areaIndex (3,5,7),true,(279939/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(72747/250000)⟩, ⟨areaIndex (1,8,9),false,(516207/1000000)⟩, ⟨areaIndex (1,4,8),true,(142549/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[199, 209, 12, 18, 204, 202],⟨areaIndex (0,1,8),false,(519583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[200, 210, 13, 19, 6, 195],⟨areaIndex (1,4,8),false,(249327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[201, 211, 14, 20, 255, 197, 195],⟨areaIndex (1,5,8),false,(145579/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[202, 212, 15, 21, 9, 233],⟨areaIndex (1,8,9),true,(118833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[45, 17, 245, 246, 249, 21, 11],⟨areaIndex (4,5,7),true,(26597/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[202, 45, 16, 25, 258, 33, 250],⟨areaIndex (0,5,8),true,(35857/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[202, 222, 15, 26, 10, 162],⟨areaIndex (2,5,8),false,(16851/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 23, 235, 239, 243, 27],⟨areaIndex (1,3,7),true,(78721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[202, 217, 4, 19, 13, 39],⟨areaIndex (0,4,8),true,(239109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[203, 218, 5, 20, 15, 208],⟨areaIndex (0,8,9),false,(49137/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[204, 219, 6, 21, 246, 228],⟨areaIndex (3,4,8),true,(101817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[205, 220, 7, 22, 30, 18],⟨areaIndex (4,5,8),true,(53027/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(53027/500000)⟩, ⟨areaIndex (3,4,8),true,(101817/1000000)⟩, ⟨areaIndex (0,8,9),false,(49137/100000)⟩,
   ⟨areaIndex (0,4,8),true,(239109/1000000)⟩, ⟨areaIndex (1,3,7),true,(78721/500000)⟩, ⟨areaIndex (2,5,8),false,(16851/25000)⟩,
   ⟨areaIndex (0,5,8),true,(35857/200000)⟩, ⟨areaIndex (4,5,7),true,(26597/200000)⟩, ⟨areaIndex (1,8,9),true,(118833/500000)⟩,
   ⟨areaIndex (1,5,8),false,(145579/200000)⟩, ⟨areaIndex (1,4,8),false,(249327/500000)⟩, ⟨areaIndex (0,1,8),false,(519583/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 26, 240, 49, 35, 239, 44],⟨areaIndex (2,3,7),true,(46613/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[169, 21, 235, 0, 17, 248],⟨areaIndex (1,5,7),true,(104679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[170, 22, 236, 1, 17, 169],⟨areaIndex (3,4,7),false,(133641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[171, 23, 237, 2, 171],⟨areaIndex (3,5,7),false,(156887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 30, 237, 238, 272, 269, 46],⟨areaIndex (0,1,7),true,(122747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 33, 231, 6, 253, 9],⟨areaIndex (1,3,8),true,(6029/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 32, 232, 234, 245, 5],⟨areaIndex (2,3,8),true,(130479/1000000)⟩⟩, .regular ⟨.polynomial 0,[261, 35],⟨areaIndex (0,4,9),true,(174737/250000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 262, 248],⟨areaIndex (0,1,8),true,(308747/1000000)⟩⟩, .regular ⟨.polynomial 38,[268, 12, 10],⟨areaIndex (0,3,4),true,(216963/500000)⟩⟩,
   .regular ⟨.polynomial 39,[269, 16, 238],⟨areaIndex (0,3,5),true,(73057/200000)⟩⟩, .regular ⟨.polynomial 40,[271, 264, 25],⟨areaIndex (0,3,9),true,(20183/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(20183/62500)⟩, ⟨areaIndex (0,3,5),true,(73057/200000)⟩, ⟨areaIndex (0,3,4),true,(216963/500000)⟩,
   ⟨areaIndex (0,1,8),true,(308747/1000000)⟩, ⟨areaIndex (0,4,9),true,(174737/250000)⟩, ⟨areaIndex (2,3,8),true,(130479/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(6029/40000)⟩, ⟨areaIndex (0,1,7),true,(122747/1000000)⟩, ⟨areaIndex (3,5,7),false,(156887/250000)⟩,
   ⟨areaIndex (3,4,7),false,(133641/250000)⟩, ⟨areaIndex (1,5,7),true,(104679/1000000)⟩, ⟨areaIndex (2,3,7),true,(46613/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[24, 256, 248],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 43,[249, 247, 20],⟨areaIndex (2,4,5),true,(63797/200000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 235, 233],⟨areaIndex (4,5,9),true,(146027/500000)⟩⟩, .regular ⟨.polynomial 6,[2, 48, 264, 263, 221],⟨areaIndex (1,2,3),true,(108923/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[264, 256, 10, 260, 26],⟨areaIndex (1,3,7),true,(78771/500000)⟩⟩, .regular ⟨.polynomial 54,[1, 247, 265, 255, 32],⟨areaIndex (1,3,9),true,(54769/500000)⟩⟩,
   .regular ⟨.polynomial 46,[266, 244, 1, 19, 15],⟨areaIndex (1,3,8),true,(18843/125000)⟩⟩, .regular ⟨.polynomial 8,[36, 4, 276, 261, 230],⟨areaIndex (1,4,5),true,(25159/200000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 241, 12, 43, 226],⟨areaIndex (0,4,8),true,(239261/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 242, 44, 6, 227],⟨areaIndex (4,5,8),true,(53093/500000)⟩⟩,
   .regular ⟨.polynomial 48,[266, 281, 262, 12, 45, 282, 239],⟨areaIndex (4,7,8),true,(99269/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 276, 244, 18, 265, 277, 45],⟨areaIndex (0,4,7),true,(49627/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(49627/250000)⟩, ⟨areaIndex (4,7,8),true,(99269/1000000)⟩, ⟨areaIndex (4,5,8),true,(53093/500000)⟩,
   ⟨areaIndex (0,4,8),true,(239261/1000000)⟩, ⟨areaIndex (1,4,5),true,(25159/200000)⟩, ⟨areaIndex (1,3,8),true,(18843/125000)⟩,
   ⟨areaIndex (1,3,9),true,(54769/500000)⟩, ⟨areaIndex (1,3,7),true,(78771/500000)⟩, ⟨areaIndex (1,2,3),true,(108923/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(146027/500000)⟩, ⟨areaIndex (2,4,5),true,(63797/200000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 55,[44, 259, 250, 10, 252, 260, 39],⟨areaIndex (5,7,8),true,(18879/200000)⟩⟩, .regular ⟨.polynomial 51,[255, 265, 267, 251, 7, 2, 234],⟨areaIndex (7,8,9),true,(47/500)⟩⟩,
   .regular ⟨.polynomial 52,[280, 279, 0],⟨areaIndex (0,8,9),true,(7/25)⟩⟩, .regular ⟨.polynomial 53,[271, 267, 4],⟨areaIndex (1,4,8),true,(285269/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 268, 3],⟨areaIndex (1,5,8),true,(146037/500000)⟩⟩, .regular ⟨.polynomial 56,[257, 255, 4],⟨areaIndex (3,5,7),true,(56079/200000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 251, 249],⟨areaIndex (4,5,9),true,(146093/500000)⟩⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [22, 33] ⟨areaIndex (0,1,9),true,(2507/15625)⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 42] ⟨areaIndex (0,1,4),true,(633/4000)⟩, .regular ⟨.polynomial 34,[17],⟨areaIndex (1,2,5),true,(108923/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20],⟨areaIndex (2,3,4),false,(136203/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[46, 275, 289, 30, 23, 17, 260],⟨areaIndex (3,7,9),true,(68557/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(68557/500000)⟩, ⟨areaIndex (2,3,4),false,(136203/200000)⟩, ⟨areaIndex (1,2,5),true,(108923/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(633/4000)⟩, ⟨areaIndex (0,1,9),true,(2507/15625)⟩, ⟨areaIndex (4,5,9),true,(146093/500000)⟩,
   ⟨areaIndex (3,5,7),true,(56079/200000)⟩, ⟨areaIndex (1,5,8),true,(146037/500000)⟩, ⟨areaIndex (1,4,8),true,(285269/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(7/25)⟩, ⟨areaIndex (7,8,9),true,(47/500)⟩, ⟨areaIndex (5,7,8),true,(18879/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[47, 276, 290, 31, 28, 278, 257],⟨areaIndex (4,7,9),true,(309031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[248, 0, 290, 13, 305, 24, 286],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[249, 259, 11, 17, 254, 252],⟨areaIndex (0,1,8),false,(64947/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[250, 260, 12, 18, 6, 245],⟨areaIndex (1,4,8),false,(24929/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[251, 261, 13, 19, 305, 247, 245],⟨areaIndex (1,5,8),false,(727871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[252, 262, 14, 20, 9, 283],⟨areaIndex (1,8,9),true,(237737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[44, 16, 295, 296, 299, 20, 11],⟨areaIndex (4,5,7),true,(66597/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[252, 44, 15, 24, 308, 32, 300],⟨areaIndex (0,5,8),true,(89927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[252, 272, 15, 25, 10, 212],⟨areaIndex (2,5,8),false,(1347/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 22, 285, 289, 293, 26],⟨areaIndex (1,3,7),true,(157569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[252, 267, 4, 18, 13, 38],⟨areaIndex (0,4,8),true,(239409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[253, 268, 5, 19, 15, 258],⟨areaIndex (0,8,9),false,(61397/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(61397/125000)⟩, ⟨areaIndex (0,4,8),true,(239409/1000000)⟩, ⟨areaIndex (1,3,7),true,(157569/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(1347/2000)⟩, ⟨areaIndex (0,5,8),true,(89927/500000)⟩, ⟨areaIndex (4,5,7),true,(66597/500000)⟩,
   ⟨areaIndex (1,8,9),true,(237737/1000000)⟩, ⟨areaIndex (1,5,8),false,(727871/1000000)⟩, ⟨areaIndex (1,4,8),false,(24929/50000)⟩,
   ⟨areaIndex (0,1,8),false,(64947/125000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,7,9),true,(309031/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[254, 269, 6, 20, 296, 278],⟨areaIndex (3,4,8),true,(20367/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[255, 270, 7, 21, 29, 18],⟨areaIndex (4,5,8),true,(26571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 25, 290, 48, 34, 289, 43],⟨areaIndex (2,3,7),true,(93389/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[219, 21, 285, 0, 17, 298],⟨areaIndex (1,5,7),true,(1638/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[220, 22, 286, 1, 17, 219],⟨areaIndex (3,4,7),false,(13349/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[221, 23, 287, 2, 221],⟨areaIndex (3,5,7),false,(313611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 29, 287, 288, 322, 319, 45],⟨areaIndex (0,1,7),true,(122791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 32, 281, 6, 303, 9],⟨areaIndex (1,3,8),true,(6037/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 31, 282, 284, 295, 5],⟨areaIndex (2,3,8),true,(26119/200000)⟩⟩, .regular ⟨.polynomial 0,[311, 34],⟨areaIndex (0,4,9),true,(699119/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 312, 298],⟨areaIndex (0,1,8),true,(308791/1000000)⟩⟩, .regular ⟨.polynomial 38,[318, 12, 10],⟨areaIndex (0,3,4),true,(108561/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(108561/250000)⟩, ⟨areaIndex (0,1,8),true,(308791/1000000)⟩, ⟨areaIndex (0,4,9),true,(699119/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(26119/200000)⟩, ⟨areaIndex (1,3,8),true,(6037/40000)⟩, ⟨areaIndex (0,1,7),true,(122791/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(313611/500000)⟩, ⟨areaIndex (3,4,7),false,(13349/25000)⟩, ⟨areaIndex (1,5,7),true,(1638/15625)⟩,
   ⟨areaIndex (2,3,7),true,(93389/500000)⟩, ⟨areaIndex (4,5,8),true,(26571/250000)⟩, ⟨areaIndex (3,4,8),true,(20367/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[319, 16, 288],⟨areaIndex (0,3,5),true,(182927/500000)⟩⟩, .regular ⟨.polynomial 40,[321, 314, 25],⟨areaIndex (0,3,9),true,(161557/500000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 306, 298],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 43,[299, 297, 20],⟨areaIndex (2,4,5),true,(159597/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 285, 283],⟨areaIndex (4,5,9),true,(73071/250000)⟩⟩, .regular ⟨.polynomial 6,[2, 47, 314, 313, 271],⟨areaIndex (1,2,3),true,(54517/500000)⟩⟩,
   .regular ⟨.polynomial 45,[314, 306, 10, 310, 26],⟨areaIndex (1,3,7),true,(157603/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 297, 315, 305, 32],⟨areaIndex (1,3,9),true,(109663/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[316, 294, 1, 19, 15],⟨areaIndex (1,3,8),true,(150931/1000000)⟩⟩, .regular ⟨.polynomial 8,[36, 4, 326, 311, 280],⟨areaIndex (1,4,5),true,(31471/250000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 291, 12, 42, 276],⟨areaIndex (0,4,8),true,(29933/125000)⟩⟩, .regular ⟨.polynomial 47,[1, 292, 43, 6, 277],⟨areaIndex (4,5,8),true,(26581/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(26581/250000)⟩, ⟨areaIndex (0,4,8),true,(29933/125000)⟩, ⟨areaIndex (1,4,5),true,(31471/250000)⟩,
   ⟨areaIndex (1,3,8),true,(150931/1000000)⟩, ⟨areaIndex (1,3,9),true,(109663/1000000)⟩, ⟨areaIndex (1,3,7),true,(157603/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(54517/500000)⟩, ⟨areaIndex (4,5,9),true,(73071/250000)⟩, ⟨areaIndex (2,4,5),true,(159597/500000)⟩,
   ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,3,9),true,(161557/500000)⟩, ⟨areaIndex (0,3,5),true,(182927/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[316, 331, 312, 12, 44, 332, 289],⟨areaIndex (4,7,8),true,(99329/1000000)⟩⟩, .regular ⟨.polynomial 55,[43, 308, 299, 9, 301, 309, 38],⟨areaIndex (5,7,8),true,(4729/50000)⟩⟩,
   .regular ⟨.polynomial 51,[304, 314, 316, 300, 6, 1, 283],⟨areaIndex (7,8,9),true,(94021/1000000)⟩⟩, .regular ⟨.polynomial 52,[329, 328, 0],⟨areaIndex (0,8,9),true,(280021/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[320, 316, 3],⟨areaIndex (1,4,8),true,(285329/1000000)⟩⟩, .regular ⟨.polynomial 29,[25, 317, 3],⟨areaIndex (1,5,8),true,(73103/250000)⟩⟩,
   .regular ⟨.polynomial 56,[306, 304, 4],⟨areaIndex (3,5,7),true,(14029/50000)⟩⟩, .regular ⟨.polynomial 31,[7, 300, 298],⟨areaIndex (4,5,9),true,(73081/250000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 32] ⟨areaIndex (0,1,9),true,(16053/100000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 41] ⟨areaIndex (0,1,4),true,(31659/200000)⟩,
   .regular ⟨.polynomial 34,[16],⟨areaIndex (1,2,5),true,(54517/500000)⟩⟩, .regular ⟨.polynomial 36,[19],⟨areaIndex (2,3,4),false,(340403/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(340403/500000)⟩, ⟨areaIndex (1,2,5),true,(54517/500000)⟩, ⟨areaIndex (0,1,4),true,(31659/200000)⟩,
   ⟨areaIndex (0,1,9),true,(16053/100000)⟩, ⟨areaIndex (4,5,9),true,(73081/250000)⟩, ⟨areaIndex (3,5,7),true,(14029/50000)⟩,
   ⟨areaIndex (1,5,8),true,(73103/250000)⟩, ⟨areaIndex (1,4,8),true,(285329/1000000)⟩, ⟨areaIndex (0,8,9),true,(280021/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(94021/1000000)⟩, ⟨areaIndex (5,7,8),true,(4729/50000)⟩, ⟨areaIndex (4,7,8),true,(99329/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[45, 324, 338, 29, 22, 16, 309],⟨areaIndex (3,7,9),true,(137171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[296, 306, 9, 14, 301, 299],⟨areaIndex (0,1,8),false,(259787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[297, 307, 10, 15, 4, 292],⟨areaIndex (1,4,8),false,(498553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[298, 308, 11, 16, 352, 294, 292],⟨areaIndex (1,5,8),false,(363931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[299, 309, 12, 17, 7, 330],⟨areaIndex (1,8,9),true,(118881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[41, 14, 342, 343, 346, 17, 9],⟨areaIndex (4,5,7),true,(133263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[299, 41, 13, 21, 355, 29, 347],⟨areaIndex (0,5,8),true,(90027/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[299, 319, 13, 22, 8, 259],⟨areaIndex (2,5,8),false,(336659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 19, 332, 336, 340, 23],⟨areaIndex (1,3,7),true,(157613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[299, 314, 4, 16, 11, 35],⟨areaIndex (0,4,8),true,(59879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[300, 315, 5, 17, 13, 305],⟨areaIndex (0,8,9),false,(122777/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[301, 316, 6, 18, 343, 325],⟨areaIndex (3,4,8),true,(101841/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101841/1000000)⟩, ⟨areaIndex (0,8,9),false,(122777/250000)⟩, ⟨areaIndex (0,4,8),true,(59879/250000)⟩,
   ⟨areaIndex (1,3,7),true,(157613/1000000)⟩, ⟨areaIndex (2,5,8),false,(336659/500000)⟩, ⟨areaIndex (0,5,8),true,(90027/500000)⟩,
   ⟨areaIndex (4,5,7),true,(133263/1000000)⟩, ⟨areaIndex (1,8,9),true,(118881/500000)⟩, ⟨areaIndex (1,5,8),false,(363931/500000)⟩,
   ⟨areaIndex (1,4,8),false,(498553/1000000)⟩, ⟨areaIndex (0,1,8),false,(259787/500000)⟩, ⟨areaIndex (3,7,9),true,(137171/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[302, 317, 7, 19, 26, 16],⟨areaIndex (4,5,8),true,(106357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 23, 337, 45, 31, 336, 40],⟨areaIndex (2,3,7),true,(186881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[266, 19, 332, 0, 15, 345],⟨areaIndex (1,5,7),true,(104889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[267, 20, 333, 1, 15, 266],⟨areaIndex (3,4,7),false,(533773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[268, 21, 334, 2, 268],⟨areaIndex (3,5,7),false,(627119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 27, 334, 335, 369, 366, 42],⟨areaIndex (0,1,7),true,(24561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 29, 328, 6, 350, 9],⟨areaIndex (1,3,8),true,(37747/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 29, 329, 331, 342, 5],⟨areaIndex (2,3,8),true,(16329/125000)⟩⟩,
   .regular ⟨.polynomial 0,[358, 31],⟨areaIndex (0,4,9),true,(699179/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 359, 345],⟨areaIndex (0,1,8),true,(61761/200000)⟩⟩,
   .regular ⟨.polynomial 38,[365, 12, 10],⟨areaIndex (0,3,4),true,(434357/1000000)⟩⟩, .regular ⟨.polynomial 39,[366, 16, 335],⟨areaIndex (0,3,5),true,(183027/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(183027/500000)⟩, ⟨areaIndex (0,3,4),true,(434357/1000000)⟩, ⟨areaIndex (0,1,8),true,(61761/200000)⟩,
   ⟨areaIndex (0,4,9),true,(699179/1000000)⟩, ⟨areaIndex (2,3,8),true,(16329/125000)⟩, ⟨areaIndex (1,3,8),true,(37747/250000)⟩,
   ⟨areaIndex (0,1,7),true,(24561/200000)⟩, ⟨areaIndex (3,5,7),false,(627119/1000000)⟩, ⟨areaIndex (3,4,7),false,(533773/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(104889/1000000)⟩, ⟨areaIndex (2,3,7),true,(186881/1000000)⟩, ⟨areaIndex (4,5,8),true,(106357/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[368, 361, 23],⟨areaIndex (0,3,9),true,(323171/1000000)⟩⟩, .regular ⟨.polynomial 43,[345, 343, 19],⟨areaIndex (2,4,5),true,(319263/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 331, 329],⟨areaIndex (4,5,9),true,(292357/1000000)⟩⟩, .regular ⟨.polynomial 6,[48, 43, 360, 359, 317],⟨areaIndex (1,2,3),true,(27269/250000)⟩⟩,
   .regular ⟨.polynomial 45,[360, 352, 9, 356, 25],⟨areaIndex (1,3,7),true,(157623/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 343, 361, 351, 29],⟨areaIndex (1,3,9),true,(54851/500000)⟩⟩,
   .regular ⟨.polynomial 46,[362, 340, 1, 18, 14],⟨areaIndex (1,3,8),true,(15099/100000)⟩⟩, .regular ⟨.polynomial 8,[33, 4, 372, 357, 326],⟨areaIndex (1,4,5),true,(15739/125000)⟩⟩,
   .regular ⟨.polynomial 9,[34, 337, 11, 39, 322],⟨areaIndex (0,4,8),true,(47907/200000)⟩⟩, .regular ⟨.polynomial 47,[1, 338, 40, 6, 323],⟨areaIndex (4,5,8),true,(10637/100000)⟩⟩,
   .regular ⟨.polynomial 48,[362, 377, 358, 11, 41, 378, 335],⟨areaIndex (4,7,8),true,(1987/20000)⟩⟩, .regular ⟨.polynomial 55,[40, 354, 345, 9, 347, 355, 35],⟨areaIndex (5,7,8),true,(23661/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(23661/250000)⟩, ⟨areaIndex (4,7,8),true,(1987/20000)⟩, ⟨areaIndex (4,5,8),true,(10637/100000)⟩,
   ⟨areaIndex (0,4,8),true,(47907/200000)⟩, ⟨areaIndex (1,4,5),true,(15739/125000)⟩, ⟨areaIndex (1,3,8),true,(15099/100000)⟩,
   ⟨areaIndex (1,3,9),true,(54851/500000)⟩, ⟨areaIndex (1,3,7),true,(157623/1000000)⟩, ⟨areaIndex (1,2,3),true,(27269/250000)⟩,
   ⟨areaIndex (4,5,9),true,(292357/1000000)⟩, ⟨areaIndex (2,4,5),true,(319263/1000000)⟩, ⟨areaIndex (0,3,9),true,(323171/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[350, 360, 362, 346, 6, 1, 329],⟨areaIndex (7,8,9),true,(23507/250000)⟩⟩, .regular ⟨.polynomial 52,[375, 374, 0],⟨areaIndex (0,8,9),true,(70007/250000)⟩⟩,
   .regular ⟨.polynomial 53,[366, 362, 3],⟨areaIndex (1,4,8),true,(5707/20000)⟩⟩, .regular ⟨.polynomial 29,[24, 363, 3],⟨areaIndex (1,5,8),true,(292533/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[352, 350, 4],⟨areaIndex (3,5,7),true,(70161/250000)⟩⟩, .regular ⟨.polynomial 31,[7, 346, 344],⟨areaIndex (4,5,9),true,(29237/100000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 31] ⟨areaIndex (0,1,9),true,(80279/500000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 40] ⟨areaIndex (0,1,4),true,(15831/100000)⟩,
   .regular ⟨.polynomial 34,[16],⟨areaIndex (1,2,5),true,(27269/250000)⟩⟩, .regular ⟨.polynomial 36,[19],⟨areaIndex (2,3,4),false,(680737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[44, 370, 384, 28, 21, 16, 355],⟨areaIndex (3,7,9),true,(34297/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[342, 352, 9, 14, 347, 345],⟨areaIndex (0,1,8),false,(519573/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(519573/1000000)⟩, ⟨areaIndex (3,7,9),true,(34297/250000)⟩, ⟨areaIndex (2,3,4),false,(680737/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(27269/250000)⟩, ⟨areaIndex (0,1,4),true,(15831/100000)⟩, ⟨areaIndex (0,1,9),true,(80279/500000)⟩,
   ⟨areaIndex (4,5,9),true,(29237/100000)⟩, ⟨areaIndex (3,5,7),true,(70161/250000)⟩, ⟨areaIndex (1,5,8),true,(292533/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(5707/20000)⟩, ⟨areaIndex (0,8,9),true,(70007/250000)⟩, ⟨areaIndex (7,8,9),true,(23507/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[343, 353, 10, 15, 4, 338],⟨areaIndex (1,4,8),false,(99709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[344, 354, 11, 16, 398, 340, 338],⟨areaIndex (1,5,8),false,(727859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[345, 355, 12, 17, 7, 376],⟨areaIndex (1,8,9),true,(237771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[40, 14, 388, 389, 392, 17, 9],⟨areaIndex (4,5,7),true,(66643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[345, 40, 13, 21, 401, 28, 393],⟨areaIndex (0,5,8),true,(45031/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[345, 365, 13, 22, 8, 305],⟨areaIndex (2,5,8),false,(33663/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 19, 378, 382, 386, 23],⟨areaIndex (1,3,7),true,(78813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[345, 360, 4, 16, 11, 34],⟨areaIndex (0,4,8),true,(239553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[346, 361, 5, 17, 13, 351],⟨areaIndex (0,8,9),false,(98217/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[347, 362, 6, 18, 389, 371],⟨areaIndex (3,4,8),true,(101843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[348, 363, 7, 19, 26, 16],⟨areaIndex (4,5,8),true,(106381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 23, 383, 44, 31, 382, 39],⟨areaIndex (2,3,7),true,(186919/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(186919/1000000)⟩, ⟨areaIndex (4,5,8),true,(106381/1000000)⟩, ⟨areaIndex (3,4,8),true,(101843/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(98217/200000)⟩, ⟨areaIndex (0,4,8),true,(239553/1000000)⟩, ⟨areaIndex (1,3,7),true,(78813/500000)⟩,
   ⟨areaIndex (2,5,8),false,(33663/50000)⟩, ⟨areaIndex (0,5,8),true,(45031/250000)⟩, ⟨areaIndex (4,5,7),true,(66643/500000)⟩,
   ⟨areaIndex (1,8,9),true,(237771/1000000)⟩, ⟨areaIndex (1,5,8),false,(727859/1000000)⟩, ⟨areaIndex (1,4,8),false,(99709/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[312, 19, 378, 0, 15, 391],⟨areaIndex (1,5,7),true,(10491/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[313, 20, 379, 1, 15, 312],⟨areaIndex (3,4,7),false,(53371/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[314, 21, 380, 2, 314],⟨areaIndex (3,5,7),false,(627081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 27, 380, 381, 415, 412, 41],⟨areaIndex (0,1,7),true,(122809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 29, 374, 6, 396, 9],⟨areaIndex (1,3,8),true,(151009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 29, 375, 377, 388, 5],⟨areaIndex (2,3,8),true,(26129/200000)⟩⟩,
   .regular ⟨.polynomial 0,[404, 31],⟨areaIndex (0,4,9),true,(437/625)⟩⟩, .regular ⟨.polynomial 37,[3, 405, 391],⟨areaIndex (0,1,8),true,(308809/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[411, 12, 10],⟨areaIndex (0,3,4),true,(108599/250000)⟩⟩, .regular ⟨.polynomial 39,[412, 16, 381],⟨areaIndex (0,3,5),true,(91531/250000)⟩⟩,
   .regular ⟨.polynomial 40,[414, 407, 23],⟨areaIndex (0,3,9),true,(80797/250000)⟩⟩, .regular ⟨.polynomial 43,[391, 389, 19],⟨areaIndex (2,4,5),true,(159643/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(159643/500000)⟩, ⟨areaIndex (0,3,9),true,(80797/250000)⟩, ⟨areaIndex (0,3,5),true,(91531/250000)⟩,
   ⟨areaIndex (0,3,4),true,(108599/250000)⟩, ⟨areaIndex (0,1,8),true,(308809/1000000)⟩, ⟨areaIndex (0,4,9),true,(437/625)⟩,
   ⟨areaIndex (2,3,8),true,(26129/200000)⟩, ⟨areaIndex (1,3,8),true,(151009/1000000)⟩, ⟨areaIndex (0,1,7),true,(122809/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(627081/1000000)⟩, ⟨areaIndex (3,4,7),false,(53371/100000)⟩, ⟨areaIndex (1,5,7),true,(10491/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[13, 377, 375],⟨areaIndex (4,5,9),true,(292381/1000000)⟩⟩, .regular ⟨.polynomial 6,[94, 43, 406, 405, 363],⟨areaIndex (1,2,3),true,(109089/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 388, 406, 396, 28],⟨areaIndex (1,3,9),true,(21943/200000)⟩⟩, .regular ⟨.polynomial 8,[31, 2, 416, 401, 370],⟨areaIndex (1,4,5),true,(62961/500000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 381, 9, 37, 366],⟨areaIndex (0,4,8),true,(239559/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 382, 38, 4, 367],⟨areaIndex (4,5,8),true,(53193/500000)⟩⟩,
   .regular ⟨.polynomial 48,[406, 421, 402, 9, 39, 422, 379],⟨areaIndex (4,7,8),true,(99357/1000000)⟩⟩, .regular ⟨.polynomial 55,[38, 398, 389, 7, 391, 399, 33],⟨areaIndex (5,7,8),true,(18933/200000)⟩⟩,
   .regular ⟨.polynomial 51,[394, 404, 406, 390, 5, 1, 373],⟨areaIndex (7,8,9),true,(9403/100000)⟩⟩, .regular ⟨.polynomial 52,[419, 418, 0],⟨areaIndex (0,8,9),true,(28003/100000)⟩⟩,
   .regular ⟨.polynomial 53,[410, 406, 3],⟨areaIndex (1,4,8),true,(285357/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 407, 3],⟨areaIndex (1,5,8),true,(11703/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(11703/40000)⟩, ⟨areaIndex (1,4,8),true,(285357/1000000)⟩, ⟨areaIndex (0,8,9),true,(28003/100000)⟩,
   ⟨areaIndex (7,8,9),true,(9403/100000)⟩, ⟨areaIndex (5,7,8),true,(18933/200000)⟩, ⟨areaIndex (4,7,8),true,(99357/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(53193/500000)⟩, ⟨areaIndex (0,4,8),true,(239559/1000000)⟩, ⟨areaIndex (1,4,5),true,(62961/500000)⟩,
   ⟨areaIndex (1,3,9),true,(21943/200000)⟩, ⟨areaIndex (1,2,3),true,(109089/1000000)⟩, ⟨areaIndex (4,5,9),true,(292381/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 56,[396, 394, 4],⟨areaIndex (3,5,7),true,(56133/200000)⟩⟩, .regular ⟨.polynomial 31,[7, 390, 388],⟨areaIndex (4,5,9),true,(146193/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 29] ⟨areaIndex (0,1,9),true,(160567/1000000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 38] ⟨areaIndex (0,1,4),true,(31663/200000)⟩,
   .regular ⟨.polynomial 34,[14],⟨areaIndex (1,2,5),true,(109089/1000000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (2,3,4),false,(340357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[42, 414, 428, 26, 19, 15, 399],⟨areaIndex (3,7,9),true,(137193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[386, 396, 9, 14, 391, 389],⟨areaIndex (0,1,8),false,(129893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[387, 397, 10, 15, 4, 382],⟨areaIndex (1,4,8),false,(249271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[388, 398, 11, 16, 442, 384, 382],⟨areaIndex (1,5,8),false,(363929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[389, 399, 12, 17, 7, 420],⟨areaIndex (1,8,9),true,(237773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[38, 14, 432, 433, 436, 17, 9],⟨areaIndex (4,5,7),true,(66647/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(66647/500000)⟩, ⟨areaIndex (1,8,9),true,(237773/1000000)⟩, ⟨areaIndex (1,5,8),false,(363929/500000)⟩,
   ⟨areaIndex (1,4,8),false,(249271/500000)⟩, ⟨areaIndex (0,1,8),false,(129893/250000)⟩, ⟨areaIndex (3,7,9),true,(137193/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(340357/500000)⟩, ⟨areaIndex (1,2,5),true,(109089/1000000)⟩, ⟨areaIndex (0,1,4),true,(31663/200000)⟩,
   ⟨areaIndex (0,1,9),true,(160567/1000000)⟩, ⟨areaIndex (4,5,9),true,(146193/500000)⟩, ⟨areaIndex (3,5,7),true,(56133/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[389, 38, 13, 31, 445, 26, 437],⟨areaIndex (0,5,8),true,(180149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[389, 409, 13, 32, 8, 349],⟨areaIndex (2,5,8),false,(673241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 19, 422, 426, 430, 33],⟨areaIndex (1,3,7),true,(157631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[389, 404, 4, 16, 11, 32],⟨areaIndex (0,4,8),true,(47913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[390, 405, 5, 17, 13, 395],⟨areaIndex (0,8,9),false,(491077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[391, 406, 6, 18, 433, 415],⟨areaIndex (3,4,8),true,(25461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[392, 407, 7, 19, 26, 16],⟨areaIndex (4,5,8),true,(10639/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 23, 427, 42, 29, 426, 37],⟨areaIndex (2,3,7),true,(186931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[356, 19, 422, 0, 14, 355],⟨areaIndex (3,4,7),false,(533689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 25, 422, 423, 457, 454, 37],⟨areaIndex (0,1,7),true,(122811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 27, 416, 4, 438, 7],⟨areaIndex (1,3,8),true,(18877/125000)⟩⟩, .regular ⟨.polynomial 0,[445, 28],⟨areaIndex (0,4,9),true,(699207/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(699207/1000000)⟩, ⟨areaIndex (1,3,8),true,(18877/125000)⟩, ⟨areaIndex (0,1,7),true,(122811/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(533689/1000000)⟩, ⟨areaIndex (2,3,7),true,(186931/1000000)⟩, ⟨areaIndex (4,5,8),true,(10639/100000)⟩,
   ⟨areaIndex (3,4,8),true,(25461/250000)⟩, ⟨areaIndex (0,8,9),false,(491077/1000000)⟩, ⟨areaIndex (0,4,8),true,(47913/200000)⟩,
   ⟨areaIndex (1,3,7),true,(157631/1000000)⟩, ⟨areaIndex (2,5,8),false,(673241/1000000)⟩, ⟨areaIndex (0,5,8),true,(180149/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 37,[2, 446, 432],⟨areaIndex (0,1,8),true,(308811/1000000)⟩⟩, .regular ⟨.polynomial 38,[452, 9, 7],⟨areaIndex (0,3,4),true,(434409/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[453, 13, 422],⟨areaIndex (0,3,5),true,(366149/1000000)⟩⟩, .regular ⟨.polynomial 40,[455, 448, 20],⟨areaIndex (0,3,9),true,(323193/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[432, 430, 16],⟨areaIndex (2,4,5),true,(159647/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 418, 416],⟨areaIndex (4,5,9),true,(29239/100000)⟩⟩,
   .regular ⟨.polynomial 6,[135, 39, 447, 446, 404],⟨areaIndex (1,2,3),true,(54547/500000)⟩⟩, .regular ⟨.polynomial 54,[0, 429, 447, 437, 25],⟨areaIndex (1,3,9),true,(109719/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[28, 2, 457, 442, 411],⟨areaIndex (1,4,5),true,(5037/40000)⟩⟩, .regular ⟨.polynomial 9,[29, 422, 9, 34, 407],⟨areaIndex (0,4,8),true,(14973/62500)⟩⟩,
   .regular ⟨.polynomial 47,[1, 423, 35, 4, 408],⟨areaIndex (4,5,8),true,(106391/1000000)⟩⟩, .regular ⟨.polynomial 48,[447, 462, 443, 9, 36, 463, 420],⟨areaIndex (4,7,8),true,(99359/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99359/1000000)⟩, ⟨areaIndex (4,5,8),true,(106391/1000000)⟩, ⟨areaIndex (0,4,8),true,(14973/62500)⟩,
   ⟨areaIndex (1,4,5),true,(5037/40000)⟩, ⟨areaIndex (1,3,9),true,(109719/1000000)⟩, ⟨areaIndex (1,2,3),true,(54547/500000)⟩,
   ⟨areaIndex (4,5,9),true,(29239/100000)⟩, ⟨areaIndex (2,4,5),true,(159647/500000)⟩, ⟨areaIndex (0,3,9),true,(323193/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(366149/1000000)⟩, ⟨areaIndex (0,3,4),true,(434409/1000000)⟩, ⟨areaIndex (0,1,8),true,(308811/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 55,[35, 439, 430, 7, 432, 440, 30],⟨areaIndex (5,7,8),true,(5917/62500)⟩⟩, .regular ⟨.polynomial 51,[435, 445, 447, 431, 5, 1, 414],⟨areaIndex (7,8,9),true,(94031/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[460, 459, 0],⟨areaIndex (0,8,9),true,(280031/1000000)⟩⟩, .regular ⟨.polynomial 53,[451, 447, 3],⟨areaIndex (1,4,8),true,(285359/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[436, 434, 3],⟨areaIndex (3,5,7),true,(8771/31250)⟩⟩, .regular ⟨.polynomial 31,[6, 430, 428],⟨areaIndex (4,5,9),true,(292391/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [17, 25] ⟨areaIndex (0,1,9),true,(16057/100000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [18, 34] ⟨areaIndex (0,1,4),true,(158317/1000000)⟩,
   .regular ⟨.polynomial 36,[15],⟨areaIndex (2,3,4),false,(340353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[37, 453, 467, 23, 17, 13, 438],⟨areaIndex (3,7,9),true,(27439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[425, 435, 7, 12, 3, 456],⟨areaIndex (1,8,9),true,(118887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[30, 9, 468, 469, 472, 12, 5],⟨areaIndex (4,5,7),true,(8331/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(8331/62500)⟩, ⟨areaIndex (1,8,9),true,(118887/500000)⟩, ⟨areaIndex (3,7,9),true,(27439/200000)⟩,
   ⟨areaIndex (2,3,4),false,(340353/500000)⟩, ⟨areaIndex (0,1,4),true,(158317/1000000)⟩, ⟨areaIndex (0,1,9),true,(16057/100000)⟩,
   ⟨areaIndex (4,5,9),true,(292391/1000000)⟩, ⟨areaIndex (3,5,7),true,(8771/31250)⟩, ⟨areaIndex (1,4,8),true,(285359/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(280031/1000000)⟩, ⟨areaIndex (7,8,9),true,(94031/1000000)⟩, ⟨areaIndex (5,7,8),true,(5917/62500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[425, 30, 8, 25, 481, 21, 473],⟨areaIndex (0,5,8),true,(180157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[423, 438, 2, 9, 5, 25],⟨areaIndex (0,4,8),true,(239569/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[472, 14],⟨areaIndex (0,4,9),true,(699209/1000000)⟩⟩, .regular ⟨.polynomial 38,[478, 1, 33],⟨areaIndex (0,3,4),true,(434413/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[479, 3, 448],⟨areaIndex (0,3,5),true,(366157/1000000)⟩⟩, .regular ⟨.polynomial 40,[481, 474, 7],⟨areaIndex (0,3,9),true,(64639/200000)⟩⟩,
   .regular ⟨.polynomial 43,[458, 456, 6],⟨areaIndex (2,4,5),true,(4989/15625)⟩⟩, .regular ⟨.polynomial 48,[467, 482, 463, 3, 15, 483, 440],⟨areaIndex (4,7,8),true,(621/6250)⟩⟩,
   .regular ⟨.polynomial 55,[15, 459, 450, 1, 452, 460, 11],⟨areaIndex (5,7,8),true,(3787/40000)⟩⟩, .regular ⟨.polynomial 53,[469, 465, 1],⟨areaIndex (1,4,8),true,(3567/12500)⟩⟩,
   .regular ⟨.polynomial 56,[454, 452, 1],⟨areaIndex (3,5,7),true,(11227/40000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(11227/40000)⟩, ⟨areaIndex (1,4,8),true,(3567/12500)⟩, ⟨areaIndex (5,7,8),true,(3787/40000)⟩,
   ⟨areaIndex (4,7,8),true,(621/6250)⟩, ⟨areaIndex (2,4,5),true,(4989/15625)⟩, ⟨areaIndex (0,3,9),true,(64639/200000)⟩,
   ⟨areaIndex (0,3,5),true,(366157/1000000)⟩, ⟨areaIndex (0,3,4),true,(434413/1000000)⟩, ⟨areaIndex (0,4,9),true,(699209/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(239569/1000000)⟩, ⟨areaIndex (0,5,8),true,(180157/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(366157/1000000)⟩, ⟨areaIndex (0,3,9),true,(64639/200000)⟩, ⟨areaIndex (0,4,9),true,(699209/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(280031/1000000)⟩, ⟨areaIndex (1,4,8),true,(3567/12500)⟩, ⟨areaIndex (3,5,7),true,(11227/40000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmppmStage0
