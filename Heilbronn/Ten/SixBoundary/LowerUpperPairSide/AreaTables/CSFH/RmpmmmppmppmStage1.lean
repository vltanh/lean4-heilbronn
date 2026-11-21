module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(131591/200000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((332391/1000000),(825689/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((463737/1000000),(881851/1000000)), ((151981/1000000),(323077/500000)), ((21133/200000),(34429/50000)), ((879/2000),(448587/500000)), ((748987/1000000),(1)), ((119863/1000000),(294143/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(810481209/1000000000)⟩, ⟨areaIndex (2,5,9),false,(409262969111/500000000000)⟩, ⟨areaIndex (2,4,9),false,(155746241599/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(328764551/500000000)⟩, ⟨areaIndex (1,4,9),false,(108391567169/125000000000)⟩,
   ⟨areaIndex (1,4,5),false,(825689/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(627246507187/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(54679881041/62500000000)⟩, ⟨areaIndex (0,1,4),false,(136182527797/200000000000)⟩, ⟨areaIndex (0,1,3),false,(75817618699/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(332391/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(98321128197/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(36946388937/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (810481209/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (409262969111/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (155746241599/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959007739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (328764551/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (108391567169/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (825689/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (627246507187/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (54679881041/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (136182527797/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (75817618699/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (332391/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (98321128197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (36946388937/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 7 0 1 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 7 1 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 9 2 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (1,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (4,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,5,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 7 0 1 4 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 1 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 9 0 1 4 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 9 0 2 4 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,2,4,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (0,2,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 7 1 3 4 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 4 3 5 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,5,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hbox hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 53, 19],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 54, 50],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[43, 42, 19],⟨areaIndex (1,5,9),true,(284321/1000000)⟩⟩, .regular ⟨.polynomial 2,[65, 55, 63, 60, 15],⟨areaIndex (0,1,9),true,(10343/100000)⟩⟩,
   .regular ⟨.polynomial 3,[66, 50, 63, 52, 18],⟨areaIndex (1,2,5),true,(27141/250000)⟩⟩, .regular ⟨.polynomial 4,[42, 39, 41, 40, 9],⟨areaIndex (2,5,7),true,(145171/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[59, 48, 58, 49, 19],⟨areaIndex (4,8,9),true,(132893/1000000)⟩⟩, .regular ⟨.polynomial 6,[53, 23, 4, 32, 7],⟨areaIndex (1,5,8),true,(12771/125000)⟩⟩,
   .regular ⟨.polynomial 7,[61, 47, 57, 51, 6],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 41, 61, 56, 14],⟨areaIndex (0,2,9),true,(10771/100000)⟩⟩,
   .regular ⟨.polynomial 9,[62, 25, 60, 3, 9],⟨areaIndex (4,7,9),true,(55393/500000)⟩⟩, .regular ⟨.polynomial 10,[28, 69, 61, 46, 62, 45, 13],⟨areaIndex (0,5,7),true,(146423/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(146423/1000000)⟩, ⟨areaIndex (4,7,9),true,(55393/500000)⟩, ⟨areaIndex (0,2,9),true,(10771/100000)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (1,5,8),true,(12771/125000)⟩, ⟨areaIndex (4,8,9),true,(132893/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(145171/1000000)⟩, ⟨areaIndex (1,2,5),true,(27141/250000)⟩, ⟨areaIndex (0,1,9),true,(10343/100000)⟩,
   ⟨areaIndex (1,5,9),true,(284321/1000000)⟩, ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[27, 70, 61, 46, 62, 45, 14],⟨areaIndex (0,7,8),true,(55343/500000)⟩⟩, .regular ⟨.polynomial 12,[73, 36, 65, 58, 9, 42, 18],⟨areaIndex (0,3,7),true,(115447/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 36, 60, 48, 9, 43, 17],⟨areaIndex (1,4,7),true,(150469/1000000)⟩⟩, .regular ⟨.polynomial 14,[53, 32, 49, 39, 51, 35, 16],⟨areaIndex (3,4,7),true,(95099/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 69, 59],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 67, 40],⟨areaIndex (0,3,9),true,(301447/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 68, 35],⟨areaIndex (0,5,9),true,(332423/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 69, 34],⟨areaIndex (0,8,9),true,(148343/500000)⟩⟩,
   .regular ⟨.polynomial 19,[63, 12, 41],⟨areaIndex (1,4,5),true,(36021/125000)⟩⟩, .regular ⟨.polynomial 20,[6, 61, 10],⟨areaIndex (1,4,9),true,(70851/200000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 56, 6],⟨areaIndex (2,3,4),true,(281099/1000000)⟩⟩, .regular ⟨.polynomial 22,[57, 54, 12],⟨areaIndex (2,4,9),true,(148393/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(148393/500000)⟩, ⟨areaIndex (2,3,4),true,(281099/1000000)⟩, ⟨areaIndex (1,4,9),true,(70851/200000)⟩,
   ⟨areaIndex (1,4,5),true,(36021/125000)⟩, ⟨areaIndex (0,8,9),true,(148343/500000)⟩, ⟨areaIndex (0,5,9),true,(332423/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(301447/1000000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (3,4,7),true,(95099/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(150469/1000000)⟩, ⟨areaIndex (0,3,7),true,(115447/1000000)⟩, ⟨areaIndex (0,7,8),true,(55343/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[18, 55, 41],⟨areaIndex (2,5,9),true,(331171/1000000)⟩⟩, .regular ⟨.polynomial 24,[46, 18, 41],⟨areaIndex (4,5,9),true,(318893/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(351607/500000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(681107/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(668829/1000000)⟩⟩, .regular ⟨.polynomial 27,[77],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 28,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[68],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[45, 75, 85, 23, 28, 41],⟨areaIndex (0,8,9),false,(62559/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[46, 76, 86, 24, 15, 77, 60],⟨areaIndex (3,8,9),true,(73437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[47, 77, 87, 25, 86, 12],⟨areaIndex (4,8,9),true,(35793/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 58, 85, 21, 97, 83, 82],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,8,9),true,(35793/250000)⟩, ⟨areaIndex (3,8,9),true,(73437/500000)⟩,
   ⟨areaIndex (0,8,9),false,(62559/100000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(668829/1000000)⟩, ⟨areaIndex (2,5,9),false,(681107/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(351607/500000)⟩, ⟨areaIndex (4,5,9),true,(318893/1000000)⟩, ⟨areaIndex (2,5,9),true,(331171/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[45, 1, 16, 89, 19, 32],⟨areaIndex (0,1,8),true,(108053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[46, 2, 17, 90, 48, 39],⟨areaIndex (2,8,9),false,(139883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[5, 53, 88, 25, 94, 66, 65],⟨areaIndex (3,4,7),true,(2413/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 54, 89, 26, 91, 4],⟨areaIndex (4,7,9),true,(124453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[47, 63, 80, 85, 99, 95, 21],⟨areaIndex (0,5,7),true,(37301/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[48, 64, 81, 86, 4, 95, 21],⟨areaIndex (0,7,8),true,(60949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[49, 65, 82, 87, 85, 70, 7],⟨areaIndex (4,7,8),true,(24907/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[49, 64, 35, 86, 7, 77, 37],⟨areaIndex (2,7,8),true,(101351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[50, 65, 36, 87, 89, 5, 70],⟨areaIndex (3,7,8),true,(117371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[49, 6, 79, 81, 107, 106, 28],⟨areaIndex (0,1,7),true,(65833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[50, 7, 80, 82, 16, 92, 25],⟨areaIndex (1,5,7),true,(65311/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[51, 8, 81, 83, 16, 77],⟨areaIndex (3,5,7),false,(637277/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(637277/1000000)⟩, ⟨areaIndex (1,5,7),true,(65311/200000)⟩, ⟨areaIndex (0,1,7),true,(65833/500000)⟩,
   ⟨areaIndex (3,7,8),true,(117371/1000000)⟩, ⟨areaIndex (2,7,8),true,(101351/1000000)⟩, ⟨areaIndex (4,7,8),true,(24907/250000)⟩,
   ⟨areaIndex (0,7,8),true,(60949/500000)⟩, ⟨areaIndex (0,5,7),true,(37301/250000)⟩, ⟨areaIndex (4,7,9),true,(124453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2413/20000)⟩, ⟨areaIndex (2,8,9),false,(139883/250000)⟩, ⟨areaIndex (0,1,8),true,(108053/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[52, 9, 82, 84, 21, 16],⟨areaIndex (4,5,7),false,(547571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[11, 64, 80, 5, 26, 77, 76],⟨areaIndex (3,4,7),true,(124263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 68, 5, 75, 96, 3],⟨areaIndex (1,5,8),true,(136099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 69, 8, 72, 34, 110, 5],⟨areaIndex (0,1,8),true,(132707/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 67],⟨areaIndex (0,4,9),true,(349739/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 71],⟨areaIndex (2,3,5),true,(701201/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 107, 97],⟨areaIndex (0,1,4),true,(318707/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 105, 72],⟨areaIndex (0,5,9),true,(83801/250000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 106, 71],⟨areaIndex (0,8,9),true,(153949/500000)⟩⟩, .regular ⟨.polynomial 34,[21, 102, 93],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 35,[101, 7, 79],⟨areaIndex (1,4,5),true,(322099/1000000)⟩⟩, .regular ⟨.polynomial 36,[44, 99, 19],⟨areaIndex (1,4,9),true,(183961/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(183961/500000)⟩, ⟨areaIndex (1,4,5),true,(322099/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩,
   ⟨areaIndex (0,8,9),true,(153949/500000)⟩, ⟨areaIndex (0,5,9),true,(83801/250000)⟩, ⟨areaIndex (0,1,4),true,(318707/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(701201/1000000)⟩, ⟨areaIndex (0,4,9),true,(349739/500000)⟩, ⟨areaIndex (0,1,8),true,(132707/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(136099/1000000)⟩, ⟨areaIndex (3,4,7),true,(124263/1000000)⟩, ⟨areaIndex (4,5,7),false,(547571/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[13, 100, 77],⟨areaIndex (1,5,9),true,(102511/200000)⟩⟩, .regular ⟨.polynomial 37,[97, 95, 11],⟨areaIndex (2,3,4),true,(310263/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[96, 93, 22],⟨areaIndex (2,4,9),true,(310453/1000000)⟩⟩, .regular ⟨.polynomial 39,[88, 18, 81],⟨areaIndex (3,5,7),true,(303371/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[89, 30, 80],⟨areaIndex (3,5,9),true,(166437/500000)⟩⟩, .regular ⟨.polynomial 41,[86, 22, 83],⟨areaIndex (4,5,7),true,(71407/250000)⟩⟩,
   .regular ⟨.polynomial 42,[87, 31, 82],⟨areaIndex (4,5,9),true,(82293/250000)⟩⟩, .regular ⟨.polynomial 2,[129, 14, 12, 57, 79],⟨areaIndex (0,1,9),true,(14199/125000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 102, 104, 103, 72],⟨areaIndex (2,5,7),true,(146189/1000000)⟩⟩, .regular ⟨.polynomial 5,[122, 9, 16, 112, 82],⟨areaIndex (4,8,9),true,(72893/500000)⟩⟩,
   .regular ⟨.polynomial 43,[129, 16, 125, 40, 78],⟨areaIndex (0,2,5),true,(18059/125000)⟩⟩, .regular ⟨.polynomial 44,[17, 89, 2, 96, 23],⟨areaIndex (2,5,8),true,(61831/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(61831/500000)⟩, ⟨areaIndex (0,2,5),true,(18059/125000)⟩, ⟨areaIndex (4,8,9),true,(72893/500000)⟩,
   ⟨areaIndex (2,5,7),true,(146189/1000000)⟩, ⟨areaIndex (0,1,9),true,(14199/125000)⟩, ⟨areaIndex (4,5,9),true,(82293/250000)⟩,
   ⟨areaIndex (4,5,7),true,(71407/250000)⟩, ⟨areaIndex (3,5,9),true,(166437/500000)⟩, ⟨areaIndex (3,5,7),true,(303371/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(310453/1000000)⟩, ⟨areaIndex (2,3,4),true,(310263/1000000)⟩, ⟨areaIndex (1,5,9),true,(102511/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[4, 9, 19, 119, 77],⟨areaIndex (0,2,9),true,(115687/1000000)⟩⟩, .regular ⟨.polynomial 9,[20, 88, 123, 3, 40],⟨areaIndex (4,7,9),true,(15707/125000)⟩⟩,
   .regular ⟨.polynomial 10,[91, 132, 124, 109, 18, 108, 76],⟨areaIndex (0,5,7),true,(154813/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 106, 22, 39, 7, 109, 80],⟨areaIndex (0,2,7),true,(139109/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 99, 23, 121, 8, 26, 81],⟨areaIndex (0,3,7),true,(62739/500000)⟩⟩, .regular ⟨.polynomial 13,[19, 11, 123, 111, 47, 27, 46],⟨areaIndex (1,4,7),true,(48787/250000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 99, 24, 121, 48, 106, 86],⟨areaIndex (2,4,8),true,(30083/250000)⟩⟩, .regular ⟨.polynomial 47,[24, 95, 122, 23, 132, 18, 50],⟨areaIndex (0,1,8),true,(32439/200000)⟩⟩,
   .regular ⟨.polynomial 48,[138, 96, 1, 24, 133, 55, 51],⟨areaIndex (0,2,8),true,(15773/100000)⟩⟩, .regular ⟨.polynomial 14,[19, 98, 115, 16, 117, 14, 53],⟨areaIndex (3,4,7),true,(132761/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 135, 125],⟨areaIndex (0,1,4),true,(69639/200000)⟩⟩, .regular ⟨.polynomial 49,[2, 136, 4],⟨areaIndex (0,2,4),true,(185531/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(185531/500000)⟩, ⟨areaIndex (0,1,4),true,(69639/200000)⟩, ⟨areaIndex (3,4,7),true,(132761/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(15773/100000)⟩, ⟨areaIndex (0,1,8),true,(32439/200000)⟩, ⟨areaIndex (2,4,8),true,(30083/250000)⟩,
   ⟨areaIndex (1,4,7),true,(48787/250000)⟩, ⟨areaIndex (0,3,7),true,(62739/500000)⟩, ⟨areaIndex (0,2,7),true,(139109/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(154813/1000000)⟩, ⟨areaIndex (4,7,9),true,(15707/125000)⟩, ⟨areaIndex (0,2,9),true,(115687/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[7, 134, 107],⟨areaIndex (0,3,9),true,(155739/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 135, 102],⟨areaIndex (0,5,9),true,(340813/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 126, 12],⟨areaIndex (1,4,9),true,(103451/250000)⟩⟩, .regular ⟨.polynomial 21,[123, 121, 5],⟨areaIndex (2,3,4),true,(318761/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 16, 109],⟨areaIndex (2,4,5),true,(168497/500000)⟩⟩, .regular ⟨.polynomial 23,[20, 120, 106],⟨areaIndex (2,5,9),true,(332189/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[111, 20, 106],⟨areaIndex (4,5,9),true,(165893/500000)⟩⟩, .regular ⟨.polynomial 51,[8],⟨areaIndex (1,3,4),false,(130361/200000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(334107/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(667811/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[36],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 28,[41],⟨areaIndex (3,4,5),false,(298799/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(298799/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (4,5,9),false,(667811/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(334107/500000)⟩, ⟨areaIndex (1,3,4),false,(130361/200000)⟩, ⟨areaIndex (4,5,9),true,(165893/500000)⟩,
   ⟨areaIndex (2,5,9),true,(332189/1000000)⟩, ⟨areaIndex (2,4,5),true,(168497/500000)⟩, ⟨areaIndex (2,3,4),true,(318761/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(103451/250000)⟩, ⟨areaIndex (0,5,9),true,(340813/1000000)⟩, ⟨areaIndex (0,3,9),true,(155739/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 52,[8],⟨areaIndex (2,4,5),false,(681239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[110, 140, 150, 17, 29, 106],⟨areaIndex (0,8,9),false,(312101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[111, 141, 151, 18, 22, 62, 132],⟨areaIndex (2,7,8),true,(102299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[112, 142, 152, 19, 14, 143, 126],⟨areaIndex (3,8,9),true,(37061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[113, 143, 153, 20, 47, 13],⟨areaIndex (4,8,9),true,(152053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[111, 124, 151, 24, 163, 43, 148],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 117, 152, 60, 49, 1],⟨areaIndex (4,7,9),true,(126869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[110, 126, 143, 148, 23, 157, 46],⟨areaIndex (0,7,8),true,(32633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[111, 127, 144, 149, 147, 132, 3],⟨areaIndex (4,7,8),true,(100801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[111, 126, 54, 148, 150, 23, 41],⟨areaIndex (3,7,8),true,(7703/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[110, 24, 140, 142, 11, 152, 47],⟨areaIndex (1,5,7),true,(347113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[111, 25, 141, 143, 53, 18],⟨areaIndex (2,5,7),true,(3671/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(3671/25000)⟩, ⟨areaIndex (1,5,7),true,(347113/1000000)⟩, ⟨areaIndex (3,7,8),true,(7703/62500)⟩,
   ⟨areaIndex (4,7,8),true,(100801/1000000)⟩, ⟨areaIndex (0,7,8),true,(32633/250000)⟩, ⟨areaIndex (4,7,9),true,(126869/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (4,8,9),true,(152053/1000000)⟩, ⟨areaIndex (3,8,9),true,(37061/250000)⟩,
   ⟨areaIndex (2,7,8),true,(102299/1000000)⟩, ⟨areaIndex (0,8,9),false,(312101/500000)⟩, ⟨areaIndex (2,4,5),false,(681239/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[112, 26, 142, 144, 11, 12],⟨areaIndex (4,5,7),false,(265397/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[61, 127, 3, 134, 155, 2],⟨areaIndex (1,5,8),true,(139099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[62, 128, 4, 135, 56, 2],⟨areaIndex (2,5,8),true,(123757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 129, 6, 132, 27, 40, 35],⟨areaIndex (0,2,8),true,(180767/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 127],⟨areaIndex (0,4,9),true,(700651/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 131],⟨areaIndex (2,3,5),true,(702149/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 167, 35],⟨areaIndex (0,2,4),true,(394099/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 165, 130],⟨areaIndex (0,8,9),true,(79133/250000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 161, 152],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 35,[160, 7, 138],⟨areaIndex (1,4,5),true,(325099/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 158, 15],⟨areaIndex (1,4,9),true,(415017/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 159, 136],⟨areaIndex (1,5,9),true,(533113/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(533113/1000000)⟩, ⟨areaIndex (1,4,9),true,(415017/1000000)⟩, ⟨areaIndex (1,4,5),true,(325099/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,8,9),true,(79133/250000)⟩, ⟨areaIndex (0,2,4),true,(394099/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702149/1000000)⟩, ⟨areaIndex (0,4,9),true,(700651/1000000)⟩, ⟨areaIndex (0,2,8),true,(180767/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(123757/1000000)⟩, ⟨areaIndex (1,5,8),true,(139099/1000000)⟩, ⟨areaIndex (4,5,7),false,(265397/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 54,[41, 9, 141],⟨areaIndex (2,4,5),true,(337089/1000000)⟩⟩, .regular ⟨.polynomial 38,[155, 152, 18],⟨areaIndex (2,4,9),true,(312869/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[147, 16, 140],⟨areaIndex (3,5,7),true,(4832/15625)⟩⟩, .regular ⟨.polynomial 40,[148, 23, 139],⟨areaIndex (3,5,9),true,(83561/250000)⟩⟩,
   .regular ⟨.polynomial 41,[145, 19, 142],⟨areaIndex (4,5,7),true,(286801/1000000)⟩⟩, .regular ⟨.polynomial 42,[146, 24, 141],⟨areaIndex (4,5,9),true,(338053/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[188, 13, 43, 53, 138],⟨areaIndex (0,1,9),true,(60261/500000)⟩⟩, .regular ⟨.polynomial 5,[180, 8, 14, 170, 140],⟨areaIndex (4,8,9),true,(152379/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[187, 14, 183, 33, 136],⟨areaIndex (0,2,5),true,(150753/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 7, 16, 176, 134],⟨areaIndex (0,2,9),true,(11863/100000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 145, 180, 2, 32],⟨areaIndex (4,7,9),true,(127093/1000000)⟩⟩, .regular ⟨.polynomial 10,[148, 16, 181, 10, 45, 165, 133],⟨areaIndex (0,5,7),true,(160029/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(160029/1000000)⟩, ⟨areaIndex (4,7,9),true,(127093/1000000)⟩, ⟨areaIndex (0,2,9),true,(11863/100000)⟩,
   ⟨areaIndex (0,2,5),true,(150753/1000000)⟩, ⟨areaIndex (4,8,9),true,(152379/1000000)⟩, ⟨areaIndex (0,1,9),true,(60261/500000)⟩,
   ⟨areaIndex (4,5,9),true,(338053/1000000)⟩, ⟨areaIndex (4,5,7),true,(286801/1000000)⟩, ⟨areaIndex (3,5,9),true,(83561/250000)⟩,
   ⟨areaIndex (3,5,7),true,(4832/15625)⟩, ⟨areaIndex (2,4,9),true,(312869/1000000)⟩, ⟨areaIndex (2,4,5),true,(337089/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[49, 163, 19, 30, 5, 166, 137],⟨areaIndex (0,2,7),true,(145269/1000000)⟩⟩, .regular ⟨.polynomial 55,[163, 31, 15, 169, 179, 167, 41],⟨areaIndex (2,5,7),true,(149633/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[51, 157, 21, 179, 7, 52, 139],⟨areaIndex (0,3,7),true,(130941/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 10, 181, 169, 40, 53, 104],⟨areaIndex (1,4,7),true,(202189/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 157, 22, 179, 41, 164, 144],⟨areaIndex (2,4,8),true,(122729/1000000)⟩⟩, .regular ⟨.polynomial 47,[54, 153, 180, 51, 190, 17, 43],⟨areaIndex (0,1,8),true,(170193/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 155, 172, 14, 174, 12, 45],⟨areaIndex (3,4,7),true,(34483/250000)⟩⟩, .regular ⟨.polynomial 15,[1, 192, 182],⟨areaIndex (0,1,4),true,(356193/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[28, 193, 3],⟨areaIndex (0,2,4),true,(24781/62500)⟩⟩, .regular ⟨.polynomial 16,[6, 191, 164],⟨areaIndex (0,3,9),true,(316941/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 192, 159],⟨areaIndex (0,5,9),true,(346029/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 183, 12],⟨areaIndex (1,4,9),true,(211141/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(211141/500000)⟩, ⟨areaIndex (0,5,9),true,(346029/1000000)⟩, ⟨areaIndex (0,3,9),true,(316941/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(24781/62500)⟩, ⟨areaIndex (0,1,4),true,(356193/1000000)⟩, ⟨areaIndex (3,4,7),true,(34483/250000)⟩,
   ⟨areaIndex (0,1,8),true,(170193/1000000)⟩, ⟨areaIndex (2,4,8),true,(122729/1000000)⟩, ⟨areaIndex (1,4,7),true,(202189/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(130941/1000000)⟩, ⟨areaIndex (2,5,7),true,(149633/1000000)⟩, ⟨areaIndex (0,2,7),true,(145269/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[180, 178, 5],⟨areaIndex (2,3,4),true,(80983/250000)⟩⟩, .regular ⟨.polynomial 23,[11, 176, 162],⟨areaIndex (2,5,9),true,(335633/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[167, 18, 162],⟨areaIndex (4,5,9),true,(338379/1000000)⟩⟩, .regular ⟨.polynomial 51,[7],⟨areaIndex (1,3,4),false,(643807/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(661621/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(664367/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[33],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 28,[37],⟨areaIndex (3,4,5),false,(297851/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7],⟨areaIndex (2,4,5),false,(169017/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[166, 196, 206, 15, 26, 162],⟨areaIndex (0,8,9),false,(77907/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[167, 197, 207, 16, 21, 52, 188],⟨areaIndex (2,7,8),true,(20699/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[168, 198, 208, 17, 13, 199, 182],⟨areaIndex (3,8,9),true,(14899/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(14899/100000)⟩, ⟨areaIndex (2,7,8),true,(20699/200000)⟩, ⟨areaIndex (0,8,9),false,(77907/125000)⟩,
   ⟨areaIndex (2,4,5),false,(169017/250000)⟩, ⟨areaIndex (3,4,5),false,(297851/1000000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩,
   ⟨areaIndex (4,5,9),false,(664367/1000000)⟩, ⟨areaIndex (2,5,9),false,(661621/1000000)⟩, ⟨areaIndex (1,3,4),false,(643807/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(338379/1000000)⟩, ⟨areaIndex (2,5,9),true,(335633/1000000)⟩, ⟨areaIndex (2,3,4),true,(80983/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[169, 199, 209, 18, 43, 12],⟨areaIndex (4,8,9),true,(153371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[167, 180, 207, 22, 219, 40, 204],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 173, 208, 54, 45, 1],⟨areaIndex (4,7,9),true,(63717/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[166, 182, 199, 204, 21, 213, 43],⟨areaIndex (0,7,8),true,(132729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[167, 183, 200, 205, 203, 188, 3],⟨areaIndex (4,7,8),true,(4039/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[167, 182, 51, 204, 206, 22, 38],⟨areaIndex (3,7,8),true,(62463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[166, 23, 196, 198, 11, 208, 44],⟨areaIndex (1,5,7),true,(1747/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[167, 24, 197, 199, 10, 11],⟨areaIndex (4,5,7),false,(65869/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[116, 182, 2, 189, 210, 1],⟨areaIndex (1,5,8),true,(139433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[117, 183, 3, 190, 51, 31],⟨areaIndex (2,5,8),true,(124303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 184, 5, 187, 25, 37, 33],⟨areaIndex (0,2,8),true,(95329/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 182],⟨areaIndex (0,4,9),true,(28033/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(28033/40000)⟩, ⟨areaIndex (0,2,8),true,(95329/500000)⟩, ⟨areaIndex (2,5,8),true,(124303/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(139433/1000000)⟩, ⟨areaIndex (4,5,7),false,(65869/125000)⟩, ⟨areaIndex (1,5,7),true,(1747/5000)⟩,
   ⟨areaIndex (3,7,8),true,(62463/500000)⟩, ⟨areaIndex (4,7,8),true,(4039/40000)⟩, ⟨areaIndex (0,7,8),true,(132729/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(63717/500000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (4,8,9),true,(153371/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[13, 186],⟨areaIndex (2,3,5),true,(140669/200000)⟩⟩, .regular ⟨.polynomial 53,[2, 222, 32],⟨areaIndex (0,2,4),true,(406387/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 220, 185],⟨areaIndex (0,8,9),true,(318729/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 216, 207],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[215, 7, 193],⟨areaIndex (1,4,5),true,(325433/1000000)⟩⟩, .regular ⟨.polynomial 36,[37, 213, 14],⟨areaIndex (1,4,9),true,(422623/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 214, 191],⟨areaIndex (1,5,9),true,(2677/5000)⟩⟩, .regular ⟨.polynomial 54,[38, 9, 196],⟨areaIndex (2,4,5),true,(5313/15625)⟩⟩,
   .regular ⟨.polynomial 38,[210, 207, 17],⟨areaIndex (2,4,9),true,(156717/500000)⟩⟩, .regular ⟨.polynomial 39,[202, 15, 195],⟨areaIndex (3,5,7),true,(155463/500000)⟩⟩,
   .regular ⟨.polynomial 40,[203, 22, 194],⟨areaIndex (3,5,9),true,(33499/100000)⟩⟩, .regular ⟨.polynomial 41,[200, 18, 197],⟨areaIndex (4,5,7),true,(11479/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(11479/40000)⟩, ⟨areaIndex (3,5,9),true,(33499/100000)⟩, ⟨areaIndex (3,5,7),true,(155463/500000)⟩,
   ⟨areaIndex (2,4,9),true,(156717/500000)⟩, ⟨areaIndex (2,4,5),true,(5313/15625)⟩, ⟨areaIndex (1,5,9),true,(2677/5000)⟩,
   ⟨areaIndex (1,4,9),true,(422623/1000000)⟩, ⟨areaIndex (1,4,5),true,(325433/1000000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(318729/1000000)⟩, ⟨areaIndex (0,2,4),true,(406387/1000000)⟩, ⟨areaIndex (2,3,5),true,(140669/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[201, 23, 196],⟨areaIndex (4,5,9),true,(339371/1000000)⟩⟩, .regular ⟨.polynomial 2,[243, 13, 41, 51, 193],⟨areaIndex (0,1,9),true,(30699/250000)⟩⟩,
   .regular ⟨.polynomial 5,[235, 8, 14, 225, 195],⟨areaIndex (4,8,9),true,(76721/500000)⟩⟩, .regular ⟨.polynomial 43,[242, 14, 238, 32, 191],⟨areaIndex (0,2,5),true,(151597/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 7, 16, 231, 189],⟨areaIndex (0,2,9),true,(119549/1000000)⟩⟩, .regular ⟨.polynomial 9,[17, 200, 235, 2, 31],⟨areaIndex (4,7,9),true,(12747/100000)⟩⟩,
   .regular ⟨.polynomial 10,[203, 16, 236, 10, 43, 220, 188],⟨areaIndex (0,5,7),true,(81541/500000)⟩⟩, .regular ⟨.polynomial 45,[47, 218, 19, 29, 5, 221, 192],⟨areaIndex (0,2,7),true,(73321/500000)⟩⟩,
   .regular ⟨.polynomial 55,[218, 30, 15, 224, 234, 222, 40],⟨areaIndex (2,5,7),true,(30317/200000)⟩⟩, .regular ⟨.polynomial 12,[49, 212, 21, 234, 7, 50, 194],⟨areaIndex (0,3,7),true,(132897/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 10, 236, 224, 39, 51, 159],⟨areaIndex (1,4,7),true,(25557/125000)⟩⟩, .regular ⟨.polynomial 46,[19, 212, 22, 234, 40, 219, 199],⟨areaIndex (2,4,8),true,(61557/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(61557/500000)⟩, ⟨areaIndex (1,4,7),true,(25557/125000)⟩, ⟨areaIndex (0,3,7),true,(132897/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(30317/200000)⟩, ⟨areaIndex (0,2,7),true,(73321/500000)⟩, ⟨areaIndex (0,5,7),true,(81541/500000)⟩,
   ⟨areaIndex (4,7,9),true,(12747/100000)⟩, ⟨areaIndex (0,2,9),true,(119549/1000000)⟩, ⟨areaIndex (0,2,5),true,(151597/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(76721/500000)⟩, ⟨areaIndex (0,1,9),true,(30699/250000)⟩, ⟨areaIndex (4,5,9),true,(339371/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[52, 208, 235, 49, 245, 17, 42],⟨areaIndex (0,1,8),true,(34649/200000)⟩⟩, .regular ⟨.polynomial 14,[48, 210, 227, 14, 229, 12, 44],⟨areaIndex (3,4,7),true,(140323/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 247, 237],⟨areaIndex (0,1,4),true,(71849/200000)⟩⟩, .regular ⟨.polynomial 49,[28, 248, 3],⟨areaIndex (0,2,4),true,(101693/250000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 246, 219],⟨areaIndex (0,3,9),true,(318897/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 247, 214],⟨areaIndex (0,5,9),true,(174541/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 238, 12],⟨areaIndex (1,4,9),true,(212463/500000)⟩⟩, .regular ⟨.polynomial 21,[235, 233, 5],⟨areaIndex (2,3,4),true,(326323/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 231, 217],⟨areaIndex (2,5,9),true,(67517/200000)⟩⟩, .regular ⟨.polynomial 24,[222, 18, 217],⟨areaIndex (4,5,9),true,(169721/500000)⟩⟩,
   .regular ⟨.polynomial 51,[7],⟨areaIndex (1,3,4),false,(128151/200000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(330279/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(330279/500000)⟩, ⟨areaIndex (1,3,4),false,(128151/200000)⟩, ⟨areaIndex (4,5,9),true,(169721/500000)⟩,
   ⟨areaIndex (2,5,9),true,(67517/200000)⟩, ⟨areaIndex (2,3,4),true,(326323/1000000)⟩, ⟨areaIndex (1,4,9),true,(212463/500000)⟩,
   ⟨areaIndex (0,5,9),true,(174541/500000)⟩, ⟨areaIndex (0,3,9),true,(318897/1000000)⟩, ⟨areaIndex (0,2,4),true,(101693/250000)⟩,
   ⟨areaIndex (0,1,4),true,(71849/200000)⟩, ⟨areaIndex (3,4,7),true,(140323/1000000)⟩, ⟨areaIndex (0,1,8),true,(34649/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(132483/200000)⟩⟩, .regular ⟨.polynomial 27,[33],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[37],⟨areaIndex (3,4,5),false,(59331/200000)⟩⟩, .regular ⟨.polynomial 52,[7],⟨areaIndex (2,4,5),false,(673677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[221, 251, 261, 15, 26, 217],⟨areaIndex (0,8,9),false,(124589/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[222, 252, 262, 16, 21, 51, 243],⟨areaIndex (2,7,8),true,(25931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[223, 253, 263, 17, 13, 254, 237],⟨areaIndex (3,8,9),true,(149257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[224, 254, 264, 18, 43, 12],⟨areaIndex (4,8,9),true,(38439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[222, 235, 262, 22, 274, 40, 259],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 228, 263, 53, 45, 1],⟨areaIndex (4,7,9),true,(127581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[221, 237, 254, 259, 21, 268, 43],⟨areaIndex (0,7,8),true,(133423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[222, 238, 255, 260, 258, 243, 3],⟨areaIndex (4,7,8),true,(50513/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(50513/500000)⟩, ⟨areaIndex (0,7,8),true,(133423/1000000)⟩, ⟨areaIndex (4,7,9),true,(127581/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (4,8,9),true,(38439/250000)⟩, ⟨areaIndex (3,8,9),true,(149257/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25931/250000)⟩, ⟨areaIndex (0,8,9),false,(124589/200000)⟩, ⟨areaIndex (2,4,5),false,(673677/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(59331/200000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (4,5,9),false,(132483/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[222, 237, 51, 259, 261, 22, 38],⟨areaIndex (3,7,8),true,(125537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[221, 23, 251, 253, 11, 263, 44],⟨areaIndex (1,5,7),true,(349667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[222, 24, 252, 254, 10, 11],⟨areaIndex (4,5,7),false,(131267/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[171, 237, 2, 244, 265, 1],⟨areaIndex (1,5,8),true,(8717/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[172, 238, 3, 245, 51, 31],⟨areaIndex (2,5,8),true,(62381/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 239, 5, 242, 25, 37, 33],⟨areaIndex (0,2,8),true,(193669/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 237],⟨areaIndex (0,4,9),true,(175219/250000)⟩⟩, .regular ⟨.polynomial 30,[13, 241],⟨areaIndex (2,3,5),true,(351787/500000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 277, 32],⟨areaIndex (0,2,4),true,(409783/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 275, 240],⟨areaIndex (0,8,9),true,(319423/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 271, 262],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 35,[270, 7, 248],⟨areaIndex (1,4,5),true,(10171/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(10171/31250)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(319423/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(409783/1000000)⟩, ⟨areaIndex (2,3,5),true,(351787/500000)⟩, ⟨areaIndex (0,4,9),true,(175219/250000)⟩,
   ⟨areaIndex (0,2,8),true,(193669/1000000)⟩, ⟨areaIndex (2,5,8),true,(62381/500000)⟩, ⟨areaIndex (1,5,8),true,(8717/62500)⟩,
   ⟨areaIndex (4,5,7),false,(131267/250000)⟩, ⟨areaIndex (1,5,7),true,(349667/1000000)⟩, ⟨areaIndex (3,7,8),true,(125537/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[37, 268, 14],⟨areaIndex (1,4,9),true,(425037/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 269, 246],⟨areaIndex (1,5,9),true,(535667/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[38, 9, 251],⟨areaIndex (2,4,5),true,(85219/250000)⟩⟩, .regular ⟨.polynomial 38,[265, 262, 17],⟨areaIndex (2,4,9),true,(313581/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[257, 15, 250],⟨areaIndex (3,5,7),true,(311537/1000000)⟩⟩, .regular ⟨.polynomial 40,[258, 22, 249],⟨areaIndex (3,5,9),true,(335257/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[255, 18, 252],⟨areaIndex (4,5,7),true,(143513/500000)⟩⟩, .regular ⟨.polynomial 42,[256, 23, 251],⟨areaIndex (4,5,9),true,(84939/250000)⟩⟩,
   .regular ⟨.polynomial 2,[298, 13, 41, 51, 248],⟨areaIndex (0,1,9),true,(123593/1000000)⟩⟩, .regular ⟨.polynomial 5,[290, 8, 14, 280, 250],⟨areaIndex (4,8,9),true,(76889/500000)⟩⟩,
   .regular ⟨.polynomial 43,[297, 14, 293, 32, 246],⟨areaIndex (0,2,5),true,(30341/200000)⟩⟩, .regular ⟨.polynomial 8,[2, 7, 16, 286, 244],⟨areaIndex (0,2,9),true,(119863/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(119863/1000000)⟩, ⟨areaIndex (0,2,5),true,(30341/200000)⟩, ⟨areaIndex (4,8,9),true,(76889/500000)⟩,
   ⟨areaIndex (0,1,9),true,(123593/1000000)⟩, ⟨areaIndex (4,5,9),true,(84939/250000)⟩, ⟨areaIndex (4,5,7),true,(143513/500000)⟩,
   ⟨areaIndex (3,5,9),true,(335257/1000000)⟩, ⟨areaIndex (3,5,7),true,(311537/1000000)⟩, ⟨areaIndex (2,4,9),true,(313581/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(85219/250000)⟩, ⟨areaIndex (1,5,9),true,(535667/1000000)⟩, ⟨areaIndex (1,4,9),true,(425037/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 9,[17, 255, 290, 2, 31],⟨areaIndex (4,7,9),true,(15949/125000)⟩⟩, .regular ⟨.polynomial 10,[258, 16, 291, 10, 43, 275, 243],⟨areaIndex (0,5,7),true,(16417/100000)⟩⟩,
   .regular ⟨.polynomial 56,[267, 10, 258, 42, 8, 50, 34],⟨areaIndex (3,8,9),true,(29921/200000)⟩⟩, .regular ⟨.polynomial 45,[48, 274, 20, 30, 6, 277, 248],⟨areaIndex (0,2,7),true,(147091/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[274, 31, 16, 280, 290, 278, 41],⟨areaIndex (2,5,7),true,(76159/500000)⟩⟩, .regular ⟨.polynomial 12,[50, 268, 22, 290, 8, 51, 250],⟨areaIndex (0,3,7),true,(66849/500000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 11, 292, 280, 40, 52, 215],⟨areaIndex (1,4,7),true,(51333/250000)⟩⟩, .regular ⟨.polynomial 46,[20, 268, 23, 290, 41, 275, 255],⟨areaIndex (2,4,8),true,(123167/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[53, 264, 291, 50, 301, 18, 43],⟨areaIndex (0,1,8),true,(3493/20000)⟩⟩, .regular ⟨.polynomial 14,[49, 266, 283, 15, 285, 13, 45],⟨areaIndex (3,4,7),true,(70489/500000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 303, 293],⟨areaIndex (0,1,4),true,(7213/20000)⟩⟩, .regular ⟨.polynomial 49,[29, 304, 3],⟨areaIndex (0,2,4),true,(102459/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(102459/250000)⟩, ⟨areaIndex (0,1,4),true,(7213/20000)⟩, ⟨areaIndex (3,4,7),true,(70489/500000)⟩,
   ⟨areaIndex (0,1,8),true,(3493/20000)⟩, ⟨areaIndex (2,4,8),true,(123167/1000000)⟩, ⟨areaIndex (1,4,7),true,(51333/250000)⟩,
   ⟨areaIndex (0,3,7),true,(66849/500000)⟩, ⟨areaIndex (2,5,7),true,(76159/500000)⟩, ⟨areaIndex (0,2,7),true,(147091/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(29921/200000)⟩, ⟨areaIndex (0,5,7),true,(16417/100000)⟩, ⟨areaIndex (4,7,9),true,(15949/125000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[10, 302, 269],⟨areaIndex (0,5,9),true,(35017/100000)⟩⟩, .regular ⟨.polynomial 20,[6, 293, 12],⟨areaIndex (1,4,9),true,(106481/250000)⟩⟩,
   .regular ⟨.polynomial 21,[290, 288, 4],⟨areaIndex (2,3,4),true,(163489/500000)⟩⟩, .regular ⟨.polynomial 23,[10, 286, 272],⟨areaIndex (2,5,9),true,(169159/500000)⟩⟩,
   .regular ⟨.polynomial 57,[281, 13, 272],⟨areaIndex (3,5,9),true,(67121/200000)⟩⟩, .regular ⟨.polynomial 24,[278, 19, 273],⟨areaIndex (4,5,9),true,(169889/500000)⟩⟩,
   .regular ⟨.polynomial 51,[7],⟨areaIndex (1,3,4),false,(12787/20000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(330111/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(330841/500000)⟩⟩, .regular ⟨.polynomial 27,[34],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 28,[38],⟨areaIndex (3,4,5),false,(148213/500000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,4,5),false,(336511/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(336511/500000)⟩, ⟨areaIndex (3,4,5),false,(148213/500000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩,
   ⟨areaIndex (4,5,9),false,(330841/500000)⟩, ⟨areaIndex (2,5,9),false,(330111/500000)⟩, ⟨areaIndex (1,3,4),false,(12787/20000)⟩,
   ⟨areaIndex (4,5,9),true,(169889/500000)⟩, ⟨areaIndex (3,5,9),true,(67121/200000)⟩, ⟨areaIndex (2,5,9),true,(169159/500000)⟩,
   ⟨areaIndex (2,3,4),true,(163489/500000)⟩, ⟨areaIndex (1,4,9),true,(106481/250000)⟩, ⟨areaIndex (0,5,9),true,(35017/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[277, 307, 317, 15, 27, 273],⟨areaIndex (0,8,9),false,(155709/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[278, 308, 318, 16, 21, 52, 299],⟨areaIndex (2,7,8),true,(10379/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[279, 309, 319, 17, 43, 12],⟨areaIndex (4,8,9),true,(153899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[277, 290, 317, 21, 329, 40, 314],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 283, 318, 53, 45, 1],⟨areaIndex (4,7,9),true,(7977/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[276, 292, 309, 314, 20, 323, 43],⟨areaIndex (0,7,8),true,(1337/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[277, 293, 310, 315, 313, 298, 3],⟨areaIndex (4,7,8),true,(20209/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[277, 292, 51, 314, 316, 21, 38],⟨areaIndex (3,7,8),true,(62859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[276, 22, 306, 308, 10, 318, 44],⟨areaIndex (1,5,7),true,(349699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[277, 23, 307, 309, 9, 10],⟨areaIndex (4,5,7),false,(262283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[226, 292, 2, 299, 320, 1],⟨areaIndex (1,5,8),true,(139477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[227, 293, 3, 300, 51, 30],⟨areaIndex (2,5,8),true,(124903/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(124903/1000000)⟩, ⟨areaIndex (1,5,8),true,(139477/1000000)⟩, ⟨areaIndex (4,5,7),false,(262283/500000)⟩,
   ⟨areaIndex (1,5,7),true,(349699/1000000)⟩, ⟨areaIndex (3,7,8),true,(62859/500000)⟩, ⟨areaIndex (4,7,8),true,(20209/200000)⟩,
   ⟨areaIndex (0,7,8),true,(1337/10000)⟩, ⟨areaIndex (4,7,9),true,(7977/62500)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(153899/1000000)⟩, ⟨areaIndex (2,7,8),true,(10379/100000)⟩, ⟨areaIndex (0,8,9),false,(155709/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 294, 5, 297, 24, 37, 32],⟨areaIndex (0,2,8),true,(194561/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 292],⟨areaIndex (0,4,9),true,(140179/200000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 296],⟨areaIndex (2,3,5),true,(17591/25000)⟩⟩, .regular ⟨.polynomial 53,[2, 332, 31],⟨areaIndex (0,2,4),true,(51341/125000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 330, 295],⟨areaIndex (0,8,9),true,(3197/10000)⟩⟩, .regular ⟨.polynomial 34,[13, 326, 317],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[325, 7, 303],⟨areaIndex (1,4,5),true,(325477/1000000)⟩⟩, .regular ⟨.polynomial 36,[36, 323, 14],⟨areaIndex (1,4,9),true,(106491/250000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 324, 301],⟨areaIndex (1,5,9),true,(535699/1000000)⟩⟩, .regular ⟨.polynomial 54,[37, 9, 306],⟨areaIndex (2,4,5),true,(34107/100000)⟩⟩,
   .regular ⟨.polynomial 38,[320, 317, 17],⟨areaIndex (2,4,9),true,(9801/31250)⟩⟩, .regular ⟨.polynomial 39,[312, 15, 305],⟨areaIndex (3,5,7),true,(155859/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(155859/500000)⟩, ⟨areaIndex (2,4,9),true,(9801/31250)⟩, ⟨areaIndex (2,4,5),true,(34107/100000)⟩,
   ⟨areaIndex (1,5,9),true,(535699/1000000)⟩, ⟨areaIndex (1,4,9),true,(106491/250000)⟩, ⟨areaIndex (1,4,5),true,(325477/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(3197/10000)⟩, ⟨areaIndex (0,2,4),true,(51341/125000)⟩,
   ⟨areaIndex (2,3,5),true,(17591/25000)⟩, ⟨areaIndex (0,4,9),true,(140179/200000)⟩, ⟨areaIndex (0,2,8),true,(194561/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[309, 17, 306],⟨areaIndex (4,5,7),true,(57409/200000)⟩⟩, .regular ⟨.polynomial 42,[310, 22, 305],⟨areaIndex (4,5,9),true,(339899/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[352, 12, 39, 50, 302],⟨areaIndex (0,1,9),true,(30979/250000)⟩⟩, .regular ⟨.polynomial 5,[344, 7, 13, 334, 304],⟨areaIndex (4,8,9),true,(153907/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[351, 13, 347, 30, 300],⟨areaIndex (0,2,5),true,(75861/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 6, 15, 340, 298],⟨areaIndex (0,2,9),true,(11999/100000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 309, 344, 2, 29],⟨areaIndex (4,7,9),true,(31909/250000)⟩⟩, .regular ⟨.polynomial 10,[312, 15, 345, 9, 42, 329, 297],⟨areaIndex (0,5,7),true,(164503/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[321, 9, 312, 41, 39, 48, 32],⟨areaIndex (3,8,9),true,(74969/500000)⟩⟩, .regular ⟨.polynomial 45,[46, 328, 19, 29, 6, 331, 302],⟨areaIndex (0,2,7),true,(73641/500000)⟩⟩,
   .regular ⟨.polynomial 55,[328, 30, 15, 334, 344, 332, 39],⟨areaIndex (2,5,7),true,(76327/500000)⟩⟩, .regular ⟨.polynomial 12,[48, 322, 21, 344, 8, 49, 304],⟨areaIndex (0,3,7),true,(33499/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(33499/250000)⟩, ⟨areaIndex (2,5,7),true,(76327/500000)⟩, ⟨areaIndex (0,2,7),true,(73641/500000)⟩,
   ⟨areaIndex (3,8,9),true,(74969/500000)⟩, ⟨areaIndex (0,5,7),true,(164503/1000000)⟩, ⟨areaIndex (4,7,9),true,(31909/250000)⟩,
   ⟨areaIndex (0,2,9),true,(11999/100000)⟩, ⟨areaIndex (0,2,5),true,(75861/500000)⟩, ⟨areaIndex (4,8,9),true,(153907/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(30979/250000)⟩, ⟨areaIndex (4,5,9),true,(339899/1000000)⟩, ⟨areaIndex (4,5,7),true,(57409/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 13,[18, 11, 346, 334, 38, 50, 269],⟨areaIndex (1,4,7),true,(51391/250000)⟩⟩, .regular ⟨.polynomial 46,[19, 322, 22, 344, 39, 329, 309],⟨areaIndex (2,4,8),true,(123177/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[51, 318, 345, 49, 355, 17, 41],⟨areaIndex (0,1,8),true,(175199/1000000)⟩⟩, .regular ⟨.polynomial 14,[48, 320, 337, 46, 339, 13, 43],⟨areaIndex (3,4,7),true,(141211/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 357, 347],⟨areaIndex (0,1,4),true,(361199/1000000)⟩⟩, .regular ⟨.polynomial 49,[28, 358, 3],⟨areaIndex (0,2,4),true,(205369/500000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 356, 323],⟨areaIndex (0,5,9),true,(350503/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 347, 12],⟨areaIndex (1,4,9),true,(2131/5000)⟩⟩,
   .regular ⟨.polynomial 21,[344, 342, 4],⟨areaIndex (2,3,4),true,(327211/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 340, 326],⟨areaIndex (2,5,9),true,(169327/500000)⟩⟩,
   .regular ⟨.polynomial 57,[335, 13, 326],⟨areaIndex (3,5,9),true,(167969/500000)⟩⟩, .regular ⟨.polynomial 24,[332, 19, 327],⟨areaIndex (4,5,9),true,(339907/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(339907/1000000)⟩, ⟨areaIndex (3,5,9),true,(167969/500000)⟩, ⟨areaIndex (2,5,9),true,(169327/500000)⟩,
   ⟨areaIndex (2,3,4),true,(327211/1000000)⟩, ⟨areaIndex (1,4,9),true,(2131/5000)⟩, ⟨areaIndex (0,5,9),true,(350503/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(205369/500000)⟩, ⟨areaIndex (0,1,4),true,(361199/1000000)⟩, ⟨areaIndex (3,4,7),true,(141211/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(175199/1000000)⟩, ⟨areaIndex (2,4,8),true,(123177/1000000)⟩, ⟨areaIndex (1,4,7),true,(51391/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 51,[7],⟨areaIndex (1,3,4),false,(638801/1000000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(660093/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(330673/500000)⟩⟩, .regular ⟨.polynomial 27,[33],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[37],⟨areaIndex (3,4,5),false,(7409/25000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,4,5),false,(672789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[331, 361, 371, 15, 27, 327],⟨areaIndex (0,8,9),false,(77849/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[332, 362, 372, 16, 21, 51, 353],⟨areaIndex (2,7,8),true,(103817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[333, 363, 373, 17, 42, 12],⟨areaIndex (4,8,9),true,(7697/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[331, 344, 371, 21, 383, 39, 368],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 337, 372, 52, 44, 1],⟨areaIndex (4,7,9),true,(2553/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[330, 346, 363, 368, 20, 377, 42],⟨areaIndex (0,7,8),true,(133809/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(133809/1000000)⟩, ⟨areaIndex (4,7,9),true,(2553/20000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩,
   ⟨areaIndex (4,8,9),true,(7697/50000)⟩, ⟨areaIndex (2,7,8),true,(103817/1000000)⟩, ⟨areaIndex (0,8,9),false,(77849/125000)⟩,
   ⟨areaIndex (2,4,5),false,(672789/1000000)⟩, ⟨areaIndex (3,4,5),false,(7409/25000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(330673/500000)⟩, ⟨areaIndex (2,5,9),false,(660093/1000000)⟩, ⟨areaIndex (1,3,4),false,(638801/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[331, 347, 364, 369, 367, 352, 3],⟨areaIndex (4,7,8),true,(2021/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[331, 346, 50, 368, 370, 21, 37],⟨areaIndex (3,7,8),true,(62889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[330, 22, 360, 362, 10, 372, 43],⟨areaIndex (1,5,7),true,(174851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[331, 23, 361, 363, 9, 10],⟨areaIndex (4,5,7),false,(52439/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[280, 346, 2, 353, 49, 29],⟨areaIndex (2,5,8),true,(124961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 347, 4, 350, 23, 36, 31],⟨areaIndex (0,2,8),true,(194861/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 345],⟨areaIndex (0,4,9),true,(7009/10000)⟩⟩, .regular ⟨.polynomial 30,[11, 349],⟨areaIndex (2,3,5),true,(703667/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 385, 30],⟨areaIndex (0,2,4),true,(205519/500000)⟩⟩, .regular ⟨.polynomial 33,[9, 383, 348],⟨areaIndex (0,8,9),true,(319809/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 379, 370],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 36,[34, 375, 12],⟨areaIndex (1,4,9),true,(213107/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(213107/500000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(319809/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(205519/500000)⟩, ⟨areaIndex (2,3,5),true,(703667/1000000)⟩, ⟨areaIndex (0,4,9),true,(7009/10000)⟩,
   ⟨areaIndex (0,2,8),true,(194861/1000000)⟩, ⟨areaIndex (2,5,8),true,(124961/1000000)⟩, ⟨areaIndex (4,5,7),false,(52439/100000)⟩,
   ⟨areaIndex (1,5,7),true,(174851/500000)⟩, ⟨areaIndex (3,7,8),true,(62889/500000)⟩, ⟨areaIndex (4,7,8),true,(2021/20000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 1,[9, 376, 353],⟨areaIndex (1,5,9),true,(267851/500000)⟩⟩, .regular ⟨.polynomial 54,[35, 8, 358],⟨areaIndex (2,4,5),true,(170569/500000)⟩⟩,
   .regular ⟨.polynomial 38,[372, 369, 15],⟨areaIndex (2,4,9),true,(6273/20000)⟩⟩, .regular ⟨.polynomial 39,[364, 13, 357],⟨areaIndex (3,5,7),true,(155889/500000)⟩⟩,
   .regular ⟨.polynomial 41,[361, 15, 358],⟨areaIndex (4,5,7),true,(5741/20000)⟩⟩, .regular ⟨.polynomial 42,[362, 20, 357],⟨areaIndex (4,5,9),true,(16997/50000)⟩⟩,
   .regular ⟨.polynomial 2,[404, 11, 37, 48, 354],⟨areaIndex (0,1,9),true,(31011/250000)⟩⟩, .regular ⟨.polynomial 5,[396, 7, 12, 386, 356],⟨areaIndex (4,8,9),true,(76971/500000)⟩⟩,
   .regular ⟨.polynomial 43,[403, 12, 399, 28, 352],⟨areaIndex (0,2,5),true,(6069/40000)⟩⟩, .regular ⟨.polynomial 8,[2, 6, 14, 392, 350],⟨areaIndex (0,2,9),true,(120039/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 361, 396, 2, 27],⟨areaIndex (4,7,9),true,(127651/1000000)⟩⟩, .regular ⟨.polynomial 10,[364, 14, 397, 9, 40, 381, 349],⟨areaIndex (0,5,7),true,(164609/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(164609/1000000)⟩, ⟨areaIndex (4,7,9),true,(127651/1000000)⟩, ⟨areaIndex (0,2,9),true,(120039/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(6069/40000)⟩, ⟨areaIndex (4,8,9),true,(76971/500000)⟩, ⟨areaIndex (0,1,9),true,(31011/250000)⟩,
   ⟨areaIndex (4,5,9),true,(16997/50000)⟩, ⟨areaIndex (4,5,7),true,(5741/20000)⟩, ⟨areaIndex (3,5,7),true,(155889/500000)⟩,
   ⟨areaIndex (2,4,9),true,(6273/20000)⟩, ⟨areaIndex (2,4,5),true,(170569/500000)⟩, ⟨areaIndex (1,5,9),true,(267851/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 56,[373, 9, 364, 39, 37, 46, 30],⟨areaIndex (3,8,9),true,(150091/1000000)⟩⟩, .regular ⟨.polynomial 45,[44, 380, 18, 27, 6, 383, 354],⟨areaIndex (0,2,7),true,(36839/250000)⟩⟩,
   .regular ⟨.polynomial 55,[380, 28, 67, 386, 396, 384, 37],⟨areaIndex (2,5,7),true,(30557/200000)⟩⟩, .regular ⟨.polynomial 13,[16, 10, 397, 385, 35, 47, 320],⟨areaIndex (1,4,7),true,(41129/200000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 373, 20, 395, 36, 380, 360],⟨areaIndex (2,4,8),true,(6159/50000)⟩⟩, .regular ⟨.polynomial 47,[48, 369, 396, 46, 406, 16, 38],⟨areaIndex (0,1,8),true,(43853/250000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 371, 388, 43, 390, 12, 40],⟨areaIndex (3,4,7),true,(35331/250000)⟩⟩, .regular ⟨.polynomial 15,[1, 408, 398],⟨areaIndex (0,1,4),true,(90353/250000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 409, 3],⟨areaIndex (0,2,4),true,(411041/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 407, 374],⟨areaIndex (0,5,9),true,(350609/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 398, 11],⟨areaIndex (1,4,9),true,(53287/125000)⟩⟩, .regular ⟨.polynomial 21,[395, 393, 4],⟨areaIndex (2,3,4),true,(81831/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(81831/250000)⟩, ⟨areaIndex (1,4,9),true,(53287/125000)⟩, ⟨areaIndex (0,5,9),true,(350609/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(411041/1000000)⟩, ⟨areaIndex (0,1,4),true,(90353/250000)⟩, ⟨areaIndex (3,4,7),true,(35331/250000)⟩,
   ⟨areaIndex (0,1,8),true,(43853/250000)⟩, ⟨areaIndex (2,4,8),true,(6159/50000)⟩, ⟨areaIndex (1,4,7),true,(41129/200000)⟩,
   ⟨areaIndex (2,5,7),true,(30557/200000)⟩, ⟨areaIndex (0,2,7),true,(36839/250000)⟩, ⟨areaIndex (3,8,9),true,(150091/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[9, 391, 377],⟨areaIndex (2,5,9),true,(67757/200000)⟩⟩, .regular ⟨.polynomial 57,[386, 12, 377],⟨areaIndex (3,5,9),true,(336091/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[383, 18, 378],⟨areaIndex (4,5,9),true,(169971/500000)⟩⟩, .regular ⟨.polynomial 51,[7],⟨areaIndex (1,3,4),false,(159647/250000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(330029/500000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(132243/200000)⟩⟩,
   .regular ⟨.polynomial 27,[31],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (3,4,5),false,(296333/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8],⟨areaIndex (2,4,5),false,(168169/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[382, 412, 422, 15, 26, 378],⟨areaIndex (0,8,9),false,(24911/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[383, 413, 423, 16, 20, 48, 404],⟨areaIndex (2,7,8),true,(103827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[384, 414, 424, 17, 40, 12],⟨areaIndex (4,8,9),true,(76977/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(76977/500000)⟩, ⟨areaIndex (2,7,8),true,(103827/1000000)⟩, ⟨areaIndex (0,8,9),false,(24911/40000)⟩,
   ⟨areaIndex (2,4,5),false,(168169/250000)⟩, ⟨areaIndex (3,4,5),false,(296333/1000000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩,
   ⟨areaIndex (4,5,9),false,(132243/200000)⟩, ⟨areaIndex (2,5,9),false,(330029/500000)⟩, ⟨areaIndex (1,3,4),false,(159647/250000)⟩,
   ⟨areaIndex (4,5,9),true,(169971/500000)⟩, ⟨areaIndex (3,5,9),true,(336091/1000000)⟩, ⟨areaIndex (2,5,9),true,(67757/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 387, 422, 48, 41, 0],⟨areaIndex (4,7,9),true,(15957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[380, 396, 413, 418, 19, 427, 39],⟨areaIndex (0,7,8),true,(33463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[381, 397, 414, 419, 417, 402, 2],⟨areaIndex (4,7,8),true,(25263/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[381, 396, 100, 418, 420, 20, 35],⟨areaIndex (3,7,8),true,(31451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[380, 21, 410, 412, 9, 422, 93],⟨areaIndex (1,5,7),true,(349703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[381, 22, 411, 413, 8, 9],⟨areaIndex (4,5,7),false,(104861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[330, 396, 2, 403, 46, 27],⟨areaIndex (2,5,8),true,(15623/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 397, 4, 400, 22, 34, 29],⟨areaIndex (0,2,8),true,(194969/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 395],⟨areaIndex (0,4,9),true,(350451/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 399],⟨areaIndex (2,3,5),true,(703677/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 435, 29],⟨areaIndex (0,2,4),true,(411149/1000000)⟩⟩, .regular ⟨.polynomial 33,[9, 433, 398],⟨areaIndex (0,8,9),true,(79963/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(79963/250000)⟩, ⟨areaIndex (0,2,4),true,(411149/1000000)⟩, ⟨areaIndex (2,3,5),true,(703677/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(350451/500000)⟩, ⟨areaIndex (0,2,8),true,(194969/1000000)⟩, ⟨areaIndex (2,5,8),true,(15623/125000)⟩,
   ⟨areaIndex (4,5,7),false,(104861/200000)⟩, ⟨areaIndex (1,5,7),true,(349703/1000000)⟩, ⟨areaIndex (3,7,8),true,(31451/250000)⟩,
   ⟨areaIndex (4,7,8),true,(25263/250000)⟩, ⟨areaIndex (0,7,8),true,(33463/250000)⟩, ⟨areaIndex (4,7,9),true,(15957/125000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 1,[7, 424, 401],⟨areaIndex (1,5,9),true,(535703/1000000)⟩⟩, .regular ⟨.polynomial 54,[32, 6, 406],⟨areaIndex (2,4,5),true,(85291/250000)⟩⟩,
   .regular ⟨.polynomial 38,[420, 417, 13],⟨areaIndex (2,4,9),true,(39207/125000)⟩⟩, .regular ⟨.polynomial 39,[412, 11, 405],⟨areaIndex (3,5,7),true,(77951/250000)⟩⟩,
   .regular ⟨.polynomial 41,[409, 13, 406],⟨areaIndex (4,5,7),true,(71763/250000)⟩⟩, .regular ⟨.polynomial 42,[410, 17, 405],⟨areaIndex (4,5,9),true,(169977/500000)⟩⟩,
   .regular ⟨.polynomial 2,[452, 9, 34, 44, 402],⟨areaIndex (0,1,9),true,(62047/500000)⟩⟩, .regular ⟨.polynomial 43,[450, 9, 446, 24, 399],⟨areaIndex (0,2,5),true,(151727/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 5, 11, 439, 397],⟨areaIndex (0,2,9),true,(60029/500000)⟩⟩, .regular ⟨.polynomial 9,[12, 408, 443, 21, 23],⟨areaIndex (4,7,9),true,(127657/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[411, 11, 444, 8, 36, 428, 396],⟨areaIndex (0,5,7),true,(32929/200000)⟩⟩, .regular ⟨.polynomial 56,[420, 8, 411, 35, 33, 42, 26],⟨areaIndex (3,8,9),true,(75081/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(75081/500000)⟩, ⟨areaIndex (0,5,7),true,(32929/200000)⟩, ⟨areaIndex (4,7,9),true,(127657/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(60029/500000)⟩, ⟨areaIndex (0,2,5),true,(151727/1000000)⟩, ⟨areaIndex (0,1,9),true,(62047/500000)⟩,
   ⟨areaIndex (4,5,9),true,(169977/500000)⟩, ⟨areaIndex (4,5,7),true,(71763/250000)⟩, ⟨areaIndex (3,5,7),true,(77951/250000)⟩,
   ⟨areaIndex (2,4,9),true,(39207/125000)⟩, ⟨areaIndex (2,4,5),true,(85291/250000)⟩, ⟨areaIndex (1,5,9),true,(535703/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[40, 427, 15, 74, 5, 430, 401],⟨areaIndex (0,2,7),true,(29477/200000)⟩⟩, .regular ⟨.polynomial 55,[427, 75, 114, 433, 443, 431, 33],⟨areaIndex (2,5,7),true,(38209/250000)⟩⟩,
   .regular ⟨.polynomial 13,[63, 9, 444, 432, 31, 43, 367],⟨areaIndex (1,4,7),true,(51421/250000)⟩⟩, .regular ⟨.polynomial 46,[64, 420, 17, 442, 32, 427, 407],⟨areaIndex (2,4,8),true,(123181/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[44, 416, 443, 42, 453, 15, 34],⟨areaIndex (0,1,8),true,(43873/250000)⟩⟩, .regular ⟨.polynomial 14,[41, 418, 435, 39, 437, 11, 36],⟨areaIndex (3,4,7),true,(141371/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 455, 445],⟨areaIndex (0,1,4),true,(90373/250000)⟩⟩, .regular ⟨.polynomial 49,[23, 456, 3],⟨areaIndex (0,2,4),true,(8223/20000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 454, 421],⟨areaIndex (0,5,9),true,(70129/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 445, 11],⟨areaIndex (1,4,9),true,(426341/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[442, 440, 4],⟨areaIndex (2,3,4),true,(327371/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 438, 424],⟨areaIndex (2,5,9),true,(84709/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(84709/250000)⟩, ⟨areaIndex (2,3,4),true,(327371/1000000)⟩, ⟨areaIndex (1,4,9),true,(426341/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(70129/200000)⟩, ⟨areaIndex (0,2,4),true,(8223/20000)⟩, ⟨areaIndex (0,1,4),true,(90373/250000)⟩,
   ⟨areaIndex (3,4,7),true,(141371/1000000)⟩, ⟨areaIndex (0,1,8),true,(43873/250000)⟩, ⟨areaIndex (2,4,8),true,(123181/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(51421/250000)⟩, ⟨areaIndex (2,5,7),true,(38209/250000)⟩, ⟨areaIndex (0,2,7),true,(29477/200000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 57,[433, 12, 424],⟨areaIndex (3,5,9),true,(168081/500000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (1,3,4),false,(159627/250000)⟩⟩,
   .regular ⟨.polynomial 26,[20],⟨areaIndex (2,5,9),false,(330023/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(165291/250000)⟩⟩,
   .regular ⟨.polynomial 28,[30],⟨areaIndex (3,4,5),false,(296323/1000000)⟩⟩, .regular ⟨.polynomial 52,[6],⟨areaIndex (2,4,5),false,(672629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[427, 457, 467, 13, 23, 423],⟨areaIndex (0,8,9),false,(38923/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[428, 458, 468, 14, 18, 93, 449],⟨areaIndex (2,7,8),true,(103831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[429, 459, 469, 15, 35, 10],⟨areaIndex (4,8,9),true,(3849/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 432, 467, 43, 36, 0],⟨areaIndex (4,7,9),true,(127659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[425, 441, 458, 463, 17, 472, 34],⟨areaIndex (0,7,8),true,(33467/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[426, 442, 459, 464, 462, 447, 2],⟨areaIndex (4,7,8),true,(101053/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101053/1000000)⟩, ⟨areaIndex (0,7,8),true,(33467/250000)⟩, ⟨areaIndex (4,7,9),true,(127659/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(3849/25000)⟩, ⟨areaIndex (2,7,8),true,(103831/1000000)⟩, ⟨areaIndex (0,8,9),false,(38923/62500)⟩,
   ⟨areaIndex (2,4,5),false,(672629/1000000)⟩, ⟨areaIndex (3,4,5),false,(296323/1000000)⟩, ⟨areaIndex (4,5,9),false,(165291/250000)⟩,
   ⟨areaIndex (2,5,9),false,(330023/500000)⟩, ⟨areaIndex (1,3,4),false,(159627/250000)⟩, ⟨areaIndex (3,5,9),true,(168081/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[426, 441, 145, 463, 465, 18, 32],⟨areaIndex (3,7,8),true,(25163/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[425, 19, 455, 457, 7, 8],⟨areaIndex (4,5,7),false,(52427/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[374, 440, 1, 447, 40, 24],⟨areaIndex (2,5,8),true,(124993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 441, 3, 444, 19, 31, 26],⟨areaIndex (0,2,8),true,(195011/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 439],⟨areaIndex (0,4,9),true,(700903/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 443],⟨areaIndex (2,3,5),true,(703681/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 479, 26],⟨areaIndex (0,2,4),true,(51399/125000)⟩⟩, .regular ⟨.polynomial 33,[8, 477, 442],⟨areaIndex (0,8,9),true,(79967/250000)⟩⟩,
   .regular ⟨.polynomial 54,[28, 5, 449],⟨areaIndex (2,4,5),true,(170587/500000)⟩⟩, .regular ⟨.polynomial 38,[463, 460, 11],⟨areaIndex (2,4,9),true,(313659/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[455, 9, 448],⟨areaIndex (3,5,7),true,(62363/200000)⟩⟩, .regular ⟨.polynomial 41,[452, 11, 449],⟨areaIndex (4,5,7),true,(287053/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(287053/1000000)⟩, ⟨areaIndex (3,5,7),true,(62363/200000)⟩, ⟨areaIndex (2,4,9),true,(313659/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(170587/500000)⟩, ⟨areaIndex (0,8,9),true,(79967/250000)⟩, ⟨areaIndex (0,2,4),true,(51399/125000)⟩,
   ⟨areaIndex (2,3,5),true,(703681/1000000)⟩, ⟨areaIndex (0,4,9),true,(700903/1000000)⟩, ⟨areaIndex (0,2,8),true,(195011/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(124993/1000000)⟩, ⟨areaIndex (4,5,7),false,(52427/100000)⟩, ⟨areaIndex (3,7,8),true,(25163/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 42,[453, 15, 448],⟨areaIndex (4,5,9),true,(8499/25000)⟩⟩, .regular ⟨.polynomial 2,[495, 8, 30, 40, 445],⟨areaIndex (0,1,9),true,(124113/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 4, 9, 481, 439],⟨areaIndex (0,2,9),true,(60033/500000)⟩⟩, .regular ⟨.polynomial 10,[452, 8, 485, 6, 30, 469, 437],⟨areaIndex (0,5,7),true,(82329/500000)⟩⟩,
   .regular ⟨.polynomial 56,[461, 6, 452, 29, 27, 36, 22],⟨areaIndex (3,8,9),true,(150193/1000000)⟩⟩, .regular ⟨.polynomial 45,[34, 468, 12, 115, 3, 471, 442],⟨areaIndex (0,2,7),true,(29479/200000)⟩⟩,
   .regular ⟨.polynomial 55,[468, 116, 155, 474, 484, 472, 28],⟨areaIndex (2,5,7),true,(30571/200000)⟩⟩, .regular ⟨.polynomial 13,[104, 7, 485, 473, 72, 37, 408],⟨areaIndex (1,4,7),true,(2057/10000)⟩⟩,
   .regular ⟨.polynomial 46,[105, 461, 14, 483, 73, 468, 448],⟨areaIndex (2,4,8),true,(61591/500000)⟩⟩, .regular ⟨.polynomial 47,[38, 457, 484, 36, 494, 56, 29],⟨areaIndex (0,1,8),true,(87761/500000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 459, 476, 33, 478, 9, 31],⟨areaIndex (3,4,7),true,(141391/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 496, 486],⟨areaIndex (0,1,4),true,(180761/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(180761/500000)⟩, ⟨areaIndex (3,4,7),true,(141391/1000000)⟩, ⟨areaIndex (0,1,8),true,(87761/500000)⟩,
   ⟨areaIndex (2,4,8),true,(61591/500000)⟩, ⟨areaIndex (1,4,7),true,(2057/10000)⟩, ⟨areaIndex (2,5,7),true,(30571/200000)⟩,
   ⟨areaIndex (0,2,7),true,(29479/200000)⟩, ⟨areaIndex (3,8,9),true,(150193/1000000)⟩, ⟨areaIndex (0,5,7),true,(82329/500000)⟩,
   ⟨areaIndex (0,2,9),true,(60033/500000)⟩, ⟨areaIndex (0,1,9),true,(124113/1000000)⟩, ⟨areaIndex (4,5,9),true,(8499/25000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 49,[20, 497, 3],⟨areaIndex (0,2,4),true,(411193/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 495, 462],⟨areaIndex (0,5,9),true,(175329/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 486, 28],⟨areaIndex (1,4,9),true,(426359/1000000)⟩⟩, .regular ⟨.polynomial 21,[483, 481, 4],⟨areaIndex (2,3,4),true,(327391/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 479, 465],⟨areaIndex (2,5,9),true,(67771/200000)⟩⟩, .regular ⟨.polynomial 57,[474, 12, 465],⟨areaIndex (3,5,9),true,(336193/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17],⟨areaIndex (2,5,9),false,(16501/25000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(132229/200000)⟩⟩,
   .regular ⟨.polynomial 28,[26],⟨areaIndex (3,4,5),false,(296319/1000000)⟩⟩, .regular ⟨.polynomial 52,[5],⟨areaIndex (2,4,5),false,(672609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[467, 497, 507, 12, 16, 132, 488],⟨areaIndex (2,7,8),true,(12979/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[468, 498, 508, 13, 30, 8],⟨areaIndex (4,8,9),true,(153963/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(153963/1000000)⟩, ⟨areaIndex (2,7,8),true,(12979/125000)⟩, ⟨areaIndex (2,4,5),false,(672609/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(296319/1000000)⟩, ⟨areaIndex (4,5,9),false,(132229/200000)⟩, ⟨areaIndex (2,5,9),false,(16501/25000)⟩,
   ⟨areaIndex (3,5,9),true,(336193/1000000)⟩, ⟨areaIndex (2,5,9),true,(67771/200000)⟩, ⟨areaIndex (2,3,4),true,(327391/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(426359/1000000)⟩, ⟨areaIndex (0,5,9),true,(175329/500000)⟩, ⟨areaIndex (0,2,4),true,(411193/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[463, 479, 496, 501, 14, 510, 28],⟨areaIndex (0,7,8),true,(66937/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[464, 480, 497, 502, 500, 485, 1],⟨areaIndex (4,7,8),true,(50527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[464, 479, 183, 501, 503, 15, 27],⟨areaIndex (3,7,8),true,(6291/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[463, 16, 493, 495, 5, 6],⟨areaIndex (4,5,7),false,(104851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[412, 478, 1, 485, 34, 21],⟨areaIndex (2,5,8),true,(124997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 479, 3, 482, 16, 69, 23],⟨areaIndex (0,2,8),true,(97513/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 477],⟨areaIndex (0,4,9),true,(87613/125000)⟩⟩, .regular ⟨.polynomial 30,[8, 481],⟨areaIndex (2,3,5),true,(351841/500000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 517, 23],⟨areaIndex (0,2,4),true,(51401/125000)⟩⟩, .regular ⟨.polynomial 33,[8, 515, 480],⟨areaIndex (0,8,9),true,(159937/500000)⟩⟩,
   .regular ⟨.polynomial 54,[25, 5, 487],⟨areaIndex (2,4,5),true,(341179/1000000)⟩⟩, .regular ⟨.polynomial 39,[492, 8, 485],⟨areaIndex (3,5,7),true,(15591/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(15591/50000)⟩, ⟨areaIndex (2,4,5),true,(341179/1000000)⟩, ⟨areaIndex (0,8,9),true,(159937/500000)⟩,
   ⟨areaIndex (0,2,4),true,(51401/125000)⟩, ⟨areaIndex (2,3,5),true,(351841/500000)⟩, ⟨areaIndex (0,4,9),true,(87613/125000)⟩,
   ⟨areaIndex (0,2,8),true,(97513/500000)⟩, ⟨areaIndex (2,5,8),true,(124997/1000000)⟩, ⟨areaIndex (4,5,7),false,(104851/200000)⟩,
   ⟨areaIndex (3,7,8),true,(6291/50000)⟩, ⟨areaIndex (4,7,8),true,(50527/500000)⟩, ⟨areaIndex (0,7,8),true,(66937/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 42,[489, 12, 484],⟨areaIndex (4,5,9),true,(339963/1000000)⟩⟩, .regular ⟨.polynomial 2,[531, 6, 25, 34, 481],⟨areaIndex (0,1,9),true,(3103/25000)⟩⟩,
   .regular ⟨.polynomial 10,[487, 5, 520, 3, 24, 504, 472],⟨areaIndex (0,5,7),true,(164663/1000000)⟩⟩, .regular ⟨.polynomial 12,[27, 494, 8, 516, 1, 28, 476],⟨areaIndex (0,3,7),true,(134183/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 488, 515, 26, 525, 87, 20],⟨areaIndex (0,1,8),true,(175533/1000000)⟩⟩, .regular ⟨.polynomial 14,[25, 490, 507, 23, 509, 4, 22],⟨areaIndex (3,4,7),true,(707/5000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 527, 517],⟨areaIndex (0,1,4),true,(361533/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 525, 498],⟨areaIndex (0,3,9),true,(320183/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 526, 493],⟨areaIndex (0,5,9),true,(350663/1000000)⟩⟩, .regular ⟨.polynomial 21,[513, 511, 3],⟨areaIndex (2,3,4),true,(1637/5000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (1,3,4),false,(638467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[485, 500, 204, 522, 144, 1, 15],⟨areaIndex (2,3,8),true,(22057/62500)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(22057/62500)⟩, ⟨areaIndex (1,3,4),false,(638467/1000000)⟩, ⟨areaIndex (2,3,4),true,(1637/5000)⟩,
   ⟨areaIndex (0,5,9),true,(350663/1000000)⟩, ⟨areaIndex (0,3,9),true,(320183/1000000)⟩, ⟨areaIndex (0,1,4),true,(361533/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(707/5000)⟩, ⟨areaIndex (0,1,8),true,(175533/1000000)⟩, ⟨areaIndex (0,3,7),true,(134183/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(164663/1000000)⟩, ⟨areaIndex (0,1,9),true,(3103/25000)⟩, ⟨areaIndex (4,5,9),true,(339963/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(320183/1000000)⟩, ⟨areaIndex (0,4,9),true,(87613/125000)⟩, ⟨areaIndex (0,5,9),true,(350663/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(159937/500000)⟩, ⟨areaIndex (1,3,4),false,(638467/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(1637/5000)⟩, ⟨areaIndex (2,3,8),true,(22057/62500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(15591/50000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppmStage1
