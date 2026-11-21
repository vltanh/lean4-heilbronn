module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(682417/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((460309/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((17589/62500),(907/1000)), ((121541/1000000),(344671/500000)), ((21133/200000),(758581/1000000)), ((201059/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(19723292181/25000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19723292181/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 2 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,1,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,5,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(0,4,9),(2,4,9)]), ((20164/15625),[(0,4,9)]), ((20164/15625),[(0,2,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 0)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,1,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,5,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,4,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 3 5 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 7 0 1 4 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 7 1 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 5 9 0 1 4 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 5 9 0 2 4 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 5 9 2 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 9 2 3 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,3,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,3,4,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (3,5,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (3,5,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms64 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (0,2,4) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 1 7 2 3 5 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 5 9 0 4 7 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,4,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 7 0 1 2 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 4 0 5 7 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,7,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 62, 57],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 62, 17],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 63, 58],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 2,[75, 63, 73, 70, 13],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 3,[65, 49, 64, 50, 15],⟨areaIndex (4,8,9),true,(57349/500000)⟩⟩, .regular ⟨.polynomial 4,[54, 18, 49, 28, 5],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[45, 19, 37, 29, 6],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 6,[69, 21, 64, 26, 6],⟨areaIndex (0,5,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 7,[69, 49, 64, 54, 5],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 41, 69, 59, 12],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 9,[70, 22, 67, 5, 8],⟨areaIndex (4,7,9),true,(27087/250000)⟩⟩, .regular ⟨.polynomial 10,[46, 59, 30, 66, 45, 60, 17],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(130197/1000000)⟩, ⟨areaIndex (4,7,9),true,(27087/250000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (0,5,7),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(111151/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (4,8,9),true,(57349/500000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[66, 36, 46, 61, 64, 40, 14],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩, .regular ⟨.polynomial 12,[4, 74, 59],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 71, 3],⟨areaIndex (0,4,7),false,(678789/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 72, 29],⟨areaIndex (0,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 3, 43],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩, .regular ⟨.polynomial 16,[63, 11, 35],⟨areaIndex (1,4,5),true,(297151/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 60, 7],⟨areaIndex (1,4,9),true,(152019/500000)⟩⟩, .regular ⟨.polynomial 18,[52, 12, 37],⟨areaIndex (2,4,5),true,(297151/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 50, 9],⟨areaIndex (2,4,9),true,(73587/250000)⟩⟩, .regular ⟨.polynomial 20,[9, 51, 35],⟨areaIndex (2,5,9),true,(316197/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[40, 17, 35],⟨areaIndex (4,5,9),true,(150349/500000)⟩⟩, .regular ⟨.polynomial 22,[89],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(150349/500000)⟩, ⟨areaIndex (2,5,9),true,(316197/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(73587/250000)⟩, ⟨areaIndex (2,4,5),true,(297151/1000000)⟩, ⟨areaIndex (1,4,9),true,(152019/500000)⟩,
   ⟨areaIndex (1,4,5),true,(297151/1000000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (0,5,9),true,(144063/500000)⟩,
   ⟨areaIndex (0,4,7),false,(678789/1000000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[95],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩,
   .regular ⟨.polynomial 23,[12],⟨areaIndex (1,3,4),false,(355937/500000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(702849/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(176413/250000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,5,9),false,(349651/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(683803/1000000)⟩⟩, .regular ⟨.polynomial 26,[59],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 27 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [18, 17] ⟨areaIndex (0,1,7),true,(48473/500000)⟩, .regular ⟨.polynomial 28,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[73],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[15],⟨areaIndex (2,3,4),false,(702849/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(702849/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,1,7),true,(48473/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(683803/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(349651/500000)⟩, ⟨areaIndex (2,4,5),false,(176413/250000)⟩, ⟨areaIndex (2,4,9),false,(702849/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(355937/500000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[12, 84, 101, 3, 10, 11],⟨areaIndex (0,4,7),false,(626751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[11, 83, 98, 28, 33, 44],⟨areaIndex (0,8,9),false,(636571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[12, 84, 99, 29, 14, 11],⟨areaIndex (1,3,8),false,(625423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[13, 85, 100, 30, 99, 20],⟨areaIndex (4,8,9),true,(16311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 57, 98, 101, 103, 65, 60],⟨areaIndex (3,8,9),true,(120599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 53, 98, 99, 107, 67, 66],⟨areaIndex (3,4,7),true,(120173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 54, 99, 100, 102, 2],⟨areaIndex (4,7,9),true,(120453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 64, 86, 91, 93, 79, 72],⟨areaIndex (2,7,9),true,(60329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[48, 62, 38, 90, 96, 78, 32],⟨areaIndex (2,7,8),true,(24231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 3, 79, 83, 117, 116, 31],⟨areaIndex (0,1,7),true,(14343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 4, 80, 84, 99, 95, 28],⟨areaIndex (1,5,7),true,(12471/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 5, 81, 85, 98, 94, 93],⟨areaIndex (1,7,8),true,(117611/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(117611/1000000)⟩, ⟨areaIndex (1,5,7),true,(12471/62500)⟩, ⟨areaIndex (0,1,7),true,(14343/100000)⟩,
   ⟨areaIndex (2,7,8),true,(24231/250000)⟩, ⟨areaIndex (2,7,9),true,(60329/500000)⟩, ⟨areaIndex (4,7,9),true,(120453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120173/1000000)⟩, ⟨areaIndex (3,8,9),true,(120599/1000000)⟩, ⟨areaIndex (4,8,9),true,(16311/125000)⟩,
   ⟨areaIndex (1,3,8),false,(625423/1000000)⟩, ⟨areaIndex (0,8,9),false,(636571/1000000)⟩, ⟨areaIndex (0,4,7),false,(626751/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 6, 82, 86, 87, 28],⟨areaIndex (2,5,7),true,(131147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 7, 83, 87, 20, 14],⟨areaIndex (4,5,7),false,(2797/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[16, 73, 43, 87, 51, 20],⟨areaIndex (2,8,9),false,(602479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 63, 7, 6, 119, 110, 35],⟨areaIndex (0,5,7),true,(12439/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 64, 8, 7, 92, 78, 77],⟨areaIndex (3,4,7),true,(121711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[21, 66, 12, 76, 92, 31],⟨areaIndex (2,5,8),true,(59677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 69, 71, 72, 40, 123, 8],⟨areaIndex (0,1,8),true,(133823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 70, 72, 73, 80, 77, 75],⟨areaIndex (3,8,9),true,(61961/500000)⟩⟩,
   .support 30 ⟨areaIndex (0,4,9), areaIndex (2,4,9), areaIndex (0,2,4), (20164/15625)⟩ [116, 28] ⟨areaIndex (0,2,4),true,(316023/1000000)⟩, .regular ⟨.polynomial 31,[9, 72],⟨areaIndex (1,3,5),true,(717461/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 73],⟨areaIndex (2,3,5),true,(348387/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 124, 107],⟨areaIndex (0,1,3),true,(32943/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(32943/100000)⟩, ⟨areaIndex (2,3,5),true,(348387/500000)⟩, ⟨areaIndex (1,3,5),true,(717461/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(316023/1000000)⟩, ⟨areaIndex (3,8,9),true,(61961/500000)⟩, ⟨areaIndex (0,1,8),true,(133823/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(59677/500000)⟩, ⟨areaIndex (3,4,7),true,(121711/1000000)⟩, ⟨areaIndex (0,5,7),true,(12439/100000)⟩,
   ⟨areaIndex (2,8,9),false,(602479/1000000)⟩, ⟨areaIndex (4,5,7),false,(2797/5000)⟩, ⟨areaIndex (2,5,7),true,(131147/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[5, 121, 106],⟨areaIndex (0,1,4),true,(319823/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 118, 75],⟨areaIndex (0,5,9),true,(31039/100000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 104, 19],⟨areaIndex (1,4,9),true,(316143/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 105, 77],⟨areaIndex (1,5,9),true,(6024/15625)⟩⟩,
   .regular ⟨.polynomial 38,[102, 98, 11],⟨areaIndex (2,3,4),true,(307711/1000000)⟩⟩, .regular ⟨.polynomial 39,[103, 20, 86],⟨areaIndex (2,3,8),true,(70731/250000)⟩⟩,
   .regular ⟨.polynomial 40,[99, 12, 84],⟨areaIndex (2,4,5),true,(152677/500000)⟩⟩, .regular ⟨.polynomial 41,[101, 23, 24],⟨areaIndex (2,4,9),true,(334111/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 24, 82],⟨areaIndex (2,5,9),true,(68961/200000)⟩⟩, .regular ⟨.polynomial 43,[24, 25, 81],⟨areaIndex (2,8,9),true,(155291/500000)⟩⟩,
   .regular ⟨.polynomial 44,[93, 14, 83],⟨areaIndex (3,5,9),true,(154961/500000)⟩⟩, .regular ⟨.polynomial 45,[89, 31, 84],⟨areaIndex (4,5,9),true,(39561/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(39561/125000)⟩, ⟨areaIndex (3,5,9),true,(154961/500000)⟩, ⟨areaIndex (2,8,9),true,(155291/500000)⟩,
   ⟨areaIndex (2,5,9),true,(68961/200000)⟩, ⟨areaIndex (2,4,9),true,(334111/1000000)⟩, ⟨areaIndex (2,4,5),true,(152677/500000)⟩,
   ⟨areaIndex (2,3,8),true,(70731/250000)⟩, ⟨areaIndex (2,3,4),true,(307711/1000000)⟩, ⟨areaIndex (1,5,9),true,(6024/15625)⟩,
   ⟨areaIndex (1,4,9),true,(316143/1000000)⟩, ⟨areaIndex (0,5,9),true,(31039/100000)⟩, ⟨areaIndex (0,1,4),true,(319823/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[144, 132, 11, 62, 82],⟨areaIndex (0,1,9),true,(111011/1000000)⟩⟩, .regular ⟨.polynomial 46,[145, 15, 142, 128, 49],⟨areaIndex (1,2,5),true,(104539/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 110, 124, 15, 44],⟨areaIndex (1,2,3),true,(53283/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 99, 123, 16, 80],⟨areaIndex (2,3,7),true,(9547/100000)⟩⟩,
   .regular ⟨.polynomial 3,[137, 13, 136, 122, 50],⟨areaIndex (4,8,9),true,(13207/100000)⟩⟩, .regular ⟨.polynomial 4,[19, 90, 13, 100, 45],⟨areaIndex (1,5,8),true,(65159/500000)⟩⟩,
   .regular ⟨.polynomial 5,[19, 91, 9, 101, 46],⟨areaIndex (2,5,8),true,(61531/500000)⟩⟩, .regular ⟨.polynomial 9,[139, 91, 136, 2, 41],⟨areaIndex (4,7,9),true,(30171/250000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 128, 99, 5, 114, 22, 53],⟨areaIndex (2,5,7),true,(175387/1000000)⟩⟩, .regular ⟨.polynomial 49,[104, 13, 94, 16, 10, 114, 52],⟨areaIndex (3,8,9),true,(125433/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 38, 142, 134, 9, 116, 85],⟨areaIndex (0,2,7),true,(7929/62500)⟩⟩, .regular ⟨.polynomial 51,[8, 102, 25, 117, 9, 30, 49],⟨areaIndex (1,4,7),true,(60187/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(60187/500000)⟩, ⟨areaIndex (0,2,7),true,(7929/62500)⟩, ⟨areaIndex (3,8,9),true,(125433/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(175387/1000000)⟩, ⟨areaIndex (4,7,9),true,(30171/250000)⟩, ⟨areaIndex (2,5,8),true,(61531/500000)⟩,
   ⟨areaIndex (1,5,8),true,(65159/500000)⟩, ⟨areaIndex (4,8,9),true,(13207/100000)⟩, ⟨areaIndex (2,3,7),true,(9547/100000)⟩,
   ⟨areaIndex (1,2,3),true,(53283/500000)⟩, ⟨areaIndex (1,2,5),true,(104539/1000000)⟩, ⟨areaIndex (0,1,9),true,(111011/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[23, 97, 130, 22, 145, 20, 53],⟨areaIndex (0,1,8),true,(69073/500000)⟩⟩, .regular ⟨.polynomial 53,[28, 98, 118, 23, 146, 16, 54],⟨areaIndex (0,2,8),true,(132089/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 100, 120, 15, 10, 14, 56],⟨areaIndex (3,4,7),true,(62673/500000)⟩⟩, .regular ⟨.polynomial 55,[11, 100, 42, 16, 21, 101, 57],⟨areaIndex (3,7,8),true,(46639/500000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 149, 134],⟨areaIndex (0,1,4),true,(162073/500000)⟩⟩, .regular ⟨.polynomial 56,[3, 150, 122],⟨areaIndex (0,2,4),true,(318089/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[138, 6, 3],⟨areaIndex (1,3,4),true,(2117/6250)⟩⟩, .regular ⟨.polynomial 57,[139, 43, 3],⟨areaIndex (1,3,8),true,(303889/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[138, 14, 110],⟨areaIndex (1,4,5),true,(158159/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 135, 13],⟨areaIndex (1,4,9),true,(167029/500000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 128, 7],⟨areaIndex (2,3,4),true,(39227/125000)⟩⟩, .regular ⟨.polynomial 59,[19, 50, 7],⟨areaIndex (2,3,8),true,(35709/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(35709/125000)⟩, ⟨areaIndex (2,3,4),true,(39227/125000)⟩, ⟨areaIndex (1,4,9),true,(167029/500000)⟩,
   ⟨areaIndex (1,4,5),true,(158159/500000)⟩, ⟨areaIndex (1,3,8),true,(303889/1000000)⟩, ⟨areaIndex (1,3,4),true,(2117/6250)⟩,
   ⟨areaIndex (0,2,4),true,(318089/1000000)⟩, ⟨areaIndex (0,1,4),true,(162073/500000)⟩, ⟨areaIndex (3,7,8),true,(46639/500000)⟩,
   ⟨areaIndex (3,4,7),true,(62673/500000)⟩, ⟨areaIndex (0,2,8),true,(132089/1000000)⟩, ⟨areaIndex (0,1,8),true,(69073/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[129, 17, 114],⟨areaIndex (2,4,5),true,(154531/500000)⟩⟩, .regular ⟨.polynomial 19,[131, 53, 17],⟨areaIndex (2,4,9),true,(167171/500000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 54, 112],⟨areaIndex (2,5,9),true,(77809/200000)⟩⟩, .regular ⟨.polynomial 60,[122, 11, 114],⟨areaIndex (3,5,7),true,(139639/500000)⟩⟩,
   .regular ⟨.polynomial 61,[123, 18, 113],⟨areaIndex (3,5,9),true,(311433/1000000)⟩⟩, .regular ⟨.polynomial 21,[119, 24, 114],⟨areaIndex (4,5,9),true,(31807/100000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (0,1,4),false,(4133/6250)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (1,3,4),false,(337927/500000)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(332829/500000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(68193/100000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (4,5,9),false,(122191/200000)⟩⟩, .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [45, 1] ⟨areaIndex (0,2,5),true,(25871/250000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(25871/250000)⟩, ⟨areaIndex (4,5,9),false,(122191/200000)⟩, ⟨areaIndex (2,5,9),false,(68193/100000)⟩,
   ⟨areaIndex (2,4,5),false,(332829/500000)⟩, ⟨areaIndex (1,3,4),false,(337927/500000)⟩, ⟨areaIndex (0,1,4),false,(4133/6250)⟩,
   ⟨areaIndex (4,5,9),true,(31807/100000)⟩, ⟨areaIndex (3,5,9),true,(311433/1000000)⟩, ⟨areaIndex (3,5,7),true,(139639/500000)⟩,
   ⟨areaIndex (2,5,9),true,(77809/200000)⟩, ⟨areaIndex (2,4,9),true,(167171/500000)⟩, ⟨areaIndex (2,4,5),true,(154531/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 63 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [38, 70] ⟨areaIndex (0,2,9),true,(117319/1000000)⟩, .regular ⟨.polynomial 64,[34],⟨areaIndex (1,2,5),true,(53283/500000)⟩⟩,
   .regular ⟨.polynomial 28,[51],⟨areaIndex (3,4,5),false,(151613/500000)⟩⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (2,3,4),false,(345469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 158, 173, 27, 39, 119],⟨areaIndex (0,8,9),false,(616967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 159, 174, 28, 173, 19],⟨areaIndex (4,8,9),true,(72291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[123, 137, 173, 178, 186, 39, 4],⟨areaIndex (1,2,8),true,(47933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[123, 135, 172, 180, 187, 40, 165],⟨areaIndex (1,2,7),true,(47301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 128, 173, 174, 176, 2],⟨areaIndex (4,7,9),true,(25281/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 30, 33, 165, 167, 153, 19],⟨areaIndex (2,7,9),true,(126209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[123, 18, 71, 166, 43, 59],⟨areaIndex (2,3,7),true,(191/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[123, 137, 41, 165, 3, 153, 38],⟨areaIndex (2,7,8),true,(5093/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(5093/50000)⟩, ⟨areaIndex (2,3,7),true,(191/2000)⟩, ⟨areaIndex (2,7,9),true,(126209/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(25281/200000)⟩, ⟨areaIndex (1,2,7),true,(47301/500000)⟩, ⟨areaIndex (1,2,8),true,(47933/500000)⟩,
   ⟨areaIndex (4,8,9),true,(72291/500000)⟩, ⟨areaIndex (0,8,9),false,(616967/1000000)⟩, ⟨areaIndex (2,3,4),false,(345469/500000)⟩,
   ⟨areaIndex (3,4,5),false,(151613/500000)⟩, ⟨areaIndex (1,2,5),true,(53283/500000)⟩, ⟨areaIndex (0,2,9),true,(117319/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 33, 154, 1, 192, 60, 31],⟨areaIndex (0,1,7),true,(156771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 34, 155, 2, 11, 63, 28],⟨areaIndex (1,5,7),true,(217783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 35, 156, 3, 7, 30, 168],⟨areaIndex (1,7,8),true,(24381/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 36, 157, 4, 18, 12],⟨areaIndex (4,5,7),false,(524869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[90, 24, 43, 5, 90],⟨areaIndex (3,5,7),false,(636113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[91, 148, 46, 29, 126, 19],⟨areaIndex (2,8,9),false,(293277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 138, 8, 6, 18, 185, 64],⟨areaIndex (0,5,7),true,(132413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 139, 9, 7, 32, 153, 152],⟨areaIndex (3,4,7),true,(128011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 143, 40, 151, 53, 18, 12],⟨areaIndex (1,2,8),true,(19621/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[97, 142, 47, 152, 70, 30],⟨areaIndex (2,5,8),true,(128289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 145, 147, 148, 41, 199, 9],⟨areaIndex (0,1,8),true,(29051/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 146, 148, 149, 41, 23, 48],⟨areaIndex (0,2,8),true,(145651/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(145651/1000000)⟩, ⟨areaIndex (0,1,8),true,(29051/200000)⟩, ⟨areaIndex (2,5,8),true,(128289/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(19621/200000)⟩, ⟨areaIndex (3,4,7),true,(128011/1000000)⟩, ⟨areaIndex (0,5,7),true,(132413/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(293277/500000)⟩, ⟨areaIndex (3,5,7),false,(636113/1000000)⟩, ⟨areaIndex (4,5,7),false,(524869/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24381/200000)⟩, ⟨areaIndex (1,5,7),true,(217783/1000000)⟩, ⟨areaIndex (0,1,7),true,(156771/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 147, 149, 150, 157, 31, 152],⟨areaIndex (3,8,9),true,(131703/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 148],⟨areaIndex (1,3,5),true,(144351/200000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 149],⟨areaIndex (2,3,5),true,(70171/100000)⟩⟩, .regular ⟨.polynomial 34,[4, 196, 181],⟨areaIndex (0,1,4),true,(66251/200000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 197, 169],⟨areaIndex (0,2,4),true,(331651/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 194, 151],⟨areaIndex (0,5,9),true,(318413/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[54, 180, 21],⟨areaIndex (1,4,9),true,(339779/1000000)⟩⟩, .regular ⟨.polynomial 37,[17, 181, 153],⟨areaIndex (1,5,9),true,(403783/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 174, 12],⟨areaIndex (2,3,4),true,(316511/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 21, 53],⟨areaIndex (2,3,8),true,(145319/500000)⟩⟩,
   .regular ⟨.polynomial 40,[175, 12, 160],⟨areaIndex (2,4,5),true,(314289/1000000)⟩⟩, .regular ⟨.polynomial 41,[177, 25, 26],⟨areaIndex (2,4,9),true,(172807/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(172807/500000)⟩, ⟨areaIndex (2,4,5),true,(314289/1000000)⟩, ⟨areaIndex (2,3,8),true,(145319/500000)⟩,
   ⟨areaIndex (2,3,4),true,(316511/1000000)⟩, ⟨areaIndex (1,5,9),true,(403783/1000000)⟩, ⟨areaIndex (1,4,9),true,(339779/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(318413/1000000)⟩, ⟨areaIndex (0,2,4),true,(331651/1000000)⟩, ⟨areaIndex (0,1,4),true,(66251/200000)⟩,
   ⟨areaIndex (2,3,5),true,(70171/100000)⟩, ⟨areaIndex (1,3,5),true,(144351/200000)⟩, ⟨areaIndex (3,8,9),true,(131703/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[63, 26, 158],⟨areaIndex (2,5,9),true,(98649/250000)⟩⟩, .regular ⟨.polynomial 43,[25, 27, 157],⟨areaIndex (2,8,9),true,(321069/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[169, 13, 159],⟨areaIndex (3,5,9),true,(317703/1000000)⟩⟩, .regular ⟨.polynomial 45,[165, 33, 160],⟨areaIndex (4,5,9),true,(165291/500000)⟩⟩,
   .regular ⟨.polynomial 2,[220, 208, 12, 39, 158],⟨areaIndex (0,1,9),true,(58647/500000)⟩⟩, .regular ⟨.polynomial 46,[221, 15, 218, 74, 125],⟨areaIndex (1,2,5),true,(106843/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 186, 200, 15, 44],⟨areaIndex (1,2,3),true,(27567/250000)⟩⟩, .regular ⟨.polynomial 48,[0, 51, 199, 16, 156],⟨areaIndex (2,3,7),true,(6063/62500)⟩⟩,
   .regular ⟨.polynomial 3,[213, 13, 212, 198, 49],⟨areaIndex (4,8,9),true,(72693/500000)⟩⟩, .regular ⟨.polynomial 66,[19, 168, 31, 176, 28],⟨areaIndex (1,5,8),true,(1717/12500)⟩⟩,
   .regular ⟨.polynomial 5,[19, 167, 9, 177, 122],⟨areaIndex (2,5,8),true,(16191/125000)⟩⟩, .regular ⟨.polynomial 9,[215, 167, 212, 2, 42],⟨areaIndex (4,7,9),true,(63263/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(63263/500000)⟩, ⟨areaIndex (2,5,8),true,(16191/125000)⟩, ⟨areaIndex (1,5,8),true,(1717/12500)⟩,
   ⟨areaIndex (4,8,9),true,(72693/500000)⟩, ⟨areaIndex (2,3,7),true,(6063/62500)⟩, ⟨areaIndex (1,2,3),true,(27567/250000)⟩,
   ⟨areaIndex (1,2,5),true,(106843/1000000)⟩, ⟨areaIndex (0,1,9),true,(58647/500000)⟩, ⟨areaIndex (4,5,9),true,(165291/500000)⟩,
   ⟨areaIndex (3,5,9),true,(317703/1000000)⟩, ⟨areaIndex (2,8,9),true,(321069/1000000)⟩, ⟨areaIndex (2,5,9),true,(98649/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 10,[13, 204, 175, 5, 190, 22, 52],⟨areaIndex (2,5,7),true,(188083/1000000)⟩⟩, .regular ⟨.polynomial 67,[10, 41, 12, 205, 193, 35, 123],⟨areaIndex (1,7,9),true,(95927/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[181, 14, 171, 17, 11, 191, 53],⟨areaIndex (3,8,9),true,(136893/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 178, 25, 193, 9, 31, 125],⟨areaIndex (1,4,7),true,(30751/250000)⟩⟩,
   .regular ⟨.polynomial 52,[24, 173, 206, 22, 221, 20, 53],⟨areaIndex (0,1,8),true,(160357/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 174, 194, 23, 222, 16, 54],⟨areaIndex (0,2,8),true,(79509/500000)⟩⟩,
   .regular ⟨.polynomial 68,[224, 175, 179, 24, 223, 176, 55],⟨areaIndex (0,7,8),true,(21019/200000)⟩⟩, .regular ⟨.polynomial 54,[22, 177, 197, 16, 11, 15, 57],⟨areaIndex (3,4,7),true,(133519/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[12, 177, 44, 17, 22, 178, 58],⟨areaIndex (3,7,8),true,(100321/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 226, 211],⟨areaIndex (0,1,4),true,(346357/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 227, 199],⟨areaIndex (0,2,4),true,(172509/500000)⟩⟩, .regular ⟨.polynomial 69,[228, 4, 184],⟨areaIndex (0,4,7),true,(58219/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(58219/200000)⟩, ⟨areaIndex (0,2,4),true,(172509/500000)⟩, ⟨areaIndex (0,1,4),true,(346357/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(100321/1000000)⟩, ⟨areaIndex (3,4,7),true,(133519/1000000)⟩, ⟨areaIndex (0,7,8),true,(21019/200000)⟩,
   ⟨areaIndex (0,2,8),true,(79509/500000)⟩, ⟨areaIndex (0,1,8),true,(160357/1000000)⟩, ⟨areaIndex (1,4,7),true,(30751/250000)⟩,
   ⟨areaIndex (3,8,9),true,(136893/1000000)⟩, ⟨areaIndex (1,7,9),true,(95927/1000000)⟩, ⟨areaIndex (2,5,7),true,(188083/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[216, 8, 4],⟨areaIndex (1,3,4),true,(349523/1000000)⟩⟩, .regular ⟨.polynomial 57,[217, 46, 4],⟨areaIndex (1,3,8),true,(157613/500000)⟩⟩,
   .regular ⟨.polynomial 16,[216, 16, 188],⟨areaIndex (1,4,5),true,(2021/6250)⟩⟩, .regular ⟨.polynomial 17,[11, 13, 15],⟨areaIndex (1,4,9),true,(345457/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 52, 7],⟨areaIndex (2,3,8),true,(299189/1000000)⟩⟩, .regular ⟨.polynomial 18,[206, 18, 191],⟨areaIndex (2,4,5),true,(39441/125000)⟩⟩,
   .regular ⟨.polynomial 19,[208, 56, 18],⟨areaIndex (2,4,9),true,(69147/200000)⟩⟩, .regular ⟨.polynomial 20,[18, 57, 189],⟨areaIndex (2,5,9),true,(101823/250000)⟩⟩,
   .regular ⟨.polynomial 60,[199, 11, 191],⟨areaIndex (3,5,7),true,(286321/1000000)⟩⟩, .regular ⟨.polynomial 61,[200, 18, 190],⟨areaIndex (3,5,9),true,(322893/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[196, 25, 191],⟨areaIndex (4,5,9),true,(165693/500000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,4),false,(650477/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(650477/1000000)⟩, ⟨areaIndex (4,5,9),true,(165693/500000)⟩, ⟨areaIndex (3,5,9),true,(322893/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(286321/1000000)⟩, ⟨areaIndex (2,5,9),true,(101823/250000)⟩, ⟨areaIndex (2,4,9),true,(69147/200000)⟩,
   ⟨areaIndex (2,4,5),true,(39441/125000)⟩, ⟨areaIndex (2,3,8),true,(299189/1000000)⟩, ⟨areaIndex (1,4,9),true,(345457/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(2021/6250)⟩, ⟨areaIndex (1,3,8),true,(157613/500000)⟩, ⟨areaIndex (1,3,4),true,(349523/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[14],⟨areaIndex (1,3,4),false,(653643/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(130853/200000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(334307/500000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (4,5,9),false,(148177/250000)⟩⟩,
   .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [46, 1] ⟨areaIndex (0,2,5),true,(3447/31250)⟩, .support 63 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [39, 72] ⟨areaIndex (0,2,9),true,(127433/1000000)⟩,
   .regular ⟨.polynomial 64,[35],⟨areaIndex (1,2,5),true,(27567/250000)⟩⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(85559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 234, 249, 27, 39, 195],⟨areaIndex (0,8,9),false,(305849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 235, 250, 28, 249, 17],⟨areaIndex (4,8,9),true,(148613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[198, 210, 247, 255, 262, 39, 240],⟨areaIndex (1,2,7),true,(297/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 203, 248, 28, 251, 1],⟨areaIndex (4,7,9),true,(128107/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(128107/1000000)⟩, ⟨areaIndex (1,2,7),true,(297/3125)⟩, ⟨areaIndex (4,8,9),true,(148613/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(305849/500000)⟩, ⟨areaIndex (2,3,4),false,(85559/125000)⟩, ⟨areaIndex (1,2,5),true,(27567/250000)⟩,
   ⟨areaIndex (0,2,9),true,(127433/1000000)⟩, ⟨areaIndex (0,2,5),true,(3447/31250)⟩, ⟨areaIndex (4,5,9),false,(148177/250000)⟩,
   ⟨areaIndex (2,5,9),false,(334307/500000)⟩, ⟨areaIndex (2,4,5),false,(130853/200000)⟩, ⟨areaIndex (1,3,4),false,(653643/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 28, 32, 240, 242, 228, 17],⟨areaIndex (2,7,9),true,(128959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[198, 16, 71, 241, 12, 22],⟨areaIndex (1,4,7),false,(372871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[199, 17, 72, 242, 43, 59],⟨areaIndex (2,3,7),true,(1528/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[199, 213, 41, 241, 4, 229, 38],⟨areaIndex (2,7,8),true,(20649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 32, 230, 1, 9, 62, 25],⟨areaIndex (1,5,7),true,(55949/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 33, 231, 2, 68, 27, 243],⟨areaIndex (1,7,8),true,(124189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[164, 21, 41, 3, 164],⟨areaIndex (3,5,7),false,(4969/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[165, 222, 44, 26, 200, 16],⟨areaIndex (2,8,9),false,(575167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 212, 7, 4, 15, 259, 62],⟨areaIndex (0,5,7),true,(6813/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 216, 36, 224, 50, 14, 10],⟨areaIndex (1,2,8),true,(99779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 217, 37, 225, 67, 45],⟨areaIndex (2,5,8),true,(133227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[171, 216, 44, 226, 204, 20],⟨areaIndex (2,8,9),false,(22761/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(22761/40000)⟩, ⟨areaIndex (2,5,8),true,(133227/1000000)⟩, ⟨areaIndex (1,2,8),true,(99779/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(6813/50000)⟩, ⟨areaIndex (2,8,9),false,(575167/1000000)⟩, ⟨areaIndex (3,5,7),false,(4969/8000)⟩,
   ⟨areaIndex (1,7,8),true,(124189/1000000)⟩, ⟨areaIndex (1,5,7),true,(55949/250000)⟩, ⟨areaIndex (2,7,8),true,(20649/200000)⟩,
   ⟨areaIndex (2,3,7),true,(1528/15625)⟩, ⟨areaIndex (1,4,7),false,(372871/1000000)⟩, ⟨areaIndex (2,7,9),true,(128959/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[6, 219],⟨areaIndex (1,3,5),true,(724039/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 220],⟨areaIndex (2,3,5),true,(140619/200000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 263, 220],⟨areaIndex (0,5,9),true,(16113/50000)⟩⟩, .regular ⟨.polynomial 36,[47, 49, 15],⟨areaIndex (1,4,9),true,(173519/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 50, 222],⟨areaIndex (1,5,9),true,(412723/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 243, 45],⟨areaIndex (2,3,4),true,(324311/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 14, 45],⟨areaIndex (2,3,8),true,(150679/500000)⟩⟩, .regular ⟨.polynomial 40,[244, 8, 229],⟨areaIndex (2,4,5),true,(319227/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[246, 19, 20],⟨areaIndex (2,4,9),true,(175033/500000)⟩⟩, .regular ⟨.polynomial 42,[56, 20, 227],⟨areaIndex (2,5,9),true,(205021/500000)⟩⟩,
   .regular ⟨.polynomial 45,[232, 24, 227],⟨areaIndex (4,5,9),true,(334613/1000000)⟩⟩, .regular ⟨.polynomial 2,[287, 275, 49, 29, 225],⟨areaIndex (0,1,9),true,(61639/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(61639/500000)⟩, ⟨areaIndex (4,5,9),true,(334613/1000000)⟩, ⟨areaIndex (2,5,9),true,(205021/500000)⟩,
   ⟨areaIndex (2,4,9),true,(175033/500000)⟩, ⟨areaIndex (2,4,5),true,(319227/1000000)⟩, ⟨areaIndex (2,3,8),true,(150679/500000)⟩,
   ⟨areaIndex (2,3,4),true,(324311/1000000)⟩, ⟨areaIndex (1,5,9),true,(412723/1000000)⟩, ⟨areaIndex (1,4,9),true,(173519/500000)⟩,
   ⟨areaIndex (0,5,9),true,(16113/50000)⟩, ⟨areaIndex (2,3,5),true,(140619/200000)⟩, ⟨areaIndex (1,3,5),true,(724039/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[29, 252, 266, 10, 33],⟨areaIndex (1,2,3),true,(113133/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 40, 265, 11, 222],⟨areaIndex (2,3,7),true,(79/800)⟩⟩,
   .regular ⟨.polynomial 3,[279, 10, 278, 264, 38],⟨areaIndex (4,8,9),true,(148839/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 234, 22, 242, 20],⟨areaIndex (1,5,8),true,(141917/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 235, 63, 243, 21],⟨areaIndex (2,5,8),true,(66717/500000)⟩⟩, .regular ⟨.polynomial 9,[281, 233, 278, 2, 32],⟨areaIndex (4,7,9),true,(128141/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 270, 241, 5, 256, 17, 41],⟨areaIndex (2,5,7),true,(49181/250000)⟩⟩, .regular ⟨.polynomial 67,[45, 32, 9, 271, 259, 26, 189],⟨areaIndex (1,7,9),true,(3953/40000)⟩⟩,
   .regular ⟨.polynomial 49,[247, 11, 237, 14, 46, 257, 42],⟨areaIndex (3,8,9),true,(35439/250000)⟩⟩, .regular ⟨.polynomial 71,[297, 3, 275, 57, 9, 259, 31],⟨areaIndex (0,2,9),true,(135311/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 245, 21, 260, 39, 62, 192],⟨areaIndex (1,4,7),true,(15659/125000)⟩⟩, .regular ⟨.polynomial 52,[61, 240, 273, 20, 288, 18, 43],⟨areaIndex (0,1,8),true,(169669/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(169669/1000000)⟩, ⟨areaIndex (1,4,7),true,(15659/125000)⟩, ⟨areaIndex (0,2,9),true,(135311/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(35439/250000)⟩, ⟨areaIndex (1,7,9),true,(3953/40000)⟩, ⟨areaIndex (2,5,7),true,(49181/250000)⟩,
   ⟨areaIndex (4,7,9),true,(128141/1000000)⟩, ⟨areaIndex (2,5,8),true,(66717/500000)⟩, ⟨areaIndex (1,5,8),true,(141917/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(148839/1000000)⟩, ⟨areaIndex (2,3,7),true,(79/800)⟩, ⟨areaIndex (1,2,3),true,(113133/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 53,[61, 241, 261, 21, 289, 14, 44],⟨areaIndex (0,2,8),true,(84519/500000)⟩⟩, .regular ⟨.polynomial 68,[61, 242, 246, 22, 290, 243, 45],⟨areaIndex (0,7,8),true,(6927/62500)⟩⟩,
   .regular ⟨.polynomial 54,[20, 244, 264, 52, 12, 15, 47],⟨areaIndex (3,4,7),true,(69721/500000)⟩⟩, .regular ⟨.polynomial 55,[13, 244, 35, 53, 20, 245, 48],⟨areaIndex (3,7,8),true,(13189/125000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 293, 278],⟨areaIndex (0,1,4),true,(355669/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 294, 266],⟨areaIndex (0,2,4),true,(177519/500000)⟩⟩,
   .regular ⟨.polynomial 69,[295, 4, 251],⟨areaIndex (0,4,7),true,(4638/15625)⟩⟩, .regular ⟨.polynomial 15,[283, 8, 4],⟨areaIndex (1,3,4),true,(178857/500000)⟩⟩,
   .regular ⟨.polynomial 57,[284, 38, 4],⟨areaIndex (1,3,8),true,(322701/1000000)⟩⟩, .regular ⟨.polynomial 16,[283, 17, 255],⟨areaIndex (1,4,5),true,(327917/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 14, 16],⟨areaIndex (1,4,9),true,(176119/500000)⟩⟩, .regular ⟨.polynomial 18,[272, 18, 257],⟨areaIndex (2,4,5),true,(159717/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(159717/500000)⟩, ⟨areaIndex (1,4,9),true,(176119/500000)⟩, ⟨areaIndex (1,4,5),true,(327917/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(322701/1000000)⟩, ⟨areaIndex (1,3,4),true,(178857/500000)⟩, ⟨areaIndex (0,4,7),true,(4638/15625)⟩,
   ⟨areaIndex (0,2,4),true,(177519/500000)⟩, ⟨areaIndex (0,1,4),true,(355669/1000000)⟩, ⟨areaIndex (3,7,8),true,(13189/125000)⟩,
   ⟨areaIndex (3,4,7),true,(69721/500000)⟩, ⟨areaIndex (0,7,8),true,(6927/62500)⟩, ⟨areaIndex (0,2,8),true,(84519/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[274, 47, 18],⟨areaIndex (2,4,9),true,(3501/10000)⟩⟩, .regular ⟨.polynomial 20,[18, 48, 255],⟨areaIndex (2,5,9),true,(418683/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[265, 10, 257],⟨areaIndex (3,5,7),true,(36439/125000)⟩⟩, .regular ⟨.polynomial 61,[266, 18, 256],⟨areaIndex (3,5,9),true,(81939/250000)⟩⟩,
   .regular ⟨.polynomial 21,[262, 25, 257],⟨areaIndex (4,5,9),true,(334839/1000000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(321143/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(644331/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(6499/10000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(665161/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (4,5,9),false,(581317/1000000)⟩⟩,
   .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [43, 1] ⟨areaIndex (0,2,5),true,(28181/250000)⟩, .regular ⟨.polynomial 64,[34],⟨areaIndex (1,2,5),true,(113133/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(113133/1000000)⟩, ⟨areaIndex (0,2,5),true,(28181/250000)⟩, ⟨areaIndex (4,5,9),false,(581317/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(665161/1000000)⟩, ⟨areaIndex (2,4,5),false,(6499/10000)⟩, ⟨areaIndex (1,3,4),false,(644331/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(321143/500000)⟩, ⟨areaIndex (4,5,9),true,(334839/1000000)⟩, ⟨areaIndex (3,5,9),true,(81939/250000)⟩,
   ⟨areaIndex (3,5,7),true,(36439/125000)⟩, ⟨areaIndex (2,5,9),true,(418683/1000000)⟩, ⟨areaIndex (2,4,9),true,(3501/10000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[12],⟨areaIndex (2,3,4),false,(340283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 299, 314, 25, 37, 260],⟨areaIndex (0,8,9),false,(37963/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 300, 315, 26, 314, 15],⟨areaIndex (4,8,9),true,(15149/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[263, 275, 312, 320, 327, 38, 305],⟨areaIndex (1,2,7),true,(47689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 268, 313, 26, 316, 1],⟨areaIndex (4,7,9),true,(32363/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 26, 30, 305, 307, 293, 16],⟨areaIndex (2,7,9),true,(32527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[263, 15, 61, 306, 11, 20],⟨areaIndex (1,4,7),false,(9083/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[264, 16, 62, 307, 42, 53],⟨areaIndex (2,3,7),true,(99343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[264, 278, 40, 306, 4, 294, 37],⟨areaIndex (2,7,8),true,(1628/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 30, 295, 1, 9, 56, 23],⟨areaIndex (1,5,7),true,(113983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 31, 296, 2, 60, 25, 308],⟨areaIndex (1,7,8),true,(125777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[229, 20, 40, 3, 229],⟨areaIndex (3,5,7),false,(610933/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(610933/1000000)⟩, ⟨areaIndex (1,7,8),true,(125777/1000000)⟩, ⟨areaIndex (1,5,7),true,(113983/500000)⟩,
   ⟨areaIndex (2,7,8),true,(1628/15625)⟩, ⟨areaIndex (2,3,7),true,(99343/1000000)⟩, ⟨areaIndex (1,4,7),false,(9083/25000)⟩,
   ⟨areaIndex (2,7,9),true,(32527/250000)⟩, ⟨areaIndex (4,7,9),true,(32363/250000)⟩, ⟨areaIndex (1,2,7),true,(47689/500000)⟩,
   ⟨areaIndex (4,8,9),true,(15149/100000)⟩, ⟨areaIndex (0,8,9),false,(37963/62500)⟩, ⟨areaIndex (2,3,4),false,(340283/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[60, 276, 6, 3, 13, 323, 57],⟨areaIndex (0,5,7),true,(69101/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 280, 33, 288, 48, 13, 9],⟨areaIndex (1,2,8),true,(101147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 281, 34, 289, 60, 43],⟨areaIndex (2,5,8),true,(8561/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[235, 280, 42, 290, 268, 18],⟨areaIndex (2,8,9),false,(141597/250000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 283],⟨areaIndex (1,3,5),true,(725627/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 284],⟨areaIndex (2,3,5),true,(352021/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 327, 284],⟨areaIndex (0,5,9),true,(162101/500000)⟩⟩, .regular ⟨.polynomial 36,[44, 47, 14],⟨areaIndex (1,4,9),true,(353549/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 48, 286],⟨areaIndex (1,5,9),true,(419791/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 307, 42],⟨areaIndex (2,3,4),true,(66357/200000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 13, 42],⟨areaIndex (2,3,8),true,(309047/1000000)⟩⟩, .regular ⟨.polynomial 40,[308, 8, 293],⟨areaIndex (2,4,5),true,(10093/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(10093/31250)⟩, ⟨areaIndex (2,3,8),true,(309047/1000000)⟩, ⟨areaIndex (2,3,4),true,(66357/200000)⟩,
   ⟨areaIndex (1,5,9),true,(419791/1000000)⟩, ⟨areaIndex (1,4,9),true,(353549/1000000)⟩, ⟨areaIndex (0,5,9),true,(162101/500000)⟩,
   ⟨areaIndex (2,3,5),true,(352021/500000)⟩, ⟨areaIndex (1,3,5),true,(725627/1000000)⟩, ⟨areaIndex (2,8,9),false,(141597/250000)⟩,
   ⟨areaIndex (2,5,8),true,(8561/62500)⟩, ⟨areaIndex (1,2,8),true,(101147/1000000)⟩, ⟨areaIndex (0,5,7),true,(69101/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[310, 18, 19],⟨areaIndex (2,4,9),true,(4407/12500)⟩⟩, .regular ⟨.polynomial 42,[54, 19, 291],⟨areaIndex (2,5,9),true,(52479/125000)⟩⟩,
   .regular ⟨.polynomial 45,[296, 23, 291],⟨areaIndex (4,5,9),true,(33749/100000)⟩⟩, .regular ⟨.polynomial 2,[351, 339, 46, 53, 289],⟨areaIndex (0,1,9),true,(63901/500000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 316, 330, 10, 31],⟨areaIndex (1,2,3),true,(114253/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 38, 329, 11, 286],⟨areaIndex (2,3,7),true,(49881/500000)⟩⟩,
   .regular ⟨.polynomial 3,[343, 10, 342, 328, 36],⟨areaIndex (4,8,9),true,(474/3125)⟩⟩, .regular ⟨.polynomial 66,[14, 298, 21, 306, 19],⟨areaIndex (1,5,8),true,(145161/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 299, 61, 307, 20],⟨areaIndex (2,5,8),true,(857/6250)⟩⟩, .regular ⟨.polynomial 9,[345, 297, 342, 2, 31],⟨areaIndex (4,7,9),true,(129481/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 334, 305, 5, 320, 17, 39],⟨areaIndex (2,5,7),true,(200823/1000000)⟩⟩, .regular ⟨.polynomial 67,[43, 31, 9, 335, 323, 25, 253],⟨areaIndex (1,7,9),true,(12611/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(12611/125000)⟩, ⟨areaIndex (2,5,7),true,(200823/1000000)⟩, ⟨areaIndex (4,7,9),true,(129481/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(857/6250)⟩, ⟨areaIndex (1,5,8),true,(145161/1000000)⟩, ⟨areaIndex (4,8,9),true,(474/3125)⟩,
   ⟨areaIndex (2,3,7),true,(49881/500000)⟩, ⟨areaIndex (1,2,3),true,(114253/1000000)⟩, ⟨areaIndex (0,1,9),true,(63901/500000)⟩,
   ⟨areaIndex (4,5,9),true,(33749/100000)⟩, ⟨areaIndex (2,5,9),true,(52479/125000)⟩, ⟨areaIndex (2,4,9),true,(4407/12500)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[311, 11, 301, 14, 44, 321, 40],⟨areaIndex (3,8,9),true,(14483/100000)⟩⟩, .regular ⟨.polynomial 71,[361, 3, 339, 54, 9, 323, 30],⟨areaIndex (0,2,9),true,(70919/500000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 309, 21, 324, 38, 59, 256],⟨areaIndex (1,4,7),true,(6347/50000)⟩⟩, .regular ⟨.polynomial 52,[58, 304, 337, 20, 352, 18, 41],⟨areaIndex (0,1,8),true,(7037/40000)⟩⟩,
   .regular ⟨.polynomial 53,[58, 305, 325, 21, 353, 14, 42],⟨areaIndex (0,2,8),true,(175831/1000000)⟩⟩, .regular ⟨.polynomial 68,[58, 306, 310, 22, 354, 307, 43],⟨areaIndex (0,7,8),true,(14279/125000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 308, 328, 50, 12, 15, 45],⟨areaIndex (3,4,7),true,(142831/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 308, 34, 51, 20, 309, 46],⟨areaIndex (3,7,8),true,(54249/500000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 357, 342],⟨areaIndex (0,1,4),true,(14477/40000)⟩⟩, .regular ⟨.polynomial 56,[4, 358, 330],⟨areaIndex (0,2,4),true,(361831/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[359, 4, 315],⟨areaIndex (0,4,7),true,(37529/125000)⟩⟩, .regular ⟨.polynomial 15,[347, 8, 4],⟨areaIndex (1,3,4),true,(362771/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(362771/1000000)⟩, ⟨areaIndex (0,4,7),true,(37529/125000)⟩, ⟨areaIndex (0,2,4),true,(361831/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(14477/40000)⟩, ⟨areaIndex (3,7,8),true,(54249/500000)⟩, ⟨areaIndex (3,4,7),true,(142831/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(14279/125000)⟩, ⟨areaIndex (0,2,8),true,(175831/1000000)⟩, ⟨areaIndex (0,1,8),true,(7037/40000)⟩,
   ⟨areaIndex (1,4,7),true,(6347/50000)⟩, ⟨areaIndex (0,2,9),true,(70919/500000)⟩, ⟨areaIndex (3,8,9),true,(14483/100000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[348, 37, 4],⟨areaIndex (1,3,8),true,(13091/40000)⟩⟩, .regular ⟨.polynomial 16,[347, 17, 319],⟨areaIndex (1,4,5),true,(331161/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 14, 16],⟨areaIndex (1,4,9),true,(357309/1000000)⟩⟩, .regular ⟨.polynomial 18,[336, 18, 321],⟨areaIndex (2,4,5),true,(4039/12500)⟩⟩,
   .regular ⟨.polynomial 19,[338, 46, 18],⟨areaIndex (2,4,9),true,(352589/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 47, 319],⟨areaIndex (2,5,9),true,(423931/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[329, 10, 321],⟨areaIndex (3,5,7),true,(147249/500000)⟩⟩, .regular ⟨.polynomial 61,[330, 18, 320],⟨areaIndex (3,5,9),true,(33083/100000)⟩⟩,
   .regular ⟨.polynomial 21,[326, 25, 321],⟨areaIndex (4,5,9),true,(4221/12500)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(637229/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(25523/40000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(8461/12500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(8461/12500)⟩, ⟨areaIndex (1,3,4),false,(25523/40000)⟩, ⟨areaIndex (0,1,4),false,(637229/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(4221/12500)⟩, ⟨areaIndex (3,5,9),true,(33083/100000)⟩, ⟨areaIndex (3,5,7),true,(147249/500000)⟩,
   ⟨areaIndex (2,5,9),true,(423931/1000000)⟩, ⟨areaIndex (2,4,9),true,(352589/1000000)⟩, ⟨areaIndex (2,4,5),true,(4039/12500)⟩,
   ⟨areaIndex (1,4,9),true,(357309/1000000)⟩, ⟨areaIndex (1,4,5),true,(331161/1000000)⟩, ⟨areaIndex (1,3,8),true,(13091/40000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(647411/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(8279/12500)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(576069/1000000)⟩⟩, .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [44, 1] ⟨areaIndex (0,2,5),true,(1786/15625)⟩,
   .regular ⟨.polynomial 64,[35],⟨areaIndex (1,2,5),true,(114253/1000000)⟩⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(8461/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 364, 379, 26, 38, 325],⟨areaIndex (0,8,9),false,(604583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 365, 380, 27, 379, 16],⟨areaIndex (4,8,9),true,(19179/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[328, 340, 377, 385, 392, 39, 370],⟨areaIndex (1,2,7),true,(95511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 333, 378, 27, 381, 1],⟨areaIndex (4,7,9),true,(32589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 27, 31, 370, 372, 358, 17],⟨areaIndex (2,7,9),true,(26167/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[328, 16, 61, 371, 12, 21],⟨areaIndex (1,4,7),false,(22329/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(22329/62500)⟩, ⟨areaIndex (2,7,9),true,(26167/200000)⟩, ⟨areaIndex (4,7,9),true,(32589/250000)⟩,
   ⟨areaIndex (1,2,7),true,(95511/1000000)⟩, ⟨areaIndex (4,8,9),true,(19179/125000)⟩, ⟨areaIndex (0,8,9),false,(604583/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(8461/12500)⟩, ⟨areaIndex (1,2,5),true,(114253/1000000)⟩, ⟨areaIndex (0,2,5),true,(1786/15625)⟩,
   ⟨areaIndex (4,5,9),false,(576069/1000000)⟩, ⟨areaIndex (2,5,9),false,(8279/12500)⟩, ⟨areaIndex (2,4,5),false,(647411/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[329, 17, 62, 372, 43, 54],⟨areaIndex (2,3,7),true,(100107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[329, 343, 41, 371, 4, 359, 38],⟨areaIndex (2,7,8),true,(104639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 31, 360, 1, 9, 57, 24],⟨areaIndex (1,5,7),true,(57583/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 32, 361, 2, 61, 26, 373],⟨areaIndex (1,7,8),true,(126907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[294, 21, 41, 3, 294],⟨areaIndex (3,5,7),false,(60607/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[61, 341, 6, 3, 13, 388, 58],⟨areaIndex (0,5,7),true,(34803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 345, 34, 353, 49, 13, 9],⟨areaIndex (1,2,8),true,(50871/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 346, 35, 354, 61, 44],⟨areaIndex (2,5,8),true,(138849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[17, 345, 12, 350, 20, 18],⟨areaIndex (2,8,9),false,(35233/62500)⟩⟩, .regular ⟨.polynomial 31,[5, 348],⟨areaIndex (1,3,5),true,(726757/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 349],⟨areaIndex (2,3,5),true,(704489/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 392, 349],⟨areaIndex (0,5,9),true,(81303/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(81303/250000)⟩, ⟨areaIndex (2,3,5),true,(704489/1000000)⟩, ⟨areaIndex (1,3,5),true,(726757/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(35233/62500)⟩, ⟨areaIndex (2,5,8),true,(138849/1000000)⟩, ⟨areaIndex (1,2,8),true,(50871/500000)⟩,
   ⟨areaIndex (0,5,7),true,(34803/250000)⟩, ⟨areaIndex (3,5,7),false,(60607/100000)⟩, ⟨areaIndex (1,7,8),true,(126907/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(57583/250000)⟩, ⟨areaIndex (2,7,8),true,(104639/1000000)⟩, ⟨areaIndex (2,3,7),true,(100107/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[45, 48, 14],⟨areaIndex (1,4,9),true,(44773/125000)⟩⟩, .regular ⟨.polynomial 37,[10, 49, 351],⟨areaIndex (1,5,9),true,(21211/50000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 372, 43],⟨areaIndex (2,3,4),true,(167969/500000)⟩⟩, .regular ⟨.polynomial 39,[14, 13, 43],⟨areaIndex (2,3,8),true,(78311/250000)⟩⟩,
   .regular ⟨.polynomial 40,[373, 8, 358],⟨areaIndex (2,4,5),true,(324849/1000000)⟩⟩, .regular ⟨.polynomial 41,[375, 18, 19],⟨areaIndex (2,4,9),true,(354191/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[55, 19, 356],⟨areaIndex (2,5,9),true,(212329/500000)⟩⟩, .regular ⟨.polynomial 45,[361, 23, 356],⟨areaIndex (4,5,9),true,(42429/125000)⟩⟩,
   .regular ⟨.polynomial 2,[416, 404, 47, 54, 354],⟨areaIndex (0,1,9),true,(65721/500000)⟩⟩, .regular ⟨.polynomial 47,[28, 381, 395, 10, 31],⟨areaIndex (1,2,3),true,(28741/250000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 39, 394, 11, 351],⟨areaIndex (2,3,7),true,(2509/25000)⟩⟩, .regular ⟨.polynomial 3,[408, 10, 407, 393, 37],⟨areaIndex (4,8,9),true,(3839/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(3839/25000)⟩, ⟨areaIndex (2,3,7),true,(2509/25000)⟩, ⟨areaIndex (1,2,3),true,(28741/250000)⟩,
   ⟨areaIndex (0,1,9),true,(65721/500000)⟩, ⟨areaIndex (4,5,9),true,(42429/125000)⟩, ⟨areaIndex (2,5,9),true,(212329/500000)⟩,
   ⟨areaIndex (2,4,9),true,(354191/1000000)⟩, ⟨areaIndex (2,4,5),true,(324849/1000000)⟩, ⟨areaIndex (2,3,8),true,(78311/250000)⟩,
   ⟨areaIndex (2,3,4),true,(167969/500000)⟩, ⟨areaIndex (1,5,9),true,(21211/50000)⟩, ⟨areaIndex (1,4,9),true,(44773/125000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 66,[14, 363, 21, 371, 19],⟨areaIndex (1,5,8),true,(146863/1000000)⟩⟩, .regular ⟨.polynomial 70,[14, 364, 62, 372, 20],⟨areaIndex (2,5,8),true,(138917/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[410, 362, 407, 2, 31],⟨areaIndex (4,7,9),true,(1043/8000)⟩⟩, .regular ⟨.polynomial 10,[10, 399, 370, 5, 385, 17, 40],⟨areaIndex (2,5,7),true,(10177/50000)⟩⟩,
   .regular ⟨.polynomial 67,[44, 31, 9, 400, 388, 25, 318],⟨areaIndex (1,7,9),true,(101997/1000000)⟩⟩, .regular ⟨.polynomial 49,[376, 11, 366, 14, 45, 386, 40],⟨areaIndex (3,8,9),true,(146659/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[426, 3, 404, 55, 9, 388, 30],⟨areaIndex (0,2,9),true,(146307/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 374, 21, 389, 38, 60, 321],⟨areaIndex (1,4,7),true,(63937/500000)⟩⟩,
   .regular ⟨.polynomial 52,[59, 369, 402, 20, 417, 18, 41],⟨areaIndex (0,1,8),true,(22427/125000)⟩⟩, .regular ⟨.polynomial 53,[59, 370, 390, 21, 418, 14, 42],⟨areaIndex (0,2,8),true,(179471/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[59, 371, 375, 22, 419, 372, 43],⟨areaIndex (0,7,8),true,(7249/62500)⟩⟩, .regular ⟨.polynomial 54,[20, 373, 393, 51, 12, 15, 45],⟨areaIndex (3,4,7),true,(72529/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(72529/500000)⟩, ⟨areaIndex (0,7,8),true,(7249/62500)⟩, ⟨areaIndex (0,2,8),true,(179471/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(22427/125000)⟩, ⟨areaIndex (1,4,7),true,(63937/500000)⟩, ⟨areaIndex (0,2,9),true,(146307/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(146659/1000000)⟩, ⟨areaIndex (1,7,9),true,(101997/1000000)⟩, ⟨areaIndex (2,5,7),true,(10177/50000)⟩,
   ⟨areaIndex (4,7,9),true,(1043/8000)⟩, ⟨areaIndex (2,5,8),true,(138917/1000000)⟩, ⟨areaIndex (1,5,8),true,(146863/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[13, 373, 34, 52, 20, 374, 46],⟨areaIndex (3,7,8),true,(110343/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 422, 407],⟨areaIndex (0,1,4),true,(45677/125000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 423, 395],⟨areaIndex (0,2,4),true,(365471/1000000)⟩⟩, .regular ⟨.polynomial 69,[424, 4, 380],⟨areaIndex (0,4,7),true,(9437/31250)⟩⟩,
   .regular ⟨.polynomial 15,[412, 8, 4],⟨areaIndex (1,3,4),true,(91483/250000)⟩⟩, .regular ⟨.polynomial 57,[413, 37, 4],⟨areaIndex (1,3,8),true,(1321/4000)⟩⟩,
   .regular ⟨.polynomial 16,[412, 17, 384],⟨areaIndex (1,4,5),true,(332863/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 14, 16],⟨areaIndex (1,4,9),true,(180123/500000)⟩⟩,
   .regular ⟨.polynomial 18,[401, 18, 386],⟨areaIndex (2,4,5),true,(324917/1000000)⟩⟩, .regular ⟨.polynomial 19,[403, 46, 18],⟨areaIndex (2,4,9),true,(35421/100000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 47, 384],⟨areaIndex (2,5,9),true,(3419/8000)⟩⟩, .regular ⟨.polynomial 60,[394, 10, 386],⟨areaIndex (3,5,7),true,(296343/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(296343/1000000)⟩, ⟨areaIndex (2,5,9),true,(3419/8000)⟩, ⟨areaIndex (2,4,9),true,(35421/100000)⟩,
   ⟨areaIndex (2,4,5),true,(324917/1000000)⟩, ⟨areaIndex (1,4,9),true,(180123/500000)⟩, ⟨areaIndex (1,4,5),true,(332863/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(1321/4000)⟩, ⟨areaIndex (1,3,4),true,(91483/250000)⟩, ⟨areaIndex (0,4,7),true,(9437/31250)⟩,
   ⟨areaIndex (0,2,4),true,(365471/1000000)⟩, ⟨areaIndex (0,1,4),true,(45677/125000)⟩, ⟨areaIndex (3,7,8),true,(110343/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 61,[395, 18, 385],⟨areaIndex (3,5,9),true,(332659/1000000)⟩⟩, .regular ⟨.polynomial 21,[391, 25, 386],⟨areaIndex (4,5,9),true,(8489/25000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(158517/250000)⟩⟩, .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(79323/125000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(675083/1000000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(64579/100000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(16511/25000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(4581/8000)⟩⟩,
   .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [44, 1] ⟨areaIndex (0,2,5),true,(115257/1000000)⟩, .regular ⟨.polynomial 64,[35],⟨areaIndex (1,2,5),true,(28741/250000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(675083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 429, 444, 26, 38, 390],⟨areaIndex (0,8,9),false,(150669/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(150669/250000)⟩, ⟨areaIndex (2,3,4),false,(675083/1000000)⟩, ⟨areaIndex (1,2,5),true,(28741/250000)⟩,
   ⟨areaIndex (0,2,5),true,(115257/1000000)⟩, ⟨areaIndex (4,5,9),false,(4581/8000)⟩, ⟨areaIndex (2,5,9),false,(16511/25000)⟩,
   ⟨areaIndex (2,4,5),false,(64579/100000)⟩, ⟨areaIndex (2,4,9),false,(675083/1000000)⟩, ⟨areaIndex (1,3,4),false,(79323/125000)⟩,
   ⟨areaIndex (0,1,4),false,(158517/250000)⟩, ⟨areaIndex (4,5,9),true,(8489/25000)⟩, ⟨areaIndex (3,5,9),true,(332659/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 430, 445, 27, 444, 16],⟨areaIndex (4,8,9),true,(38657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[393, 405, 442, 450, 457, 39, 435],⟨areaIndex (1,2,7),true,(19119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 398, 443, 27, 446, 1],⟨areaIndex (4,7,9),true,(130953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 27, 31, 435, 437, 423, 17],⟨areaIndex (2,7,9),true,(131281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[393, 16, 61, 436, 12, 21],⟨areaIndex (1,4,7),false,(353797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[394, 17, 62, 437, 43, 54],⟨areaIndex (2,3,7),true,(50287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[394, 408, 41, 436, 4, 424, 38],⟨areaIndex (2,7,8),true,(52467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 31, 425, 1, 9, 57, 24],⟨areaIndex (1,5,7),true,(231707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 32, 426, 2, 61, 26, 438],⟨areaIndex (1,7,8),true,(63781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[359, 21, 41, 3, 359],⟨areaIndex (3,5,7),false,(301443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[61, 406, 6, 3, 13, 453, 58],⟨areaIndex (0,5,7),true,(17487/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 410, 34, 418, 49, 13, 9],⟨areaIndex (1,2,8),true,(102127/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(102127/1000000)⟩, ⟨areaIndex (0,5,7),true,(17487/125000)⟩, ⟨areaIndex (3,5,7),false,(301443/500000)⟩,
   ⟨areaIndex (1,7,8),true,(63781/500000)⟩, ⟨areaIndex (1,5,7),true,(231707/1000000)⟩, ⟨areaIndex (2,7,8),true,(52467/500000)⟩,
   ⟨areaIndex (2,3,7),true,(50287/500000)⟩, ⟨areaIndex (1,4,7),false,(353797/1000000)⟩, ⟨areaIndex (2,7,9),true,(131281/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(130953/1000000)⟩, ⟨areaIndex (1,2,7),true,(19119/200000)⟩, ⟨areaIndex (4,8,9),true,(38657/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 411, 35, 419, 61, 44],⟨areaIndex (2,5,8),true,(14007/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[17, 410, 12, 415, 20, 18],⟨areaIndex (2,8,9),false,(561489/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 413],⟨areaIndex (1,3,5),true,(181853/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 414],⟨areaIndex (2,3,5),true,(44049/62500)⟩⟩,
   .regular ⟨.polynomial 35,[5, 457, 414],⟨areaIndex (0,5,9),true,(40737/125000)⟩⟩, .regular ⟨.polynomial 36,[45, 48, 14],⟨areaIndex (1,4,9),true,(45103/125000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 49, 416],⟨areaIndex (1,5,9),true,(26669/62500)⟩⟩, .regular ⟨.polynomial 38,[13, 437, 43],⟨areaIndex (2,3,4),true,(42329/125000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 13, 43],⟨areaIndex (2,3,8),true,(315851/1000000)⟩⟩, .regular ⟨.polynomial 40,[438, 8, 423],⟨areaIndex (2,4,5),true,(32607/100000)⟩⟩,
   .regular ⟨.polynomial 41,[440, 18, 19],⟨areaIndex (2,4,9),true,(177617/500000)⟩⟩, .regular ⟨.polynomial 42,[55, 19, 421],⟨areaIndex (2,5,9),true,(427821/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(427821/1000000)⟩, ⟨areaIndex (2,4,9),true,(177617/500000)⟩, ⟨areaIndex (2,4,5),true,(32607/100000)⟩,
   ⟨areaIndex (2,3,8),true,(315851/1000000)⟩, ⟨areaIndex (2,3,4),true,(42329/125000)⟩, ⟨areaIndex (1,5,9),true,(26669/62500)⟩,
   ⟨areaIndex (1,4,9),true,(45103/125000)⟩, ⟨areaIndex (0,5,9),true,(40737/125000)⟩, ⟨areaIndex (2,3,5),true,(44049/62500)⟩,
   ⟨areaIndex (1,3,5),true,(181853/250000)⟩, ⟨areaIndex (2,8,9),false,(561489/1000000)⟩, ⟨areaIndex (2,5,8),true,(14007/100000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 45,[426, 23, 421],⟨areaIndex (4,5,9),true,(85157/250000)⟩⟩, .regular ⟨.polynomial 2,[481, 469, 47, 54, 419],⟨areaIndex (0,1,9),true,(4183/31250)⟩⟩,
   .regular ⟨.polynomial 47,[28, 446, 460, 10, 31],⟨areaIndex (1,2,3),true,(14429/125000)⟩⟩, .regular ⟨.polynomial 48,[0, 39, 459, 11, 416],⟨areaIndex (2,3,7),true,(50371/500000)⟩⟩,
   .regular ⟨.polynomial 3,[473, 10, 472, 458, 37],⟨areaIndex (4,8,9),true,(154713/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 428, 21, 436, 19],⟨areaIndex (1,5,8),true,(147951/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 429, 62, 437, 20],⟨areaIndex (2,5,8),true,(35029/250000)⟩⟩, .regular ⟨.polynomial 9,[475, 427, 472, 2, 31],⟨areaIndex (4,7,9),true,(65483/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 464, 435, 5, 450, 17, 40],⟨areaIndex (2,5,7),true,(205141/1000000)⟩⟩, .regular ⟨.polynomial 67,[44, 31, 9, 465, 453, 25, 383],⟨areaIndex (1,7,9),true,(51343/500000)⟩⟩,
   .regular ⟨.polynomial 72,[432, 55, 475, 12, 17, 452, 41],⟨areaIndex (0,5,7),true,(70081/500000)⟩⟩, .regular ⟨.polynomial 49,[442, 12, 432, 15, 46, 452, 41],⟨areaIndex (3,8,9),true,(147829/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(147829/1000000)⟩, ⟨areaIndex (0,5,7),true,(70081/500000)⟩, ⟨areaIndex (1,7,9),true,(51343/500000)⟩,
   ⟨areaIndex (2,5,7),true,(205141/1000000)⟩, ⟨areaIndex (4,7,9),true,(65483/500000)⟩, ⟨areaIndex (2,5,8),true,(35029/250000)⟩,
   ⟨areaIndex (1,5,8),true,(147951/1000000)⟩, ⟨areaIndex (4,8,9),true,(154713/1000000)⟩, ⟨areaIndex (2,3,7),true,(50371/500000)⟩,
   ⟨areaIndex (1,2,3),true,(14429/125000)⟩, ⟨areaIndex (0,1,9),true,(4183/31250)⟩, ⟨areaIndex (4,5,9),true,(85157/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 71,[492, 4, 470, 56, 10, 454, 31],⟨areaIndex (0,2,9),true,(2328/15625)⟩⟩, .regular ⟨.polynomial 51,[10, 440, 22, 455, 39, 61, 387],⟨areaIndex (1,4,7),true,(128479/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[60, 435, 468, 21, 483, 19, 42],⟨areaIndex (0,1,8),true,(22697/125000)⟩⟩, .regular ⟨.polynomial 53,[60, 436, 456, 22, 484, 15, 43],⟨areaIndex (0,2,8),true,(181767/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[60, 437, 441, 23, 485, 438, 44],⟨areaIndex (0,7,8),true,(58539/500000)⟩⟩, .regular ⟨.polynomial 54,[21, 439, 459, 52, 13, 16, 46],⟨areaIndex (3,4,7),true,(73243/500000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 439, 35, 53, 21, 440, 47],⟨areaIndex (3,7,8),true,(111517/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 488, 473],⟨areaIndex (0,1,4),true,(45947/125000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 489, 461],⟨areaIndex (0,2,4),true,(367767/1000000)⟩⟩, .regular ⟨.polynomial 69,[490, 4, 446],⟨areaIndex (0,4,7),true,(151539/500000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 487, 444],⟨areaIndex (0,5,9),true,(163081/500000)⟩⟩, .regular ⟨.polynomial 15,[479, 9, 5],⟨areaIndex (1,3,4),true,(73593/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(73593/200000)⟩, ⟨areaIndex (0,5,9),true,(163081/500000)⟩, ⟨areaIndex (0,4,7),true,(151539/500000)⟩,
   ⟨areaIndex (0,2,4),true,(367767/1000000)⟩, ⟨areaIndex (0,1,4),true,(45947/125000)⟩, ⟨areaIndex (3,7,8),true,(111517/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(73243/500000)⟩, ⟨areaIndex (0,7,8),true,(58539/500000)⟩, ⟨areaIndex (0,2,8),true,(181767/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(22697/125000)⟩, ⟨areaIndex (1,4,7),true,(128479/1000000)⟩, ⟨areaIndex (0,2,9),true,(2328/15625)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 57,[480, 39, 5],⟨areaIndex (1,3,8),true,(332079/1000000)⟩⟩, .regular ⟨.polynomial 16,[479, 19, 451],⟨areaIndex (1,4,5),true,(333951/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 16, 18],⟨areaIndex (1,4,9),true,(362131/1000000)⟩⟩, .regular ⟨.polynomial 18,[468, 20, 453],⟨areaIndex (2,4,5),true,(81529/250000)⟩⟩,
   .regular ⟨.polynomial 19,[470, 48, 20],⟨areaIndex (2,4,9),true,(355247/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 49, 451],⟨areaIndex (2,5,9),true,(214711/500000)⟩⟩,
   .regular ⟨.polynomial 60,[461, 11, 453],⟨areaIndex (3,5,7),true,(297517/1000000)⟩⟩, .regular ⟨.polynomial 61,[462, 19, 452],⟨areaIndex (3,5,9),true,(333829/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[458, 27, 453],⟨areaIndex (4,5,9),true,(340713/1000000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(126407/200000)⟩⟩,
   .regular ⟨.polynomial 23,[14],⟨areaIndex (1,3,4),false,(79053/125000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(168471/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(168471/250000)⟩, ⟨areaIndex (1,3,4),false,(79053/125000)⟩, ⟨areaIndex (0,1,4),false,(126407/200000)⟩,
   ⟨areaIndex (4,5,9),true,(340713/1000000)⟩, ⟨areaIndex (3,5,9),true,(333829/1000000)⟩, ⟨areaIndex (3,5,7),true,(297517/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(214711/500000)⟩, ⟨areaIndex (2,4,9),true,(355247/1000000)⟩, ⟨areaIndex (2,4,5),true,(81529/250000)⟩,
   ⟨areaIndex (1,4,9),true,(362131/1000000)⟩, ⟨areaIndex (1,4,5),true,(333951/1000000)⟩, ⟨areaIndex (1,3,8),true,(332079/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(644753/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(659287/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(285289/500000)⟩⟩, .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [16, 1] ⟨areaIndex (0,2,5),true,(57981/500000)⟩,
   .regular ⟨.polynomial 64,[37],⟨areaIndex (1,2,5),true,(14429/125000)⟩⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(168471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 496, 511, 27, 40, 457],⟨areaIndex (0,8,9),false,(150357/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 497, 512, 28, 511, 16],⟨areaIndex (4,8,9),true,(155403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[460, 472, 509, 517, 524, 41, 502],⟨areaIndex (1,2,7),true,(1913/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 465, 510, 28, 513, 1],⟨areaIndex (4,7,9),true,(8209/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 28, 32, 502, 504, 490, 17],⟨areaIndex (2,7,9),true,(32891/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[460, 16, 63, 503, 12, 21],⟨areaIndex (1,4,7),false,(70327/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(70327/200000)⟩, ⟨areaIndex (2,7,9),true,(32891/250000)⟩, ⟨areaIndex (4,7,9),true,(8209/62500)⟩,
   ⟨areaIndex (1,2,7),true,(1913/20000)⟩, ⟨areaIndex (4,8,9),true,(155403/1000000)⟩, ⟨areaIndex (0,8,9),false,(150357/250000)⟩,
   ⟨areaIndex (2,3,4),false,(168471/250000)⟩, ⟨areaIndex (1,2,5),true,(14429/125000)⟩, ⟨areaIndex (0,2,5),true,(57981/500000)⟩,
   ⟨areaIndex (4,5,9),false,(285289/500000)⟩, ⟨areaIndex (2,5,9),false,(659287/1000000)⟩, ⟨areaIndex (2,4,5),false,(644753/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[461, 17, 64, 504, 45, 56],⟨areaIndex (2,3,7),true,(100879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[461, 475, 43, 503, 4, 491, 40],⟨areaIndex (2,7,8),true,(105109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 32, 492, 1, 9, 59, 24],⟨areaIndex (1,5,7),true,(1163/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 33, 493, 2, 63, 26, 505],⟨areaIndex (1,7,8),true,(63989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[426, 21, 43, 3, 426],⟨areaIndex (3,5,7),false,(30049/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[63, 473, 6, 3, 13, 520, 30],⟨areaIndex (0,5,7),true,(2809/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 477, 35, 485, 51, 13, 9],⟨areaIndex (1,2,8),true,(102381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 478, 36, 486, 63, 46],⟨areaIndex (2,5,8),true,(17601/125000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 479],⟨areaIndex (1,3,5),true,(181957/250000)⟩⟩, .regular ⟨.polynomial 32,[7, 480],⟨areaIndex (2,3,5),true,(704959/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 523, 480],⟨areaIndex (0,5,9),true,(6529/20000)⟩⟩, .regular ⟨.polynomial 36,[45, 49, 13],⟨areaIndex (1,4,9),true,(362509/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(362509/1000000)⟩, ⟨areaIndex (0,5,9),true,(6529/20000)⟩, ⟨areaIndex (2,3,5),true,(704959/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(181957/250000)⟩, ⟨areaIndex (2,5,8),true,(17601/125000)⟩, ⟨areaIndex (1,2,8),true,(102381/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(2809/20000)⟩, ⟨areaIndex (3,5,7),false,(30049/50000)⟩, ⟨areaIndex (1,7,8),true,(63989/500000)⟩,
   ⟨areaIndex (1,5,7),true,(1163/5000)⟩, ⟨areaIndex (2,7,8),true,(105109/1000000)⟩, ⟨areaIndex (2,3,7),true,(100879/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 37,[9, 50, 482],⟨areaIndex (1,5,9),true,(214143/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 503, 43],⟨areaIndex (2,3,4),true,(68073/200000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 12, 43],⟨areaIndex (2,3,8),true,(63501/200000)⟩⟩, .regular ⟨.polynomial 40,[504, 7, 489],⟨areaIndex (2,4,5),true,(40851/125000)⟩⟩,
   .regular ⟨.polynomial 41,[506, 17, 18],⟨areaIndex (2,4,9),true,(88977/250000)⟩⟩, .regular ⟨.polynomial 42,[56, 18, 487],⟨areaIndex (2,5,9),true,(85941/200000)⟩⟩,
   .regular ⟨.polynomial 45,[492, 22, 487],⟨areaIndex (4,5,9),true,(341403/1000000)⟩⟩, .regular ⟨.polynomial 2,[547, 535, 47, 54, 485],⟨areaIndex (0,1,9),true,(67667/500000)⟩⟩,
   .regular ⟨.polynomial 47,[27, 512, 526, 10, 30],⟨areaIndex (1,2,3),true,(4629/40000)⟩⟩, .regular ⟨.polynomial 48,[0, 38, 525, 11, 482],⟨areaIndex (2,3,7),true,(100983/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[539, 10, 538, 524, 36],⟨areaIndex (4,8,9),true,(77729/500000)⟩⟩, .regular ⟨.polynomial 66,[14, 494, 20, 502, 18],⟨areaIndex (1,5,8),true,(148623/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(148623/1000000)⟩, ⟨areaIndex (4,8,9),true,(77729/500000)⟩, ⟨areaIndex (2,3,7),true,(100983/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4629/40000)⟩, ⟨areaIndex (0,1,9),true,(67667/500000)⟩, ⟨areaIndex (4,5,9),true,(341403/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(85941/200000)⟩, ⟨areaIndex (2,4,9),true,(88977/250000)⟩, ⟨areaIndex (2,4,5),true,(40851/125000)⟩,
   ⟨areaIndex (2,3,8),true,(63501/200000)⟩, ⟨areaIndex (2,3,4),true,(68073/200000)⟩, ⟨areaIndex (1,5,9),true,(214143/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 70,[14, 495, 63, 503, 19],⟨areaIndex (2,5,8),true,(28167/200000)⟩⟩, .regular ⟨.polynomial 9,[541, 493, 538, 2, 30],⟨areaIndex (4,7,9),true,(131353/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 530, 501, 5, 516, 17, 39],⟨areaIndex (2,5,7),true,(10307/50000)⟩⟩, .regular ⟨.polynomial 67,[43, 30, 9, 531, 519, 24, 449],⟨areaIndex (1,7,9),true,(51557/500000)⟩⟩,
   .regular ⟨.polynomial 72,[498, 55, 541, 12, 17, 518, 40],⟨areaIndex (0,5,7),true,(140907/1000000)⟩⟩, .regular ⟨.polynomial 49,[508, 12, 498, 15, 45, 518, 40],⟨areaIndex (3,8,9),true,(148583/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[558, 4, 536, 56, 10, 520, 30],⟨areaIndex (0,2,9),true,(15069/100000)⟩⟩, .regular ⟨.polynomial 51,[10, 506, 22, 521, 38, 61, 453],⟨areaIndex (1,4,7),true,(128869/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[60, 501, 534, 21, 549, 19, 41],⟨areaIndex (0,1,8),true,(11433/62500)⟩⟩, .regular ⟨.polynomial 53,[60, 502, 522, 22, 550, 15, 42],⟨areaIndex (0,2,8),true,(18319/100000)⟩⟩,
   .regular ⟨.polynomial 68,[60, 503, 507, 23, 551, 504, 43],⟨areaIndex (0,7,8),true,(58883/500000)⟩⟩, .regular ⟨.polynomial 54,[21, 505, 525, 51, 13, 16, 45],⟨areaIndex (3,4,7),true,(29479/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(29479/200000)⟩, ⟨areaIndex (0,7,8),true,(58883/500000)⟩, ⟨areaIndex (0,2,8),true,(18319/100000)⟩,
   ⟨areaIndex (0,1,8),true,(11433/62500)⟩, ⟨areaIndex (1,4,7),true,(128869/1000000)⟩, ⟨areaIndex (0,2,9),true,(15069/100000)⟩,
   ⟨areaIndex (3,8,9),true,(148583/1000000)⟩, ⟨areaIndex (0,5,7),true,(140907/1000000)⟩, ⟨areaIndex (1,7,9),true,(51557/500000)⟩,
   ⟨areaIndex (2,5,7),true,(10307/50000)⟩, ⟨areaIndex (4,7,9),true,(131353/1000000)⟩, ⟨areaIndex (2,5,8),true,(28167/200000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 55,[14, 505, 34, 52, 21, 506, 46],⟨areaIndex (3,7,8),true,(56127/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 554, 539],⟨areaIndex (0,1,4),true,(11529/31250)⟩⟩,
   .regular ⟨.polynomial 56,[4, 555, 527],⟨areaIndex (0,2,4),true,(36919/100000)⟩⟩, .regular ⟨.polynomial 69,[556, 4, 512],⟨areaIndex (0,4,7),true,(151883/500000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 553, 510],⟨areaIndex (0,5,9),true,(326907/1000000)⟩⟩, .regular ⟨.polynomial 15,[545, 9, 5],⟨areaIndex (1,3,4),true,(23079/62500)⟩⟩,
   .regular ⟨.polynomial 57,[546, 38, 5],⟨areaIndex (1,3,8),true,(20827/62500)⟩⟩, .regular ⟨.polynomial 16,[545, 19, 517],⟨areaIndex (1,4,5),true,(334623/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 16, 18],⟨areaIndex (1,4,9),true,(45417/125000)⟩⟩, .regular ⟨.polynomial 18,[534, 20, 519],⟨areaIndex (2,4,5),true,(65367/200000)⟩⟩,
   .regular ⟨.polynomial 19,[536, 47, 20],⟨areaIndex (2,4,9),true,(355917/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 48, 517],⟨areaIndex (2,5,9),true,(26919/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(26919/62500)⟩, ⟨areaIndex (2,4,9),true,(355917/1000000)⟩, ⟨areaIndex (2,4,5),true,(65367/200000)⟩,
   ⟨areaIndex (1,4,9),true,(45417/125000)⟩, ⟨areaIndex (1,4,5),true,(334623/1000000)⟩, ⟨areaIndex (1,3,8),true,(20827/62500)⟩,
   ⟨areaIndex (1,3,4),true,(23079/62500)⟩, ⟨areaIndex (0,5,9),true,(326907/1000000)⟩, ⟨areaIndex (0,4,7),true,(151883/500000)⟩,
   ⟨areaIndex (0,2,4),true,(36919/100000)⟩, ⟨areaIndex (0,1,4),true,(11529/31250)⟩, ⟨areaIndex (3,7,8),true,(56127/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 60,[527, 11, 519],⟨areaIndex (3,5,7),true,(149127/500000)⟩⟩, .regular ⟨.polynomial 61,[528, 19, 518],⟨areaIndex (3,5,9),true,(334583/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[524, 27, 519],⟨areaIndex (4,5,9),true,(170729/500000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(39421/62500)⟩⟩,
   .regular ⟨.polynomial 23,[14],⟨areaIndex (1,3,4),false,(19721/31250)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(134633/200000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(644083/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(329271/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(35581/62500)⟩⟩, .regular ⟨.polynomial 64,[36],⟨areaIndex (1,2,5),true,(4629/40000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (2,3,4),false,(134633/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 561, 576, 26, 39, 522],⟨areaIndex (0,8,9),false,(150159/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(150159/250000)⟩, ⟨areaIndex (2,3,4),false,(134633/200000)⟩, ⟨areaIndex (1,2,5),true,(4629/40000)⟩,
   ⟨areaIndex (4,5,9),false,(35581/62500)⟩, ⟨areaIndex (2,5,9),false,(329271/500000)⟩, ⟨areaIndex (2,4,5),false,(644083/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(134633/200000)⟩, ⟨areaIndex (1,3,4),false,(19721/31250)⟩, ⟨areaIndex (0,1,4),false,(39421/62500)⟩,
   ⟨areaIndex (4,5,9),true,(170729/500000)⟩, ⟨areaIndex (3,5,9),true,(334583/1000000)⟩, ⟨areaIndex (3,5,7),true,(149127/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 562, 577, 27, 576, 15],⟨areaIndex (4,8,9),true,(1559/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[525, 537, 574, 582, 589, 40, 567],⟨areaIndex (1,2,7),true,(23921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 530, 575, 27, 578, 1],⟨areaIndex (4,7,9),true,(26319/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 27, 31, 567, 569, 555, 16],⟨areaIndex (2,7,9),true,(26349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[525, 15, 61, 568, 43, 54],⟨areaIndex (2,3,7),true,(10107/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[525, 539, 41, 567, 3, 555, 38],⟨areaIndex (2,7,8),true,(52609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 30, 556, 1, 8, 57, 22],⟨areaIndex (1,5,7),true,(116577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 31, 557, 2, 60, 24, 569],⟨areaIndex (1,7,8),true,(64121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[490, 19, 41, 3, 490],⟨areaIndex (3,5,7),false,(59979/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[0, 540, 32, 548, 48, 11, 7],⟨areaIndex (1,2,8),true,(51271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 541, 33, 549, 60, 43],⟨areaIndex (2,5,8),true,(141269/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 542],⟨areaIndex (1,3,5),true,(182023/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(182023/250000)⟩, ⟨areaIndex (2,5,8),true,(141269/1000000)⟩, ⟨areaIndex (1,2,8),true,(51271/500000)⟩,
   ⟨areaIndex (3,5,7),false,(59979/100000)⟩, ⟨areaIndex (1,7,8),true,(64121/500000)⟩, ⟨areaIndex (1,5,7),true,(116577/500000)⟩,
   ⟨areaIndex (2,7,8),true,(52609/500000)⟩, ⟨areaIndex (2,3,7),true,(10107/100000)⟩, ⟨areaIndex (2,7,9),true,(26349/200000)⟩,
   ⟨areaIndex (4,7,9),true,(26319/200000)⟩, ⟨areaIndex (1,2,7),true,(23921/250000)⟩, ⟨areaIndex (4,8,9),true,(1559/10000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 32,[6, 543],⟨areaIndex (2,3,5),true,(176267/250000)⟩⟩, .regular ⟨.polynomial 36,[41, 45, 10],⟨areaIndex (1,4,9),true,(181789/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 46, 544],⟨areaIndex (1,5,9),true,(107317/250000)⟩⟩, .regular ⟨.polynomial 38,[10, 565, 39],⟨areaIndex (2,3,4),true,(68293/200000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 10, 39],⟨areaIndex (2,3,8),true,(159271/500000)⟩⟩, .regular ⟨.polynomial 40,[566, 6, 551],⟨areaIndex (2,4,5),true,(327269/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[568, 14, 15],⟨areaIndex (2,4,9),true,(17817/50000)⟩⟩, .regular ⟨.polynomial 42,[52, 15, 549],⟨areaIndex (2,5,9),true,(86177/200000)⟩⟩,
   .regular ⟨.polynomial 45,[554, 19, 549],⟨areaIndex (4,5,9),true,(3419/10000)⟩⟩, .regular ⟨.polynomial 2,[609, 597, 43, 50, 547],⟨areaIndex (0,1,9),true,(136273/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 574, 588, 9, 26],⟨areaIndex (1,2,3),true,(115913/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 34, 587, 10, 544],⟨areaIndex (2,3,7),true,(6321/62500)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(6321/62500)⟩, ⟨areaIndex (1,2,3),true,(115913/1000000)⟩, ⟨areaIndex (0,1,9),true,(136273/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(3419/10000)⟩, ⟨areaIndex (2,5,9),true,(86177/200000)⟩, ⟨areaIndex (2,4,9),true,(17817/50000)⟩,
   ⟨areaIndex (2,4,5),true,(327269/1000000)⟩, ⟨areaIndex (2,3,8),true,(159271/500000)⟩, ⟨areaIndex (2,3,4),true,(68293/200000)⟩,
   ⟨areaIndex (1,5,9),true,(107317/250000)⟩, ⟨areaIndex (1,4,9),true,(181789/500000)⟩, ⟨areaIndex (2,3,5),true,(176267/250000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 3,[601, 10, 600, 586, 32],⟨areaIndex (4,8,9),true,(4873/31250)⟩⟩, .regular ⟨.polynomial 66,[13, 556, 18, 564, 16],⟨areaIndex (1,5,8),true,(29809/200000)⟩⟩,
   .regular ⟨.polynomial 70,[13, 557, 59, 565, 17],⟨areaIndex (2,5,8),true,(70643/500000)⟩⟩, .regular ⟨.polynomial 9,[603, 555, 600, 2, 27],⟨areaIndex (4,7,9),true,(329/2500)⟩⟩,
   .regular ⟨.polynomial 10,[10, 592, 563, 5, 578, 16, 35],⟨areaIndex (2,5,7),true,(51693/250000)⟩⟩, .regular ⟨.polynomial 67,[39, 27, 9, 593, 581, 22, 511],⟨areaIndex (1,7,9),true,(12923/125000)⟩⟩,
   .regular ⟨.polynomial 72,[560, 51, 603, 12, 49, 580, 36],⟨areaIndex (0,5,7),true,(141381/1000000)⟩⟩, .regular ⟨.polynomial 49,[570, 12, 560, 15, 41, 580, 36],⟨areaIndex (3,8,9),true,(149067/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 567, 20, 582, 34, 56, 514],⟨areaIndex (1,4,7),true,(129117/1000000)⟩⟩, .regular ⟨.polynomial 52,[55, 562, 595, 52, 610, 18, 36],⟨areaIndex (0,1,8),true,(45949/250000)⟩⟩,
   .regular ⟨.polynomial 53,[55, 563, 583, 53, 611, 14, 37],⟨areaIndex (0,2,8),true,(184103/1000000)⟩⟩, .regular ⟨.polynomial 68,[55, 564, 568, 54, 612, 565, 38],⟨areaIndex (0,7,8),true,(59109/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(59109/500000)⟩, ⟨areaIndex (0,2,8),true,(184103/1000000)⟩, ⟨areaIndex (0,1,8),true,(45949/250000)⟩,
   ⟨areaIndex (1,4,7),true,(129117/1000000)⟩, ⟨areaIndex (3,8,9),true,(149067/1000000)⟩, ⟨areaIndex (0,5,7),true,(141381/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(12923/125000)⟩, ⟨areaIndex (2,5,7),true,(51693/250000)⟩, ⟨areaIndex (4,7,9),true,(329/2500)⟩,
   ⟨areaIndex (2,5,8),true,(70643/500000)⟩, ⟨areaIndex (1,5,8),true,(29809/200000)⟩, ⟨areaIndex (4,8,9),true,(4873/31250)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 54,[20, 566, 586, 46, 12, 15, 40],⟨areaIndex (3,4,7),true,(147979/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 566, 31, 47, 20, 567, 41],⟨areaIndex (3,7,8),true,(4509/40000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 615, 600],⟨areaIndex (0,1,4),true,(92449/250000)⟩⟩, .regular ⟨.polynomial 56,[4, 616, 588],⟨areaIndex (0,2,4),true,(370103/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[617, 4, 573],⟨areaIndex (0,4,7),true,(152109/500000)⟩⟩, .regular ⟨.polynomial 14,[10, 614, 571],⟨areaIndex (0,5,9),true,(327381/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[606, 9, 5],⟨areaIndex (1,3,4),true,(23131/62500)⟩⟩, .regular ⟨.polynomial 57,[607, 35, 5],⟨areaIndex (1,3,8),true,(333967/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 14, 16],⟨areaIndex (1,4,9),true,(364101/1000000)⟩⟩, .regular ⟨.polynomial 18,[594, 18, 579],⟨areaIndex (2,4,5),true,(163643/500000)⟩⟩,
   .regular ⟨.polynomial 19,[596, 42, 18],⟨areaIndex (2,4,9),true,(71269/200000)⟩⟩, .regular ⟨.polynomial 20,[18, 43, 577],⟨areaIndex (2,5,9),true,(431517/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(431517/1000000)⟩, ⟨areaIndex (2,4,9),true,(71269/200000)⟩, ⟨areaIndex (2,4,5),true,(163643/500000)⟩,
   ⟨areaIndex (1,4,9),true,(364101/1000000)⟩, ⟨areaIndex (1,3,8),true,(333967/1000000)⟩, ⟨areaIndex (1,3,4),true,(23131/62500)⟩,
   ⟨areaIndex (0,5,9),true,(327381/1000000)⟩, ⟨areaIndex (0,4,7),true,(152109/500000)⟩, ⟨areaIndex (0,2,4),true,(370103/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(92449/250000)⟩, ⟨areaIndex (3,7,8),true,(4509/40000)⟩, ⟨areaIndex (3,4,7),true,(147979/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 60,[587, 10, 579],⟨areaIndex (3,5,7),true,(11949/40000)⟩⟩, .regular ⟨.polynomial 61,[588, 17, 578],⟨areaIndex (3,5,9),true,(335067/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[584, 25, 579],⟨areaIndex (4,5,9),true,(21371/62500)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (0,1,4),false,(39369/62500)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(157551/250000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(336357/500000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(128731/200000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(41129/62500)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(568483/1000000)⟩⟩, .regular ⟨.polynomial 64,[34],⟨areaIndex (1,2,5),true,(115913/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (2,3,4),false,(336357/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 621, 636, 25, 37, 582],⟨areaIndex (0,8,9),false,(9377/15625)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(9377/15625)⟩, ⟨areaIndex (2,3,4),false,(336357/500000)⟩, ⟨areaIndex (1,2,5),true,(115913/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(568483/1000000)⟩, ⟨areaIndex (2,5,9),false,(41129/62500)⟩, ⟨areaIndex (2,4,5),false,(128731/200000)⟩,
   ⟨areaIndex (2,4,9),false,(336357/500000)⟩, ⟨areaIndex (1,3,4),false,(157551/250000)⟩, ⟨areaIndex (0,1,4),false,(39369/62500)⟩,
   ⟨areaIndex (4,5,9),true,(21371/62500)⟩, ⟨areaIndex (3,5,9),true,(335067/1000000)⟩, ⟨areaIndex (3,5,7),true,(11949/40000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 622, 637, 26, 636, 15],⟨areaIndex (4,8,9),true,(156219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[585, 597, 634, 642, 649, 38, 627],⟨areaIndex (1,2,7),true,(95707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 590, 635, 26, 638, 1],⟨areaIndex (4,7,9),true,(26351/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 26, 30, 627, 629, 615, 16],⟨areaIndex (2,7,9),true,(65931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[585, 15, 57, 628, 41, 51],⟨areaIndex (2,3,7),true,(12649/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[585, 599, 39, 627, 3, 615, 36],⟨areaIndex (2,7,8),true,(105287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 29, 616, 1, 56, 22, 628],⟨areaIndex (1,7,8),true,(128411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[549, 18, 38, 2, 549],⟨areaIndex (3,5,7),false,(149759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[0, 599, 30, 607, 55, 39],⟨areaIndex (2,5,8),true,(70781/500000)⟩⟩, .regular ⟨.polynomial 31,[2, 600],⟨areaIndex (1,3,5),true,(728261/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 601],⟨areaIndex (2,3,5),true,(705137/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 621, 34],⟨areaIndex (2,3,4),true,(342171/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(342171/1000000)⟩, ⟨areaIndex (2,3,5),true,(705137/1000000)⟩, ⟨areaIndex (1,3,5),true,(728261/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(70781/500000)⟩, ⟨areaIndex (3,5,7),false,(149759/250000)⟩, ⟨areaIndex (1,7,8),true,(128411/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(105287/1000000)⟩, ⟨areaIndex (2,3,7),true,(12649/125000)⟩, ⟨areaIndex (2,7,9),true,(65931/500000)⟩,
   ⟨areaIndex (4,7,9),true,(26351/200000)⟩, ⟨areaIndex (1,2,7),true,(95707/1000000)⟩, ⟨areaIndex (4,8,9),true,(156219/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 39,[7, 6, 34],⟨areaIndex (2,3,8),true,(79801/250000)⟩⟩, .regular ⟨.polynomial 40,[622, 4, 607],⟨areaIndex (2,4,5),true,(163781/500000)⟩⟩,
   .regular ⟨.polynomial 41,[624, 10, 11],⟨areaIndex (2,4,9),true,(356617/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 627, 641, 4, 19],⟨areaIndex (1,2,3),true,(116033/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 27, 640, 5, 597],⟨areaIndex (2,3,7),true,(50617/500000)⟩⟩, .regular ⟨.polynomial 72,[607, 37, 650, 3, 35, 627, 23],⟨areaIndex (0,5,7),true,(35427/250000)⟩⟩,
   .regular ⟨.polynomial 49,[617, 3, 607, 6, 28, 627, 23],⟨areaIndex (3,8,9),true,(74689/500000)⟩⟩, .regular ⟨.polynomial 68,[38, 608, 612, 37, 656, 609, 22],⟨areaIndex (0,7,8),true,(118539/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 609, 14, 30, 7, 610, 24],⟨areaIndex (3,7,8),true,(56513/500000)⟩⟩, .regular ⟨.polynomial 14,[3, 654, 611],⟨areaIndex (0,5,9),true,(81927/250000)⟩⟩,
   .regular ⟨.polynomial 73,[2, 655, 610],⟨areaIndex (0,8,9),true,(304539/1000000)⟩⟩, .regular ⟨.polynomial 60,[622, 2, 614],⟨areaIndex (3,5,7),true,(149513/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(149513/500000)⟩, ⟨areaIndex (0,8,9),true,(304539/1000000)⟩, ⟨areaIndex (0,5,9),true,(81927/250000)⟩,
   ⟨areaIndex (3,7,8),true,(56513/500000)⟩, ⟨areaIndex (0,7,8),true,(118539/1000000)⟩, ⟨areaIndex (3,8,9),true,(74689/500000)⟩,
   ⟨areaIndex (0,5,7),true,(35427/250000)⟩, ⟨areaIndex (2,3,7),true,(50617/500000)⟩, ⟨areaIndex (1,2,3),true,(116033/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(356617/1000000)⟩, ⟨areaIndex (2,4,5),true,(163781/500000)⟩, ⟨areaIndex (2,3,8),true,(79801/250000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 61,[623, 5, 613],⟨areaIndex (3,5,9),true,(167689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[609, 621, 658, 666, 673, 9, 651],⟨areaIndex (1,2,7),true,(95721/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(95721/1000000)⟩, ⟨areaIndex (3,5,9),true,(167689/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(81927/250000)⟩, ⟨areaIndex (0,8,9),true,(304539/1000000)⟩, ⟨areaIndex (1,2,7),true,(95721/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(728261/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(149513/500000)⟩,
   ⟨areaIndex (3,5,9),true,(167689/500000)⟩]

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
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppmStage0
