module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168073/250000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((471203/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((17837/62500),(907/1000)), ((12337/100000),(337221/500000)), ((21133/200000),(758581/1000000)), ((212201/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(9353/15625))]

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
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(4912362639/6250000000)⟩,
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4912362639/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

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
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 62, 57],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 62, 17],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 63, 58],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 2,[75, 63, 73, 70, 13],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 3,[65, 49, 64, 50, 15],⟨areaIndex (4,8,9),true,(115129/1000000)⟩⟩, .regular ⟨.polynomial 4,[54, 18, 49, 28, 5],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[45, 19, 37, 29, 6],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 6,[69, 21, 64, 26, 6],⟨areaIndex (0,5,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 7,[69, 49, 64, 54, 5],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 41, 69, 59, 12],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 9,[70, 22, 67, 5, 8],⟨areaIndex (4,7,9),true,(54203/500000)⟩⟩, .regular ⟨.polynomial 10,[46, 59, 30, 66, 45, 60, 17],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(130197/1000000)⟩, ⟨areaIndex (4,7,9),true,(54203/500000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (0,5,7),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(111151/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (4,8,9),true,(115129/1000000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[66, 36, 46, 61, 64, 40, 14],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩, .regular ⟨.polynomial 12,[4, 74, 59],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 71, 3],⟨areaIndex (0,4,7),false,(678731/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 72, 29],⟨areaIndex (0,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 3, 43],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩, .regular ⟨.polynomial 16,[63, 11, 35],⟨areaIndex (1,4,5),true,(297151/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 60, 7],⟨areaIndex (1,4,9),true,(9503/31250)⟩⟩, .regular ⟨.polynomial 18,[52, 12, 37],⟨areaIndex (2,4,5),true,(297151/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 50, 9],⟨areaIndex (2,4,9),true,(147203/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 51, 35],⟨areaIndex (2,5,9),true,(316197/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[40, 17, 35],⟨areaIndex (4,5,9),true,(301129/1000000)⟩⟩, .regular ⟨.polynomial 22,[89],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(301129/1000000)⟩, ⟨areaIndex (2,5,9),true,(316197/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(147203/500000)⟩, ⟨areaIndex (2,4,5),true,(297151/1000000)⟩, ⟨areaIndex (1,4,9),true,(9503/31250)⟩,
   ⟨areaIndex (1,4,5),true,(297151/1000000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (0,5,9),true,(144063/500000)⟩,
   ⟨areaIndex (0,4,7),false,(678731/1000000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[95],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩,
   .regular ⟨.polynomial 23,[12],⟨areaIndex (1,3,4),false,(355937/500000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(702849/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(352797/500000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,5,9),false,(698871/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(683803/1000000)⟩⟩, .regular ⟨.polynomial 26,[59],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 27 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [18, 17] ⟨areaIndex (0,1,7),true,(48481/500000)⟩, .regular ⟨.polynomial 28,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[73],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[15],⟨areaIndex (2,3,4),false,(702849/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(702849/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,1,7),true,(48481/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(683803/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(698871/1000000)⟩, ⟨areaIndex (2,4,5),false,(352797/500000)⟩, ⟨areaIndex (2,4,9),false,(702849/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(355937/500000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[12, 84, 101, 3, 10, 11],⟨areaIndex (0,4,7),false,(626751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[11, 83, 98, 28, 33, 44],⟨areaIndex (0,8,9),false,(636571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[12, 84, 99, 29, 14, 11],⟨areaIndex (1,3,8),false,(625423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[13, 85, 100, 30, 99, 20],⟨areaIndex (4,8,9),true,(26099/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 57, 98, 101, 103, 65, 60],⟨areaIndex (3,8,9),true,(120599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 53, 98, 99, 107, 67, 66],⟨areaIndex (3,4,7),true,(120173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 54, 99, 100, 102, 2],⟨areaIndex (4,7,9),true,(60227/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 64, 86, 91, 93, 79, 72],⟨areaIndex (2,7,9),true,(60329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[48, 62, 38, 90, 96, 78, 32],⟨areaIndex (2,7,8),true,(24231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 3, 79, 83, 117, 116, 31],⟨areaIndex (0,1,7),true,(14343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 4, 80, 84, 99, 95, 28],⟨areaIndex (1,5,7),true,(12471/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 5, 81, 85, 98, 94, 93],⟨areaIndex (1,7,8),true,(117611/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(117611/1000000)⟩, ⟨areaIndex (1,5,7),true,(12471/62500)⟩, ⟨areaIndex (0,1,7),true,(14343/100000)⟩,
   ⟨areaIndex (2,7,8),true,(24231/250000)⟩, ⟨areaIndex (2,7,9),true,(60329/500000)⟩, ⟨areaIndex (4,7,9),true,(60227/500000)⟩,
   ⟨areaIndex (3,4,7),true,(120173/1000000)⟩, ⟨areaIndex (3,8,9),true,(120599/1000000)⟩, ⟨areaIndex (4,8,9),true,(26099/200000)⟩,
   ⟨areaIndex (1,3,8),false,(625423/1000000)⟩, ⟨areaIndex (0,8,9),false,(636571/1000000)⟩, ⟨areaIndex (0,4,7),false,(626751/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 6, 82, 86, 87, 28],⟨areaIndex (2,5,7),true,(131147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 7, 83, 87, 20, 14],⟨areaIndex (4,5,7),false,(279679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[16, 73, 43, 87, 51, 20],⟨areaIndex (2,8,9),false,(120429/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 63, 7, 6, 119, 110, 35],⟨areaIndex (0,5,7),true,(15551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 64, 8, 7, 92, 78, 77],⟨areaIndex (3,4,7),true,(121727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[21, 66, 12, 76, 92, 31],⟨areaIndex (2,5,8),true,(59677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 69, 71, 72, 40, 123, 8],⟨areaIndex (0,1,8),true,(66913/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 70, 72, 73, 80, 77, 75],⟨areaIndex (3,8,9),true,(30981/250000)⟩⟩,
   .support 30 ⟨areaIndex (0,4,9), areaIndex (2,4,9), areaIndex (0,2,4), (20164/15625)⟩ [116, 28] ⟨areaIndex (0,2,4),true,(316023/1000000)⟩, .regular ⟨.polynomial 31,[9, 72],⟨areaIndex (1,3,5),true,(717461/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 73],⟨areaIndex (2,3,5),true,(348387/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 124, 107],⟨areaIndex (0,1,3),true,(32943/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(32943/100000)⟩, ⟨areaIndex (2,3,5),true,(348387/500000)⟩, ⟨areaIndex (1,3,5),true,(717461/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(316023/1000000)⟩, ⟨areaIndex (3,8,9),true,(30981/250000)⟩, ⟨areaIndex (0,1,8),true,(66913/500000)⟩,
   ⟨areaIndex (2,5,8),true,(59677/500000)⟩, ⟨areaIndex (3,4,7),true,(121727/1000000)⟩, ⟨areaIndex (0,5,7),true,(15551/125000)⟩,
   ⟨areaIndex (2,8,9),false,(120429/200000)⟩, ⟨areaIndex (4,5,7),false,(279679/500000)⟩, ⟨areaIndex (2,5,7),true,(131147/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[5, 121, 106],⟨areaIndex (0,1,4),true,(159913/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 118, 75],⟨areaIndex (0,5,9),true,(38801/125000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 104, 19],⟨areaIndex (1,4,9),true,(19759/62500)⟩⟩, .regular ⟨.polynomial 37,[16, 105, 77],⟨areaIndex (1,5,9),true,(6024/15625)⟩⟩,
   .regular ⟨.polynomial 38,[102, 98, 11],⟨areaIndex (2,3,4),true,(307727/1000000)⟩⟩, .regular ⟨.polynomial 39,[103, 20, 86],⟨areaIndex (2,3,8),true,(70731/250000)⟩⟩,
   .regular ⟨.polynomial 40,[99, 12, 84],⟨areaIndex (2,4,5),true,(152677/500000)⟩⟩, .regular ⟨.polynomial 41,[101, 23, 24],⟨areaIndex (2,4,9),true,(10441/31250)⟩⟩,
   .regular ⟨.polynomial 42,[19, 24, 82],⟨areaIndex (2,5,9),true,(68961/200000)⟩⟩, .regular ⟨.polynomial 43,[24, 25, 81],⟨areaIndex (2,8,9),true,(155291/500000)⟩⟩,
   .regular ⟨.polynomial 44,[93, 14, 83],⟨areaIndex (3,5,9),true,(77481/250000)⟩⟩, .regular ⟨.polynomial 45,[89, 31, 84],⟨areaIndex (4,5,9),true,(63299/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(63299/200000)⟩, ⟨areaIndex (3,5,9),true,(77481/250000)⟩, ⟨areaIndex (2,8,9),true,(155291/500000)⟩,
   ⟨areaIndex (2,5,9),true,(68961/200000)⟩, ⟨areaIndex (2,4,9),true,(10441/31250)⟩, ⟨areaIndex (2,4,5),true,(152677/500000)⟩,
   ⟨areaIndex (2,3,8),true,(70731/250000)⟩, ⟨areaIndex (2,3,4),true,(307727/1000000)⟩, ⟨areaIndex (1,5,9),true,(6024/15625)⟩,
   ⟨areaIndex (1,4,9),true,(19759/62500)⟩, ⟨areaIndex (0,5,9),true,(38801/125000)⟩, ⟨areaIndex (0,1,4),true,(159913/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[144, 132, 11, 62, 82],⟨areaIndex (0,1,9),true,(111011/1000000)⟩⟩, .regular ⟨.polynomial 46,[145, 15, 142, 128, 49],⟨areaIndex (1,2,5),true,(104539/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 110, 124, 15, 44],⟨areaIndex (1,2,3),true,(13329/125000)⟩⟩, .regular ⟨.polynomial 48,[0, 99, 123, 16, 80],⟨areaIndex (2,3,7),true,(1492/15625)⟩⟩,
   .regular ⟨.polynomial 3,[137, 13, 136, 122, 50],⟨areaIndex (4,8,9),true,(13207/100000)⟩⟩, .regular ⟨.polynomial 4,[19, 90, 13, 100, 45],⟨areaIndex (1,5,8),true,(65159/500000)⟩⟩,
   .regular ⟨.polynomial 5,[19, 91, 9, 101, 46],⟨areaIndex (2,5,8),true,(61531/500000)⟩⟩, .regular ⟨.polynomial 9,[139, 91, 136, 2, 41],⟨areaIndex (4,7,9),true,(30171/250000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 128, 99, 5, 114, 22, 53],⟨areaIndex (2,5,7),true,(175413/1000000)⟩⟩, .regular ⟨.polynomial 49,[104, 13, 94, 16, 10, 114, 52],⟨areaIndex (3,8,9),true,(62723/500000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 38, 142, 134, 9, 116, 85],⟨areaIndex (0,2,7),true,(7929/62500)⟩⟩, .regular ⟨.polynomial 51,[8, 102, 25, 117, 9, 30, 49],⟨areaIndex (1,4,7),true,(30099/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(30099/250000)⟩, ⟨areaIndex (0,2,7),true,(7929/62500)⟩, ⟨areaIndex (3,8,9),true,(62723/500000)⟩,
   ⟨areaIndex (2,5,7),true,(175413/1000000)⟩, ⟨areaIndex (4,7,9),true,(30171/250000)⟩, ⟨areaIndex (2,5,8),true,(61531/500000)⟩,
   ⟨areaIndex (1,5,8),true,(65159/500000)⟩, ⟨areaIndex (4,8,9),true,(13207/100000)⟩, ⟨areaIndex (2,3,7),true,(1492/15625)⟩,
   ⟨areaIndex (1,2,3),true,(13329/125000)⟩, ⟨areaIndex (1,2,5),true,(104539/1000000)⟩, ⟨areaIndex (0,1,9),true,(111011/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[23, 97, 130, 22, 145, 20, 53],⟨areaIndex (0,1,8),true,(34537/250000)⟩⟩, .regular ⟨.polynomial 53,[28, 98, 118, 23, 146, 16, 54],⟨areaIndex (0,2,8),true,(33023/250000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 100, 120, 15, 10, 14, 56],⟨areaIndex (3,4,7),true,(25087/200000)⟩⟩, .regular ⟨.polynomial 55,[11, 100, 42, 16, 21, 101, 57],⟨areaIndex (3,7,8),true,(46669/500000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 149, 134],⟨areaIndex (0,1,4),true,(81037/250000)⟩⟩, .regular ⟨.polynomial 56,[3, 150, 122],⟨areaIndex (0,2,4),true,(79523/250000)⟩⟩,
   .regular ⟨.polynomial 15,[138, 6, 3],⟨areaIndex (1,3,4),true,(338831/1000000)⟩⟩, .regular ⟨.polynomial 57,[139, 43, 3],⟨areaIndex (1,3,8),true,(303949/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[138, 14, 110],⟨areaIndex (1,4,5),true,(158159/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 135, 13],⟨areaIndex (1,4,9),true,(1044/3125)⟩⟩,
   .regular ⟨.polynomial 58,[18, 128, 7],⟨areaIndex (2,3,4),true,(313923/1000000)⟩⟩, .regular ⟨.polynomial 59,[19, 50, 7],⟨areaIndex (2,3,8),true,(1143/4000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(1143/4000)⟩, ⟨areaIndex (2,3,4),true,(313923/1000000)⟩, ⟨areaIndex (1,4,9),true,(1044/3125)⟩,
   ⟨areaIndex (1,4,5),true,(158159/500000)⟩, ⟨areaIndex (1,3,8),true,(303949/1000000)⟩, ⟨areaIndex (1,3,4),true,(338831/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(79523/250000)⟩, ⟨areaIndex (0,1,4),true,(81037/250000)⟩, ⟨areaIndex (3,7,8),true,(46669/500000)⟩,
   ⟨areaIndex (3,4,7),true,(25087/200000)⟩, ⟨areaIndex (0,2,8),true,(33023/250000)⟩, ⟨areaIndex (0,1,8),true,(34537/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[129, 17, 114],⟨areaIndex (2,4,5),true,(154531/500000)⟩⟩, .regular ⟨.polynomial 19,[131, 53, 17],⟨areaIndex (2,4,9),true,(167171/500000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 54, 112],⟨areaIndex (2,5,9),true,(389071/1000000)⟩⟩, .regular ⟨.polynomial 60,[122, 11, 114],⟨areaIndex (3,5,7),true,(139669/500000)⟩⟩,
   .regular ⟨.polynomial 61,[123, 18, 113],⟨areaIndex (3,5,9),true,(155723/500000)⟩⟩, .regular ⟨.polynomial 21,[119, 24, 114],⟨areaIndex (4,5,9),true,(31807/100000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (0,1,4),false,(661169/1000000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (1,3,4),false,(168963/250000)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(332829/500000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(68193/100000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (4,5,9),false,(610929/1000000)⟩⟩, .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [45, 1] ⟨areaIndex (0,2,5),true,(10349/100000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(10349/100000)⟩, ⟨areaIndex (4,5,9),false,(610929/1000000)⟩, ⟨areaIndex (2,5,9),false,(68193/100000)⟩,
   ⟨areaIndex (2,4,5),false,(332829/500000)⟩, ⟨areaIndex (1,3,4),false,(168963/250000)⟩, ⟨areaIndex (0,1,4),false,(661169/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(31807/100000)⟩, ⟨areaIndex (3,5,9),true,(155723/500000)⟩, ⟨areaIndex (3,5,7),true,(139669/500000)⟩,
   ⟨areaIndex (2,5,9),true,(389071/1000000)⟩, ⟨areaIndex (2,4,9),true,(167171/500000)⟩, ⟨areaIndex (2,4,5),true,(154531/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 63 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [38, 70] ⟨areaIndex (0,2,9),true,(117319/1000000)⟩, .regular ⟨.polynomial 64,[34],⟨areaIndex (1,2,5),true,(13329/125000)⟩⟩,
   .regular ⟨.polynomial 28,[51],⟨areaIndex (3,4,5),false,(151613/500000)⟩⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (2,3,4),false,(345469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 158, 173, 27, 39, 119],⟨areaIndex (0,8,9),false,(616923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 159, 174, 28, 173, 19],⟨areaIndex (4,8,9),true,(144609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[123, 137, 173, 178, 186, 39, 4],⟨areaIndex (1,2,8),true,(2397/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[123, 135, 172, 180, 187, 40, 165],⟨areaIndex (1,2,7),true,(9461/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 128, 173, 174, 176, 2],⟨areaIndex (4,7,9),true,(63209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 30, 33, 165, 167, 153, 19],⟨areaIndex (2,7,9),true,(126209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[123, 18, 71, 166, 43, 59],⟨areaIndex (2,3,7),true,(3821/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[123, 137, 41, 165, 3, 153, 38],⟨areaIndex (2,7,8),true,(101863/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(101863/1000000)⟩, ⟨areaIndex (2,3,7),true,(3821/40000)⟩, ⟨areaIndex (2,7,9),true,(126209/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(63209/500000)⟩, ⟨areaIndex (1,2,7),true,(9461/100000)⟩, ⟨areaIndex (1,2,8),true,(2397/25000)⟩,
   ⟨areaIndex (4,8,9),true,(144609/1000000)⟩, ⟨areaIndex (0,8,9),false,(616923/1000000)⟩, ⟨areaIndex (2,3,4),false,(345469/500000)⟩,
   ⟨areaIndex (3,4,5),false,(151613/500000)⟩, ⟨areaIndex (1,2,5),true,(13329/125000)⟩, ⟨areaIndex (0,2,9),true,(117319/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 33, 154, 1, 192, 60, 31],⟨areaIndex (0,1,7),true,(7839/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 34, 155, 2, 11, 63, 28],⟨areaIndex (1,5,7),true,(217839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 35, 156, 3, 7, 30, 168],⟨areaIndex (1,7,8),true,(30479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 36, 157, 4, 18, 12],⟨areaIndex (4,5,7),false,(104969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[90, 24, 43, 5, 90],⟨areaIndex (3,5,7),false,(318031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[91, 148, 46, 29, 126, 19],⟨areaIndex (2,8,9),false,(293277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 138, 8, 6, 18, 185, 64],⟨areaIndex (0,5,7),true,(132419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 139, 9, 7, 32, 153, 152],⟨areaIndex (3,4,7),true,(32007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 143, 40, 151, 53, 18, 12],⟨areaIndex (1,2,8),true,(98131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[97, 142, 47, 152, 70, 30],⟨areaIndex (2,5,8),true,(32073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 145, 147, 148, 41, 199, 9],⟨areaIndex (0,1,8),true,(145259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 146, 148, 149, 41, 23, 48],⟨areaIndex (0,2,8),true,(72829/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72829/500000)⟩, ⟨areaIndex (0,1,8),true,(145259/1000000)⟩, ⟨areaIndex (2,5,8),true,(32073/250000)⟩,
   ⟨areaIndex (1,2,8),true,(98131/1000000)⟩, ⟨areaIndex (3,4,7),true,(32007/250000)⟩, ⟨areaIndex (0,5,7),true,(132419/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(293277/500000)⟩, ⟨areaIndex (3,5,7),false,(318031/500000)⟩, ⟨areaIndex (4,5,7),false,(104969/200000)⟩,
   ⟨areaIndex (1,7,8),true,(30479/250000)⟩, ⟨areaIndex (1,5,7),true,(217839/1000000)⟩, ⟨areaIndex (0,1,7),true,(7839/50000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 147, 149, 150, 157, 31, 152],⟨areaIndex (3,8,9),true,(131707/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 148],⟨areaIndex (1,3,5),true,(360883/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 149],⟨areaIndex (2,3,5),true,(701713/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 196, 181],⟨areaIndex (0,1,4),true,(331259/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 197, 169],⟨areaIndex (0,2,4),true,(165829/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 194, 151],⟨areaIndex (0,5,9),true,(318419/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[54, 180, 21],⟨areaIndex (1,4,9),true,(169907/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 181, 153],⟨areaIndex (1,5,9),true,(403839/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 174, 12],⟨areaIndex (2,3,4),true,(316553/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 21, 53],⟨areaIndex (2,3,8),true,(145363/500000)⟩⟩,
   .regular ⟨.polynomial 40,[175, 12, 160],⟨areaIndex (2,4,5),true,(78573/250000)⟩⟩, .regular ⟨.polynomial 41,[177, 25, 26],⟨areaIndex (2,4,9),true,(345627/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(345627/1000000)⟩, ⟨areaIndex (2,4,5),true,(78573/250000)⟩, ⟨areaIndex (2,3,8),true,(145363/500000)⟩,
   ⟨areaIndex (2,3,4),true,(316553/1000000)⟩, ⟨areaIndex (1,5,9),true,(403839/1000000)⟩, ⟨areaIndex (1,4,9),true,(169907/500000)⟩,
   ⟨areaIndex (0,5,9),true,(318419/1000000)⟩, ⟨areaIndex (0,2,4),true,(165829/500000)⟩, ⟨areaIndex (0,1,4),true,(331259/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(701713/1000000)⟩, ⟨areaIndex (1,3,5),true,(360883/500000)⟩, ⟨areaIndex (3,8,9),true,(131707/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[63, 26, 158],⟨areaIndex (2,5,9),true,(197311/500000)⟩⟩, .regular ⟨.polynomial 43,[25, 27, 157],⟨areaIndex (2,8,9),true,(20067/62500)⟩⟩,
   .regular ⟨.polynomial 44,[169, 13, 159],⟨areaIndex (3,5,9),true,(317707/1000000)⟩⟩, .regular ⟨.polynomial 45,[165, 33, 160],⟨areaIndex (4,5,9),true,(330609/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[220, 208, 12, 39, 158],⟨areaIndex (0,1,9),true,(23459/200000)⟩⟩, .regular ⟨.polynomial 46,[221, 15, 218, 74, 125],⟨areaIndex (1,2,5),true,(106853/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 186, 200, 15, 44],⟨areaIndex (1,2,3),true,(11027/100000)⟩⟩, .regular ⟨.polynomial 48,[0, 51, 199, 16, 156],⟨areaIndex (2,3,7),true,(19403/200000)⟩⟩,
   .regular ⟨.polynomial 3,[213, 13, 212, 198, 49],⟨areaIndex (4,8,9),true,(18177/125000)⟩⟩, .regular ⟨.polynomial 66,[19, 168, 31, 176, 28],⟨areaIndex (1,5,8),true,(137381/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[19, 167, 9, 177, 122],⟨areaIndex (2,5,8),true,(129531/1000000)⟩⟩, .regular ⟨.polynomial 9,[215, 167, 212, 2, 42],⟨areaIndex (4,7,9),true,(6327/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(6327/50000)⟩, ⟨areaIndex (2,5,8),true,(129531/1000000)⟩, ⟨areaIndex (1,5,8),true,(137381/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(18177/125000)⟩, ⟨areaIndex (2,3,7),true,(19403/200000)⟩, ⟨areaIndex (1,2,3),true,(11027/100000)⟩,
   ⟨areaIndex (1,2,5),true,(106853/1000000)⟩, ⟨areaIndex (0,1,9),true,(23459/200000)⟩, ⟨areaIndex (4,5,9),true,(330609/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(317707/1000000)⟩, ⟨areaIndex (2,8,9),true,(20067/62500)⟩, ⟨areaIndex (2,5,9),true,(197311/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 10,[13, 204, 175, 5, 190, 22, 52],⟨areaIndex (2,5,7),true,(94043/500000)⟩⟩, .regular ⟨.polynomial 67,[10, 41, 12, 205, 193, 35, 123],⟨areaIndex (1,7,9),true,(95939/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[181, 14, 171, 17, 11, 191, 53],⟨areaIndex (3,8,9),true,(136901/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 178, 25, 193, 9, 31, 125],⟨areaIndex (1,4,7),true,(123009/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[24, 173, 206, 22, 221, 20, 53],⟨areaIndex (0,1,8),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 174, 194, 23, 222, 16, 54],⟨areaIndex (0,2,8),true,(159031/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[224, 175, 179, 24, 223, 176, 55],⟨areaIndex (0,7,8),true,(1051/10000)⟩⟩, .regular ⟨.polynomial 54,[22, 177, 197, 16, 11, 15, 57],⟨areaIndex (3,4,7),true,(133533/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[12, 177, 44, 17, 22, 178, 58],⟨areaIndex (3,7,8),true,(6271/62500)⟩⟩, .regular ⟨.polynomial 12,[4, 226, 211],⟨areaIndex (0,1,4),true,(346373/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 227, 199],⟨areaIndex (0,2,4),true,(345031/1000000)⟩⟩, .regular ⟨.polynomial 69,[228, 4, 184],⟨areaIndex (0,4,7),true,(2911/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(2911/10000)⟩, ⟨areaIndex (0,2,4),true,(345031/1000000)⟩, ⟨areaIndex (0,1,4),true,(346373/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(6271/62500)⟩, ⟨areaIndex (3,4,7),true,(133533/1000000)⟩, ⟨areaIndex (0,7,8),true,(1051/10000)⟩,
   ⟨areaIndex (0,2,8),true,(159031/1000000)⟩, ⟨areaIndex (0,1,8),true,(160373/1000000)⟩, ⟨areaIndex (1,4,7),true,(123009/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(136901/1000000)⟩, ⟨areaIndex (1,7,9),true,(95939/1000000)⟩, ⟨areaIndex (2,5,7),true,(94043/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[216, 8, 4],⟨areaIndex (1,3,4),true,(174771/500000)⟩⟩, .regular ⟨.polynomial 57,[217, 46, 4],⟨areaIndex (1,3,8),true,(78813/250000)⟩⟩,
   .regular ⟨.polynomial 16,[216, 16, 188],⟨areaIndex (1,4,5),true,(323381/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 13, 15],⟨areaIndex (1,4,9),true,(21593/62500)⟩⟩,
   .regular ⟨.polynomial 59,[20, 52, 7],⟨areaIndex (2,3,8),true,(149607/500000)⟩⟩, .regular ⟨.polynomial 18,[206, 18, 191],⟨areaIndex (2,4,5),true,(315531/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[208, 56, 18],⟨areaIndex (2,4,9),true,(345749/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 57, 189],⟨areaIndex (2,5,9),true,(81459/200000)⟩⟩,
   .regular ⟨.polynomial 60,[199, 11, 191],⟨areaIndex (3,5,7),true,(4474/15625)⟩⟩, .regular ⟨.polynomial 61,[200, 18, 190],⟨areaIndex (3,5,9),true,(322901/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[196, 25, 191],⟨areaIndex (4,5,9),true,(41427/125000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,4),false,(325229/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(325229/500000)⟩, ⟨areaIndex (4,5,9),true,(41427/125000)⟩, ⟨areaIndex (3,5,9),true,(322901/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4474/15625)⟩, ⟨areaIndex (2,5,9),true,(81459/200000)⟩, ⟨areaIndex (2,4,9),true,(345749/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(315531/1000000)⟩, ⟨areaIndex (2,3,8),true,(149607/500000)⟩, ⟨areaIndex (1,4,9),true,(21593/62500)⟩,
   ⟨areaIndex (1,4,5),true,(323381/1000000)⟩, ⟨areaIndex (1,3,8),true,(78813/250000)⟩, ⟨areaIndex (1,3,4),true,(174771/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[14],⟨areaIndex (1,3,4),false,(653627/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(654251/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(83573/125000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (4,5,9),false,(118541/200000)⟩⟩,
   .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [46, 1] ⟨areaIndex (0,2,5),true,(22063/200000)⟩, .support 63 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [39, 72] ⟨areaIndex (0,2,9),true,(15931/125000)⟩,
   .regular ⟨.polynomial 64,[35],⟨areaIndex (1,2,5),true,(11027/100000)⟩⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(684469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 234, 249, 27, 39, 195],⟨areaIndex (0,8,9),false,(61169/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 235, 250, 28, 249, 17],⟨areaIndex (4,8,9),true,(74311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[198, 210, 247, 255, 262, 39, 240],⟨areaIndex (1,2,7),true,(297/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 203, 248, 28, 251, 1],⟨areaIndex (4,7,9),true,(12811/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(12811/100000)⟩, ⟨areaIndex (1,2,7),true,(297/3125)⟩, ⟨areaIndex (4,8,9),true,(74311/500000)⟩,
   ⟨areaIndex (0,8,9),false,(61169/100000)⟩, ⟨areaIndex (2,3,4),false,(684469/1000000)⟩, ⟨areaIndex (1,2,5),true,(11027/100000)⟩,
   ⟨areaIndex (0,2,9),true,(15931/125000)⟩, ⟨areaIndex (0,2,5),true,(22063/200000)⟩, ⟨areaIndex (4,5,9),false,(118541/200000)⟩,
   ⟨areaIndex (2,5,9),false,(83573/125000)⟩, ⟨areaIndex (2,4,5),false,(654251/1000000)⟩, ⟨areaIndex (1,3,4),false,(653627/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 28, 32, 240, 242, 228, 17],⟨areaIndex (2,7,9),true,(128961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[198, 16, 71, 241, 12, 22],⟨areaIndex (1,4,7),false,(372849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[199, 17, 72, 242, 43, 59],⟨areaIndex (2,3,7),true,(48897/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[199, 213, 41, 241, 4, 229, 38],⟨areaIndex (2,7,8),true,(51623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 32, 230, 1, 9, 62, 25],⟨areaIndex (1,5,7),true,(223803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 33, 231, 2, 68, 27, 243],⟨areaIndex (1,7,8),true,(62099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[164, 21, 41, 3, 164],⟨areaIndex (3,5,7),false,(1941/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[165, 222, 44, 26, 200, 16],⟨areaIndex (2,8,9),false,(71893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 212, 7, 4, 15, 259, 62],⟨areaIndex (0,5,7),true,(27253/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 216, 36, 224, 50, 14, 10],⟨areaIndex (1,2,8),true,(4989/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 217, 37, 225, 67, 45],⟨areaIndex (2,5,8),true,(133229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[171, 216, 44, 226, 204, 20],⟨areaIndex (2,8,9),false,(569003/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(569003/1000000)⟩, ⟨areaIndex (2,5,8),true,(133229/1000000)⟩, ⟨areaIndex (1,2,8),true,(4989/50000)⟩,
   ⟨areaIndex (0,5,7),true,(27253/200000)⟩, ⟨areaIndex (2,8,9),false,(71893/125000)⟩, ⟨areaIndex (3,5,7),false,(1941/3125)⟩,
   ⟨areaIndex (1,7,8),true,(62099/500000)⟩, ⟨areaIndex (1,5,7),true,(223803/1000000)⟩, ⟨areaIndex (2,7,8),true,(51623/500000)⟩,
   ⟨areaIndex (2,3,7),true,(48897/500000)⟩, ⟨areaIndex (1,4,7),false,(372849/1000000)⟩, ⟨areaIndex (2,7,9),true,(128961/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[6, 219],⟨areaIndex (1,3,5),true,(45253/62500)⟩⟩, .regular ⟨.polynomial 32,[9, 220],⟨areaIndex (2,3,5),true,(87887/125000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 263, 220],⟨areaIndex (0,5,9),true,(64453/200000)⟩⟩, .regular ⟨.polynomial 36,[47, 49, 15],⟨areaIndex (1,4,9),true,(173529/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 50, 222],⟨areaIndex (1,5,9),true,(206371/500000)⟩⟩, .regular ⟨.polynomial 38,[14, 243, 45],⟨areaIndex (2,3,4),true,(324327/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 14, 45],⟨areaIndex (2,3,8),true,(4709/15625)⟩⟩, .regular ⟨.polynomial 40,[244, 8, 229],⟨areaIndex (2,4,5),true,(319229/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[246, 19, 20],⟨areaIndex (2,4,9),true,(350071/1000000)⟩⟩, .regular ⟨.polynomial 42,[56, 20, 227],⟨areaIndex (2,5,9),true,(410047/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[232, 24, 227],⟨areaIndex (4,5,9),true,(167311/500000)⟩⟩, .regular ⟨.polynomial 2,[287, 275, 49, 29, 225],⟨areaIndex (0,1,9),true,(61643/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(61643/500000)⟩, ⟨areaIndex (4,5,9),true,(167311/500000)⟩, ⟨areaIndex (2,5,9),true,(410047/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(350071/1000000)⟩, ⟨areaIndex (2,4,5),true,(319229/1000000)⟩, ⟨areaIndex (2,3,8),true,(4709/15625)⟩,
   ⟨areaIndex (2,3,4),true,(324327/1000000)⟩, ⟨areaIndex (1,5,9),true,(206371/500000)⟩, ⟨areaIndex (1,4,9),true,(173529/500000)⟩,
   ⟨areaIndex (0,5,9),true,(64453/200000)⟩, ⟨areaIndex (2,3,5),true,(87887/125000)⟩, ⟨areaIndex (1,3,5),true,(45253/62500)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[29, 252, 266, 10, 33],⟨areaIndex (1,2,3),true,(113139/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 40, 265, 11, 222],⟨areaIndex (2,3,7),true,(49377/500000)⟩⟩,
   .regular ⟨.polynomial 3,[279, 10, 278, 264, 38],⟨areaIndex (4,8,9),true,(74423/500000)⟩⟩, .regular ⟨.polynomial 66,[14, 234, 22, 242, 20],⟨areaIndex (1,5,8),true,(141921/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 235, 63, 243, 21],⟨areaIndex (2,5,8),true,(33359/250000)⟩⟩, .regular ⟨.polynomial 9,[281, 233, 278, 2, 32],⟨areaIndex (4,7,9),true,(8009/62500)⟩⟩,
   .regular ⟨.polynomial 10,[10, 270, 241, 5, 256, 17, 41],⟨areaIndex (2,5,7),true,(196733/1000000)⟩⟩, .regular ⟨.polynomial 67,[45, 32, 9, 271, 259, 26, 189],⟨areaIndex (1,7,9),true,(98827/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[247, 11, 237, 14, 46, 257, 42],⟨areaIndex (3,8,9),true,(141763/1000000)⟩⟩, .regular ⟨.polynomial 71,[297, 3, 275, 57, 9, 259, 31],⟨areaIndex (0,2,9),true,(135323/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 245, 21, 260, 39, 62, 192],⟨areaIndex (1,4,7),true,(125277/1000000)⟩⟩, .regular ⟨.polynomial 52,[61, 240, 273, 20, 288, 18, 43],⟨areaIndex (0,1,8),true,(42419/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(42419/250000)⟩, ⟨areaIndex (1,4,7),true,(125277/1000000)⟩, ⟨areaIndex (0,2,9),true,(135323/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(141763/1000000)⟩, ⟨areaIndex (1,7,9),true,(98827/1000000)⟩, ⟨areaIndex (2,5,7),true,(196733/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(8009/62500)⟩, ⟨areaIndex (2,5,8),true,(33359/250000)⟩, ⟨areaIndex (1,5,8),true,(141921/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(74423/500000)⟩, ⟨areaIndex (2,3,7),true,(49377/500000)⟩, ⟨areaIndex (1,2,3),true,(113139/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 53,[61, 241, 261, 21, 289, 14, 44],⟨areaIndex (0,2,8),true,(169043/1000000)⟩⟩, .regular ⟨.polynomial 68,[61, 242, 246, 22, 290, 243, 45],⟨areaIndex (0,7,8),true,(55417/500000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 244, 264, 52, 12, 15, 47],⟨areaIndex (3,4,7),true,(27891/200000)⟩⟩, .regular ⟨.polynomial 55,[13, 244, 35, 53, 20, 245, 48],⟨areaIndex (3,7,8),true,(52761/500000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 293, 278],⟨areaIndex (0,1,4),true,(88919/250000)⟩⟩, .regular ⟨.polynomial 56,[4, 294, 266],⟨areaIndex (0,2,4),true,(355043/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[295, 4, 251],⟨areaIndex (0,4,7),true,(148417/500000)⟩⟩, .regular ⟨.polynomial 15,[283, 8, 4],⟨areaIndex (1,3,4),true,(89433/250000)⟩⟩,
   .regular ⟨.polynomial 57,[284, 38, 4],⟨areaIndex (1,3,8),true,(2017/6250)⟩⟩, .regular ⟨.polynomial 16,[283, 17, 255],⟨areaIndex (1,4,5),true,(327921/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 14, 16],⟨areaIndex (1,4,9),true,(44031/125000)⟩⟩, .regular ⟨.polynomial 18,[272, 18, 257],⟨areaIndex (2,4,5),true,(79859/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(79859/250000)⟩, ⟨areaIndex (1,4,9),true,(44031/125000)⟩, ⟨areaIndex (1,4,5),true,(327921/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(2017/6250)⟩, ⟨areaIndex (1,3,4),true,(89433/250000)⟩, ⟨areaIndex (0,4,7),true,(148417/500000)⟩,
   ⟨areaIndex (0,2,4),true,(355043/1000000)⟩, ⟨areaIndex (0,1,4),true,(88919/250000)⟩, ⟨areaIndex (3,7,8),true,(52761/500000)⟩,
   ⟨areaIndex (3,4,7),true,(27891/200000)⟩, ⟨areaIndex (0,7,8),true,(55417/500000)⟩, ⟨areaIndex (0,2,8),true,(169043/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[274, 47, 18],⟨areaIndex (2,4,9),true,(70021/200000)⟩⟩, .regular ⟨.polynomial 20,[18, 48, 255],⟨areaIndex (2,5,9),true,(209347/500000)⟩⟩,
   .regular ⟨.polynomial 60,[265, 10, 257],⟨areaIndex (3,5,7),true,(145761/500000)⟩⟩, .regular ⟨.polynomial 61,[266, 18, 256],⟨areaIndex (3,5,9),true,(327763/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[262, 25, 257],⟨areaIndex (4,5,9),true,(167423/500000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(160567/250000)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(161081/250000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(129979/200000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(332577/500000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (4,5,9),false,(290653/500000)⟩⟩,
   .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [43, 1] ⟨areaIndex (0,2,5),true,(14091/125000)⟩, .regular ⟨.polynomial 64,[34],⟨areaIndex (1,2,5),true,(113139/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(113139/1000000)⟩, ⟨areaIndex (0,2,5),true,(14091/125000)⟩, ⟨areaIndex (4,5,9),false,(290653/500000)⟩,
   ⟨areaIndex (2,5,9),false,(332577/500000)⟩, ⟨areaIndex (2,4,5),false,(129979/200000)⟩, ⟨areaIndex (1,3,4),false,(161081/250000)⟩,
   ⟨areaIndex (0,1,4),false,(160567/250000)⟩, ⟨areaIndex (4,5,9),true,(167423/500000)⟩, ⟨areaIndex (3,5,9),true,(327763/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(145761/500000)⟩, ⟨areaIndex (2,5,9),true,(209347/500000)⟩, ⟨areaIndex (2,4,9),true,(70021/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[12],⟨areaIndex (2,3,4),false,(170141/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 299, 314, 25, 37, 260],⟨areaIndex (0,8,9),false,(607399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 300, 315, 26, 314, 15],⟨areaIndex (4,8,9),true,(18937/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[263, 275, 312, 320, 327, 38, 305],⟨areaIndex (1,2,7),true,(95379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 268, 313, 26, 316, 1],⟨areaIndex (4,7,9),true,(25891/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 26, 30, 305, 307, 293, 16],⟨areaIndex (2,7,9),true,(130109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[263, 15, 61, 306, 11, 20],⟨areaIndex (1,4,7),false,(363309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[264, 16, 62, 307, 42, 53],⟨areaIndex (2,3,7),true,(49673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[264, 278, 40, 306, 4, 294, 37],⟨areaIndex (2,7,8),true,(52097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 30, 295, 1, 9, 56, 23],⟨areaIndex (1,5,7),true,(227973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 31, 296, 2, 60, 25, 308],⟨areaIndex (1,7,8),true,(6289/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[229, 20, 40, 3, 229],⟨areaIndex (3,5,7),false,(610921/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(610921/1000000)⟩, ⟨areaIndex (1,7,8),true,(6289/50000)⟩, ⟨areaIndex (1,5,7),true,(227973/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52097/500000)⟩, ⟨areaIndex (2,3,7),true,(49673/500000)⟩, ⟨areaIndex (1,4,7),false,(363309/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(130109/1000000)⟩, ⟨areaIndex (4,7,9),true,(25891/200000)⟩, ⟨areaIndex (1,2,7),true,(95379/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(18937/125000)⟩, ⟨areaIndex (0,8,9),false,(607399/1000000)⟩, ⟨areaIndex (2,3,4),false,(170141/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[60, 276, 6, 3, 13, 323, 57],⟨areaIndex (0,5,7),true,(69103/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 280, 33, 288, 48, 13, 9],⟨areaIndex (1,2,8),true,(2023/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 281, 34, 289, 60, 43],⟨areaIndex (2,5,8),true,(6849/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[235, 280, 42, 290, 268, 18],⟨areaIndex (2,8,9),false,(566383/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 283],⟨areaIndex (1,3,5),true,(72563/100000)⟩⟩, .regular ⟨.polynomial 32,[8, 284],⟨areaIndex (2,3,5),true,(176011/250000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 327, 284],⟨areaIndex (0,5,9),true,(162103/500000)⟩⟩, .regular ⟨.polynomial 36,[44, 47, 14],⟨areaIndex (1,4,9),true,(353559/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 48, 286],⟨areaIndex (1,5,9),true,(2099/5000)⟩⟩, .regular ⟨.polynomial 38,[13, 307, 42],⟨areaIndex (2,3,4),true,(331801/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 13, 42],⟨areaIndex (2,3,8),true,(154531/500000)⟩⟩, .regular ⟨.polynomial 40,[308, 8, 293],⟨areaIndex (2,4,5),true,(16149/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(16149/50000)⟩, ⟨areaIndex (2,3,8),true,(154531/500000)⟩, ⟨areaIndex (2,3,4),true,(331801/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(2099/5000)⟩, ⟨areaIndex (1,4,9),true,(353559/1000000)⟩, ⟨areaIndex (0,5,9),true,(162103/500000)⟩,
   ⟨areaIndex (2,3,5),true,(176011/250000)⟩, ⟨areaIndex (1,3,5),true,(72563/100000)⟩, ⟨areaIndex (2,8,9),false,(566383/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(6849/50000)⟩, ⟨areaIndex (1,2,8),true,(2023/20000)⟩, ⟨areaIndex (0,5,7),true,(69103/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[310, 18, 19],⟨areaIndex (2,4,9),true,(88141/250000)⟩⟩, .regular ⟨.polynomial 42,[54, 19, 291],⟨areaIndex (2,5,9),true,(209921/500000)⟩⟩,
   .regular ⟨.polynomial 45,[296, 23, 291],⟨areaIndex (4,5,9),true,(42187/125000)⟩⟩, .regular ⟨.polynomial 2,[351, 339, 46, 53, 289],⟨areaIndex (0,1,9),true,(1997/15625)⟩⟩,
   .regular ⟨.polynomial 47,[28, 316, 330, 10, 31],⟨areaIndex (1,2,3),true,(7141/62500)⟩⟩, .regular ⟨.polynomial 48,[0, 38, 329, 11, 286],⟨areaIndex (2,3,7),true,(24941/250000)⟩⟩,
   .regular ⟨.polynomial 3,[343, 10, 342, 328, 36],⟨areaIndex (4,8,9),true,(30337/200000)⟩⟩, .regular ⟨.polynomial 66,[14, 298, 21, 306, 19],⟨areaIndex (1,5,8),true,(72583/500000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 299, 61, 307, 20],⟨areaIndex (2,5,8),true,(34281/250000)⟩⟩, .regular ⟨.polynomial 9,[345, 297, 342, 2, 31],⟨areaIndex (4,7,9),true,(32371/250000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 334, 305, 5, 320, 17, 39],⟨areaIndex (2,5,7),true,(200827/1000000)⟩⟩, .regular ⟨.polynomial 67,[43, 31, 9, 335, 323, 25, 253],⟨areaIndex (1,7,9),true,(100891/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(100891/1000000)⟩, ⟨areaIndex (2,5,7),true,(200827/1000000)⟩, ⟨areaIndex (4,7,9),true,(32371/250000)⟩,
   ⟨areaIndex (2,5,8),true,(34281/250000)⟩, ⟨areaIndex (1,5,8),true,(72583/500000)⟩, ⟨areaIndex (4,8,9),true,(30337/200000)⟩,
   ⟨areaIndex (2,3,7),true,(24941/250000)⟩, ⟨areaIndex (1,2,3),true,(7141/62500)⟩, ⟨areaIndex (0,1,9),true,(1997/15625)⟩,
   ⟨areaIndex (4,5,9),true,(42187/125000)⟩, ⟨areaIndex (2,5,9),true,(209921/500000)⟩, ⟨areaIndex (2,4,9),true,(88141/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[311, 11, 301, 14, 44, 321, 40],⟨areaIndex (3,8,9),true,(28967/200000)⟩⟩, .regular ⟨.polynomial 71,[361, 3, 339, 54, 9, 323, 30],⟨areaIndex (0,2,9),true,(28369/200000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 309, 21, 324, 38, 59, 256],⟨areaIndex (1,4,7),true,(3967/31250)⟩⟩, .regular ⟨.polynomial 52,[58, 304, 337, 20, 352, 18, 41],⟨areaIndex (0,1,8),true,(43983/250000)⟩⟩,
   .regular ⟨.polynomial 53,[58, 305, 325, 21, 353, 14, 42],⟨areaIndex (0,2,8),true,(175837/1000000)⟩⟩, .regular ⟨.polynomial 68,[58, 306, 310, 22, 354, 307, 43],⟨areaIndex (0,7,8),true,(22847/200000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 308, 328, 50, 12, 15, 45],⟨areaIndex (3,4,7),true,(71419/500000)⟩⟩, .regular ⟨.polynomial 55,[13, 308, 34, 51, 20, 309, 46],⟨areaIndex (3,7,8),true,(108503/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 357, 342],⟨areaIndex (0,1,4),true,(90483/250000)⟩⟩, .regular ⟨.polynomial 56,[4, 358, 330],⟨areaIndex (0,2,4),true,(361837/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[359, 4, 315],⟨areaIndex (0,4,7),true,(60047/200000)⟩⟩, .regular ⟨.polynomial 15,[347, 8, 4],⟨areaIndex (1,3,4),true,(181391/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(181391/500000)⟩, ⟨areaIndex (0,4,7),true,(60047/200000)⟩, ⟨areaIndex (0,2,4),true,(361837/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(90483/250000)⟩, ⟨areaIndex (3,7,8),true,(108503/1000000)⟩, ⟨areaIndex (3,4,7),true,(71419/500000)⟩,
   ⟨areaIndex (0,7,8),true,(22847/200000)⟩, ⟨areaIndex (0,2,8),true,(175837/1000000)⟩, ⟨areaIndex (0,1,8),true,(43983/250000)⟩,
   ⟨areaIndex (1,4,7),true,(3967/31250)⟩, ⟨areaIndex (0,2,9),true,(28369/200000)⟩, ⟨areaIndex (3,8,9),true,(28967/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[348, 37, 4],⟨areaIndex (1,3,8),true,(327283/1000000)⟩⟩, .regular ⟨.polynomial 16,[347, 17, 319],⟨areaIndex (1,4,5),true,(165583/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 14, 16],⟨areaIndex (1,4,9),true,(357319/1000000)⟩⟩, .regular ⟨.polynomial 18,[336, 18, 321],⟨areaIndex (2,4,5),true,(80781/250000)⟩⟩,
   .regular ⟨.polynomial 19,[338, 46, 18],⟨areaIndex (2,4,9),true,(352593/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 47, 319],⟨areaIndex (2,5,9),true,(6624/15625)⟩⟩,
   .regular ⟨.polynomial 60,[329, 10, 321],⟨areaIndex (3,5,7),true,(294503/1000000)⟩⟩, .regular ⟨.polynomial 61,[330, 18, 320],⟨areaIndex (3,5,9),true,(66167/200000)⟩⟩,
   .regular ⟨.polynomial 21,[326, 25, 321],⟨areaIndex (4,5,9),true,(67537/200000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(318609/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(159517/250000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(169219/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(169219/250000)⟩, ⟨areaIndex (1,3,4),false,(159517/250000)⟩, ⟨areaIndex (0,1,4),false,(318609/500000)⟩,
   ⟨areaIndex (4,5,9),true,(67537/200000)⟩, ⟨areaIndex (3,5,9),true,(66167/200000)⟩, ⟨areaIndex (3,5,7),true,(294503/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(6624/15625)⟩, ⟨areaIndex (2,4,9),true,(352593/1000000)⟩, ⟨areaIndex (2,4,5),true,(80781/250000)⟩,
   ⟨areaIndex (1,4,9),true,(357319/1000000)⟩, ⟨areaIndex (1,4,5),true,(165583/500000)⟩, ⟨areaIndex (1,3,8),true,(327283/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(647407/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(132463/200000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(9001/15625)⟩⟩, .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [44, 1] ⟨areaIndex (0,2,5),true,(114307/1000000)⟩,
   .regular ⟨.polynomial 64,[35],⟨areaIndex (1,2,5),true,(7141/62500)⟩⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(169219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 364, 379, 26, 38, 325],⟨areaIndex (0,8,9),false,(302289/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 365, 380, 27, 379, 16],⟨areaIndex (4,8,9),true,(38359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[328, 340, 377, 385, 392, 39, 370],⟨areaIndex (1,2,7),true,(95511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 333, 378, 27, 381, 1],⟨areaIndex (4,7,9),true,(130357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 27, 31, 370, 372, 358, 17],⟨areaIndex (2,7,9),true,(32709/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[328, 16, 61, 371, 12, 21],⟨areaIndex (1,4,7),false,(357257/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(357257/1000000)⟩, ⟨areaIndex (2,7,9),true,(32709/250000)⟩, ⟨areaIndex (4,7,9),true,(130357/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(95511/1000000)⟩, ⟨areaIndex (4,8,9),true,(38359/250000)⟩, ⟨areaIndex (0,8,9),false,(302289/500000)⟩,
   ⟨areaIndex (2,3,4),false,(169219/250000)⟩, ⟨areaIndex (1,2,5),true,(7141/62500)⟩, ⟨areaIndex (0,2,5),true,(114307/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(9001/15625)⟩, ⟨areaIndex (2,5,9),false,(132463/200000)⟩, ⟨areaIndex (2,4,5),false,(647407/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[329, 17, 62, 372, 43, 54],⟨areaIndex (2,3,7),true,(25027/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[329, 343, 41, 371, 4, 359, 38],⟨areaIndex (2,7,8),true,(104639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 31, 360, 1, 9, 57, 24],⟨areaIndex (1,5,7),true,(3599/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 32, 361, 2, 61, 26, 373],⟨areaIndex (1,7,8),true,(126909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[294, 21, 41, 3, 294],⟨areaIndex (3,5,7),false,(121213/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[61, 341, 6, 3, 13, 388, 58],⟨areaIndex (0,5,7),true,(139213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 345, 34, 353, 49, 13, 9],⟨areaIndex (1,2,8),true,(101743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 346, 35, 354, 61, 44],⟨areaIndex (2,5,8),true,(138851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[17, 345, 12, 350, 20, 18],⟨areaIndex (2,8,9),false,(563723/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 348],⟨areaIndex (1,3,5),true,(726759/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 349],⟨areaIndex (2,3,5),true,(704489/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 392, 349],⟨areaIndex (0,5,9),true,(325213/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(325213/1000000)⟩, ⟨areaIndex (2,3,5),true,(704489/1000000)⟩, ⟨areaIndex (1,3,5),true,(726759/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(563723/1000000)⟩, ⟨areaIndex (2,5,8),true,(138851/1000000)⟩, ⟨areaIndex (1,2,8),true,(101743/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(139213/1000000)⟩, ⟨areaIndex (3,5,7),false,(121213/200000)⟩, ⟨areaIndex (1,7,8),true,(126909/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(3599/15625)⟩, ⟨areaIndex (2,7,8),true,(104639/1000000)⟩, ⟨areaIndex (2,3,7),true,(25027/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[45, 48, 14],⟨areaIndex (1,4,9),true,(22387/62500)⟩⟩, .regular ⟨.polynomial 37,[10, 49, 351],⟨areaIndex (1,5,9),true,(424227/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 372, 43],⟨areaIndex (2,3,4),true,(167973/500000)⟩⟩, .regular ⟨.polynomial 39,[14, 13, 43],⟨areaIndex (2,3,8),true,(1253/4000)⟩⟩,
   .regular ⟨.polynomial 40,[373, 8, 358],⟨areaIndex (2,4,5),true,(324851/1000000)⟩⟩, .regular ⟨.polynomial 41,[375, 18, 19],⟨areaIndex (2,4,9),true,(354193/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[55, 19, 356],⟨areaIndex (2,5,9),true,(424663/1000000)⟩⟩, .regular ⟨.polynomial 45,[361, 23, 356],⟨areaIndex (4,5,9),true,(84859/250000)⟩⟩,
   .regular ⟨.polynomial 2,[416, 404, 47, 54, 354],⟨areaIndex (0,1,9),true,(65723/500000)⟩⟩, .regular ⟨.polynomial 47,[28, 381, 395, 10, 31],⟨areaIndex (1,2,3),true,(22993/200000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 39, 394, 11, 351],⟨areaIndex (2,3,7),true,(100361/1000000)⟩⟩, .regular ⟨.polynomial 3,[408, 10, 407, 393, 37],⟨areaIndex (4,8,9),true,(38391/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(38391/250000)⟩, ⟨areaIndex (2,3,7),true,(100361/1000000)⟩, ⟨areaIndex (1,2,3),true,(22993/200000)⟩,
   ⟨areaIndex (0,1,9),true,(65723/500000)⟩, ⟨areaIndex (4,5,9),true,(84859/250000)⟩, ⟨areaIndex (2,5,9),true,(424663/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(354193/1000000)⟩, ⟨areaIndex (2,4,5),true,(324851/1000000)⟩, ⟨areaIndex (2,3,8),true,(1253/4000)⟩,
   ⟨areaIndex (2,3,4),true,(167973/500000)⟩, ⟨areaIndex (1,5,9),true,(424227/1000000)⟩, ⟨areaIndex (1,4,9),true,(22387/62500)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 66,[14, 363, 21, 371, 19],⟨areaIndex (1,5,8),true,(29373/200000)⟩⟩, .regular ⟨.polynomial 70,[14, 364, 62, 372, 20],⟨areaIndex (2,5,8),true,(138919/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[410, 362, 407, 2, 31],⟨areaIndex (4,7,9),true,(130377/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 399, 370, 5, 385, 17, 40],⟨areaIndex (2,5,7),true,(25443/125000)⟩⟩,
   .regular ⟨.polynomial 67,[44, 31, 9, 400, 388, 25, 318],⟨areaIndex (1,7,9),true,(101999/1000000)⟩⟩, .regular ⟨.polynomial 49,[376, 11, 366, 14, 45, 386, 40],⟨areaIndex (3,8,9),true,(73331/500000)⟩⟩,
   .regular ⟨.polynomial 71,[426, 3, 404, 55, 9, 388, 30],⟨areaIndex (0,2,9),true,(146313/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 374, 21, 389, 38, 60, 321],⟨areaIndex (1,4,7),true,(31969/250000)⟩⟩,
   .regular ⟨.polynomial 52,[59, 369, 402, 20, 417, 18, 41],⟨areaIndex (0,1,8),true,(8971/50000)⟩⟩, .regular ⟨.polynomial 53,[59, 370, 390, 21, 418, 14, 42],⟨areaIndex (0,2,8),true,(7179/40000)⟩⟩,
   .regular ⟨.polynomial 68,[59, 371, 375, 22, 419, 372, 43],⟨areaIndex (0,7,8),true,(57993/500000)⟩⟩, .regular ⟨.polynomial 54,[20, 373, 393, 51, 12, 15, 45],⟨areaIndex (3,4,7),true,(72531/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(72531/500000)⟩, ⟨areaIndex (0,7,8),true,(57993/500000)⟩, ⟨areaIndex (0,2,8),true,(7179/40000)⟩,
   ⟨areaIndex (0,1,8),true,(8971/50000)⟩, ⟨areaIndex (1,4,7),true,(31969/250000)⟩, ⟨areaIndex (0,2,9),true,(146313/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(73331/500000)⟩, ⟨areaIndex (1,7,9),true,(101999/1000000)⟩, ⟨areaIndex (2,5,7),true,(25443/125000)⟩,
   ⟨areaIndex (4,7,9),true,(130377/1000000)⟩, ⟨areaIndex (2,5,8),true,(138919/1000000)⟩, ⟨areaIndex (1,5,8),true,(29373/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[13, 373, 34, 52, 20, 374, 46],⟨areaIndex (3,7,8),true,(55173/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 422, 407],⟨areaIndex (0,1,4),true,(18271/50000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 423, 395],⟨areaIndex (0,2,4),true,(14619/40000)⟩⟩, .regular ⟨.polynomial 69,[424, 4, 380],⟨areaIndex (0,4,7),true,(150993/500000)⟩⟩,
   .regular ⟨.polynomial 15,[412, 8, 4],⟨areaIndex (1,3,4),true,(182969/500000)⟩⟩, .regular ⟨.polynomial 57,[413, 37, 4],⟨areaIndex (1,3,8),true,(66051/200000)⟩⟩,
   .regular ⟨.polynomial 16,[412, 17, 384],⟨areaIndex (1,4,5),true,(66573/200000)⟩⟩, .regular ⟨.polynomial 17,[11, 14, 16],⟨areaIndex (1,4,9),true,(90063/250000)⟩⟩,
   .regular ⟨.polynomial 18,[401, 18, 386],⟨areaIndex (2,4,5),true,(324919/1000000)⟩⟩, .regular ⟨.polynomial 19,[403, 46, 18],⟨areaIndex (2,4,9),true,(354213/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 47, 384],⟨areaIndex (2,5,9),true,(21369/50000)⟩⟩, .regular ⟨.polynomial 60,[394, 10, 386],⟨areaIndex (3,5,7),true,(148173/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(148173/500000)⟩, ⟨areaIndex (2,5,9),true,(21369/50000)⟩, ⟨areaIndex (2,4,9),true,(354213/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(324919/1000000)⟩, ⟨areaIndex (1,4,9),true,(90063/250000)⟩, ⟨areaIndex (1,4,5),true,(66573/200000)⟩,
   ⟨areaIndex (1,3,8),true,(66051/200000)⟩, ⟨areaIndex (1,3,4),true,(182969/500000)⟩, ⟨areaIndex (0,4,7),true,(150993/500000)⟩,
   ⟨areaIndex (0,2,4),true,(14619/40000)⟩, ⟨areaIndex (0,1,4),true,(18271/50000)⟩, ⟨areaIndex (3,7,8),true,(55173/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 61,[395, 18, 385],⟨areaIndex (3,5,9),true,(166331/500000)⟩⟩, .regular ⟨.polynomial 21,[391, 25, 386],⟨areaIndex (4,5,9),true,(84891/250000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(317031/500000)⟩⟩, .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(31729/50000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(675081/1000000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(645787/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(165109/250000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(28631/50000)⟩⟩,
   .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [44, 1] ⟨areaIndex (0,2,5),true,(115259/1000000)⟩, .regular ⟨.polynomial 64,[35],⟨areaIndex (1,2,5),true,(22993/200000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(675081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 429, 444, 26, 38, 390],⟨areaIndex (0,8,9),false,(602673/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(602673/1000000)⟩, ⟨areaIndex (2,3,4),false,(675081/1000000)⟩, ⟨areaIndex (1,2,5),true,(22993/200000)⟩,
   ⟨areaIndex (0,2,5),true,(115259/1000000)⟩, ⟨areaIndex (4,5,9),false,(28631/50000)⟩, ⟨areaIndex (2,5,9),false,(165109/250000)⟩,
   ⟨areaIndex (2,4,5),false,(645787/1000000)⟩, ⟨areaIndex (2,4,9),false,(675081/1000000)⟩, ⟨areaIndex (1,3,4),false,(31729/50000)⟩,
   ⟨areaIndex (0,1,4),false,(317031/500000)⟩, ⟨areaIndex (4,5,9),true,(84891/250000)⟩, ⟨areaIndex (3,5,9),true,(166331/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 430, 445, 27, 444, 16],⟨areaIndex (4,8,9),true,(15463/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[393, 405, 442, 450, 457, 39, 435],⟨areaIndex (1,2,7),true,(19119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 398, 443, 27, 446, 1],⟨areaIndex (4,7,9),true,(65477/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 27, 31, 435, 437, 423, 17],⟨areaIndex (2,7,9),true,(131281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[393, 16, 61, 436, 12, 21],⟨areaIndex (1,4,7),false,(353793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[394, 17, 62, 437, 43, 54],⟨areaIndex (2,3,7),true,(4023/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[394, 408, 41, 436, 4, 424, 38],⟨areaIndex (2,7,8),true,(20987/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 31, 425, 1, 9, 57, 24],⟨areaIndex (1,5,7),true,(231709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 32, 426, 2, 61, 26, 438],⟨areaIndex (1,7,8),true,(127563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[359, 21, 41, 3, 359],⟨areaIndex (3,5,7),false,(602881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[61, 406, 6, 3, 13, 453, 58],⟨areaIndex (0,5,7),true,(139897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 410, 34, 418, 49, 13, 9],⟨areaIndex (1,2,8),true,(6383/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(6383/62500)⟩, ⟨areaIndex (0,5,7),true,(139897/1000000)⟩, ⟨areaIndex (3,5,7),false,(602881/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(127563/1000000)⟩, ⟨areaIndex (1,5,7),true,(231709/1000000)⟩, ⟨areaIndex (2,7,8),true,(20987/200000)⟩,
   ⟨areaIndex (2,3,7),true,(4023/40000)⟩, ⟨areaIndex (1,4,7),false,(353793/1000000)⟩, ⟨areaIndex (2,7,9),true,(131281/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(65477/500000)⟩, ⟨areaIndex (1,2,7),true,(19119/200000)⟩, ⟨areaIndex (4,8,9),true,(15463/100000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 411, 35, 419, 61, 44],⟨areaIndex (2,5,8),true,(17509/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[17, 410, 12, 415, 20, 18],⟨areaIndex (2,8,9),false,(280743/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 413],⟨areaIndex (1,3,5),true,(727413/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 414],⟨areaIndex (2,3,5),true,(140957/200000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 457, 414],⟨areaIndex (0,5,9),true,(325897/1000000)⟩⟩, .regular ⟨.polynomial 36,[45, 48, 14],⟨areaIndex (1,4,9),true,(360829/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 49, 416],⟨areaIndex (1,5,9),true,(106677/250000)⟩⟩, .regular ⟨.polynomial 38,[13, 437, 43],⟨areaIndex (2,3,4),true,(338637/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 13, 43],⟨areaIndex (2,3,8),true,(19741/62500)⟩⟩, .regular ⟨.polynomial 40,[438, 8, 423],⟨areaIndex (2,4,5),true,(40759/125000)⟩⟩,
   .regular ⟨.polynomial 41,[440, 18, 19],⟨areaIndex (2,4,9),true,(71047/200000)⟩⟩, .regular ⟨.polynomial 42,[55, 19, 421],⟨areaIndex (2,5,9),true,(17113/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(17113/40000)⟩, ⟨areaIndex (2,4,9),true,(71047/200000)⟩, ⟨areaIndex (2,4,5),true,(40759/125000)⟩,
   ⟨areaIndex (2,3,8),true,(19741/62500)⟩, ⟨areaIndex (2,3,4),true,(338637/1000000)⟩, ⟨areaIndex (1,5,9),true,(106677/250000)⟩,
   ⟨areaIndex (1,4,9),true,(360829/1000000)⟩, ⟨areaIndex (0,5,9),true,(325897/1000000)⟩, ⟨areaIndex (2,3,5),true,(140957/200000)⟩,
   ⟨areaIndex (1,3,5),true,(727413/1000000)⟩, ⟨areaIndex (2,8,9),false,(280743/500000)⟩, ⟨areaIndex (2,5,8),true,(17509/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 45,[426, 23, 421],⟨areaIndex (4,5,9),true,(34063/100000)⟩⟩, .regular ⟨.polynomial 2,[481, 469, 47, 54, 419],⟨areaIndex (0,1,9),true,(133859/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 446, 460, 10, 31],⟨areaIndex (1,2,3),true,(115433/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 39, 459, 11, 416],⟨areaIndex (2,3,7),true,(100743/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[473, 10, 472, 458, 37],⟨areaIndex (4,8,9),true,(30943/200000)⟩⟩, .regular ⟨.polynomial 66,[14, 428, 21, 436, 19],⟨areaIndex (1,5,8),true,(147953/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 429, 62, 437, 20],⟨areaIndex (2,5,8),true,(70059/500000)⟩⟩, .regular ⟨.polynomial 9,[475, 427, 472, 2, 31],⟨areaIndex (4,7,9),true,(130967/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 464, 435, 5, 450, 17, 40],⟨areaIndex (2,5,7),true,(205143/1000000)⟩⟩, .regular ⟨.polynomial 67,[44, 31, 9, 465, 453, 25, 383],⟨areaIndex (1,7,9),true,(102687/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[432, 55, 475, 12, 17, 452, 41],⟨areaIndex (0,5,7),true,(35041/250000)⟩⟩, .regular ⟨.polynomial 49,[442, 12, 432, 15, 46, 452, 41],⟨areaIndex (3,8,9),true,(147831/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(147831/1000000)⟩, ⟨areaIndex (0,5,7),true,(35041/250000)⟩, ⟨areaIndex (1,7,9),true,(102687/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(205143/1000000)⟩, ⟨areaIndex (4,7,9),true,(130967/1000000)⟩, ⟨areaIndex (2,5,8),true,(70059/500000)⟩,
   ⟨areaIndex (1,5,8),true,(147953/1000000)⟩, ⟨areaIndex (4,8,9),true,(30943/200000)⟩, ⟨areaIndex (2,3,7),true,(100743/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(115433/1000000)⟩, ⟨areaIndex (0,1,9),true,(133859/1000000)⟩, ⟨areaIndex (4,5,9),true,(34063/100000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 71,[492, 4, 470, 56, 10, 454, 31],⟨areaIndex (0,2,9),true,(29799/200000)⟩⟩, .regular ⟨.polynomial 51,[10, 440, 22, 455, 39, 61, 387],⟨areaIndex (1,4,7),true,(128481/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[60, 435, 468, 21, 483, 19, 42],⟨areaIndex (0,1,8),true,(181579/1000000)⟩⟩, .regular ⟨.polynomial 68,[59, 436, 440, 22, 484, 437, 43],⟨areaIndex (0,7,8),true,(117079/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 438, 458, 51, 12, 15, 45],⟨areaIndex (3,4,7),true,(146489/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 438, 34, 52, 20, 439, 46],⟨areaIndex (3,7,8),true,(111519/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 487, 472],⟨areaIndex (0,1,4),true,(367579/1000000)⟩⟩, .regular ⟨.polynomial 69,[488, 3, 444],⟨areaIndex (0,4,7),true,(303079/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 485, 442],⟨areaIndex (0,5,9),true,(81541/250000)⟩⟩, .regular ⟨.polynomial 15,[477, 7, 4],⟨areaIndex (1,3,4),true,(36797/100000)⟩⟩,
   .regular ⟨.polynomial 57,[478, 37, 4],⟨areaIndex (1,3,8),true,(166041/500000)⟩⟩, .regular ⟨.polynomial 16,[477, 17, 449],⟨areaIndex (1,4,5),true,(333953/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(333953/1000000)⟩, ⟨areaIndex (1,3,8),true,(166041/500000)⟩, ⟨areaIndex (1,3,4),true,(36797/100000)⟩,
   ⟨areaIndex (0,5,9),true,(81541/250000)⟩, ⟨areaIndex (0,4,7),true,(303079/1000000)⟩, ⟨areaIndex (0,1,4),true,(367579/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(111519/1000000)⟩, ⟨areaIndex (3,4,7),true,(146489/1000000)⟩, ⟨areaIndex (0,7,8),true,(117079/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(181579/1000000)⟩, ⟨areaIndex (1,4,7),true,(128481/1000000)⟩, ⟨areaIndex (0,2,9),true,(29799/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 17,[10, 14, 16],⟨areaIndex (1,4,9),true,(72427/200000)⟩⟩, .regular ⟨.polynomial 18,[466, 18, 451],⟨areaIndex (2,4,5),true,(163059/500000)⟩⟩,
   .regular ⟨.polynomial 19,[468, 46, 18],⟨areaIndex (2,4,9),true,(22203/62500)⟩⟩, .regular ⟨.polynomial 20,[18, 47, 449],⟨areaIndex (2,5,9),true,(26839/62500)⟩⟩,
   .regular ⟨.polynomial 60,[459, 10, 451],⟨areaIndex (3,5,7),true,(297519/1000000)⟩⟩, .regular ⟨.polynomial 61,[460, 17, 450],⟨areaIndex (3,5,9),true,(333831/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[456, 25, 451],⟨areaIndex (4,5,9),true,(68143/200000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(63203/100000)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(632421/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(40297/62500)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(131857/200000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (4,5,9),false,(35661/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(35661/62500)⟩, ⟨areaIndex (2,5,9),false,(131857/200000)⟩, ⟨areaIndex (2,4,5),false,(40297/62500)⟩,
   ⟨areaIndex (1,3,4),false,(632421/1000000)⟩, ⟨areaIndex (0,1,4),false,(63203/100000)⟩, ⟨areaIndex (4,5,9),true,(68143/200000)⟩,
   ⟨areaIndex (3,5,9),true,(333831/1000000)⟩, ⟨areaIndex (3,5,7),true,(297519/1000000)⟩, ⟨areaIndex (2,5,9),true,(26839/62500)⟩,
   ⟨areaIndex (2,4,9),true,(22203/62500)⟩, ⟨areaIndex (2,4,5),true,(163059/500000)⟩, ⟨areaIndex (1,4,9),true,(72427/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [15, 1] ⟨areaIndex (0,2,5),true,(115963/1000000)⟩, .regular ⟨.polynomial 64,[34],⟨areaIndex (1,2,5),true,(115433/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (2,3,4),false,(336941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 493, 508, 24, 37, 454],⟨areaIndex (0,8,9),false,(24057/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 494, 509, 25, 508, 15],⟨areaIndex (4,8,9),true,(38851/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[457, 469, 506, 514, 521, 38, 499],⟨areaIndex (1,2,7),true,(1913/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 462, 507, 26, 510, 1],⟨areaIndex (4,7,9),true,(26269/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 26, 29, 499, 501, 487, 16],⟨areaIndex (2,7,9),true,(32891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[457, 15, 60, 500, 41, 52],⟨areaIndex (2,3,7),true,(1261/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[457, 471, 39, 499, 3, 487, 36],⟨areaIndex (2,7,8),true,(105109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 29, 488, 1, 8, 55, 22],⟨areaIndex (1,5,7),true,(116301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 30, 489, 2, 59, 24, 501],⟨areaIndex (1,7,8),true,(127979/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(127979/1000000)⟩, ⟨areaIndex (1,5,7),true,(116301/500000)⟩, ⟨areaIndex (2,7,8),true,(105109/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1261/12500)⟩, ⟨areaIndex (2,7,9),true,(32891/250000)⟩, ⟨areaIndex (4,7,9),true,(26269/200000)⟩,
   ⟨areaIndex (1,2,7),true,(1913/20000)⟩, ⟨areaIndex (4,8,9),true,(38851/250000)⟩, ⟨areaIndex (0,8,9),false,(24057/40000)⟩,
   ⟨areaIndex (2,3,4),false,(336941/500000)⟩, ⟨areaIndex (1,2,5),true,(115433/1000000)⟩, ⟨areaIndex (0,2,5),true,(115963/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[422, 19, 39, 3, 422],⟨areaIndex (3,5,7),false,(600977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[59, 469, 5, 3, 12, 516, 28],⟨areaIndex (0,5,7),true,(140451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 473, 32, 481, 47, 12, 8],⟨areaIndex (1,2,8),true,(51191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 474, 33, 482, 59, 42],⟨areaIndex (2,5,8),true,(140809/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 475],⟨areaIndex (1,3,5),true,(727829/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 476],⟨areaIndex (2,3,5),true,(704959/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 519, 476],⟨areaIndex (0,5,9),true,(326451/1000000)⟩⟩, .regular ⟨.polynomial 36,[41, 45, 12],⟨areaIndex (1,4,9),true,(362513/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 46, 478],⟨areaIndex (1,5,9),true,(428289/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 499, 40],⟨areaIndex (2,3,4),true,(340369/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 12, 40],⟨areaIndex (2,3,8),true,(79377/250000)⟩⟩, .regular ⟨.polynomial 40,[500, 7, 485],⟨areaIndex (2,4,5),true,(326809/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(326809/1000000)⟩, ⟨areaIndex (2,3,8),true,(79377/250000)⟩, ⟨areaIndex (2,3,4),true,(340369/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(428289/1000000)⟩, ⟨areaIndex (1,4,9),true,(362513/1000000)⟩, ⟨areaIndex (0,5,9),true,(326451/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(704959/1000000)⟩, ⟨areaIndex (1,3,5),true,(727829/1000000)⟩, ⟨areaIndex (2,5,8),true,(140809/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(51191/500000)⟩, ⟨areaIndex (0,5,7),true,(140451/1000000)⟩, ⟨areaIndex (3,5,7),false,(600977/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 41,[502, 16, 17],⟨areaIndex (2,4,9),true,(355909/1000000)⟩⟩, .regular ⟨.polynomial 42,[52, 17, 483],⟨areaIndex (2,5,9),true,(429707/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[488, 21, 483],⟨areaIndex (4,5,9),true,(85351/250000)⟩⟩, .regular ⟨.polynomial 2,[543, 531, 44, 50, 481],⟨areaIndex (0,1,9),true,(16917/125000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 508, 522, 10, 29],⟨areaIndex (1,2,3),true,(57863/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 36, 521, 11, 478],⟨areaIndex (2,3,7),true,(12623/125000)⟩⟩,
   .regular ⟨.polynomial 3,[535, 10, 534, 520, 34],⟨areaIndex (4,8,9),true,(7773/50000)⟩⟩, .regular ⟨.polynomial 66,[14, 490, 20, 498, 18],⟨areaIndex (1,5,8),true,(9289/62500)⟩⟩,
   .regular ⟨.polynomial 70,[14, 491, 59, 499, 19],⟨areaIndex (2,5,8),true,(35209/250000)⟩⟩, .regular ⟨.polynomial 9,[537, 489, 534, 2, 29],⟨areaIndex (4,7,9),true,(65677/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 526, 497, 5, 512, 17, 37],⟨areaIndex (2,5,7),true,(103071/500000)⟩⟩, .regular ⟨.polynomial 67,[41, 29, 9, 527, 515, 24, 445],⟨areaIndex (1,7,9),true,(20623/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(20623/200000)⟩, ⟨areaIndex (2,5,7),true,(103071/500000)⟩, ⟨areaIndex (4,7,9),true,(65677/500000)⟩,
   ⟨areaIndex (2,5,8),true,(35209/250000)⟩, ⟨areaIndex (1,5,8),true,(9289/62500)⟩, ⟨areaIndex (4,8,9),true,(7773/50000)⟩,
   ⟨areaIndex (2,3,7),true,(12623/125000)⟩, ⟨areaIndex (1,2,3),true,(57863/500000)⟩, ⟨areaIndex (0,1,9),true,(16917/125000)⟩,
   ⟨areaIndex (4,5,9),true,(85351/250000)⟩, ⟨areaIndex (2,5,9),true,(429707/1000000)⟩, ⟨areaIndex (2,4,9),true,(355909/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 49,[503, 11, 493, 14, 42, 513, 38],⟨areaIndex (3,8,9),true,(18573/125000)⟩⟩, .regular ⟨.polynomial 51,[8, 500, 20, 515, 35, 56, 447],⟨areaIndex (1,4,7),true,(12887/100000)⟩⟩,
   .regular ⟨.polynomial 52,[55, 495, 528, 19, 543, 17, 38],⟨areaIndex (0,1,8),true,(18293/100000)⟩⟩, .regular ⟨.polynomial 68,[55, 496, 500, 20, 544, 497, 39],⟨areaIndex (0,7,8),true,(117767/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 498, 518, 46, 10, 13, 41],⟨areaIndex (3,4,7),true,(147397/1000000)⟩⟩, .regular ⟨.polynomial 55,[11, 498, 31, 47, 18, 499, 42],⟨areaIndex (3,7,8),true,(22451/200000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 547, 532],⟨areaIndex (0,1,4),true,(36893/100000)⟩⟩, .regular ⟨.polynomial 15,[535, 5, 2],⟨areaIndex (1,3,4),true,(369267/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[536, 32, 2],⟨areaIndex (1,3,8),true,(166617/500000)⟩⟩, .regular ⟨.polynomial 16,[535, 13, 507],⟨areaIndex (1,4,5),true,(10457/31250)⟩⟩,
   .regular ⟨.polynomial 17,[8, 10, 12],⟨areaIndex (1,4,9),true,(363339/1000000)⟩⟩, .regular ⟨.polynomial 18,[524, 14, 509],⟨areaIndex (2,4,5),true,(81709/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(81709/250000)⟩, ⟨areaIndex (1,4,9),true,(363339/1000000)⟩, ⟨areaIndex (1,4,5),true,(10457/31250)⟩,
   ⟨areaIndex (1,3,8),true,(166617/500000)⟩, ⟨areaIndex (1,3,4),true,(369267/1000000)⟩, ⟨areaIndex (0,1,4),true,(36893/100000)⟩,
   ⟨areaIndex (3,7,8),true,(22451/200000)⟩, ⟨areaIndex (3,4,7),true,(147397/1000000)⟩, ⟨areaIndex (0,7,8),true,(117767/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(18293/100000)⟩, ⟨areaIndex (1,4,7),true,(12887/100000)⟩, ⟨areaIndex (3,8,9),true,(18573/125000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 19,[526, 40, 14],⟨areaIndex (2,4,9),true,(177959/500000)⟩⟩, .regular ⟨.polynomial 60,[516, 7, 508],⟨areaIndex (3,5,7),true,(59651/200000)⟩⟩,
   .regular ⟨.polynomial 61,[517, 13, 507],⟨areaIndex (3,5,9),true,(41823/125000)⟩⟩, .regular ⟨.polynomial 21,[513, 20, 508],⟨areaIndex (4,5,9),true,(17073/50000)⟩⟩,
   .regular ⟨.polynomial 23,[8],⟨areaIndex (0,1,4),false,(630733/1000000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (1,3,4),false,(63107/100000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(322041/500000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(32927/50000)⟩⟩,
   .regular ⟨.polynomial 64,[27],⟨areaIndex (1,2,5),true,(57863/500000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (2,3,4),false,(168291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 548, 563, 19, 30, 509],⟨areaIndex (0,8,9),false,(120127/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 549, 564, 20, 563, 12],⟨areaIndex (4,8,9),true,(155901/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(155901/1000000)⟩, ⟨areaIndex (0,8,9),false,(120127/200000)⟩, ⟨areaIndex (2,3,4),false,(168291/250000)⟩,
   ⟨areaIndex (1,2,5),true,(57863/500000)⟩, ⟨areaIndex (2,5,9),false,(32927/50000)⟩, ⟨areaIndex (2,4,5),false,(322041/500000)⟩,
   ⟨areaIndex (1,3,4),false,(63107/100000)⟩, ⟨areaIndex (0,1,4),false,(630733/1000000)⟩, ⟨areaIndex (4,5,9),true,(17073/50000)⟩,
   ⟨areaIndex (3,5,9),true,(41823/125000)⟩, ⟨areaIndex (3,5,7),true,(59651/200000)⟩, ⟨areaIndex (2,4,9),true,(177959/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[512, 524, 561, 569, 576, 31, 554],⟨areaIndex (1,2,7),true,(19137/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 517, 562, 21, 565, 1],⟨areaIndex (4,7,9),true,(26319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 21, 24, 554, 556, 542, 13],⟨areaIndex (2,7,9),true,(26349/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[512, 13, 52, 555, 34, 45],⟨areaIndex (2,3,7),true,(10107/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[512, 526, 32, 554, 3, 542, 29],⟨areaIndex (2,7,8),true,(52609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 24, 543, 1, 8, 48, 19],⟨areaIndex (1,5,7),true,(46631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 25, 544, 2, 51, 21, 556],⟨areaIndex (1,7,8),true,(128243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[477, 17, 32, 3, 477],⟨areaIndex (3,5,7),false,(149947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[0, 527, 26, 535, 50, 33],⟨areaIndex (2,5,8),true,(14127/100000)⟩⟩, .regular ⟨.polynomial 31,[2, 528],⟨areaIndex (1,3,5),true,(728093/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 529],⟨areaIndex (2,3,5),true,(176267/250000)⟩⟩, .regular ⟨.polynomial 36,[33, 35, 9],⟨areaIndex (1,4,9),true,(18179/50000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(18179/50000)⟩, ⟨areaIndex (2,3,5),true,(176267/250000)⟩, ⟨areaIndex (1,3,5),true,(728093/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(14127/100000)⟩, ⟨areaIndex (3,5,7),false,(149947/250000)⟩, ⟨areaIndex (1,7,8),true,(128243/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(46631/200000)⟩, ⟨areaIndex (2,7,8),true,(52609/500000)⟩, ⟨areaIndex (2,3,7),true,(10107/100000)⟩,
   ⟨areaIndex (2,7,9),true,(26349/200000)⟩, ⟨areaIndex (4,7,9),true,(26319/200000)⟩, ⟨areaIndex (1,2,7),true,(19137/200000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 38,[8, 550, 31],⟨areaIndex (2,3,4),true,(341467/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 8, 31],⟨areaIndex (2,3,8),true,(318543/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[551, 5, 536],⟨areaIndex (2,4,5),true,(32727/100000)⟩⟩, .regular ⟨.polynomial 41,[553, 12, 13],⟨areaIndex (2,4,9),true,(17817/50000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 556, 570, 5, 20],⟨areaIndex (1,2,3),true,(115913/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 27, 569, 6, 526],⟨areaIndex (2,3,7),true,(101137/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[583, 6, 582, 568, 25],⟨areaIndex (4,8,9),true,(155937/1000000)⟩⟩, .regular ⟨.polynomial 66,[9, 538, 13, 546, 11],⟨areaIndex (1,5,8),true,(74523/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 572, 543, 3, 558, 10, 26],⟨areaIndex (2,5,7),true,(206773/1000000)⟩⟩, .regular ⟨.polynomial 49,[548, 5, 538, 8, 30, 558, 26],⟨areaIndex (3,8,9),true,(37267/250000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 539, 17, 31, 8, 540, 26],⟨areaIndex (3,7,8),true,(4509/40000)⟩⟩, .regular ⟨.polynomial 60,[550, 0, 542],⟨areaIndex (3,5,7),true,(11949/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(11949/40000)⟩, ⟨areaIndex (3,7,8),true,(4509/40000)⟩, ⟨areaIndex (3,8,9),true,(37267/250000)⟩,
   ⟨areaIndex (2,5,7),true,(206773/1000000)⟩, ⟨areaIndex (1,5,8),true,(74523/500000)⟩, ⟨areaIndex (4,8,9),true,(155937/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101137/1000000)⟩, ⟨areaIndex (1,2,3),true,(115913/1000000)⟩, ⟨areaIndex (2,4,9),true,(17817/50000)⟩,
   ⟨areaIndex (2,4,5),true,(32727/100000)⟩, ⟨areaIndex (2,3,8),true,(318543/1000000)⟩, ⟨areaIndex (2,3,4),true,(341467/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 61,[551, 2, 541],⟨areaIndex (3,5,9),true,(83767/250000)⟩⟩, .regular ⟨.polynomial 21,[547, 6, 542],⟨areaIndex (4,5,9),true,(341937/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (2,5,9),false,(658063/1000000)⟩⟩, .regular ⟨.polynomial 64,[10],⟨areaIndex (1,2,5),true,(115913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[540, 552, 589, 597, 604, 11, 582],⟨areaIndex (1,2,7),true,(95707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[538, 5, 23, 581, 12, 18],⟨areaIndex (2,3,7),true,(12649/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[538, 552, 10, 580, 1, 568, 9],⟨areaIndex (2,7,8),true,(105287/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 550],⟨areaIndex (2,3,5),true,(705137/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 1, 9],⟨areaIndex (2,3,8),true,(79801/250000)⟩⟩, .regular ⟨.polynomial 47,[5, 573, 587, 1, 6],⟨areaIndex (1,2,3),true,(116033/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 10, 586, 2, 543],⟨areaIndex (2,3,7),true,(50617/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 552, 4, 10, 2, 553, 8],⟨areaIndex (3,7,8),true,(113027/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(113027/1000000)⟩, ⟨areaIndex (2,3,7),true,(50617/500000)⟩, ⟨areaIndex (1,2,3),true,(116033/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(79801/250000)⟩, ⟨areaIndex (2,3,5),true,(705137/1000000)⟩, ⟨areaIndex (2,7,8),true,(105287/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(12649/125000)⟩, ⟨areaIndex (1,2,7),true,(95707/1000000)⟩, ⟨areaIndex (1,2,5),true,(115913/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(658063/1000000)⟩, ⟨areaIndex (4,5,9),true,(341937/1000000)⟩, ⟨areaIndex (3,5,9),true,(83767/250000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 60,[563, 0, 555],⟨areaIndex (3,5,7),true,(299027/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(299027/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(299027/1000000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppmStage1
