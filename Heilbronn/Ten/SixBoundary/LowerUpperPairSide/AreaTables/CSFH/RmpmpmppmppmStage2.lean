module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168073/250000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((471203/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((17837/62500),(907/1000)), ((12337/100000),(10538/15625)), ((21133/200000),(758581/1000000)), ((212201/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(9353/15625))]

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
   ⟨areaIndex (1,5,9),false,(46756503/48828125)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(3628412173/7812500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(1612189/2500000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(4912362639/6250000000)⟩, ⟨areaIndex (0,1,2),false,(65202407693/125000000000)⟩,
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
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (46756503/48828125) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (3628412173/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (1612189/2500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (65202407693/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation72 : Relation := .fan (0,3,4) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,3,4,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 4 0 5 7 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,4,5) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 1 3 0 2 4 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (1,5,7,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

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
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 68, 63],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 68, 23],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 69, 64],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 2,[82, 69, 80, 77, 18],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 3,[71, 55, 70, 56, 20],⟨areaIndex (4,8,9),true,(115129/1000000)⟩⟩, .regular ⟨.polynomial 4,[60, 24, 55, 34, 5],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[51, 25, 43, 35, 6],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 6,[75, 27, 70, 32, 6],⟨areaIndex (0,5,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 7,[75, 55, 70, 60, 5],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 47, 75, 65, 13],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 9,[76, 28, 73, 5, 8],⟨areaIndex (4,7,9),true,(54203/500000)⟩⟩, .regular ⟨.polynomial 10,[52, 65, 36, 72, 51, 66, 19],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(130197/1000000)⟩, ⟨areaIndex (4,7,9),true,(54203/500000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩,
   ⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (0,5,7),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(111151/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (4,8,9),true,(115129/1000000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[72, 42, 52, 67, 70, 46, 14],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩, .regular ⟨.polynomial 12,[4, 80, 65],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 77, 3],⟨areaIndex (0,4,7),false,(678731/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 78, 35],⟨areaIndex (0,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 3, 49],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩, .regular ⟨.polynomial 16,[69, 11, 41],⟨areaIndex (1,4,5),true,(297151/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 66, 7],⟨areaIndex (1,4,9),true,(9503/31250)⟩⟩, .regular ⟨.polynomial 18,[58, 12, 43],⟨areaIndex (2,4,5),true,(297151/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 56, 9],⟨areaIndex (2,4,9),true,(147203/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 57, 41],⟨areaIndex (2,5,9),true,(316197/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 17, 41],⟨areaIndex (4,5,9),true,(301129/1000000)⟩⟩, .regular ⟨.polynomial 22,[96],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(301129/1000000)⟩, ⟨areaIndex (2,5,9),true,(316197/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(147203/500000)⟩, ⟨areaIndex (2,4,5),true,(297151/1000000)⟩, ⟨areaIndex (1,4,9),true,(9503/31250)⟩,
   ⟨areaIndex (1,4,5),true,(297151/1000000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (0,5,9),true,(144063/500000)⟩,
   ⟨areaIndex (0,4,7),false,(678731/1000000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[102],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩,
   .regular ⟨.polynomial 23,[12],⟨areaIndex (1,3,4),false,(355937/500000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(702849/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(352797/500000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,5,9),false,(698871/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(683803/1000000)⟩⟩, .regular ⟨.polynomial 26,[65],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 27 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [18, 17] ⟨areaIndex (0,1,7),true,(48481/500000)⟩, .regular ⟨.polynomial 28,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[79],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[15],⟨areaIndex (2,3,4),false,(702849/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(702849/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,1,7),true,(48481/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(683803/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(698871/1000000)⟩, ⟨areaIndex (2,4,5),false,(352797/500000)⟩, ⟨areaIndex (2,4,9),false,(702849/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(355937/500000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[12, 90, 107, 3, 10, 11],⟨areaIndex (0,4,7),false,(626751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[11, 89, 104, 28, 33, 48],⟨areaIndex (0,8,9),false,(636571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[12, 90, 105, 29, 14, 11],⟨areaIndex (1,3,8),false,(625423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[13, 91, 106, 30, 105, 20],⟨areaIndex (4,8,9),true,(26099/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 63, 104, 107, 109, 71, 66],⟨areaIndex (3,8,9),true,(120599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 59, 104, 105, 114, 73, 72],⟨areaIndex (3,4,7),true,(120173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 60, 105, 106, 108, 2],⟨areaIndex (4,7,9),true,(60227/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 70, 92, 97, 99, 85, 78],⟨areaIndex (2,7,9),true,(60329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[49, 68, 38, 96, 102, 84, 32],⟨areaIndex (2,7,8),true,(24231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 3, 85, 89, 124, 123, 31],⟨areaIndex (0,1,7),true,(14343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 4, 86, 90, 105, 101, 28],⟨areaIndex (1,5,7),true,(12471/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 5, 87, 91, 104, 100, 99],⟨areaIndex (1,7,8),true,(117611/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(117611/1000000)⟩, ⟨areaIndex (1,5,7),true,(12471/62500)⟩, ⟨areaIndex (0,1,7),true,(14343/100000)⟩,
   ⟨areaIndex (2,7,8),true,(24231/250000)⟩, ⟨areaIndex (2,7,9),true,(60329/500000)⟩, ⟨areaIndex (4,7,9),true,(60227/500000)⟩,
   ⟨areaIndex (3,4,7),true,(120173/1000000)⟩, ⟨areaIndex (3,8,9),true,(120599/1000000)⟩, ⟨areaIndex (4,8,9),true,(26099/200000)⟩,
   ⟨areaIndex (1,3,8),false,(625423/1000000)⟩, ⟨areaIndex (0,8,9),false,(636571/1000000)⟩, ⟨areaIndex (0,4,7),false,(626751/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 6, 88, 92, 93, 28],⟨areaIndex (2,5,7),true,(131147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 7, 89, 93, 20, 14],⟨areaIndex (4,5,7),false,(279679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[16, 79, 43, 93, 51, 20],⟨areaIndex (2,8,9),false,(120429/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 69, 7, 6, 126, 116, 35],⟨areaIndex (0,5,7),true,(15551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 70, 8, 7, 98, 84, 83],⟨areaIndex (3,4,7),true,(121727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[21, 72, 12, 82, 98, 31],⟨areaIndex (2,5,8),true,(59677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 75, 77, 78, 40, 130, 8],⟨areaIndex (0,1,8),true,(66913/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 76, 78, 79, 86, 83, 81],⟨areaIndex (3,8,9),true,(30981/250000)⟩⟩,
   .support 30 ⟨areaIndex (0,4,9), areaIndex (2,4,9), areaIndex (0,2,4), (20164/15625)⟩ [122, 28] ⟨areaIndex (0,2,4),true,(316023/1000000)⟩, .regular ⟨.polynomial 31,[9, 78],⟨areaIndex (1,3,5),true,(717461/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 79],⟨areaIndex (2,3,5),true,(348387/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 130, 113],⟨areaIndex (0,1,3),true,(32943/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(32943/100000)⟩, ⟨areaIndex (2,3,5),true,(348387/500000)⟩, ⟨areaIndex (1,3,5),true,(717461/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(316023/1000000)⟩, ⟨areaIndex (3,8,9),true,(30981/250000)⟩, ⟨areaIndex (0,1,8),true,(66913/500000)⟩,
   ⟨areaIndex (2,5,8),true,(59677/500000)⟩, ⟨areaIndex (3,4,7),true,(121727/1000000)⟩, ⟨areaIndex (0,5,7),true,(15551/125000)⟩,
   ⟨areaIndex (2,8,9),false,(120429/200000)⟩, ⟨areaIndex (4,5,7),false,(279679/500000)⟩, ⟨areaIndex (2,5,7),true,(131147/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[5, 127, 112],⟨areaIndex (0,1,4),true,(159913/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 124, 81],⟨areaIndex (0,5,9),true,(38801/125000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 110, 19],⟨areaIndex (1,4,9),true,(19759/62500)⟩⟩, .regular ⟨.polynomial 37,[16, 111, 83],⟨areaIndex (1,5,9),true,(6024/15625)⟩⟩,
   .regular ⟨.polynomial 38,[108, 104, 11],⟨areaIndex (2,3,4),true,(307727/1000000)⟩⟩, .regular ⟨.polynomial 39,[109, 20, 92],⟨areaIndex (2,3,8),true,(70731/250000)⟩⟩,
   .regular ⟨.polynomial 40,[105, 12, 90],⟨areaIndex (2,4,5),true,(152677/500000)⟩⟩, .regular ⟨.polynomial 41,[107, 23, 24],⟨areaIndex (2,4,9),true,(10441/31250)⟩⟩,
   .regular ⟨.polynomial 42,[19, 24, 88],⟨areaIndex (2,5,9),true,(68961/200000)⟩⟩, .regular ⟨.polynomial 43,[24, 25, 87],⟨areaIndex (2,8,9),true,(155291/500000)⟩⟩,
   .regular ⟨.polynomial 44,[99, 14, 89],⟨areaIndex (3,5,9),true,(77481/250000)⟩⟩, .regular ⟨.polynomial 45,[95, 31, 90],⟨areaIndex (4,5,9),true,(63299/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(63299/200000)⟩, ⟨areaIndex (3,5,9),true,(77481/250000)⟩, ⟨areaIndex (2,8,9),true,(155291/500000)⟩,
   ⟨areaIndex (2,5,9),true,(68961/200000)⟩, ⟨areaIndex (2,4,9),true,(10441/31250)⟩, ⟨areaIndex (2,4,5),true,(152677/500000)⟩,
   ⟨areaIndex (2,3,8),true,(70731/250000)⟩, ⟨areaIndex (2,3,4),true,(307727/1000000)⟩, ⟨areaIndex (1,5,9),true,(6024/15625)⟩,
   ⟨areaIndex (1,4,9),true,(19759/62500)⟩, ⟨areaIndex (0,5,9),true,(38801/125000)⟩, ⟨areaIndex (0,1,4),true,(159913/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[151, 138, 11, 62, 87],⟨areaIndex (0,1,9),true,(111011/1000000)⟩⟩, .regular ⟨.polynomial 46,[152, 15, 149, 134, 49],⟨areaIndex (1,2,5),true,(104539/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 116, 130, 15, 44],⟨areaIndex (1,2,3),true,(13329/125000)⟩⟩, .regular ⟨.polynomial 48,[0, 105, 129, 16, 82],⟨areaIndex (2,3,7),true,(1492/15625)⟩⟩,
   .regular ⟨.polynomial 3,[143, 13, 142, 128, 50],⟨areaIndex (4,8,9),true,(13207/100000)⟩⟩, .regular ⟨.polynomial 4,[19, 96, 13, 106, 45],⟨areaIndex (1,5,8),true,(65159/500000)⟩⟩,
   .regular ⟨.polynomial 5,[19, 97, 9, 107, 46],⟨areaIndex (2,5,8),true,(61531/500000)⟩⟩, .regular ⟨.polynomial 9,[145, 97, 142, 2, 41],⟨areaIndex (4,7,9),true,(30171/250000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 134, 105, 5, 120, 22, 53],⟨areaIndex (2,5,7),true,(175413/1000000)⟩⟩, .regular ⟨.polynomial 49,[110, 13, 100, 16, 10, 120, 52],⟨areaIndex (3,8,9),true,(62723/500000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 38, 148, 140, 9, 122, 86],⟨areaIndex (0,2,7),true,(7929/62500)⟩⟩, .regular ⟨.polynomial 51,[8, 108, 25, 123, 9, 30, 49],⟨areaIndex (1,4,7),true,(30099/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(30099/250000)⟩, ⟨areaIndex (0,2,7),true,(7929/62500)⟩, ⟨areaIndex (3,8,9),true,(62723/500000)⟩,
   ⟨areaIndex (2,5,7),true,(175413/1000000)⟩, ⟨areaIndex (4,7,9),true,(30171/250000)⟩, ⟨areaIndex (2,5,8),true,(61531/500000)⟩,
   ⟨areaIndex (1,5,8),true,(65159/500000)⟩, ⟨areaIndex (4,8,9),true,(13207/100000)⟩, ⟨areaIndex (2,3,7),true,(1492/15625)⟩,
   ⟨areaIndex (1,2,3),true,(13329/125000)⟩, ⟨areaIndex (1,2,5),true,(104539/1000000)⟩, ⟨areaIndex (0,1,9),true,(111011/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[23, 103, 136, 22, 151, 20, 53],⟨areaIndex (0,1,8),true,(34537/250000)⟩⟩, .regular ⟨.polynomial 53,[28, 104, 124, 23, 152, 16, 54],⟨areaIndex (0,2,8),true,(33023/250000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 106, 126, 15, 10, 14, 56],⟨areaIndex (3,4,7),true,(25087/200000)⟩⟩, .regular ⟨.polynomial 55,[11, 106, 42, 16, 21, 107, 57],⟨areaIndex (3,7,8),true,(46669/500000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 155, 140],⟨areaIndex (0,1,4),true,(81037/250000)⟩⟩, .regular ⟨.polynomial 56,[3, 156, 128],⟨areaIndex (0,2,4),true,(79523/250000)⟩⟩,
   .regular ⟨.polynomial 15,[144, 6, 3],⟨areaIndex (1,3,4),true,(338831/1000000)⟩⟩, .regular ⟨.polynomial 57,[145, 43, 3],⟨areaIndex (1,3,8),true,(303949/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[144, 14, 116],⟨areaIndex (1,4,5),true,(158159/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 141, 13],⟨areaIndex (1,4,9),true,(1044/3125)⟩⟩,
   .regular ⟨.polynomial 58,[18, 134, 7],⟨areaIndex (2,3,4),true,(313923/1000000)⟩⟩, .regular ⟨.polynomial 59,[19, 50, 7],⟨areaIndex (2,3,8),true,(1143/4000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(1143/4000)⟩, ⟨areaIndex (2,3,4),true,(313923/1000000)⟩, ⟨areaIndex (1,4,9),true,(1044/3125)⟩,
   ⟨areaIndex (1,4,5),true,(158159/500000)⟩, ⟨areaIndex (1,3,8),true,(303949/1000000)⟩, ⟨areaIndex (1,3,4),true,(338831/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(79523/250000)⟩, ⟨areaIndex (0,1,4),true,(81037/250000)⟩, ⟨areaIndex (3,7,8),true,(46669/500000)⟩,
   ⟨areaIndex (3,4,7),true,(25087/200000)⟩, ⟨areaIndex (0,2,8),true,(33023/250000)⟩, ⟨areaIndex (0,1,8),true,(34537/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[135, 17, 120],⟨areaIndex (2,4,5),true,(154531/500000)⟩⟩, .regular ⟨.polynomial 19,[137, 53, 17],⟨areaIndex (2,4,9),true,(167171/500000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 54, 118],⟨areaIndex (2,5,9),true,(389071/1000000)⟩⟩, .regular ⟨.polynomial 60,[128, 11, 120],⟨areaIndex (3,5,7),true,(139669/500000)⟩⟩,
   .regular ⟨.polynomial 61,[129, 18, 119],⟨areaIndex (3,5,9),true,(155723/500000)⟩⟩, .regular ⟨.polynomial 21,[125, 24, 120],⟨areaIndex (4,5,9),true,(31807/100000)⟩⟩,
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
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 164, 179, 27, 39, 123],⟨areaIndex (0,8,9),false,(616923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 165, 180, 28, 179, 19],⟨areaIndex (4,8,9),true,(144609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[127, 143, 179, 184, 193, 39, 4],⟨areaIndex (1,2,8),true,(2397/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[127, 141, 178, 186, 194, 40, 171],⟨areaIndex (1,2,7),true,(9461/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 134, 179, 180, 182, 2],⟨areaIndex (4,7,9),true,(63209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 30, 33, 171, 173, 159, 19],⟨areaIndex (2,7,9),true,(126209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[125, 18, 71, 172, 43, 59],⟨areaIndex (2,3,7),true,(3821/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[124, 143, 41, 171, 3, 159, 38],⟨areaIndex (2,7,8),true,(101863/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(101863/1000000)⟩, ⟨areaIndex (2,3,7),true,(3821/40000)⟩, ⟨areaIndex (2,7,9),true,(126209/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(63209/500000)⟩, ⟨areaIndex (1,2,7),true,(9461/100000)⟩, ⟨areaIndex (1,2,8),true,(2397/25000)⟩,
   ⟨areaIndex (4,8,9),true,(144609/1000000)⟩, ⟨areaIndex (0,8,9),false,(616923/1000000)⟩, ⟨areaIndex (2,3,4),false,(345469/500000)⟩,
   ⟨areaIndex (3,4,5),false,(151613/500000)⟩, ⟨areaIndex (1,2,5),true,(13329/125000)⟩, ⟨areaIndex (0,2,9),true,(117319/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 33, 160, 1, 199, 60, 31],⟨areaIndex (0,1,7),true,(7839/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 34, 161, 2, 11, 63, 28],⟨areaIndex (1,5,7),true,(217839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 35, 162, 3, 7, 30, 174],⟨areaIndex (1,7,8),true,(30479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 36, 163, 4, 18, 12],⟨areaIndex (4,5,7),false,(104969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[90, 24, 43, 5, 90],⟨areaIndex (3,5,7),false,(318031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[91, 154, 46, 29, 126, 19],⟨areaIndex (2,8,9),false,(293277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 144, 8, 6, 18, 191, 64],⟨areaIndex (0,5,7),true,(132419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 145, 9, 7, 32, 159, 158],⟨areaIndex (3,4,7),true,(32007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 149, 40, 157, 53, 18, 12],⟨areaIndex (1,2,8),true,(98131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[97, 148, 47, 158, 70, 30],⟨areaIndex (2,5,8),true,(32073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 151, 153, 154, 41, 206, 9],⟨areaIndex (0,1,8),true,(145259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 152, 154, 155, 41, 23, 48],⟨areaIndex (0,2,8),true,(72829/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72829/500000)⟩, ⟨areaIndex (0,1,8),true,(145259/1000000)⟩, ⟨areaIndex (2,5,8),true,(32073/250000)⟩,
   ⟨areaIndex (1,2,8),true,(98131/1000000)⟩, ⟨areaIndex (3,4,7),true,(32007/250000)⟩, ⟨areaIndex (0,5,7),true,(132419/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(293277/500000)⟩, ⟨areaIndex (3,5,7),false,(318031/500000)⟩, ⟨areaIndex (4,5,7),false,(104969/200000)⟩,
   ⟨areaIndex (1,7,8),true,(30479/250000)⟩, ⟨areaIndex (1,5,7),true,(217839/1000000)⟩, ⟨areaIndex (0,1,7),true,(7839/50000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 153, 155, 156, 163, 31, 158],⟨areaIndex (3,8,9),true,(131707/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 154],⟨areaIndex (1,3,5),true,(360883/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 155],⟨areaIndex (2,3,5),true,(701713/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 206, 189],⟨areaIndex (0,1,3),true,(17139/50000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 203, 188],⟨areaIndex (0,1,4),true,(331259/1000000)⟩⟩, .regular ⟨.polynomial 65,[5, 204, 176],⟨areaIndex (0,2,4),true,(165829/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 201, 158],⟨areaIndex (0,5,9),true,(318419/1000000)⟩⟩, .regular ⟨.polynomial 36,[55, 187, 22],⟨areaIndex (1,4,9),true,(169907/500000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 188, 160],⟨areaIndex (1,5,9),true,(403839/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 181, 13],⟨areaIndex (2,3,4),true,(316553/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 22, 54],⟨areaIndex (2,3,8),true,(145363/500000)⟩⟩, .regular ⟨.polynomial 40,[182, 13, 167],⟨areaIndex (2,4,5),true,(78573/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(78573/250000)⟩, ⟨areaIndex (2,3,8),true,(145363/500000)⟩, ⟨areaIndex (2,3,4),true,(316553/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(403839/1000000)⟩, ⟨areaIndex (1,4,9),true,(169907/500000)⟩, ⟨areaIndex (0,5,9),true,(318419/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(165829/500000)⟩, ⟨areaIndex (0,1,4),true,(331259/1000000)⟩, ⟨areaIndex (0,1,3),true,(17139/50000)⟩,
   ⟨areaIndex (2,3,5),true,(701713/1000000)⟩, ⟨areaIndex (1,3,5),true,(360883/500000)⟩, ⟨areaIndex (3,8,9),true,(131707/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[184, 26, 27],⟨areaIndex (2,4,9),true,(345627/1000000)⟩⟩, .regular ⟨.polynomial 42,[64, 27, 165],⟨areaIndex (2,5,9),true,(197311/500000)⟩⟩,
   .regular ⟨.polynomial 43,[26, 28, 164],⟨areaIndex (2,8,9),true,(20067/62500)⟩⟩, .regular ⟨.polynomial 44,[176, 14, 166],⟨areaIndex (3,5,9),true,(317707/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[172, 34, 167],⟨areaIndex (4,5,9),true,(330609/1000000)⟩⟩, .regular ⟨.polynomial 2,[228, 215, 12, 40, 164],⟨areaIndex (0,1,9),true,(23459/200000)⟩⟩,
   .regular ⟨.polynomial 46,[229, 16, 226, 75, 126],⟨areaIndex (1,2,5),true,(106853/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 193, 207, 16, 45],⟨areaIndex (1,2,3),true,(11027/100000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 52, 206, 17, 159],⟨areaIndex (2,3,7),true,(19403/200000)⟩⟩, .regular ⟨.polynomial 3,[220, 13, 219, 205, 50],⟨areaIndex (4,8,9),true,(18177/125000)⟩⟩,
   .regular ⟨.polynomial 66,[20, 175, 32, 183, 29],⟨areaIndex (1,5,8),true,(137381/1000000)⟩⟩, .regular ⟨.polynomial 5,[20, 174, 9, 184, 123],⟨areaIndex (2,5,8),true,(129531/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(129531/1000000)⟩, ⟨areaIndex (1,5,8),true,(137381/1000000)⟩, ⟨areaIndex (4,8,9),true,(18177/125000)⟩,
   ⟨areaIndex (2,3,7),true,(19403/200000)⟩, ⟨areaIndex (1,2,3),true,(11027/100000)⟩, ⟨areaIndex (1,2,5),true,(106853/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(23459/200000)⟩, ⟨areaIndex (4,5,9),true,(330609/1000000)⟩, ⟨areaIndex (3,5,9),true,(317707/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(20067/62500)⟩, ⟨areaIndex (2,5,9),true,(197311/500000)⟩, ⟨areaIndex (2,4,9),true,(345627/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 9,[222, 174, 219, 2, 43],⟨areaIndex (4,7,9),true,(6327/50000)⟩⟩, .regular ⟨.polynomial 10,[13, 211, 182, 5, 197, 23, 53],⟨areaIndex (2,5,7),true,(94043/500000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 42, 12, 212, 200, 36, 124],⟨areaIndex (1,7,9),true,(95939/1000000)⟩⟩, .regular ⟨.polynomial 49,[188, 14, 178, 17, 11, 198, 54],⟨areaIndex (3,8,9),true,(136901/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 185, 26, 200, 9, 32, 126],⟨areaIndex (1,4,7),true,(123009/1000000)⟩⟩, .regular ⟨.polynomial 52,[24, 180, 213, 22, 228, 20, 54],⟨areaIndex (0,1,8),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 181, 201, 23, 229, 16, 55],⟨areaIndex (0,2,8),true,(159031/1000000)⟩⟩, .regular ⟨.polynomial 68,[231, 182, 186, 24, 230, 183, 56],⟨areaIndex (0,7,8),true,(1051/10000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 184, 204, 16, 11, 15, 58],⟨areaIndex (3,4,7),true,(133533/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 184, 45, 17, 22, 185, 59],⟨areaIndex (3,7,8),true,(6271/62500)⟩⟩,
   .regular ⟨.polynomial 12,[4, 233, 218],⟨areaIndex (0,1,4),true,(346373/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 234, 206],⟨areaIndex (0,2,4),true,(345031/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(345031/1000000)⟩, ⟨areaIndex (0,1,4),true,(346373/1000000)⟩, ⟨areaIndex (3,7,8),true,(6271/62500)⟩,
   ⟨areaIndex (3,4,7),true,(133533/1000000)⟩, ⟨areaIndex (0,7,8),true,(1051/10000)⟩, ⟨areaIndex (0,2,8),true,(159031/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(160373/1000000)⟩, ⟨areaIndex (1,4,7),true,(123009/1000000)⟩, ⟨areaIndex (3,8,9),true,(136901/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(95939/1000000)⟩, ⟨areaIndex (2,5,7),true,(94043/500000)⟩, ⟨areaIndex (4,7,9),true,(6327/50000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 69,[235, 4, 191],⟨areaIndex (0,4,7),true,(2911/10000)⟩⟩, .regular ⟨.polynomial 15,[223, 8, 4],⟨areaIndex (1,3,4),true,(174771/500000)⟩⟩,
   .regular ⟨.polynomial 57,[224, 47, 4],⟨areaIndex (1,3,8),true,(78813/250000)⟩⟩, .regular ⟨.polynomial 16,[223, 16, 195],⟨areaIndex (1,4,5),true,(323381/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 13, 15],⟨areaIndex (1,4,9),true,(21593/62500)⟩⟩, .regular ⟨.polynomial 59,[20, 53, 7],⟨areaIndex (2,3,8),true,(149607/500000)⟩⟩,
   .regular ⟨.polynomial 18,[213, 18, 198],⟨areaIndex (2,4,5),true,(315531/1000000)⟩⟩, .regular ⟨.polynomial 19,[215, 57, 18],⟨areaIndex (2,4,9),true,(345749/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 58, 196],⟨areaIndex (2,5,9),true,(81459/200000)⟩⟩, .regular ⟨.polynomial 60,[206, 11, 198],⟨areaIndex (3,5,7),true,(4474/15625)⟩⟩,
   .regular ⟨.polynomial 61,[207, 18, 197],⟨areaIndex (3,5,9),true,(322901/1000000)⟩⟩, .regular ⟨.polynomial 21,[203, 25, 198],⟨areaIndex (4,5,9),true,(41427/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(41427/125000)⟩, ⟨areaIndex (3,5,9),true,(322901/1000000)⟩, ⟨areaIndex (3,5,7),true,(4474/15625)⟩,
   ⟨areaIndex (2,5,9),true,(81459/200000)⟩, ⟨areaIndex (2,4,9),true,(345749/1000000)⟩, ⟨areaIndex (2,4,5),true,(315531/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(149607/500000)⟩, ⟨areaIndex (1,4,9),true,(21593/62500)⟩, ⟨areaIndex (1,4,5),true,(323381/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(78813/250000)⟩, ⟨areaIndex (1,3,4),true,(174771/500000)⟩, ⟨areaIndex (0,4,7),true,(2911/10000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,4),false,(325229/500000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (1,3,4),false,(653627/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(654251/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(83573/125000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (4,5,9),false,(118541/200000)⟩⟩, .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [46, 1] ⟨areaIndex (0,2,5),true,(22063/200000)⟩,
   .support 63 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [39, 73] ⟨areaIndex (0,2,9),true,(15931/125000)⟩, .regular ⟨.polynomial 64,[35],⟨areaIndex (1,2,5),true,(11027/100000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(684469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 241, 256, 27, 39, 200],⟨areaIndex (0,8,9),false,(61169/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 242, 257, 28, 256, 17],⟨areaIndex (4,8,9),true,(74311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[203, 217, 254, 262, 270, 39, 247],⟨areaIndex (1,2,7),true,(297/3125)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(297/3125)⟩, ⟨areaIndex (4,8,9),true,(74311/500000)⟩, ⟨areaIndex (0,8,9),false,(61169/100000)⟩,
   ⟨areaIndex (2,3,4),false,(684469/1000000)⟩, ⟨areaIndex (1,2,5),true,(11027/100000)⟩, ⟨areaIndex (0,2,9),true,(15931/125000)⟩,
   ⟨areaIndex (0,2,5),true,(22063/200000)⟩, ⟨areaIndex (4,5,9),false,(118541/200000)⟩, ⟨areaIndex (2,5,9),false,(83573/125000)⟩,
   ⟨areaIndex (2,4,5),false,(654251/1000000)⟩, ⟨areaIndex (1,3,4),false,(653627/1000000)⟩, ⟨areaIndex (0,1,4),false,(325229/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 210, 255, 28, 258, 1],⟨areaIndex (4,7,9),true,(12811/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 28, 32, 247, 249, 235, 17],⟨areaIndex (2,7,9),true,(128961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[201, 16, 72, 248, 12, 22],⟨areaIndex (1,4,7),false,(372849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[202, 17, 73, 249, 43, 60],⟨areaIndex (2,3,7),true,(48897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[201, 220, 41, 248, 4, 236, 38],⟨areaIndex (2,7,8),true,(51623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 32, 237, 1, 276, 61, 30],⟨areaIndex (0,1,7),true,(81569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 33, 238, 2, 10, 64, 26],⟨areaIndex (1,5,7),true,(223803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 34, 239, 3, 70, 28, 251],⟨areaIndex (1,7,8),true,(62099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[166, 22, 42, 4, 166],⟨areaIndex (3,5,7),false,(1941/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[167, 230, 45, 27, 202, 17],⟨areaIndex (2,8,9),false,(71893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 220, 8, 5, 16, 267, 63],⟨areaIndex (0,5,7),true,(27253/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 224, 37, 232, 51, 15, 11],⟨areaIndex (1,2,8),true,(4989/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(4989/50000)⟩, ⟨areaIndex (0,5,7),true,(27253/200000)⟩, ⟨areaIndex (2,8,9),false,(71893/125000)⟩,
   ⟨areaIndex (3,5,7),false,(1941/3125)⟩, ⟨areaIndex (1,7,8),true,(62099/500000)⟩, ⟨areaIndex (1,5,7),true,(223803/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(81569/500000)⟩, ⟨areaIndex (2,7,8),true,(51623/500000)⟩, ⟨areaIndex (2,3,7),true,(48897/500000)⟩,
   ⟨areaIndex (1,4,7),false,(372849/1000000)⟩, ⟨areaIndex (2,7,9),true,(128961/1000000)⟩, ⟨areaIndex (4,7,9),true,(12811/100000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 225, 38, 233, 69, 46],⟨areaIndex (2,5,8),true,(133229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[173, 224, 45, 234, 206, 21],⟨areaIndex (2,8,9),false,(569003/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 227],⟨areaIndex (1,3,5),true,(45253/62500)⟩⟩, .regular ⟨.polynomial 32,[10, 228],⟨areaIndex (2,3,5),true,(87887/125000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 279, 262],⟨areaIndex (0,1,3),true,(174569/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 272, 229],⟨areaIndex (0,5,9),true,(64453/200000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 51, 17],⟨areaIndex (1,4,9),true,(173529/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 52, 231],⟨areaIndex (1,5,9),true,(206371/500000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 252, 47],⟨areaIndex (2,3,4),true,(324327/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 16, 47],⟨areaIndex (2,3,8),true,(4709/15625)⟩⟩,
   .regular ⟨.polynomial 40,[253, 9, 238],⟨areaIndex (2,4,5),true,(319229/1000000)⟩⟩, .regular ⟨.polynomial 41,[255, 21, 22],⟨areaIndex (2,4,9),true,(350071/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(350071/1000000)⟩, ⟨areaIndex (2,4,5),true,(319229/1000000)⟩, ⟨areaIndex (2,3,8),true,(4709/15625)⟩,
   ⟨areaIndex (2,3,4),true,(324327/1000000)⟩, ⟨areaIndex (1,5,9),true,(206371/500000)⟩, ⟨areaIndex (1,4,9),true,(173529/500000)⟩,
   ⟨areaIndex (0,5,9),true,(64453/200000)⟩, ⟨areaIndex (0,1,3),true,(174569/500000)⟩, ⟨areaIndex (2,3,5),true,(87887/125000)⟩,
   ⟨areaIndex (1,3,5),true,(45253/62500)⟩, ⟨areaIndex (2,8,9),false,(569003/1000000)⟩, ⟨areaIndex (2,5,8),true,(133229/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[58, 22, 236],⟨areaIndex (2,5,9),true,(410047/1000000)⟩⟩, .regular ⟨.polynomial 45,[241, 26, 236],⟨areaIndex (4,5,9),true,(167311/500000)⟩⟩,
   .regular ⟨.polynomial 2,[297, 284, 51, 31, 233],⟨areaIndex (0,1,9),true,(61643/500000)⟩⟩, .regular ⟨.polynomial 47,[31, 261, 275, 11, 35],⟨areaIndex (1,2,3),true,(113139/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 42, 274, 12, 227],⟨areaIndex (2,3,7),true,(49377/500000)⟩⟩, .regular ⟨.polynomial 3,[288, 10, 287, 273, 40],⟨areaIndex (4,8,9),true,(74423/500000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 243, 23, 251, 21],⟨areaIndex (1,5,8),true,(141921/1000000)⟩⟩, .regular ⟨.polynomial 70,[15, 244, 65, 252, 22],⟨areaIndex (2,5,8),true,(33359/250000)⟩⟩,
   .regular ⟨.polynomial 9,[290, 242, 287, 2, 34],⟨areaIndex (4,7,9),true,(8009/62500)⟩⟩, .regular ⟨.polynomial 10,[10, 279, 250, 5, 265, 18, 43],⟨areaIndex (2,5,7),true,(196733/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[47, 34, 9, 280, 268, 27, 192],⟨areaIndex (1,7,9),true,(98827/1000000)⟩⟩, .regular ⟨.polynomial 49,[256, 11, 246, 14, 48, 266, 44],⟨areaIndex (3,8,9),true,(141763/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(141763/1000000)⟩, ⟨areaIndex (1,7,9),true,(98827/1000000)⟩, ⟨areaIndex (2,5,7),true,(196733/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(8009/62500)⟩, ⟨areaIndex (2,5,8),true,(33359/250000)⟩, ⟨areaIndex (1,5,8),true,(141921/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(74423/500000)⟩, ⟨areaIndex (2,3,7),true,(49377/500000)⟩, ⟨areaIndex (1,2,3),true,(113139/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(61643/500000)⟩, ⟨areaIndex (4,5,9),true,(167311/500000)⟩, ⟨areaIndex (2,5,9),true,(410047/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 71,[307, 3, 284, 59, 9, 268, 33],⟨areaIndex (0,2,9),true,(135323/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 254, 22, 269, 41, 64, 195],⟨areaIndex (1,4,7),true,(125277/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[63, 249, 282, 20, 297, 18, 45],⟨areaIndex (0,1,8),true,(42419/250000)⟩⟩, .regular ⟨.polynomial 53,[63, 250, 270, 21, 298, 14, 46],⟨areaIndex (0,2,8),true,(169043/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[63, 251, 255, 22, 299, 252, 47],⟨areaIndex (0,7,8),true,(55417/500000)⟩⟩, .regular ⟨.polynomial 54,[20, 253, 273, 54, 12, 15, 49],⟨areaIndex (3,4,7),true,(27891/200000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 253, 37, 55, 20, 254, 50],⟨areaIndex (3,7,8),true,(52761/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 302, 287],⟨areaIndex (0,1,4),true,(88919/250000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 303, 275],⟨areaIndex (0,2,4),true,(355043/1000000)⟩⟩, .regular ⟨.polynomial 69,[304, 4, 260],⟨areaIndex (0,4,7),true,(148417/500000)⟩⟩,
   .regular ⟨.polynomial 15,[292, 8, 4],⟨areaIndex (1,3,4),true,(89433/250000)⟩⟩, .regular ⟨.polynomial 57,[293, 39, 4],⟨areaIndex (1,3,8),true,(2017/6250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(2017/6250)⟩, ⟨areaIndex (1,3,4),true,(89433/250000)⟩, ⟨areaIndex (0,4,7),true,(148417/500000)⟩,
   ⟨areaIndex (0,2,4),true,(355043/1000000)⟩, ⟨areaIndex (0,1,4),true,(88919/250000)⟩, ⟨areaIndex (3,7,8),true,(52761/500000)⟩,
   ⟨areaIndex (3,4,7),true,(27891/200000)⟩, ⟨areaIndex (0,7,8),true,(55417/500000)⟩, ⟨areaIndex (0,2,8),true,(169043/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(42419/250000)⟩, ⟨areaIndex (1,4,7),true,(125277/1000000)⟩, ⟨areaIndex (0,2,9),true,(135323/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 16,[292, 17, 264],⟨areaIndex (1,4,5),true,(327921/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 14, 16],⟨areaIndex (1,4,9),true,(44031/125000)⟩⟩,
   .regular ⟨.polynomial 18,[281, 18, 266],⟨areaIndex (2,4,5),true,(79859/250000)⟩⟩, .regular ⟨.polynomial 19,[283, 49, 18],⟨areaIndex (2,4,9),true,(70021/200000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 50, 264],⟨areaIndex (2,5,9),true,(209347/500000)⟩⟩, .regular ⟨.polynomial 60,[274, 10, 266],⟨areaIndex (3,5,7),true,(145761/500000)⟩⟩,
   .regular ⟨.polynomial 61,[275, 18, 265],⟨areaIndex (3,5,9),true,(327763/1000000)⟩⟩, .regular ⟨.polynomial 21,[271, 25, 266],⟨areaIndex (4,5,9),true,(167423/500000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(160567/250000)⟩⟩, .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(161081/250000)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(129979/200000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,5,9),false,(332577/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(332577/500000)⟩, ⟨areaIndex (2,4,5),false,(129979/200000)⟩, ⟨areaIndex (1,3,4),false,(161081/250000)⟩,
   ⟨areaIndex (0,1,4),false,(160567/250000)⟩, ⟨areaIndex (4,5,9),true,(167423/500000)⟩, ⟨areaIndex (3,5,9),true,(327763/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(145761/500000)⟩, ⟨areaIndex (2,5,9),true,(209347/500000)⟩, ⟨areaIndex (2,4,9),true,(70021/200000)⟩,
   ⟨areaIndex (2,4,5),true,(79859/250000)⟩, ⟨areaIndex (1,4,9),true,(44031/125000)⟩, ⟨areaIndex (1,4,5),true,(327921/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[7],⟨areaIndex (4,5,9),false,(290653/500000)⟩⟩, .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [43, 1] ⟨areaIndex (0,2,5),true,(14091/125000)⟩,
   .regular ⟨.polynomial 64,[34],⟨areaIndex (1,2,5),true,(113139/1000000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (2,3,4),false,(170141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 308, 323, 25, 37, 267],⟨areaIndex (0,8,9),false,(607399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 309, 324, 26, 323, 15],⟨areaIndex (4,8,9),true,(18937/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[270, 284, 321, 329, 337, 38, 314],⟨areaIndex (1,2,7),true,(95379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 277, 322, 26, 325, 1],⟨areaIndex (4,7,9),true,(25891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 26, 30, 314, 316, 302, 16],⟨areaIndex (2,7,9),true,(130109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[268, 15, 62, 315, 11, 20],⟨areaIndex (1,4,7),false,(363309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[269, 16, 63, 316, 42, 54],⟨areaIndex (2,3,7),true,(49673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[268, 287, 40, 315, 4, 303, 37],⟨areaIndex (2,7,8),true,(52097/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(52097/500000)⟩, ⟨areaIndex (2,3,7),true,(49673/500000)⟩, ⟨areaIndex (1,4,7),false,(363309/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(130109/1000000)⟩, ⟨areaIndex (4,7,9),true,(25891/200000)⟩, ⟨areaIndex (1,2,7),true,(95379/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(18937/125000)⟩, ⟨areaIndex (0,8,9),false,(607399/1000000)⟩, ⟨areaIndex (2,3,4),false,(170141/250000)⟩,
   ⟨areaIndex (1,2,5),true,(113139/1000000)⟩, ⟨areaIndex (0,2,5),true,(14091/125000)⟩, ⟨areaIndex (4,5,9),false,(290653/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 30, 304, 1, 343, 55, 28],⟨areaIndex (0,1,7),true,(33269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 31, 305, 2, 10, 58, 24],⟨areaIndex (1,5,7),true,(227973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 32, 306, 3, 62, 26, 318],⟨areaIndex (1,7,8),true,(6289/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[233, 21, 41, 4, 233],⟨areaIndex (3,5,7),false,(610921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[62, 286, 7, 4, 14, 333, 58],⟨areaIndex (0,5,7),true,(69103/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 290, 34, 298, 49, 14, 10],⟨areaIndex (1,2,8),true,(2023/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 291, 35, 299, 62, 44],⟨areaIndex (2,5,8),true,(6849/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[239, 290, 43, 300, 272, 19],⟨areaIndex (2,8,9),false,(566383/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 293],⟨areaIndex (1,3,5),true,(72563/100000)⟩⟩, .regular ⟨.polynomial 32,[9, 294],⟨areaIndex (2,3,5),true,(176011/250000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 345, 328],⟨areaIndex (0,1,3),true,(70469/200000)⟩⟩, .regular ⟨.polynomial 35,[6, 338, 295],⟨areaIndex (0,5,9),true,(162103/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(162103/500000)⟩, ⟨areaIndex (0,1,3),true,(70469/200000)⟩, ⟨areaIndex (2,3,5),true,(176011/250000)⟩,
   ⟨areaIndex (1,3,5),true,(72563/100000)⟩, ⟨areaIndex (2,8,9),false,(566383/1000000)⟩, ⟨areaIndex (2,5,8),true,(6849/50000)⟩,
   ⟨areaIndex (1,2,8),true,(2023/20000)⟩, ⟨areaIndex (0,5,7),true,(69103/500000)⟩, ⟨areaIndex (3,5,7),false,(610921/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(6289/50000)⟩, ⟨areaIndex (1,5,7),true,(227973/1000000)⟩, ⟨areaIndex (0,1,7),true,(33269/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 36,[46, 49, 16],⟨areaIndex (1,4,9),true,(353559/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 50, 297],⟨areaIndex (1,5,9),true,(2099/5000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 318, 44],⟨areaIndex (2,3,4),true,(331801/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 15, 44],⟨areaIndex (2,3,8),true,(154531/500000)⟩⟩,
   .regular ⟨.polynomial 40,[319, 9, 304],⟨areaIndex (2,4,5),true,(16149/50000)⟩⟩, .regular ⟨.polynomial 41,[321, 20, 21],⟨areaIndex (2,4,9),true,(88141/250000)⟩⟩,
   .regular ⟨.polynomial 42,[56, 21, 302],⟨areaIndex (2,5,9),true,(209921/500000)⟩⟩, .regular ⟨.polynomial 45,[307, 25, 302],⟨areaIndex (4,5,9),true,(42187/125000)⟩⟩,
   .regular ⟨.polynomial 2,[363, 350, 48, 55, 299],⟨areaIndex (0,1,9),true,(1997/15625)⟩⟩, .regular ⟨.polynomial 47,[30, 327, 341, 11, 33],⟨areaIndex (1,2,3),true,(7141/62500)⟩⟩,
   .regular ⟨.polynomial 48,[0, 40, 340, 12, 293],⟨areaIndex (2,3,7),true,(24941/250000)⟩⟩, .regular ⟨.polynomial 3,[354, 10, 353, 339, 38],⟨areaIndex (4,8,9),true,(30337/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(30337/200000)⟩, ⟨areaIndex (2,3,7),true,(24941/250000)⟩, ⟨areaIndex (1,2,3),true,(7141/62500)⟩,
   ⟨areaIndex (0,1,9),true,(1997/15625)⟩, ⟨areaIndex (4,5,9),true,(42187/125000)⟩, ⟨areaIndex (2,5,9),true,(209921/500000)⟩,
   ⟨areaIndex (2,4,9),true,(88141/250000)⟩, ⟨areaIndex (2,4,5),true,(16149/50000)⟩, ⟨areaIndex (2,3,8),true,(154531/500000)⟩,
   ⟨areaIndex (2,3,4),true,(331801/1000000)⟩, ⟨areaIndex (1,5,9),true,(2099/5000)⟩, ⟨areaIndex (1,4,9),true,(353559/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 66,[15, 309, 22, 317, 20],⟨areaIndex (1,5,8),true,(72583/500000)⟩⟩, .regular ⟨.polynomial 70,[15, 310, 63, 318, 21],⟨areaIndex (2,5,8),true,(34281/250000)⟩⟩,
   .regular ⟨.polynomial 9,[356, 308, 353, 2, 33],⟨areaIndex (4,7,9),true,(32371/250000)⟩⟩, .regular ⟨.polynomial 10,[10, 345, 316, 5, 331, 18, 41],⟨areaIndex (2,5,7),true,(200827/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[45, 33, 9, 346, 334, 26, 258],⟨areaIndex (1,7,9),true,(100891/1000000)⟩⟩, .regular ⟨.polynomial 49,[322, 11, 312, 14, 46, 332, 42],⟨areaIndex (3,8,9),true,(28967/200000)⟩⟩,
   .regular ⟨.polynomial 71,[373, 3, 350, 56, 9, 334, 32],⟨areaIndex (0,2,9),true,(28369/200000)⟩⟩, .regular ⟨.polynomial 51,[9, 320, 22, 335, 40, 61, 261],⟨areaIndex (1,4,7),true,(3967/31250)⟩⟩,
   .regular ⟨.polynomial 52,[60, 315, 348, 20, 363, 18, 43],⟨areaIndex (0,1,8),true,(43983/250000)⟩⟩, .regular ⟨.polynomial 53,[60, 316, 336, 21, 364, 14, 44],⟨areaIndex (0,2,8),true,(175837/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[60, 317, 321, 22, 365, 318, 45],⟨areaIndex (0,7,8),true,(22847/200000)⟩⟩, .regular ⟨.polynomial 54,[20, 319, 339, 52, 12, 15, 47],⟨areaIndex (3,4,7),true,(71419/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(71419/500000)⟩, ⟨areaIndex (0,7,8),true,(22847/200000)⟩, ⟨areaIndex (0,2,8),true,(175837/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(43983/250000)⟩, ⟨areaIndex (1,4,7),true,(3967/31250)⟩, ⟨areaIndex (0,2,9),true,(28369/200000)⟩,
   ⟨areaIndex (3,8,9),true,(28967/200000)⟩, ⟨areaIndex (1,7,9),true,(100891/1000000)⟩, ⟨areaIndex (2,5,7),true,(200827/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(32371/250000)⟩, ⟨areaIndex (2,5,8),true,(34281/250000)⟩, ⟨areaIndex (1,5,8),true,(72583/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 55,[13, 319, 36, 53, 20, 320, 48],⟨areaIndex (3,7,8),true,(108503/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 368, 353],⟨areaIndex (0,1,4),true,(90483/250000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 369, 341],⟨areaIndex (0,2,4),true,(361837/1000000)⟩⟩, .regular ⟨.polynomial 69,[370, 4, 326],⟨areaIndex (0,4,7),true,(60047/200000)⟩⟩,
   .regular ⟨.polynomial 15,[358, 8, 4],⟨areaIndex (1,3,4),true,(181391/500000)⟩⟩, .regular ⟨.polynomial 57,[359, 38, 4],⟨areaIndex (1,3,8),true,(327283/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[358, 17, 330],⟨areaIndex (1,4,5),true,(165583/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 14, 16],⟨areaIndex (1,4,9),true,(357319/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[347, 18, 332],⟨areaIndex (2,4,5),true,(80781/250000)⟩⟩, .regular ⟨.polynomial 19,[349, 48, 18],⟨areaIndex (2,4,9),true,(352593/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 49, 330],⟨areaIndex (2,5,9),true,(6624/15625)⟩⟩, .regular ⟨.polynomial 60,[340, 10, 332],⟨areaIndex (3,5,7),true,(294503/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(294503/1000000)⟩, ⟨areaIndex (2,5,9),true,(6624/15625)⟩, ⟨areaIndex (2,4,9),true,(352593/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(80781/250000)⟩, ⟨areaIndex (1,4,9),true,(357319/1000000)⟩, ⟨areaIndex (1,4,5),true,(165583/500000)⟩,
   ⟨areaIndex (1,3,8),true,(327283/1000000)⟩, ⟨areaIndex (1,3,4),true,(181391/500000)⟩, ⟨areaIndex (0,4,7),true,(60047/200000)⟩,
   ⟨areaIndex (0,2,4),true,(361837/1000000)⟩, ⟨areaIndex (0,1,4),true,(90483/250000)⟩, ⟨areaIndex (3,7,8),true,(108503/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 61,[341, 18, 331],⟨areaIndex (3,5,9),true,(66167/200000)⟩⟩, .regular ⟨.polynomial 21,[337, 25, 332],⟨areaIndex (4,5,9),true,(67537/200000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(318609/500000)⟩⟩, .regular ⟨.polynomial 23,[13],⟨areaIndex (1,3,4),false,(159517/250000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(169219/250000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(647407/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(132463/200000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(9001/15625)⟩⟩,
   .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [44, 1] ⟨areaIndex (0,2,5),true,(114307/1000000)⟩, .regular ⟨.polynomial 64,[35],⟨areaIndex (1,2,5),true,(7141/62500)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(169219/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 375, 390, 26, 38, 334],⟨areaIndex (0,8,9),false,(302289/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(302289/500000)⟩, ⟨areaIndex (2,3,4),false,(169219/250000)⟩, ⟨areaIndex (1,2,5),true,(7141/62500)⟩,
   ⟨areaIndex (0,2,5),true,(114307/1000000)⟩, ⟨areaIndex (4,5,9),false,(9001/15625)⟩, ⟨areaIndex (2,5,9),false,(132463/200000)⟩,
   ⟨areaIndex (2,4,5),false,(647407/1000000)⟩, ⟨areaIndex (2,4,9),false,(169219/250000)⟩, ⟨areaIndex (1,3,4),false,(159517/250000)⟩,
   ⟨areaIndex (0,1,4),false,(318609/500000)⟩, ⟨areaIndex (4,5,9),true,(67537/200000)⟩, ⟨areaIndex (3,5,9),true,(66167/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 376, 391, 27, 397, 19],⟨areaIndex (3,4,8),true,(46833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 377, 392, 28, 391, 17],⟨areaIndex (4,8,9),true,(38359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[338, 352, 389, 397, 405, 40, 382],⟨areaIndex (1,2,7),true,(95511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 345, 390, 28, 393, 1],⟨areaIndex (4,7,9),true,(130357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[12, 28, 32, 382, 384, 370, 18],⟨areaIndex (2,7,9),true,(32709/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[336, 17, 63, 383, 13, 22],⟨areaIndex (1,4,7),false,(357257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[337, 18, 64, 384, 44, 56],⟨areaIndex (2,3,7),true,(25027/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[336, 355, 42, 383, 4, 371, 39],⟨areaIndex (2,7,8),true,(104639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 32, 372, 1, 411, 57, 30],⟨areaIndex (0,1,7),true,(168407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 33, 373, 2, 11, 60, 26],⟨areaIndex (1,5,7),true,(3599/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 34, 374, 3, 64, 28, 386],⟨areaIndex (1,7,8),true,(126909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[301, 23, 43, 4, 301],⟨areaIndex (3,5,7),false,(121213/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(121213/200000)⟩, ⟨areaIndex (1,7,8),true,(126909/1000000)⟩, ⟨areaIndex (1,5,7),true,(3599/15625)⟩,
   ⟨areaIndex (0,1,7),true,(168407/1000000)⟩, ⟨areaIndex (2,7,8),true,(104639/1000000)⟩, ⟨areaIndex (2,3,7),true,(25027/250000)⟩,
   ⟨areaIndex (1,4,7),false,(357257/1000000)⟩, ⟨areaIndex (2,7,9),true,(32709/250000)⟩, ⟨areaIndex (4,7,9),true,(130357/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(95511/1000000)⟩, ⟨areaIndex (4,8,9),true,(38359/250000)⟩, ⟨areaIndex (3,4,8),true,(46833/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[64, 354, 7, 4, 15, 401, 60],⟨areaIndex (0,5,7),true,(139213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 358, 36, 366, 51, 15, 10],⟨areaIndex (1,2,8),true,(101743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 359, 37, 367, 64, 46],⟨areaIndex (2,5,8),true,(138851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[19, 358, 13, 363, 22, 20],⟨areaIndex (2,8,9),false,(563723/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 361],⟨areaIndex (1,3,5),true,(726759/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 362],⟨areaIndex (2,3,5),true,(704489/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 413, 396],⟨areaIndex (0,1,3),true,(354407/1000000)⟩⟩, .regular ⟨.polynomial 72,[413, 410, 18],⟨areaIndex (0,3,4),true,(139833/500000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 407, 364],⟨areaIndex (0,5,9),true,(325213/1000000)⟩⟩, .regular ⟨.polynomial 36,[49, 52, 17],⟨areaIndex (1,4,9),true,(22387/62500)⟩⟩,
   .regular ⟨.polynomial 37,[12, 53, 366],⟨areaIndex (1,5,9),true,(424227/1000000)⟩⟩, .regular ⟨.polynomial 38,[16, 387, 47],⟨areaIndex (2,3,4),true,(167973/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(167973/500000)⟩, ⟨areaIndex (1,5,9),true,(424227/1000000)⟩, ⟨areaIndex (1,4,9),true,(22387/62500)⟩,
   ⟨areaIndex (0,5,9),true,(325213/1000000)⟩, ⟨areaIndex (0,3,4),true,(139833/500000)⟩, ⟨areaIndex (0,1,3),true,(354407/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(704489/1000000)⟩, ⟨areaIndex (1,3,5),true,(726759/1000000)⟩, ⟨areaIndex (2,8,9),false,(563723/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(138851/1000000)⟩, ⟨areaIndex (1,2,8),true,(101743/1000000)⟩, ⟨areaIndex (0,5,7),true,(139213/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[17, 16, 47],⟨areaIndex (2,3,8),true,(1253/4000)⟩⟩, .regular ⟨.polynomial 40,[388, 10, 373],⟨areaIndex (2,4,5),true,(324851/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[390, 21, 22],⟨areaIndex (2,4,9),true,(354193/1000000)⟩⟩, .regular ⟨.polynomial 42,[59, 22, 371],⟨areaIndex (2,5,9),true,(424663/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[376, 26, 371],⟨areaIndex (4,5,9),true,(84859/250000)⟩⟩, .regular ⟨.polynomial 2,[432, 419, 51, 58, 368],⟨areaIndex (0,1,9),true,(65723/500000)⟩⟩,
   .regular ⟨.polynomial 47,[32, 396, 410, 12, 35],⟨areaIndex (1,2,3),true,(22993/200000)⟩⟩, .regular ⟨.polynomial 48,[0, 43, 409, 13, 362],⟨areaIndex (2,3,7),true,(100361/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[12, 408, 423, 51, 41],⟨areaIndex (3,4,8),true,(93763/1000000)⟩⟩, .regular ⟨.polynomial 3,[424, 11, 423, 409, 42],⟨areaIndex (4,8,9),true,(38391/250000)⟩⟩,
   .regular ⟨.polynomial 66,[17, 379, 24, 387, 22],⟨areaIndex (1,5,8),true,(29373/200000)⟩⟩, .regular ⟨.polynomial 70,[17, 380, 67, 388, 23],⟨areaIndex (2,5,8),true,(138919/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(138919/1000000)⟩, ⟨areaIndex (1,5,8),true,(29373/200000)⟩, ⟨areaIndex (4,8,9),true,(38391/250000)⟩,
   ⟨areaIndex (3,4,8),true,(93763/1000000)⟩, ⟨areaIndex (2,3,7),true,(100361/1000000)⟩, ⟨areaIndex (1,2,3),true,(22993/200000)⟩,
   ⟨areaIndex (0,1,9),true,(65723/500000)⟩, ⟨areaIndex (4,5,9),true,(84859/250000)⟩, ⟨areaIndex (2,5,9),true,(424663/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(354193/1000000)⟩, ⟨areaIndex (2,4,5),true,(324851/1000000)⟩, ⟨areaIndex (2,3,8),true,(1253/4000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 9,[426, 378, 423, 2, 36],⟨areaIndex (4,7,9),true,(130377/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 415, 386, 6, 401, 20, 45],⟨areaIndex (2,5,7),true,(25443/125000)⟩⟩,
   .regular ⟨.polynomial 67,[49, 35, 10, 416, 404, 28, 328],⟨areaIndex (1,7,9),true,(101999/1000000)⟩⟩, .regular ⟨.polynomial 49,[392, 12, 382, 15, 50, 402, 45],⟨areaIndex (3,8,9),true,(73331/500000)⟩⟩,
   .regular ⟨.polynomial 71,[443, 3, 420, 60, 10, 404, 34],⟨areaIndex (0,2,9),true,(146313/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 390, 24, 405, 43, 65, 331],⟨areaIndex (1,4,7),true,(31969/250000)⟩⟩,
   .regular ⟨.polynomial 52,[64, 385, 418, 21, 433, 19, 46],⟨areaIndex (0,1,8),true,(8971/50000)⟩⟩, .regular ⟨.polynomial 53,[64, 386, 406, 22, 434, 15, 47],⟨areaIndex (0,2,8),true,(7179/40000)⟩⟩,
   .regular ⟨.polynomial 68,[64, 387, 391, 23, 435, 388, 48],⟨areaIndex (0,7,8),true,(57993/500000)⟩⟩, .regular ⟨.polynomial 54,[21, 389, 409, 56, 13, 16, 50],⟨areaIndex (3,4,7),true,(72531/500000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 389, 38, 57, 21, 390, 51],⟨areaIndex (3,7,8),true,(55173/500000)⟩⟩, .regular ⟨.polynomial 12,[4, 438, 423],⟨areaIndex (0,1,4),true,(18271/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(18271/50000)⟩, ⟨areaIndex (3,7,8),true,(55173/500000)⟩, ⟨areaIndex (3,4,7),true,(72531/500000)⟩,
   ⟨areaIndex (0,7,8),true,(57993/500000)⟩, ⟨areaIndex (0,2,8),true,(7179/40000)⟩, ⟨areaIndex (0,1,8),true,(8971/50000)⟩,
   ⟨areaIndex (1,4,7),true,(31969/250000)⟩, ⟨areaIndex (0,2,9),true,(146313/1000000)⟩, ⟨areaIndex (3,8,9),true,(73331/500000)⟩,
   ⟨areaIndex (1,7,9),true,(101999/1000000)⟩, ⟨areaIndex (2,5,7),true,(25443/125000)⟩, ⟨areaIndex (4,7,9),true,(130377/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 56,[4, 439, 411],⟨areaIndex (0,2,4),true,(14619/40000)⟩⟩, .regular ⟨.polynomial 74,[443, 440, 16],⟨areaIndex (0,3,4),true,(279763/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[441, 5, 397],⟨areaIndex (0,4,7),true,(150993/500000)⟩⟩, .regular ⟨.polynomial 15,[429, 9, 5],⟨areaIndex (1,3,4),true,(182969/500000)⟩⟩,
   .regular ⟨.polynomial 57,[430, 41, 5],⟨areaIndex (1,3,8),true,(66051/200000)⟩⟩, .regular ⟨.polynomial 16,[429, 18, 401],⟨areaIndex (1,4,5),true,(66573/200000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 15, 17],⟨areaIndex (1,4,9),true,(90063/250000)⟩⟩, .regular ⟨.polynomial 18,[418, 19, 403],⟨areaIndex (2,4,5),true,(324919/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[420, 51, 19],⟨areaIndex (2,4,9),true,(354213/1000000)⟩⟩, .regular ⟨.polynomial 20,[19, 52, 401],⟨areaIndex (2,5,9),true,(21369/50000)⟩⟩,
   .regular ⟨.polynomial 60,[411, 11, 403],⟨areaIndex (3,5,7),true,(148173/500000)⟩⟩, .regular ⟨.polynomial 61,[412, 19, 402],⟨areaIndex (3,5,9),true,(166331/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(166331/500000)⟩, ⟨areaIndex (3,5,7),true,(148173/500000)⟩, ⟨areaIndex (2,5,9),true,(21369/50000)⟩,
   ⟨areaIndex (2,4,9),true,(354213/1000000)⟩, ⟨areaIndex (2,4,5),true,(324919/1000000)⟩, ⟨areaIndex (1,4,9),true,(90063/250000)⟩,
   ⟨areaIndex (1,4,5),true,(66573/200000)⟩, ⟨areaIndex (1,3,8),true,(66051/200000)⟩, ⟨areaIndex (1,3,4),true,(182969/500000)⟩,
   ⟨areaIndex (0,4,7),true,(150993/500000)⟩, ⟨areaIndex (0,3,4),true,(279763/1000000)⟩, ⟨areaIndex (0,2,4),true,(14619/40000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[408, 26, 403],⟨areaIndex (4,5,9),true,(84891/250000)⟩⟩, .regular ⟨.polynomial 22,[42],⟨areaIndex (0,3,4),false,(645593/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,4),false,(317031/500000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (1,3,4),false,(31729/50000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,9),false,(675081/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,5),false,(645787/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,5,9),false,(165109/250000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (4,5,9),false,(28631/50000)⟩⟩,
   .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [47, 1] ⟨areaIndex (0,2,5),true,(115259/1000000)⟩, .regular ⟨.polynomial 64,[38],⟨areaIndex (1,2,5),true,(22993/200000)⟩⟩,
   .regular ⟨.polynomial 29,[14],⟨areaIndex (2,3,4),false,(675081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 447, 462, 28, 41, 406],⟨areaIndex (0,8,9),false,(602673/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(602673/1000000)⟩, ⟨areaIndex (2,3,4),false,(675081/1000000)⟩, ⟨areaIndex (1,2,5),true,(22993/200000)⟩,
   ⟨areaIndex (0,2,5),true,(115259/1000000)⟩, ⟨areaIndex (4,5,9),false,(28631/50000)⟩, ⟨areaIndex (2,5,9),false,(165109/250000)⟩,
   ⟨areaIndex (2,4,5),false,(645787/1000000)⟩, ⟨areaIndex (2,4,9),false,(675081/1000000)⟩, ⟨areaIndex (1,3,4),false,(31729/50000)⟩,
   ⟨areaIndex (0,1,4),false,(317031/500000)⟩, ⟨areaIndex (0,3,4),false,(645593/1000000)⟩, ⟨areaIndex (4,5,9),true,(84891/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 448, 463, 29, 22, 20],⟨areaIndex (3,4,8),true,(94707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 449, 464, 30, 463, 18],⟨areaIndex (4,8,9),true,(15463/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[410, 424, 461, 469, 477, 43, 454],⟨areaIndex (1,2,7),true,(19119/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 417, 462, 30, 465, 1],⟨areaIndex (4,7,9),true,(65477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[12, 30, 34, 454, 13, 14],⟨areaIndex (0,4,7),false,(68543/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 31, 35, 455, 457, 443, 20],⟨areaIndex (2,7,9),true,(131281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[409, 19, 68, 456, 14, 24],⟨areaIndex (1,4,7),false,(353793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[410, 20, 69, 457, 48, 61],⟨areaIndex (2,3,7),true,(4023/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[409, 428, 45, 456, 5, 444, 42],⟨areaIndex (2,7,8),true,(20987/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 35, 445, 1, 11, 64, 27],⟨areaIndex (1,5,7),true,(231709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 36, 446, 2, 68, 29, 458],⟨areaIndex (1,7,8),true,(127563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[373, 24, 45, 3, 373],⟨areaIndex (3,5,7),false,(602881/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(602881/1000000)⟩, ⟨areaIndex (1,7,8),true,(127563/1000000)⟩, ⟨areaIndex (1,5,7),true,(231709/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(20987/200000)⟩, ⟨areaIndex (2,3,7),true,(4023/40000)⟩, ⟨areaIndex (1,4,7),false,(353793/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(131281/1000000)⟩, ⟨areaIndex (0,4,7),false,(68543/125000)⟩, ⟨areaIndex (4,7,9),true,(65477/500000)⟩,
   ⟨areaIndex (1,2,7),true,(19119/200000)⟩, ⟨areaIndex (4,8,9),true,(15463/100000)⟩, ⟨areaIndex (3,4,8),true,(94707/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[68, 426, 6, 3, 15, 473, 63],⟨areaIndex (0,5,7),true,(139897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 430, 38, 438, 54, 15, 10],⟨areaIndex (1,2,8),true,(6383/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 431, 39, 439, 68, 48],⟨areaIndex (2,5,8),true,(17509/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[19, 430, 13, 435, 22, 20],⟨areaIndex (2,8,9),false,(280743/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 433],⟨areaIndex (1,3,5),true,(727413/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 434],⟨areaIndex (2,3,5),true,(140957/200000)⟩⟩,
   .regular ⟨.polynomial 72,[484, 481, 17],⟨areaIndex (0,3,4),true,(280707/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 478, 435],⟨areaIndex (0,5,9),true,(325897/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[50, 53, 16],⟨areaIndex (1,4,9),true,(360829/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 54, 437],⟨areaIndex (1,5,9),true,(106677/250000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 458, 48],⟨areaIndex (2,3,4),true,(338637/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 14, 48],⟨areaIndex (2,3,8),true,(19741/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(19741/62500)⟩, ⟨areaIndex (2,3,4),true,(338637/1000000)⟩, ⟨areaIndex (1,5,9),true,(106677/250000)⟩,
   ⟨areaIndex (1,4,9),true,(360829/1000000)⟩, ⟨areaIndex (0,5,9),true,(325897/1000000)⟩, ⟨areaIndex (0,3,4),true,(280707/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(140957/200000)⟩, ⟨areaIndex (1,3,5),true,(727413/1000000)⟩, ⟨areaIndex (2,8,9),false,(280743/500000)⟩,
   ⟨areaIndex (2,5,8),true,(17509/125000)⟩, ⟨areaIndex (1,2,8),true,(6383/62500)⟩, ⟨areaIndex (0,5,7),true,(139897/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[459, 9, 444],⟨areaIndex (2,4,5),true,(40759/125000)⟩⟩, .regular ⟨.polynomial 41,[461, 19, 21],⟨areaIndex (2,4,9),true,(71047/200000)⟩⟩,
   .regular ⟨.polynomial 42,[60, 20, 442],⟨areaIndex (2,5,9),true,(17113/40000)⟩⟩, .regular ⟨.polynomial 45,[447, 25, 442],⟨areaIndex (4,5,9),true,(34063/100000)⟩⟩,
   .regular ⟨.polynomial 2,[503, 490, 52, 59, 439],⟨areaIndex (0,1,9),true,(133859/1000000)⟩⟩, .regular ⟨.polynomial 47,[31, 467, 481, 11, 34],⟨areaIndex (1,2,3),true,(115433/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 43, 480, 12, 433],⟨areaIndex (2,3,7),true,(100743/1000000)⟩⟩, .regular ⟨.polynomial 73,[12, 479, 494, 51, 40],⟨areaIndex (3,4,8),true,(18969/200000)⟩⟩,
   .regular ⟨.polynomial 3,[495, 11, 494, 480, 41],⟨areaIndex (4,8,9),true,(30943/200000)⟩⟩, .regular ⟨.polynomial 66,[16, 450, 23, 458, 21],⟨areaIndex (1,5,8),true,(147953/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 451, 68, 459, 22],⟨areaIndex (2,5,8),true,(70059/500000)⟩⟩, .regular ⟨.polynomial 9,[497, 449, 494, 2, 35],⟨areaIndex (4,7,9),true,(130967/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(130967/1000000)⟩, ⟨areaIndex (2,5,8),true,(70059/500000)⟩, ⟨areaIndex (1,5,8),true,(147953/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(30943/200000)⟩, ⟨areaIndex (3,4,8),true,(18969/200000)⟩, ⟨areaIndex (2,3,7),true,(100743/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(115433/1000000)⟩, ⟨areaIndex (0,1,9),true,(133859/1000000)⟩, ⟨areaIndex (4,5,9),true,(34063/100000)⟩,
   ⟨areaIndex (2,5,9),true,(17113/40000)⟩, ⟨areaIndex (2,4,9),true,(71047/200000)⟩, ⟨areaIndex (2,4,5),true,(40759/125000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 10,[11, 486, 457, 6, 472, 19, 44],⟨areaIndex (2,5,7),true,(205143/1000000)⟩⟩, .regular ⟨.polynomial 67,[49, 34, 10, 487, 475, 27, 399],⟨areaIndex (1,7,9),true,(102687/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[454, 61, 497, 13, 18, 474, 45],⟨areaIndex (0,5,7),true,(35041/250000)⟩⟩, .regular ⟨.polynomial 49,[464, 13, 454, 16, 51, 474, 45],⟨areaIndex (3,8,9),true,(147831/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[515, 4, 492, 61, 11, 476, 33],⟨areaIndex (0,2,9),true,(29799/200000)⟩⟩, .regular ⟨.polynomial 51,[11, 462, 24, 477, 43, 67, 403],⟨areaIndex (1,4,7),true,(128481/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[66, 457, 490, 22, 505, 20, 46],⟨areaIndex (0,1,8),true,(181579/1000000)⟩⟩, .regular ⟨.polynomial 53,[66, 458, 478, 23, 506, 16, 47],⟨areaIndex (0,2,8),true,(18177/100000)⟩⟩,
   .regular ⟨.polynomial 68,[65, 459, 463, 24, 507, 460, 48],⟨areaIndex (0,7,8),true,(117079/1000000)⟩⟩, .regular ⟨.polynomial 54,[22, 461, 481, 57, 14, 17, 50],⟨areaIndex (3,4,7),true,(146489/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 461, 37, 58, 22, 462, 51],⟨areaIndex (3,7,8),true,(111519/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 510, 495],⟨areaIndex (0,1,4),true,(367579/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(367579/1000000)⟩, ⟨areaIndex (3,7,8),true,(111519/1000000)⟩, ⟨areaIndex (3,4,7),true,(146489/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(117079/1000000)⟩, ⟨areaIndex (0,2,8),true,(18177/100000)⟩, ⟨areaIndex (0,1,8),true,(181579/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(128481/1000000)⟩, ⟨areaIndex (0,2,9),true,(29799/200000)⟩, ⟨areaIndex (3,8,9),true,(147831/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(35041/250000)⟩, ⟨areaIndex (1,7,9),true,(102687/1000000)⟩, ⟨areaIndex (2,5,7),true,(205143/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 56,[4, 511, 483],⟨areaIndex (0,2,4),true,(36777/100000)⟩⟩, .regular ⟨.polynomial 74,[515, 512, 17],⟨areaIndex (0,3,4),true,(56169/200000)⟩⟩,
   .regular ⟨.polynomial 69,[513, 5, 469],⟨areaIndex (0,4,7),true,(303079/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 510, 467],⟨areaIndex (0,5,9),true,(81541/250000)⟩⟩,
   .regular ⟨.polynomial 15,[502, 10, 6],⟨areaIndex (1,3,4),true,(36797/100000)⟩⟩, .regular ⟨.polynomial 57,[503, 42, 6],⟨areaIndex (1,3,8),true,(166041/500000)⟩⟩,
   .regular ⟨.polynomial 16,[502, 20, 474],⟨areaIndex (1,4,5),true,(333953/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 17, 19],⟨areaIndex (1,4,9),true,(72427/200000)⟩⟩,
   .regular ⟨.polynomial 18,[491, 21, 476],⟨areaIndex (2,4,5),true,(163059/500000)⟩⟩, .regular ⟨.polynomial 19,[493, 51, 21],⟨areaIndex (2,4,9),true,(22203/62500)⟩⟩,
   .regular ⟨.polynomial 20,[21, 52, 474],⟨areaIndex (2,5,9),true,(26839/62500)⟩⟩, .regular ⟨.polynomial 60,[484, 12, 476],⟨areaIndex (3,5,7),true,(297519/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(297519/1000000)⟩, ⟨areaIndex (2,5,9),true,(26839/62500)⟩, ⟨areaIndex (2,4,9),true,(22203/62500)⟩,
   ⟨areaIndex (2,4,5),true,(163059/500000)⟩, ⟨areaIndex (1,4,9),true,(72427/200000)⟩, ⟨areaIndex (1,4,5),true,(333953/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(166041/500000)⟩, ⟨areaIndex (1,3,4),true,(36797/100000)⟩, ⟨areaIndex (0,5,9),true,(81541/250000)⟩,
   ⟨areaIndex (0,4,7),true,(303079/1000000)⟩, ⟨areaIndex (0,3,4),true,(56169/200000)⟩, ⟨areaIndex (0,2,4),true,(36777/100000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 61,[485, 20, 475],⟨areaIndex (3,5,9),true,(333831/1000000)⟩⟩, .regular ⟨.polynomial 21,[481, 28, 476],⟨areaIndex (4,5,9),true,(68143/200000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(63203/100000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (1,3,4),false,(632421/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(336941/500000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(40297/62500)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(131857/200000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(35661/62500)⟩⟩,
   .support 27 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [20, 63] ⟨areaIndex (0,1,7),true,(3411/20000)⟩, .support 62 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [17, 2] ⟨areaIndex (0,2,5),true,(115963/1000000)⟩,
   .regular ⟨.polynomial 64,[40],⟨areaIndex (1,2,5),true,(115433/1000000)⟩⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (2,3,4),false,(336941/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(336941/500000)⟩, ⟨areaIndex (1,2,5),true,(115433/1000000)⟩, ⟨areaIndex (0,2,5),true,(115963/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(3411/20000)⟩, ⟨areaIndex (4,5,9),false,(35661/62500)⟩, ⟨areaIndex (2,5,9),false,(131857/200000)⟩,
   ⟨areaIndex (2,4,5),false,(40297/62500)⟩, ⟨areaIndex (2,4,9),false,(336941/500000)⟩, ⟨areaIndex (1,3,4),false,(632421/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(63203/100000)⟩, ⟨areaIndex (4,5,9),true,(68143/200000)⟩, ⟨areaIndex (3,5,9),true,(333831/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 520, 535, 29, 43, 479],⟨areaIndex (0,8,9),false,(24057/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 521, 536, 30, 23, 20],⟨areaIndex (3,4,8),true,(95469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 522, 537, 31, 536, 18],⟨areaIndex (4,8,9),true,(38851/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[483, 497, 534, 542, 550, 45, 527],⟨areaIndex (1,2,7),true,(1913/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 490, 535, 31, 538, 1],⟨areaIndex (4,7,9),true,(26269/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 31, 35, 527, 529, 515, 19],⟨areaIndex (2,7,9),true,(32891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[481, 18, 68, 528, 14, 23],⟨areaIndex (1,4,7),false,(351631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[482, 19, 69, 529, 49, 61],⟨areaIndex (2,3,7),true,(1261/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[481, 500, 46, 528, 4, 516, 43],⟨areaIndex (2,7,8),true,(105109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 35, 517, 1, 10, 64, 26],⟨areaIndex (1,5,7),true,(116301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 36, 518, 2, 68, 28, 530],⟨areaIndex (1,7,8),true,(127979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[445, 23, 46, 3, 445],⟨areaIndex (3,5,7),false,(600977/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(600977/1000000)⟩, ⟨areaIndex (1,7,8),true,(127979/1000000)⟩, ⟨areaIndex (1,5,7),true,(116301/500000)⟩,
   ⟨areaIndex (2,7,8),true,(105109/1000000)⟩, ⟨areaIndex (2,3,7),true,(1261/12500)⟩, ⟨areaIndex (1,4,7),false,(351631/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(32891/250000)⟩, ⟨areaIndex (4,7,9),true,(26269/200000)⟩, ⟨areaIndex (1,2,7),true,(1913/20000)⟩,
   ⟨areaIndex (4,8,9),true,(38851/250000)⟩, ⟨areaIndex (3,4,8),true,(95469/1000000)⟩, ⟨areaIndex (0,8,9),false,(24057/40000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[68, 498, 6, 3, 14, 545, 32],⟨areaIndex (0,5,7),true,(140451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 502, 38, 510, 55, 14, 9],⟨areaIndex (1,2,8),true,(51191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 503, 39, 511, 68, 49],⟨areaIndex (2,5,8),true,(140809/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 504],⟨areaIndex (1,3,5),true,(727829/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 505],⟨areaIndex (2,3,5),true,(704959/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 556, 539],⟨areaIndex (0,1,3),true,(7131/20000)⟩⟩,
   .regular ⟨.polynomial 72,[556, 553, 16],⟨areaIndex (0,3,4),true,(281469/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 550, 507],⟨areaIndex (0,5,9),true,(326451/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[50, 54, 15],⟨areaIndex (1,4,9),true,(362513/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 55, 509],⟨areaIndex (1,5,9),true,(428289/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 530, 48],⟨areaIndex (2,3,4),true,(340369/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 14, 48],⟨areaIndex (2,3,8),true,(79377/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(79377/250000)⟩, ⟨areaIndex (2,3,4),true,(340369/1000000)⟩, ⟨areaIndex (1,5,9),true,(428289/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(362513/1000000)⟩, ⟨areaIndex (0,5,9),true,(326451/1000000)⟩, ⟨areaIndex (0,3,4),true,(281469/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(7131/20000)⟩, ⟨areaIndex (2,3,5),true,(704959/1000000)⟩, ⟨areaIndex (1,3,5),true,(727829/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(140809/1000000)⟩, ⟨areaIndex (1,2,8),true,(51191/500000)⟩, ⟨areaIndex (0,5,7),true,(140451/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[531, 9, 516],⟨areaIndex (2,4,5),true,(326809/1000000)⟩⟩, .regular ⟨.polynomial 41,[533, 19, 20],⟨areaIndex (2,4,9),true,(355909/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[61, 20, 514],⟨areaIndex (2,5,9),true,(429707/1000000)⟩⟩, .regular ⟨.polynomial 45,[519, 24, 514],⟨areaIndex (4,5,9),true,(85351/250000)⟩⟩,
   .regular ⟨.polynomial 2,[575, 562, 52, 59, 511],⟨areaIndex (0,1,9),true,(16917/125000)⟩⟩, .regular ⟨.polynomial 47,[30, 539, 553, 12, 34],⟨areaIndex (1,2,3),true,(57863/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 42, 552, 13, 505],⟨areaIndex (2,3,7),true,(12623/125000)⟩⟩, .regular ⟨.polynomial 73,[12, 551, 566, 50, 40],⟨areaIndex (3,4,8),true,(95561/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[567, 11, 566, 552, 41],⟨areaIndex (4,8,9),true,(7773/50000)⟩⟩, .regular ⟨.polynomial 66,[17, 522, 23, 530, 21],⟨areaIndex (1,5,8),true,(9289/62500)⟩⟩,
   .regular ⟨.polynomial 70,[17, 523, 69, 531, 22],⟨areaIndex (2,5,8),true,(35209/250000)⟩⟩, .regular ⟨.polynomial 9,[569, 521, 566, 2, 34],⟨areaIndex (4,7,9),true,(65677/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(65677/500000)⟩, ⟨areaIndex (2,5,8),true,(35209/250000)⟩, ⟨areaIndex (1,5,8),true,(9289/62500)⟩,
   ⟨areaIndex (4,8,9),true,(7773/50000)⟩, ⟨areaIndex (3,4,8),true,(95561/1000000)⟩, ⟨areaIndex (2,3,7),true,(12623/125000)⟩,
   ⟨areaIndex (1,2,3),true,(57863/500000)⟩, ⟨areaIndex (0,1,9),true,(16917/125000)⟩, ⟨areaIndex (4,5,9),true,(85351/250000)⟩,
   ⟨areaIndex (2,5,9),true,(429707/1000000)⟩, ⟨areaIndex (2,4,9),true,(355909/1000000)⟩, ⟨areaIndex (2,4,5),true,(326809/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 10,[11, 558, 529, 6, 544, 20, 44],⟨areaIndex (2,5,7),true,(103071/500000)⟩⟩, .regular ⟨.polynomial 67,[48, 33, 10, 559, 547, 27, 471],⟨areaIndex (1,7,9),true,(20623/200000)⟩⟩,
   .regular ⟨.polynomial 75,[526, 61, 569, 13, 18, 546, 45],⟨areaIndex (0,5,7),true,(35227/250000)⟩⟩, .regular ⟨.polynomial 49,[536, 13, 526, 16, 50, 546, 45],⟨areaIndex (3,8,9),true,(18573/125000)⟩⟩,
   .regular ⟨.polynomial 71,[587, 4, 564, 61, 11, 548, 33],⟨areaIndex (0,2,9),true,(150693/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 534, 25, 549, 42, 67, 475],⟨areaIndex (1,4,7),true,(12887/100000)⟩⟩,
   .regular ⟨.polynomial 52,[66, 529, 562, 22, 577, 20, 46],⟨areaIndex (0,1,8),true,(18293/100000)⟩⟩, .regular ⟨.polynomial 53,[66, 530, 550, 23, 578, 16, 47],⟨areaIndex (0,2,8),true,(22899/125000)⟩⟩,
   .regular ⟨.polynomial 68,[65, 531, 535, 24, 579, 532, 48],⟨areaIndex (0,7,8),true,(117767/1000000)⟩⟩, .regular ⟨.polynomial 54,[22, 533, 553, 56, 14, 17, 50],⟨areaIndex (3,4,7),true,(147397/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 533, 37, 57, 22, 534, 51],⟨areaIndex (3,7,8),true,(22451/200000)⟩⟩, .regular ⟨.polynomial 12,[4, 582, 567],⟨areaIndex (0,1,4),true,(36893/100000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(36893/100000)⟩, ⟨areaIndex (3,7,8),true,(22451/200000)⟩, ⟨areaIndex (3,4,7),true,(147397/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(117767/1000000)⟩, ⟨areaIndex (0,2,8),true,(22899/125000)⟩, ⟨areaIndex (0,1,8),true,(18293/100000)⟩,
   ⟨areaIndex (1,4,7),true,(12887/100000)⟩, ⟨areaIndex (0,2,9),true,(150693/1000000)⟩, ⟨areaIndex (3,8,9),true,(18573/125000)⟩,
   ⟨areaIndex (0,5,7),true,(35227/250000)⟩, ⟨areaIndex (1,7,9),true,(20623/200000)⟩, ⟨areaIndex (2,5,7),true,(103071/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 56,[4, 583, 555],⟨areaIndex (0,2,4),true,(46149/125000)⟩⟩, .regular ⟨.polynomial 74,[587, 584, 17],⟨areaIndex (0,3,4),true,(281561/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[585, 5, 541],⟨areaIndex (0,4,7),true,(303767/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 582, 539],⟨areaIndex (0,5,9),true,(81727/250000)⟩⟩,
   .regular ⟨.polynomial 15,[574, 10, 6],⟨areaIndex (1,3,4),true,(369267/1000000)⟩⟩, .regular ⟨.polynomial 57,[575, 42, 6],⟨areaIndex (1,3,8),true,(166617/500000)⟩⟩,
   .regular ⟨.polynomial 16,[574, 20, 546],⟨areaIndex (1,4,5),true,(10457/31250)⟩⟩, .regular ⟨.polynomial 17,[13, 17, 19],⟨areaIndex (1,4,9),true,(363339/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[563, 21, 548],⟨areaIndex (2,4,5),true,(81709/250000)⟩⟩, .regular ⟨.polynomial 19,[565, 51, 21],⟨areaIndex (2,4,9),true,(177959/500000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 52, 546],⟨areaIndex (2,5,9),true,(215353/500000)⟩⟩, .regular ⟨.polynomial 60,[556, 12, 548],⟨areaIndex (3,5,7),true,(59651/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(59651/200000)⟩, ⟨areaIndex (2,5,9),true,(215353/500000)⟩, ⟨areaIndex (2,4,9),true,(177959/500000)⟩,
   ⟨areaIndex (2,4,5),true,(81709/250000)⟩, ⟨areaIndex (1,4,9),true,(363339/1000000)⟩, ⟨areaIndex (1,4,5),true,(10457/31250)⟩,
   ⟨areaIndex (1,3,8),true,(166617/500000)⟩, ⟨areaIndex (1,3,4),true,(369267/1000000)⟩, ⟨areaIndex (0,5,9),true,(81727/250000)⟩,
   ⟨areaIndex (0,4,7),true,(303767/1000000)⟩, ⟨areaIndex (0,3,4),true,(281561/1000000)⟩, ⟨areaIndex (0,2,4),true,(46149/125000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 61,[557, 20, 547],⟨areaIndex (3,5,9),true,(41823/125000)⟩⟩, .regular ⟨.polynomial 21,[553, 28, 548],⟨areaIndex (4,5,9),true,(17073/50000)⟩⟩,
   .regular ⟨.polynomial 22,[44],⟨areaIndex (0,3,4),false,(12869/20000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,4),false,(630733/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (1,3,4),false,(63107/100000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,9),false,(168291/250000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,5),false,(322041/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,5,9),false,(32927/50000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (4,5,9),false,(284647/500000)⟩⟩, .regular ⟨.polynomial 64,[39],⟨areaIndex (1,2,5),true,(57863/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(168291/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 591, 606, 28, 42, 550],⟨areaIndex (0,8,9),false,(120127/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(120127/200000)⟩, ⟨areaIndex (2,3,4),false,(168291/250000)⟩, ⟨areaIndex (1,2,5),true,(57863/500000)⟩,
   ⟨areaIndex (4,5,9),false,(284647/500000)⟩, ⟨areaIndex (2,5,9),false,(32927/50000)⟩, ⟨areaIndex (2,4,5),false,(322041/500000)⟩,
   ⟨areaIndex (2,4,9),false,(168291/250000)⟩, ⟨areaIndex (1,3,4),false,(63107/100000)⟩, ⟨areaIndex (0,1,4),false,(630733/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(12869/20000)⟩, ⟨areaIndex (4,5,9),true,(17073/50000)⟩, ⟨areaIndex (3,5,9),true,(41823/125000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 592, 607, 29, 22, 19],⟨areaIndex (3,4,8),true,(47981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 593, 608, 30, 607, 17],⟨areaIndex (4,8,9),true,(155901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[554, 568, 605, 613, 621, 44, 598],⟨areaIndex (1,2,7),true,(19137/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 561, 606, 30, 609, 1],⟨areaIndex (4,7,9),true,(26319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[11, 30, 34, 598, 12, 13],⟨areaIndex (0,4,7),false,(68207/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[12, 31, 35, 599, 601, 587, 19],⟨areaIndex (2,7,9),true,(26349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[553, 18, 68, 600, 13, 23],⟨areaIndex (1,4,7),false,(350281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[554, 19, 69, 601, 49, 62],⟨areaIndex (2,3,7),true,(10107/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[553, 572, 46, 600, 5, 588, 43],⟨areaIndex (2,7,8),true,(52609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 35, 589, 1, 11, 65, 26],⟨areaIndex (1,5,7),true,(46631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 36, 590, 2, 68, 28, 602],⟨areaIndex (1,7,8),true,(128243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[517, 23, 46, 3, 517],⟨areaIndex (3,5,7),false,(149947/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(149947/250000)⟩, ⟨areaIndex (1,7,8),true,(128243/1000000)⟩, ⟨areaIndex (1,5,7),true,(46631/200000)⟩,
   ⟨areaIndex (2,7,8),true,(52609/500000)⟩, ⟨areaIndex (2,3,7),true,(10107/100000)⟩, ⟨areaIndex (1,4,7),false,(350281/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(26349/200000)⟩, ⟨areaIndex (0,4,7),false,(68207/125000)⟩, ⟨areaIndex (4,7,9),true,(26319/200000)⟩,
   ⟨areaIndex (1,2,7),true,(19137/200000)⟩, ⟨areaIndex (4,8,9),true,(155901/1000000)⟩, ⟨areaIndex (3,4,8),true,(47981/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[0, 573, 37, 581, 54, 14, 9],⟨areaIndex (1,2,8),true,(102543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 574, 38, 582, 68, 48],⟨areaIndex (2,5,8),true,(14127/100000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 575],⟨areaIndex (1,3,5),true,(728093/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 576],⟨areaIndex (2,3,5),true,(176267/250000)⟩⟩,
   .regular ⟨.polynomial 72,[626, 623, 15],⟨areaIndex (0,3,4),true,(140981/500000)⟩⟩, .regular ⟨.polynomial 36,[47, 51, 13],⟨areaIndex (1,4,9),true,(18179/50000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 52, 578],⟨areaIndex (1,5,9),true,(42927/100000)⟩⟩, .regular ⟨.polynomial 38,[11, 599, 45],⟨areaIndex (2,3,4),true,(341467/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 11, 45],⟨areaIndex (2,3,8),true,(318543/1000000)⟩⟩, .regular ⟨.polynomial 40,[600, 7, 585],⟨areaIndex (2,4,5),true,(32727/100000)⟩⟩,
   .regular ⟨.polynomial 41,[602, 16, 18],⟨areaIndex (2,4,9),true,(17817/50000)⟩⟩, .regular ⟨.polynomial 42,[58, 17, 583],⟨areaIndex (2,5,9),true,(430887/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(430887/1000000)⟩, ⟨areaIndex (2,4,9),true,(17817/50000)⟩, ⟨areaIndex (2,4,5),true,(32727/100000)⟩,
   ⟨areaIndex (2,3,8),true,(318543/1000000)⟩, ⟨areaIndex (2,3,4),true,(341467/1000000)⟩, ⟨areaIndex (1,5,9),true,(42927/100000)⟩,
   ⟨areaIndex (1,4,9),true,(18179/50000)⟩, ⟨areaIndex (0,3,4),true,(140981/500000)⟩, ⟨areaIndex (2,3,5),true,(176267/250000)⟩,
   ⟨areaIndex (1,3,5),true,(728093/1000000)⟩, ⟨areaIndex (2,5,8),true,(14127/100000)⟩, ⟨areaIndex (1,2,8),true,(102543/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 45,[588, 22, 583],⟨areaIndex (4,5,9),true,(341901/1000000)⟩⟩, .regular ⟨.polynomial 2,[644, 631, 49, 56, 580],⟨areaIndex (0,1,9),true,(5451/40000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 608, 622, 10, 30],⟨areaIndex (1,2,3),true,(115913/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 39, 621, 11, 574],⟨areaIndex (2,3,7),true,(101137/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 620, 635, 47, 36],⟨areaIndex (3,4,8),true,(48011/500000)⟩⟩, .regular ⟨.polynomial 3,[636, 11, 635, 621, 37],⟨areaIndex (4,8,9),true,(155937/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 591, 20, 599, 18],⟨areaIndex (1,5,8),true,(74523/500000)⟩⟩, .regular ⟨.polynomial 70,[15, 592, 66, 600, 19],⟨areaIndex (2,5,8),true,(141287/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[638, 590, 635, 2, 32],⟨areaIndex (4,7,9),true,(329/2500)⟩⟩, .regular ⟨.polynomial 10,[11, 627, 598, 6, 613, 18, 40],⟨areaIndex (2,5,7),true,(206773/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[45, 31, 10, 628, 616, 24, 540],⟨areaIndex (1,7,9),true,(20677/200000)⟩⟩, .regular ⟨.polynomial 75,[595, 58, 638, 13, 55, 615, 41],⟨areaIndex (0,5,7),true,(70691/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(70691/500000)⟩, ⟨areaIndex (1,7,9),true,(20677/200000)⟩, ⟨areaIndex (2,5,7),true,(206773/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(329/2500)⟩, ⟨areaIndex (2,5,8),true,(141287/1000000)⟩, ⟨areaIndex (1,5,8),true,(74523/500000)⟩,
   ⟨areaIndex (4,8,9),true,(155937/1000000)⟩, ⟨areaIndex (3,4,8),true,(48011/500000)⟩, ⟨areaIndex (2,3,7),true,(101137/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(115913/1000000)⟩, ⟨areaIndex (0,1,9),true,(5451/40000)⟩, ⟨areaIndex (4,5,9),true,(341901/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 49,[605, 13, 595, 16, 47, 615, 41],⟨areaIndex (3,8,9),true,(37267/250000)⟩⟩, .regular ⟨.polynomial 71,[656, 4, 633, 58, 11, 617, 30],⟨areaIndex (0,2,9),true,(151771/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 603, 23, 618, 40, 64, 544],⟨areaIndex (1,4,7),true,(64559/500000)⟩⟩, .regular ⟨.polynomial 52,[63, 598, 631, 59, 646, 20, 42],⟨areaIndex (0,1,8),true,(183797/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[63, 599, 619, 60, 647, 16, 43],⟨areaIndex (0,2,8),true,(23013/125000)⟩⟩, .regular ⟨.polynomial 68,[62, 600, 604, 61, 648, 601, 44],⟨areaIndex (0,7,8),true,(118219/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 602, 622, 53, 14, 17, 46],⟨areaIndex (3,4,7),true,(147981/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 602, 34, 54, 22, 603, 47],⟨areaIndex (3,7,8),true,(4509/40000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 651, 636],⟨areaIndex (0,1,4),true,(369797/1000000)⟩⟩, .regular ⟨.polynomial 56,[4, 652, 624],⟨areaIndex (0,2,4),true,(46263/125000)⟩⟩,
   .regular ⟨.polynomial 74,[656, 653, 17],⟨areaIndex (0,3,4),true,(141011/500000)⟩⟩, .regular ⟨.polynomial 69,[654, 5, 610],⟨areaIndex (0,4,7),true,(304219/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(304219/1000000)⟩, ⟨areaIndex (0,3,4),true,(141011/500000)⟩, ⟨areaIndex (0,2,4),true,(46263/125000)⟩,
   ⟨areaIndex (0,1,4),true,(369797/1000000)⟩, ⟨areaIndex (3,7,8),true,(4509/40000)⟩, ⟨areaIndex (3,4,7),true,(147981/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(118219/1000000)⟩, ⟨areaIndex (0,2,8),true,(23013/125000)⟩, ⟨areaIndex (0,1,8),true,(183797/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(64559/500000)⟩, ⟨areaIndex (0,2,9),true,(151771/1000000)⟩, ⟨areaIndex (3,8,9),true,(37267/250000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 14,[12, 651, 608],⟨areaIndex (0,5,9),true,(163691/500000)⟩⟩, .regular ⟨.polynomial 15,[643, 10, 6],⟨areaIndex (1,3,4),true,(370099/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[644, 39, 6],⟨areaIndex (1,3,8),true,(20873/62500)⟩⟩, .regular ⟨.polynomial 16,[643, 20, 615],⟨areaIndex (1,4,5),true,(167523/500000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 17, 19],⟨areaIndex (1,4,9),true,(364103/1000000)⟩⟩, .regular ⟨.polynomial 18,[632, 21, 617],⟨areaIndex (2,4,5),true,(327287/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[634, 48, 21],⟨areaIndex (2,4,9),true,(71269/200000)⟩⟩, .regular ⟨.polynomial 20,[21, 49, 615],⟨areaIndex (2,5,9),true,(215759/500000)⟩⟩,
   .regular ⟨.polynomial 60,[625, 12, 617],⟨areaIndex (3,5,7),true,(11949/40000)⟩⟩, .regular ⟨.polynomial 61,[626, 20, 616],⟨areaIndex (3,5,9),true,(83767/250000)⟩⟩,
   .regular ⟨.polynomial 21,[622, 28, 617],⟨areaIndex (4,5,9),true,(341937/1000000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,1,4),false,(629901/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(629901/1000000)⟩, ⟨areaIndex (4,5,9),true,(341937/1000000)⟩, ⟨areaIndex (3,5,9),true,(83767/250000)⟩,
   ⟨areaIndex (3,5,7),true,(11949/40000)⟩, ⟨areaIndex (2,5,9),true,(215759/500000)⟩, ⟨areaIndex (2,4,9),true,(71269/200000)⟩,
   ⟨areaIndex (2,4,5),true,(327287/1000000)⟩, ⟨areaIndex (1,4,9),true,(364103/1000000)⟩, ⟨areaIndex (1,4,5),true,(167523/500000)⟩,
   ⟨areaIndex (1,3,8),true,(20873/62500)⟩, ⟨areaIndex (1,3,4),true,(370099/1000000)⟩, ⟨areaIndex (0,5,9),true,(163691/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 23,[15],⟨areaIndex (1,3,4),false,(630203/1000000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,9),false,(672713/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(128731/200000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,5,9),false,(658063/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (4,5,9),false,(284241/500000)⟩⟩, .support 27 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [20, 60] ⟨areaIndex (0,1,7),true,(172551/1000000)⟩,
   .regular ⟨.polynomial 64,[39],⟨areaIndex (1,2,5),true,(115913/1000000)⟩⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(672713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[8, 660, 675, 28, 42, 619],⟨areaIndex (0,8,9),false,(600127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 661, 676, 29, 22, 19],⟨areaIndex (3,4,8),true,(2407/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 662, 677, 30, 676, 17],⟨areaIndex (4,8,9),true,(7811/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[623, 637, 674, 682, 690, 44, 667],⟨areaIndex (1,2,7),true,(95707/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(95707/1000000)⟩, ⟨areaIndex (4,8,9),true,(7811/50000)⟩, ⟨areaIndex (3,4,8),true,(2407/25000)⟩,
   ⟨areaIndex (0,8,9),false,(600127/1000000)⟩, ⟨areaIndex (2,3,4),false,(672713/1000000)⟩, ⟨areaIndex (1,2,5),true,(115913/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(172551/1000000)⟩, ⟨areaIndex (4,5,9),false,(284241/500000)⟩, ⟨areaIndex (2,5,9),false,(658063/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(128731/200000)⟩, ⟨areaIndex (2,4,9),false,(672713/1000000)⟩, ⟨areaIndex (1,3,4),false,(630203/1000000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 630, 675, 30, 678, 1],⟨areaIndex (4,7,9),true,(32939/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[12, 30, 34, 667, 669, 655, 18],⟨areaIndex (2,7,9),true,(65931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[621, 17, 64, 668, 13, 22],⟨areaIndex (1,4,7),false,(174709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[622, 18, 65, 669, 48, 59],⟨areaIndex (2,3,7),true,(12649/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[621, 640, 45, 668, 4, 656, 42],⟨areaIndex (2,7,8),true,(105287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 34, 657, 1, 10, 62, 25],⟨areaIndex (1,5,7),true,(233507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 35, 658, 2, 65, 27, 670],⟨areaIndex (1,7,8),true,(32103/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[585, 22, 45, 3, 585],⟨areaIndex (3,5,7),false,(119807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[0, 641, 36, 649, 65, 2],⟨areaIndex (1,5,8),true,(18661/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 642, 37, 650, 65, 47],⟨areaIndex (2,5,8),true,(141563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[17, 641, 11, 646, 20, 18],⟨areaIndex (2,8,9),false,(139659/250000)⟩⟩, .regular ⟨.polynomial 31,[4, 644],⟨areaIndex (1,3,5),true,(364131/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(364131/500000)⟩, ⟨areaIndex (2,8,9),false,(139659/250000)⟩, ⟨areaIndex (2,5,8),true,(141563/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18661/125000)⟩, ⟨areaIndex (3,5,7),false,(119807/200000)⟩, ⟨areaIndex (1,7,8),true,(32103/250000)⟩,
   ⟨areaIndex (1,5,7),true,(233507/1000000)⟩, ⟨areaIndex (2,7,8),true,(105287/1000000)⟩, ⟨areaIndex (2,3,7),true,(12649/125000)⟩,
   ⟨areaIndex (1,4,7),false,(174709/500000)⟩, ⟨areaIndex (2,7,9),true,(65931/500000)⟩, ⟨areaIndex (4,7,9),true,(32939/250000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 32,[7, 645],⟨areaIndex (2,3,5),true,(705137/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 696, 679],⟨areaIndex (0,1,3),true,(358551/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[696, 693, 16],⟨areaIndex (0,3,4),true,(7057/25000)⟩⟩, .regular ⟨.polynomial 76,[679, 6, 651],⟨areaIndex (1,4,5),true,(41911/125000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 53, 15],⟨areaIndex (1,4,9),true,(364259/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 54, 649],⟨areaIndex (1,5,9),true,(107473/250000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 670, 47],⟨areaIndex (2,3,4),true,(342173/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 14, 47],⟨areaIndex (2,3,8),true,(79801/250000)⟩⟩,
   .regular ⟨.polynomial 40,[671, 10, 656],⟨areaIndex (2,4,5),true,(327563/1000000)⟩⟩, .regular ⟨.polynomial 41,[673, 19, 20],⟨areaIndex (2,4,9),true,(178309/500000)⟩⟩,
   .regular ⟨.polynomial 42,[60, 20, 654],⟨areaIndex (2,5,9),true,(86327/200000)⟩⟩, .regular ⟨.polynomial 45,[659, 24, 654],⟨areaIndex (4,5,9),true,(17111/50000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(17111/50000)⟩, ⟨areaIndex (2,5,9),true,(86327/200000)⟩, ⟨areaIndex (2,4,9),true,(178309/500000)⟩,
   ⟨areaIndex (2,4,5),true,(327563/1000000)⟩, ⟨areaIndex (2,3,8),true,(79801/250000)⟩, ⟨areaIndex (2,3,4),true,(342173/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(107473/250000)⟩, ⟨areaIndex (1,4,9),true,(364259/1000000)⟩, ⟨areaIndex (1,4,5),true,(41911/125000)⟩,
   ⟨areaIndex (0,3,4),true,(7057/25000)⟩, ⟨areaIndex (0,1,3),true,(358551/1000000)⟩, ⟨areaIndex (2,3,5),true,(705137/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 2,[715, 702, 51, 58, 651],⟨areaIndex (0,1,9),true,(219/1600)⟩⟩, .regular ⟨.polynomial 47,[30, 679, 693, 12, 33],⟨areaIndex (1,2,3),true,(116033/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 41, 692, 13, 645],⟨areaIndex (2,3,7),true,(50617/500000)⟩⟩, .regular ⟨.polynomial 77,[1, 41, 15, 681, 605],⟨areaIndex (1,3,9),true,(58769/500000)⟩⟩,
   .regular ⟨.polynomial 73,[13, 692, 707, 50, 40],⟨areaIndex (3,4,8),true,(48159/500000)⟩⟩, .regular ⟨.polynomial 3,[708, 12, 707, 693, 41],⟨areaIndex (4,8,9),true,(156243/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[27, 39, 14, 682, 667],⟨areaIndex (1,2,4),false,(173587/250000)⟩⟩, .regular ⟨.polynomial 66,[19, 664, 25, 672, 23],⟨areaIndex (1,5,8),true,(74657/500000)⟩⟩,
   .regular ⟨.polynomial 70,[19, 665, 70, 673, 24],⟨areaIndex (2,5,8),true,(141573/1000000)⟩⟩, .regular ⟨.polynomial 9,[711, 663, 708, 3, 36],⟨areaIndex (4,7,9),true,(131759/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[60, 700, 686, 20, 58, 8, 45],⟨areaIndex (0,2,7),true,(163541/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 701, 672, 9, 687, 23, 46],⟨areaIndex (2,5,7),true,(207179/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(207179/1000000)⟩, ⟨areaIndex (0,2,7),true,(163541/1000000)⟩, ⟨areaIndex (4,7,9),true,(131759/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(141573/1000000)⟩, ⟨areaIndex (1,5,8),true,(74657/500000)⟩, ⟨areaIndex (1,2,4),false,(173587/250000)⟩,
   ⟨areaIndex (4,8,9),true,(156243/1000000)⟩, ⟨areaIndex (3,4,8),true,(48159/500000)⟩, ⟨areaIndex (1,3,9),true,(58769/500000)⟩,
   ⟨areaIndex (2,3,7),true,(50617/500000)⟩, ⟨areaIndex (1,2,3),true,(116033/1000000)⟩, ⟨areaIndex (0,1,9),true,(219/1600)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 67,[50, 36, 13, 702, 690, 30, 614],⟨areaIndex (1,7,9),true,(103557/1000000)⟩⟩, .regular ⟨.polynomial 75,[669, 63, 712, 16, 60, 689, 47],⟨areaIndex (0,5,7),true,(141709/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[679, 16, 669, 19, 52, 689, 47],⟨areaIndex (3,8,9),true,(149379/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 676, 27, 691, 44, 68, 617],⟨areaIndex (1,4,7),true,(129277/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[67, 671, 704, 63, 719, 22, 47],⟨areaIndex (0,1,8),true,(184381/1000000)⟩⟩, .regular ⟨.polynomial 68,[65, 672, 676, 64, 720, 673, 48],⟨areaIndex (0,7,8),true,(5927/50000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 674, 694, 56, 15, 18, 50],⟨areaIndex (3,4,7),true,(37089/250000)⟩⟩, .regular ⟨.polynomial 55,[16, 674, 38, 57, 23, 675, 51],⟨areaIndex (3,7,8),true,(113027/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 723, 708],⟨areaIndex (0,1,4),true,(370381/1000000)⟩⟩, .regular ⟨.polynomial 74,[727, 724, 16],⟨areaIndex (0,3,4),true,(141159/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 721, 678],⟨areaIndex (0,5,9),true,(327709/1000000)⟩⟩, .regular ⟨.polynomial 15,[713, 7, 4],⟨areaIndex (1,3,4),true,(370633/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(370633/1000000)⟩, ⟨areaIndex (0,5,9),true,(327709/1000000)⟩, ⟨areaIndex (0,3,4),true,(141159/500000)⟩,
   ⟨areaIndex (0,1,4),true,(370381/1000000)⟩, ⟨areaIndex (3,7,8),true,(113027/1000000)⟩, ⟨areaIndex (3,4,7),true,(37089/250000)⟩,
   ⟨areaIndex (0,7,8),true,(5927/50000)⟩, ⟨areaIndex (0,1,8),true,(184381/1000000)⟩, ⟨areaIndex (1,4,7),true,(129277/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(149379/1000000)⟩, ⟨areaIndex (0,5,7),true,(141709/1000000)⟩, ⟨areaIndex (1,7,9),true,(103557/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 57,[714, 41, 4],⟨areaIndex (1,3,8),true,(334439/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 12, 15],⟨areaIndex (1,4,9),true,(364593/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[44, 13, 682],⟨areaIndex (1,5,9),true,(26879/62500)⟩⟩, .regular ⟨.polynomial 58,[24, 703, 8],⟨areaIndex (2,3,4),true,(34259/100000)⟩⟩,
   .regular ⟨.polynomial 18,[703, 19, 688],⟨areaIndex (2,4,5),true,(327573/1000000)⟩⟩, .regular ⟨.polynomial 19,[705, 51, 19],⟨areaIndex (2,4,9),true,(356621/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 52, 686],⟨areaIndex (2,5,9),true,(432041/1000000)⟩⟩, .regular ⟨.polynomial 60,[696, 11, 688],⟨areaIndex (3,5,7),true,(299027/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[697, 17, 687],⟨areaIndex (3,5,9),true,(335379/1000000)⟩⟩, .regular ⟨.polynomial 21,[693, 27, 688],⟨areaIndex (4,5,9),true,(342243/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (0,1,3),false,(358841/500000)⟩⟩, .regular ⟨.polynomial 22,[45],⟨areaIndex (0,3,4),false,(641449/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(641449/1000000)⟩, ⟨areaIndex (0,1,3),false,(358841/500000)⟩, ⟨areaIndex (4,5,9),true,(342243/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(335379/1000000)⟩, ⟨areaIndex (3,5,7),true,(299027/1000000)⟩, ⟨areaIndex (2,5,9),true,(432041/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(356621/1000000)⟩, ⟨areaIndex (2,4,5),true,(327573/1000000)⟩, ⟨areaIndex (2,3,4),true,(34259/100000)⟩,
   ⟨areaIndex (1,5,9),true,(26879/62500)⟩, ⟨areaIndex (1,4,9),true,(364593/1000000)⟩, ⟨areaIndex (1,3,8),true,(334439/1000000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 23,[12],⟨areaIndex (0,1,4),false,(629367/1000000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (1,3,4),false,(629619/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9],⟨areaIndex (2,4,9),false,(672427/1000000)⟩⟩, .regular ⟨.polynomial 24,[9],⟨areaIndex (2,4,5),false,(643379/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,5,9),false,(657757/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (4,5,9),false,(567959/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[40],⟨areaIndex (1,2,5),true,(116033/1000000)⟩⟩, .regular ⟨.polynomial 28,[54],⟨areaIndex (3,4,5),false,(294863/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15],⟨areaIndex (2,3,4),false,(672427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[8, 733, 748, 28, 8],⟨areaIndex (0,1,8),false,(443367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[9, 734, 749, 29, 761, 697],⟨areaIndex (0,2,8),false,(303649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[10, 735, 750, 30, 57, 11],⟨areaIndex (0,3,8),false,(398897/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(398897/1000000)⟩, ⟨areaIndex (0,2,8),false,(303649/500000)⟩, ⟨areaIndex (0,1,8),false,(443367/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(672427/1000000)⟩, ⟨areaIndex (3,4,5),false,(294863/1000000)⟩, ⟨areaIndex (1,2,5),true,(116033/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(567959/1000000)⟩, ⟨areaIndex (2,5,9),false,(657757/1000000)⟩, ⟨areaIndex (2,4,5),false,(643379/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(672427/1000000)⟩, ⟨areaIndex (1,3,4),false,(629619/1000000)⟩, ⟨areaIndex (0,1,4),false,(629367/1000000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[11, 736, 751, 31, 47, 695],⟨areaIndex (0,8,9),false,(2999/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[12, 737, 752, 32, 702, 42],⟨areaIndex (1,2,8),false,(566223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[13, 738, 753, 33, 15, 12],⟨areaIndex (1,3,8),false,(585833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[14, 739, 754, 34, 29, 27],⟨areaIndex (3,4,8),true,(24121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[15, 740, 755, 35, 754, 26],⟨areaIndex (4,8,9),true,(6257/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[701, 715, 752, 760, 768, 51, 745],⟨areaIndex (1,2,7),true,(95721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[5, 708, 753, 36, 756, 1],⟨areaIndex (4,7,9),true,(131859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, false⟩,[17, 36, 39, 745, 9, 7, 758],⟨areaIndex (0,7,8),false,(355011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[18, 37, 40, 746, 748, 734, 26],⟨areaIndex (2,7,9),true,(131939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[19, 38, 41, 747, 19],⟨areaIndex (3,4,7),false,(203671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[701, 26, 76, 748, 56, 69],⟨areaIndex (2,3,7),true,(10127/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[700, 719, 51, 747, 5, 735, 47],⟨areaIndex (2,7,8),true,(26333/250000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(26333/250000)⟩, ⟨areaIndex (2,3,7),true,(10127/100000)⟩, ⟨areaIndex (3,4,7),false,(203671/500000)⟩,
   ⟨areaIndex (2,7,9),true,(131939/1000000)⟩, ⟨areaIndex (0,7,8),false,(355011/1000000)⟩, ⟨areaIndex (4,7,9),true,(131859/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(95721/1000000)⟩, ⟨areaIndex (4,8,9),true,(6257/40000)⟩, ⟨areaIndex (3,4,8),true,(24121/250000)⟩,
   ⟨areaIndex (1,3,8),false,(585833/1000000)⟩, ⟨areaIndex (1,2,8),false,(566223/1000000)⟩, ⟨areaIndex (0,8,9),false,(2999/5000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[662, 28, 48, 1, 662],⟨areaIndex (3,5,7),false,(598551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[20, 717, 4, 49, 20],⟨areaIndex (2,5,7),false,(216409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[21, 718, 5, 50, 21],⟨areaIndex (2,7,9),false,(178789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[22, 719, 6, 51, 23, 21],⟨areaIndex (4,5,7),false,(490569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, false⟩,[23, 720, 7, 52, 25, 22],⟨areaIndex (4,7,9),false,(439673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, true⟩,[78, 719, 8, 5, 18, 715],⟨areaIndex (0,2,7),false,(132161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[79, 720, 9, 6, 16, 711],⟨areaIndex (1,2,7),false,(14149/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, true⟩,[6, 724, 47, 732, 8, 5],⟨areaIndex (2,7,8),false,(56517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 725, 727, 728, 24, 10],⟨areaIndex (3,4,8),false,(308797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[5, 726, 728, 729, 739, 8],⟨areaIndex (3,5,8),false,(353979/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(353979/1000000)⟩, ⟨areaIndex (3,4,8),false,(308797/1000000)⟩, ⟨areaIndex (2,7,8),false,(56517/200000)⟩,
   ⟨areaIndex (1,2,7),false,(14149/31250)⟩, ⟨areaIndex (0,2,7),false,(132161/250000)⟩, ⟨areaIndex (4,7,9),false,(439673/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(490569/1000000)⟩, ⟨areaIndex (2,7,9),false,(178789/500000)⟩, ⟨areaIndex (2,5,7),false,(216409/500000)⟩,
   ⟨areaIndex (3,5,7),false,(598551/1000000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(358841/500000)⟩, ⟨areaIndex (0,1,4),true,(370381/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(629367/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(184381/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(443367/1000000)⟩, ⟨areaIndex (0,2,7),true,(163541/1000000)⟩, ⟨areaIndex (0,2,7),false,(132161/250000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(327709/1000000)⟩, ⟨areaIndex (0,7,8),true,(5927/50000)⟩, ⟨areaIndex (0,7,8),false,(355011/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(116033/1000000)⟩, ⟨areaIndex (1,2,5),true,(116033/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(95721/1000000)⟩, ⟨areaIndex (1,2,7),false,(14149/31250)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(629619/1000000)⟩, ⟨areaIndex (1,3,5),true,(364131/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(334439/1000000)⟩, ⟨areaIndex (1,3,8),false,(585833/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(58769/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(364593/1000000)⟩, ⟨areaIndex (1,5,9),true,(26879/62500)⟩, ⟨areaIndex (1,5,9),false,(46756503/48828125)⟩,
   ⟨areaIndex (2,3,4),true,(34259/100000)⟩, ⟨areaIndex (2,3,4),false,(672427/1000000)⟩, ⟨areaIndex (2,3,5),true,(705137/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(10127/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,4,5),true,(327573/1000000)⟩, ⟨areaIndex (2,4,5),false,(643379/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(356621/1000000)⟩, ⟨areaIndex (2,5,7),true,(207179/1000000)⟩, ⟨areaIndex (2,5,7),false,(216409/500000)⟩,
   ⟨areaIndex (2,5,9),true,(432041/1000000)⟩, ⟨areaIndex (2,5,9),false,(657757/1000000)⟩, ⟨areaIndex (2,7,8),true,(26333/250000)⟩,
   ⟨areaIndex (2,7,8),false,(56517/200000)⟩, ⟨areaIndex (2,7,9),true,(131939/1000000)⟩, ⟨areaIndex (2,7,9),false,(178789/500000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(294863/1000000)⟩, ⟨areaIndex (3,4,7),true,(37089/250000)⟩,
   ⟨areaIndex (3,4,8),true,(24121/250000)⟩, ⟨areaIndex (3,4,8),false,(308797/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(353979/1000000)⟩, ⟨areaIndex (3,5,9),true,(335379/1000000)⟩, ⟨areaIndex (3,7,8),true,(113027/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,7),false,(490569/1000000)⟩, ⟨areaIndex (4,5,9),true,(342243/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(567959/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(131859/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(439673/1000000)⟩, ⟨areaIndex (4,8,9),true,(6257/40000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hsub : exported.all (state58.contains) = true := by decide +kernel
  intro e he
  exact hb59 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppmStage2
