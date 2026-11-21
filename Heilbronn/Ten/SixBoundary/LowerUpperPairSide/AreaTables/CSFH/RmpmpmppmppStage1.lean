module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(682417/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((459729/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((56281/200000),(907/1000)), ((121541/1000000),(689413/1000000)), ((21133/200000),(758581/1000000)), ((201059/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(165543469/250000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(135333079037/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(19723292181/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (165543469/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (135333079037/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 4 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 7 0 1 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 1 2 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,5,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,4,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 7 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,5,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (2,4,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 4 3 5 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (3,5,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation52 : Relation := .six 2 4 0 7 8 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,7,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 7 0 1 3 4

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,4,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 4 0 5 7 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 7 0 1 2 9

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 58, 53],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 58, 17],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 59, 54],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 38, 32],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 3,[72, 60, 70, 67, 14],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 4,[41, 37, 40, 38, 6],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩,
   .regular ⟨.polynomial 5,[63, 47, 62, 48, 18],⟨areaIndex (4,8,9),true,(57349/500000)⟩⟩, .regular ⟨.polynomial 6,[56, 29, 52, 1, 7],⟨areaIndex (1,5,7),true,(50843/500000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 23, 0, 29, 4],⟨areaIndex (1,5,8),true,(47471/500000)⟩⟩, .regular ⟨.polynomial 8,[45, 24, 3, 30, 5],⟨areaIndex (2,5,8),true,(47613/500000)⟩⟩,
   .regular ⟨.polynomial 9,[68, 24, 63, 29, 9],⟨areaIndex (0,5,7),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 10,[68, 49, 63, 53, 8],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (0,5,7),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(47613/500000)⟩,
   ⟨areaIndex (1,5,8),true,(47471/500000)⟩, ⟨areaIndex (1,5,7),true,(50843/500000)⟩, ⟨areaIndex (4,8,9),true,(57349/500000)⟩,
   ⟨areaIndex (2,5,7),true,(20813/200000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[69, 39, 64, 43, 9],⟨areaIndex (0,2,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 12,[8, 43, 69, 59, 15],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 13,[70, 27, 67, 7, 12],⟨areaIndex (4,7,9),true,(27087/250000)⟩⟩, .regular ⟨.polynomial 14,[48, 59, 34, 66, 47, 60, 20],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[82, 44, 72, 64, 11, 48, 18],⟨areaIndex (0,2,7),true,(111857/1000000)⟩⟩, .regular ⟨.polynomial 16,[67, 39, 49, 62, 65, 43, 17],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 75, 60],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 76, 50],⟨areaIndex (0,2,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 73, 34],⟨areaIndex (0,5,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 20,[65, 3, 46],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 13, 40],⟨areaIndex (1,4,5),true,(140471/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 62, 8],⟨areaIndex (1,4,9),true,(152019/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(152019/500000)⟩, ⟨areaIndex (1,4,5),true,(140471/500000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩,
   ⟨areaIndex (0,5,9),true,(144063/500000)⟩, ⟨areaIndex (0,2,4),true,(144063/500000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩,
   ⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (0,2,7),true,(111857/1000000)⟩, ⟨areaIndex (2,5,7),true,(130197/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(27087/250000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩, ⟨areaIndex (0,2,8),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[55, 14, 42],⟨areaIndex (2,4,5),true,(140613/500000)⟩⟩, .regular ⟨.polynomial 24,[57, 53, 10],⟨areaIndex (2,4,9),true,(73587/250000)⟩⟩,
   .regular ⟨.polynomial 25,[88],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (1,3,4),false,(355937/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(359387/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(176413/250000)⟩⟩, .regular ⟨.polynomial 28,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[68],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (2,3,4),false,(359387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 76, 91, 22, 29, 41],⟨areaIndex (0,8,9),false,(636571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 77, 92, 23, 8, 6],⟨areaIndex (1,3,8),false,(625423/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(625423/1000000)⟩, ⟨areaIndex (0,8,9),false,(636571/1000000)⟩, ⟨areaIndex (2,3,4),false,(359387/500000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,5),false,(176413/250000)⟩,
   ⟨areaIndex (2,4,9),false,(359387/500000)⟩, ⟨areaIndex (1,3,4),false,(355937/500000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(73587/250000)⟩, ⟨areaIndex (2,4,5),true,(140613/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 78, 93, 24, 92, 12],⟨areaIndex (4,8,9),true,(16311/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[44, 0, 89, 94, 46, 7],⟨areaIndex (2,8,9),false,(317217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 51, 91, 92, 100, 62, 61],⟨areaIndex (3,4,7),true,(120173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 52, 92, 93, 95, 2],⟨areaIndex (4,7,9),true,(120453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 60, 80, 84, 86, 74, 67],⟨areaIndex (2,7,9),true,(60329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[44, 59, 32, 83, 89, 73, 25],⟨areaIndex (2,7,8),true,(24231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 3, 74, 77, 110, 109, 23],⟨areaIndex (0,1,7),true,(17789/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 4, 75, 78, 92, 88, 20],⟨areaIndex (1,5,7),true,(97539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 5, 76, 79, 91, 87, 86],⟨areaIndex (1,7,8),true,(23413/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 6, 77, 80, 13, 71],⟨areaIndex (3,5,7),false,(33013/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 7, 78, 81, 15, 13],⟨areaIndex (4,5,7),false,(562641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[9, 60, 6, 5, 111, 102, 26],⟨areaIndex (0,5,7),true,(122809/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(122809/1000000)⟩, ⟨areaIndex (4,5,7),false,(562641/1000000)⟩, ⟨areaIndex (3,5,7),false,(33013/50000)⟩,
   ⟨areaIndex (1,7,8),true,(23413/200000)⟩, ⟨areaIndex (1,5,7),true,(97539/500000)⟩, ⟨areaIndex (0,1,7),true,(17789/125000)⟩,
   ⟨areaIndex (2,7,8),true,(24231/250000)⟩, ⟨areaIndex (2,7,9),true,(60329/500000)⟩, ⟨areaIndex (4,7,9),true,(120453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120173/1000000)⟩, ⟨areaIndex (2,8,9),false,(317217/500000)⟩, ⟨areaIndex (4,8,9),true,(16311/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 61, 7, 6, 85, 72, 71],⟨areaIndex (3,4,7),true,(24053/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 64, 69, 70, 85, 33],⟨areaIndex (2,5,8),true,(116091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 65, 67, 68, 31, 115, 7],⟨areaIndex (0,1,8),true,(133403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 66, 68, 69, 31, 115, 34],⟨areaIndex (0,2,8),true,(128369/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 67],⟨areaIndex (1,3,5),true,(143383/200000)⟩⟩, .regular ⟨.polynomial 31,[11, 68],⟨areaIndex (2,3,5),true,(348387/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 114, 98],⟨areaIndex (0,1,3),true,(41039/125000)⟩⟩, .regular ⟨.polynomial 33,[4, 112, 97],⟨areaIndex (0,1,4),true,(319403/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 113, 87],⟨areaIndex (0,2,4),true,(314369/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 110, 71],⟨areaIndex (0,5,9),true,(308809/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 97, 18],⟨areaIndex (1,4,9),true,(316143/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 98, 72],⟨areaIndex (1,8,9),true,(60613/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(60613/200000)⟩, ⟨areaIndex (1,4,9),true,(316143/1000000)⟩, ⟨areaIndex (0,5,9),true,(308809/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(314369/1000000)⟩, ⟨areaIndex (0,1,4),true,(319403/1000000)⟩, ⟨areaIndex (0,1,3),true,(41039/125000)⟩,
   ⟨areaIndex (2,3,5),true,(348387/500000)⟩, ⟨areaIndex (1,3,5),true,(143383/200000)⟩, ⟨areaIndex (0,2,8),true,(128369/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(133403/1000000)⟩, ⟨areaIndex (2,5,8),true,(116091/1000000)⟩, ⟨areaIndex (3,4,7),true,(24053/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[95, 92, 11],⟨areaIndex (2,3,4),true,(61253/200000)⟩⟩, .regular ⟨.polynomial 39,[92, 11, 79],⟨areaIndex (2,4,5),true,(302091/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 21, 75],⟨areaIndex (2,8,9),true,(155291/500000)⟩⟩, .regular ⟨.polynomial 3,[131, 119, 7, 49, 73],⟨areaIndex (0,1,9),true,(110961/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[132, 11, 129, 115, 37],⟨areaIndex (1,2,5),true,(26117/250000)⟩⟩, .regular ⟨.polynomial 5,[122, 6, 121, 107, 37],⟨areaIndex (4,8,9),true,(13207/100000)⟩⟩,
   .regular ⟨.polynomial 42,[131, 12, 127, 1, 70],⟨areaIndex (0,2,5),true,(94879/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 82, 23, 88, 21],⟨areaIndex (1,5,8),true,(128457/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 83, 52, 89, 22],⟨areaIndex (2,5,8),true,(116481/1000000)⟩⟩, .regular ⟨.polynomial 13,[125, 82, 122, 3, 34],⟨areaIndex (4,7,9),true,(30171/250000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 114, 89, 121, 102, 17, 41],⟨areaIndex (2,5,7),true,(42393/250000)⟩⟩, .regular ⟨.polynomial 15,[15, 30, 127, 119, 7, 103, 73],⟨areaIndex (0,2,7),true,(63401/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(63401/500000)⟩, ⟨areaIndex (2,5,7),true,(42393/250000)⟩, ⟨areaIndex (4,7,9),true,(30171/250000)⟩,
   ⟨areaIndex (2,5,8),true,(116481/1000000)⟩, ⟨areaIndex (1,5,8),true,(128457/1000000)⟩, ⟨areaIndex (0,2,5),true,(94879/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(13207/100000)⟩, ⟨areaIndex (1,2,5),true,(26117/250000)⟩, ⟨areaIndex (0,1,9),true,(110961/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(155291/500000)⟩, ⟨areaIndex (2,4,5),true,(302091/1000000)⟩, ⟨areaIndex (2,3,4),true,(61253/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[123, 91, 19, 104, 7, 23, 40],⟨areaIndex (1,4,7),true,(115969/1000000)⟩⟩, .regular ⟨.polynomial 20,[117, 0, 24],⟨areaIndex (1,3,4),true,(164617/500000)⟩⟩,
   .regular ⟨.polynomial 21,[116, 6, 92],⟨areaIndex (1,4,5),true,(314457/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 114, 5],⟨areaIndex (1,4,9),true,(329653/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[44, 111, 5],⟨areaIndex (3,5,7),false,(161107/250000)⟩⟩, .regular ⟨.polynomial 23,[108, 8, 95],⟨areaIndex (2,4,5),true,(302481/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[110, 37, 8],⟨areaIndex (2,4,9),true,(167171/500000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,1,4),false,(335383/500000)⟩⟩,
   .regular ⟨.polynomial 26,[24],⟨areaIndex (1,3,4),false,(680597/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(697519/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(332829/500000)⟩⟩, .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [20, 48] ⟨areaIndex (0,2,9),true,(117319/1000000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(117319/1000000)⟩, ⟨areaIndex (2,4,5),false,(332829/500000)⟩, ⟨areaIndex (2,4,9),false,(697519/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(680597/1000000)⟩, ⟨areaIndex (0,1,4),false,(335383/500000)⟩, ⟨areaIndex (2,4,9),true,(167171/500000)⟩,
   ⟨areaIndex (2,4,5),true,(302481/1000000)⟩, ⟨areaIndex (3,5,7),false,(161107/250000)⟩, ⟨areaIndex (1,4,9),true,(329653/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(314457/1000000)⟩, ⟨areaIndex (1,3,4),true,(164617/500000)⟩, ⟨areaIndex (1,4,7),true,(115969/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[30],⟨areaIndex (3,4,5),false,(151613/500000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(697519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 128, 143, 35, 22, 93],⟨areaIndex (0,8,9),false,(77587/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 129, 144, 36, 60, 6],⟨areaIndex (1,3,8),false,(613/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[8, 130, 145, 37, 99, 90],⟨areaIndex (1,8,9),false,(740137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 131, 146, 38, 145, 13],⟨areaIndex (4,8,9),true,(70963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[98, 111, 145, 149, 158, 141, 25],⟨areaIndex (1,2,8),true,(94211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[98, 1, 143, 148, 100, 9],⟨areaIndex (2,8,9),false,(154529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[98, 106, 145, 44, 160, 27, 138],⟨areaIndex (1,2,7),true,(94211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 106, 146, 147, 149, 3],⟨areaIndex (4,7,9),true,(1957/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 114, 49, 138, 140, 128, 31],⟨areaIndex (2,7,9),true,(126009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[98, 113, 27, 137, 2, 127, 24],⟨areaIndex (2,7,8),true,(20241/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(20241/200000)⟩, ⟨areaIndex (2,7,9),true,(126009/1000000)⟩, ⟨areaIndex (4,7,9),true,(1957/15625)⟩,
   ⟨areaIndex (1,2,7),true,(94211/1000000)⟩, ⟨areaIndex (2,8,9),false,(154529/250000)⟩, ⟨areaIndex (1,2,8),true,(94211/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(70963/500000)⟩, ⟨areaIndex (1,8,9),false,(740137/1000000)⟩, ⟨areaIndex (1,3,8),false,(613/1000)⟩,
   ⟨areaIndex (0,8,9),false,(77587/125000)⟩, ⟨areaIndex (2,3,4),false,(697519/1000000)⟩, ⟨areaIndex (3,4,5),false,(151613/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[7, 109, 135, 51, 22, 120, 119],⟨areaIndex (3,4,7),true,(122683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 0, 129, 132, 165, 42, 41],⟨areaIndex (0,1,7),true,(483/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 1, 130, 133, 33, 45, 23],⟨areaIndex (1,5,7),true,(214123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 2, 131, 134, 16, 14],⟨areaIndex (4,5,7),false,(66073/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[18, 6, 5, 132, 9, 142, 40],⟨areaIndex (1,7,8),true,(4849/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[9, 114, 6, 5, 34, 156, 43],⟨areaIndex (0,5,7),true,(128617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 115, 7, 6, 41, 126, 125],⟨areaIndex (3,4,7),true,(125087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[26, 118, 123, 124, 49, 32],⟨areaIndex (2,5,8),true,(5001/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 119, 121, 122, 48, 169, 6],⟨areaIndex (0,1,8),true,(8979/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 120, 122, 123, 48, 38, 33],⟨areaIndex (0,2,8),true,(139113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 121, 123, 124, 156, 41, 13],⟨areaIndex (1,2,8),true,(9523/100000)⟩⟩, .regular ⟨.polynomial 30,[6, 122],⟨areaIndex (1,3,5),true,(28843/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(28843/40000)⟩, ⟨areaIndex (1,2,8),true,(9523/100000)⟩, ⟨areaIndex (0,2,8),true,(139113/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(8979/62500)⟩, ⟨areaIndex (2,5,8),true,(5001/40000)⟩, ⟨areaIndex (3,4,7),true,(125087/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(128617/1000000)⟩, ⟨areaIndex (1,7,8),true,(4849/40000)⟩, ⟨areaIndex (4,5,7),false,(66073/125000)⟩,
   ⟨areaIndex (1,5,7),true,(214123/1000000)⟩, ⟨areaIndex (0,1,7),true,(483/3125)⟩, ⟨areaIndex (3,4,7),true,(122683/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[12, 123],⟨areaIndex (2,3,5),true,(140211/200000)⟩⟩, .regular ⟨.polynomial 32,[11, 169, 153],⟨areaIndex (0,1,3),true,(4257/12500)⟩⟩,
   .regular ⟨.polynomial 33,[5, 167, 152],⟨areaIndex (0,1,4),true,(5151/15625)⟩⟩, .regular ⟨.polynomial 34,[5, 168, 142],⟨areaIndex (0,2,4),true,(325113/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 165, 126],⟨areaIndex (0,5,9),true,(314617/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 152, 19],⟨areaIndex (1,4,9),true,(334217/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[149, 146, 11],⟨areaIndex (2,3,4),true,(311087/1000000)⟩⟩, .regular ⟨.polynomial 39,[146, 11, 133],⟨areaIndex (2,4,5),true,(12441/40000)⟩⟩,
   .regular ⟨.polynomial 46,[148, 21, 22],⟨areaIndex (2,4,9),true,(344257/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 22, 130],⟨areaIndex (2,8,9),true,(160107/500000)⟩⟩,
   .regular ⟨.polynomial 3,[186, 174, 7, 34, 128],⟨areaIndex (0,1,9),true,(117083/1000000)⟩⟩, .regular ⟨.polynomial 41,[187, 11, 184, 170, 92],⟨areaIndex (1,2,5),true,(21001/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(21001/200000)⟩, ⟨areaIndex (0,1,9),true,(117083/1000000)⟩, ⟨areaIndex (2,8,9),true,(160107/500000)⟩,
   ⟨areaIndex (2,4,9),true,(344257/1000000)⟩, ⟨areaIndex (2,4,5),true,(12441/40000)⟩, ⟨areaIndex (2,3,4),true,(311087/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(334217/1000000)⟩, ⟨areaIndex (0,5,9),true,(314617/1000000)⟩, ⟨areaIndex (0,2,4),true,(325113/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(5151/15625)⟩, ⟨areaIndex (0,1,3),true,(4257/12500)⟩, ⟨areaIndex (2,3,5),true,(140211/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[188, 3, 8, 166, 129],⟨areaIndex (1,2,4),true,(9401/100000)⟩⟩, .regular ⟨.polynomial 5,[178, 7, 177, 163, 41],⟨areaIndex (4,8,9),true,(142559/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[187, 13, 183, 2, 126],⟨areaIndex (0,2,5),true,(11929/125000)⟩⟩, .regular ⟨.polynomial 7,[15, 138, 24, 144, 46],⟨areaIndex (1,5,8),true,(67481/500000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 139, 53, 145, 47],⟨areaIndex (2,5,8),true,(125643/1000000)⟩⟩, .regular ⟨.polynomial 13,[181, 138, 178, 3, 38],⟨areaIndex (4,7,9),true,(125343/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 170, 145, 177, 158, 18, 45],⟨areaIndex (2,5,7),true,(89577/500000)⟩⟩, .regular ⟨.polynomial 48,[149, 158, 142, 12, 148, 159, 44],⟨areaIndex (3,7,8),true,(19087/200000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 33, 184, 35, 9, 160, 130],⟨areaIndex (0,2,7),true,(26347/200000)⟩⟩, .regular ⟨.polynomial 43,[180, 148, 21, 161, 9, 26, 97],⟨areaIndex (1,4,7),true,(4681/40000)⟩⟩,
   .regular ⟨.polynomial 20,[174, 0, 27],⟨areaIndex (1,3,4),true,(41889/125000)⟩⟩, .regular ⟨.polynomial 49,[175, 30, 3],⟨areaIndex (1,3,8),true,(15483/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(15483/50000)⟩, ⟨areaIndex (1,3,4),true,(41889/125000)⟩, ⟨areaIndex (1,4,7),true,(4681/40000)⟩,
   ⟨areaIndex (0,2,7),true,(26347/200000)⟩, ⟨areaIndex (3,7,8),true,(19087/200000)⟩, ⟨areaIndex (2,5,7),true,(89577/500000)⟩,
   ⟨areaIndex (4,7,9),true,(125343/1000000)⟩, ⟨areaIndex (2,5,8),true,(125643/1000000)⟩, ⟨areaIndex (1,5,8),true,(67481/500000)⟩,
   ⟨areaIndex (0,2,5),true,(11929/125000)⟩, ⟨areaIndex (4,8,9),true,(142559/1000000)⟩, ⟨areaIndex (1,2,4),true,(9401/100000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[174, 8, 150],⟨areaIndex (1,4,5),true,(160481/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 172, 7],⟨areaIndex (1,4,9),true,(41921/125000)⟩⟩,
   .regular ⟨.polynomial 44,[102, 169, 7],⟨areaIndex (3,5,7),false,(317423/500000)⟩⟩, .regular ⟨.polynomial 23,[166, 10, 153],⟨areaIndex (2,4,5),true,(311643/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[168, 41, 10],⟨areaIndex (2,4,9),true,(10761/31250)⟩⟩, .regular ⟨.polynomial 50,[158, 9, 152],⟨areaIndex (3,5,7),true,(56287/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,1,4),false,(83111/125000)⟩⟩, .regular ⟨.polynomial 26,[28],⟨areaIndex (1,3,4),false,(10474/15625)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(688357/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(20489/31250)⟩⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [24, 55] ⟨areaIndex (0,2,9),true,(125927/1000000)⟩, .regular ⟨.polynomial 28,[34],⟨areaIndex (3,4,5),false,(59789/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(59789/200000)⟩, ⟨areaIndex (0,2,9),true,(125927/1000000)⟩, ⟨areaIndex (2,4,5),false,(20489/31250)⟩,
   ⟨areaIndex (2,4,9),false,(688357/1000000)⟩, ⟨areaIndex (1,3,4),false,(10474/15625)⟩, ⟨areaIndex (0,1,4),false,(83111/125000)⟩,
   ⟨areaIndex (3,5,7),true,(56287/200000)⟩, ⟨areaIndex (2,4,9),true,(10761/31250)⟩, ⟨areaIndex (2,4,5),true,(311643/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(317423/500000)⟩, ⟨areaIndex (1,4,9),true,(41921/125000)⟩, ⟨areaIndex (1,4,5),true,(160481/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[8],⟨areaIndex (2,3,4),false,(688357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 187, 202, 40, 26, 152],⟨areaIndex (0,8,9),false,(308773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 188, 203, 41, 202, 12],⟨areaIndex (4,8,9),true,(7199/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[154, 0, 199, 204, 156, 6],⟨areaIndex (2,8,9),false,(611339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[154, 162, 201, 46, 216, 28, 194],⟨areaIndex (1,2,7),true,(23567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 162, 202, 203, 205, 2],⟨areaIndex (4,7,9),true,(31549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 47, 20, 194, 196, 184, 13],⟨areaIndex (2,7,9),true,(127871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[154, 169, 27, 193, 2, 183, 24],⟨areaIndex (2,7,8),true,(51111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 49, 184, 187, 220, 42, 41],⟨areaIndex (0,1,7),true,(7921/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 50, 185, 188, 33, 45, 20],⟨areaIndex (1,5,7),true,(43483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 51, 186, 189, 47, 22, 196],⟨areaIndex (1,7,8),true,(30669/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[123, 17, 28, 190, 13, 11],⟨areaIndex (4,5,7),false,(129491/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(129491/250000)⟩, ⟨areaIndex (1,7,8),true,(30669/250000)⟩, ⟨areaIndex (1,5,7),true,(43483/200000)⟩,
   ⟨areaIndex (0,1,7),true,(7921/50000)⟩, ⟨areaIndex (2,7,8),true,(51111/500000)⟩, ⟨areaIndex (2,7,9),true,(127871/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(31549/250000)⟩, ⟨areaIndex (1,2,7),true,(23567/250000)⟩, ⟨areaIndex (2,8,9),false,(611339/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7199/50000)⟩, ⟨areaIndex (0,8,9),false,(308773/500000)⟩, ⟨areaIndex (2,3,4),false,(688357/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[8, 169, 5, 4, 33, 211, 43],⟨areaIndex (0,5,7),true,(65213/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 170, 6, 5, 42, 181, 180],⟨areaIndex (3,4,7),true,(3943/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 173, 30, 179, 49, 31],⟨areaIndex (2,5,8),true,(128943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 174, 176, 177, 48, 224, 6],⟨areaIndex (0,1,8),true,(73619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 175, 177, 178, 48, 37, 31],⟨areaIndex (0,2,8),true,(143189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 176, 178, 179, 40, 41, 12],⟨areaIndex (1,2,8),true,(9603/100000)⟩⟩,
   .support 51 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [218, 23] ⟨areaIndex (1,4,9),true,(168219/500000)⟩, .regular ⟨.polynomial 30,[8, 178],⟨areaIndex (1,3,5),true,(361263/500000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 179],⟨areaIndex (2,3,5),true,(87759/125000)⟩⟩, .regular ⟨.polynomial 32,[12, 225, 209],⟨areaIndex (0,1,3),true,(17221/50000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 223, 208],⟨areaIndex (0,1,4),true,(166619/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 224, 198],⟨areaIndex (0,2,4),true,(329189/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(329189/1000000)⟩, ⟨areaIndex (0,1,4),true,(166619/500000)⟩, ⟨areaIndex (0,1,3),true,(17221/50000)⟩,
   ⟨areaIndex (2,3,5),true,(87759/125000)⟩, ⟨areaIndex (1,3,5),true,(361263/500000)⟩, ⟨areaIndex (1,4,9),true,(168219/500000)⟩,
   ⟨areaIndex (1,2,8),true,(9603/100000)⟩, ⟨areaIndex (0,2,8),true,(143189/1000000)⟩, ⟨areaIndex (0,1,8),true,(73619/500000)⟩,
   ⟨areaIndex (2,5,8),true,(128943/1000000)⟩, ⟨areaIndex (3,4,7),true,(3943/31250)⟩, ⟨areaIndex (0,5,7),true,(65213/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[11, 221, 182],⟨areaIndex (0,5,9),true,(158213/500000)⟩⟩, .regular ⟨.polynomial 38,[204, 201, 11],⟨areaIndex (2,3,4),true,(19511/62500)⟩⟩,
   .regular ⟨.polynomial 39,[201, 11, 188],⟨areaIndex (2,4,5),true,(314943/1000000)⟩⟩, .regular ⟨.polynomial 46,[203, 20, 21],⟨areaIndex (2,4,9),true,(347067/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 21, 185],⟨areaIndex (2,8,9),true,(323093/1000000)⟩⟩, .regular ⟨.polynomial 3,[241, 229, 6, 30, 183],⟨areaIndex (0,1,9),true,(30203/250000)⟩⟩,
   .regular ⟨.polynomial 41,[242, 10, 239, 225, 147],⟨areaIndex (1,2,5),true,(13149/125000)⟩⟩, .regular ⟨.polynomial 47,[243, 3, 7, 221, 184],⟨areaIndex (1,2,4),true,(94977/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[233, 13, 232, 218, 37],⟨areaIndex (4,8,9),true,(14413/100000)⟩⟩, .regular ⟨.polynomial 42,[242, 12, 238, 2, 181],⟨areaIndex (0,2,5),true,(4779/50000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 193, 24, 199, 43],⟨areaIndex (1,5,8),true,(68847/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 194, 52, 200, 44],⟨areaIndex (2,5,8),true,(32273/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(32273/250000)⟩, ⟨areaIndex (1,5,8),true,(68847/500000)⟩, ⟨areaIndex (0,2,5),true,(4779/50000)⟩,
   ⟨areaIndex (4,8,9),true,(14413/100000)⟩, ⟨areaIndex (1,2,4),true,(94977/1000000)⟩, ⟨areaIndex (1,2,5),true,(13149/125000)⟩,
   ⟨areaIndex (0,1,9),true,(30203/250000)⟩, ⟨areaIndex (2,8,9),true,(323093/1000000)⟩, ⟨areaIndex (2,4,9),true,(347067/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(314943/1000000)⟩, ⟨areaIndex (2,3,4),true,(19511/62500)⟩, ⟨areaIndex (0,5,9),true,(158213/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[236, 193, 233, 3, 34],⟨areaIndex (4,7,9),true,(126219/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 225, 200, 232, 213, 17, 41],⟨areaIndex (2,5,7),true,(91321/500000)⟩⟩,
   .regular ⟨.polynomial 52,[195, 14, 234, 214, 235, 213, 41],⟨areaIndex (0,7,8),true,(94733/1000000)⟩⟩, .regular ⟨.polynomial 48,[45, 214, 198, 13, 204, 215, 41],⟨areaIndex (3,7,8),true,(97391/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 33, 240, 35, 10, 216, 186],⟨areaIndex (0,2,7),true,(33341/250000)⟩⟩, .regular ⟨.polynomial 43,[236, 204, 21, 217, 10, 27, 153],⟨areaIndex (1,4,7),true,(4693/40000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 239, 199],⟨areaIndex (0,8,9),true,(280733/1000000)⟩⟩, .regular ⟨.polynomial 20,[231, 1, 29],⟨areaIndex (1,3,4),true,(336501/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[232, 33, 4],⟨areaIndex (1,3,8),true,(313067/1000000)⟩⟩, .regular ⟨.polynomial 21,[231, 10, 207],⟨areaIndex (1,4,5),true,(161847/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 229, 9],⟨areaIndex (1,4,9),true,(10517/31250)⟩⟩, .regular ⟨.polynomial 44,[159, 226, 9],⟨areaIndex (3,5,7),false,(315679/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(315679/500000)⟩, ⟨areaIndex (1,4,9),true,(10517/31250)⟩, ⟨areaIndex (1,4,5),true,(161847/500000)⟩,
   ⟨areaIndex (1,3,8),true,(313067/1000000)⟩, ⟨areaIndex (1,3,4),true,(336501/1000000)⟩, ⟨areaIndex (0,8,9),true,(280733/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(4693/40000)⟩, ⟨areaIndex (0,2,7),true,(33341/250000)⟩, ⟨areaIndex (3,7,8),true,(97391/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(94733/1000000)⟩, ⟨areaIndex (2,5,7),true,(91321/500000)⟩, ⟨areaIndex (4,7,9),true,(126219/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[223, 12, 210],⟨areaIndex (2,4,5),true,(78773/250000)⟩⟩, .regular ⟨.polynomial 24,[225, 42, 12],⟨areaIndex (2,4,9),true,(34709/100000)⟩⟩,
   .regular ⟨.polynomial 50,[215, 10, 209],⟨areaIndex (3,5,7),true,(283391/1000000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (0,1,4),false,(663499/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[29],⟨areaIndex (1,3,4),false,(333381/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(171227/250000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(65291/100000)⟩⟩, .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [26, 53] ⟨areaIndex (0,2,9),true,(64027/500000)⟩,
   .regular ⟨.polynomial 28,[35],⟨areaIndex (3,4,5),false,(37241/125000)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (2,3,4),false,(171227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 244, 259, 42, 28, 209],⟨areaIndex (0,8,9),false,(616473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 245, 260, 43, 259, 12],⟨areaIndex (4,8,9),true,(144447/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(144447/1000000)⟩, ⟨areaIndex (0,8,9),false,(616473/1000000)⟩, ⟨areaIndex (2,3,4),false,(171227/250000)⟩,
   ⟨areaIndex (3,4,5),false,(37241/125000)⟩, ⟨areaIndex (0,2,9),true,(64027/500000)⟩, ⟨areaIndex (2,4,5),false,(65291/100000)⟩,
   ⟨areaIndex (2,4,9),false,(171227/250000)⟩, ⟨areaIndex (1,3,4),false,(333381/500000)⟩, ⟨areaIndex (0,1,4),false,(663499/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(283391/1000000)⟩, ⟨areaIndex (2,4,9),true,(34709/100000)⟩, ⟨areaIndex (2,4,5),true,(78773/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[211, 0, 17, 261, 213, 6],⟨areaIndex (2,8,9),false,(304403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[211, 219, 258, 48, 273, 30, 251],⟨areaIndex (1,2,7),true,(5893/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 219, 259, 23, 262, 2],⟨areaIndex (4,7,9),true,(63243/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 49, 21, 251, 253, 241, 13],⟨areaIndex (2,7,9),true,(3211/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[211, 226, 29, 250, 2, 240, 26],⟨areaIndex (2,7,8),true,(1603/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 241, 244, 277, 43, 42],⟨areaIndex (0,1,7),true,(159759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 242, 245, 35, 46, 20],⟨areaIndex (1,5,7),true,(43737/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 243, 246, 49, 22, 253],⟨areaIndex (1,7,8),true,(123439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[180, 17, 30, 247, 13, 11],⟨areaIndex (4,5,7),false,(514481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[8, 226, 5, 4, 35, 268, 44],⟨areaIndex (0,5,7),true,(32761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 227, 6, 5, 44, 238, 237],⟨areaIndex (3,4,7),true,(1581/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 230, 31, 236, 50, 33],⟨areaIndex (2,5,8),true,(130319/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(130319/1000000)⟩, ⟨areaIndex (3,4,7),true,(1581/12500)⟩, ⟨areaIndex (0,5,7),true,(32761/250000)⟩,
   ⟨areaIndex (4,5,7),false,(514481/1000000)⟩, ⟨areaIndex (1,7,8),true,(123439/1000000)⟩, ⟨areaIndex (1,5,7),true,(43737/200000)⟩,
   ⟨areaIndex (0,1,7),true,(159759/1000000)⟩, ⟨areaIndex (2,7,8),true,(1603/15625)⟩, ⟨areaIndex (2,7,9),true,(3211/25000)⟩,
   ⟨areaIndex (4,7,9),true,(63243/500000)⟩, ⟨areaIndex (1,2,7),true,(5893/62500)⟩, ⟨areaIndex (2,8,9),false,(304403/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 231, 233, 234, 49, 281, 6],⟨areaIndex (0,1,8),true,(74247/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 232, 234, 235, 49, 39, 32],⟨areaIndex (0,2,8),true,(72319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 233, 235, 236, 42, 43, 12],⟨areaIndex (1,2,8),true,(96383/1000000)⟩⟩, .support 51 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [275, 23] ⟨areaIndex (1,4,9),true,(67437/200000)⟩,
   .regular ⟨.polynomial 30,[8, 235],⟨areaIndex (1,3,5),true,(723289/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 236],⟨areaIndex (2,3,5),true,(351221/500000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 282, 266],⟨areaIndex (0,1,3),true,(345759/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 280, 265],⟨areaIndex (0,1,4),true,(167247/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 281, 255],⟨areaIndex (0,2,4),true,(165319/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 278, 239],⟨areaIndex (0,5,9),true,(79261/250000)⟩⟩,
   .regular ⟨.polynomial 38,[261, 258, 11],⟨areaIndex (2,3,4),true,(1953/6250)⟩⟩, .regular ⟨.polynomial 39,[258, 11, 245],⟨areaIndex (2,4,5),true,(316319/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316319/1000000)⟩, ⟨areaIndex (2,3,4),true,(1953/6250)⟩, ⟨areaIndex (0,5,9),true,(79261/250000)⟩,
   ⟨areaIndex (0,2,4),true,(165319/500000)⟩, ⟨areaIndex (0,1,4),true,(167247/500000)⟩, ⟨areaIndex (0,1,3),true,(345759/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(351221/500000)⟩, ⟨areaIndex (1,3,5),true,(723289/1000000)⟩, ⟨areaIndex (1,4,9),true,(67437/200000)⟩,
   ⟨areaIndex (1,2,8),true,(96383/1000000)⟩, ⟨areaIndex (0,2,8),true,(72319/500000)⟩, ⟨areaIndex (0,1,8),true,(74247/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[260, 20, 21],⟨areaIndex (2,4,9),true,(173963/500000)⟩⟩, .regular ⟨.polynomial 40,[20, 21, 242],⟨areaIndex (2,8,9),true,(5063/15625)⟩⟩,
   .regular ⟨.polynomial 3,[298, 286, 6, 30, 240],⟨areaIndex (0,1,9),true,(121799/1000000)⟩⟩, .regular ⟨.polynomial 41,[299, 10, 296, 282, 204],⟨areaIndex (1,2,5),true,(105291/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[300, 3, 7, 278, 241],⟨areaIndex (1,2,4),true,(95301/1000000)⟩⟩, .regular ⟨.polynomial 5,[290, 13, 289, 275, 37],⟨areaIndex (4,8,9),true,(144537/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[299, 12, 295, 2, 238],⟨areaIndex (0,2,5),true,(95643/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 250, 24, 256, 43],⟨areaIndex (1,5,8),true,(69377/500000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 251, 54, 257, 44],⟨areaIndex (2,5,8),true,(65187/500000)⟩⟩, .regular ⟨.polynomial 13,[293, 250, 290, 3, 34],⟨areaIndex (4,7,9),true,(253/2000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 282, 257, 289, 270, 17, 41],⟨areaIndex (2,5,7),true,(183919/1000000)⟩⟩, .regular ⟨.polynomial 52,[252, 14, 52, 271, 292, 270, 41],⟨areaIndex (0,7,8),true,(47821/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(47821/500000)⟩, ⟨areaIndex (2,5,7),true,(183919/1000000)⟩, ⟨areaIndex (4,7,9),true,(253/2000)⟩,
   ⟨areaIndex (2,5,8),true,(65187/500000)⟩, ⟨areaIndex (1,5,8),true,(69377/500000)⟩, ⟨areaIndex (0,2,5),true,(95643/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(144537/1000000)⟩, ⟨areaIndex (1,2,4),true,(95301/1000000)⟩, ⟨areaIndex (1,2,5),true,(105291/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(121799/1000000)⟩, ⟨areaIndex (2,8,9),true,(5063/15625)⟩, ⟨areaIndex (2,4,9),true,(173963/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[45, 271, 255, 13, 261, 272, 41],⟨areaIndex (3,7,8),true,(49061/500000)⟩⟩, .regular ⟨.polynomial 54,[18, 273, 303, 35, 17, 276, 44],⟨areaIndex (0,2,7),true,(26867/200000)⟩⟩,
   .regular ⟨.polynomial 43,[293, 261, 21, 274, 10, 27, 210],⟨areaIndex (1,4,7),true,(117453/1000000)⟩⟩, .regular ⟨.polynomial 55,[300, 3, 260],⟨areaIndex (0,4,7),true,(140821/500000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 297, 257],⟨areaIndex (0,8,9),true,(140821/500000)⟩⟩, .regular ⟨.polynomial 20,[289, 2, 30],⟨areaIndex (1,3,4),true,(336933/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[290, 34, 5],⟨areaIndex (1,3,8),true,(314561/1000000)⟩⟩, .regular ⟨.polynomial 21,[289, 11, 265],⟨areaIndex (1,4,5),true,(162377/500000)⟩⟩,
   .regular ⟨.polynomial 44,[216, 283, 9],⟨areaIndex (3,5,7),false,(630081/1000000)⟩⟩, .regular ⟨.polynomial 23,[280, 12, 267],⟨areaIndex (2,4,5),true,(158187/500000)⟩⟩,
   .regular ⟨.polynomial 24,[282, 42, 12],⟨areaIndex (2,4,9),true,(17397/50000)⟩⟩, .regular ⟨.polynomial 50,[272, 10, 266],⟨areaIndex (3,5,7),true,(142061/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(142061/500000)⟩, ⟨areaIndex (2,4,9),true,(17397/50000)⟩, ⟨areaIndex (2,4,5),true,(158187/500000)⟩,
   ⟨areaIndex (3,5,7),false,(630081/1000000)⟩, ⟨areaIndex (1,4,5),true,(162377/500000)⟩, ⟨areaIndex (1,3,8),true,(314561/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(336933/1000000)⟩, ⟨areaIndex (0,8,9),true,(140821/500000)⟩, ⟨areaIndex (0,4,7),true,(140821/500000)⟩,
   ⟨areaIndex (1,4,7),true,(117453/1000000)⟩, ⟨areaIndex (0,2,7),true,(26867/200000)⟩, ⟨areaIndex (3,7,8),true,(49061/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 26,[6],⟨areaIndex (0,1,4),false,(663067/1000000)⟩⟩, .regular ⟨.polynomial 26,[29],⟨areaIndex (1,3,4),false,(332753/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(341813/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(32603/50000)⟩⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [26, 53] ⟨areaIndex (0,2,9),true,(64383/500000)⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (3,4,5),false,(148779/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (2,3,4),false,(341813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 301, 316, 42, 28, 266],⟨areaIndex (0,8,9),false,(616163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 302, 317, 43, 316, 40],⟨areaIndex (4,8,9),true,(144631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[268, 0, 16, 318, 270, 6],⟨areaIndex (2,8,9),false,(303933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[268, 276, 315, 48, 330, 30, 308],⟨areaIndex (1,2,7),true,(47149/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 276, 316, 23, 319, 2],⟨areaIndex (4,7,9),true,(63289/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(63289/500000)⟩, ⟨areaIndex (1,2,7),true,(47149/500000)⟩, ⟨areaIndex (2,8,9),false,(303933/500000)⟩,
   ⟨areaIndex (4,8,9),true,(144631/1000000)⟩, ⟨areaIndex (0,8,9),false,(616163/1000000)⟩, ⟨areaIndex (2,3,4),false,(341813/500000)⟩,
   ⟨areaIndex (3,4,5),false,(148779/500000)⟩, ⟨areaIndex (0,2,9),true,(64383/500000)⟩, ⟨areaIndex (2,4,5),false,(32603/50000)⟩,
   ⟨areaIndex (2,4,9),false,(341813/500000)⟩, ⟨areaIndex (1,3,4),false,(332753/500000)⟩, ⟨areaIndex (0,1,4),false,(663067/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 49, 21, 308, 310, 298, 13],⟨areaIndex (2,7,9),true,(64313/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[269, 13, 54, 309, 11, 17],⟨areaIndex (1,4,7),false,(11923/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[269, 284, 30, 308, 3, 298, 27],⟨areaIndex (2,7,8),true,(12841/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 52, 299, 302, 335, 44, 43],⟨areaIndex (0,1,7),true,(160237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 53, 300, 303, 36, 47, 20],⟨areaIndex (1,5,7),true,(109609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 54, 301, 304, 50, 22, 311],⟨areaIndex (1,7,8),true,(61883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[238, 18, 31, 305, 14, 12],⟨areaIndex (4,5,7),false,(128329/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[9, 284, 6, 4, 36, 326, 45],⟨areaIndex (0,5,7),true,(131267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 285, 7, 5, 45, 296, 295],⟨areaIndex (3,4,7),true,(126579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[24, 288, 32, 294, 51, 34],⟨areaIndex (2,5,8),true,(65413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 289, 291, 292, 50, 339, 6],⟨areaIndex (0,1,8),true,(74467/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 290, 292, 293, 50, 40, 33],⟨areaIndex (0,2,8),true,(36307/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(36307/250000)⟩, ⟨areaIndex (0,1,8),true,(74467/500000)⟩, ⟨areaIndex (2,5,8),true,(65413/500000)⟩,
   ⟨areaIndex (3,4,7),true,(126579/1000000)⟩, ⟨areaIndex (0,5,7),true,(131267/1000000)⟩, ⟨areaIndex (4,5,7),false,(128329/250000)⟩,
   ⟨areaIndex (1,7,8),true,(61883/500000)⟩, ⟨areaIndex (1,5,7),true,(109609/500000)⟩, ⟨areaIndex (0,1,7),true,(160237/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(12841/125000)⟩, ⟨areaIndex (1,4,7),false,(11923/31250)⟩, ⟨areaIndex (2,7,9),true,(64313/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 291, 293, 294, 43, 44, 13],⟨areaIndex (1,2,8),true,(96471/1000000)⟩⟩, .support 51 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [333, 24] ⟨areaIndex (1,4,9),true,(337417/1000000)⟩,
   .regular ⟨.polynomial 30,[8, 293],⟨areaIndex (1,3,5),true,(22613/31250)⟩⟩, .regular ⟨.polynomial 31,[12, 294],⟨areaIndex (2,3,5),true,(351289/500000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 340, 324],⟨areaIndex (0,1,3),true,(346237/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 338, 323],⟨areaIndex (0,1,4),true,(167467/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 339, 313],⟨areaIndex (0,2,4),true,(82807/250000)⟩⟩, .regular ⟨.polynomial 35,[11, 336, 297],⟨areaIndex (0,5,9),true,(317267/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[319, 316, 11],⟨areaIndex (2,3,4),true,(312579/1000000)⟩⟩, .regular ⟨.polynomial 39,[316, 11, 303],⟨areaIndex (2,4,5),true,(158413/500000)⟩⟩,
   .regular ⟨.polynomial 46,[318, 21, 22],⟨areaIndex (2,4,9),true,(87051/250000)⟩⟩, .regular ⟨.polynomial 3,[355, 343, 5, 30, 297],⟨areaIndex (0,1,9),true,(122133/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(122133/1000000)⟩, ⟨areaIndex (2,4,9),true,(87051/250000)⟩, ⟨areaIndex (2,4,5),true,(158413/500000)⟩,
   ⟨areaIndex (2,3,4),true,(312579/1000000)⟩, ⟨areaIndex (0,5,9),true,(317267/1000000)⟩, ⟨areaIndex (0,2,4),true,(82807/250000)⟩,
   ⟨areaIndex (0,1,4),true,(167467/500000)⟩, ⟨areaIndex (0,1,3),true,(346237/1000000)⟩, ⟨areaIndex (2,3,5),true,(351289/500000)⟩,
   ⟨areaIndex (1,3,5),true,(22613/31250)⟩, ⟨areaIndex (1,4,9),true,(337417/1000000)⟩, ⟨areaIndex (1,2,8),true,(96471/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[356, 9, 353, 339, 261],⟨areaIndex (1,2,5),true,(105333/1000000)⟩⟩, .regular ⟨.polynomial 47,[357, 2, 6, 335, 298],⟨areaIndex (1,2,4),true,(95423/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[347, 12, 346, 332, 37],⟨areaIndex (4,8,9),true,(144663/1000000)⟩⟩, .regular ⟨.polynomial 42,[356, 11, 352, 2, 295],⟨areaIndex (0,2,5),true,(23917/250000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 307, 23, 313, 43],⟨areaIndex (1,5,8),true,(69581/500000)⟩⟩, .regular ⟨.polynomial 8,[13, 308, 54, 314, 44],⟨areaIndex (2,5,8),true,(130847/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[350, 307, 347, 3, 34],⟨areaIndex (4,7,9),true,(63291/500000)⟩⟩, .regular ⟨.polynomial 14,[9, 339, 314, 346, 327, 16, 41],⟨areaIndex (2,5,7),true,(184383/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[310, 13, 349, 10, 12, 328, 41],⟨areaIndex (0,5,7),true,(131321/1000000)⟩⟩, .regular ⟨.polynomial 52,[310, 14, 52, 329, 350, 328, 42],⟨areaIndex (0,7,8),true,(48013/500000)⟩⟩,
   .regular ⟨.polynomial 48,[46, 329, 313, 13, 319, 330, 42],⟨areaIndex (3,7,8),true,(1537/15625)⟩⟩, .regular ⟨.polynomial 54,[18, 331, 361, 36, 17, 334, 45],⟨areaIndex (0,2,7),true,(134721/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(134721/1000000)⟩, ⟨areaIndex (3,7,8),true,(1537/15625)⟩, ⟨areaIndex (0,7,8),true,(48013/500000)⟩,
   ⟨areaIndex (0,5,7),true,(131321/1000000)⟩, ⟨areaIndex (2,5,7),true,(184383/1000000)⟩, ⟨areaIndex (4,7,9),true,(63291/500000)⟩,
   ⟨areaIndex (2,5,8),true,(130847/1000000)⟩, ⟨areaIndex (1,5,8),true,(69581/500000)⟩, ⟨areaIndex (0,2,5),true,(23917/250000)⟩,
   ⟨areaIndex (4,8,9),true,(144663/1000000)⟩, ⟨areaIndex (1,2,4),true,(95423/1000000)⟩, ⟨areaIndex (1,2,5),true,(105333/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[368, 5, 346, 56, 12, 332, 34],⟨areaIndex (0,2,9),true,(5171/40000)⟩⟩, .regular ⟨.polynomial 43,[352, 320, 22, 333, 12, 28, 269],⟨areaIndex (1,4,7),true,(1836/15625)⟩⟩,
   .regular ⟨.polynomial 55,[359, 4, 319],⟨areaIndex (0,4,7),true,(141013/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 356, 317],⟨areaIndex (0,5,9),true,(317321/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 357, 317],⟨areaIndex (0,8,9),true,(141013/500000)⟩⟩, .regular ⟨.polynomial 20,[349, 3, 32],⟨areaIndex (1,3,4),true,(337083/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[350, 36, 7],⟨areaIndex (1,3,8),true,(157567/500000)⟩⟩, .regular ⟨.polynomial 21,[349, 14, 325],⟨areaIndex (1,4,5),true,(162581/500000)⟩⟩,
   .regular ⟨.polynomial 44,[276, 343, 12],⟨areaIndex (3,5,7),false,(629617/1000000)⟩⟩, .regular ⟨.polynomial 23,[340, 15, 327],⟨areaIndex (2,4,5),true,(316847/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[342, 45, 15],⟨areaIndex (2,4,9),true,(21763/62500)⟩⟩, .regular ⟨.polynomial 50,[332, 12, 326],⟨areaIndex (3,5,7),true,(17773/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(17773/62500)⟩, ⟨areaIndex (2,4,9),true,(21763/62500)⟩, ⟨areaIndex (2,4,5),true,(316847/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(629617/1000000)⟩, ⟨areaIndex (1,4,5),true,(162581/500000)⟩, ⟨areaIndex (1,3,8),true,(157567/500000)⟩,
   ⟨areaIndex (1,3,4),true,(337083/1000000)⟩, ⟨areaIndex (0,8,9),true,(141013/500000)⟩, ⟨areaIndex (0,5,9),true,(317321/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(141013/500000)⟩, ⟨areaIndex (1,4,7),true,(1836/15625)⟩, ⟨areaIndex (0,2,9),true,(5171/40000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[6],⟨areaIndex (0,1,4),false,(662917/1000000)⟩⟩, .regular ⟨.polynomial 26,[31],⟨areaIndex (1,3,4),false,(332533/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(683153/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(40737/62500)⟩⟩,
   .regular ⟨.polynomial 28,[36],⟨areaIndex (3,4,5),false,(148711/500000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(683153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 360, 375, 43, 30, 325],⟨areaIndex (0,8,9),false,(77007/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 361, 376, 44, 375, 41],⟨areaIndex (4,8,9),true,(18087/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[327, 0, 15, 377, 329, 5],⟨areaIndex (2,8,9),false,(607519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[327, 335, 374, 24, 389, 32, 367],⟨areaIndex (1,2,7),true,(94303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 335, 375, 24, 378, 2],⟨areaIndex (4,7,9),true,(126609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 50, 21, 367, 369, 357, 12],⟨areaIndex (2,7,9),true,(128687/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(128687/1000000)⟩, ⟨areaIndex (4,7,9),true,(126609/1000000)⟩, ⟨areaIndex (1,2,7),true,(94303/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(607519/1000000)⟩, ⟨areaIndex (4,8,9),true,(18087/125000)⟩, ⟨areaIndex (0,8,9),false,(77007/125000)⟩,
   ⟨areaIndex (2,3,4),false,(683153/1000000)⟩, ⟨areaIndex (3,4,5),false,(148711/500000)⟩, ⟨areaIndex (2,4,5),false,(40737/62500)⟩,
   ⟨areaIndex (2,4,9),false,(683153/1000000)⟩, ⟨areaIndex (1,3,4),false,(332533/500000)⟩, ⟨areaIndex (0,1,4),false,(662917/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[328, 12, 55, 368, 10, 16],⟨areaIndex (1,4,7),false,(19053/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[328, 343, 32, 367, 3, 357, 29],⟨areaIndex (2,7,8),true,(102777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 53, 358, 361, 394, 45, 44],⟨areaIndex (0,1,7),true,(160409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 54, 359, 362, 38, 48, 19],⟨areaIndex (1,5,7),true,(54857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 55, 360, 363, 51, 21, 370],⟨areaIndex (1,7,8),true,(123883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[297, 17, 33, 364, 13, 12],⟨areaIndex (4,5,7),false,(512921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[9, 343, 6, 4, 38, 385, 26],⟨areaIndex (0,5,7),true,(131357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 344, 7, 5, 46, 355, 354],⟨areaIndex (3,4,7),true,(126613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 347, 33, 353, 52, 36],⟨areaIndex (2,5,8),true,(131011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 348, 350, 351, 51, 398, 6],⟨areaIndex (0,1,8),true,(4659/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 349, 351, 352, 51, 42, 34],⟨areaIndex (0,2,8),true,(145459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 350, 352, 353, 45, 46, 13],⟨areaIndex (1,2,8),true,(19301/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(19301/200000)⟩, ⟨areaIndex (0,2,8),true,(145459/1000000)⟩, ⟨areaIndex (0,1,8),true,(4659/31250)⟩,
   ⟨areaIndex (2,5,8),true,(131011/1000000)⟩, ⟨areaIndex (3,4,7),true,(126613/1000000)⟩, ⟨areaIndex (0,5,7),true,(131357/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(512921/1000000)⟩, ⟨areaIndex (1,7,8),true,(123883/1000000)⟩, ⟨areaIndex (1,5,7),true,(54857/250000)⟩,
   ⟨areaIndex (0,1,7),true,(160409/1000000)⟩, ⟨areaIndex (2,7,8),true,(102777/1000000)⟩, ⟨areaIndex (1,4,7),false,(19053/50000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.support 51 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [392, 23] ⟨areaIndex (1,4,9),true,(168749/500000)⟩, .regular ⟨.polynomial 30,[8, 352],⟨areaIndex (1,3,5),true,(723733/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 353],⟨areaIndex (2,3,5),true,(702627/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 399, 383],⟨areaIndex (0,1,3),true,(346409/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 397, 382],⟨areaIndex (0,1,4),true,(20943/62500)⟩⟩, .regular ⟨.polynomial 34,[6, 398, 372],⟨areaIndex (0,2,4),true,(331459/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 395, 356],⟨areaIndex (0,5,9),true,(317357/1000000)⟩⟩, .regular ⟨.polynomial 38,[378, 375, 11],⟨areaIndex (2,3,4),true,(312613/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[375, 11, 362],⟨areaIndex (2,4,5),true,(317011/1000000)⟩⟩, .regular ⟨.polynomial 46,[377, 21, 22],⟨areaIndex (2,4,9),true,(43537/125000)⟩⟩,
   .regular ⟨.polynomial 3,[414, 402, 5, 45, 356],⟨areaIndex (0,1,9),true,(122349/1000000)⟩⟩, .regular ⟨.polynomial 41,[415, 9, 412, 398, 320],⟨areaIndex (1,2,5),true,(26337/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(26337/250000)⟩, ⟨areaIndex (0,1,9),true,(122349/1000000)⟩, ⟨areaIndex (2,4,9),true,(43537/125000)⟩,
   ⟨areaIndex (2,4,5),true,(317011/1000000)⟩, ⟨areaIndex (2,3,4),true,(312613/1000000)⟩, ⟨areaIndex (0,5,9),true,(317357/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(331459/1000000)⟩, ⟨areaIndex (0,1,4),true,(20943/62500)⟩, ⟨areaIndex (0,1,3),true,(346409/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702627/1000000)⟩, ⟨areaIndex (1,3,5),true,(723733/1000000)⟩, ⟨areaIndex (1,4,9),true,(168749/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 47,[416, 2, 6, 394, 357],⟨areaIndex (1,2,4),true,(95469/1000000)⟩⟩, .regular ⟨.polynomial 5,[406, 12, 405, 391, 36],⟨areaIndex (4,8,9),true,(144707/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[415, 11, 411, 2, 354],⟨areaIndex (0,2,5),true,(23919/250000)⟩⟩, .regular ⟨.polynomial 7,[13, 366, 23, 372, 42],⟨areaIndex (1,5,8),true,(139313/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 367, 56, 373, 43],⟨areaIndex (2,5,8),true,(131019/1000000)⟩⟩, .regular ⟨.polynomial 13,[409, 366, 406, 3, 34],⟨areaIndex (4,7,9),true,(126611/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 398, 373, 405, 386, 16, 40],⟨areaIndex (2,5,7),true,(184547/1000000)⟩⟩, .regular ⟨.polynomial 56,[369, 13, 408, 10, 12, 387, 40],⟨areaIndex (0,5,7),true,(131481/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[369, 14, 51, 388, 409, 387, 41],⟨areaIndex (0,7,8),true,(6011/62500)⟩⟩, .regular ⟨.polynomial 48,[45, 388, 372, 13, 378, 389, 41],⟨areaIndex (3,7,8),true,(6153/62500)⟩⟩,
   .regular ⟨.polynomial 54,[18, 390, 420, 36, 17, 393, 44],⟨areaIndex (0,2,7),true,(67429/500000)⟩⟩, .regular ⟨.polynomial 57,[427, 5, 405, 56, 12, 391, 34],⟨areaIndex (0,2,9),true,(12959/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(12959/100000)⟩, ⟨areaIndex (0,2,7),true,(67429/500000)⟩, ⟨areaIndex (3,7,8),true,(6153/62500)⟩,
   ⟨areaIndex (0,7,8),true,(6011/62500)⟩, ⟨areaIndex (0,5,7),true,(131481/1000000)⟩, ⟨areaIndex (2,5,7),true,(184547/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(126611/1000000)⟩, ⟨areaIndex (2,5,8),true,(131019/1000000)⟩, ⟨areaIndex (1,5,8),true,(139313/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(23919/250000)⟩, ⟨areaIndex (4,8,9),true,(144707/1000000)⟩, ⟨areaIndex (1,2,4),true,(95469/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[411, 379, 22, 392, 12, 28, 328],⟨areaIndex (1,4,7),true,(58761/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 414, 375],⟨areaIndex (0,5,9),true,(317481/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 415, 375],⟨areaIndex (0,8,9),true,(4409/15625)⟩⟩, .regular ⟨.polynomial 20,[407, 2, 31],⟨areaIndex (1,3,4),true,(67427/200000)⟩⟩,
   .regular ⟨.polynomial 49,[408, 35, 6],⟨areaIndex (1,3,8),true,(315331/1000000)⟩⟩, .regular ⟨.polynomial 21,[407, 13, 383],⟨areaIndex (1,4,5),true,(325313/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[334, 401, 11],⟨areaIndex (3,5,7),false,(629453/1000000)⟩⟩, .regular ⟨.polynomial 23,[398, 14, 385],⟨areaIndex (2,4,5),true,(317019/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[400, 44, 14],⟨areaIndex (2,4,9),true,(174149/500000)⟩⟩, .regular ⟨.polynomial 50,[390, 11, 384],⟨areaIndex (3,5,7),true,(8889/31250)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (0,1,4),false,(132573/200000)⟩⟩, .regular ⟨.polynomial 26,[30],⟨areaIndex (1,3,4),false,(41557/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(41557/62500)⟩, ⟨areaIndex (0,1,4),false,(132573/200000)⟩, ⟨areaIndex (3,5,7),true,(8889/31250)⟩,
   ⟨areaIndex (2,4,9),true,(174149/500000)⟩, ⟨areaIndex (2,4,5),true,(317019/1000000)⟩, ⟨areaIndex (3,5,7),false,(629453/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(325313/1000000)⟩, ⟨areaIndex (1,3,8),true,(315331/1000000)⟩, ⟨areaIndex (1,3,4),true,(67427/200000)⟩,
   ⟨areaIndex (0,8,9),true,(4409/15625)⟩, ⟨areaIndex (0,5,9),true,(317481/1000000)⟩, ⟨areaIndex (1,4,7),true,(58761/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(682981/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(325851/500000)⟩⟩,
   .regular ⟨.polynomial 28,[35],⟨areaIndex (3,4,5),false,(297373/1000000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(682981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 418, 433, 42, 29, 383],⟨areaIndex (0,8,9),false,(123201/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 419, 434, 43, 433, 40],⟨areaIndex (4,8,9),true,(144719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[385, 0, 15, 435, 387, 5],⟨areaIndex (2,8,9),false,(607393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[385, 393, 432, 23, 447, 31, 425],⟨areaIndex (1,2,7),true,(2947/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 393, 433, 23, 436, 2],⟨areaIndex (4,7,9),true,(126623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 49, 20, 425, 427, 415, 12],⟨areaIndex (2,7,9),true,(32177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[385, 400, 30, 424, 2, 414, 27],⟨areaIndex (2,7,8),true,(20559/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 415, 418, 451, 43, 42],⟨areaIndex (0,1,7),true,(16047/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(16047/100000)⟩, ⟨areaIndex (2,7,8),true,(20559/200000)⟩, ⟨areaIndex (2,7,9),true,(32177/250000)⟩,
   ⟨areaIndex (4,7,9),true,(126623/1000000)⟩, ⟨areaIndex (1,2,7),true,(2947/31250)⟩, ⟨areaIndex (2,8,9),false,(607393/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(144719/1000000)⟩, ⟨areaIndex (0,8,9),false,(123201/200000)⟩, ⟨areaIndex (2,3,4),false,(682981/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297373/1000000)⟩, ⟨areaIndex (2,4,5),false,(325851/500000)⟩, ⟨areaIndex (2,4,9),false,(682981/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 416, 419, 36, 46, 18],⟨areaIndex (1,5,7),true,(13719/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 417, 420, 49, 20, 427],⟨areaIndex (1,7,8),true,(30981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[354, 16, 31, 421, 12, 11],⟨areaIndex (4,5,7),false,(32049/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 400, 5, 4, 43, 411, 410],⟨areaIndex (3,4,7),true,(1013/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 403, 30, 409, 49, 33],⟨areaIndex (2,5,8),true,(131077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 404, 406, 407, 48, 454, 5],⟨areaIndex (0,1,8),true,(74571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 405, 407, 408, 48, 39, 31],⟨areaIndex (0,2,8),true,(18193/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 406, 408, 409, 42, 43, 11],⟨areaIndex (1,2,8),true,(48259/500000)⟩⟩,
   .support 51 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [448, 21] ⟨areaIndex (1,4,9),true,(13501/40000)⟩, .regular ⟨.polynomial 30,[7, 408],⟨areaIndex (1,3,5),true,(361887/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 409],⟨areaIndex (2,3,5),true,(140529/200000)⟩⟩, .regular ⟨.polynomial 32,[11, 455, 439],⟨areaIndex (0,1,3),true,(34647/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(34647/100000)⟩, ⟨areaIndex (2,3,5),true,(140529/200000)⟩, ⟨areaIndex (1,3,5),true,(361887/500000)⟩,
   ⟨areaIndex (1,4,9),true,(13501/40000)⟩, ⟨areaIndex (1,2,8),true,(48259/500000)⟩, ⟨areaIndex (0,2,8),true,(18193/125000)⟩,
   ⟨areaIndex (0,1,8),true,(74571/500000)⟩, ⟨areaIndex (2,5,8),true,(131077/1000000)⟩, ⟨areaIndex (3,4,7),true,(1013/8000)⟩,
   ⟨areaIndex (4,5,7),false,(32049/62500)⟩, ⟨areaIndex (1,7,8),true,(30981/250000)⟩, ⟨areaIndex (1,5,7),true,(13719/62500)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 33,[6, 453, 438],⟨areaIndex (0,1,4),true,(167571/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 454, 428],⟨areaIndex (0,2,4),true,(41443/125000)⟩⟩,
   .regular ⟨.polynomial 38,[433, 430, 10],⟨areaIndex (2,3,4),true,(2501/8000)⟩⟩, .regular ⟨.polynomial 39,[430, 10, 417],⟨areaIndex (2,4,5),true,(317077/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[432, 18, 19],⟨areaIndex (2,4,9),true,(348331/1000000)⟩⟩, .regular ⟨.polynomial 3,[469, 457, 4, 41, 411],⟨areaIndex (0,1,9),true,(122477/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[470, 8, 467, 453, 375],⟨areaIndex (1,2,5),true,(105353/1000000)⟩⟩, .regular ⟨.polynomial 47,[471, 2, 5, 449, 412],⟨areaIndex (1,2,4),true,(47743/500000)⟩⟩,
   .regular ⟨.polynomial 5,[461, 11, 460, 446, 33],⟨areaIndex (4,8,9),true,(144723/1000000)⟩⟩, .regular ⟨.polynomial 42,[470, 10, 466, 2, 409],⟨areaIndex (0,2,5),true,(95679/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 421, 21, 427, 39],⟨areaIndex (1,5,8),true,(69683/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 422, 52, 428, 40],⟨areaIndex (2,5,8),true,(3277/25000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3277/25000)⟩, ⟨areaIndex (1,5,8),true,(69683/500000)⟩, ⟨areaIndex (0,2,5),true,(95679/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(144723/1000000)⟩, ⟨areaIndex (1,2,4),true,(47743/500000)⟩, ⟨areaIndex (1,2,5),true,(105353/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(122477/1000000)⟩, ⟨areaIndex (2,4,9),true,(348331/1000000)⟩, ⟨areaIndex (2,4,5),true,(317077/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(2501/8000)⟩, ⟨areaIndex (0,2,4),true,(41443/125000)⟩, ⟨areaIndex (0,1,4),true,(167571/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 13,[464, 421, 461, 3, 31],⟨areaIndex (4,7,9),true,(3957/31250)⟩⟩, .regular ⟨.polynomial 14,[9, 453, 428, 460, 441, 15, 37],⟨areaIndex (2,5,7),true,(36921/200000)⟩⟩,
   .regular ⟨.polynomial 56,[424, 12, 463, 10, 48, 442, 37],⟨areaIndex (0,5,7),true,(131551/1000000)⟩⟩, .regular ⟨.polynomial 52,[424, 13, 48, 443, 464, 442, 38],⟨areaIndex (0,7,8),true,(12029/125000)⟩⟩,
   .regular ⟨.polynomial 48,[42, 443, 427, 13, 433, 444, 38],⟨areaIndex (3,7,8),true,(3939/40000)⟩⟩, .regular ⟨.polynomial 54,[17, 445, 475, 33, 16, 448, 41],⟨areaIndex (0,2,7),true,(67453/500000)⟩⟩,
   .regular ⟨.polynomial 43,[465, 433, 20, 446, 11, 26, 382],⟨areaIndex (1,4,7),true,(14691/125000)⟩⟩, .regular ⟨.polynomial 53,[3, 468, 428],⟨areaIndex (0,8,9),true,(35279/125000)⟩⟩,
   .regular ⟨.polynomial 20,[460, 1, 28],⟨areaIndex (1,3,4),true,(337153/1000000)⟩⟩, .regular ⟨.polynomial 49,[461, 31, 4],⟨areaIndex (1,3,8),true,(315399/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[460, 11, 436],⟨areaIndex (1,4,5),true,(162683/500000)⟩⟩, .regular ⟨.polynomial 44,[387, 454, 9],⟨areaIndex (3,5,7),false,(125879/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(125879/200000)⟩, ⟨areaIndex (1,4,5),true,(162683/500000)⟩, ⟨areaIndex (1,3,8),true,(315399/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(337153/1000000)⟩, ⟨areaIndex (0,8,9),true,(35279/125000)⟩, ⟨areaIndex (1,4,7),true,(14691/125000)⟩,
   ⟨areaIndex (0,2,7),true,(67453/500000)⟩, ⟨areaIndex (3,7,8),true,(3939/40000)⟩, ⟨areaIndex (0,7,8),true,(12029/125000)⟩,
   ⟨areaIndex (0,5,7),true,(131551/1000000)⟩, ⟨areaIndex (2,5,7),true,(36921/200000)⟩, ⟨areaIndex (4,7,9),true,(3957/31250)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 23,[451, 12, 438],⟨areaIndex (2,4,5),true,(7927/25000)⟩⟩, .regular ⟨.polynomial 24,[453, 39, 12],⟨areaIndex (2,4,9),true,(87083/250000)⟩⟩,
   .regular ⟨.polynomial 50,[443, 9, 437],⟨areaIndex (3,5,7),true,(11379/40000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (0,1,4),false,(662847/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[27],⟨areaIndex (1,3,4),false,(332429/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(17073/25000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(162917/250000)⟩⟩, .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(59471/200000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(17073/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 471, 486, 39, 27, 436],⟨areaIndex (0,8,9),false,(30799/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 472, 487, 40, 486, 37],⟨areaIndex (4,8,9),true,(72363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[438, 0, 15, 488, 440, 5],⟨areaIndex (2,8,9),false,(151837/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(151837/250000)⟩, ⟨areaIndex (4,8,9),true,(72363/500000)⟩, ⟨areaIndex (0,8,9),false,(30799/50000)⟩,
   ⟨areaIndex (2,3,4),false,(17073/25000)⟩, ⟨areaIndex (3,4,5),false,(59471/200000)⟩, ⟨areaIndex (2,4,5),false,(162917/250000)⟩,
   ⟨areaIndex (2,4,9),false,(17073/25000)⟩, ⟨areaIndex (1,3,4),false,(332429/500000)⟩, ⟨areaIndex (0,1,4),false,(662847/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(11379/40000)⟩, ⟨areaIndex (2,4,9),true,(87083/250000)⟩, ⟨areaIndex (2,4,5),true,(7927/25000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[438, 446, 485, 21, 500, 29, 478],⟨areaIndex (1,2,7),true,(18861/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 45, 18, 477, 479, 467, 11],⟨areaIndex (2,7,9),true,(25743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[437, 452, 27, 476, 1, 466, 24],⟨areaIndex (2,7,8),true,(102801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 47, 467, 470, 503, 39, 38],⟨areaIndex (0,1,7),true,(40123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 48, 468, 471, 33, 42, 17],⟨areaIndex (1,5,7),true,(21953/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 49, 469, 472, 45, 19, 479],⟨areaIndex (1,7,8),true,(61969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[406, 15, 28, 473, 11, 10],⟨areaIndex (4,5,7),false,(102547/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 452, 5, 4, 40, 463, 462],⟨areaIndex (3,4,7),true,(12663/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[20, 455, 27, 461, 45, 30],⟨areaIndex (2,5,8),true,(1311/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 456, 458, 459, 44, 506, 5],⟨areaIndex (0,1,8),true,(149161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 457, 459, 460, 44, 36, 28],⟨areaIndex (0,2,8),true,(5823/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 458, 460, 461, 39, 40, 10],⟨areaIndex (1,2,8),true,(96523/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(96523/1000000)⟩, ⟨areaIndex (0,2,8),true,(5823/40000)⟩, ⟨areaIndex (0,1,8),true,(149161/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1311/10000)⟩, ⟨areaIndex (3,4,7),true,(12663/100000)⟩, ⟨areaIndex (4,5,7),false,(102547/200000)⟩,
   ⟨areaIndex (1,7,8),true,(61969/500000)⟩, ⟨areaIndex (1,5,7),true,(21953/100000)⟩, ⟨areaIndex (0,1,7),true,(40123/250000)⟩,
   ⟨areaIndex (2,7,8),true,(102801/1000000)⟩, ⟨areaIndex (2,7,9),true,(25743/200000)⟩, ⟨areaIndex (1,2,7),true,(18861/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.support 51 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [500, 20] ⟨areaIndex (1,4,9),true,(67507/200000)⟩, .regular ⟨.polynomial 30,[7, 460],⟨areaIndex (1,3,5),true,(180947/250000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 461],⟨areaIndex (2,3,5),true,(702651/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 504, 489],⟨areaIndex (0,1,4),true,(335161/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 505, 479],⟨areaIndex (0,2,4),true,(13263/40000)⟩⟩, .regular ⟨.polynomial 38,[484, 481, 9],⟨areaIndex (2,3,4),true,(31263/100000)⟩⟩,
   .regular ⟨.polynomial 39,[481, 9, 468],⟨areaIndex (2,4,5),true,(3171/10000)⟩⟩, .regular ⟨.polynomial 41,[519, 5, 516, 502, 424],⟨areaIndex (1,2,5),true,(21071/200000)⟩⟩,
   .regular ⟨.polynomial 5,[509, 7, 508, 494, 28],⟨areaIndex (4,8,9),true,(18091/125000)⟩⟩, .regular ⟨.polynomial 7,[7, 468, 16, 474, 33],⟨areaIndex (1,5,8),true,(27877/200000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 469, 44, 475, 34],⟨areaIndex (2,5,8),true,(131101/1000000)⟩⟩, .regular ⟨.polynomial 13,[511, 468, 508, 2, 25],⟨areaIndex (4,7,9),true,(12663/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(12663/100000)⟩, ⟨areaIndex (2,5,8),true,(131101/1000000)⟩, ⟨areaIndex (1,5,8),true,(27877/200000)⟩,
   ⟨areaIndex (4,8,9),true,(18091/125000)⟩, ⟨areaIndex (1,2,5),true,(21071/200000)⟩, ⟨areaIndex (2,4,5),true,(3171/10000)⟩,
   ⟨areaIndex (2,3,4),true,(31263/100000)⟩, ⟨areaIndex (0,2,4),true,(13263/40000)⟩, ⟨areaIndex (0,1,4),true,(335161/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702651/1000000)⟩, ⟨areaIndex (1,3,5),true,(180947/250000)⟩, ⟨areaIndex (1,4,9),true,(67507/200000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 14,[5, 500, 475, 507, 488, 10, 31],⟨areaIndex (2,5,7),true,(1477/8000)⟩⟩, .regular ⟨.polynomial 52,[470, 8, 41, 489, 510, 488, 31],⟨areaIndex (0,7,8),true,(24063/250000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 489, 473, 8, 479, 490, 31],⟨areaIndex (3,7,8),true,(19697/200000)⟩⟩, .regular ⟨.polynomial 43,[510, 478, 13, 491, 7, 19, 427],⟨areaIndex (1,4,7),true,(11753/100000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 513, 473],⟨areaIndex (0,8,9),true,(70563/250000)⟩⟩, .regular ⟨.polynomial 20,[505, 1, 21],⟨areaIndex (1,3,4),true,(8429/25000)⟩⟩,
   .regular ⟨.polynomial 49,[506, 24, 3],⟨areaIndex (1,3,8),true,(315423/1000000)⟩⟩, .regular ⟨.polynomial 23,[494, 8, 481],⟨areaIndex (2,4,5),true,(317101/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[496, 30, 8],⟨areaIndex (2,4,9),true,(69669/200000)⟩⟩, .regular ⟨.polynomial 50,[486, 6, 480],⟨areaIndex (3,5,7),true,(56897/200000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (0,1,4),false,(16571/25000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (1,3,4),false,(664839/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(664839/1000000)⟩, ⟨areaIndex (0,1,4),false,(16571/25000)⟩, ⟨areaIndex (3,5,7),true,(56897/200000)⟩,
   ⟨areaIndex (2,4,9),true,(69669/200000)⟩, ⟨areaIndex (2,4,5),true,(317101/1000000)⟩, ⟨areaIndex (1,3,8),true,(315423/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(8429/25000)⟩, ⟨areaIndex (0,8,9),true,(70563/250000)⟩, ⟨areaIndex (1,4,7),true,(11753/100000)⟩,
   ⟨areaIndex (3,7,8),true,(19697/200000)⟩, ⟨areaIndex (0,7,8),true,(24063/250000)⟩, ⟨areaIndex (2,5,7),true,(1477/8000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(682899/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(130331/200000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(682899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[4, 513, 528, 29, 527, 26],⟨areaIndex (4,8,9),true,(144729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[479, 0, 11, 529, 481, 3],⟨areaIndex (2,8,9),false,(607333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[5, 33, 13, 517, 519, 507, 8],⟨areaIndex (2,7,9),true,(64359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[477, 492, 20, 516, 41, 506, 17],⟨areaIndex (2,7,8),true,(102803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[4, 35, 507, 510, 31, 12, 517],⟨areaIndex (1,7,8),true,(123943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 489, 2, 1, 26, 500, 499],⟨areaIndex (3,4,7),true,(126631/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 492],⟨areaIndex (1,3,5),true,(723793/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[513, 510, 1],⟨areaIndex (2,3,4),true,(312631/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 510, 494, 0, 500, 511, 9],⟨areaIndex (3,7,8),true,(12311/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12311/125000)⟩, ⟨areaIndex (2,3,4),true,(312631/1000000)⟩, ⟨areaIndex (1,3,5),true,(723793/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(126631/1000000)⟩, ⟨areaIndex (1,7,8),true,(123943/1000000)⟩, ⟨areaIndex (2,7,8),true,(102803/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(64359/500000)⟩, ⟨areaIndex (2,8,9),false,(607333/1000000)⟩, ⟨areaIndex (4,8,9),true,(144729/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(682899/1000000)⟩, ⟨areaIndex (2,4,5),false,(130331/200000)⟩, ⟨areaIndex (2,4,9),false,(682899/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 50,[501, 0, 495],⟨areaIndex (3,5,7),true,(35561/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(35561/125000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(723793/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(35561/125000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppStage1
