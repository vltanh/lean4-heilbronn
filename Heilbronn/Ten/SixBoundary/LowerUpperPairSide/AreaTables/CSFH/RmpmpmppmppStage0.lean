module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((229817/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((56281/200000),(907/1000)), ((120309/1000000),(689413/1000000)), ((21133/200000),(758581/1000000)), ((402099/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(157/250))]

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
   ⟨areaIndex (0,2,9),false,(171601/250000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(142234073/200000000)⟩,
   ⟨areaIndex (0,1,4),false,(10002339/12500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (171601/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (142234073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (10002339/12500000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation35 : Relation := .fan (1,4,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 7 1 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,5,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .fan (0,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 4 3 5 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,3,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (3,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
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
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .six 2 4 0 7 8 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,7,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 4 0 5 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 7 0 1 3 4

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 4 7 0 1 2 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,4,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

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
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 57, 52],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 57, 17],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 58, 53],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 38, 32],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 3,[71, 59, 69, 66, 14],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 4,[41, 37, 40, 38, 6],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩,
   .regular ⟨.polynomial 5,[62, 46, 61, 47, 18],⟨areaIndex (4,8,9),true,(28271/250000)⟩⟩, .regular ⟨.polynomial 6,[55, 29, 51, 1, 7],⟨areaIndex (1,5,7),true,(50843/500000)⟩⟩,
   .regular ⟨.polynomial 7,[52, 23, 0, 29, 4],⟨areaIndex (1,5,8),true,(47471/500000)⟩⟩, .regular ⟨.polynomial 8,[45, 24, 3, 30, 5],⟨areaIndex (2,5,8),true,(47613/500000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 24, 62, 29, 9],⟨areaIndex (0,5,7),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 10,[67, 48, 62, 52, 8],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (0,5,7),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(47613/500000)⟩,
   ⟨areaIndex (1,5,8),true,(47471/500000)⟩, ⟨areaIndex (1,5,7),true,(50843/500000)⟩, ⟨areaIndex (4,8,9),true,(28271/250000)⟩,
   ⟨areaIndex (2,5,7),true,(20813/200000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[68, 39, 63, 43, 9],⟨areaIndex (0,2,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 12,[8, 43, 68, 58, 15],⟨areaIndex (0,2,9),true,(1628/15625)⟩⟩,
   .regular ⟨.polynomial 13,[69, 27, 66, 7, 12],⟨areaIndex (4,7,9),true,(27033/250000)⟩⟩, .regular ⟨.polynomial 14,[48, 58, 34, 65, 47, 59, 20],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[81, 44, 71, 63, 11, 48, 18],⟨areaIndex (0,2,7),true,(111857/1000000)⟩⟩, .regular ⟨.polynomial 16,[66, 39, 49, 61, 64, 43, 17],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 74, 59],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 75, 50],⟨areaIndex (0,2,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 72, 34],⟨areaIndex (0,5,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 20,[64, 3, 46],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩,
   .regular ⟨.polynomial 21,[63, 13, 40],⟨areaIndex (1,4,5),true,(140471/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 61, 8],⟨areaIndex (1,4,9),true,(151911/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(151911/500000)⟩, ⟨areaIndex (1,4,5),true,(140471/500000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩,
   ⟨areaIndex (0,5,9),true,(144063/500000)⟩, ⟨areaIndex (0,2,4),true,(144063/500000)⟩, ⟨areaIndex (0,1,4),true,(144063/500000)⟩,
   ⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (0,2,7),true,(111857/1000000)⟩, ⟨areaIndex (2,5,7),true,(130197/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(27033/250000)⟩, ⟨areaIndex (0,2,9),true,(1628/15625)⟩, ⟨areaIndex (0,2,8),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[55, 14, 42],⟨areaIndex (2,4,5),true,(140613/500000)⟩⟩, .regular ⟨.polynomial 24,[57, 53, 10],⟨areaIndex (2,4,9),true,(73533/250000)⟩⟩,
   .regular ⟨.polynomial 25,[87],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (1,3,4),false,(355937/500000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(359387/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(176467/250000)⟩⟩, .regular ⟨.polynomial 28,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[68],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (2,3,4),false,(359387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 75, 90, 22, 29, 41],⟨areaIndex (0,8,9),false,(636571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 76, 91, 23, 8, 6],⟨areaIndex (1,3,8),false,(625423/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(625423/1000000)⟩, ⟨areaIndex (0,8,9),false,(636571/1000000)⟩, ⟨areaIndex (2,3,4),false,(359387/500000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,5),false,(176467/250000)⟩,
   ⟨areaIndex (2,4,9),false,(359387/500000)⟩, ⟨areaIndex (1,3,4),false,(355937/500000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(73533/250000)⟩, ⟨areaIndex (2,4,5),true,(140613/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 77, 92, 24, 91, 12],⟨areaIndex (4,8,9),true,(130459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[44, 0, 88, 93, 46, 7],⟨areaIndex (2,8,9),false,(638027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[3, 51, 90, 91, 99, 62, 61],⟨areaIndex (3,4,7),true,(120173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 52, 91, 92, 94, 2],⟨areaIndex (4,7,9),true,(120449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 60, 79, 83, 85, 74, 67],⟨areaIndex (2,7,9),true,(60329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[44, 59, 32, 82, 88, 73, 25],⟨areaIndex (2,7,8),true,(24231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 3, 74, 77, 109, 108, 23],⟨areaIndex (0,1,7),true,(17789/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 4, 75, 78, 91, 87, 20],⟨areaIndex (1,5,7),true,(97539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 5, 76, 79, 90, 86, 85],⟨areaIndex (1,7,8),true,(23413/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 6, 77, 80, 13, 71],⟨areaIndex (3,5,7),false,(33013/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 7, 78, 81, 15, 13],⟨areaIndex (4,5,7),false,(562801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[9, 60, 6, 5, 110, 101, 26],⟨areaIndex (0,5,7),true,(122641/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(122641/1000000)⟩, ⟨areaIndex (4,5,7),false,(562801/1000000)⟩, ⟨areaIndex (3,5,7),false,(33013/50000)⟩,
   ⟨areaIndex (1,7,8),true,(23413/200000)⟩, ⟨areaIndex (1,5,7),true,(97539/500000)⟩, ⟨areaIndex (0,1,7),true,(17789/125000)⟩,
   ⟨areaIndex (2,7,8),true,(24231/250000)⟩, ⟨areaIndex (2,7,9),true,(60329/500000)⟩, ⟨areaIndex (4,7,9),true,(120449/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120173/1000000)⟩, ⟨areaIndex (2,8,9),false,(638027/1000000)⟩, ⟨areaIndex (4,8,9),true,(130459/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 63, 68, 69, 84, 32],⟨areaIndex (2,5,8),true,(116091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 64, 66, 67, 30, 113, 6],⟨areaIndex (0,1,8),true,(8337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 65, 67, 68, 30, 113, 33],⟨areaIndex (0,2,8),true,(128359/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 66],⟨areaIndex (1,3,5),true,(143383/200000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 67],⟨areaIndex (2,3,5),true,(348387/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 112, 96],⟨areaIndex (0,1,3),true,(41039/125000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 110, 95],⟨areaIndex (0,1,4),true,(9981/31250)⟩⟩, .regular ⟨.polynomial 34,[4, 111, 86],⟨areaIndex (0,2,4),true,(314359/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 94, 16],⟨areaIndex (1,4,9),true,(316139/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 95, 70],⟨areaIndex (1,8,9),true,(60613/200000)⟩⟩,
   .regular ⟨.polynomial 37,[93, 90, 19],⟨areaIndex (2,3,4),true,(306173/1000000)⟩⟩, .regular ⟨.polynomial 38,[90, 10, 77],⟨areaIndex (2,4,5),true,(302091/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(302091/1000000)⟩, ⟨areaIndex (2,3,4),true,(306173/1000000)⟩, ⟨areaIndex (1,8,9),true,(60613/200000)⟩,
   ⟨areaIndex (1,4,9),true,(316139/1000000)⟩, ⟨areaIndex (0,2,4),true,(314359/1000000)⟩, ⟨areaIndex (0,1,4),true,(9981/31250)⟩,
   ⟨areaIndex (0,1,3),true,(41039/125000)⟩, ⟨areaIndex (2,3,5),true,(348387/500000)⟩, ⟨areaIndex (1,3,5),true,(143383/200000)⟩,
   ⟨areaIndex (0,2,8),true,(128359/1000000)⟩, ⟨areaIndex (0,1,8),true,(8337/62500)⟩, ⟨areaIndex (2,5,8),true,(116091/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[18, 19, 73],⟨areaIndex (2,8,9),true,(155291/500000)⟩⟩, .regular ⟨.polynomial 3,[128, 116, 6, 47, 71],⟨areaIndex (0,1,9),true,(1387/12500)⟩⟩,
   .regular ⟨.polynomial 40,[129, 10, 126, 112, 35],⟨areaIndex (1,2,5),true,(26117/250000)⟩⟩, .regular ⟨.polynomial 5,[119, 6, 118, 104, 35],⟨areaIndex (4,8,9),true,(13207/100000)⟩⟩,
   .regular ⟨.polynomial 41,[128, 11, 124, 1, 68],⟨areaIndex (0,2,5),true,(94879/1000000)⟩⟩, .regular ⟨.polynomial 7,[13, 80, 21, 86, 19],⟨areaIndex (1,5,8),true,(128457/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 81, 50, 87, 20],⟨areaIndex (2,5,8),true,(116481/1000000)⟩⟩, .regular ⟨.polynomial 13,[122, 80, 119, 3, 32],⟨areaIndex (4,7,9),true,(30171/250000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 111, 87, 118, 100, 16, 39],⟨areaIndex (2,5,7),true,(42393/250000)⟩⟩, .regular ⟨.polynomial 15,[14, 28, 124, 116, 7, 101, 71],⟨areaIndex (0,2,7),true,(317/2500)⟩⟩,
   .regular ⟨.polynomial 42,[120, 89, 18, 102, 7, 31, 38],⟨areaIndex (1,4,7),true,(57979/500000)⟩⟩, .regular ⟨.polynomial 20,[114, 0, 32],⟨areaIndex (1,3,4),true,(329131/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(329131/1000000)⟩, ⟨areaIndex (1,4,7),true,(57979/500000)⟩, ⟨areaIndex (0,2,7),true,(317/2500)⟩,
   ⟨areaIndex (2,5,7),true,(42393/250000)⟩, ⟨areaIndex (4,7,9),true,(30171/250000)⟩, ⟨areaIndex (2,5,8),true,(116481/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(128457/1000000)⟩, ⟨areaIndex (0,2,5),true,(94879/1000000)⟩, ⟨areaIndex (4,8,9),true,(13207/100000)⟩,
   ⟨areaIndex (1,2,5),true,(26117/250000)⟩, ⟨areaIndex (0,1,9),true,(1387/12500)⟩, ⟨areaIndex (2,8,9),true,(155291/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[113, 6, 90],⟨areaIndex (1,4,5),true,(314457/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 111, 5],⟨areaIndex (1,4,9),true,(164821/500000)⟩⟩,
   .regular ⟨.polynomial 43,[42, 109, 5],⟨areaIndex (3,5,7),false,(161107/250000)⟩⟩, .regular ⟨.polynomial 23,[106, 8, 93],⟨areaIndex (2,4,5),true,(302481/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[108, 35, 8],⟨areaIndex (2,4,9),true,(167171/500000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,1,4),false,(670869/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[23],⟨areaIndex (1,3,4),false,(21269/31250)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(697519/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(332829/500000)⟩⟩, .support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [20, 46] ⟨areaIndex (0,2,9),true,(117319/1000000)⟩,
   .regular ⟨.polynomial 28,[29],⟨areaIndex (3,4,5),false,(151613/500000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(697519/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(697519/1000000)⟩, ⟨areaIndex (3,4,5),false,(151613/500000)⟩, ⟨areaIndex (0,2,9),true,(117319/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(332829/500000)⟩, ⟨areaIndex (2,4,9),false,(697519/1000000)⟩, ⟨areaIndex (1,3,4),false,(21269/31250)⟩,
   ⟨areaIndex (0,1,4),false,(670869/1000000)⟩, ⟨areaIndex (2,4,9),true,(167171/500000)⟩, ⟨areaIndex (2,4,5),true,(302481/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(161107/250000)⟩, ⟨areaIndex (1,4,9),true,(164821/500000)⟩, ⟨areaIndex (1,4,5),true,(314457/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 125, 140, 34, 22, 91],⟨areaIndex (0,8,9),false,(124147/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 126, 141, 35, 58, 6],⟨areaIndex (1,3,8),false,(30651/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[8, 127, 142, 36, 97, 88],⟨areaIndex (1,8,9),false,(46559/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 128, 143, 37, 142, 13],⟨areaIndex (4,8,9),true,(141903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[96, 109, 142, 146, 155, 138, 25],⟨areaIndex (1,2,8),true,(94211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[96, 1, 140, 145, 98, 9],⟨areaIndex (2,8,9),false,(77753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[96, 104, 142, 42, 157, 27, 135],⟨areaIndex (1,2,7),true,(94211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 104, 143, 144, 146, 3],⟨areaIndex (4,7,9),true,(31309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[6, 112, 47, 135, 156, 152, 146],⟨areaIndex (0,5,7),true,(128519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 113, 48, 136, 138, 127, 32],⟨areaIndex (2,7,9),true,(15751/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[97, 112, 28, 135, 3, 126, 25],⟨areaIndex (2,7,8),true,(20241/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[8, 108, 133, 50, 23, 119, 118],⟨areaIndex (3,4,7),true,(61239/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(61239/500000)⟩, ⟨areaIndex (2,7,8),true,(20241/200000)⟩, ⟨areaIndex (2,7,9),true,(15751/125000)⟩,
   ⟨areaIndex (0,5,7),true,(128519/1000000)⟩, ⟨areaIndex (4,7,9),true,(31309/250000)⟩, ⟨areaIndex (1,2,7),true,(94211/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(77753/125000)⟩, ⟨areaIndex (1,2,8),true,(94211/1000000)⟩, ⟨areaIndex (4,8,9),true,(141903/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(46559/62500)⟩, ⟨areaIndex (1,3,8),false,(30651/50000)⟩, ⟨areaIndex (0,8,9),false,(124147/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 0, 128, 131, 163, 42, 41],⟨areaIndex (0,1,7),true,(77279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[13, 1, 129, 132, 34, 45, 24],⟨areaIndex (1,5,7),true,(214123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 2, 130, 133, 17, 15],⟨areaIndex (4,5,7),false,(66073/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[19, 7, 5, 131, 10, 140, 41],⟨areaIndex (1,7,8),true,(4849/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 113, 6, 5, 41, 124, 123],⟨areaIndex (3,4,7),true,(124871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[26, 116, 121, 122, 48, 32],⟨areaIndex (2,5,8),true,(5001/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 117, 119, 120, 47, 166, 5],⟨areaIndex (0,1,8),true,(71831/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 118, 120, 121, 47, 38, 33],⟨areaIndex (0,2,8),true,(13911/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 119, 121, 122, 153, 41, 13],⟨areaIndex (1,2,8),true,(9523/100000)⟩⟩, .regular ⟨.polynomial 30,[5, 120],⟨areaIndex (1,3,5),true,(28843/40000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 121],⟨areaIndex (2,3,5),true,(140211/200000)⟩⟩, .regular ⟨.polynomial 32,[10, 166, 150],⟨areaIndex (0,1,3),true,(170279/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(170279/500000)⟩, ⟨areaIndex (2,3,5),true,(140211/200000)⟩, ⟨areaIndex (1,3,5),true,(28843/40000)⟩,
   ⟨areaIndex (1,2,8),true,(9523/100000)⟩, ⟨areaIndex (0,2,8),true,(13911/100000)⟩, ⟨areaIndex (0,1,8),true,(71831/500000)⟩,
   ⟨areaIndex (2,5,8),true,(5001/40000)⟩, ⟨areaIndex (3,4,7),true,(124871/1000000)⟩, ⟨areaIndex (1,7,8),true,(4849/40000)⟩,
   ⟨areaIndex (4,5,7),false,(66073/125000)⟩, ⟨areaIndex (1,5,7),true,(214123/1000000)⟩, ⟨areaIndex (0,1,7),true,(77279/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[5, 164, 149],⟨areaIndex (0,1,4),true,(164831/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 165, 140],⟨areaIndex (0,2,4),true,(32511/100000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 162, 124],⟨areaIndex (0,5,9),true,(314519/1000000)⟩⟩, .regular ⟨.polynomial 35,[40, 149, 19],⟨areaIndex (1,4,9),true,(167097/500000)⟩⟩,
   .regular ⟨.polynomial 37,[147, 144, 11],⟨areaIndex (2,3,4),true,(310871/1000000)⟩⟩, .regular ⟨.polynomial 38,[144, 11, 131],⟨areaIndex (2,4,5),true,(12441/40000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 20, 127],⟨areaIndex (2,8,9),true,(320213/1000000)⟩⟩, .regular ⟨.polynomial 3,[182, 170, 6, 33, 125],⟨areaIndex (0,1,9),true,(58541/500000)⟩⟩,
   .regular ⟨.polynomial 40,[183, 10, 180, 166, 89],⟨areaIndex (1,2,5),true,(21001/200000)⟩⟩, .regular ⟨.polynomial 5,[173, 5, 172, 158, 39],⟨areaIndex (4,8,9),true,(71267/500000)⟩⟩,
   .regular ⟨.polynomial 41,[182, 11, 178, 1, 122],⟨areaIndex (0,2,5),true,(11929/125000)⟩⟩, .regular ⟨.polynomial 7,[13, 134, 21, 140, 44],⟨areaIndex (1,5,8),true,(67481/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(67481/500000)⟩, ⟨areaIndex (0,2,5),true,(11929/125000)⟩, ⟨areaIndex (4,8,9),true,(71267/500000)⟩,
   ⟨areaIndex (1,2,5),true,(21001/200000)⟩, ⟨areaIndex (0,1,9),true,(58541/500000)⟩, ⟨areaIndex (2,8,9),true,(320213/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(12441/40000)⟩, ⟨areaIndex (2,3,4),true,(310871/1000000)⟩, ⟨areaIndex (1,4,9),true,(167097/500000)⟩,
   ⟨areaIndex (0,5,9),true,(314519/1000000)⟩, ⟨areaIndex (0,2,4),true,(32511/100000)⟩, ⟨areaIndex (0,1,4),true,(164831/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[13, 135, 51, 141, 45],⟨areaIndex (2,5,8),true,(125643/1000000)⟩⟩, .regular ⟨.polynomial 13,[176, 134, 173, 3, 36],⟨areaIndex (4,7,9),true,(125331/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 165, 141, 172, 154, 16, 43],⟨areaIndex (2,5,7),true,(11197/62500)⟩⟩, .regular ⟨.polynomial 46,[145, 154, 138, 10, 144, 155, 42],⟨areaIndex (3,7,8),true,(23851/250000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 30, 179, 33, 8, 156, 126],⟨areaIndex (0,2,7),true,(65867/500000)⟩⟩, .regular ⟨.polynomial 42,[175, 144, 19, 157, 8, 24, 93],⟨areaIndex (1,4,7),true,(117/1000)⟩⟩,
   .regular ⟨.polynomial 20,[169, 0, 25],⟨areaIndex (1,3,4),true,(334871/1000000)⟩⟩, .regular ⟨.polynomial 47,[170, 27, 3],⟨areaIndex (1,3,8),true,(309629/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[169, 8, 146],⟨areaIndex (1,4,5),true,(160481/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 167, 7],⟨areaIndex (1,4,9),true,(335331/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[98, 165, 7],⟨areaIndex (3,5,7),false,(19839/31250)⟩⟩, .regular ⟨.polynomial 23,[162, 10, 149],⟨areaIndex (2,4,5),true,(311643/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(311643/1000000)⟩, ⟨areaIndex (3,5,7),false,(19839/31250)⟩, ⟨areaIndex (1,4,9),true,(335331/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(160481/500000)⟩, ⟨areaIndex (1,3,8),true,(309629/1000000)⟩, ⟨areaIndex (1,3,4),true,(334871/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(117/1000)⟩, ⟨areaIndex (0,2,7),true,(65867/500000)⟩, ⟨areaIndex (3,7,8),true,(23851/250000)⟩,
   ⟨areaIndex (2,5,7),true,(11197/62500)⟩, ⟨areaIndex (4,7,9),true,(125331/1000000)⟩, ⟨areaIndex (2,5,8),true,(125643/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[164, 38, 10],⟨areaIndex (2,4,9),true,(344339/1000000)⟩⟩, .regular ⟨.polynomial 48,[154, 9, 148],⟨areaIndex (3,5,7),true,(70351/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,1,4),false,(665129/1000000)⟩⟩, .regular ⟨.polynomial 26,[26],⟨areaIndex (1,3,4),false,(335169/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(688357/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(655661/1000000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [23, 53] ⟨areaIndex (0,2,9),true,(62957/500000)⟩, .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(59789/200000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (2,3,4),false,(688357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 182, 197, 38, 25, 148],⟨areaIndex (0,8,9),false,(617641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 183, 198, 39, 197, 12],⟨areaIndex (4,8,9),true,(143923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[150, 0, 194, 199, 152, 6],⟨areaIndex (2,8,9),false,(615303/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(615303/1000000)⟩, ⟨areaIndex (4,8,9),true,(143923/1000000)⟩, ⟨areaIndex (0,8,9),false,(617641/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(688357/1000000)⟩, ⟨areaIndex (3,4,5),false,(59789/200000)⟩, ⟨areaIndex (0,2,9),true,(62957/500000)⟩,
   ⟨areaIndex (2,4,5),false,(655661/1000000)⟩, ⟨areaIndex (2,4,9),false,(688357/1000000)⟩, ⟨areaIndex (1,3,4),false,(335169/500000)⟩,
   ⟨areaIndex (0,1,4),false,(665129/1000000)⟩, ⟨areaIndex (3,5,7),true,(70351/250000)⟩, ⟨areaIndex (2,4,9),true,(344339/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[150, 158, 196, 51, 211, 27, 189],⟨areaIndex (1,2,7),true,(23567/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 44, 19, 188, 190, 179, 12],⟨areaIndex (2,7,9),true,(127869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[149, 164, 26, 187, 1, 178, 23],⟨areaIndex (2,7,8),true,(51111/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 46, 179, 182, 214, 39, 38],⟨areaIndex (0,1,7),true,(7921/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 47, 180, 183, 31, 42, 19],⟨areaIndex (1,5,7),true,(43483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 48, 181, 184, 44, 21, 190],⟨areaIndex (1,7,8),true,(7667/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[118, 16, 27, 185, 12, 10],⟨areaIndex (4,5,7),false,(258987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[7, 164, 5, 4, 32, 205, 40],⟨areaIndex (0,5,7),true,(130169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 165, 6, 5, 39, 176, 175],⟨areaIndex (3,4,7),true,(12593/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[22, 168, 29, 174, 46, 30],⟨areaIndex (2,5,8),true,(128943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 169, 171, 172, 45, 218, 6],⟨areaIndex (0,1,8),true,(147237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 170, 172, 173, 45, 36, 30],⟨areaIndex (0,2,8),true,(143187/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(143187/1000000)⟩, ⟨areaIndex (0,1,8),true,(147237/1000000)⟩, ⟨areaIndex (2,5,8),true,(128943/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12593/100000)⟩, ⟨areaIndex (0,5,7),true,(130169/1000000)⟩, ⟨areaIndex (4,5,7),false,(258987/500000)⟩,
   ⟨areaIndex (1,7,8),true,(7667/62500)⟩, ⟨areaIndex (1,5,7),true,(43483/200000)⟩, ⟨areaIndex (0,1,7),true,(7921/50000)⟩,
   ⟨areaIndex (2,7,8),true,(51111/500000)⟩, ⟨areaIndex (2,7,9),true,(127869/1000000)⟩, ⟨areaIndex (1,2,7),true,(23567/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 171, 173, 174, 205, 39, 11],⟨areaIndex (1,2,8),true,(95383/1000000)⟩⟩, .support 49 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [212, 22] ⟨areaIndex (1,4,9),true,(84077/250000)⟩,
   .regular ⟨.polynomial 30,[8, 173],⟨areaIndex (1,3,5),true,(361261/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 174],⟨areaIndex (2,3,5),true,(87759/125000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 219, 203],⟨areaIndex (0,1,3),true,(17221/50000)⟩⟩, .regular ⟨.polynomial 33,[6, 217, 202],⟨areaIndex (0,1,4),true,(333237/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 218, 193],⟨areaIndex (0,2,4),true,(329187/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 215, 177],⟨areaIndex (0,5,9),true,(316169/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[199, 196, 11],⟨areaIndex (2,3,4),true,(31193/100000)⟩⟩, .regular ⟨.polynomial 38,[196, 11, 183],⟨areaIndex (2,4,5),true,(314943/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 20, 179],⟨areaIndex (2,8,9),true,(323091/1000000)⟩⟩, .regular ⟨.polynomial 3,[234, 222, 5, 28, 177],⟨areaIndex (0,1,9),true,(120807/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(120807/1000000)⟩, ⟨areaIndex (2,8,9),true,(323091/1000000)⟩, ⟨areaIndex (2,4,5),true,(314943/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(31193/100000)⟩, ⟨areaIndex (0,5,9),true,(316169/1000000)⟩, ⟨areaIndex (0,2,4),true,(329187/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(333237/1000000)⟩, ⟨areaIndex (0,1,3),true,(17221/50000)⟩, ⟨areaIndex (2,3,5),true,(87759/125000)⟩,
   ⟨areaIndex (1,3,5),true,(361261/500000)⟩, ⟨areaIndex (1,4,9),true,(84077/250000)⟩, ⟨areaIndex (1,2,8),true,(95383/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[235, 9, 232, 218, 141],⟨areaIndex (1,2,5),true,(13149/125000)⟩⟩, .regular ⟨.polynomial 5,[225, 11, 224, 210, 34],⟨areaIndex (4,8,9),true,(7203/50000)⟩⟩,
   .regular ⟨.polynomial 41,[234, 10, 230, 1, 174],⟨areaIndex (0,2,5),true,(4779/50000)⟩⟩, .regular ⟨.polynomial 7,[12, 186, 22, 192, 40],⟨areaIndex (1,5,8),true,(137693/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 187, 49, 193, 41],⟨areaIndex (2,5,8),true,(32273/250000)⟩⟩, .regular ⟨.polynomial 13,[228, 186, 225, 3, 31],⟨areaIndex (4,7,9),true,(126189/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 217, 193, 224, 206, 15, 38],⟨areaIndex (2,5,7),true,(182641/1000000)⟩⟩, .regular ⟨.polynomial 50,[188, 12, 226, 207, 227, 206, 38],⟨areaIndex (0,7,8),true,(94733/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 207, 191, 11, 197, 208, 38],⟨areaIndex (3,7,8),true,(1947/20000)⟩⟩, .regular ⟨.polynomial 15,[15, 31, 232, 32, 9, 209, 179],⟨areaIndex (0,2,7),true,(133363/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[228, 197, 19, 210, 9, 25, 146],⟨areaIndex (1,4,7),true,(7331/62500)⟩⟩, .regular ⟨.polynomial 51,[3, 231, 192],⟨areaIndex (0,8,9),true,(280733/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(280733/1000000)⟩, ⟨areaIndex (1,4,7),true,(7331/62500)⟩, ⟨areaIndex (0,2,7),true,(133363/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1947/20000)⟩, ⟨areaIndex (0,7,8),true,(94733/1000000)⟩, ⟨areaIndex (2,5,7),true,(182641/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(126189/1000000)⟩, ⟨areaIndex (2,5,8),true,(32273/250000)⟩, ⟨areaIndex (1,5,8),true,(137693/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4779/50000)⟩, ⟨areaIndex (4,8,9),true,(7203/50000)⟩, ⟨areaIndex (1,2,5),true,(13149/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[223, 1, 27],⟨areaIndex (1,3,4),true,(168113/500000)⟩⟩, .regular ⟨.polynomial 47,[224, 31, 4],⟨areaIndex (1,3,8),true,(156511/500000)⟩⟩,
   .regular ⟨.polynomial 21,[223, 10, 200],⟨areaIndex (1,4,5),true,(323693/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 221, 9],⟨areaIndex (1,4,9),true,(67297/200000)⟩⟩,
   .regular ⟨.polynomial 43,[152, 219, 9],⟨areaIndex (3,5,7),false,(631359/1000000)⟩⟩, .regular ⟨.polynomial 23,[216, 12, 203],⟨areaIndex (2,4,5),true,(78773/250000)⟩⟩,
   .regular ⟨.polynomial 24,[218, 40, 12],⟨areaIndex (2,4,9),true,(173529/500000)⟩⟩, .regular ⟨.polynomial 48,[208, 10, 202],⟨areaIndex (3,5,7),true,(5667/20000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,1,4),false,(331887/500000)⟩⟩, .regular ⟨.polynomial 26,[27],⟨areaIndex (1,3,4),false,(666763/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(171227/250000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(326471/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(326471/500000)⟩, ⟨areaIndex (2,4,9),false,(171227/250000)⟩, ⟨areaIndex (1,3,4),false,(666763/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(331887/500000)⟩, ⟨areaIndex (3,5,7),true,(5667/20000)⟩, ⟨areaIndex (2,4,9),true,(173529/500000)⟩,
   ⟨areaIndex (2,4,5),true,(78773/250000)⟩, ⟨areaIndex (3,5,7),false,(631359/1000000)⟩, ⟨areaIndex (1,4,9),true,(67297/200000)⟩,
   ⟨areaIndex (1,4,5),true,(323693/1000000)⟩, ⟨areaIndex (1,3,8),true,(156511/500000)⟩, ⟨areaIndex (1,3,4),true,(168113/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [25, 50] ⟨areaIndex (0,2,9),true,(128023/1000000)⟩, .regular ⟨.polynomial 28,[33],⟨areaIndex (3,4,5),false,(37241/125000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (2,3,4),false,(171227/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 236, 251, 40, 27, 202],⟨areaIndex (0,8,9),false,(616583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 237, 252, 41, 251, 12],⟨areaIndex (4,8,9),true,(144379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[204, 0, 17, 253, 206, 6],⟨areaIndex (2,8,9),false,(306699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[204, 212, 250, 46, 265, 29, 243],⟨areaIndex (1,2,7),true,(5893/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 46, 20, 242, 244, 233, 12],⟨areaIndex (2,7,9),true,(25687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[203, 218, 28, 241, 1, 232, 25],⟨areaIndex (2,7,8),true,(1603/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 48, 233, 236, 268, 40, 39],⟨areaIndex (0,1,7),true,(159759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 49, 234, 237, 33, 43, 19],⟨areaIndex (1,5,7),true,(43737/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 50, 235, 238, 46, 21, 244],⟨areaIndex (1,7,8),true,(123313/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(123313/1000000)⟩, ⟨areaIndex (1,5,7),true,(43737/200000)⟩, ⟨areaIndex (0,1,7),true,(159759/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(1603/15625)⟩, ⟨areaIndex (2,7,9),true,(25687/200000)⟩, ⟨areaIndex (1,2,7),true,(5893/62500)⟩,
   ⟨areaIndex (2,8,9),false,(306699/500000)⟩, ⟨areaIndex (4,8,9),true,(144379/1000000)⟩, ⟨areaIndex (0,8,9),false,(616583/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(171227/250000)⟩, ⟨areaIndex (3,4,5),false,(37241/125000)⟩, ⟨areaIndex (0,2,9),true,(128023/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[172, 16, 29, 239, 12, 10],⟨areaIndex (4,5,7),false,(64313/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[7, 218, 5, 4, 34, 259, 41],⟨areaIndex (0,5,7),true,(32679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 219, 6, 5, 41, 230, 229],⟨areaIndex (3,4,7),true,(7887/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[22, 222, 30, 228, 47, 32],⟨areaIndex (2,5,8),true,(130319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 223, 225, 226, 46, 272, 6],⟨areaIndex (0,1,8),true,(148491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 224, 226, 227, 46, 38, 31],⟨areaIndex (0,2,8),true,(28927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 225, 227, 228, 259, 41, 11],⟨areaIndex (1,2,8),true,(23859/250000)⟩⟩, .support 49 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [266, 22] ⟨areaIndex (1,4,9),true,(337037/1000000)⟩,
   .regular ⟨.polynomial 30,[8, 227],⟨areaIndex (1,3,5),true,(723163/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 228],⟨areaIndex (2,3,5),true,(351221/500000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 273, 257],⟨areaIndex (0,1,3),true,(345759/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 271, 256],⟨areaIndex (0,1,4),true,(334491/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(334491/1000000)⟩, ⟨areaIndex (0,1,3),true,(345759/1000000)⟩, ⟨areaIndex (2,3,5),true,(351221/500000)⟩,
   ⟨areaIndex (1,3,5),true,(723163/1000000)⟩, ⟨areaIndex (1,4,9),true,(337037/1000000)⟩, ⟨areaIndex (1,2,8),true,(23859/250000)⟩,
   ⟨areaIndex (0,2,8),true,(28927/200000)⟩, ⟨areaIndex (0,1,8),true,(148491/1000000)⟩, ⟨areaIndex (2,5,8),true,(130319/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(7887/62500)⟩, ⟨areaIndex (0,5,7),true,(32679/250000)⟩, ⟨areaIndex (4,5,7),false,(64313/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[6, 272, 247],⟨areaIndex (0,2,4),true,(66127/200000)⟩⟩, .regular ⟨.polynomial 45,[11, 269, 231],⟨areaIndex (0,5,9),true,(79179/250000)⟩⟩,
   .regular ⟨.polynomial 37,[253, 250, 11],⟨areaIndex (2,3,4),true,(4878/15625)⟩⟩, .regular ⟨.polynomial 38,[250, 11, 237],⟨areaIndex (2,4,5),true,(316319/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 20, 233],⟨areaIndex (2,8,9),true,(324027/1000000)⟩⟩, .regular ⟨.polynomial 3,[288, 276, 5, 28, 231],⟨areaIndex (0,1,9),true,(60893/500000)⟩⟩,
   .regular ⟨.polynomial 40,[289, 9, 286, 272, 195],⟨areaIndex (1,2,5),true,(52637/500000)⟩⟩, .regular ⟨.polynomial 5,[279, 11, 278, 264, 34],⟨areaIndex (4,8,9),true,(18057/125000)⟩⟩,
   .regular ⟨.polynomial 41,[288, 10, 284, 1, 228],⟨areaIndex (0,2,5),true,(47819/500000)⟩⟩, .regular ⟨.polynomial 7,[12, 240, 22, 246, 40],⟨areaIndex (1,5,8),true,(27747/200000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 241, 51, 247, 41],⟨areaIndex (2,5,8),true,(130373/1000000)⟩⟩, .regular ⟨.polynomial 13,[282, 240, 279, 3, 31],⟨areaIndex (4,7,9),true,(25293/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(25293/200000)⟩, ⟨areaIndex (2,5,8),true,(130373/1000000)⟩, ⟨areaIndex (1,5,8),true,(27747/200000)⟩,
   ⟨areaIndex (0,2,5),true,(47819/500000)⟩, ⟨areaIndex (4,8,9),true,(18057/125000)⟩, ⟨areaIndex (1,2,5),true,(52637/500000)⟩,
   ⟨areaIndex (0,1,9),true,(60893/500000)⟩, ⟨areaIndex (2,8,9),true,(324027/1000000)⟩, ⟨areaIndex (2,4,5),true,(316319/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(4878/15625)⟩, ⟨areaIndex (0,5,9),true,(79179/250000)⟩, ⟨areaIndex (0,2,4),true,(66127/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 14,[8, 271, 247, 278, 260, 15, 38],⟨areaIndex (2,5,7),true,(183901/1000000)⟩⟩, .regular ⟨.polynomial 52,[243, 12, 281, 9, 11, 261, 38],⟨areaIndex (0,5,7),true,(130851/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[243, 13, 50, 262, 282, 261, 39],⟨areaIndex (0,7,8),true,(47821/500000)⟩⟩, .regular ⟨.polynomial 46,[43, 262, 246, 12, 252, 263, 39],⟨areaIndex (3,7,8),true,(9807/100000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 264, 293, 33, 16, 267, 42],⟨areaIndex (0,2,7),true,(67167/500000)⟩⟩, .regular ⟨.polynomial 42,[283, 252, 20, 265, 10, 26, 201],⟨areaIndex (1,4,7),true,(29351/250000)⟩⟩,
   .regular ⟨.polynomial 54,[290, 3, 251],⟨areaIndex (0,4,7),true,(140821/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 287, 249],⟨areaIndex (0,5,9),true,(316851/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 288, 249],⟨areaIndex (0,8,9),true,(140821/500000)⟩⟩, .regular ⟨.polynomial 20,[280, 3, 30],⟨areaIndex (1,3,4),true,(84149/250000)⟩⟩,
   .regular ⟨.polynomial 47,[281, 34, 6],⟨areaIndex (1,3,8),true,(314383/1000000)⟩⟩, .regular ⟨.polynomial 21,[280, 13, 257],⟨areaIndex (1,4,5),true,(64947/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(64947/200000)⟩, ⟨areaIndex (1,3,8),true,(314383/1000000)⟩, ⟨areaIndex (1,3,4),true,(84149/250000)⟩,
   ⟨areaIndex (0,8,9),true,(140821/500000)⟩, ⟨areaIndex (0,5,9),true,(316851/1000000)⟩, ⟨areaIndex (0,4,7),true,(140821/500000)⟩,
   ⟨areaIndex (1,4,7),true,(29351/250000)⟩, ⟨areaIndex (0,2,7),true,(67167/500000)⟩, ⟨areaIndex (3,7,8),true,(9807/100000)⟩,
   ⟨areaIndex (0,7,8),true,(47821/500000)⟩, ⟨areaIndex (0,5,7),true,(130851/1000000)⟩, ⟨areaIndex (2,5,7),true,(183901/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[208, 275, 11],⟨areaIndex (3,5,7),false,(630099/1000000)⟩⟩, .regular ⟨.polynomial 23,[272, 14, 259],⟨areaIndex (2,4,5),true,(316373/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[274, 42, 14],⟨areaIndex (2,4,9),true,(3479/10000)⟩⟩, .regular ⟨.polynomial 48,[264, 11, 258],⟨areaIndex (3,5,7),true,(28407/100000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (0,1,4),false,(165851/250000)⟩⟩, .regular ⟨.polynomial 26,[29],⟨areaIndex (1,3,4),false,(665509/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(683627/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(6521/10000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [27, 52] ⟨areaIndex (0,2,9),true,(128729/1000000)⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (3,4,5),false,(148779/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (2,3,4),false,(683627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[6, 292, 307, 42, 29, 258],⟨areaIndex (0,8,9),false,(616299/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(616299/1000000)⟩, ⟨areaIndex (2,3,4),false,(683627/1000000)⟩, ⟨areaIndex (3,4,5),false,(148779/500000)⟩,
   ⟨areaIndex (0,2,9),true,(128729/1000000)⟩, ⟨areaIndex (2,4,5),false,(6521/10000)⟩, ⟨areaIndex (2,4,9),false,(683627/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(665509/1000000)⟩, ⟨areaIndex (0,1,4),false,(165851/250000)⟩, ⟨areaIndex (3,5,7),true,(28407/100000)⟩,
   ⟨areaIndex (2,4,9),true,(3479/10000)⟩, ⟨areaIndex (2,4,5),true,(316373/1000000)⟩, ⟨areaIndex (3,5,7),false,(630099/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 293, 308, 43, 307, 40],⟨areaIndex (4,8,9),true,(144537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[260, 0, 16, 309, 262, 6],⟨areaIndex (2,8,9),false,(612987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[260, 268, 306, 24, 321, 31, 299],⟨areaIndex (1,2,7),true,(11787/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 48, 21, 298, 300, 289, 12],⟨areaIndex (2,7,9),true,(6431/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[260, 12, 53, 299, 10, 16],⟨areaIndex (1,4,7),false,(15263/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[260, 275, 31, 298, 2, 289, 28],⟨areaIndex (2,7,8),true,(51363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 51, 290, 293, 325, 43, 42],⟨areaIndex (0,1,7),true,(160237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 52, 291, 294, 36, 46, 19],⟨areaIndex (1,5,7),true,(109593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 292, 295, 49, 21, 301],⟨areaIndex (1,7,8),true,(61783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[229, 17, 32, 296, 13, 11],⟨areaIndex (4,5,7),false,(513351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[8, 275, 6, 4, 37, 316, 26],⟨areaIndex (0,5,7),true,(130913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 276, 7, 5, 44, 287, 286],⟨areaIndex (3,4,7),true,(63127/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(63127/500000)⟩, ⟨areaIndex (0,5,7),true,(130913/1000000)⟩, ⟨areaIndex (4,5,7),false,(513351/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(61783/500000)⟩, ⟨areaIndex (1,5,7),true,(109593/500000)⟩, ⟨areaIndex (0,1,7),true,(160237/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(51363/500000)⟩, ⟨areaIndex (1,4,7),false,(15263/40000)⟩, ⟨areaIndex (2,7,9),true,(6431/50000)⟩,
   ⟨areaIndex (1,2,7),true,(11787/125000)⟩, ⟨areaIndex (2,8,9),false,(612987/1000000)⟩, ⟨areaIndex (4,8,9),true,(144537/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 279, 32, 285, 50, 35],⟨areaIndex (2,5,8),true,(6541/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 280, 282, 283, 49, 329, 6],⟨areaIndex (0,1,8),true,(148929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 281, 283, 284, 49, 41, 33],⟨areaIndex (0,2,8),true,(7261/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 282, 284, 285, 316, 44, 12],⟨areaIndex (1,2,8),true,(47729/500000)⟩⟩,
   .support 49 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [323, 23] ⟨areaIndex (1,4,9),true,(84309/250000)⟩, .regular ⟨.polynomial 30,[8, 284],⟨areaIndex (1,3,5),true,(90427/125000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 285],⟨areaIndex (2,3,5),true,(43911/62500)⟩⟩, .regular ⟨.polynomial 32,[12, 330, 314],⟨areaIndex (0,1,3),true,(346237/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 328, 313],⟨areaIndex (0,1,4),true,(334929/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 329, 304],⟨areaIndex (0,2,4),true,(16561/50000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 326, 288],⟨areaIndex (0,5,9),true,(316913/1000000)⟩⟩, .regular ⟨.polynomial 37,[310, 307, 11],⟨areaIndex (2,3,4),true,(156127/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(156127/500000)⟩, ⟨areaIndex (0,5,9),true,(316913/1000000)⟩, ⟨areaIndex (0,2,4),true,(16561/50000)⟩,
   ⟨areaIndex (0,1,4),true,(334929/1000000)⟩, ⟨areaIndex (0,1,3),true,(346237/1000000)⟩, ⟨areaIndex (2,3,5),true,(43911/62500)⟩,
   ⟨areaIndex (1,3,5),true,(90427/125000)⟩, ⟨areaIndex (1,4,9),true,(84309/250000)⟩, ⟨areaIndex (1,2,8),true,(47729/500000)⟩,
   ⟨areaIndex (0,2,8),true,(7261/50000)⟩, ⟨areaIndex (0,1,8),true,(148929/1000000)⟩, ⟨areaIndex (2,5,8),true,(6541/50000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 38,[307, 11, 294],⟨areaIndex (2,4,5),true,(15841/50000)⟩⟩, .regular ⟨.polynomial 3,[344, 332, 4, 28, 287],⟨areaIndex (0,1,9),true,(61059/500000)⟩⟩,
   .regular ⟨.polynomial 40,[345, 8, 342, 328, 251],⟨areaIndex (1,2,5),true,(105307/1000000)⟩⟩, .regular ⟨.polynomial 5,[335, 10, 334, 320, 34],⟨areaIndex (4,8,9),true,(36141/250000)⟩⟩,
   .regular ⟨.polynomial 41,[344, 9, 340, 1, 284],⟨areaIndex (0,2,5),true,(4783/50000)⟩⟩, .regular ⟨.polynomial 7,[11, 296, 21, 302, 40],⟨areaIndex (1,5,8),true,(34781/250000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 297, 53, 303, 41],⟨areaIndex (2,5,8),true,(3271/25000)⟩⟩, .regular ⟨.polynomial 13,[338, 296, 335, 3, 31],⟨areaIndex (4,7,9),true,(126539/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 327, 303, 334, 316, 14, 38],⟨areaIndex (2,5,7),true,(184353/1000000)⟩⟩, .regular ⟨.polynomial 52,[299, 11, 337, 8, 10, 317, 38],⟨areaIndex (0,5,7),true,(131271/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[299, 12, 49, 318, 338, 317, 39],⟨areaIndex (0,7,8),true,(12003/125000)⟩⟩, .regular ⟨.polynomial 46,[43, 318, 302, 11, 308, 319, 39],⟨areaIndex (3,7,8),true,(24577/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24577/250000)⟩, ⟨areaIndex (0,7,8),true,(12003/125000)⟩, ⟨areaIndex (0,5,7),true,(131271/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(184353/1000000)⟩, ⟨areaIndex (4,7,9),true,(126539/1000000)⟩, ⟨areaIndex (2,5,8),true,(3271/25000)⟩,
   ⟨areaIndex (1,5,8),true,(34781/250000)⟩, ⟨areaIndex (0,2,5),true,(4783/50000)⟩, ⟨areaIndex (4,8,9),true,(36141/250000)⟩,
   ⟨areaIndex (1,2,5),true,(105307/1000000)⟩, ⟨areaIndex (0,1,9),true,(61059/500000)⟩, ⟨areaIndex (2,4,5),true,(15841/50000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[16, 320, 349, 33, 15, 323, 42],⟨areaIndex (0,2,7),true,(134719/1000000)⟩⟩, .regular ⟨.polynomial 55,[356, 5, 334, 54, 11, 321, 32],⟨areaIndex (0,2,9),true,(4039/31250)⟩⟩,
   .regular ⟨.polynomial 42,[340, 309, 20, 322, 11, 26, 258],⟨areaIndex (1,4,7),true,(58721/500000)⟩⟩, .regular ⟨.polynomial 54,[347, 4, 308],⟨areaIndex (0,4,7),true,(35253/125000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 344, 306],⟨areaIndex (0,5,9),true,(317271/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 345, 306],⟨areaIndex (0,8,9),true,(35253/125000)⟩⟩,
   .regular ⟨.polynomial 20,[337, 3, 30],⟨areaIndex (1,3,4),true,(42087/125000)⟩⟩, .regular ⟨.polynomial 47,[338, 34, 7],⟨areaIndex (1,3,8),true,(157437/500000)⟩⟩,
   .regular ⟨.polynomial 21,[337, 14, 314],⟨areaIndex (1,4,5),true,(81281/250000)⟩⟩, .regular ⟨.polynomial 43,[265, 332, 12],⟨areaIndex (3,5,7),false,(629647/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[329, 15, 316],⟨areaIndex (2,4,5),true,(7921/25000)⟩⟩, .regular ⟨.polynomial 24,[331, 43, 15],⟨areaIndex (2,4,9),true,(348159/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(348159/1000000)⟩, ⟨areaIndex (2,4,5),true,(7921/25000)⟩, ⟨areaIndex (3,5,7),false,(629647/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(81281/250000)⟩, ⟨areaIndex (1,3,8),true,(157437/500000)⟩, ⟨areaIndex (1,3,4),true,(42087/125000)⟩,
   ⟨areaIndex (0,8,9),true,(35253/125000)⟩, ⟨areaIndex (0,5,9),true,(317271/1000000)⟩, ⟨areaIndex (0,4,7),true,(35253/125000)⟩,
   ⟨areaIndex (1,4,7),true,(58721/500000)⟩, ⟨areaIndex (0,2,9),true,(4039/31250)⟩, ⟨areaIndex (0,2,7),true,(134719/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 48,[321, 12, 315],⟨areaIndex (3,5,7),true,(71077/250000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (0,1,4),false,(82913/125000)⟩⟩,
   .regular ⟨.polynomial 26,[29],⟨areaIndex (1,3,4),false,(665071/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(17079/25000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(651841/1000000)⟩⟩, .regular ⟨.polynomial 28,[34],⟨areaIndex (3,4,5),false,(18589/62500)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(17079/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 348, 363, 41, 29, 314],⟨areaIndex (0,8,9),false,(616213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 349, 364, 42, 363, 39],⟨areaIndex (4,8,9),true,(72293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[316, 0, 15, 365, 318, 5],⟨areaIndex (2,8,9),false,(153209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[316, 324, 362, 24, 377, 31, 355],⟨areaIndex (1,2,7),true,(943/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 47, 20, 354, 356, 345, 11],⟨areaIndex (2,7,9),true,(3217/25000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(3217/25000)⟩, ⟨areaIndex (1,2,7),true,(943/10000)⟩, ⟨areaIndex (2,8,9),false,(153209/250000)⟩,
   ⟨areaIndex (4,8,9),true,(72293/500000)⟩, ⟨areaIndex (0,8,9),false,(616213/1000000)⟩, ⟨areaIndex (2,3,4),false,(17079/25000)⟩,
   ⟨areaIndex (3,4,5),false,(18589/62500)⟩, ⟨areaIndex (2,4,5),false,(651841/1000000)⟩, ⟨areaIndex (2,4,9),false,(17079/25000)⟩,
   ⟨areaIndex (1,3,4),false,(665071/1000000)⟩, ⟨areaIndex (0,1,4),false,(82913/125000)⟩, ⟨areaIndex (3,5,7),true,(71077/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[316, 11, 52, 355, 9, 15],⟨areaIndex (1,4,7),false,(381107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[316, 331, 31, 354, 2, 345, 28],⟨areaIndex (2,7,8),true,(51387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 50, 346, 349, 381, 42, 41],⟨areaIndex (0,1,7),true,(160407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 51, 347, 350, 36, 45, 18],⟨areaIndex (1,5,7),true,(351/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 52, 348, 351, 48, 20, 357],⟨areaIndex (1,7,8),true,(61829/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[285, 16, 32, 352, 12, 11],⟨areaIndex (4,5,7),false,(512967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 331, 6, 4, 42, 342, 341],⟨areaIndex (3,4,7),true,(1973/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 334, 31, 340, 48, 34],⟨areaIndex (2,5,8),true,(131001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 335, 337, 338, 47, 384, 5],⟨areaIndex (0,1,8),true,(74541/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 336, 338, 339, 47, 40, 32],⟨areaIndex (0,2,8),true,(145447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 337, 339, 340, 371, 43, 11],⟨areaIndex (1,2,8),true,(47733/500000)⟩⟩, .support 49 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [378, 21] ⟨areaIndex (1,4,9),true,(337289/1000000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(337289/1000000)⟩, ⟨areaIndex (1,2,8),true,(47733/500000)⟩, ⟨areaIndex (0,2,8),true,(145447/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(74541/500000)⟩, ⟨areaIndex (2,5,8),true,(131001/1000000)⟩, ⟨areaIndex (3,4,7),true,(1973/15625)⟩,
   ⟨areaIndex (4,5,7),false,(512967/1000000)⟩, ⟨areaIndex (1,7,8),true,(61829/500000)⟩, ⟨areaIndex (1,5,7),true,(351/1600)⟩,
   ⟨areaIndex (0,1,7),true,(160407/1000000)⟩, ⟨areaIndex (2,7,8),true,(51387/500000)⟩, ⟨areaIndex (1,4,7),false,(381107/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[7, 339],⟨areaIndex (1,3,5),true,(180877/250000)⟩⟩, .regular ⟨.polynomial 31,[11, 340],⟨areaIndex (2,3,5),true,(21957/31250)⟩⟩,
   .regular ⟨.polynomial 32,[11, 385, 369],⟨areaIndex (0,1,3),true,(346407/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 383, 368],⟨areaIndex (0,1,4),true,(167541/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 384, 359],⟨areaIndex (0,2,4),true,(331447/1000000)⟩⟩, .regular ⟨.polynomial 37,[364, 361, 10],⟨areaIndex (2,3,4),true,(19517/62500)⟩⟩,
   .regular ⟨.polynomial 38,[361, 10, 348],⟨areaIndex (2,4,5),true,(317001/1000000)⟩⟩, .regular ⟨.polynomial 3,[398, 386, 3, 41, 341],⟨areaIndex (0,1,9),true,(61169/500000)⟩⟩,
   .regular ⟨.polynomial 40,[399, 7, 396, 382, 305],⟨areaIndex (1,2,5),true,(105319/1000000)⟩⟩, .regular ⟨.polynomial 5,[389, 9, 388, 374, 31],⟨areaIndex (4,8,9),true,(72297/500000)⟩⟩,
   .regular ⟨.polynomial 41,[398, 8, 394, 1, 338],⟨areaIndex (0,2,5),true,(23917/250000)⟩⟩, .regular ⟨.polynomial 7,[10, 350, 19, 356, 37],⟨areaIndex (1,5,8),true,(27853/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(27853/200000)⟩, ⟨areaIndex (0,2,5),true,(23917/250000)⟩, ⟨areaIndex (4,8,9),true,(72297/500000)⟩,
   ⟨areaIndex (1,2,5),true,(105319/1000000)⟩, ⟨areaIndex (0,1,9),true,(61169/500000)⟩, ⟨areaIndex (2,4,5),true,(317001/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(19517/62500)⟩, ⟨areaIndex (0,2,4),true,(331447/1000000)⟩, ⟨areaIndex (0,1,4),true,(167541/500000)⟩,
   ⟨areaIndex (0,1,3),true,(346407/1000000)⟩, ⟨areaIndex (2,3,5),true,(21957/31250)⟩, ⟨areaIndex (1,3,5),true,(180877/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[10, 351, 51, 357, 38],⟨areaIndex (2,5,8),true,(2047/15625)⟩⟩, .regular ⟨.polynomial 13,[392, 350, 389, 3, 29],⟨areaIndex (4,7,9),true,(63281/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 381, 357, 388, 370, 13, 35],⟨areaIndex (2,5,7),true,(184513/1000000)⟩⟩, .regular ⟨.polynomial 52,[353, 10, 391, 8, 46, 371, 35],⟨areaIndex (0,5,7),true,(26293/200000)⟩⟩,
   .regular ⟨.polynomial 50,[353, 11, 46, 372, 392, 371, 36],⟨areaIndex (0,7,8),true,(96173/1000000)⟩⟩, .regular ⟨.polynomial 46,[40, 372, 356, 11, 362, 373, 36],⟨areaIndex (3,7,8),true,(6149/62500)⟩⟩,
   .regular ⟨.polynomial 53,[15, 374, 403, 31, 14, 377, 39],⟨areaIndex (0,2,7),true,(26971/200000)⟩⟩, .regular ⟨.polynomial 55,[410, 5, 388, 51, 11, 375, 30],⟨areaIndex (0,2,9),true,(129559/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[394, 363, 19, 376, 11, 25, 312],⟨areaIndex (1,4,7),true,(23491/200000)⟩⟩, .regular ⟨.polynomial 19,[5, 397, 359],⟨areaIndex (0,5,9),true,(63493/200000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 398, 359],⟨areaIndex (0,8,9),true,(282173/1000000)⟩⟩, .regular ⟨.polynomial 20,[390, 2, 28],⟨areaIndex (1,3,4),true,(336727/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(336727/1000000)⟩, ⟨areaIndex (0,8,9),true,(282173/1000000)⟩, ⟨areaIndex (0,5,9),true,(63493/200000)⟩,
   ⟨areaIndex (1,4,7),true,(23491/200000)⟩, ⟨areaIndex (0,2,9),true,(129559/1000000)⟩, ⟨areaIndex (0,2,7),true,(26971/200000)⟩,
   ⟨areaIndex (3,7,8),true,(6149/62500)⟩, ⟨areaIndex (0,7,8),true,(96173/1000000)⟩, ⟨areaIndex (0,5,7),true,(26293/200000)⟩,
   ⟨areaIndex (2,5,7),true,(184513/1000000)⟩, ⟨areaIndex (4,7,9),true,(63281/500000)⟩, ⟨areaIndex (2,5,8),true,(2047/15625)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 47,[391, 31, 6],⟨areaIndex (1,3,8),true,(157521/500000)⟩⟩, .regular ⟨.polynomial 21,[390, 13, 367],⟨areaIndex (1,4,5),true,(65053/200000)⟩⟩,
   .regular ⟨.polynomial 43,[318, 385, 11],⟨areaIndex (3,5,7),false,(629487/1000000)⟩⟩, .regular ⟨.polynomial 23,[382, 14, 369],⟨areaIndex (2,4,5),true,(19813/62500)⟩⟩,
   .regular ⟨.polynomial 24,[384, 40, 14],⟨areaIndex (2,4,9),true,(174121/500000)⟩⟩, .regular ⟨.polynomial 48,[374, 11, 368],⟨areaIndex (3,5,7),true,(8887/31250)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (0,1,4),false,(663273/1000000)⟩⟩, .regular ⟨.polynomial 26,[27],⟨areaIndex (1,3,4),false,(332459/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,9),false,(42687/62500)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(325879/500000)⟩⟩,
   .regular ⟨.polynomial 28,[32],⟨areaIndex (3,4,5),false,(9293/31250)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(42687/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(42687/62500)⟩, ⟨areaIndex (3,4,5),false,(9293/31250)⟩, ⟨areaIndex (2,4,5),false,(325879/500000)⟩,
   ⟨areaIndex (2,4,9),false,(42687/62500)⟩, ⟨areaIndex (1,3,4),false,(332459/500000)⟩, ⟨areaIndex (0,1,4),false,(663273/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(8887/31250)⟩, ⟨areaIndex (2,4,9),true,(174121/500000)⟩, ⟨areaIndex (2,4,5),true,(19813/62500)⟩,
   ⟨areaIndex (3,5,7),false,(629487/1000000)⟩, ⟨areaIndex (1,4,5),true,(65053/200000)⟩, ⟨areaIndex (1,3,8),true,(157521/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 401, 416, 39, 28, 367],⟨areaIndex (0,8,9),false,(616169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 402, 417, 40, 416, 37],⟨areaIndex (4,8,9),true,(723/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[369, 0, 15, 418, 371, 5],⟨areaIndex (2,8,9),false,(612781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[369, 377, 415, 23, 430, 30, 408],⟨areaIndex (1,2,7),true,(94301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 377, 416, 23, 419, 2],⟨areaIndex (4,7,9),true,(31643/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 46, 20, 408, 410, 399, 12],⟨areaIndex (2,7,9),true,(128699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[369, 384, 30, 407, 2, 398, 27],⟨areaIndex (2,7,8),true,(102791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 48, 399, 402, 434, 40, 39],⟨areaIndex (0,1,7),true,(40117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 49, 400, 403, 35, 43, 18],⟨areaIndex (1,5,7),true,(54861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 50, 401, 404, 46, 20, 410],⟨areaIndex (1,7,8),true,(12369/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[338, 16, 31, 405, 12, 11],⟨areaIndex (4,5,7),false,(512837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 384, 5, 4, 41, 395, 394],⟨areaIndex (3,4,7),true,(63139/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(63139/500000)⟩, ⟨areaIndex (4,5,7),false,(512837/1000000)⟩, ⟨areaIndex (1,7,8),true,(12369/100000)⟩,
   ⟨areaIndex (1,5,7),true,(54861/250000)⟩, ⟨areaIndex (0,1,7),true,(40117/250000)⟩, ⟨areaIndex (2,7,8),true,(102791/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(128699/1000000)⟩, ⟨areaIndex (4,7,9),true,(31643/250000)⟩, ⟨areaIndex (1,2,7),true,(94301/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(612781/1000000)⟩, ⟨areaIndex (4,8,9),true,(723/5000)⟩, ⟨areaIndex (0,8,9),false,(616169/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 387, 30, 393, 46, 33],⟨areaIndex (2,5,8),true,(26213/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 388, 390, 391, 45, 437, 5],⟨areaIndex (0,1,8),true,(29827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 389, 391, 392, 45, 39, 31],⟨areaIndex (0,2,8),true,(145531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 390, 392, 393, 424, 42, 11],⟨areaIndex (1,2,8),true,(95469/1000000)⟩⟩,
   .support 49 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [431, 21] ⟨areaIndex (1,4,9),true,(168653/500000)⟩, .regular ⟨.polynomial 30,[7, 392],⟨areaIndex (1,3,5),true,(36177/50000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 393],⟨areaIndex (2,3,5),true,(702641/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 438, 422],⟨areaIndex (0,1,3),true,(86617/250000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 436, 421],⟨areaIndex (0,1,4),true,(67027/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 437, 412],⟨areaIndex (0,2,4),true,(331531/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[417, 414, 10],⟨areaIndex (2,3,4),true,(156139/500000)⟩⟩, .regular ⟨.polynomial 38,[414, 10, 401],⟨areaIndex (2,4,5),true,(63413/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(63413/200000)⟩, ⟨areaIndex (2,3,4),true,(156139/500000)⟩, ⟨areaIndex (0,2,4),true,(331531/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(67027/200000)⟩, ⟨areaIndex (0,1,3),true,(86617/250000)⟩, ⟨areaIndex (2,3,5),true,(702641/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(36177/50000)⟩, ⟨areaIndex (1,4,9),true,(168653/500000)⟩, ⟨areaIndex (1,2,8),true,(95469/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(145531/1000000)⟩, ⟨areaIndex (0,1,8),true,(29827/200000)⟩, ⟨areaIndex (2,5,8),true,(26213/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 56,[416, 18, 19],⟨areaIndex (2,4,9),true,(348271/1000000)⟩⟩, .regular ⟨.polynomial 3,[452, 440, 4, 41, 395],⟨areaIndex (0,1,9),true,(3827/31250)⟩⟩,
   .regular ⟨.polynomial 40,[453, 8, 450, 436, 359],⟨areaIndex (1,2,5),true,(105323/1000000)⟩⟩, .regular ⟨.polynomial 41,[451, 8, 447, 0, 391],⟨areaIndex (0,2,5),true,(95671/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 403, 19, 409, 37],⟨areaIndex (1,5,8),true,(27863/200000)⟩⟩, .regular ⟨.polynomial 8,[10, 404, 50, 410, 38],⟨areaIndex (2,5,8),true,(131067/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 433, 409, 440, 422, 12, 34],⟨areaIndex (2,5,7),true,(184569/1000000)⟩⟩, .regular ⟨.polynomial 52,[405, 9, 443, 7, 45, 423, 34],⟨areaIndex (0,5,7),true,(16443/125000)⟩⟩,
   .regular ⟨.polynomial 50,[405, 10, 45, 424, 444, 423, 35],⟨areaIndex (0,7,8),true,(24057/250000)⟩⟩, .regular ⟨.polynomial 46,[39, 424, 408, 10, 414, 425, 35],⟨areaIndex (3,7,8),true,(12301/125000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 426, 455, 30, 13, 429, 38],⟨areaIndex (0,2,7),true,(67451/500000)⟩⟩, .regular ⟨.polynomial 42,[445, 414, 17, 427, 8, 23, 363],⟨areaIndex (1,4,7),true,(117459/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(117459/1000000)⟩, ⟨areaIndex (0,2,7),true,(67451/500000)⟩, ⟨areaIndex (3,7,8),true,(12301/125000)⟩,
   ⟨areaIndex (0,7,8),true,(24057/250000)⟩, ⟨areaIndex (0,5,7),true,(16443/125000)⟩, ⟨areaIndex (2,5,7),true,(184569/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(131067/1000000)⟩, ⟨areaIndex (1,5,8),true,(27863/200000)⟩, ⟨areaIndex (0,2,5),true,(95671/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(105323/1000000)⟩, ⟨areaIndex (0,1,9),true,(3827/31250)⟩, ⟨areaIndex (2,4,9),true,(348271/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 19,[4, 448, 410],⟨areaIndex (0,5,9),true,(39693/125000)⟩⟩, .regular ⟨.polynomial 51,[4, 449, 410],⟨areaIndex (0,8,9),true,(70557/250000)⟩⟩,
   .regular ⟨.polynomial 20,[441, 2, 26],⟨areaIndex (1,3,4),true,(336737/1000000)⟩⟩, .regular ⟨.polynomial 47,[442, 29, 5],⟨areaIndex (1,3,8),true,(157549/500000)⟩⟩,
   .regular ⟨.polynomial 43,[368, 435, 9],⟨areaIndex (3,5,7),false,(629431/1000000)⟩⟩, .regular ⟨.polynomial 23,[432, 11, 419],⟨areaIndex (2,4,5),true,(317067/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[423, 8, 417],⟨areaIndex (3,5,7),true,(35551/125000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (0,1,4),false,(663263/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[23],⟨areaIndex (1,3,4),false,(132973/200000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,9),false,(682933/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[21],⟨areaIndex (2,4,5),false,(651729/1000000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (3,4,5),false,(297359/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(297359/1000000)⟩, ⟨areaIndex (2,4,5),false,(651729/1000000)⟩, ⟨areaIndex (2,4,9),false,(682933/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(132973/200000)⟩, ⟨areaIndex (0,1,4),false,(663263/1000000)⟩, ⟨areaIndex (3,5,7),true,(35551/125000)⟩,
   ⟨areaIndex (2,4,5),true,(317067/1000000)⟩, ⟨areaIndex (3,5,7),false,(629431/1000000)⟩, ⟨areaIndex (1,3,8),true,(157549/500000)⟩,
   ⟨areaIndex (1,3,4),true,(336737/1000000)⟩, ⟨areaIndex (0,8,9),true,(70557/250000)⟩, ⟨areaIndex (0,5,9),true,(39693/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(682933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 450, 465, 35, 23, 416],⟨areaIndex (0,8,9),false,(154037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[6, 451, 466, 36, 465, 33],⟨areaIndex (4,8,9),true,(28921/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[418, 0, 13, 467, 420, 5],⟨areaIndex (2,8,9),false,(306381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[418, 426, 464, 20, 479, 25, 457],⟨areaIndex (1,2,7),true,(47151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 426, 465, 20, 468, 2],⟨areaIndex (4,7,9),true,(126577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 42, 18, 457, 459, 448, 29],⟨areaIndex (2,7,9),true,(64353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[418, 433, 26, 456, 2, 447, 24],⟨areaIndex (2,7,8),true,(102797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 44, 448, 451, 483, 36, 35],⟨areaIndex (0,1,7),true,(160489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 45, 449, 452, 41, 17, 458],⟨areaIndex (1,7,8),true,(123701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[386, 15, 27, 453, 11, 10],⟨areaIndex (4,5,7),false,(64099/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 432, 4, 3, 36, 443, 442],⟨areaIndex (3,4,7),true,(3157/25000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(3157/25000)⟩, ⟨areaIndex (4,5,7),false,(64099/125000)⟩, ⟨areaIndex (1,7,8),true,(123701/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(160489/1000000)⟩, ⟨areaIndex (2,7,8),true,(102797/1000000)⟩, ⟨areaIndex (2,7,9),true,(64353/500000)⟩,
   ⟨areaIndex (4,7,9),true,(126577/1000000)⟩, ⟨areaIndex (1,2,7),true,(47151/500000)⟩, ⟨areaIndex (2,8,9),false,(306381/500000)⟩,
   ⟨areaIndex (4,8,9),true,(28921/200000)⟩, ⟨areaIndex (0,8,9),false,(154037/250000)⟩, ⟨areaIndex (2,3,4),false,(682933/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[19, 435, 26, 441, 41, 29],⟨areaIndex (2,5,8),true,(131087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 436, 438, 439, 40, 485, 4],⟨areaIndex (0,1,8),true,(149153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 437, 439, 440, 40, 34, 27],⟨areaIndex (0,2,8),true,(145561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 438, 440, 441, 472, 36, 10],⟨areaIndex (1,2,8),true,(95471/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 439],⟨areaIndex (1,3,5),true,(723551/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 440],⟨areaIndex (2,3,5),true,(702647/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 485, 469],⟨areaIndex (0,1,3),true,(346489/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 483, 468],⟨areaIndex (0,1,4),true,(335153/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 484, 459],⟨areaIndex (0,2,4),true,(331561/1000000)⟩⟩, .regular ⟨.polynomial 37,[464, 461, 9],⟨areaIndex (2,3,4),true,(7807/25000)⟩⟩,
   .regular ⟨.polynomial 38,[461, 9, 448],⟨areaIndex (2,4,5),true,(317087/1000000)⟩⟩, .regular ⟨.polynomial 56,[463, 16, 17],⟨areaIndex (2,4,9),true,(348283/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(348283/1000000)⟩, ⟨areaIndex (2,4,5),true,(317087/1000000)⟩, ⟨areaIndex (2,3,4),true,(7807/25000)⟩,
   ⟨areaIndex (0,2,4),true,(331561/1000000)⟩, ⟨areaIndex (0,1,4),true,(335153/1000000)⟩, ⟨areaIndex (0,1,3),true,(346489/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702647/1000000)⟩, ⟨areaIndex (1,3,5),true,(723551/1000000)⟩, ⟨areaIndex (1,2,8),true,(95471/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(145561/1000000)⟩, ⟨areaIndex (0,1,8),true,(149153/1000000)⟩, ⟨areaIndex (2,5,8),true,(131087/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 8,[6, 447, 41, 453, 31],⟨areaIndex (2,5,8),true,(8193/62500)⟩⟩, .regular ⟨.polynomial 14,[2, 476, 452, 483, 465, 8, 28],⟨areaIndex (2,5,7),true,(46147/250000)⟩⟩,
   .regular ⟨.polynomial 52,[448, 5, 486, 3, 37, 466, 28],⟨areaIndex (0,5,7),true,(131573/1000000)⟩⟩, .regular ⟨.polynomial 50,[448, 6, 37, 467, 487, 466, 29],⟨areaIndex (0,7,8),true,(12031/125000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 467, 451, 6, 457, 468, 29],⟨areaIndex (3,7,8),true,(6151/62500)⟩⟩, .regular ⟨.polynomial 53,[10, 469, 498, 24, 9, 472, 32],⟨areaIndex (0,2,7),true,(134919/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 490, 452],⟨areaIndex (0,5,9),true,(317573/1000000)⟩⟩, .regular ⟨.polynomial 51,[3, 491, 452],⟨areaIndex (0,8,9),true,(35281/125000)⟩⟩,
   .regular ⟨.polynomial 47,[483, 22, 3],⟨areaIndex (1,3,8),true,(315117/1000000)⟩⟩, .regular ⟨.polynomial 43,[409, 476, 7],⟨areaIndex (3,5,7),false,(157353/250000)⟩⟩,
   .regular ⟨.polynomial 23,[473, 9, 460],⟨areaIndex (2,4,5),true,(9909/31250)⟩⟩, .regular ⟨.polynomial 48,[464, 6, 458],⟨areaIndex (3,5,7),true,(4444/15625)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(4444/15625)⟩, ⟨areaIndex (2,4,5),true,(9909/31250)⟩, ⟨areaIndex (3,5,7),false,(157353/250000)⟩,
   ⟨areaIndex (1,3,8),true,(315117/1000000)⟩, ⟨areaIndex (0,8,9),true,(35281/125000)⟩, ⟨areaIndex (0,5,9),true,(317573/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(134919/1000000)⟩, ⟨areaIndex (3,7,8),true,(6151/62500)⟩, ⟨areaIndex (0,7,8),true,(12031/125000)⟩,
   ⟨areaIndex (0,5,7),true,(131573/1000000)⟩, ⟨areaIndex (2,5,7),true,(46147/250000)⟩, ⟨areaIndex (2,5,8),true,(8193/62500)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,9),false,(21341/31250)⟩⟩, .regular ⟨.polynomial 27,[13],⟨areaIndex (2,4,5),false,(651717/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20],⟨areaIndex (3,4,5),false,(297353/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,3,4),false,(21341/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[0, 28, 480, 483, 24, 7, 489],⟨areaIndex (1,7,8),true,(24741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[417, 5, 15, 484, 3, 2],⟨areaIndex (4,5,7),false,(20511/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 465, 13, 471, 24, 16],⟨areaIndex (2,5,8),true,(26219/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 466, 468, 469, 22, 63, 13],⟨areaIndex (0,2,8),true,(145571/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 467],⟨areaIndex (1,3,5),true,(144711/200000)⟩⟩, .regular ⟨.polynomial 34,[1, 509, 484],⟨areaIndex (0,2,4),true,(331571/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[485, 3, 472],⟨areaIndex (2,4,5),true,(63419/200000)⟩⟩, .regular ⟨.polynomial 52,[469, 1, 507, 0, 16, 487, 10],⟨areaIndex (0,5,7),true,(131583/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(131583/1000000)⟩, ⟨areaIndex (2,4,5),true,(63419/200000)⟩, ⟨areaIndex (0,2,4),true,(331571/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(144711/200000)⟩, ⟨areaIndex (0,2,8),true,(145571/1000000)⟩, ⟨areaIndex (2,5,8),true,(26219/200000)⟩,
   ⟨areaIndex (4,5,7),false,(20511/40000)⟩, ⟨areaIndex (1,7,8),true,(24741/200000)⟩, ⟨areaIndex (2,3,4),false,(21341/31250)⟩,
   ⟨areaIndex (3,4,5),false,(297353/1000000)⟩, ⟨areaIndex (2,4,5),false,(651717/1000000)⟩, ⟨areaIndex (2,4,9),false,(21341/31250)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 50,[469, 2, 16, 488, 508, 487, 11],⟨areaIndex (0,7,8),true,(19251/200000)⟩⟩, .regular ⟨.polynomial 19,[1, 509, 471],⟨areaIndex (0,5,9),true,(317583/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 510, 471],⟨areaIndex (0,8,9),true,(56451/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(56451/200000)⟩, ⟨areaIndex (0,5,9),true,(317583/1000000)⟩, ⟨areaIndex (0,7,8),true,(19251/200000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(317583/1000000)⟩, ⟨areaIndex (0,8,9),true,(56451/200000)⟩, ⟨areaIndex (1,2,7),true,(47151/500000)⟩,
   ⟨areaIndex (1,3,5),true,(144711/200000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmppStage0
