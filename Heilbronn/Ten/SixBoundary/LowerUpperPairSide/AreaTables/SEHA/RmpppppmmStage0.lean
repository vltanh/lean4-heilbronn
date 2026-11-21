module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((140453/1000000),(484059/1000000)), ((223661/1000000),(589857/1000000)), ((729121/1000000),(439219/500000)), ((162257/250000),(907/1000)), ((729121/1000000),(439219/500000)), ((328197/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((233427/500000),(86873/125000)), ((485687/1000000),(137159/200000)), ((35279/200000),(457831/1000000)), ((209411/500000),(787213/1000000)), ((437027/500000),(1)), ((141963/1000000),(14351/31250))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(48365289263/125000000000)⟩, ⟨areaIndex (4,5,9),false,(397750869389/500000000000)⟩, ⟨areaIndex (3,5,9),false,(388374989/500000000)⟩,
   ⟨areaIndex (2,5,9),false,(18928584221/31250000000)⟩, ⟨areaIndex (2,5,7),false,(241005141667/500000000000)⟩, ⟨areaIndex (2,4,5),false,(439219/500000)⟩,
   ⟨areaIndex (2,3,5),false,(932191747/1000000000)⟩, ⟨areaIndex (1,5,7),false,(124941719099/200000000000)⟩, ⟨areaIndex (1,4,5),false,(439219/500000)⟩,
   ⟨areaIndex (1,3,9),false,(593928059543/1000000000000)⟩, ⟨areaIndex (1,2,3),false,(593882739/1000000000)⟩, ⟨areaIndex (0,4,9),false,(85844602729/100000000000)⟩,
   ⟨areaIndex (0,4,5),false,(377529373793/500000000000)⟩, ⟨areaIndex (0,2,9),false,(465957112933/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(427793223079/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(729547230279/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(733533709437/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(729121/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(60781/500000)⟩, ⟨areaIndex (1,5,9),true,(270283074909/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(148400033/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(2176/15625)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(72206776921/500000000000)⟩, ⟨areaIndex (0,2,9),true,(61291789569/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(113585944687/500000000000)⟩, ⟨areaIndex (0,2,4),true,(729121/1000000)⟩, ⟨areaIndex (0,2,3),true,(20450628503/40000000000)⟩,
   ⟨areaIndex (0,1,7),true,(17848303317/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (48365289263/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (397750869389/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (388374989/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (18928584221/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (241005141667/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (439219/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (932191747/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (124941719099/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (439219/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (593928059543/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (593882739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (85844602729/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (377529373793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (465957112933/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (427793223079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (729547230279/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (733533709437/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (729121/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (60781/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (270283074909/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (148400033/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (2176/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (72206776921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (61291789569/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (113585944687/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (729121/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (20450628503/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (17848303317/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (5,7,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 3 5 7 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 4 1 5 7 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 0 4 2 5 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 0 4 5 7 8 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 7 3 4 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 4 0 3 5 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 4 2 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 4 3 5 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 8 0 2 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 9 0 1 4 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 5 9 0 3 4 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 5 9 1 3 4 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,5,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,5,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (3,7,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (5,7,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[(4,5,9),(3,5,9)]), ((-897/1000),[(4,5,9)]), ((897/1000),[(3,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 5) (b := 9) (c := 3) (d := 4) (sg := true) (ps := [7, 8]) (i := 2) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((858037/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((858037/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   clause46_holds S hbox hs,
   clause47_holds S hbox hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[54, 44, 36],⟨areaIndex (0,1,4),true,(164393/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 22, 19],⟨areaIndex (3,5,7),false,(1619/4000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 21, 19],⟨areaIndex (7,8,9),false,(200923/1000000)⟩⟩, .regular ⟨.polynomial 3,[55, 50, 54, 52, 17],⟨areaIndex (0,4,7),true,(117597/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 41, 59, 45, 19],⟨areaIndex (1,2,5),true,(106221/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 40, 43, 41, 13],⟨areaIndex (1,3,7),true,(60303/500000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 35, 58, 46, 19],⟨areaIndex (1,2,4),true,(82043/500000)⟩⟩, .regular ⟨.polynomial 7,[59, 38, 57, 40, 21],⟨areaIndex (2,4,9),true,(9667/100000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 39, 48, 40, 11],⟨areaIndex (1,2,3),true,(7679/62500)⟩⟩, .regular ⟨.polynomial 8,[4, 40, 49, 41, 19],⟨areaIndex (2,5,9),true,(125311/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[58, 4, 57, 48, 26],⟨areaIndex (3,5,7),true,(6693/50000)⟩⟩, .regular ⟨.polynomial 10,[64, 34, 59, 42, 17],⟨areaIndex (0,3,9),true,(204231/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(204231/500000)⟩, ⟨areaIndex (3,5,7),true,(6693/50000)⟩, ⟨areaIndex (2,5,9),true,(125311/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(7679/62500)⟩, ⟨areaIndex (2,4,9),true,(9667/100000)⟩, ⟨areaIndex (1,2,4),true,(82043/500000)⟩,
   ⟨areaIndex (1,3,7),true,(60303/500000)⟩, ⟨areaIndex (1,2,5),true,(106221/1000000)⟩, ⟨areaIndex (0,4,7),true,(117597/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(200923/1000000)⟩, ⟨areaIndex (3,5,7),false,(1619/4000)⟩, ⟨areaIndex (0,1,4),true,(164393/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[64, 48, 8, 5, 27],⟨areaIndex (2,4,7),true,(59697/500000)⟩⟩, .regular ⟨.polynomial 12,[58, 49, 9, 50, 28],⟨areaIndex (4,5,7),true,(18429/125000)⟩⟩,
   .regular ⟨.polynomial 13,[66, 34, 59, 6, 19],⟨areaIndex (0,4,9),true,(606737/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 35, 7, 1, 20],⟨areaIndex (4,7,9),true,(2211/20000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 34, 58, 50, 23],⟨areaIndex (0,5,9),true,(32449/200000)⟩⟩, .regular ⟨.polynomial 16,[59, 34, 0, 36, 17],⟨areaIndex (0,5,8),true,(13257/125000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 36, 52, 7, 20],⟨areaIndex (1,5,7),true,(59171/200000)⟩⟩, .regular ⟨.polynomial 18,[0, 36, 53, 38, 19],⟨areaIndex (1,5,8),true,(34019/250000)⟩⟩,
   .regular ⟨.polynomial 19,[52, 39, 47, 9, 24],⟨areaIndex (3,5,8),true,(9983/62500)⟩⟩, .regular ⟨.polynomial 20,[53, 38, 11, 0, 23],⟨areaIndex (2,5,8),true,(5443/50000)⟩⟩,
   .regular ⟨.polynomial 21,[52, 41, 0, 8, 26],⟨areaIndex (4,5,8),true,(86987/500000)⟩⟩, .regular ⟨.polynomial 22,[53, 40, 13, 0, 24],⟨areaIndex (2,5,8),true,(28161/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(28161/250000)⟩, ⟨areaIndex (4,5,8),true,(86987/500000)⟩, ⟨areaIndex (2,5,8),true,(5443/50000)⟩,
   ⟨areaIndex (3,5,8),true,(9983/62500)⟩, ⟨areaIndex (1,5,8),true,(34019/250000)⟩, ⟨areaIndex (1,5,7),true,(59171/200000)⟩,
   ⟨areaIndex (0,5,8),true,(13257/125000)⟩, ⟨areaIndex (0,5,9),true,(32449/200000)⟩, ⟨areaIndex (4,7,9),true,(2211/20000)⟩,
   ⟨areaIndex (0,4,9),true,(606737/1000000)⟩, ⟨areaIndex (4,5,7),true,(18429/125000)⟩, ⟨areaIndex (2,4,7),true,(59697/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[50, 42, 13, 44, 26],⟨areaIndex (4,5,7),true,(153003/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 42, 48, 44, 25],⟨areaIndex (3,5,8),true,(198983/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 43, 46, 45, 26],⟨areaIndex (4,5,8),true,(3181/15625)⟩⟩, .regular ⟨.polynomial 26,[12, 45, 10, 11, 28],⟨areaIndex (0,7,9),true,(235343/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[68, 51, 62, 59, 37],⟨areaIndex (2,5,9),true,(150991/1000000)⟩⟩, .regular ⟨.polynomial 28,[60, 49, 0, 53, 31],⟨areaIndex (2,4,9),true,(10117/100000)⟩⟩,
   .regular ⟨.polynomial 29,[49, 18, 47, 77, 48, 76, 27],⟨areaIndex (0,3,5),true,(361247/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 74, 50, 30, 11, 27, 43],⟨areaIndex (1,7,8),true,(98129/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[60, 75, 51, 84, 8, 28, 44],⟨areaIndex (2,7,8),true,(141713/1000000)⟩⟩, .regular ⟨.polynomial 32,[52, 18, 50, 29, 51, 76, 45],⟨areaIndex (7,8,9),true,(123579/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[53, 19, 51, 30, 52, 77, 31],⟨areaIndex (0,4,5),true,(464407/1000000)⟩⟩, .regular ⟨.polynomial 33,[61, 7, 55, 82, 59, 77, 37],⟨areaIndex (0,4,7),true,(72337/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(72337/500000)⟩, ⟨areaIndex (0,4,5),true,(464407/1000000)⟩, ⟨areaIndex (7,8,9),true,(123579/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(141713/1000000)⟩, ⟨areaIndex (1,7,8),true,(98129/1000000)⟩, ⟨areaIndex (0,3,5),true,(361247/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(10117/100000)⟩, ⟨areaIndex (2,5,9),true,(150991/1000000)⟩, ⟨areaIndex (0,7,9),true,(235343/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(3181/15625)⟩, ⟨areaIndex (3,5,8),true,(198983/1000000)⟩, ⟨areaIndex (4,5,7),true,(153003/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[5, 72, 78, 75, 83, 73, 51],⟨areaIndex (3,5,7),true,(191271/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 73, 79, 76, 84, 74, 35],⟨areaIndex (0,1,4),true,(344759/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[61, 31, 9, 77, 69, 75, 44],⟨areaIndex (1,4,9),true,(26929/125000)⟩⟩, .regular ⟨.polynomial 36,[2, 0, 57, 78, 62, 75, 47],⟨areaIndex (3,7,9),true,(83757/500000)⟩⟩,
   .regular ⟨.polynomial 37,[92, 57, 10, 22, 90, 13, 51],⟨areaIndex (2,5,8),true,(120559/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 59, 77, 24, 5, 75, 42],⟨areaIndex (0,1,7),true,(189037/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[91, 60, 67, 25, 89, 62, 44],⟨areaIndex (0,4,7),true,(154389/1000000)⟩⟩, .regular ⟨.polynomial 40,[82, 61, 68, 77, 79, 66, 44],⟨areaIndex (1,3,7),true,(82389/500000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 12, 63],⟨areaIndex (1,5,7),true,(65441/200000)⟩⟩, .regular ⟨.polynomial 42,[4, 12, 64],⟨areaIndex (2,5,7),true,(44409/125000)⟩⟩,
   .regular ⟨.polynomial 43,[68, 6, 12],⟨areaIndex (3,8,9),true,(384093/1000000)⟩⟩, .regular ⟨.polynomial 44,[66, 64, 13],⟨areaIndex (5,7,9),true,(309579/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(309579/1000000)⟩, ⟨areaIndex (3,8,9),true,(384093/1000000)⟩, ⟨areaIndex (2,5,7),true,(44409/125000)⟩,
   ⟨areaIndex (1,5,7),true,(65441/200000)⟩, ⟨areaIndex (1,3,7),true,(82389/500000)⟩, ⟨areaIndex (0,4,7),true,(154389/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(189037/1000000)⟩, ⟨areaIndex (2,5,8),true,(120559/1000000)⟩, ⟨areaIndex (3,7,9),true,(83757/500000)⟩,
   ⟨areaIndex (1,4,9),true,(26929/125000)⟩, ⟨areaIndex (0,1,4),true,(344759/1000000)⟩, ⟨areaIndex (3,5,7),true,(191271/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 45 ⟨areaIndex (4,5,9), areaIndex (3,5,9), areaIndex (3,4,5), (897/1000)⟩ [68, 50] ⟨areaIndex (3,4,5),true,(23259/250000)⟩, .regular ⟨.polynomial 46,[73],⟨areaIndex (4,5,9),false,(765037/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1],⟨areaIndex (3,5,9),false,(765001/1000000)⟩⟩, .regular ⟨.polynomial 48,[42],⟨areaIndex (1,2,5),true,(7679/62500)⟩⟩,
   .regular ⟨.polynomial 49,[17],⟨areaIndex (0,2,5),true,(464407/1000000)⟩⟩, .regular ⟨.polynomial 50,[4],⟨areaIndex (2,3,5),false,(226741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[70, 10, 101, 12, 1, 2, 0],⟨areaIndex (2,5,7),false,(23417/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[71, 11, 102, 13, 20, 92, 6],⟨areaIndex (4,5,7),true,(252651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[71, 92, 13, 14, 108, 49],⟨areaIndex (2,4,7),true,(12767/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[69, 30, 39, 100, 104, 82, 20],⟨areaIndex (3,7,8),true,(105103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,4,9, true⟩,[66, 2, 13, 94, 19, 78],⟨areaIndex (4,7,9),true,(67717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[64, 3, 13, 2, 90, 83, 82],⟨areaIndex (3,7,9),true,(180347/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(180347/1000000)⟩, ⟨areaIndex (4,7,9),true,(67717/500000)⟩, ⟨areaIndex (3,7,8),true,(105103/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(12767/100000)⟩, ⟨areaIndex (4,5,7),true,(252651/1000000)⟩, ⟨areaIndex (2,5,7),false,(23417/50000)⟩,
   ⟨areaIndex (2,3,5),false,(226741/250000)⟩, ⟨areaIndex (0,2,5),true,(464407/1000000)⟩, ⟨areaIndex (1,2,5),true,(7679/62500)⟩,
   ⟨areaIndex (3,5,9),false,(765001/1000000)⟩, ⟨areaIndex (4,5,9),false,(765037/1000000)⟩, ⟨areaIndex (3,4,5),true,(23259/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 79, 27, 19, 90, 4],⟨areaIndex (4,5,8),true,(209821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[10, 13, 1, 24, 10],⟨areaIndex (3,5,7),false,(11003/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[11, 79, 15, 36, 11],⟨areaIndex (3,8,9),false,(236509/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[0, 29, 3, 5, 14, 2, 83],⟨areaIndex (4,5,7),true,(135547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[14, 16, 5, 0, 14],⟨areaIndex (5,7,9),false,(358509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,7, false⟩,[0, 31, 82, 84, 3, 5],⟨areaIndex (3,7,8),false,(85579/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(85579/1000000)⟩, ⟨areaIndex (5,7,9),false,(358509/1000000)⟩, ⟨areaIndex (4,5,7),true,(135547/500000)⟩,
   ⟨areaIndex (3,8,9),false,(236509/500000)⟩, ⟨areaIndex (3,5,7),false,(11003/40000)⟩, ⟨areaIndex (4,5,8),true,(209821/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  exact false_of_endpoints (l := 8) (u := 0)
    (index := areaIndex (3,7,8)) (low := (105103/1000000))
    (high := (85579/1000000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppppmmStage0
