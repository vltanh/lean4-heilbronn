module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppppmpStage0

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
   Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(18928584221/31250000000)⟩, ⟨areaIndex (2,5,7),false,(241005141667/500000000000)⟩, ⟨areaIndex (2,4,9),false,(270879/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(439219/500000)⟩, ⟨areaIndex (2,3,5),false,(932191747/1000000000)⟩, ⟨areaIndex (1,4,5),false,(439219/500000)⟩,
   ⟨areaIndex (1,3,5),false,(979199527/1000000000)⟩, ⟨areaIndex (0,5,7),false,(74671426531/125000000000)⟩, ⟨areaIndex (0,4,5),false,(377529373793/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(465957112933/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(427793223079/500000000000)⟩, ⟨areaIndex (0,1,4),false,(729547230279/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(733533709437/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(12321415779/31250000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(729121/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(60781/500000)⟩, ⟨areaIndex (1,8,9),true,(34442690743/250000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(148400033/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(2176/15625)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(469062181881/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(72206776921/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(113585944687/500000000000)⟩, ⟨areaIndex (0,2,4),true,(729121/1000000)⟩, ⟨areaIndex (0,2,3),true,(20450628503/40000000000)⟩,
   ⟨areaIndex (0,1,9),true,(30775308643/250000000000)⟩, ⟨areaIndex (0,1,7),true,(17848303317/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (270879/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (439219/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (979199527/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (74671426531/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (12321415779/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,8,9) false true
      [((1),[10, 13]), ((-1),[1, 13]), ((-1),[11, 12]), ((1),[1, 11])] (34442690743/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (148400033/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (2176/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (469062181881/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (72206776921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (30775308643/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (1,5,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 2 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 7 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 0 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 8 2 4 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 3 1 4 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 0 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,5,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,5,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,4,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,5,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,8,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 5 0 1 4 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 0 4 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 7 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 5 9 1 4 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 9 0 2 4 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,5,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,5,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,3,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (4,5,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,3,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,5) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,4,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (4,8,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 4 2 3 5 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 5 0 3 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 5 1 4 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 5 9 2 4 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,5,8,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms70 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation71 : Relation := .fan (0,5,9) 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (1,3,8) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (2,3,8) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 3 8 2 4 5 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 4 7 2 3 8 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 5 9 0 1 4 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 5 9 1 3 4 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,1,5,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (1,3,7,8)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (1,3,5) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,4,5) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 0 3 1 2 4 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 3 8 1 2 5 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 4 7 0 1 2 3

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (1,4,5,8)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (2,3,5,8)

def clause95 : Clause := [(relation95.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hbox hs,
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 34, 14],⟨areaIndex (1,5,9),true,(32377/100000)⟩⟩, .regular ⟨.polynomial 1,[61, 51, 60, 56, 12],⟨areaIndex (0,2,5),true,(128511/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 53, 56, 55, 12],⟨areaIndex (0,4,7),true,(117597/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 43, 62, 47, 14],⟨areaIndex (1,2,5),true,(106221/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 32, 59, 46, 13],⟨areaIndex (1,2,4),true,(82043/500000)⟩⟩, .regular ⟨.polynomial 5,[60, 32, 3, 34, 8],⟨areaIndex (0,2,7),true,(12259/50000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 37, 48, 38, 6],⟨areaIndex (1,2,3),true,(7679/62500)⟩⟩, .regular ⟨.polynomial 7,[40, 32, 38, 37, 11],⟨areaIndex (2,4,9),true,(109123/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 47, 5, 3, 19],⟨areaIndex (2,4,7),true,(59697/500000)⟩⟩, .regular ⟨.polynomial 9,[39, 23, 35, 27, 9],⟨areaIndex (4,5,8),true,(34497/200000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 59, 26, 65, 36, 7, 18],⟨areaIndex (2,7,8),true,(138653/1000000)⟩⟩, .regular ⟨.polynomial 11,[37, 59, 25, 66, 36, 60, 19],⟨areaIndex (2,8,9),true,(181943/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(181943/1000000)⟩, ⟨areaIndex (2,7,8),true,(138653/1000000)⟩, ⟨areaIndex (4,5,8),true,(34497/200000)⟩,
   ⟨areaIndex (2,4,7),true,(59697/500000)⟩, ⟨areaIndex (2,4,9),true,(109123/1000000)⟩, ⟨areaIndex (1,2,3),true,(7679/62500)⟩,
   ⟨areaIndex (0,2,7),true,(12259/50000)⟩, ⟨areaIndex (1,2,4),true,(82043/500000)⟩, ⟨areaIndex (1,2,5),true,(106221/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(117597/1000000)⟩, ⟨areaIndex (0,2,5),true,(128511/1000000)⟩, ⟨areaIndex (1,5,9),true,(32377/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 59, 36, 6, 42, 63, 16],⟨areaIndex (0,4,7),true,(133583/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 52, 60, 54, 64, 53, 24],⟨areaIndex (3,5,7),true,(90393/500000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 57, 39, 52, 6, 50, 17],⟨areaIndex (1,8,9),true,(35477/250000)⟩⟩, .regular ⟨.polynomial 15,[55, 46, 33, 8, 14, 48, 19],⟨areaIndex (1,4,9),true,(6537/40000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 42, 38, 14, 65, 48, 19],⟨areaIndex (0,3,8),true,(3199/31250)⟩⟩, .regular ⟨.polynomial 17,[58, 44, 40, 13, 56, 49, 20],⟨areaIndex (1,3,7),true,(32963/250000)⟩⟩,
   .regular ⟨.polynomial 18,[51, 34, 42, 7, 48, 38, 22],⟨areaIndex (4,7,8),true,(987/10000)⟩⟩, .regular ⟨.polynomial 19,[77, 6, 58],⟨areaIndex (0,1,4),true,(369369/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 66, 10],⟨areaIndex (0,4,5),true,(71697/200000)⟩⟩, .regular ⟨.polynomial 21,[60, 56, 2],⟨areaIndex (1,4,8),true,(2847/10000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 7, 36],⟨areaIndex (1,5,9),true,(81977/250000)⟩⟩, .regular ⟨.polynomial 23,[14, 12, 4],⟨areaIndex (2,4,8),true,(356747/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(356747/1000000)⟩, ⟨areaIndex (1,5,9),true,(81977/250000)⟩, ⟨areaIndex (1,4,8),true,(2847/10000)⟩,
   ⟨areaIndex (0,4,5),true,(71697/200000)⟩, ⟨areaIndex (0,1,4),true,(369369/1000000)⟩, ⟨areaIndex (4,7,8),true,(987/10000)⟩,
   ⟨areaIndex (1,3,7),true,(32963/250000)⟩, ⟨areaIndex (0,3,8),true,(3199/31250)⟩, ⟨areaIndex (1,4,9),true,(6537/40000)⟩,
   ⟨areaIndex (1,8,9),true,(35477/250000)⟩, ⟨areaIndex (3,5,7),true,(90393/500000)⟩, ⟨areaIndex (0,4,7),true,(133583/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50, 13, 40],⟨areaIndex (2,5,7),true,(324653/1000000)⟩⟩, .regular ⟨.polynomial 25,[51, 13, 39],⟨areaIndex (2,5,9),true,(367943/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 45, 41],⟨areaIndex (3,5,9),true,(183393/500000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (4,5,9),false,(632057/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (0,2,5),true,(71697/200000)⟩⟩, .regular ⟨.polynomial 29,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[42, 12, 81, 88, 9, 70, 54],⟨areaIndex (4,5,7),true,(216917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[42, 70, 18, 89, 87, 24, 64],⟨areaIndex (2,3,7),true,(85739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[43, 71, 19, 90, 87, 27],⟨areaIndex (2,4,7),true,(12299/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[43, 1, 84, 27, 82, 9, 55],⟨areaIndex (4,7,8),true,(30417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[42, 24, 80, 83, 91, 18, 11],⟨areaIndex (1,8,9),true,(153293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[43, 25, 81, 84, 86, 58, 21],⟨areaIndex (3,7,8),true,(25953/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(25953/250000)⟩, ⟨areaIndex (1,8,9),true,(153293/1000000)⟩, ⟨areaIndex (4,7,8),true,(30417/250000)⟩,
   ⟨areaIndex (2,4,7),true,(12299/100000)⟩, ⟨areaIndex (2,3,7),true,(85739/500000)⟩, ⟨areaIndex (4,5,7),true,(216917/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(71697/200000)⟩, ⟨areaIndex (4,5,9),false,(632057/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(183393/500000)⟩, ⟨areaIndex (2,5,9),true,(367943/1000000)⟩, ⟨areaIndex (2,5,7),true,(324653/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[42, 22, 73, 18, 78, 67, 10],⟨areaIndex (2,7,9),true,(130021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[42, 6, 74, 76, 42],⟨areaIndex (1,5,7),false,(568521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[43, 7, 75, 77, 31, 71, 70],⟨areaIndex (2,3,7),true,(182487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[44, 29, 75, 17, 81, 31, 13],⟨areaIndex (2,8,9),true,(36763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 56, 75, 76, 81, 64, 63],⟨areaIndex (3,4,8),true,(51031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[44, 10, 16, 8, 101, 21, 100],⟨areaIndex (0,1,7),true,(9757/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[45, 11, 17, 9, 97, 13],⟨areaIndex (0,2,7),true,(319659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[46, 12, 18, 10, 74, 64, 16],⟨areaIndex (3,7,9),true,(32833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[45, 60, 33, 70, 15, 91],⟨areaIndex (0,5,8),true,(122997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[46, 61, 34, 71, 77, 31],⟨areaIndex (3,5,8),true,(84391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[47, 62, 35, 72, 76, 15],⟨areaIndex (4,5,8),true,(18253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[47, 61, 7, 73, 50, 39],⟨areaIndex (2,4,8),false,(591937/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(591937/1000000)⟩, ⟨areaIndex (4,5,8),true,(18253/100000)⟩, ⟨areaIndex (3,5,8),true,(84391/500000)⟩,
   ⟨areaIndex (0,5,8),true,(122997/1000000)⟩, ⟨areaIndex (3,7,9),true,(32833/250000)⟩, ⟨areaIndex (0,2,7),true,(319659/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(9757/50000)⟩, ⟨areaIndex (3,4,8),true,(51031/500000)⟩, ⟨areaIndex (2,8,9),true,(36763/200000)⟩,
   ⟨areaIndex (2,3,7),true,(182487/1000000)⟩, ⟨areaIndex (1,5,7),false,(568521/1000000)⟩, ⟨areaIndex (2,7,9),true,(130021/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[48, 62, 8, 74, 50, 20],⟨areaIndex (4,8,9),false,(479559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,8, true⟩,[0, 62, 66, 15, 27, 14],⟨areaIndex (1,7,8),true,(94103/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 66],⟨areaIndex (1,4,5),true,(360759/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 67],⟨areaIndex (2,3,5),true,(351831/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 39, 91],⟨areaIndex (0,1,4),true,(421723/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 104, 14],⟨areaIndex (0,2,3),true,(297573/500000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 9, 8],⟨areaIndex (0,3,5),true,(394147/1000000)⟩⟩, .regular ⟨.polynomial 35,[104, 10, 8],⟨areaIndex (0,4,5),true,(398527/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 101, 72],⟨areaIndex (0,5,7),true,(308997/1000000)⟩⟩, .regular ⟨.polynomial 37,[96, 7, 23],⟨areaIndex (1,4,8),true,(308771/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[84, 18, 72],⟨areaIndex (2,5,9),true,(73963/200000)⟩⟩, .regular ⟨.polynomial 39,[45, 15, 74],⟨areaIndex (3,5,9),true,(202559/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(202559/500000)⟩, ⟨areaIndex (2,5,9),true,(73963/200000)⟩, ⟨areaIndex (1,4,8),true,(308771/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(308997/1000000)⟩, ⟨areaIndex (0,4,5),true,(398527/1000000)⟩, ⟨areaIndex (0,3,5),true,(394147/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(297573/500000)⟩, ⟨areaIndex (0,1,4),true,(421723/1000000)⟩, ⟨areaIndex (2,3,5),true,(351831/500000)⟩,
   ⟨areaIndex (1,4,5),true,(360759/500000)⟩, ⟨areaIndex (1,7,8),true,(94103/1000000)⟩, ⟨areaIndex (4,8,9),false,(479559/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[24, 16, 73],⟨areaIndex (3,8,9),true,(20509/62500)⟩⟩, .regular ⟨.polynomial 41,[30, 78, 76],⟨areaIndex (4,5,9),true,(402917/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[122, 93, 8, 104, 71],⟨areaIndex (1,2,3),true,(68673/500000)⟩⟩, .regular ⟨.polynomial 4,[123, 55, 118, 105, 72],⟨areaIndex (1,2,4),true,(20913/125000)⟩⟩,
   .regular ⟨.polynomial 43,[124, 5, 35, 106, 73],⟨areaIndex (1,2,5),true,(1817/12500)⟩⟩, .regular ⟨.polynomial 7,[98, 6, 96, 95, 35],⟨areaIndex (2,4,9),true,(62163/500000)⟩⟩,
   .regular ⟨.polynomial 8,[121, 105, 53, 2, 77],⟨areaIndex (2,4,7),true,(123579/1000000)⟩⟩, .regular ⟨.polynomial 44,[122, 26, 116, 100, 19],⟨areaIndex (0,3,4),true,(72407/500000)⟩⟩,
   .regular ⟨.polynomial 45,[98, 89, 2, 92, 40],⟨areaIndex (2,3,4),true,(5023/40000)⟩⟩, .regular ⟨.polynomial 46,[40, 85, 12, 95, 70],⟨areaIndex (0,5,8),true,(25757/200000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 23, 19, 96, 73],⟨areaIndex (1,5,8),true,(106591/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 9, 20, 12, 74],⟨areaIndex (1,5,9),true,(14817/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(14817/40000)⟩, ⟨areaIndex (1,5,8),true,(106591/1000000)⟩, ⟨areaIndex (0,5,8),true,(25757/200000)⟩,
   ⟨areaIndex (2,3,4),true,(5023/40000)⟩, ⟨areaIndex (0,3,4),true,(72407/500000)⟩, ⟨areaIndex (2,4,7),true,(123579/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(62163/500000)⟩, ⟨areaIndex (1,2,5),true,(1817/12500)⟩, ⟨areaIndex (1,2,4),true,(20913/125000)⟩,
   ⟨areaIndex (1,2,3),true,(68673/500000)⟩, ⟨areaIndex (4,5,9),true,(402917/1000000)⟩, ⟨areaIndex (3,8,9),true,(20509/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[47, 121, 88, 127, 98, 59, 80],⟨areaIndex (2,7,8),true,(29249/200000)⟩⟩, .regular ⟨.polynomial 11,[99, 121, 87, 128, 14, 122, 81],⟨areaIndex (2,8,9),true,(193129/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 17, 98, 31, 104, 125, 44],⟨areaIndex (0,4,7),true,(75159/500000)⟩⟩, .regular ⟨.polynomial 13,[20, 114, 18, 116, 126, 24, 86],⟨areaIndex (3,5,7),true,(8203/40000)⟩⟩,
   .regular ⟨.polynomial 49,[23, 51, 115, 47, 1, 11, 79],⟨areaIndex (0,1,7),true,(109343/500000)⟩⟩, .regular ⟨.polynomial 50,[9, 52, 100, 48, 128, 107, 47],⟨areaIndex (0,4,7),true,(163353/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 104, 37, 49, 127, 26, 81],⟨areaIndex (0,3,8),true,(65739/500000)⟩⟩, .regular ⟨.polynomial 51,[1, 105, 45, 50, 128, 54, 82],⟨areaIndex (0,7,8),true,(101317/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[121, 55, 103, 15, 119, 28, 83],⟨areaIndex (1,3,7),true,(144731/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 14, 22, 104, 112, 50, 51],⟨areaIndex (4,7,9),true,(57679/500000)⟩⟩,
   .regular ⟨.polynomial 53,[121, 96, 48, 10, 24, 97, 54],⟨areaIndex (1,7,8),true,(130421/1000000)⟩⟩, .regular ⟨.polynomial 54,[138, 98, 27, 46, 54, 1, 86],⟨areaIndex (0,7,9),true,(22907/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(22907/125000)⟩, ⟨areaIndex (1,7,8),true,(130421/1000000)⟩, ⟨areaIndex (4,7,9),true,(57679/500000)⟩,
   ⟨areaIndex (1,3,7),true,(144731/1000000)⟩, ⟨areaIndex (0,7,8),true,(101317/1000000)⟩, ⟨areaIndex (0,3,8),true,(65739/500000)⟩,
   ⟨areaIndex (0,4,7),true,(163353/1000000)⟩, ⟨areaIndex (0,1,7),true,(109343/500000)⟩, ⟨areaIndex (3,5,7),true,(8203/40000)⟩,
   ⟨areaIndex (0,4,7),true,(75159/500000)⟩, ⟨areaIndex (2,8,9),true,(193129/1000000)⟩, ⟨areaIndex (2,7,8),true,(29249/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[7, 6, 123],⟨areaIndex (0,1,4),true,(475039/1000000)⟩⟩, .regular ⟨.polynomial 20,[134, 15, 38],⟨areaIndex (0,4,5),true,(80863/200000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 6, 102],⟨areaIndex (0,5,7),true,(161551/500000)⟩⟩, .regular ⟨.polynomial 21,[126, 4, 53],⟨areaIndex (1,4,8),true,(345089/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 5, 104],⟨areaIndex (1,5,7),true,(82503/250000)⟩⟩, .regular ⟨.polynomial 57,[50, 64, 13],⟨areaIndex (2,3,5),true,(142443/200000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 17, 56],⟨areaIndex (2,4,8),true,(97873/250000)⟩⟩, .regular ⟨.polynomial 24,[117, 18, 107],⟨areaIndex (2,5,7),true,(66449/200000)⟩⟩,
   .regular ⟨.polynomial 25,[118, 18, 106],⟨areaIndex (2,5,9),true,(379129/1000000)⟩⟩, .regular ⟨.polynomial 26,[17, 49, 108],⟨areaIndex (3,5,9),true,(429407/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[63, 12, 109],⟨areaIndex (4,5,9),true,(17011/40000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(22989/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(22989/40000)⟩, ⟨areaIndex (4,5,9),true,(17011/40000)⟩, ⟨areaIndex (3,5,9),true,(429407/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(379129/1000000)⟩, ⟨areaIndex (2,5,7),true,(66449/200000)⟩, ⟨areaIndex (2,4,8),true,(97873/250000)⟩,
   ⟨areaIndex (2,3,5),true,(142443/200000)⟩, ⟨areaIndex (1,5,7),true,(82503/250000)⟩, ⟨areaIndex (1,4,8),true,(345089/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(161551/500000)⟩, ⟨areaIndex (0,4,5),true,(80863/200000)⟩, ⟨areaIndex (0,1,4),true,(475039/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (4,5,9),false,(620871/1000000)⟩⟩, .regular ⟨.polynomial 28,[11],⟨areaIndex (0,2,5),true,(80863/200000)⟩⟩,
   .regular ⟨.polynomial 59,[29],⟨areaIndex (2,4,5),false,(34977/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[111, 18, 150, 22, 13, 48, 123],⟨areaIndex (4,5,7),true,(23411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[111, 139, 22, 23, 46, 37, 31],⟨areaIndex (2,3,7),true,(188069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[112, 140, 23, 24, 156, 37],⟨areaIndex (2,4,7),true,(65203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[112, 1, 153, 59, 151, 11, 61],⟨areaIndex (4,7,8),true,(12883/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[111, 56, 33, 152, 154, 126, 27],⟨areaIndex (3,7,8),true,(26701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[110, 28, 15, 23, 146, 135, 11],⟨areaIndex (2,7,9),true,(135291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[110, 5, 16, 144, 110],⟨areaIndex (1,5,7),false,(17229/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[111, 6, 17, 145, 43, 37, 16],⟨areaIndex (2,3,7),true,(190819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[112, 60, 36, 19, 149, 41, 14],⟨areaIndex (2,8,9),true,(41841/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(41841/200000)⟩, ⟨areaIndex (2,3,7),true,(190819/1000000)⟩, ⟨areaIndex (1,5,7),false,(17229/31250)⟩,
   ⟨areaIndex (2,7,9),true,(135291/1000000)⟩, ⟨areaIndex (3,7,8),true,(26701/250000)⟩, ⟨areaIndex (4,7,8),true,(12883/100000)⟩,
   ⟨areaIndex (2,4,7),true,(65203/500000)⟩, ⟨areaIndex (2,3,7),true,(188069/1000000)⟩, ⟨areaIndex (4,5,7),true,(23411/100000)⟩,
   ⟨areaIndex (2,4,5),false,(34977/40000)⟩, ⟨areaIndex (0,2,5),true,(80863/200000)⟩, ⟨areaIndex (4,5,9),false,(620871/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 124, 25, 37, 149, 132, 131],⟨areaIndex (3,4,8),true,(20469/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 9, 17, 7, 169, 24, 168],⟨areaIndex (0,1,7),true,(119079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 10, 18, 8, 165, 12],⟨areaIndex (0,2,7),true,(84333/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[63, 8, 38, 9, 142, 132, 50],⟨areaIndex (3,7,9),true,(144803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[113, 128, 39, 138, 14, 25],⟨areaIndex (0,5,8),true,(140349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 127, 5, 139, 14, 47],⟨areaIndex (2,4,8),false,(114263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 128, 6, 140, 24, 20],⟨areaIndex (3,5,8),true,(184733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 129, 7, 141, 145, 20],⟨areaIndex (4,5,8),true,(467/2500)⟩⟩,
   .regular ⟨.polynomial 30,[13, 132],⟨areaIndex (1,4,5),true,(18217/25000)⟩⟩, .regular ⟨.polynomial 32,[7, 39, 156],⟨areaIndex (0,1,4),true,(494511/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 169, 11],⟨areaIndex (0,2,3),true,(621151/1000000)⟩⟩, .regular ⟨.polynomial 34,[40, 6, 4],⟨areaIndex (0,3,5),true,(5707/12500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5707/12500)⟩, ⟨areaIndex (0,2,3),true,(621151/1000000)⟩, ⟨areaIndex (0,1,4),true,(494511/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(18217/25000)⟩, ⟨areaIndex (4,5,8),true,(467/2500)⟩, ⟨areaIndex (3,5,8),true,(184733/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(114263/200000)⟩, ⟨areaIndex (0,5,8),true,(140349/1000000)⟩, ⟨areaIndex (3,7,9),true,(144803/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(84333/250000)⟩, ⟨areaIndex (0,1,7),true,(119079/500000)⟩, ⟨areaIndex (3,4,8),true,(20469/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 60,[171, 36, 8],⟨areaIndex (0,3,9),true,(421059/1000000)⟩⟩, .regular ⟨.polynomial 35,[170, 8, 5],⟨areaIndex (0,4,5),true,(420149/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 42, 138],⟨areaIndex (0,5,7),true,(167333/500000)⟩⟩, .regular ⟨.polynomial 37,[162, 40, 20],⟨areaIndex (1,4,8),true,(352251/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 32, 48],⟨areaIndex (2,3,5),true,(728139/1000000)⟩⟩, .regular ⟨.polynomial 62,[23, 52, 22],⟨areaIndex (2,4,8),true,(405481/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[152, 18, 140],⟨areaIndex (2,5,9),true,(79041/200000)⟩⟩, .regular ⟨.polynomial 39,[51, 15, 142],⟨areaIndex (3,5,9),true,(221439/500000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 16, 141],⟨areaIndex (3,8,9),true,(344607/1000000)⟩⟩, .regular ⟨.polynomial 41,[29, 47, 144],⟨areaIndex (4,5,9),true,(110617/250000)⟩⟩,
   .regular ⟨.polynomial 63,[27, 48, 143],⟨areaIndex (4,8,9),true,(84297/250000)⟩⟩, .regular ⟨.polynomial 4,[191, 65, 186, 173, 140],⟨areaIndex (1,2,4),true,(85169/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(85169/500000)⟩, ⟨areaIndex (4,8,9),true,(84297/250000)⟩, ⟨areaIndex (4,5,9),true,(110617/250000)⟩,
   ⟨areaIndex (3,8,9),true,(344607/1000000)⟩, ⟨areaIndex (3,5,9),true,(221439/500000)⟩, ⟨areaIndex (2,5,9),true,(79041/200000)⟩,
   ⟨areaIndex (2,4,8),true,(405481/1000000)⟩, ⟨areaIndex (2,3,5),true,(728139/1000000)⟩, ⟨areaIndex (1,4,8),true,(352251/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(167333/500000)⟩, ⟨areaIndex (0,4,5),true,(420149/1000000)⟩, ⟨areaIndex (0,3,9),true,(421059/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[192, 5, 34, 174, 141],⟨areaIndex (1,2,5),true,(6383/40000)⟩⟩, .regular ⟨.polynomial 6,[0, 164, 175, 8, 37],⟨areaIndex (1,2,3),true,(71823/500000)⟩⟩,
   .regular ⟨.polynomial 7,[65, 7, 165, 164, 104],⟨areaIndex (2,4,9),true,(129477/1000000)⟩⟩, .regular ⟨.polynomial 8,[190, 174, 57, 3, 146],⟨areaIndex (2,4,7),true,(65543/500000)⟩⟩,
   .regular ⟨.polynomial 44,[191, 27, 185, 67, 22],⟨areaIndex (0,3,4),true,(30211/200000)⟩⟩, .regular ⟨.polynomial 45,[167, 158, 2, 161, 40],⟨areaIndex (2,3,4),true,(128609/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[40, 154, 15, 164, 139],⟨areaIndex (0,5,8),true,(7129/50000)⟩⟩, .regular ⟨.polynomial 47,[6, 23, 22, 165, 40],⟨areaIndex (1,5,8),true,(27897/250000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 10, 23, 13, 41],⟨areaIndex (1,5,9),true,(2563/6250)⟩⟩, .regular ⟨.polynomial 9,[171, 155, 167, 11, 45],⟨areaIndex (4,5,8),true,(94791/500000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 181, 19, 183, 193, 25, 153],⟨areaIndex (3,5,7),true,(43833/200000)⟩⟩, .regular ⟨.polynomial 64,[15, 11, 16, 184, 174, 26, 113],⟨areaIndex (1,4,9),true,(222551/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(222551/1000000)⟩, ⟨areaIndex (3,5,7),true,(43833/200000)⟩, ⟨areaIndex (4,5,8),true,(94791/500000)⟩,
   ⟨areaIndex (1,5,9),true,(2563/6250)⟩, ⟨areaIndex (1,5,8),true,(27897/250000)⟩, ⟨areaIndex (0,5,8),true,(7129/50000)⟩,
   ⟨areaIndex (2,3,4),true,(128609/1000000)⟩, ⟨areaIndex (0,3,4),true,(30211/200000)⟩, ⟨areaIndex (2,4,7),true,(65543/500000)⟩,
   ⟨areaIndex (2,4,9),true,(129477/1000000)⟩, ⟨areaIndex (1,2,3),true,(71823/500000)⟩, ⟨areaIndex (1,2,5),true,(6383/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[26, 52, 183, 46, 66, 11, 45],⟨areaIndex (0,1,7),true,(52141/200000)⟩⟩, .regular ⟨.polynomial 50,[8, 53, 168, 47, 196, 175, 115],⟨areaIndex (0,4,7),true,(171551/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 172, 37, 48, 195, 21, 47],⟨areaIndex (0,3,8),true,(140829/1000000)⟩⟩, .regular ⟨.polynomial 65,[0, 20, 18, 49, 26, 173, 117],⟨areaIndex (0,8,9),true,(32269/125000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 174, 45, 50, 197, 56, 49],⟨areaIndex (0,7,8),true,(113149/1000000)⟩⟩, .regular ⟨.polynomial 17,[190, 57, 172, 16, 188, 24, 50],⟨areaIndex (1,3,7),true,(150799/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[26, 23, 19, 17, 6, 176, 51],⟨areaIndex (1,8,9),true,(122203/500000)⟩⟩, .regular ⟨.polynomial 52,[23, 15, 24, 174, 182, 51, 121],⟨areaIndex (4,7,9),true,(25707/200000)⟩⟩,
   .regular ⟨.polynomial 53,[191, 166, 49, 11, 28, 167, 55],⟨areaIndex (1,7,8),true,(30357/200000)⟩⟩, .regular ⟨.polynomial 67,[17, 167, 50, 26, 27, 168, 56],⟨areaIndex (2,7,8),true,(20297/125000)⟩⟩,
   .regular ⟨.polynomial 54,[209, 169, 32, 49, 56, 2, 55],⟨areaIndex (0,7,9),true,(201983/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 9, 194],⟨areaIndex (0,1,4),true,(65657/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(65657/125000)⟩, ⟨areaIndex (0,7,9),true,(201983/1000000)⟩, ⟨areaIndex (2,7,8),true,(20297/125000)⟩,
   ⟨areaIndex (1,7,8),true,(30357/200000)⟩, ⟨areaIndex (4,7,9),true,(25707/200000)⟩, ⟨areaIndex (1,8,9),true,(122203/500000)⟩,
   ⟨areaIndex (1,3,7),true,(150799/1000000)⟩, ⟨areaIndex (0,7,8),true,(113149/1000000)⟩, ⟨areaIndex (0,8,9),true,(32269/125000)⟩,
   ⟨areaIndex (0,3,8),true,(140829/1000000)⟩, ⟨areaIndex (0,4,7),true,(171551/1000000)⟩, ⟨areaIndex (0,1,7),true,(52141/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[205, 17, 14],⟨areaIndex (0,4,5),true,(212581/500000)⟩⟩, .regular ⟨.polynomial 68,[18, 9, 171],⟨areaIndex (0,5,9),true,(123433/250000)⟩⟩,
   .regular ⟨.polynomial 21,[197, 5, 55],⟨areaIndex (1,4,8),true,(74723/200000)⟩⟩, .regular ⟨.polynomial 56,[19, 6, 175],⟨areaIndex (1,5,7),true,(356373/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[53, 68, 17],⟨areaIndex (2,3,5),true,(742229/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 7, 58],⟨areaIndex (2,4,8),true,(105573/250000)⟩⟩,
   .regular ⟨.polynomial 24,[188, 8, 178],⟨areaIndex (2,5,7),true,(43547/125000)⟩⟩, .regular ⟨.polynomial 26,[20, 51, 178],⟨areaIndex (3,5,9),true,(57121/125000)⟩⟩,
   .regular ⟨.polynomial 58,[64, 12, 179],⟨areaIndex (4,5,9),true,(91129/200000)⟩⟩, .regular ⟨.polynomial 69,[30],⟨areaIndex (2,4,5),false,(870523/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (2,5,9),false,(108871/200000)⟩⟩, .regular ⟨.polynomial 27,[40],⟨areaIndex (4,5,9),false,(120959/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(120959/200000)⟩, ⟨areaIndex (2,5,9),false,(108871/200000)⟩, ⟨areaIndex (2,4,5),false,(870523/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(91129/200000)⟩, ⟨areaIndex (3,5,9),true,(57121/125000)⟩, ⟨areaIndex (2,5,7),true,(43547/125000)⟩,
   ⟨areaIndex (2,4,8),true,(105573/250000)⟩, ⟨areaIndex (2,3,5),true,(742229/1000000)⟩, ⟨areaIndex (1,5,7),true,(356373/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(74723/200000)⟩, ⟨areaIndex (0,5,9),true,(123433/250000)⟩, ⟨areaIndex (0,4,5),true,(212581/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[11],⟨areaIndex (0,2,5),true,(212581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[181, 19, 220, 24, 12, 52, 193],⟨areaIndex (4,5,7),true,(241879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[181, 209, 24, 25, 51, 36, 32],⟨areaIndex (2,3,7),true,(48733/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[182, 210, 25, 26, 226, 39],⟨areaIndex (2,4,7),true,(133/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[182, 1, 223, 61, 221, 10, 63],⟨areaIndex (4,7,8),true,(132477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[181, 31, 34, 222, 224, 196, 30],⟨areaIndex (3,7,8),true,(108539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[179, 4, 14, 213, 179],⟨areaIndex (1,5,7),false,(543559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[180, 5, 15, 214, 41, 37, 14],⟨areaIndex (2,3,7),true,(197713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[181, 34, 36, 17, 218, 41, 49],⟨areaIndex (2,8,9),true,(113083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 193, 24, 37, 218, 201, 200],⟨areaIndex (3,4,8),true,(51239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 8, 15, 6, 238, 22, 237],⟨areaIndex (0,1,7),true,(53197/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[13, 37, 205, 17, 46, 62],⟨areaIndex (1,5,8),true,(56299/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(56299/500000)⟩, ⟨areaIndex (0,1,7),true,(53197/200000)⟩, ⟨areaIndex (3,4,8),true,(51239/500000)⟩,
   ⟨areaIndex (2,8,9),true,(113083/500000)⟩, ⟨areaIndex (2,3,7),true,(197713/1000000)⟩, ⟨areaIndex (1,5,7),false,(543559/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(108539/1000000)⟩, ⟨areaIndex (4,7,8),true,(132477/1000000)⟩, ⟨areaIndex (2,4,7),true,(133/1000)⟩,
   ⟨areaIndex (2,3,7),true,(48733/250000)⟩, ⟨areaIndex (4,5,7),true,(241879/1000000)⟩, ⟨areaIndex (0,2,5),true,(212581/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[66, 7, 26, 8, 211, 201, 51],⟨areaIndex (3,7,9),true,(151573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 195, 4, 207, 12, 23],⟨areaIndex (0,5,8),true,(156987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[15, 196, 5, 208, 50, 187, 38],⟨areaIndex (1,4,8),false,(511163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 197, 6, 209, 153, 214],⟨areaIndex (2,3,8),false,(1453/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 198, 7, 210, 18, 49],⟨areaIndex (2,4,8),false,(110191/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[18, 199, 8, 211, 18],⟨areaIndex (2,8,9),false,(71671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[19, 200, 9, 212, 25, 22],⟨areaIndex (3,5,8),true,(51219/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[20, 201, 10, 213, 217, 22],⟨areaIndex (4,5,8),true,(20241/100000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 204],⟨areaIndex (1,4,5),true,(732327/1000000)⟩⟩, .regular ⟨.polynomial 70,[16, 205],⟨areaIndex (2,4,5),true,(732327/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 44, 229],⟨areaIndex (0,1,4),true,(66317/125000)⟩⟩, .regular ⟨.polynomial 34,[44, 9, 4],⟨areaIndex (0,3,5),true,(125673/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(125673/250000)⟩, ⟨areaIndex (0,1,4),true,(66317/125000)⟩, ⟨areaIndex (2,4,5),true,(732327/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(732327/1000000)⟩, ⟨areaIndex (4,5,8),true,(20241/100000)⟩, ⟨areaIndex (3,5,8),true,(51219/250000)⟩,
   ⟨areaIndex (2,8,9),false,(71671/200000)⟩, ⟨areaIndex (2,4,8),false,(110191/200000)⟩, ⟨areaIndex (2,3,8),false,(1453/2500)⟩,
   ⟨areaIndex (1,4,8),false,(511163/1000000)⟩, ⟨areaIndex (0,5,8),true,(156987/1000000)⟩, ⟨areaIndex (3,7,9),true,(151573/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 60,[243, 37, 11],⟨areaIndex (0,3,9),true,(111639/250000)⟩⟩, .regular ⟨.polynomial 36,[11, 44, 209],⟨areaIndex (0,5,7),true,(5674/15625)⟩⟩,
   .regular ⟨.polynomial 71,[12, 46, 208],⟨areaIndex (0,5,9),true,(508139/1000000)⟩⟩, .regular ⟨.polynomial 72,[45, 42, 21],⟨areaIndex (1,3,8),true,(411123/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[235, 43, 23],⟨areaIndex (1,4,8),true,(188631/500000)⟩⟩, .regular ⟨.polynomial 0,[17, 46, 211],⟨areaIndex (1,5,9),true,(112501/250000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 35, 55],⟨areaIndex (2,3,5),true,(382627/500000)⟩⟩, .regular ⟨.polynomial 73,[23, 45, 25],⟨areaIndex (2,3,8),true,(117157/250000)⟩⟩,
   .regular ⟨.polynomial 62,[28, 46, 27],⟨areaIndex (2,4,8),true,(427853/1000000)⟩⟩, .regular ⟨.polynomial 38,[227, 24, 215],⟨areaIndex (2,5,9),true,(206083/500000)⟩⟩,
   .regular ⟨.polynomial 39,[59, 21, 217],⟨areaIndex (3,5,9),true,(231869/500000)⟩⟩, .regular ⟨.polynomial 40,[29, 22, 216],⟨areaIndex (3,8,9),true,(44139/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(44139/125000)⟩, ⟨areaIndex (3,5,9),true,(231869/500000)⟩, ⟨areaIndex (2,5,9),true,(206083/500000)⟩,
   ⟨areaIndex (2,4,8),true,(427853/1000000)⟩, ⟨areaIndex (2,3,8),true,(117157/250000)⟩, ⟨areaIndex (2,3,5),true,(382627/500000)⟩,
   ⟨areaIndex (1,5,9),true,(112501/250000)⟩, ⟨areaIndex (1,4,8),true,(188631/500000)⟩, ⟨areaIndex (1,3,8),true,(411123/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(508139/1000000)⟩, ⟨areaIndex (0,5,7),true,(5674/15625)⟩, ⟨areaIndex (0,3,9),true,(111639/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[34, 52, 219],⟨areaIndex (4,5,9),true,(231707/500000)⟩⟩, .regular ⟨.polynomial 63,[32, 53, 218],⟨areaIndex (4,8,9),true,(88503/250000)⟩⟩,
   .regular ⟨.polynomial 4,[266, 71, 261, 248, 215],⟨areaIndex (1,2,4),true,(85683/500000)⟩⟩, .regular ⟨.polynomial 43,[267, 5, 38, 249, 216],⟨areaIndex (1,2,5),true,(167121/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 239, 250, 9, 41],⟨areaIndex (1,2,3),true,(159291/1000000)⟩⟩, .regular ⟨.polynomial 7,[71, 7, 240, 19, 179],⟨areaIndex (2,4,9),true,(133533/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[1, 6, 14, 241, 26],⟨areaIndex (1,3,9),true,(162563/1000000)⟩⟩, .regular ⟨.polynomial 8,[266, 250, 65, 4, 222],⟨areaIndex (2,4,7),true,(133241/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[267, 34, 261, 74, 27],⟨areaIndex (0,3,4),true,(6293/40000)⟩⟩, .regular ⟨.polynomial 45,[23, 234, 3, 237, 45],⟨areaIndex (2,3,4),true,(16643/125000)⟩⟩,
   .regular ⟨.polynomial 75,[45, 228, 19, 240, 47],⟨areaIndex (0,5,8),true,(159449/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 27, 26, 241, 49],⟨areaIndex (1,5,8),true,(58547/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(58547/500000)⟩, ⟨areaIndex (0,5,8),true,(159449/1000000)⟩, ⟨areaIndex (2,3,4),true,(16643/125000)⟩,
   ⟨areaIndex (0,3,4),true,(6293/40000)⟩, ⟨areaIndex (2,4,7),true,(133241/1000000)⟩, ⟨areaIndex (1,3,9),true,(162563/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(133533/1000000)⟩, ⟨areaIndex (1,2,3),true,(159291/1000000)⟩, ⟨areaIndex (1,2,5),true,(167121/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(85683/500000)⟩, ⟨areaIndex (4,8,9),true,(88503/250000)⟩, ⟨areaIndex (4,5,9),true,(231707/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 9,[26, 230, 242, 11, 49],⟨areaIndex (4,5,8),true,(40857/200000)⟩⟩, .regular ⟨.polynomial 76,[17, 231, 243, 13, 31],⟨areaIndex (3,5,8),true,(213257/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[26, 257, 24, 259, 269, 29, 229],⟨areaIndex (3,5,7),true,(115651/500000)⟩⟩, .regular ⟨.polynomial 64,[16, 12, 17, 260, 250, 30, 189],⟨areaIndex (1,4,9),true,(3596/15625)⟩⟩,
   .regular ⟨.polynomial 50,[7, 57, 243, 51, 271, 30, 190],⟨areaIndex (0,4,7),true,(22389/125000)⟩⟩, .regular ⟨.polynomial 16,[8, 247, 43, 52, 270, 22, 55],⟨areaIndex (0,3,8),true,(148611/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 20, 18, 53, 29, 248, 192],⟨areaIndex (0,8,9),true,(69711/250000)⟩⟩, .regular ⟨.polynomial 51,[2, 249, 50, 54, 272, 60, 57],⟨areaIndex (0,7,8),true,(60527/500000)⟩⟩,
   .regular ⟨.polynomial 66,[27, 22, 18, 16, 4, 250, 58],⟨areaIndex (1,8,9),true,(271171/1000000)⟩⟩, .regular ⟨.polynomial 77,[35, 51, 62, 47, 13, 7, 41],⟨areaIndex (4,5,7),true,(247077/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[22, 14, 49, 249, 257, 53, 42],⟨areaIndex (4,7,9),true,(138339/1000000)⟩⟩, .regular ⟨.polynomial 79,[36, 242, 266, 32, 6, 29, 59],⟨areaIndex (0,1,7),true,(73247/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(73247/250000)⟩, ⟨areaIndex (4,7,9),true,(138339/1000000)⟩, ⟨areaIndex (4,5,7),true,(247077/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(271171/1000000)⟩, ⟨areaIndex (0,7,8),true,(60527/500000)⟩, ⟨areaIndex (0,8,9),true,(69711/250000)⟩,
   ⟨areaIndex (0,3,8),true,(148611/1000000)⟩, ⟨areaIndex (0,4,7),true,(22389/125000)⟩, ⟨areaIndex (1,4,9),true,(3596/15625)⟩,
   ⟨areaIndex (3,5,7),true,(115651/500000)⟩, ⟨areaIndex (3,5,8),true,(213257/1000000)⟩, ⟨areaIndex (4,5,8),true,(40857/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 80,[269, 243, 251, 30, 267, 25, 60],⟨areaIndex (1,3,7),true,(81663/500000)⟩⟩, .regular ⟨.polynomial 53,[268, 243, 56, 31, 32, 244, 61],⟨areaIndex (1,7,8),true,(170883/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 244, 57, 28, 29, 245, 62],⟨areaIndex (2,7,8),true,(88281/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 10, 270],⟨areaIndex (0,1,4),true,(5651/10000)⟩⟩,
   .regular ⟨.polynomial 81,[4, 38, 57],⟨areaIndex (0,1,5),true,(22513/200000)⟩⟩, .regular ⟨.polynomial 20,[282, 18, 16],⟨areaIndex (0,4,5),true,(228367/500000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 11, 248],⟨areaIndex (0,5,9),true,(531293/1000000)⟩⟩, .regular ⟨.polynomial 82,[6, 5, 61],⟨areaIndex (1,3,8),true,(110687/250000)⟩⟩,
   .regular ⟨.polynomial 21,[275, 6, 63],⟨areaIndex (1,4,8),true,(9909/25000)⟩⟩, .regular ⟨.polynomial 56,[21, 7, 253],⟨areaIndex (1,5,7),true,(380977/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[62, 75, 19],⟨areaIndex (2,3,5),true,(777391/1000000)⟩⟩, .regular ⟨.polynomial 23,[27, 8, 66],⟨areaIndex (2,4,8),true,(11057/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(11057/25000)⟩, ⟨areaIndex (2,3,5),true,(777391/1000000)⟩, ⟨areaIndex (1,5,7),true,(380977/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(9909/25000)⟩, ⟨areaIndex (1,3,8),true,(110687/250000)⟩, ⟨areaIndex (0,5,9),true,(531293/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(228367/500000)⟩, ⟨areaIndex (0,1,5),true,(22513/200000)⟩, ⟨areaIndex (0,1,4),true,(5651/10000)⟩,
   ⟨areaIndex (2,7,8),true,(88281/500000)⟩, ⟨areaIndex (1,7,8),true,(170883/1000000)⟩, ⟨areaIndex (1,3,7),true,(81663/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[266, 9, 256],⟨areaIndex (2,5,7),true,(181281/500000)⟩⟩, .regular ⟨.polynomial 26,[22, 60, 256],⟨areaIndex (3,5,9),true,(3807/8000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 15, 257],⟨areaIndex (4,5,9),true,(29901/62500)⟩⟩, .regular ⟨.polynomial 69,[53],⟨areaIndex (2,4,9),false,(267673/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[34],⟨areaIndex (2,4,5),false,(866467/1000000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,5,9),false,(32599/62500)⟩⟩,
   .regular ⟨.polynomial 27,[44],⟨areaIndex (4,5,9),false,(293917/500000)⟩⟩, .regular ⟨.polynomial 28,[13],⟨areaIndex (0,2,5),true,(228367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[260, 19, 299, 20, 14, 59, 272],⟨areaIndex (4,5,7),true,(255043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[261, 20, 300, 21, 298, 12, 71],⟨areaIndex (4,7,8),true,(67623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[261, 289, 29, 22, 305, 43],⟨areaIndex (2,4,7),true,(135017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[259, 34, 36, 300, 302, 274, 32],⟨areaIndex (3,7,8),true,(55017/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(55017/500000)⟩, ⟨areaIndex (2,4,7),true,(135017/1000000)⟩, ⟨areaIndex (4,7,8),true,(67623/500000)⟩,
   ⟨areaIndex (4,5,7),true,(255043/1000000)⟩, ⟨areaIndex (0,2,5),true,(228367/500000)⟩, ⟨areaIndex (4,5,9),false,(293917/500000)⟩,
   ⟨areaIndex (2,5,9),false,(32599/62500)⟩, ⟨areaIndex (2,4,5),false,(866467/1000000)⟩, ⟨areaIndex (2,4,9),false,(267673/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(29901/62500)⟩, ⟨areaIndex (3,5,9),true,(3807/8000)⟩, ⟨areaIndex (2,5,7),true,(181281/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[259, 268, 28, 37, 39, 276, 275],⟨areaIndex (3,4,8),true,(51507/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[258, 4, 15, 292, 44, 39, 14],⟨areaIndex (2,3,7),true,(208941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[259, 37, 38, 17, 296, 44, 52],⟨areaIndex (2,8,9),true,(242413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[72, 5, 25, 294, 44, 276, 51],⟨areaIndex (3,7,9),true,(158729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[226, 37, 15, 2, 226],⟨areaIndex (3,5,7),false,(335497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 8, 16, 6, 317, 25, 24],⟨areaIndex (0,1,7),true,(36699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[13, 9, 17, 7, 313, 10],⟨areaIndex (0,2,7),true,(376261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[14, 42, 285, 19, 51, 70],⟨areaIndex (1,5,8),true,(29501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 274, 5, 286, 12, 25],⟨areaIndex (0,5,8),true,(22021/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[15, 275, 6, 287, 54, 266, 41],⟨areaIndex (1,4,8),false,(61699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 276, 7, 288, 232, 293],⟨areaIndex (2,3,8),false,(566977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[17, 277, 8, 289, 17],⟨areaIndex (2,8,9),false,(10487/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(10487/31250)⟩, ⟨areaIndex (2,3,8),false,(566977/1000000)⟩, ⟨areaIndex (1,4,8),false,(61699/125000)⟩,
   ⟨areaIndex (0,5,8),true,(22021/125000)⟩, ⟨areaIndex (1,5,8),true,(29501/250000)⟩, ⟨areaIndex (0,2,7),true,(376261/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(36699/125000)⟩, ⟨areaIndex (3,5,7),false,(335497/1000000)⟩, ⟨areaIndex (3,7,9),true,(158729/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(242413/1000000)⟩, ⟨areaIndex (2,3,7),true,(208941/1000000)⟩, ⟨areaIndex (3,4,8),true,(51507/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 278, 9, 290, 25, 22],⟨areaIndex (3,5,8),true,(223461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[19, 279, 10, 291, 21, 18],⟨areaIndex (4,8,9),false,(26621/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[19, 281, 39, 17, 59, 58, 308],⟨areaIndex (1,2,7),true,(122841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,8, true⟩,[1, 280, 40, 17, 30, 42],⟨areaIndex (1,7,8),true,(86323/500000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 284],⟨areaIndex (1,4,5),true,(91887/125000)⟩⟩, .regular ⟨.polynomial 32,[11, 48, 308],⟨areaIndex (0,1,4),true,(70713/125000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 321, 16],⟨areaIndex (0,2,3),true,(339101/500000)⟩⟩, .regular ⟨.polynomial 34,[49, 10, 6],⟨areaIndex (0,3,5),true,(6853/12500)⟩⟩,
   .regular ⟨.polynomial 36,[11, 48, 288],⟨areaIndex (0,5,7),true,(195111/500000)⟩⟩, .regular ⟨.polynomial 71,[12, 50, 287],⟨areaIndex (0,5,9),true,(137003/250000)⟩⟩,
   .regular ⟨.polynomial 83,[38, 14, 9],⟨areaIndex (1,3,5),true,(784213/1000000)⟩⟩, .regular ⟨.polynomial 72,[46, 7, 23],⟨areaIndex (1,3,8),true,(223003/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(223003/500000)⟩, ⟨areaIndex (1,3,5),true,(784213/1000000)⟩, ⟨areaIndex (0,5,9),true,(137003/250000)⟩,
   ⟨areaIndex (0,5,7),true,(195111/500000)⟩, ⟨areaIndex (0,3,5),true,(6853/12500)⟩, ⟨areaIndex (0,2,3),true,(339101/500000)⟩,
   ⟨areaIndex (0,1,4),true,(70713/125000)⟩, ⟨areaIndex (1,4,5),true,(91887/125000)⟩, ⟨areaIndex (1,7,8),true,(86323/500000)⟩,
   ⟨areaIndex (1,2,7),true,(122841/1000000)⟩, ⟨areaIndex (4,8,9),false,(26621/62500)⟩, ⟨areaIndex (3,5,8),true,(223461/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[315, 8, 26],⟨areaIndex (1,4,8),true,(100223/250000)⟩⟩, .regular ⟨.polynomial 61,[23, 36, 58],⟨areaIndex (2,3,5),true,(160561/200000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 47, 26],⟨areaIndex (2,3,8),true,(495537/1000000)⟩⟩, .regular ⟨.polynomial 84,[28, 38, 30],⟨areaIndex (2,4,5),true,(376311/500000)⟩⟩,
   .regular ⟨.polynomial 62,[29, 49, 30],⟨areaIndex (2,4,8),true,(17873/40000)⟩⟩, .regular ⟨.polynomial 38,[307, 26, 295],⟨areaIndex (2,5,9),true,(428413/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[63, 26, 297],⟨areaIndex (3,5,9),true,(483031/1000000)⟩⟩, .regular ⟨.polynomial 40,[31, 27, 296],⟨areaIndex (3,8,9),true,(361763/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[34, 57, 297],⟨areaIndex (4,8,9),true,(73317/200000)⟩⟩, .regular ⟨.polynomial 43,[345, 3, 37, 327, 294],⟨areaIndex (1,2,5),true,(35333/200000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 317, 328, 8, 40],⟨areaIndex (1,2,3),true,(87321/500000)⟩⟩, .regular ⟨.polynomial 85,[1, 77, 329, 7, 41],⟨areaIndex (1,2,4),true,(179423/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(179423/1000000)⟩, ⟨areaIndex (1,2,3),true,(87321/500000)⟩, ⟨areaIndex (1,2,5),true,(35333/200000)⟩,
   ⟨areaIndex (4,8,9),true,(73317/200000)⟩, ⟨areaIndex (3,8,9),true,(361763/1000000)⟩, ⟨areaIndex (3,5,9),true,(483031/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(428413/1000000)⟩, ⟨areaIndex (2,4,8),true,(17873/40000)⟩, ⟨areaIndex (2,4,5),true,(376311/500000)⟩,
   ⟨areaIndex (2,3,8),true,(495537/1000000)⟩, ⟨areaIndex (2,3,5),true,(160561/200000)⟩, ⟨areaIndex (1,4,8),true,(100223/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 7,[74, 6, 319, 8, 258],⟨areaIndex (2,4,9),true,(7003/50000)⟩⟩, .regular ⟨.polynomial 86,[10, 7, 320, 315, 259],⟨areaIndex (2,8,9),true,(121799/500000)⟩⟩,
   .regular ⟨.polynomial 87,[18, 313, 341, 314, 33],⟨areaIndex (0,3,4),true,(22219/125000)⟩⟩, .regular ⟨.polynomial 74,[4, 7, 15, 322, 28],⟨areaIndex (1,3,9),true,(46147/250000)⟩⟩,
   .regular ⟨.polynomial 88,[23, 313, 72, 316, 45],⟨areaIndex (1,3,4),true,(38177/250000)⟩⟩, .regular ⟨.polynomial 45,[13, 314, 4, 317, 46],⟨areaIndex (2,3,4),true,(141229/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[46, 308, 20, 320, 48],⟨areaIndex (0,5,8),true,(179149/1000000)⟩⟩, .regular ⟨.polynomial 89,[9, 30, 20, 321, 265],⟨areaIndex (1,5,8),true,(24787/200000)⟩⟩,
   .regular ⟨.polynomial 76,[17, 310, 322, 12, 32],⟨areaIndex (3,5,8),true,(118791/500000)⟩⟩, .regular ⟨.polynomial 90,[16, 311, 323, 12, 33],⟨areaIndex (4,5,8),true,(225419/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[10, 349, 337, 27, 31, 7, 310],⟨areaIndex (2,4,7),true,(138499/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 338, 26, 6, 350, 30, 310],⟨areaIndex (3,5,7),true,(9811/40000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(9811/40000)⟩, ⟨areaIndex (2,4,7),true,(138499/1000000)⟩, ⟨areaIndex (4,5,8),true,(225419/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(118791/500000)⟩, ⟨areaIndex (1,5,8),true,(24787/200000)⟩, ⟨areaIndex (0,5,8),true,(179149/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(141229/1000000)⟩, ⟨areaIndex (1,3,4),true,(38177/250000)⟩, ⟨areaIndex (1,3,9),true,(46147/250000)⟩,
   ⟨areaIndex (0,3,4),true,(22219/125000)⟩, ⟨areaIndex (2,8,9),true,(121799/500000)⟩, ⟨areaIndex (2,4,9),true,(7003/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 50,[9, 59, 323, 52, 351, 20, 270],⟨areaIndex (0,4,7),true,(12191/62500)⟩⟩, .regular ⟨.polynomial 92,[15, 17, 19, 25, 343, 4, 38],⟨areaIndex (1,5,9),true,(244349/500000)⟩⟩,
   .regular ⟨.polynomial 77,[22, 50, 61, 49, 3, 5, 39],⟨areaIndex (4,5,7),true,(269971/1000000)⟩⟩, .regular ⟨.polynomial 93,[363, 326, 16, 2, 32, 342, 315],⟨areaIndex (2,4,7),true,(28843/200000)⟩⟩,
   .regular ⟨.polynomial 78,[20, 0, 14, 327, 335, 54, 41],⟨areaIndex (4,7,9),true,(77079/500000)⟩⟩, .regular ⟨.polynomial 79,[35, 320, 344, 31, 4, 3, 58],⟨areaIndex (0,1,7),true,(338359/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[13, 321, 329, 4, 345, 23, 59],⟨areaIndex (1,3,7),true,(88947/500000)⟩⟩, .regular ⟨.polynomial 53,[346, 321, 57, 5, 30, 322, 60],⟨areaIndex (1,7,8),true,(95287/500000)⟩⟩,
   .regular ⟨.polynomial 67,[4, 322, 58, 26, 27, 323, 61],⟨areaIndex (2,7,8),true,(96037/500000)⟩⟩, .regular ⟨.polynomial 20,[358, 14, 11],⟨areaIndex (0,4,5),true,(15549/31250)⟩⟩,
   .regular ⟨.polynomial 94,[33, 14, 12],⟨areaIndex (1,4,5),true,(375123/500000)⟩⟩, .regular ⟨.polynomial 21,[350, 3, 61],⟨areaIndex (1,4,8),true,(20941/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(20941/50000)⟩, ⟨areaIndex (1,4,5),true,(375123/500000)⟩, ⟨areaIndex (0,4,5),true,(15549/31250)⟩,
   ⟨areaIndex (2,7,8),true,(96037/500000)⟩, ⟨areaIndex (1,7,8),true,(95287/500000)⟩, ⟨areaIndex (1,3,7),true,(88947/500000)⟩,
   ⟨areaIndex (0,1,7),true,(338359/1000000)⟩, ⟨areaIndex (4,7,9),true,(77079/500000)⟩, ⟨areaIndex (2,4,7),true,(28843/200000)⟩,
   ⟨areaIndex (4,5,7),true,(269971/1000000)⟩, ⟨areaIndex (1,5,9),true,(244349/500000)⟩, ⟨areaIndex (0,4,7),true,(12191/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 56,[16, 4, 328],⟨areaIndex (1,5,7),true,(407509/1000000)⟩⟩, .regular ⟨.polynomial 95,[34, 339, 16],⟨areaIndex (2,3,5),true,(826119/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[340, 5, 330],⟨areaIndex (2,5,7),true,(189037/500000)⟩⟩, .regular ⟨.polynomial 25,[341, 25, 329],⟨areaIndex (2,5,9),true,(214799/500000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 11, 331],⟨areaIndex (4,5,9),true,(517129/1000000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (2,5,9),false,(482871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[330, 11, 369, 12, 8, 7, 342],⟨areaIndex (4,5,7),true,(137221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[331, 12, 370, 13, 368, 7, 66],⟨areaIndex (4,7,8),true,(138927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[328, 22, 25, 369, 371, 343, 20],⟨areaIndex (3,7,8),true,(22351/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[326, 2, 8, 360, 34, 27, 7],⟨areaIndex (2,3,7),true,(224177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[327, 24, 26, 10, 364, 33, 6],⟨areaIndex (2,8,9),true,(130061/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[61, 3, 15, 362, 31, 344, 39],⟨areaIndex (3,7,9),true,(169417/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(169417/1000000)⟩, ⟨areaIndex (2,8,9),true,(130061/500000)⟩, ⟨areaIndex (2,3,7),true,(224177/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(22351/200000)⟩, ⟨areaIndex (4,7,8),true,(138927/1000000)⟩, ⟨areaIndex (4,5,7),true,(137221/500000)⟩,
   ⟨areaIndex (2,5,9),false,(482871/1000000)⟩, ⟨areaIndex (4,5,9),true,(517129/1000000)⟩, ⟨areaIndex (2,5,9),true,(214799/500000)⟩,
   ⟨areaIndex (2,5,7),true,(189037/500000)⟩, ⟨areaIndex (2,3,5),true,(826119/1000000)⟩, ⟨areaIndex (1,5,7),true,(407509/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[294, 24, 9, 2, 294],⟨areaIndex (3,5,7),false,(304749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[7, 339, 2, 351, 3, 0, 1],⟨areaIndex (3,7,8),false,(27889/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(27889/250000)⟩, ⟨areaIndex (3,5,7),false,(304749/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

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
  exact false_of_endpoints (l := 5) (u := 0)
    (index := areaIndex (3,7,8)) (low := (22351/200000))
    (high := (27889/250000)) hb28
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppppmpStage0
