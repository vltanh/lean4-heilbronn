module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((62073/500000),(241671/500000)), ((1321/10000),(123409/250000)), ((135501/250000),(220301/250000)), ((108857/250000),(907/1000)), ((144671/1000000),(123409/250000)), ((123013/200000),(1)), ((53091/500000),(135763/200000)), ((62073/500000),(773967/1000000)), ((33641/100000),(907/1000)), ((237859/1000000),(3873/5000)), ((53091/500000),(100159/250000)), ((332009/1000000),(852991/1000000)), ((158467/200000),(1)), ((62073/500000),(142589/250000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(156817572871/250000000000)⟩, ⟨areaIndex (3,5,9),false,(160433369/200000000)⟩, ⟨areaIndex (2,5,9),false,(47945702089/62500000000)⟩,
   ⟨areaIndex (2,4,5),false,(8035306101/12500000000)⟩, ⟨areaIndex (2,3,9),false,(44818000073/125000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (1,4,5),false,(123409/250000)⟩, ⟨areaIndex (0,4,9),false,(437927/500000)⟩, ⟨areaIndex (0,3,5),false,(437927/500000)⟩,
   ⟨areaIndex (0,1,9),false,(65786905363/125000000000)⟩, ⟨areaIndex (0,1,5),false,(54044133143/125000000000)⟩, ⟨areaIndex (0,1,4),false,(123409/250000)⟩,
   ⟨areaIndex (0,1,3),false,(86559355061/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(298699/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(126591/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(38440644939/125000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (156817572871/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (160433369/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (47945702089/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (8035306101/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (44818000073/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (437927/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (437927/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (65786905363/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (54044133143/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (86559355061/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (298699/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (126591/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (38440644939/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 1 2 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 2 5 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,1,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (4,5,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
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
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation21 : Relation := .fan (0,1,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,1,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,5,9) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,5,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (4,5,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 53, 17],⟨areaIndex (0,7,9),false,(251927/500000)⟩⟩, .regular ⟨.polynomial 1,[64, 43, 62, 46, 13],⟨areaIndex (1,2,4),true,(4219/40000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 43, 62, 47, 14],⟨areaIndex (1,2,5),true,(52847/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 35, 46, 37, 5],⟨areaIndex (1,2,3),true,(96947/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 44, 60, 45, 16],⟨areaIndex (3,5,7),true,(65337/500000)⟩⟩, .regular ⟨.polynomial 5,[63, 42, 57, 47, 16],⟨areaIndex (3,4,8),true,(30667/200000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 20, 31, 28, 8],⟨areaIndex (3,5,8),true,(117957/1000000)⟩⟩, .regular ⟨.polynomial 7,[60, 22, 56, 24, 6],⟨areaIndex (4,5,7),true,(51497/500000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 23, 55, 25, 8],⟨areaIndex (0,7,9),true,(72129/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 72, 35, 71, 42, 69, 14],⟨areaIndex (0,1,7),true,(51939/500000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 46, 24, 8, 34, 47, 16],⟨areaIndex (2,8,9),true,(32177/250000)⟩⟩, .regular ⟨.polynomial 11,[1, 67, 51],⟨areaIndex (0,1,3),true,(144939/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(144939/500000)⟩, ⟨areaIndex (2,8,9),true,(32177/250000)⟩, ⟨areaIndex (0,1,7),true,(51939/500000)⟩,
   ⟨areaIndex (0,7,9),true,(72129/500000)⟩, ⟨areaIndex (4,5,7),true,(51497/500000)⟩, ⟨areaIndex (3,5,8),true,(117957/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(30667/200000)⟩, ⟨areaIndex (3,5,7),true,(65337/500000)⟩, ⟨areaIndex (1,2,3),true,(96947/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(52847/500000)⟩, ⟨areaIndex (1,2,4),true,(4219/40000)⟩, ⟨areaIndex (0,7,9),false,(251927/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 64, 6],⟨areaIndex (0,3,4),true,(67867/200000)⟩⟩, .regular ⟨.polynomial 13,[68, 61, 6],⟨areaIndex (0,3,5),true,(303957/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 5, 31],⟨areaIndex (0,4,7),false,(159649/250000)⟩⟩, .regular ⟨.polynomial 15,[40, 4, 29],⟨areaIndex (2,5,9),true,(78677/250000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 33, 31],⟨areaIndex (4,5,9),true,(144497/500000)⟩⟩, .support 17 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [78, 2] ⟨areaIndex (0,1,7),true,(104837/1000000)⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[50],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[32, 60, 76, 2, 30, 28],⟨areaIndex (0,5,7),false,(87333/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[33, 61, 77, 3, 8, 63],⟨areaIndex (3,4,7),true,(56789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[34, 62, 78, 4, 8, 63],⟨areaIndex (3,5,7),true,(67013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[34, 60, 75, 82, 10, 65],⟨areaIndex (3,4,8),true,(159327/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(159327/1000000)⟩, ⟨areaIndex (3,5,7),true,(67013/500000)⟩, ⟨areaIndex (3,4,7),true,(56789/500000)⟩,
   ⟨areaIndex (0,5,7),false,(87333/125000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,1,7),true,(104837/1000000)⟩, ⟨areaIndex (4,5,9),true,(144497/500000)⟩, ⟨areaIndex (2,5,9),true,(78677/250000)⟩,
   ⟨areaIndex (0,4,7),false,(159649/250000)⟩, ⟨areaIndex (0,3,5),true,(303957/1000000)⟩, ⟨areaIndex (0,3,4),true,(67867/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[9, 42, 70, 76, 75, 15],⟨areaIndex (0,8,9),true,(122077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[32, 42, 16, 78, 88, 23, 68],⟨areaIndex (1,2,7),true,(47527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[5, 42, 72, 74, 89, 23, 0],⟨areaIndex (1,2,8),true,(94963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[33, 46, 62, 64, 1, 57, 53],⟨areaIndex (2,7,8),true,(32107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[34, 47, 63, 65, 71, 56, 12],⟨areaIndex (2,8,9),true,(169811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 7, 59, 62, 2, 68, 66],⟨areaIndex (1,7,8),true,(1173/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 7, 56, 63, 93, 18, 90],⟨areaIndex (0,1,7),true,(153561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[34, 50, 56, 60, 94, 92, 91],⟨areaIndex (0,1,8),true,(119909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[34, 46, 3, 57, 36, 33],⟨areaIndex (3,8,9),false,(651139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[0, 46, 53, 54, 56, 52, 16],⟨areaIndex (4,5,7),true,(120993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[34, 49, 51, 0, 88, 41],⟨areaIndex (0,4,7),false,(120471/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[35, 50, 52, 1, 33, 32, 78],⟨areaIndex (1,2,7),true,(96731/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96731/1000000)⟩, ⟨areaIndex (0,4,7),false,(120471/200000)⟩, ⟨areaIndex (4,5,7),true,(120993/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(651139/1000000)⟩, ⟨areaIndex (0,1,8),true,(119909/1000000)⟩, ⟨areaIndex (0,1,7),true,(153561/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1173/10000)⟩, ⟨areaIndex (2,8,9),true,(169811/1000000)⟩, ⟨areaIndex (2,7,8),true,(32107/250000)⟩,
   ⟨areaIndex (1,2,8),true,(94963/1000000)⟩, ⟨areaIndex (1,2,7),true,(47527/500000)⟩, ⟨areaIndex (0,8,9),true,(122077/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 20 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [87, 47] ⟨areaIndex (1,4,9),true,(428533/1000000)⟩, .regular ⟨.polynomial 21,[6, 93, 77],⟨areaIndex (0,1,3),true,(339561/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 90, 75],⟨areaIndex (0,1,4),true,(305909/1000000)⟩⟩, .regular ⟨.polynomial 23,[94, 91, 15],⟨areaIndex (0,3,4),true,(345327/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[88, 15, 54],⟨areaIndex (0,5,9),true,(308077/1000000)⟩⟩, .regular ⟨.polynomial 25,[81, 11, 62],⟨areaIndex (1,3,8),true,(3033/10000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 14, 58],⟨areaIndex (2,5,7),true,(78607/250000)⟩⟩, .regular ⟨.polynomial 27,[20, 63, 58],⟨areaIndex (3,5,9),true,(160013/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 61, 59],⟨areaIndex (4,5,9),true,(306993/1000000)⟩⟩, .regular ⟨.polynomial 2,[108, 86, 105, 41, 57],⟨areaIndex (1,2,5),true,(6639/62500)⟩⟩,
   .regular ⟨.polynomial 29,[109, 9, 7, 89, 55],⟨areaIndex (1,2,4),true,(6489/50000)⟩⟩, .regular ⟨.polynomial 3,[1, 79, 90, 81, 49],⟨areaIndex (1,2,3),true,(97011/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(97011/1000000)⟩, ⟨areaIndex (1,2,4),true,(6489/50000)⟩, ⟨areaIndex (1,2,5),true,(6639/62500)⟩,
   ⟨areaIndex (4,5,9),true,(306993/1000000)⟩, ⟨areaIndex (3,5,9),true,(160013/500000)⟩, ⟨areaIndex (2,5,7),true,(78607/250000)⟩,
   ⟨areaIndex (1,3,8),true,(3033/10000)⟩, ⟨areaIndex (0,5,9),true,(308077/1000000)⟩, ⟨areaIndex (0,3,4),true,(345327/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(305909/1000000)⟩, ⟨areaIndex (0,1,3),true,(339561/1000000)⟩, ⟨areaIndex (1,4,9),true,(428533/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[8, 85, 100, 90, 59],⟨areaIndex (3,4,8),true,(20057/125000)⟩⟩, .regular ⟨.polynomial 6,[83, 63, 74, 5, 51],⟨areaIndex (3,5,8),true,(122931/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[101, 65, 9, 67, 50],⟨areaIndex (0,7,9),true,(148569/1000000)⟩⟩, .regular ⟨.polynomial 12,[106, 103, 2],⟨areaIndex (0,3,4),true,(43307/125000)⟩⟩,
   .regular ⟨.polynomial 13,[107, 100, 2],⟨areaIndex (0,3,5),true,(308931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[65, 93, 109, 22, 1, 95],⟨areaIndex (3,4,7),true,(57267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[66, 94, 110, 23, 1, 95],⟨areaIndex (3,5,7),true,(67347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[66, 92, 107, 23, 3, 97],⟨areaIndex (3,4,8),true,(160669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[21, 74, 102, 108, 107, 5],⟨areaIndex (0,8,9),true,(130087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[22, 75, 103, 109, 120, 10, 21],⟨areaIndex (1,2,8),true,(49627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[38, 4, 88, 91, 0, 16, 95],⟨areaIndex (1,7,8),true,(121119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[40, 4, 16, 92, 122, 21, 119],⟨areaIndex (0,1,7),true,(89237/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(89237/500000)⟩, ⟨areaIndex (1,7,8),true,(121119/1000000)⟩, ⟨areaIndex (1,2,8),true,(49627/500000)⟩,
   ⟨areaIndex (0,8,9),true,(130087/1000000)⟩, ⟨areaIndex (3,4,8),true,(160669/1000000)⟩, ⟨areaIndex (3,5,7),true,(67347/500000)⟩,
   ⟨areaIndex (3,4,7),true,(57267/500000)⟩, ⟨areaIndex (0,3,5),true,(308931/1000000)⟩, ⟨areaIndex (0,3,4),true,(43307/125000)⟩,
   ⟨areaIndex (0,7,9),true,(148569/1000000)⟩, ⟨areaIndex (3,5,8),true,(122931/1000000)⟩, ⟨areaIndex (3,4,8),true,(20057/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[63, 79, 85, 89, 123, 21, 120],⟨areaIndex (0,1,8),true,(61901/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[28, 74, 81, 82, 84, 80, 16],⟨areaIndex (4,5,7),true,(123563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[62, 77, 79, 0, 15, 16, 105],⟨areaIndex (1,2,7),true,(100413/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 115, 100],⟨areaIndex (0,1,4),true,(154901/500000)⟩⟩,
   .regular ⟨.polynomial 23,[119, 116, 8],⟨areaIndex (0,3,4),true,(346669/1000000)⟩⟩, .regular ⟨.polynomial 24,[113, 8, 79],⟨areaIndex (0,5,9),true,(316087/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[106, 7, 87],⟨areaIndex (1,3,8),true,(307119/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 84, 82],⟨areaIndex (4,5,9),true,(309563/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[131, 109, 128, 20, 80],⟨areaIndex (1,2,5),true,(106233/1000000)⟩⟩, .regular ⟨.polynomial 29,[132, 32, 5, 112, 78],⟨areaIndex (1,2,4),true,(32617/250000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 107, 122, 112, 81],⟨areaIndex (3,4,8),true,(160709/1000000)⟩⟩, .regular ⟨.polynomial 8,[122, 86, 5, 88, 71],⟨areaIndex (0,7,9),true,(37439/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(37439/250000)⟩, ⟨areaIndex (3,4,8),true,(160709/1000000)⟩, ⟨areaIndex (1,2,4),true,(32617/250000)⟩,
   ⟨areaIndex (1,2,5),true,(106233/1000000)⟩, ⟨areaIndex (4,5,9),true,(309563/1000000)⟩, ⟨areaIndex (1,3,8),true,(307119/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(316087/1000000)⟩, ⟨areaIndex (0,3,4),true,(346669/1000000)⟩, ⟨areaIndex (0,1,4),true,(154901/500000)⟩,
   ⟨areaIndex (1,2,7),true,(100413/1000000)⟩, ⟨areaIndex (4,5,7),true,(123563/1000000)⟩, ⟨areaIndex (0,1,8),true,(61901/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[127, 124, 1],⟨areaIndex (0,3,4),true,(346709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[85, 113, 129, 13, 0, 115],⟨areaIndex (3,4,7),true,(14321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[85, 111, 126, 13, 1, 116],⟨areaIndex (3,4,8),true,(160717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[40, 93, 121, 127, 126, 3],⟨areaIndex (0,8,9),true,(13027/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[41, 94, 122, 128, 139, 6, 13],⟨areaIndex (1,2,8),true,(99929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[57, 3, 107, 110, 0, 10, 114],⟨areaIndex (1,7,8),true,(121719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[81, 97, 103, 107, 141, 14, 138],⟨areaIndex (0,1,8),true,(24873/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[46, 92, 99, 100, 102, 98, 11],⟨areaIndex (4,5,7),true,(12393/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[80, 95, 97, 0, 10, 11, 123],⟨areaIndex (1,2,7),true,(100517/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 133, 118],⟨areaIndex (0,1,4),true,(62073/200000)⟩⟩,
   .regular ⟨.polynomial 23,[137, 134, 7],⟨areaIndex (0,3,4),true,(346717/1000000)⟩⟩, .regular ⟨.polynomial 24,[131, 7, 97],⟨areaIndex (0,5,9),true,(31627/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(31627/100000)⟩, ⟨areaIndex (0,3,4),true,(346717/1000000)⟩, ⟨areaIndex (0,1,4),true,(62073/200000)⟩,
   ⟨areaIndex (1,2,7),true,(100517/1000000)⟩, ⟨areaIndex (4,5,7),true,(12393/100000)⟩, ⟨areaIndex (0,1,8),true,(24873/200000)⟩,
   ⟨areaIndex (1,7,8),true,(121719/1000000)⟩, ⟨areaIndex (1,2,8),true,(99929/1000000)⟩, ⟨areaIndex (0,8,9),true,(13027/100000)⟩,
   ⟨areaIndex (3,4,8),true,(160717/1000000)⟩, ⟨areaIndex (3,4,7),true,(14321/125000)⟩, ⟨areaIndex (0,3,4),true,(346709/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[124, 6, 105],⟨areaIndex (1,3,8),true,(307719/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 102, 100],⟨areaIndex (4,5,9),true,(30993/100000)⟩⟩,
   .regular ⟨.polynomial 29,[149, 49, 4, 129, 95],⟨areaIndex (1,2,4),true,(16321/125000)⟩⟩, .regular ⟨.polynomial 30,[4, 127, 143, 129, 99],⟨areaIndex (3,4,7),true,(114569/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[139, 103, 4, 105, 88],⟨areaIndex (0,7,9),true,(18723/125000)⟩⟩, .regular ⟨.polynomial 31,[145, 0, 109],⟨areaIndex (0,3,9),true,(41973/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[55, 108, 136, 142, 153, 3, 9],⟨areaIndex (1,2,8),true,(2499/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[71, 3, 121, 124, 0, 6, 128],⟨areaIndex (1,7,8),true,(60901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[95, 111, 117, 121, 155, 10, 152],⟨areaIndex (0,1,8),true,(124447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[60, 106, 113, 114, 116, 112, 7],⟨areaIndex (4,5,7),true,(123983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[94, 109, 111, 0, 7, 25, 137],⟨areaIndex (1,2,7),true,(100531/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 147, 132],⟨areaIndex (0,1,4),true,(310447/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(310447/1000000)⟩, ⟨areaIndex (1,2,7),true,(100531/1000000)⟩, ⟨areaIndex (4,5,7),true,(123983/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(124447/1000000)⟩, ⟨areaIndex (1,7,8),true,(60901/500000)⟩, ⟨areaIndex (1,2,8),true,(2499/25000)⟩,
   ⟨areaIndex (0,3,9),true,(41973/125000)⟩, ⟨areaIndex (0,7,9),true,(18723/125000)⟩, ⟨areaIndex (3,4,7),true,(114569/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16321/125000)⟩, ⟨areaIndex (4,5,9),true,(30993/100000)⟩, ⟨areaIndex (1,3,8),true,(307719/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[136, 4, 117],⟨areaIndex (1,3,8),true,(153901/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 114, 112],⟨areaIndex (4,5,9),true,(309983/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[161, 61, 2, 141, 107],⟨areaIndex (1,2,4),true,(65291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[64, 117, 145, 151, 162, 0, 4],⟨areaIndex (1,2,8),true,(19993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[80, 12, 130, 133, 0, 3, 137],⟨areaIndex (1,7,8),true,(121813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[104, 120, 126, 130, 164, 5, 161],⟨areaIndex (0,1,8),true,(62229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[69, 115, 122, 123, 125, 121, 4],⟨areaIndex (4,5,7),true,(12399/100000)⟩⟩, .regular ⟨.polynomial 22,[1, 155, 140],⟨areaIndex (0,1,4),true,(155229/500000)⟩⟩,
   .regular ⟨.polynomial 25,[144, 3, 125],⟨areaIndex (1,3,8),true,(307813/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 122, 120],⟨areaIndex (4,5,9),true,(30999/100000)⟩⟩,
   .regular ⟨.polynomial 29,[169, 69, 2, 149, 115],⟨areaIndex (1,2,4),true,(16323/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[87, 19, 137, 140, 7, 2, 144],⟨areaIndex (1,7,8),true,(60907/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(60907/500000)⟩, ⟨areaIndex (1,2,4),true,(16323/125000)⟩, ⟨areaIndex (4,5,9),true,(30999/100000)⟩,
   ⟨areaIndex (1,3,8),true,(307813/1000000)⟩, ⟨areaIndex (0,1,4),true,(155229/500000)⟩, ⟨areaIndex (4,5,7),true,(12399/100000)⟩,
   ⟨areaIndex (0,1,8),true,(62229/500000)⟩, ⟨areaIndex (1,7,8),true,(121813/1000000)⟩, ⟨areaIndex (1,2,8),true,(19993/200000)⟩,
   ⟨areaIndex (1,2,4),true,(65291/500000)⟩, ⟨areaIndex (4,5,9),true,(309983/1000000)⟩, ⟨areaIndex (1,3,8),true,(153901/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[111, 127, 133, 137, 171, 4, 168],⟨areaIndex (0,1,8),true,(6223/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[76, 122, 129, 130, 132, 128, 3],⟨areaIndex (4,5,7),true,(123991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[110, 125, 127, 0, 3, 41, 153],⟨areaIndex (1,2,7),true,(50267/500000)⟩⟩, .regular ⟨.polynomial 22,[2, 163, 148],⟨areaIndex (0,1,4),true,(15523/50000)⟩⟩,
   .regular ⟨.polynomial 25,[152, 4, 133],⟨areaIndex (1,3,8),true,(153907/500000)⟩⟩, .regular ⟨.polynomial 29,[176, 76, 1, 156, 122],⟨areaIndex (1,2,4),true,(26117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[79, 132, 160, 166, 177, 0, 3],⟨areaIndex (1,2,8),true,(49983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[95, 27, 145, 148, 0, 2, 152],⟨areaIndex (1,7,8),true,(24363/200000)⟩⟩,
   .regular ⟨.polynomial 32,[151, 0, 132],⟨areaIndex (1,5,7),true,(61563/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(61563/200000)⟩, ⟨areaIndex (1,7,8),true,(24363/200000)⟩, ⟨areaIndex (1,2,8),true,(49983/500000)⟩,
   ⟨areaIndex (1,2,4),true,(26117/200000)⟩, ⟨areaIndex (1,3,8),true,(153907/500000)⟩, ⟨areaIndex (0,1,4),true,(15523/50000)⟩,
   ⟨areaIndex (1,2,7),true,(50267/500000)⟩, ⟨areaIndex (4,5,7),true,(123991/1000000)⟩, ⟨areaIndex (0,1,8),true,(6223/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(15523/50000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(41973/125000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(18723/125000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(61563/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplStage1
