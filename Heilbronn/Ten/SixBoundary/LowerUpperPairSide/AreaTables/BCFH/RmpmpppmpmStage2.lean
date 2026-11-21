module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpppmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(695457/1000000)), ((21139/200000),(4139/8000)), ((133341/250000),(881577/1000000)), ((500449/1000000),(907/1000)), ((133341/250000),(881577/1000000)), ((107737/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((286667/1000000),(729199/1000000)), ((153153/1000000),(579033/1000000)), ((10007/62500),(366097/500000)), ((4911/12500),(892119/1000000)), ((71/100),(1)), ((119863/1000000),(306871/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(99247986011/125000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(237599287/250000000)⟩,
   ⟨areaIndex (1,4,9),false,(843043310653/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(680278476619/1000000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84643266087/125000000000)⟩, ⟨areaIndex (0,2,9),false,(32593658037/50000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(881948443311/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(27472805323/40000000000)⟩,
   ⟨areaIndex (0,1,5),false,(3642887043/8000000000)⟩, ⟨areaIndex (0,1,4),false,(385330915157/500000000000)⟩, ⟨areaIndex (0,1,3),false,(6439232477/8000000000)⟩,
   ⟨areaIndex (0,1,2),false,(269796284037/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(40356733913/125000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (99247986011/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237599287/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (843043310653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (680278476619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84643266087/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (32593658037/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881948443311/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (27472805323/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (3642887043/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (385330915157/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (6439232477/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (269796284037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (40356733913/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 1 2 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 1 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms27 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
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

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,8) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 7 2 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 7 2 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 9 0 2 3 4

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,1,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,4,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (2,4,5) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation61 : Relation := .fan (0,1,4) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def terms64 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation65 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 7 0 1 3 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,2,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 7 9 0 1 3 4

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,2,3,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def terms70 : SignedPoly := [((-1),[(2,3,9),(3,4,9)]), ((3568321/1000000),[(2,3,9)]), ((-3568321/1000000),[(2,4,9)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 0) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .fan (4,5,7) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,2,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,4,7,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,4,5,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,5,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,7,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (2,3,5,7)

def clause80 : Clause := [(relation80.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 54, 34],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 44, 26],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[69, 58, 67, 64, 18],⟨areaIndex (0,2,5),true,(94971/1000000)⟩⟩, .regular ⟨.polynomial 3,[70, 38, 0, 52, 15],⟨areaIndex (1,2,5),true,(25817/250000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 34, 65, 38, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 41, 52, 42, 5],⟨areaIndex (1,2,3),true,(11673/125000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 30, 64, 42, 8],⟨areaIndex (0,3,9),true,(61039/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 32, 50, 44, 11],⟨areaIndex (2,3,8),true,(204319/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 32, 53, 44, 10],⟨areaIndex (1,3,9),true,(23831/250000)⟩⟩, .regular ⟨.polynomial 9,[5, 34, 54, 41, 11],⟨areaIndex (1,5,8),true,(53459/250000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 35, 42, 38, 12],⟨areaIndex (4,5,8),true,(95211/1000000)⟩⟩, .regular ⟨.polynomial 11,[36, 78, 43, 77, 3, 76, 13],⟨areaIndex (0,1,8),true,(110997/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(110997/1000000)⟩, ⟨areaIndex (4,5,8),true,(95211/1000000)⟩, ⟨areaIndex (1,5,8),true,(53459/250000)⟩,
   ⟨areaIndex (1,3,9),true,(23831/250000)⟩, ⟨areaIndex (2,3,8),true,(204319/1000000)⟩, ⟨areaIndex (0,3,9),true,(61039/500000)⟩,
   ⟨areaIndex (1,2,3),true,(11673/125000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(25817/250000)⟩,
   ⟨areaIndex (0,2,5),true,(94971/1000000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 74, 43, 71, 48, 68, 14],⟨areaIndex (0,4,9),true,(58947/200000)⟩⟩, .regular ⟨.polynomial 13,[50, 63, 37, 74, 49, 66, 13],⟨areaIndex (0,3,7),true,(124861/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 64, 56, 7, 58, 1, 28],⟨areaIndex (3,4,7),true,(94217/1000000)⟩⟩, .regular ⟨.polynomial 15,[60, 45, 40, 63, 58, 48, 13],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 36, 44, 46, 53, 38, 17],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 17,[62, 67, 75, 56, 82, 40, 34],⟨areaIndex (5,7,9),true,(123167/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 60, 13],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 19,[63, 61, 4],⟨areaIndex (1,3,4),true,(280217/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 60, 3],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩, .regular ⟨.polynomial 21,[54, 50, 3],⟨areaIndex (2,5,9),true,(309167/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 44, 42],⟨areaIndex (4,5,7),true,(281211/1000000)⟩⟩, .regular ⟨.polynomial 23,[82],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(281211/1000000)⟩, ⟨areaIndex (2,5,9),true,(309167/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (1,3,4),true,(280217/1000000)⟩, ⟨areaIndex (1,2,4),true,(291223/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(123167/1000000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(94217/1000000)⟩, ⟨areaIndex (0,3,7),true,(124861/1000000)⟩, ⟨areaIndex (0,4,9),true,(58947/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (0,1,4),false,(719783/1000000)⟩⟩, .regular ⟨.polynomial 25,[60],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(690833/1000000)⟩⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [8, 32] ⟨areaIndex (1,2,3),true,(24391/250000)⟩,
   .regular ⟨.polynomial 28,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[65],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 75, 17, 95, 91, 78, 67],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[7, 73, 86, 20, 99, 44],⟨areaIndex (0,2,8),false,(80219/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 74, 87, 21, 95, 14],⟨areaIndex (2,4,8),true,(1989/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 75, 88, 22, 27, 25, 60],⟨areaIndex (3,8,9),true,(97057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[49, 74, 85, 99, 94, 15, 61],⟨areaIndex (3,4,7),true,(8971/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(8971/62500)⟩, ⟨areaIndex (3,8,9),true,(97057/1000000)⟩, ⟨areaIndex (2,4,8),true,(1989/15625)⟩,
   ⟨areaIndex (0,2,8),false,(80219/125000)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),true,(24391/250000)⟩,
   ⟨areaIndex (4,5,9),false,(690833/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(719783/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[50, 75, 86, 100, 93, 15, 1],⟨areaIndex (3,7,8),true,(4763/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[4, 67, 88, 98, 99, 3],⟨areaIndex (2,4,7),true,(59509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[48, 6, 88, 99, 90, 70, 57],⟨areaIndex (5,7,8),true,(23907/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[48, 66, 93, 96, 15, 44],⟨areaIndex (1,3,8),false,(123277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[44, 65, 30, 19, 44],⟨areaIndex (1,5,8),false,(76957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[45, 66, 31, 20, 13, 78],⟨areaIndex (2,3,8),true,(103237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[46, 67, 32, 21, 38, 13],⟨areaIndex (2,5,8),false,(138561/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 6, 83, 87, 108, 101, 95],⟨areaIndex (0,5,7),true,(121063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[15, 69, 76, 2, 41, 102],⟨areaIndex (0,5,8),true,(2389/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[16, 70, 77, 3, 17, 49],⟨areaIndex (1,3,8),false,(114811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[17, 71, 78, 4, 17],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[18, 72, 79, 5, 82, 75],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(114811/200000)⟩,
   ⟨areaIndex (0,5,8),true,(2389/25000)⟩, ⟨areaIndex (0,5,7),true,(121063/1000000)⟩, ⟨areaIndex (2,5,8),false,(138561/250000)⟩,
   ⟨areaIndex (2,3,8),true,(103237/500000)⟩, ⟨areaIndex (1,5,8),false,(76957/125000)⟩, ⟨areaIndex (1,3,8),false,(123277/200000)⟩,
   ⟨areaIndex (5,7,8),true,(23907/200000)⟩, ⟨areaIndex (2,4,7),true,(59509/500000)⟩, ⟨areaIndex (3,7,8),true,(4763/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[49, 25, 81, 10, 17, 18],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[50, 1, 81, 15, 18, 19],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[51, 2, 82, 16, 86, 76, 74],⟨areaIndex (3,8,9),true,(119857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[52, 3, 83, 17, 52],⟨areaIndex (4,5,8),false,(475281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 82, 85, 87, 18],⟨areaIndex (2,4,7),true,(13781/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 14, 83, 86, 89, 77, 2],⟨areaIndex (3,7,9),true,(32179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[11, 15, 84, 87, 55, 2],⟨areaIndex (4,5,7),false,(665477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 16, 77, 7, 81, 79, 1],⟨areaIndex (3,8,9),true,(124347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[29, 75, 77, 8, 111, 12, 106],⟨areaIndex (0,7,8),true,(121817/1000000)⟩⟩, .regular ⟨.polynomial 30,[97, 18],⟨areaIndex (1,3,5),true,(143877/200000)⟩⟩,
   .regular ⟨.polynomial 31,[88, 21],⟨areaIndex (2,3,5),true,(28757/40000)⟩⟩, .regular ⟨.polynomial 32,[120, 2, 89],⟨areaIndex (0,2,8),true,(307817/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(307817/1000000)⟩, ⟨areaIndex (2,3,5),true,(28757/40000)⟩, ⟨areaIndex (1,3,5),true,(143877/200000)⟩,
   ⟨areaIndex (0,7,8),true,(121817/1000000)⟩, ⟨areaIndex (3,8,9),true,(124347/1000000)⟩, ⟨areaIndex (4,5,7),false,(665477/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(32179/250000)⟩, ⟨areaIndex (2,4,7),true,(13781/100000)⟩, ⟨areaIndex (4,5,8),false,(475281/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(119857/1000000)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩, ⟨areaIndex (3,4,7),false,(6843/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[121, 110, 28],⟨areaIndex (0,2,9),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 34,[118, 16, 86],⟨areaIndex (0,3,5),true,(7039/25000)⟩⟩,
   .regular ⟨.polynomial 35,[116, 5, 84],⟨areaIndex (0,4,7),true,(307817/1000000)⟩⟩, .regular ⟨.polynomial 36,[111, 105, 10],⟨areaIndex (1,2,4),true,(32381/100000)⟩⟩,
   .regular ⟨.polynomial 37,[108, 106, 28],⟨areaIndex (1,3,4),true,(5149/15625)⟩⟩, .regular ⟨.polynomial 38,[109, 105, 28],⟨areaIndex (1,3,8),true,(12203/40000)⟩⟩,
   .regular ⟨.polynomial 39,[99, 96, 27],⟨areaIndex (2,5,8),true,(61107/200000)⟩⟩, .regular ⟨.polynomial 40,[100, 35, 49],⟨areaIndex (2,5,9),true,(166579/500000)⟩⟩,
   .regular ⟨.polynomial 41,[93, 12, 87],⟨areaIndex (3,5,9),true,(310347/1000000)⟩⟩, .regular ⟨.polynomial 2,[136, 125, 134, 131, 44],⟨areaIndex (0,2,5),true,(25421/250000)⟩⟩,
   .regular ⟨.polynomial 3,[137, 105, 0, 6, 82],⟨areaIndex (1,2,5),true,(110561/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 107, 118, 109, 45],⟨areaIndex (1,2,3),true,(33601/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(33601/250000)⟩, ⟨areaIndex (1,2,5),true,(110561/1000000)⟩, ⟨areaIndex (0,2,5),true,(25421/250000)⟩,
   ⟨areaIndex (3,5,9),true,(310347/1000000)⟩, ⟨areaIndex (2,5,9),true,(166579/500000)⟩, ⟨areaIndex (2,5,8),true,(61107/200000)⟩,
   ⟨areaIndex (1,3,8),true,(12203/40000)⟩, ⟨areaIndex (1,3,4),true,(5149/15625)⟩, ⟨areaIndex (1,2,4),true,(32381/100000)⟩,
   ⟨areaIndex (0,4,7),true,(307817/1000000)⟩, ⟨areaIndex (0,3,5),true,(7039/25000)⟩, ⟨areaIndex (0,2,9),true,(302991/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[110, 4, 108, 107, 43],⟨areaIndex (2,4,9),true,(57329/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 98, 7, 14, 77],⟨areaIndex (2,3,8),true,(117063/500000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 99, 16, 7, 45],⟨areaIndex (1,5,8),true,(25367/100000)⟩⟩, .regular ⟨.polynomial 10,[110, 100, 8, 103, 46],⟨areaIndex (4,5,8),true,(12811/125000)⟩⟩,
   .regular ⟨.polynomial 44,[62, 118, 13, 120, 27],⟨areaIndex (0,1,7),true,(2297/15625)⟩⟩, .regular ⟨.polynomial 45,[121, 24, 119, 61, 28],⟨areaIndex (1,2,7),true,(101311/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[135, 119, 132, 12, 28],⟨areaIndex (0,1,8),true,(177/1000)⟩⟩, .regular ⟨.polynomial 47,[19, 104, 136, 12, 32],⟨areaIndex (0,5,8),true,(5331/50000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 142, 12, 139, 116, 136, 51],⟨areaIndex (0,4,9),true,(174741/500000)⟩⟩, .regular ⟨.polynomial 48,[119, 131, 107, 142, 117, 18, 55],⟨areaIndex (0,3,7),true,(9863/62500)⟩⟩,
   .regular ⟨.polynomial 49,[108, 4, 9, 126, 118, 124, 51],⟨areaIndex (1,7,9),true,(46951/500000)⟩⟩, .regular ⟨.polynomial 15,[25, 113, 108, 5, 17, 116, 42],⟨areaIndex (2,3,7),true,(170057/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(170057/1000000)⟩, ⟨areaIndex (1,7,9),true,(46951/500000)⟩, ⟨areaIndex (0,3,7),true,(9863/62500)⟩,
   ⟨areaIndex (0,4,9),true,(174741/500000)⟩, ⟨areaIndex (0,5,8),true,(5331/50000)⟩, ⟨areaIndex (0,1,8),true,(177/1000)⟩,
   ⟨areaIndex (1,2,7),true,(101311/1000000)⟩, ⟨areaIndex (0,1,7),true,(2297/15625)⟩, ⟨areaIndex (4,5,8),true,(12811/125000)⟩,
   ⟨areaIndex (1,5,8),true,(25367/100000)⟩, ⟨areaIndex (2,3,8),true,(117063/500000)⟩, ⟨areaIndex (2,4,9),true,(57329/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[26, 134, 22, 1, 149, 30, 60],⟨areaIndex (5,7,9),true,(9129/62500)⟩⟩, .regular ⟨.polynomial 50,[123, 135, 144, 53, 147, 31, 98],⟨areaIndex (4,7,9),true,(75391/500000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 4, 130],⟨areaIndex (0,1,3),true,(49727/125000)⟩⟩, .regular ⟨.polynomial 52,[144, 7, 112],⟨areaIndex (0,3,5),true,(14631/50000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 130, 35],⟨areaIndex (1,2,4),true,(332121/1000000)⟩⟩, .regular ⟨.polynomial 53,[93, 23, 114],⟨areaIndex (1,5,8),false,(18503/31250)⟩⟩,
   .regular ⟨.polynomial 54,[132, 7, 4],⟨areaIndex (1,4,9),true,(84421/250000)⟩⟩, .regular ⟨.polynomial 55,[62, 24, 116],⟨areaIndex (2,3,8),false,(101693/200000)⟩⟩,
   .regular ⟨.polynomial 21,[125, 60, 7],⟨areaIndex (2,5,9),true,(71211/200000)⟩⟩, .regular ⟨.polynomial 22,[17, 115, 54],⟨areaIndex (4,5,7),true,(315023/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[29],⟨areaIndex (0,1,4),false,(10476/15625)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(128789/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(128789/200000)⟩, ⟨areaIndex (0,1,4),false,(10476/15625)⟩, ⟨areaIndex (4,5,7),true,(315023/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(71211/200000)⟩, ⟨areaIndex (2,3,8),false,(101693/200000)⟩, ⟨areaIndex (1,4,9),true,(84421/250000)⟩,
   ⟨areaIndex (1,5,8),false,(18503/31250)⟩, ⟨areaIndex (1,2,4),true,(332121/1000000)⟩, ⟨areaIndex (0,3,5),true,(14631/50000)⟩,
   ⟨areaIndex (0,1,3),true,(49727/125000)⟩, ⟨areaIndex (4,7,9),true,(75391/500000)⟩, ⟨areaIndex (5,7,9),true,(9129/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 56,[24],⟨areaIndex (1,2,5),true,(33601/250000)⟩⟩, .regular ⟨.polynomial 28,[38],⟨areaIndex (3,4,5),false,(11243/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[74, 142, 16, 21, 37, 145, 134],⟨areaIndex (2,7,9),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 140, 153, 20, 161, 10],⟨areaIndex (2,4,8),true,(142333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[5, 141, 154, 21, 19, 9],⟨areaIndex (4,8,9),true,(23829/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[115, 18, 151, 24, 160, 36, 127],⟨areaIndex (3,4,7),true,(75229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[116, 19, 152, 25, 159, 36, 46],⟨areaIndex (3,7,8),true,(5137/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[113, 4, 153, 164, 23, 36, 122],⟨areaIndex (5,7,8),true,(12583/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[108, 129, 29, 38, 7, 75],⟨areaIndex (2,5,8),false,(529739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 2, 145, 149, 170, 17, 25],⟨areaIndex (0,5,7),true,(63773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[77, 131, 39, 32, 173, 19, 171],⟨areaIndex (0,1,8),true,(195681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[78, 132, 40, 33, 37, 19],⟨areaIndex (0,5,8),true,(108999/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108999/1000000)⟩, ⟨areaIndex (0,1,8),true,(195681/1000000)⟩, ⟨areaIndex (0,5,7),true,(63773/500000)⟩,
   ⟨areaIndex (2,5,8),false,(529739/1000000)⟩, ⟨areaIndex (5,7,8),true,(12583/100000)⟩, ⟨areaIndex (3,7,8),true,(5137/40000)⟩,
   ⟨areaIndex (3,4,7),true,(75229/500000)⟩, ⟨areaIndex (4,8,9),true,(23829/250000)⟩, ⟨areaIndex (2,4,8),true,(142333/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60043/500000)⟩, ⟨areaIndex (3,4,5),false,(11243/40000)⟩, ⟨areaIndex (1,2,5),true,(33601/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[79, 133, 41, 34, 36, 112],⟨areaIndex (1,3,8),false,(54131/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[110, 15, 142, 56, 78, 11],⟨areaIndex (3,4,7),false,(269823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[111, 34, 43, 10, 146, 136, 41],⟨areaIndex (3,8,9),true,(128091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[112, 35, 44, 11, 112],⟨areaIndex (4,5,8),false,(433709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 8, 142, 145, 147, 12],⟨areaIndex (2,4,7),true,(5873/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 9, 143, 146, 149, 44, 2],⟨areaIndex (3,7,9),true,(137317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 10, 144, 147, 115, 2],⟨areaIndex (4,5,7),false,(648183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 11, 137, 39, 141, 46, 1],⟨areaIndex (3,8,9),true,(131191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 135, 15, 40, 53, 10, 166],⟨areaIndex (0,7,8),true,(129137/1000000)⟩⟩, .regular ⟨.polynomial 30,[157, 13],⟨areaIndex (1,3,5),true,(9071/12500)⟩⟩,
   .regular ⟨.polynomial 31,[148, 15],⟨areaIndex (2,3,5),true,(29131/40000)⟩⟩, .regular ⟨.polynomial 32,[180, 2, 149],⟨areaIndex (0,2,8),true,(315137/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(315137/1000000)⟩, ⟨areaIndex (2,3,5),true,(29131/40000)⟩, ⟨areaIndex (1,3,5),true,(9071/12500)⟩,
   ⟨areaIndex (0,7,8),true,(129137/1000000)⟩, ⟨areaIndex (3,8,9),true,(131191/1000000)⟩, ⟨areaIndex (4,5,7),false,(648183/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(137317/1000000)⟩, ⟨areaIndex (2,4,7),true,(5873/40000)⟩, ⟨areaIndex (4,5,8),false,(433709/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(128091/1000000)⟩, ⟨areaIndex (3,4,7),false,(269823/1000000)⟩, ⟨areaIndex (1,3,8),false,(54131/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[181, 170, 21],⟨areaIndex (0,2,9),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 34,[178, 13, 146],⟨areaIndex (0,3,5),true,(294999/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[176, 5, 144],⟨areaIndex (0,4,7),true,(315137/1000000)⟩⟩, .regular ⟨.polynomial 36,[45, 165, 10],⟨areaIndex (1,2,4),true,(21321/62500)⟩⟩,
   .regular ⟨.polynomial 37,[168, 166, 22],⟨areaIndex (1,3,4),true,(168229/500000)⟩⟩, .regular ⟨.polynomial 38,[169, 165, 22],⟨areaIndex (1,3,8),true,(12577/40000)⟩⟩,
   .regular ⟨.polynomial 57,[127, 13, 159],⟨areaIndex (4,5,7),false,(80219/125000)⟩⟩, .regular ⟨.polynomial 39,[160, 157, 23],⟨areaIndex (2,5,8),true,(31183/100000)⟩⟩,
   .regular ⟨.polynomial 40,[161, 29, 43],⟨areaIndex (2,5,9),true,(7183/20000)⟩⟩, .regular ⟨.polynomial 41,[154, 13, 148],⟨areaIndex (3,5,9),true,(317191/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 166, 177, 168, 104],⟨areaIndex (1,2,3),true,(139669/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 156, 5, 12, 135],⟨areaIndex (2,3,8),true,(244379/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(244379/1000000)⟩, ⟨areaIndex (1,2,3),true,(139669/1000000)⟩, ⟨areaIndex (3,5,9),true,(317191/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(7183/20000)⟩, ⟨areaIndex (2,5,8),true,(31183/100000)⟩, ⟨areaIndex (4,5,7),false,(80219/125000)⟩,
   ⟨areaIndex (1,3,8),true,(12577/40000)⟩, ⟨areaIndex (1,3,4),true,(168229/500000)⟩, ⟨areaIndex (1,2,4),true,(21321/62500)⟩,
   ⟨areaIndex (0,4,7),true,(315137/1000000)⟩, ⟨areaIndex (0,3,5),true,(294999/1000000)⟩, ⟨areaIndex (0,2,9),true,(153043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[35, 157, 14, 4, 103],⟨areaIndex (1,5,8),true,(32909/125000)⟩⟩, .regular ⟨.polynomial 10,[168, 158, 5, 161, 104],⟨areaIndex (4,5,8),true,(103133/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[52, 176, 11, 178, 24],⟨areaIndex (0,1,7),true,(16301/100000)⟩⟩, .regular ⟨.polynomial 45,[179, 22, 177, 51, 25],⟨areaIndex (1,2,7),true,(109219/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[180, 50, 178, 22, 26],⟨areaIndex (1,7,9),true,(99299/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 162, 194, 9, 45],⟨areaIndex (0,5,8),true,(57337/500000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 200, 9, 197, 174, 194, 109],⟨areaIndex (0,4,9),true,(181357/500000)⟩⟩, .regular ⟨.polynomial 48,[177, 189, 165, 200, 175, 16, 113],⟨areaIndex (0,3,7),true,(5001/31250)⟩⟩,
   .regular ⟨.polynomial 15,[22, 170, 165, 4, 14, 173, 50],⟨areaIndex (2,3,7),true,(180523/1000000)⟩⟩, .regular ⟨.polynomial 17,[23, 191, 19, 4, 206, 27, 117],⟨areaIndex (5,7,9),true,(18993/125000)⟩⟩,
   .regular ⟨.polynomial 50,[180, 192, 201, 43, 204, 28, 155],⟨areaIndex (4,7,9),true,(15853/100000)⟩⟩, .regular ⟨.polynomial 51,[8, 3, 187],⟨areaIndex (0,1,3),true,(208021/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(208021/500000)⟩, ⟨areaIndex (4,7,9),true,(15853/100000)⟩, ⟨areaIndex (5,7,9),true,(18993/125000)⟩,
   ⟨areaIndex (2,3,7),true,(180523/1000000)⟩, ⟨areaIndex (0,3,7),true,(5001/31250)⟩, ⟨areaIndex (0,4,9),true,(181357/500000)⟩,
   ⟨areaIndex (0,5,8),true,(57337/500000)⟩, ⟨areaIndex (1,7,9),true,(99299/1000000)⟩, ⟨areaIndex (1,2,7),true,(109219/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(16301/100000)⟩, ⟨areaIndex (4,5,8),true,(103133/1000000)⟩, ⟨areaIndex (1,5,8),true,(32909/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[201, 6, 169],⟨areaIndex (0,3,5),true,(150337/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 187, 32],⟨areaIndex (1,2,4),true,(87261/250000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 186, 176],⟨areaIndex (1,2,8),true,(295219/1000000)⟩⟩, .regular ⟨.polynomial 53,[151, 21, 172],⟨areaIndex (1,5,8),false,(291373/500000)⟩⟩,
   .regular ⟨.polynomial 54,[190, 11, 5],⟨areaIndex (1,4,9),true,(350829/1000000)⟩⟩, .regular ⟨.polynomial 55,[120, 21, 174],⟨areaIndex (2,3,8),false,(50217/100000)⟩⟩,
   .regular ⟨.polynomial 21,[183, 51, 8],⟨areaIndex (2,5,9),true,(36503/100000)⟩⟩, .regular ⟨.polynomial 24,[26],⟨areaIndex (0,1,4),false,(331771/500000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (4,5,9),false,(63497/100000)⟩⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [6, 48] ⟨areaIndex (1,2,5),true,(71173/500000)⟩,
   .regular ⟨.polynomial 28,[35],⟨areaIndex (3,4,5),false,(10869/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[131, 199, 15, 20, 34, 202, 191],⟨areaIndex (2,7,9),true,(24097/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(24097/200000)⟩, ⟨areaIndex (3,4,5),false,(10869/40000)⟩, ⟨areaIndex (1,2,5),true,(71173/500000)⟩,
   ⟨areaIndex (4,5,9),false,(63497/100000)⟩, ⟨areaIndex (0,1,4),false,(331771/500000)⟩, ⟨areaIndex (2,5,9),true,(36503/100000)⟩,
   ⟨areaIndex (2,3,8),false,(50217/100000)⟩, ⟨areaIndex (1,4,9),true,(350829/1000000)⟩, ⟨areaIndex (1,5,8),false,(291373/500000)⟩,
   ⟨areaIndex (1,2,8),true,(295219/1000000)⟩, ⟨areaIndex (1,2,4),true,(87261/250000)⟩, ⟨areaIndex (0,3,5),true,(150337/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 197, 210, 49, 218, 10],⟨areaIndex (2,4,8),true,(146189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[5, 198, 211, 50, 18, 8],⟨areaIndex (4,8,9),true,(100007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[172, 21, 208, 23, 217, 33, 184],⟨areaIndex (3,4,7),true,(152857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[173, 22, 209, 24, 216, 33, 43],⟨areaIndex (3,7,8),true,(66023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[170, 4, 210, 221, 15, 41, 30],⟨areaIndex (3,5,7),true,(182017/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[171, 5, 211, 222, 23, 33, 180],⟨areaIndex (5,7,8),true,(5129/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[166, 187, 29, 36, 8, 133],⟨areaIndex (2,5,8),false,(130107/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[54, 3, 203, 207, 228, 18, 25],⟨areaIndex (0,5,7),true,(132403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[135, 3, 197, 23, 133, 9],⟨areaIndex (3,4,7),false,(267803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[136, 190, 37, 33, 232, 21, 230],⟨areaIndex (0,1,8),true,(204063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[137, 191, 38, 34, 35, 170],⟨areaIndex (1,3,8),false,(266949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 5, 197, 200, 202, 10],⟨areaIndex (2,4,7),true,(7507/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(7507/50000)⟩, ⟨areaIndex (1,3,8),false,(266949/500000)⟩, ⟨areaIndex (0,1,8),true,(204063/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(267803/1000000)⟩, ⟨areaIndex (0,5,7),true,(132403/1000000)⟩, ⟨areaIndex (2,5,8),false,(130107/250000)⟩,
   ⟨areaIndex (5,7,8),true,(5129/40000)⟩, ⟨areaIndex (3,5,7),true,(182017/500000)⟩, ⟨areaIndex (3,7,8),true,(66023/500000)⟩,
   ⟨areaIndex (3,4,7),true,(152857/1000000)⟩, ⟨areaIndex (4,8,9),true,(100007/1000000)⟩, ⟨areaIndex (2,4,8),true,(146189/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 6, 198, 201, 204, 38, 52],⟨areaIndex (3,7,9),true,(139887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[42, 7, 191, 35, 195, 39, 0],⟨areaIndex (3,8,9),true,(133023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 189, 12, 36, 47, 6, 220],⟨areaIndex (0,7,8),true,(6587/50000)⟩⟩, .regular ⟨.polynomial 30,[211, 9],⟨areaIndex (1,3,5),true,(29123/40000)⟩⟩,
   .regular ⟨.polynomial 31,[202, 12],⟨areaIndex (2,3,5),true,(91487/125000)⟩⟩, .regular ⟨.polynomial 61,[7, 227, 214],⟨areaIndex (0,1,4),true,(390063/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[235, 3, 204],⟨areaIndex (0,2,8),true,(15887/50000)⟩⟩, .regular ⟨.polynomial 33,[236, 225, 19],⟨areaIndex (0,2,9),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 35,[230, 5, 198],⟨areaIndex (0,4,7),true,(15887/50000)⟩⟩, .regular ⟨.polynomial 37,[221, 219, 18],⟨areaIndex (1,3,4),true,(338857/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[222, 218, 18],⟨areaIndex (1,3,8),true,(159023/500000)⟩⟩, .regular ⟨.polynomial 39,[212, 209, 17],⟨areaIndex (2,5,8),true,(12569/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12569/40000)⟩, ⟨areaIndex (1,3,8),true,(159023/500000)⟩, ⟨areaIndex (1,3,4),true,(338857/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(15887/50000)⟩, ⟨areaIndex (0,2,9),true,(61297/200000)⟩, ⟨areaIndex (0,2,8),true,(15887/50000)⟩,
   ⟨areaIndex (0,1,4),true,(390063/1000000)⟩, ⟨areaIndex (2,3,5),true,(91487/125000)⟩, ⟨areaIndex (1,3,5),true,(29123/40000)⟩,
   ⟨areaIndex (0,7,8),true,(6587/50000)⟩, ⟨areaIndex (3,8,9),true,(133023/1000000)⟩, ⟨areaIndex (3,7,9),true,(139887/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[213, 24, 38],⟨areaIndex (2,5,9),true,(365429/1000000)⟩⟩, .regular ⟨.polynomial 41,[206, 11, 200],⟨areaIndex (3,5,9),true,(319023/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[220, 1, 218, 217, 153],⟨areaIndex (2,4,9),true,(14859/125000)⟩⟩, .regular ⟨.polynomial 62,[218, 209, 0, 211, 30],⟨areaIndex (2,3,4),true,(7441/62500)⟩⟩,
   .regular ⟨.polynomial 9,[30, 209, 12, 4, 155],⟨areaIndex (1,5,8),true,(266833/1000000)⟩⟩, .regular ⟨.polynomial 10,[220, 210, 5, 213, 156],⟨areaIndex (4,5,8),true,(103379/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[46, 228, 9, 230, 21],⟨areaIndex (0,1,7),true,(33183/200000)⟩⟩, .regular ⟨.polynomial 45,[231, 19, 229, 46, 22],⟨areaIndex (1,2,7),true,(114829/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[232, 45, 230, 19, 23],⟨areaIndex (1,7,9),true,(103631/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 214, 246, 9, 39],⟨areaIndex (0,5,8),true,(117037/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 252, 9, 249, 226, 246, 161],⟨areaIndex (0,4,9),true,(11439/31250)⟩⟩, .regular ⟨.polynomial 48,[7, 241, 217, 252, 227, 14, 165],⟨areaIndex (0,3,7),true,(20127/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(20127/125000)⟩, ⟨areaIndex (0,4,9),true,(11439/31250)⟩, ⟨areaIndex (0,5,8),true,(117037/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(103631/1000000)⟩, ⟨areaIndex (1,2,7),true,(114829/1000000)⟩, ⟨areaIndex (0,1,7),true,(33183/200000)⟩,
   ⟨areaIndex (4,5,8),true,(103379/1000000)⟩, ⟨areaIndex (1,5,8),true,(266833/1000000)⟩, ⟨areaIndex (2,3,4),true,(7441/62500)⟩,
   ⟨areaIndex (2,4,9),true,(14859/125000)⟩, ⟨areaIndex (3,5,9),true,(319023/1000000)⟩, ⟨areaIndex (2,5,9),true,(365429/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[20, 222, 217, 4, 13, 225, 44],⟨areaIndex (2,3,7),true,(7411/40000)⟩⟩, .regular ⟨.polynomial 17,[21, 243, 48, 4, 258, 24, 169],⟨areaIndex (5,7,9),true,(38793/250000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 244, 253, 38, 256, 25, 207],⟨areaIndex (4,7,9),true,(32149/200000)⟩⟩, .regular ⟨.polynomial 51,[8, 3, 239],⟨areaIndex (0,1,3),true,(419931/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[253, 6, 221],⟨areaIndex (0,3,5),true,(303037/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 239, 29],⟨areaIndex (1,2,4),true,(357969/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 238, 228],⟨areaIndex (1,2,8),true,(300829/1000000)⟩⟩, .regular ⟨.polynomial 53,[203, 20, 224],⟨areaIndex (1,5,8),false,(4633/8000)⟩⟩,
   .regular ⟨.polynomial 54,[242, 11, 5],⟨areaIndex (1,4,9),true,(5584/15625)⟩⟩, .regular ⟨.polynomial 55,[172, 21, 226],⟨areaIndex (2,3,8),false,(19991/40000)⟩⟩,
   .regular ⟨.polynomial 21,[235, 46, 8],⟨areaIndex (2,5,9),true,(368657/1000000)⟩⟩, .regular ⟨.polynomial 22,[17, 225, 41],⟨areaIndex (4,5,7),true,(81151/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(81151/250000)⟩, ⟨areaIndex (2,5,9),true,(368657/1000000)⟩, ⟨areaIndex (2,3,8),false,(19991/40000)⟩,
   ⟨areaIndex (1,4,9),true,(5584/15625)⟩, ⟨areaIndex (1,5,8),false,(4633/8000)⟩, ⟨areaIndex (1,2,8),true,(300829/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(357969/1000000)⟩, ⟨areaIndex (0,3,5),true,(303037/1000000)⟩, ⟨areaIndex (0,1,3),true,(419931/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(32149/200000)⟩, ⟨areaIndex (5,7,9),true,(38793/250000)⟩, ⟨areaIndex (2,3,7),true,(7411/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[8],⟨areaIndex (0,3,4),false,(580069/1000000)⟩⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (0,1,4),false,(661143/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (1,3,4),false,(609937/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(631343/1000000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [9, 45] ⟨areaIndex (1,2,5),true,(147789/1000000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 2] ⟨areaIndex (1,2,3),true,(144539/1000000)⟩,
   .regular ⟨.polynomial 28,[37],⟨areaIndex (3,4,5),false,(33513/125000)⟩⟩, .regular ⟨.polynomial 29,[27],⟨areaIndex (2,4,5),false,(55059/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[188, 256, 20, 25, 36, 259, 248],⟨areaIndex (2,7,9),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 254, 267, 47, 275, 15],⟨areaIndex (2,4,8),true,(5919/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 255, 268, 48, 23, 13],⟨areaIndex (4,8,9),true,(318/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[229, 26, 265, 28, 274, 37, 241],⟨areaIndex (3,4,7),true,(30871/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30871/200000)⟩, ⟨areaIndex (4,8,9),true,(318/3125)⟩, ⟨areaIndex (2,4,8),true,(5919/40000)⟩,
   ⟨areaIndex (2,7,9),true,(15067/125000)⟩, ⟨areaIndex (2,4,5),false,(55059/62500)⟩, ⟨areaIndex (3,4,5),false,(33513/125000)⟩,
   ⟨areaIndex (1,2,3),true,(144539/1000000)⟩, ⟨areaIndex (1,2,5),true,(147789/1000000)⟩, ⟨areaIndex (4,5,9),false,(631343/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(609937/1000000)⟩, ⟨areaIndex (0,1,4),false,(661143/1000000)⟩, ⟨areaIndex (0,3,4),false,(580069/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[230, 27, 266, 29, 273, 37, 46],⟨areaIndex (3,7,8),true,(133141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[227, 4, 267, 278, 20, 44, 35],⟨areaIndex (3,5,7),true,(366501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[228, 5, 268, 279, 28, 38, 237],⟨areaIndex (5,7,8),true,(25801/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[12, 3, 261, 263, 13, 14],⟨areaIndex (0,4,7),false,(273987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[224, 245, 35, 41, 10, 47],⟨areaIndex (2,3,8),true,(124331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[225, 246, 36, 42, 12, 192],⟨areaIndex (2,5,8),false,(2583/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[55, 5, 262, 266, 287, 25, 32],⟨areaIndex (0,5,7),true,(133773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[194, 5, 256, 30, 192, 12],⟨areaIndex (3,4,7),false,(266883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[195, 249, 44, 3, 291, 28, 289],⟨areaIndex (0,1,8),true,(206263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[196, 250, 45, 4, 15, 229],⟨areaIndex (1,3,8),false,(16587/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 22, 259, 58, 14],⟨areaIndex (4,5,7),false,(159451/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 8, 257, 260, 262, 13],⟨areaIndex (2,4,7),true,(6063/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(6063/40000)⟩, ⟨areaIndex (4,5,7),false,(159451/250000)⟩, ⟨areaIndex (1,3,8),false,(16587/31250)⟩,
   ⟨areaIndex (0,1,8),true,(206263/1000000)⟩, ⟨areaIndex (3,4,7),false,(266883/1000000)⟩, ⟨areaIndex (0,5,7),true,(133773/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(2583/5000)⟩, ⟨areaIndex (2,3,8),true,(124331/500000)⟩, ⟨areaIndex (0,4,7),false,(273987/500000)⟩,
   ⟨areaIndex (5,7,8),true,(25801/200000)⟩, ⟨areaIndex (3,5,7),true,(366501/1000000)⟩, ⟨areaIndex (3,7,8),true,(133141/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 9, 258, 261, 264, 46, 58],⟨areaIndex (3,7,9),true,(70447/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 10, 251, 43, 255, 47, 0],⟨areaIndex (3,8,9),true,(133719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 249, 15, 44, 53, 7, 280],⟨areaIndex (0,7,8),true,(132677/1000000)⟩⟩, .regular ⟨.polynomial 30,[271, 12],⟨areaIndex (1,3,5),true,(145771/200000)⟩⟩,
   .regular ⟨.polynomial 31,[262, 15],⟨areaIndex (2,3,5),true,(732991/1000000)⟩⟩, .regular ⟨.polynomial 61,[8, 287, 274],⟨areaIndex (0,1,4),true,(392263/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[295, 3, 264],⟨areaIndex (0,2,8),true,(318677/1000000)⟩⟩, .regular ⟨.polynomial 33,[296, 285, 22],⟨areaIndex (0,2,9),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 35,[290, 5, 258],⟨areaIndex (0,4,7),true,(318677/1000000)⟩⟩, .regular ⟨.polynomial 37,[281, 279, 21],⟨areaIndex (1,3,4),true,(68071/200000)⟩⟩,
   .regular ⟨.polynomial 38,[282, 278, 21],⟨areaIndex (1,3,8),true,(319141/1000000)⟩⟩, .regular ⟨.polynomial 39,[272, 269, 20],⟨areaIndex (2,5,8),true,(63001/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63001/200000)⟩, ⟨areaIndex (1,3,8),true,(319141/1000000)⟩, ⟨areaIndex (1,3,4),true,(68071/200000)⟩,
   ⟨areaIndex (0,4,7),true,(318677/1000000)⟩, ⟨areaIndex (0,2,9),true,(38317/125000)⟩, ⟨areaIndex (0,2,8),true,(318677/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(392263/1000000)⟩, ⟨areaIndex (2,3,5),true,(732991/1000000)⟩, ⟨areaIndex (1,3,5),true,(145771/200000)⟩,
   ⟨areaIndex (0,7,8),true,(132677/1000000)⟩, ⟨areaIndex (3,8,9),true,(133719/1000000)⟩, ⟨areaIndex (3,7,9),true,(70447/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[273, 27, 46],⟨areaIndex (2,5,9),true,(92177/250000)⟩⟩, .regular ⟨.polynomial 41,[266, 11, 260],⟨areaIndex (3,5,9),true,(319719/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[58, 1, 278, 277, 213],⟨areaIndex (2,4,9),true,(119557/1000000)⟩⟩, .regular ⟨.polynomial 62,[278, 269, 0, 271, 35],⟨areaIndex (2,3,4),true,(119841/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[309, 11, 47, 35, 248],⟨areaIndex (0,2,5),true,(4563/40000)⟩⟩, .regular ⟨.polynomial 9,[36, 270, 13, 5, 216],⟨areaIndex (1,5,8),true,(4192/15625)⟩⟩,
   .regular ⟨.polynomial 10,[281, 271, 6, 274, 217],⟨areaIndex (4,5,8),true,(103459/1000000)⟩⟩, .regular ⟨.polynomial 44,[55, 289, 10, 291, 23],⟨areaIndex (0,1,7),true,(167157/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[292, 20, 290, 55, 24],⟨areaIndex (1,2,7),true,(117381/1000000)⟩⟩, .regular ⟨.polynomial 58,[293, 54, 291, 20, 25],⟨areaIndex (1,7,9),true,(105111/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 275, 307, 10, 48],⟨areaIndex (0,5,8),true,(117917/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 313, 10, 310, 287, 307, 222],⟨areaIndex (0,4,9),true,(367589/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(367589/1000000)⟩, ⟨areaIndex (0,5,8),true,(117917/1000000)⟩, ⟨areaIndex (1,7,9),true,(105111/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117381/1000000)⟩, ⟨areaIndex (0,1,7),true,(167157/1000000)⟩, ⟨areaIndex (4,5,8),true,(103459/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(4192/15625)⟩, ⟨areaIndex (0,2,5),true,(4563/40000)⟩, ⟨areaIndex (2,3,4),true,(119841/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(119557/1000000)⟩, ⟨areaIndex (3,5,9),true,(319719/1000000)⟩, ⟨areaIndex (2,5,9),true,(92177/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[8, 302, 278, 313, 288, 15, 226],⟨areaIndex (0,3,7),true,(161539/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 283, 278, 4, 14, 286, 53],⟨areaIndex (2,3,7),true,(23393/125000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 304, 57, 4, 319, 25, 230],⟨areaIndex (5,7,9),true,(31273/200000)⟩⟩, .regular ⟨.polynomial 50,[11, 305, 314, 42, 317, 26, 268],⟨areaIndex (4,7,9),true,(40409/250000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 3, 300],⟨areaIndex (0,1,3),true,(6589/15625)⟩⟩, .regular ⟨.polynomial 52,[314, 6, 282],⟨areaIndex (0,3,5),true,(303917/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 300, 30],⟨areaIndex (1,2,4),true,(90489/250000)⟩⟩, .regular ⟨.polynomial 59,[10, 299, 289],⟨areaIndex (1,2,8),true,(303381/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[264, 21, 285],⟨areaIndex (1,5,8),false,(57803/100000)⟩⟩, .regular ⟨.polynomial 54,[303, 11, 5],⟨areaIndex (1,4,9),true,(359747/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[233, 22, 287],⟨areaIndex (2,3,8),false,(99799/200000)⟩⟩, .regular ⟨.polynomial 21,[296, 50, 8],⟨areaIndex (2,5,9),true,(369901/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(369901/1000000)⟩, ⟨areaIndex (2,3,8),false,(99799/200000)⟩, ⟨areaIndex (1,4,9),true,(359747/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(57803/100000)⟩, ⟨areaIndex (1,2,8),true,(303381/1000000)⟩, ⟨areaIndex (1,2,4),true,(90489/250000)⟩,
   ⟨areaIndex (0,3,5),true,(303917/1000000)⟩, ⟨areaIndex (0,1,3),true,(6589/15625)⟩, ⟨areaIndex (4,7,9),true,(40409/250000)⟩,
   ⟨areaIndex (5,7,9),true,(31273/200000)⟩, ⟨areaIndex (2,3,7),true,(23393/125000)⟩, ⟨areaIndex (0,3,7),true,(161539/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 22,[17, 286, 45],⟨areaIndex (4,5,7),true,(40683/125000)⟩⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (0,1,4),false,(131929/200000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (1,3,4),false,(607737/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(630099/1000000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 46] ⟨areaIndex (1,2,5),true,(75089/500000)⟩, .support 64 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [45, 49] ⟨areaIndex (0,3,4),false,(574751/1000000)⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,2,3),true,(146927/1000000)⟩, .regular ⟨.polynomial 28,[38],⟨areaIndex (3,4,5),false,(267009/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[28],⟨areaIndex (2,4,5),false,(880159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[249, 317, 20, 25, 37, 320, 309],⟨areaIndex (2,7,9),true,(120543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 315, 328, 49, 336, 15],⟨areaIndex (2,4,8),true,(148873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 316, 329, 50, 23, 13],⟨areaIndex (4,8,9),true,(102543/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(102543/1000000)⟩, ⟨areaIndex (2,4,8),true,(148873/1000000)⟩, ⟨areaIndex (2,7,9),true,(120543/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(880159/1000000)⟩, ⟨areaIndex (3,4,5),false,(267009/1000000)⟩, ⟨areaIndex (1,2,3),true,(146927/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(574751/1000000)⟩, ⟨areaIndex (1,2,5),true,(75089/500000)⟩, ⟨areaIndex (4,5,9),false,(630099/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(607737/1000000)⟩, ⟨areaIndex (0,1,4),false,(131929/200000)⟩, ⟨areaIndex (4,5,7),true,(40683/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[290, 26, 326, 28, 335, 38, 302],⟨areaIndex (3,4,7),true,(77479/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[291, 27, 327, 29, 334, 38, 47],⟨areaIndex (3,7,8),true,(133531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[288, 4, 328, 339, 20, 45, 36],⟨areaIndex (3,5,7),true,(73477/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[289, 5, 329, 340, 28, 39, 298],⟨areaIndex (5,7,8),true,(404/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 3, 322, 324, 14, 10],⟨areaIndex (0,4,7),false,(545711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[285, 306, 35, 42, 10, 48],⟨areaIndex (2,3,8),true,(250049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[286, 307, 36, 43, 13, 253],⟨areaIndex (2,5,8),false,(128843/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 5, 323, 327, 348, 25, 32],⟨areaIndex (0,5,7),true,(134321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[255, 5, 317, 30, 253, 12],⟨areaIndex (3,4,7),false,(266579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[256, 310, 45, 3, 352, 28, 350],⟨areaIndex (0,1,8),true,(207157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[257, 311, 46, 4, 15, 290],⟨areaIndex (1,3,8),false,(529687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 22, 320, 59, 14],⟨areaIndex (4,5,7),false,(9931/15625)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(9931/15625)⟩, ⟨areaIndex (1,3,8),false,(529687/1000000)⟩, ⟨areaIndex (0,1,8),true,(207157/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(266579/1000000)⟩, ⟨areaIndex (0,5,7),true,(134321/1000000)⟩, ⟨areaIndex (2,5,8),false,(128843/250000)⟩,
   ⟨areaIndex (2,3,8),true,(250049/1000000)⟩, ⟨areaIndex (0,4,7),false,(545711/1000000)⟩, ⟨areaIndex (5,7,8),true,(404/3125)⟩,
   ⟨areaIndex (3,5,7),true,(73477/200000)⟩, ⟨areaIndex (3,7,8),true,(133531/1000000)⟩, ⟨areaIndex (3,4,7),true,(77479/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 8, 318, 321, 323, 13],⟨areaIndex (2,4,7),true,(76049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 9, 319, 322, 325, 47, 59],⟨areaIndex (3,7,9),true,(141259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 10, 312, 43, 316, 48, 0],⟨areaIndex (3,8,9),true,(134029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 310, 15, 44, 54, 7, 341],⟨areaIndex (0,7,8),true,(133033/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[332, 12],⟨areaIndex (1,3,5),true,(72913/100000)⟩⟩, .regular ⟨.polynomial 31,[323, 15],⟨areaIndex (2,3,5),true,(733381/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 348, 335],⟨areaIndex (0,1,4),true,(393157/1000000)⟩⟩, .regular ⟨.polynomial 32,[356, 3, 325],⟨areaIndex (0,2,8),true,(319033/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[350, 4, 318],⟨areaIndex (0,4,7),true,(319033/1000000)⟩⟩, .regular ⟨.polynomial 37,[341, 339, 20],⟨areaIndex (1,3,4),true,(170479/500000)⟩⟩,
   .regular ⟨.polynomial 38,[342, 338, 20],⟨areaIndex (1,3,8),true,(319531/1000000)⟩⟩, .regular ⟨.polynomial 39,[332, 329, 19],⟨areaIndex (2,5,8),true,(3941/12500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3941/12500)⟩, ⟨areaIndex (1,3,8),true,(319531/1000000)⟩, ⟨areaIndex (1,3,4),true,(170479/500000)⟩,
   ⟨areaIndex (0,4,7),true,(319033/1000000)⟩, ⟨areaIndex (0,2,8),true,(319033/1000000)⟩, ⟨areaIndex (0,1,4),true,(393157/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(733381/1000000)⟩, ⟨areaIndex (1,3,5),true,(72913/100000)⟩, ⟨areaIndex (0,7,8),true,(133033/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(134029/1000000)⟩, ⟨areaIndex (3,7,9),true,(141259/1000000)⟩, ⟨areaIndex (2,4,7),true,(76049/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 40,[333, 26, 45],⟨areaIndex (2,5,9),true,(92477/250000)⟩⟩, .regular ⟨.polynomial 41,[326, 10, 320],⟨areaIndex (3,5,9),true,(320029/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[364, 335, 57, 13, 29],⟨areaIndex (0,2,7),true,(46521/500000)⟩⟩, .regular ⟨.polynomial 43,[59, 2, 339, 338, 274],⟨areaIndex (2,4,9),true,(24007/200000)⟩⟩,
   .regular ⟨.polynomial 62,[339, 330, 0, 332, 36],⟨areaIndex (2,3,4),true,(30037/250000)⟩⟩, .regular ⟨.polynomial 9,[36, 330, 12, 5, 276],⟨areaIndex (1,5,8),true,(268849/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[341, 331, 6, 334, 277],⟨areaIndex (4,5,8),true,(103487/1000000)⟩⟩, .regular ⟨.polynomial 44,[54, 349, 10, 351, 22],⟨areaIndex (0,1,7),true,(83827/500000)⟩⟩,
   .regular ⟨.polynomial 45,[352, 19, 350, 54, 23],⟨areaIndex (1,2,7),true,(118349/1000000)⟩⟩, .regular ⟨.polynomial 58,[353, 53, 351, 19, 24],⟨areaIndex (1,7,9),true,(105669/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 335, 367, 10, 47],⟨areaIndex (0,5,8),true,(118219/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 373, 10, 370, 347, 367, 282],⟨areaIndex (0,4,9),true,(73639/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(73639/200000)⟩, ⟨areaIndex (0,5,8),true,(118219/1000000)⟩, ⟨areaIndex (1,7,9),true,(105669/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(118349/1000000)⟩, ⟨areaIndex (0,1,7),true,(83827/500000)⟩, ⟨areaIndex (4,5,8),true,(103487/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(268849/1000000)⟩, ⟨areaIndex (2,3,4),true,(30037/250000)⟩, ⟨areaIndex (2,4,9),true,(24007/200000)⟩,
   ⟨areaIndex (0,2,7),true,(46521/500000)⟩, ⟨areaIndex (3,5,9),true,(320029/1000000)⟩, ⟨areaIndex (2,5,9),true,(92477/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[7, 362, 338, 9, 348, 15, 286],⟨areaIndex (0,3,7),true,(80877/500000)⟩⟩, .regular ⟨.polynomial 66,[56, 346, 55, 4, 378, 59, 317],⟨areaIndex (0,2,7),true,(93509/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 344, 339, 5, 15, 347, 53],⟨areaIndex (2,3,7),true,(187761/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 365, 57, 5, 380, 25, 291],⟨areaIndex (5,7,9),true,(156811/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 366, 375, 42, 378, 26, 329],⟨areaIndex (4,7,9),true,(80979/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 4, 361],⟨areaIndex (0,1,3),true,(52801/125000)⟩⟩,
   .regular ⟨.polynomial 67,[4, 368, 44],⟨areaIndex (0,2,9),true,(76763/250000)⟩⟩, .regular ⟨.polynomial 52,[376, 8, 344],⟨areaIndex (0,3,5),true,(304219/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 362, 31],⟨areaIndex (1,2,4),true,(363447/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 361, 351],⟨areaIndex (1,2,8),true,(304349/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[326, 23, 347],⟨areaIndex (1,5,8),false,(14441/25000)⟩⟩, .regular ⟨.polynomial 54,[365, 13, 6],⟨areaIndex (1,4,9),true,(360627/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(360627/1000000)⟩, ⟨areaIndex (1,5,8),false,(14441/25000)⟩, ⟨areaIndex (1,2,8),true,(304349/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(363447/1000000)⟩, ⟨areaIndex (0,3,5),true,(304219/1000000)⟩, ⟨areaIndex (0,2,9),true,(76763/250000)⟩,
   ⟨areaIndex (0,1,3),true,(52801/125000)⟩, ⟨areaIndex (4,7,9),true,(80979/500000)⟩, ⟨areaIndex (5,7,9),true,(156811/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(187761/1000000)⟩, ⟨areaIndex (0,2,7),true,(93509/1000000)⟩, ⟨areaIndex (0,3,7),true,(80877/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 55,[295, 24, 349],⟨areaIndex (2,3,8),false,(3117/6250)⟩⟩, .regular ⟨.polynomial 21,[358, 51, 9],⟨areaIndex (2,5,9),true,(185177/500000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 348, 46],⟨areaIndex (4,5,7),true,(325767/1000000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (0,1,4),false,(329521/500000)⟩⟩,
   .regular ⟨.polynomial 24,[33],⟨areaIndex (1,3,4),false,(606843/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(314823/500000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 47] ⟨areaIndex (1,2,5),true,(75511/500000)⟩, .support 64 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [46, 50] ⟨areaIndex (0,3,4),false,(285687/500000)⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,2,3),true,(2957/20000)⟩, .regular ⟨.polynomial 28,[39],⟨areaIndex (3,4,5),false,(266619/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[29],⟨areaIndex (2,4,5),false,(219963/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[311, 379, 22, 27, 16, 382, 371],⟨areaIndex (2,7,9),true,(12061/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(12061/100000)⟩, ⟨areaIndex (2,4,5),false,(219963/250000)⟩, ⟨areaIndex (3,4,5),false,(266619/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2957/20000)⟩, ⟨areaIndex (0,3,4),false,(285687/500000)⟩, ⟨areaIndex (1,2,5),true,(75511/500000)⟩,
   ⟨areaIndex (4,5,9),false,(314823/500000)⟩, ⟨areaIndex (1,3,4),false,(606843/1000000)⟩, ⟨areaIndex (0,1,4),false,(329521/500000)⟩,
   ⟨areaIndex (4,5,7),true,(325767/1000000)⟩, ⟨areaIndex (2,5,9),true,(185177/500000)⟩, ⟨areaIndex (2,3,8),false,(3117/6250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 377, 390, 50, 398, 15],⟨areaIndex (2,4,8),true,(7461/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 378, 391, 51, 25, 13],⟨areaIndex (4,8,9),true,(51423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[352, 28, 388, 30, 397, 40, 364],⟨areaIndex (3,4,7),true,(155191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[353, 29, 389, 31, 396, 40, 48],⟨areaIndex (3,7,8),true,(133689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[350, 4, 390, 26, 20, 46, 38],⟨areaIndex (3,5,7),true,(367713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[351, 5, 391, 27, 30, 41, 360],⟨areaIndex (5,7,8),true,(129377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 3, 384, 386, 14, 10],⟨areaIndex (0,4,7),false,(17019/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[347, 368, 37, 44, 10, 49],⟨areaIndex (2,3,8),true,(5011/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[348, 369, 38, 45, 13, 315],⟨areaIndex (2,5,8),false,(64367/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[58, 5, 385, 389, 410, 25, 34],⟨areaIndex (0,5,7),true,(8407/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[317, 5, 379, 31, 315, 12],⟨areaIndex (3,4,7),false,(33309/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[318, 372, 47, 3, 414, 29, 412],⟨areaIndex (0,1,8),true,(12969/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(12969/62500)⟩, ⟨areaIndex (3,4,7),false,(33309/125000)⟩, ⟨areaIndex (0,5,7),true,(8407/62500)⟩,
   ⟨areaIndex (2,5,8),false,(64367/125000)⟩, ⟨areaIndex (2,3,8),true,(5011/20000)⟩, ⟨areaIndex (0,4,7),false,(17019/31250)⟩,
   ⟨areaIndex (5,7,8),true,(129377/1000000)⟩, ⟨areaIndex (3,5,7),true,(367713/1000000)⟩, ⟨areaIndex (3,7,8),true,(133689/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(155191/1000000)⟩, ⟨areaIndex (4,8,9),true,(51423/500000)⟩, ⟨areaIndex (2,4,8),true,(7461/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[319, 373, 48, 4, 15, 352],⟨areaIndex (1,3,8),false,(132323/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 22, 382, 60, 14],⟨areaIndex (4,5,7),false,(317377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 8, 380, 383, 385, 13],⟨areaIndex (2,4,7),true,(152289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 9, 381, 384, 387, 49, 60],⟨areaIndex (3,7,9),true,(35353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 10, 374, 45, 378, 50, 0],⟨areaIndex (3,8,9),true,(26831/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 372, 15, 46, 56, 7, 403],⟨areaIndex (0,7,8),true,(66583/500000)⟩⟩,
   .regular ⟨.polynomial 30,[394, 12],⟨areaIndex (1,3,5),true,(729227/1000000)⟩⟩, .regular ⟨.polynomial 31,[385, 15],⟨areaIndex (2,3,5),true,(733539/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 410, 397],⟨areaIndex (0,1,4),true,(12297/31250)⟩⟩, .regular ⟨.polynomial 32,[43, 3, 387],⟨areaIndex (0,2,8),true,(12787/40000)⟩⟩,
   .regular ⟨.polynomial 35,[412, 4, 380],⟨areaIndex (0,4,7),true,(159583/500000)⟩⟩, .regular ⟨.polynomial 37,[403, 401, 20],⟨areaIndex (1,3,4),true,(341191/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(341191/1000000)⟩, ⟨areaIndex (0,4,7),true,(159583/500000)⟩, ⟨areaIndex (0,2,8),true,(12787/40000)⟩,
   ⟨areaIndex (0,1,4),true,(12297/31250)⟩, ⟨areaIndex (2,3,5),true,(733539/1000000)⟩, ⟨areaIndex (1,3,5),true,(729227/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(66583/500000)⟩, ⟨areaIndex (3,8,9),true,(26831/200000)⟩, ⟨areaIndex (3,7,9),true,(35353/250000)⟩,
   ⟨areaIndex (2,4,7),true,(152289/1000000)⟩, ⟨areaIndex (4,5,7),false,(317377/500000)⟩, ⟨areaIndex (1,3,8),false,(132323/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 38,[404, 400, 20],⟨areaIndex (1,3,8),true,(319689/1000000)⟩⟩, .regular ⟨.polynomial 39,[394, 391, 19],⟨areaIndex (2,5,8),true,(315377/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[395, 26, 46],⟨areaIndex (2,5,9),true,(370421/1000000)⟩⟩, .regular ⟨.polynomial 41,[388, 10, 382],⟨areaIndex (3,5,9),true,(64031/200000)⟩⟩,
   .regular ⟨.polynomial 43,[59, 1, 400, 399, 335],⟨areaIndex (2,4,9),true,(30057/250000)⟩⟩, .regular ⟨.polynomial 62,[400, 391, 0, 393, 35],⟨areaIndex (2,3,4),true,(120263/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[35, 391, 11, 4, 337],⟨areaIndex (1,5,8),true,(269047/1000000)⟩⟩, .regular ⟨.polynomial 10,[402, 392, 5, 395, 338],⟨areaIndex (4,5,8),true,(103497/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[55, 410, 9, 412, 21],⟨areaIndex (0,1,7),true,(167843/1000000)⟩⟩, .regular ⟨.polynomial 45,[413, 18, 411, 54, 22],⟨areaIndex (1,2,7),true,(118679/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[414, 53, 412, 18, 23],⟨areaIndex (1,7,9),true,(105877/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 396, 428, 9, 46],⟨areaIndex (0,5,8),true,(59211/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(59211/500000)⟩, ⟨areaIndex (1,7,9),true,(105877/1000000)⟩, ⟨areaIndex (1,2,7),true,(118679/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(167843/1000000)⟩, ⟨areaIndex (4,5,8),true,(103497/1000000)⟩, ⟨areaIndex (1,5,8),true,(269047/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(120263/1000000)⟩, ⟨areaIndex (2,4,9),true,(30057/250000)⟩, ⟨areaIndex (3,5,9),true,(64031/200000)⟩,
   ⟨areaIndex (2,5,9),true,(370421/1000000)⟩, ⟨areaIndex (2,5,8),true,(315377/1000000)⟩, ⟨areaIndex (1,3,8),true,(319689/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 12,[8, 434, 9, 431, 408, 428, 343],⟨areaIndex (0,4,9),true,(368449/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 423, 399, 59, 409, 14, 347],⟨areaIndex (0,3,7),true,(161971/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[56, 407, 54, 4, 439, 59, 378],⟨areaIndex (0,2,7),true,(93771/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 405, 400, 5, 14, 408, 52],⟨areaIndex (2,3,7),true,(93991/500000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 426, 435, 5, 19, 24, 352],⟨areaIndex (4,7,9),true,(81079/500000)⟩⟩, .regular ⟨.polynomial 17,[22, 427, 57, 6, 442, 25, 353],⟨areaIndex (5,7,9),true,(6279/40000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 4, 422],⟨areaIndex (0,1,3),true,(211407/500000)⟩⟩, .regular ⟨.polynomial 67,[4, 429, 43],⟨areaIndex (0,2,9),true,(307381/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[437, 8, 405],⟨areaIndex (0,3,5),true,(152211/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 423, 30],⟨areaIndex (1,2,4),true,(5687/15625)⟩⟩,
   .regular ⟨.polynomial 59,[12, 422, 412],⟨areaIndex (1,2,8),true,(304679/1000000)⟩⟩, .regular ⟨.polynomial 53,[387, 22, 408],⟨areaIndex (1,5,8),false,(288741/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(288741/500000)⟩, ⟨areaIndex (1,2,8),true,(304679/1000000)⟩, ⟨areaIndex (1,2,4),true,(5687/15625)⟩,
   ⟨areaIndex (0,3,5),true,(152211/500000)⟩, ⟨areaIndex (0,2,9),true,(307381/1000000)⟩, ⟨areaIndex (0,1,3),true,(211407/500000)⟩,
   ⟨areaIndex (5,7,9),true,(6279/40000)⟩, ⟨areaIndex (4,7,9),true,(81079/500000)⟩, ⟨areaIndex (2,3,7),true,(93991/500000)⟩,
   ⟨areaIndex (0,2,7),true,(93771/1000000)⟩, ⟨areaIndex (0,3,7),true,(161971/1000000)⟩, ⟨areaIndex (0,4,9),true,(368449/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 54,[426, 13, 7],⟨areaIndex (1,4,9),true,(72207/200000)⟩⟩, .regular ⟨.polynomial 55,[356, 23, 410],⟨areaIndex (2,3,8),false,(498623/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[419, 50, 8],⟨areaIndex (2,5,9),true,(74117/200000)⟩⟩, .regular ⟨.polynomial 22,[19, 409, 45],⟨areaIndex (4,5,7),true,(162937/500000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (0,1,4),false,(658809/1000000)⟩⟩, .regular ⟨.polynomial 24,[32],⟨areaIndex (1,3,4),false,(18953/31250)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(125883/200000)⟩⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 46] ⟨areaIndex (1,2,5),true,(37829/250000)⟩,
   .support 64 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [45, 49] ⟨areaIndex (0,3,4),false,(142457/250000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,2,3),true,(29637/200000)⟩,
   .regular ⟨.polynomial 28,[38],⟨areaIndex (3,4,5),false,(266461/1000000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (2,4,5),false,(879737/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(879737/1000000)⟩, ⟨areaIndex (3,4,5),false,(266461/1000000)⟩, ⟨areaIndex (1,2,3),true,(29637/200000)⟩,
   ⟨areaIndex (0,3,4),false,(142457/250000)⟩, ⟨areaIndex (1,2,5),true,(37829/250000)⟩, ⟨areaIndex (4,5,9),false,(125883/200000)⟩,
   ⟨areaIndex (1,3,4),false,(18953/31250)⟩, ⟨areaIndex (0,1,4),false,(658809/1000000)⟩, ⟨areaIndex (4,5,7),true,(162937/500000)⟩,
   ⟨areaIndex (2,5,9),true,(74117/200000)⟩, ⟨areaIndex (2,3,8),false,(498623/1000000)⟩, ⟨areaIndex (1,4,9),true,(72207/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[372, 440, 22, 27, 16, 443, 432],⟨areaIndex (2,7,9),true,(30163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 438, 451, 49, 459, 15],⟨areaIndex (2,4,8),true,(74673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 439, 452, 50, 25, 13],⟨areaIndex (4,8,9),true,(1609/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[413, 28, 449, 30, 458, 39, 425],⟨areaIndex (3,4,7),true,(155279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[414, 29, 450, 31, 457, 39, 47],⟨areaIndex (3,7,8),true,(16719/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[411, 4, 451, 26, 20, 45, 37],⟨areaIndex (3,5,7),true,(73581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[412, 5, 452, 27, 30, 40, 421],⟨areaIndex (5,7,8),true,(12943/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 3, 445, 447, 14, 10],⟨areaIndex (0,4,7),false,(34009/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[408, 429, 37, 43, 10, 48],⟨areaIndex (2,3,8),true,(1003/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[409, 430, 38, 44, 13, 376],⟨areaIndex (2,5,8),false,(128691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 5, 446, 450, 471, 25, 34],⟨areaIndex (0,5,7),true,(26923/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[378, 5, 440, 31, 376, 12],⟨areaIndex (3,4,7),false,(26643/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(26643/100000)⟩, ⟨areaIndex (0,5,7),true,(26923/200000)⟩, ⟨areaIndex (2,5,8),false,(128691/250000)⟩,
   ⟨areaIndex (2,3,8),true,(1003/4000)⟩, ⟨areaIndex (0,4,7),false,(34009/62500)⟩, ⟨areaIndex (5,7,8),true,(12943/100000)⟩,
   ⟨areaIndex (3,5,7),true,(73581/200000)⟩, ⟨areaIndex (3,7,8),true,(16719/125000)⟩, ⟨areaIndex (3,4,7),true,(155279/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(1609/15625)⟩, ⟨areaIndex (2,4,8),true,(74673/500000)⟩, ⟨areaIndex (2,7,9),true,(30163/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[379, 433, 46, 3, 475, 29, 473],⟨areaIndex (0,1,8),true,(207681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[380, 434, 47, 4, 15, 413],⟨areaIndex (1,3,8),false,(8268/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 22, 443, 59, 14],⟨areaIndex (4,5,7),false,(39653/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 8, 441, 444, 446, 13],⟨areaIndex (2,4,7),true,(152363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 9, 442, 445, 448, 48, 59],⟨areaIndex (3,7,9),true,(70737/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 10, 435, 45, 439, 49, 0],⟨areaIndex (3,8,9),true,(33551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 433, 15, 46, 55, 7, 464],⟨areaIndex (0,7,8),true,(5329/40000)⟩⟩, .regular ⟨.polynomial 30,[455, 12],⟨areaIndex (1,3,5),true,(2279/3125)⟩⟩,
   .regular ⟨.polynomial 31,[446, 15],⟨areaIndex (2,3,5),true,(366801/500000)⟩⟩, .regular ⟨.polynomial 61,[8, 471, 458],⟨areaIndex (0,1,4),true,(393681/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[43, 3, 448],⟨areaIndex (0,2,8),true,(79999/250000)⟩⟩, .regular ⟨.polynomial 35,[473, 4, 441],⟨areaIndex (0,4,7),true,(12769/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(12769/40000)⟩, ⟨areaIndex (0,2,8),true,(79999/250000)⟩, ⟨areaIndex (0,1,4),true,(393681/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(366801/500000)⟩, ⟨areaIndex (1,3,5),true,(2279/3125)⟩, ⟨areaIndex (0,7,8),true,(5329/40000)⟩,
   ⟨areaIndex (3,8,9),true,(33551/250000)⟩, ⟨areaIndex (3,7,9),true,(70737/500000)⟩, ⟨areaIndex (2,4,7),true,(152363/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(39653/62500)⟩, ⟨areaIndex (1,3,8),false,(8268/15625)⟩, ⟨areaIndex (0,1,8),true,(207681/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 37,[464, 462, 20],⟨areaIndex (1,3,4),true,(341279/1000000)⟩⟩, .regular ⟨.polynomial 38,[465, 461, 20],⟨areaIndex (1,3,8),true,(39969/125000)⟩⟩,
   .regular ⟨.polynomial 39,[455, 452, 19],⟨areaIndex (2,5,8),true,(31543/100000)⟩⟩, .regular ⟨.polynomial 40,[456, 26, 45],⟨areaIndex (2,5,9),true,(370627/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[449, 10, 443],⟨areaIndex (3,5,9),true,(80051/250000)⟩⟩, .regular ⟨.polynomial 43,[59, 1, 461, 460, 396],⟨areaIndex (2,4,9),true,(60151/500000)⟩⟩,
   .regular ⟨.polynomial 62,[461, 452, 0, 454, 35],⟨areaIndex (2,3,4),true,(60159/500000)⟩⟩, .regular ⟨.polynomial 9,[35, 452, 11, 4, 398],⟨areaIndex (1,5,8),true,(269139/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[463, 453, 5, 456, 399],⟨areaIndex (4,5,8),true,(51751/500000)⟩⟩, .regular ⟨.polynomial 44,[55, 471, 9, 473, 21],⟨areaIndex (0,1,7),true,(83983/500000)⟩⟩,
   .regular ⟨.polynomial 45,[474, 18, 472, 54, 22],⟨areaIndex (1,2,7),true,(297/2500)⟩⟩, .regular ⟨.polynomial 58,[475, 54, 473, 18, 23],⟨areaIndex (1,7,9),true,(21197/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(21197/200000)⟩, ⟨areaIndex (1,2,7),true,(297/2500)⟩, ⟨areaIndex (0,1,7),true,(83983/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51751/500000)⟩, ⟨areaIndex (1,5,8),true,(269139/1000000)⟩, ⟨areaIndex (2,3,4),true,(60159/500000)⟩,
   ⟨areaIndex (2,4,9),true,(60151/500000)⟩, ⟨areaIndex (3,5,9),true,(80051/250000)⟩, ⟨areaIndex (2,5,9),true,(370627/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(31543/100000)⟩, ⟨areaIndex (1,3,8),true,(39969/125000)⟩, ⟨areaIndex (1,3,4),true,(341279/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 47,[13, 457, 489, 9, 46],⟨areaIndex (0,5,8),true,(23703/200000)⟩⟩, .regular ⟨.polynomial 12,[8, 495, 9, 492, 469, 489, 404],⟨areaIndex (0,4,9),true,(7371/20000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 484, 460, 59, 470, 14, 408],⟨areaIndex (0,3,7),true,(32417/200000)⟩⟩, .regular ⟨.polynomial 66,[56, 468, 54, 4, 500, 59, 439],⟨areaIndex (0,2,7),true,(23473/250000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 466, 461, 5, 14, 469, 52],⟨areaIndex (2,3,7),true,(23509/125000)⟩⟩, .regular ⟨.polynomial 68,[16, 487, 496, 5, 19, 24, 413],⟨areaIndex (4,7,9),true,(4057/25000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 488, 57, 6, 503, 25, 414],⟨areaIndex (5,7,9),true,(31413/200000)⟩⟩, .regular ⟨.polynomial 51,[9, 4, 483],⟨areaIndex (0,1,3),true,(423051/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[4, 490, 43],⟨areaIndex (0,2,9),true,(38443/125000)⟩⟩, .regular ⟨.polynomial 52,[498, 8, 466],⟨areaIndex (0,3,5),true,(60903/200000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 484, 30],⟨areaIndex (1,2,4),true,(364163/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 483, 473],⟨areaIndex (1,2,8),true,(381/1250)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(381/1250)⟩, ⟨areaIndex (1,2,4),true,(364163/1000000)⟩, ⟨areaIndex (0,3,5),true,(60903/200000)⟩,
   ⟨areaIndex (0,2,9),true,(38443/125000)⟩, ⟨areaIndex (0,1,3),true,(423051/1000000)⟩, ⟨areaIndex (5,7,9),true,(31413/200000)⟩,
   ⟨areaIndex (4,7,9),true,(4057/25000)⟩, ⟨areaIndex (2,3,7),true,(23509/125000)⟩, ⟨areaIndex (0,2,7),true,(23473/250000)⟩,
   ⟨areaIndex (0,3,7),true,(32417/200000)⟩, ⟨areaIndex (0,4,9),true,(7371/20000)⟩, ⟨areaIndex (0,5,8),true,(23703/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 53,[448, 22, 469],⟨areaIndex (1,5,8),false,(577419/1000000)⟩⟩, .regular ⟨.polynomial 54,[487, 13, 7],⟨areaIndex (1,4,9),true,(72253/200000)⟩⟩,
   .regular ⟨.polynomial 55,[417, 23, 471],⟨areaIndex (2,3,8),false,(49857/100000)⟩⟩, .regular ⟨.polynomial 21,[480, 50, 8],⟨areaIndex (2,5,9),true,(370717/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 470, 45],⟨areaIndex (4,5,7),true,(81483/250000)⟩⟩, .regular ⟨.polynomial 24,[28],⟨areaIndex (0,1,4),false,(658721/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (1,3,4),false,(606319/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(629283/1000000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 46] ⟨areaIndex (1,2,5),true,(151427/1000000)⟩, .support 64 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [45, 49] ⟨areaIndex (0,3,4),false,(284593/500000)⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,2,3),true,(18541/125000)⟩, .regular ⟨.polynomial 28,[38],⟨areaIndex (3,4,5),false,(133199/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(133199/500000)⟩, ⟨areaIndex (1,2,3),true,(18541/125000)⟩, ⟨areaIndex (0,3,4),false,(284593/500000)⟩,
   ⟨areaIndex (1,2,5),true,(151427/1000000)⟩, ⟨areaIndex (4,5,9),false,(629283/1000000)⟩, ⟨areaIndex (1,3,4),false,(606319/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(658721/1000000)⟩, ⟨areaIndex (4,5,7),true,(81483/250000)⟩, ⟨areaIndex (2,5,9),true,(370717/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(49857/100000)⟩, ⟨areaIndex (1,4,9),true,(72253/200000)⟩, ⟨areaIndex (1,5,8),false,(577419/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 29,[29],⟨areaIndex (2,4,5),false,(439841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[433, 501, 22, 27, 16, 504, 493],⟨areaIndex (2,7,9),true,(120673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 499, 512, 49, 520, 15],⟨areaIndex (2,4,8),true,(74697/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 500, 513, 50, 25, 13],⟨areaIndex (4,8,9),true,(103037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[474, 28, 510, 30, 519, 39, 486],⟨areaIndex (3,4,7),true,(3883/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[475, 29, 511, 31, 518, 39, 47],⟨areaIndex (3,7,8),true,(6689/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[472, 4, 512, 26, 20, 45, 37],⟨areaIndex (3,5,7),true,(36799/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[473, 5, 513, 27, 30, 40, 482],⟨areaIndex (5,7,8),true,(8091/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 3, 506, 508, 14, 10],⟨areaIndex (0,4,7),false,(543951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[469, 490, 37, 43, 10, 48],⟨areaIndex (2,3,8),true,(25083/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[470, 491, 38, 44, 13, 437],⟨areaIndex (2,5,8),false,(64337/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 5, 507, 511, 532, 25, 34],⟨areaIndex (0,5,7),true,(67329/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(67329/500000)⟩, ⟨areaIndex (2,5,8),false,(64337/125000)⟩, ⟨areaIndex (2,3,8),true,(25083/100000)⟩,
   ⟨areaIndex (0,4,7),false,(543951/1000000)⟩, ⟨areaIndex (5,7,8),true,(8091/62500)⟩, ⟨areaIndex (3,5,7),true,(36799/100000)⟩,
   ⟨areaIndex (3,7,8),true,(6689/50000)⟩, ⟨areaIndex (3,4,7),true,(3883/25000)⟩, ⟨areaIndex (4,8,9),true,(103037/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(74697/500000)⟩, ⟨areaIndex (2,7,9),true,(120673/1000000)⟩, ⟨areaIndex (2,4,5),false,(439841/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[439, 5, 501, 31, 437, 12],⟨areaIndex (3,4,7),false,(266413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[440, 494, 46, 3, 536, 29, 534],⟨areaIndex (0,1,8),true,(103891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[441, 495, 47, 4, 15, 474],⟨areaIndex (1,3,8),false,(13227/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 22, 504, 59, 14],⟨areaIndex (4,5,7),false,(634319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 8, 502, 505, 507, 13],⟨areaIndex (2,4,7),true,(19049/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 9, 503, 506, 509, 48, 59],⟨areaIndex (3,7,9),true,(70749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 10, 496, 45, 500, 49, 0],⟨areaIndex (3,8,9),true,(8389/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 494, 15, 46, 55, 7, 525],⟨areaIndex (0,7,8),true,(66627/500000)⟩⟩,
   .regular ⟨.polynomial 30,[516, 12],⟨areaIndex (1,3,5),true,(364653/500000)⟩⟩, .regular ⟨.polynomial 31,[507, 15],⟨areaIndex (2,3,5),true,(73363/100000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 532, 519],⟨areaIndex (0,1,4),true,(196891/500000)⟩⟩, .regular ⟨.polynomial 32,[43, 3, 509],⟨areaIndex (0,2,8),true,(160073/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(160073/500000)⟩, ⟨areaIndex (0,1,4),true,(196891/500000)⟩, ⟨areaIndex (2,3,5),true,(73363/100000)⟩,
   ⟨areaIndex (1,3,5),true,(364653/500000)⟩, ⟨areaIndex (0,7,8),true,(66627/500000)⟩, ⟨areaIndex (3,8,9),true,(8389/62500)⟩,
   ⟨areaIndex (3,7,9),true,(70749/500000)⟩, ⟨areaIndex (2,4,7),true,(19049/125000)⟩, ⟨areaIndex (4,5,7),false,(634319/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(13227/25000)⟩, ⟨areaIndex (0,1,8),true,(103891/500000)⟩, ⟨areaIndex (3,4,7),false,(266413/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 35,[534, 4, 502],⟨areaIndex (0,4,7),true,(159627/500000)⟩⟩, .regular ⟨.polynomial 37,[525, 523, 20],⟨areaIndex (1,3,4),true,(8533/25000)⟩⟩,
   .regular ⟨.polynomial 38,[526, 522, 20],⟨areaIndex (1,3,8),true,(15989/50000)⟩⟩, .regular ⟨.polynomial 39,[516, 513, 19],⟨areaIndex (2,5,8),true,(4929/15625)⟩⟩,
   .regular ⟨.polynomial 40,[517, 26, 45],⟨areaIndex (2,5,9),true,(185369/500000)⟩⟩, .regular ⟨.polynomial 41,[510, 10, 504],⟨areaIndex (3,5,9),true,(10007/31250)⟩⟩,
   .regular ⟨.polynomial 43,[59, 1, 522, 521, 457],⟨areaIndex (2,4,9),true,(6017/50000)⟩⟩, .regular ⟨.polynomial 62,[522, 513, 0, 515, 35],⟨areaIndex (2,3,4),true,(120349/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[457, 36, 1, 516, 523],⟨areaIndex (3,4,9),false,(261339/1000000)⟩⟩, .regular ⟨.polynomial 9,[36, 514, 12, 5, 460],⟨areaIndex (1,5,8),true,(13459/50000)⟩⟩,
   .regular ⟨.polynomial 10,[525, 515, 6, 518, 461],⟨areaIndex (4,5,8),true,(20701/200000)⟩⟩, .regular ⟨.polynomial 44,[56, 533, 10, 535, 22],⟨areaIndex (0,1,7),true,(84013/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(84013/500000)⟩, ⟨areaIndex (4,5,8),true,(20701/200000)⟩, ⟨areaIndex (1,5,8),true,(13459/50000)⟩,
   ⟨areaIndex (3,4,9),false,(261339/1000000)⟩, ⟨areaIndex (2,3,4),true,(120349/1000000)⟩, ⟨areaIndex (2,4,9),true,(6017/50000)⟩,
   ⟨areaIndex (3,5,9),true,(10007/31250)⟩, ⟨areaIndex (2,5,9),true,(185369/500000)⟩, ⟨areaIndex (2,5,8),true,(4929/15625)⟩,
   ⟨areaIndex (1,3,8),true,(15989/50000)⟩, ⟨areaIndex (1,3,4),true,(8533/25000)⟩, ⟨areaIndex (0,4,7),true,(159627/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 45,[536, 19, 534, 55, 23],⟨areaIndex (1,2,7),true,(118849/1000000)⟩⟩, .regular ⟨.polynomial 58,[537, 55, 535, 19, 24],⟨areaIndex (1,7,9),true,(106043/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 519, 551, 10, 47],⟨areaIndex (0,5,8),true,(118561/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 557, 10, 554, 531, 551, 466],⟨areaIndex (0,4,9),true,(1843/5000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 546, 522, 60, 532, 15, 470],⟨areaIndex (0,3,7),true,(8107/50000)⟩⟩, .regular ⟨.polynomial 66,[57, 530, 55, 4, 562, 60, 501],⟨areaIndex (0,2,7),true,(93949/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 528, 523, 5, 15, 531, 53],⟨areaIndex (2,3,7),true,(188109/1000000)⟩⟩, .regular ⟨.polynomial 68,[17, 549, 558, 5, 20, 25, 475],⟨areaIndex (4,7,9),true,(162341/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 550, 58, 6, 565, 26, 476],⟨areaIndex (5,7,9),true,(15711/100000)⟩⟩, .regular ⟨.polynomial 51,[9, 4, 545],⟨areaIndex (0,1,3),true,(211583/500000)⟩⟩,
   .regular ⟨.polynomial 69,[4, 5, 3],⟨areaIndex (0,2,3),true,(222099/500000)⟩⟩, .regular ⟨.polynomial 67,[5, 553, 45],⟨areaIndex (0,2,9),true,(153811/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(153811/500000)⟩, ⟨areaIndex (0,2,3),true,(222099/500000)⟩, ⟨areaIndex (0,1,3),true,(211583/500000)⟩,
   ⟨areaIndex (5,7,9),true,(15711/100000)⟩, ⟨areaIndex (4,7,9),true,(162341/1000000)⟩, ⟨areaIndex (2,3,7),true,(188109/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93949/1000000)⟩, ⟨areaIndex (0,3,7),true,(8107/50000)⟩, ⟨areaIndex (0,4,9),true,(1843/5000)⟩,
   ⟨areaIndex (0,5,8),true,(118561/1000000)⟩, ⟨areaIndex (1,7,9),true,(106043/1000000)⟩, ⟨areaIndex (1,2,7),true,(118849/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 52,[561, 9, 529],⟨areaIndex (0,3,5),true,(304561/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 547, 32],⟨areaIndex (1,2,4),true,(364241/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 546, 536],⟨areaIndex (1,2,8),true,(304849/1000000)⟩⟩, .regular ⟨.polynomial 53,[511, 24, 532],⟨areaIndex (1,5,8),false,(577391/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[550, 14, 8],⟨areaIndex (1,4,9),true,(45173/125000)⟩⟩, .regular ⟨.polynomial 55,[480, 25, 534],⟨areaIndex (2,3,8),false,(31159/62500)⟩⟩,
   .regular ⟨.polynomial 21,[543, 52, 9],⟨areaIndex (2,5,9),true,(370783/1000000)⟩⟩, .regular ⟨.polynomial 22,[20, 533, 47],⟨areaIndex (4,5,7),true,(325961/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[30],⟨areaIndex (0,1,4),false,(16467/25000)⟩⟩, .regular ⟨.polynomial 24,[34],⟨areaIndex (1,3,4),false,(303109/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(629217/1000000)⟩⟩, .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 48] ⟨areaIndex (1,2,5),true,(9467/62500)⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(9467/62500)⟩, ⟨areaIndex (4,5,9),false,(629217/1000000)⟩, ⟨areaIndex (1,3,4),false,(303109/500000)⟩,
   ⟨areaIndex (0,1,4),false,(16467/25000)⟩, ⟨areaIndex (4,5,7),true,(325961/1000000)⟩, ⟨areaIndex (2,5,9),true,(370783/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(31159/62500)⟩, ⟨areaIndex (1,4,9),true,(45173/125000)⟩, ⟨areaIndex (1,5,8),false,(577391/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(304849/1000000)⟩, ⟨areaIndex (1,2,4),true,(364241/1000000)⟩, ⟨areaIndex (0,3,5),true,(304561/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.support 64 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [47, 51] ⟨areaIndex (0,3,4),false,(14223/25000)⟩, .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 3] ⟨areaIndex (1,2,3),true,(29679/200000)⟩,
   .regular ⟨.polynomial 28,[40],⟨areaIndex (3,4,5),false,(26637/100000)⟩⟩, .regular ⟨.polynomial 29,[31],⟨areaIndex (2,4,5),false,(879651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[496, 564, 23, 28, 16, 567, 556],⟨areaIndex (2,7,9),true,(120683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[8, 562, 575, 51, 8],⟨areaIndex (0,1,8),false,(11817/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[9, 563, 576, 52, 584, 16],⟨areaIndex (2,4,8),true,(74707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 564, 577, 53, 27, 14],⟨areaIndex (4,8,9),true,(103067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[538, 30, 574, 32, 583, 42, 550],⟨areaIndex (3,4,7),true,(77671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[539, 31, 575, 33, 582, 42, 50],⟨areaIndex (3,7,8),true,(4181/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[536, 5, 576, 28, 21, 48, 40],⟨areaIndex (3,5,7),true,(368031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[537, 6, 577, 29, 32, 43, 546],⟨areaIndex (5,7,8),true,(129469/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(129469/1000000)⟩, ⟨areaIndex (3,5,7),true,(368031/1000000)⟩, ⟨areaIndex (3,7,8),true,(4181/31250)⟩,
   ⟨areaIndex (3,4,7),true,(77671/500000)⟩, ⟨areaIndex (4,8,9),true,(103067/1000000)⟩, ⟨areaIndex (2,4,8),true,(74707/500000)⟩,
   ⟨areaIndex (0,1,8),false,(11817/25000)⟩, ⟨areaIndex (2,7,9),true,(120683/1000000)⟩, ⟨areaIndex (2,4,5),false,(879651/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(26637/100000)⟩, ⟨areaIndex (1,2,3),true,(29679/200000)⟩, ⟨areaIndex (0,3,4),false,(14223/25000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 555, 582, 585, 578, 54, 28],⟨areaIndex (7,8,9),true,(56131/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 4, 571, 573, 16, 12],⟨areaIndex (0,4,7),false,(271931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[534, 555, 40, 47, 12, 52],⟨areaIndex (2,3,8),true,(125433/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[535, 556, 41, 48, 15, 502],⟨areaIndex (2,5,8),false,(257333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[61, 6, 572, 576, 597, 27, 37],⟨areaIndex (0,5,7),true,(3367/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[504, 6, 566, 34, 502, 14],⟨areaIndex (3,4,7),false,(53281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[505, 7, 567, 35, 508, 560, 19],⟨areaIndex (4,7,9),false,(424013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[506, 560, 51, 4, 602, 33, 600],⟨areaIndex (0,1,8),true,(25979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[507, 561, 52, 5, 18, 540],⟨areaIndex (1,3,8),false,(132261/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[508, 562, 53, 6, 506, 18],⟨areaIndex (3,4,8),false,(47153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[18, 26, 571, 65, 18],⟨areaIndex (4,5,7),false,(634259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 11, 569, 572, 574, 16],⟨areaIndex (2,4,7),true,(38101/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(38101/250000)⟩, ⟨areaIndex (4,5,7),false,(634259/1000000)⟩, ⟨areaIndex (3,4,8),false,(47153/250000)⟩,
   ⟨areaIndex (1,3,8),false,(132261/250000)⟩, ⟨areaIndex (0,1,8),true,(25979/125000)⟩, ⟨areaIndex (4,7,9),false,(424013/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(53281/200000)⟩, ⟨areaIndex (0,5,7),true,(3367/25000)⟩, ⟨areaIndex (2,5,8),false,(257333/500000)⟩,
   ⟨areaIndex (2,3,8),true,(125433/500000)⟩, ⟨areaIndex (0,4,7),false,(271931/500000)⟩, ⟨areaIndex (7,8,9),true,(56131/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 12, 570, 573, 576, 54, 65],⟨areaIndex (3,7,9),true,(35377/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 13, 563, 50, 567, 55, 0],⟨areaIndex (3,8,9),true,(134233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 561, 18, 51, 61, 9, 592],⟨areaIndex (0,7,8),true,(33317/250000)⟩⟩, .support 70 ⟨areaIndex (2,3,9), areaIndex (3,4,9), areaIndex (2,4,9), (3568321/1000000)⟩ [517, 54] ⟨areaIndex (2,3,9),false,(330183/1000000)⟩,
   .regular ⟨.polynomial 30,[584, 16],⟨areaIndex (1,3,5),true,(729319/1000000)⟩⟩, .regular ⟨.polynomial 31,[575, 19],⟨areaIndex (2,3,5),true,(366821/500000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 600, 587],⟨areaIndex (0,1,4),true,(49229/125000)⟩⟩, .regular ⟨.polynomial 32,[49, 4, 577],⟨areaIndex (0,2,8),true,(320217/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[602, 5, 570],⟨areaIndex (0,4,7),true,(79817/250000)⟩⟩, .regular ⟨.polynomial 37,[593, 591, 24],⟨areaIndex (1,3,4),true,(170671/500000)⟩⟩,
   .regular ⟨.polynomial 38,[594, 590, 24],⟨areaIndex (1,3,8),true,(19987/62500)⟩⟩, .regular ⟨.polynomial 39,[584, 581, 23],⟨areaIndex (2,5,8),true,(315469/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(315469/1000000)⟩, ⟨areaIndex (1,3,8),true,(19987/62500)⟩, ⟨areaIndex (1,3,4),true,(170671/500000)⟩,
   ⟨areaIndex (0,4,7),true,(79817/250000)⟩, ⟨areaIndex (0,2,8),true,(320217/1000000)⟩, ⟨areaIndex (0,1,4),true,(49229/125000)⟩,
   ⟨areaIndex (2,3,5),true,(366821/500000)⟩, ⟨areaIndex (1,3,5),true,(729319/1000000)⟩, ⟨areaIndex (2,3,9),false,(330183/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(33317/250000)⟩, ⟨areaIndex (3,8,9),true,(134233/1000000)⟩, ⟨areaIndex (3,7,9),true,(35377/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 40,[585, 31, 51],⟨areaIndex (2,5,9),true,(370793/1000000)⟩⟩, .regular ⟨.polynomial 41,[578, 11, 572],⟨areaIndex (3,5,9),true,(320233/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[63, 576, 26],⟨areaIndex (4,5,7),true,(162987/500000)⟩⟩, .regular ⟨.polynomial 43,[67, 2, 591, 590, 526],⟨areaIndex (2,4,9),true,(3009/25000)⟩⟩,
   .regular ⟨.polynomial 72,[53, 582, 615, 592, 525],⟨areaIndex (0,3,9),true,(43959/200000)⟩⟩, .regular ⟨.polynomial 62,[592, 583, 1, 585, 42],⟨areaIndex (2,3,4),true,(30091/250000)⟩⟩,
   .regular ⟨.polynomial 63,[623, 12, 53, 42, 562],⟨areaIndex (0,2,5),true,(14437/125000)⟩⟩, .regular ⟨.polynomial 9,[43, 584, 14, 7, 530],⟨areaIndex (1,5,8),true,(673/2500)⟩⟩,
   .regular ⟨.polynomial 10,[595, 585, 8, 588, 531],⟨areaIndex (4,5,8),true,(51753/500000)⟩⟩, .regular ⟨.polynomial 73,[532, 46, 8, 589, 596],⟨areaIndex (3,5,9),false,(386323/500000)⟩⟩,
   .regular ⟨.polynomial 44,[65, 604, 13, 606, 28],⟨areaIndex (0,1,7),true,(33611/200000)⟩⟩, .regular ⟨.polynomial 45,[607, 23, 605, 64, 29],⟨areaIndex (1,2,7),true,(11887/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11887/100000)⟩, ⟨areaIndex (0,1,7),true,(33611/200000)⟩, ⟨areaIndex (3,5,9),false,(386323/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51753/500000)⟩, ⟨areaIndex (1,5,8),true,(673/2500)⟩, ⟨areaIndex (0,2,5),true,(14437/125000)⟩,
   ⟨areaIndex (2,3,4),true,(30091/250000)⟩, ⟨areaIndex (0,3,9),true,(43959/200000)⟩, ⟨areaIndex (2,4,9),true,(3009/25000)⟩,
   ⟨areaIndex (4,5,7),true,(162987/500000)⟩, ⟨areaIndex (3,5,9),true,(320233/1000000)⟩, ⟨areaIndex (2,5,9),true,(370793/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 74,[608, 9, 606, 37, 30],⟨areaIndex (1,5,7),true,(242271/1000000)⟩⟩, .regular ⟨.polynomial 58,[609, 65, 607, 24, 31],⟨areaIndex (1,7,9),true,(106071/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[44, 28, 623, 607, 15],⟨areaIndex (0,4,8),false,(12587/50000)⟩⟩, .regular ⟨.polynomial 47,[19, 592, 624, 15, 57],⟨areaIndex (0,5,8),true,(59291/500000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 630, 15, 627, 604, 624, 539],⟨areaIndex (0,4,9),true,(368623/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 619, 595, 71, 605, 20, 543],⟨areaIndex (0,3,7),true,(81083/500000)⟩⟩,
   .regular ⟨.polynomial 66,[68, 603, 65, 6, 635, 71, 574],⟨areaIndex (0,2,7),true,(3759/40000)⟩⟩, .regular ⟨.polynomial 15,[26, 601, 596, 7, 20, 604, 63],⟨areaIndex (2,3,7),true,(301/1600)⟩⟩,
   .regular ⟨.polynomial 68,[22, 622, 631, 6, 25, 31, 548],⟨areaIndex (4,7,9),true,(16237/100000)⟩⟩, .regular ⟨.polynomial 17,[28, 623, 68, 7, 638, 32, 549],⟨areaIndex (5,7,9),true,(157131/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 4, 618],⟨areaIndex (0,1,3),true,(423221/1000000)⟩⟩, .regular ⟨.polynomial 75,[4, 32, 605],⟨areaIndex (0,2,8),true,(320243/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(320243/1000000)⟩, ⟨areaIndex (0,1,3),true,(423221/1000000)⟩, ⟨areaIndex (5,7,9),true,(157131/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(16237/100000)⟩, ⟨areaIndex (2,3,7),true,(301/1600)⟩, ⟨areaIndex (0,2,7),true,(3759/40000)⟩,
   ⟨areaIndex (0,3,7),true,(81083/500000)⟩, ⟨areaIndex (0,4,9),true,(368623/1000000)⟩, ⟨areaIndex (0,5,8),true,(59291/500000)⟩,
   ⟨areaIndex (0,4,8),false,(12587/50000)⟩, ⟨areaIndex (1,7,9),true,(106071/1000000)⟩, ⟨areaIndex (1,5,7),true,(242271/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 67,[5, 626, 55],⟨areaIndex (0,2,9),true,(153829/500000)⟩⟩, .regular ⟨.polynomial 52,[634, 9, 602],⟨areaIndex (0,3,5),true,(152291/500000)⟩⟩,
   .regular ⟨.polynomial 76,[48, 628, 43],⟨areaIndex (0,4,9),false,(6999/8000)⟩⟩, .regular ⟨.polynomial 18,[15, 621, 39],⟨areaIndex (1,2,4),true,(182137/500000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 620, 610],⟨areaIndex (1,2,8),true,(30487/100000)⟩⟩, .regular ⟨.polynomial 53,[585, 30, 606],⟨areaIndex (1,5,8),false,(577379/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[623, 22, 21],⟨areaIndex (1,4,5),true,(232853/500000)⟩⟩, .regular ⟨.polynomial 54,[625, 17, 10],⟨areaIndex (1,4,9),true,(361441/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[19, 18, 10],⟨areaIndex (1,5,9),true,(505473/1000000)⟩⟩, .regular ⟨.polynomial 79,[625, 19, 56],⟨areaIndex (1,8,9),true,(311333/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[557, 14, 619],⟨areaIndex (3,5,7),false,(5007/8000)⟩⟩, .regular ⟨.polynomial 21,[620, 66, 13],⟨areaIndex (2,5,9),true,(185407/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(185407/500000)⟩, ⟨areaIndex (3,5,7),false,(5007/8000)⟩, ⟨areaIndex (1,8,9),true,(311333/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(505473/1000000)⟩, ⟨areaIndex (1,4,9),true,(361441/1000000)⟩, ⟨areaIndex (1,4,5),true,(232853/500000)⟩,
   ⟨areaIndex (1,5,8),false,(577379/1000000)⟩, ⟨areaIndex (1,2,8),true,(30487/100000)⟩, ⟨areaIndex (1,2,4),true,(182137/500000)⟩,
   ⟨areaIndex (0,4,9),false,(6999/8000)⟩, ⟨areaIndex (0,3,5),true,(152291/500000)⟩, ⟨areaIndex (0,2,9),true,(153829/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 22,[27, 610, 60],⟨areaIndex (4,5,7),true,(13039/40000)⟩⟩, .regular ⟨.polynomial 24,[39],⟨areaIndex (0,1,4),false,(329329/500000)⟩⟩,
   .regular ⟨.polynomial 24,[43],⟨areaIndex (1,3,4),false,(75771/125000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(314593/500000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [11, 60] ⟨areaIndex (1,2,5),true,(151491/1000000)⟩, .support 64 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [59, 63] ⟨areaIndex (0,3,4),false,(284399/500000)⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [14, 3] ⟨areaIndex (1,2,3),true,(148427/1000000)⟩, .regular ⟨.polynomial 28,[49],⟨areaIndex (3,4,5),false,(133179/500000)⟩⟩,
   .regular ⟨.polynomial 29,[38],⟨areaIndex (2,4,5),false,(219909/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[573, 641, 27, 34, 20, 644, 633],⟨areaIndex (2,7,9),true,(7543/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[8, 639, 652, 62, 8],⟨areaIndex (0,1,8),false,(236329/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[9, 640, 653, 63, 617, 606],⟨areaIndex (1,2,8),false,(79121/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(79121/125000)⟩, ⟨areaIndex (0,1,8),false,(236329/500000)⟩, ⟨areaIndex (2,7,9),true,(7543/62500)⟩,
   ⟨areaIndex (2,4,5),false,(219909/250000)⟩, ⟨areaIndex (3,4,5),false,(133179/500000)⟩, ⟨areaIndex (1,2,3),true,(148427/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(284399/500000)⟩, ⟨areaIndex (1,2,5),true,(151491/1000000)⟩, ⟨areaIndex (4,5,9),false,(314593/500000)⟩,
   ⟨areaIndex (1,3,4),false,(75771/125000)⟩, ⟨areaIndex (0,1,4),false,(329329/500000)⟩, ⟨areaIndex (4,5,7),true,(13039/40000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[10, 641, 654, 64, 614, 603],⟨areaIndex (1,8,9),false,(701951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[11, 642, 655, 65, 663, 21],⟨areaIndex (2,4,8),true,(9339/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[12, 643, 656, 66, 33, 18],⟨areaIndex (4,8,9),true,(51541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[617, 37, 653, 40, 662, 53, 629],⟨areaIndex (3,4,7),true,(19419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[618, 38, 654, 41, 661, 53, 62],⟨areaIndex (3,7,8),true,(66899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[617, 3, 659, 29, 15, 25],⟨areaIndex (1,4,8),false,(311481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[616, 8, 656, 35, 28, 60, 52],⟨areaIndex (3,5,7),true,(7361/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[617, 9, 657, 36, 39, 55, 626],⟨areaIndex (5,7,8),true,(64737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[8, 638, 648, 44, 8],⟨areaIndex (1,2,7),false,(55871/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[18, 5, 651, 653, 19, 15],⟨areaIndex (0,4,7),false,(543819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[614, 3, 45, 654, 614],⟨areaIndex (1,5,7),false,(529121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,5, false⟩,[615, 636, 51, 60, 626, 619],⟨areaIndex (0,5,8),false,(277993/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(277993/500000)⟩, ⟨areaIndex (1,5,7),false,(529121/1000000)⟩, ⟨areaIndex (0,4,7),false,(543819/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(55871/125000)⟩, ⟨areaIndex (5,7,8),true,(64737/500000)⟩, ⟨areaIndex (3,5,7),true,(7361/20000)⟩,
   ⟨areaIndex (1,4,8),false,(311481/1000000)⟩, ⟨areaIndex (3,7,8),true,(66899/500000)⟩, ⟨areaIndex (3,4,7),true,(19419/125000)⟩,
   ⟨areaIndex (4,8,9),true,(51541/500000)⟩, ⟨areaIndex (2,4,8),true,(9339/62500)⟩, ⟨areaIndex (1,8,9),false,(701951/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[616, 637, 52, 61, 17, 66],⟨areaIndex (2,3,8),true,(125441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[617, 638, 53, 62, 20, 584],⟨areaIndex (2,5,8),false,(514653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[77, 9, 654, 658, 679, 36, 46],⟨areaIndex (0,5,7),true,(13469/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[586, 8, 648, 43, 586],⟨areaIndex (2,3,7),false,(8919/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[587, 9, 649, 44, 585, 20],⟨areaIndex (3,4,7),false,(133201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[588, 642, 65, 4, 24, 72],⟨areaIndex (1,5,8),true,(269201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,7, true⟩,[589, 643, 66, 5, 54, 662, 7],⟨areaIndex (1,7,8),false,(30787/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[590, 644, 67, 6, 588, 23],⟨areaIndex (3,4,8),false,(47151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[591, 645, 68, 7, 76, 58],⟨areaIndex (3,8,9),false,(22927/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[24, 32, 654, 81, 24],⟨areaIndex (4,5,7),false,(79279/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 14, 652, 655, 658, 68, 80],⟨areaIndex (3,7,9),true,(17689/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[9, 15, 653, 656, 9],⟨areaIndex (5,7,8),false,(328653/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(328653/1000000)⟩, ⟨areaIndex (3,7,9),true,(17689/125000)⟩, ⟨areaIndex (4,5,7),false,(79279/125000)⟩,
   ⟨areaIndex (3,8,9),false,(22927/50000)⟩, ⟨areaIndex (3,4,8),false,(47151/250000)⟩, ⟨areaIndex (1,7,8),false,(30787/125000)⟩,
   ⟨areaIndex (1,5,8),true,(269201/1000000)⟩, ⟨areaIndex (3,4,7),false,(133201/500000)⟩, ⟨areaIndex (2,3,7),false,(8919/20000)⟩,
   ⟨areaIndex (0,5,7),true,(13469/100000)⟩, ⟨areaIndex (2,5,8),false,(514653/1000000)⟩, ⟨areaIndex (2,3,8),true,(125441/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 16, 646, 63, 650, 70, 1],⟨areaIndex (3,8,9),true,(134237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[33, 644, 22, 64, 76, 10, 675],⟨areaIndex (0,7,8),true,(66637/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(66637/500000)⟩, ⟨areaIndex (3,8,9),true,(134237/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(423221/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (0,1,4),true,(49229/125000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),false,(236329/500000)⟩, ⟨areaIndex (0,1,9),false,(27472805323/40000000000)⟩,
   ⟨areaIndex (0,2,3),false,(881948443311/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(14437/125000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(3759/40000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,4),false,(284399/500000)⟩, ⟨areaIndex (0,3,5),true,(152291/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(43959/200000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(79817/250000)⟩, ⟨areaIndex (0,4,7),false,(543819/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),false,(12587/50000)⟩, ⟨areaIndex (0,4,9),true,(368623/1000000)⟩, ⟨areaIndex (0,4,9),false,(6999/8000)⟩,
   ⟨areaIndex (0,5,8),true,(59291/500000)⟩, ⟨areaIndex (0,5,8),false,(277993/500000)⟩, ⟨areaIndex (0,7,8),true,(66637/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(151491/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(11887/100000)⟩, ⟨areaIndex (1,2,7),false,(55871/125000)⟩,
   ⟨areaIndex (1,2,8),true,(30487/100000)⟩, ⟨areaIndex (1,3,4),true,(170671/500000)⟩, ⟨areaIndex (1,3,4),false,(75771/125000)⟩,
   ⟨areaIndex (1,3,5),true,(729319/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(19987/62500)⟩, ⟨areaIndex (1,4,5),true,(232853/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(311481/1000000)⟩, ⟨areaIndex (1,5,8),true,(269201/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(577379/1000000)⟩, ⟨areaIndex (1,5,9),true,(505473/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),false,(30787/125000)⟩, ⟨areaIndex (1,8,9),true,(311333/1000000)⟩, ⟨areaIndex (1,8,9),false,(701951/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(30091/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(366821/500000)⟩,
   ⟨areaIndex (2,3,7),true,(301/1600)⟩, ⟨areaIndex (2,3,7),false,(8919/20000)⟩, ⟨areaIndex (2,3,8),true,(125441/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(219909/250000)⟩,
   ⟨areaIndex (2,4,8),true,(9339/62500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(315469/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(7543/62500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(133179/500000)⟩, ⟨areaIndex (3,4,7),true,(19419/125000)⟩, ⟨areaIndex (3,4,7),false,(133201/500000)⟩,
   ⟨areaIndex (3,4,8),false,(47151/250000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(7361/20000)⟩,
   ⟨areaIndex (3,5,7),false,(5007/8000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(320233/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(134237/1000000)⟩, ⟨areaIndex (3,8,9),false,(22927/50000)⟩, ⟨areaIndex (4,5,7),false,(79279/125000)⟩,
   ⟨areaIndex (4,5,8),true,(51753/500000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(64737/500000)⟩,
   ⟨areaIndex (5,7,8),false,(328653/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpmStage2
