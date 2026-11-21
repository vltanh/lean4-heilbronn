module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((164161/1000000),(605743/1000000)), ((22253/200000),(107667/200000)), ((78053/200000),(881577/1000000)), ((104643/250000),(907/1000)), ((126391/1000000),(107667/200000)), ((323249/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((117441/500000),(69903/100000)), ((12073/100000),(19823/40000)), ((128843/250000),(907/1000)), ((51499/125000),(426077/500000)), ((71/100),(1)), ((12073/100000),(10653/20000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (1,5,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(20331/25000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(3270438609/4000000000)⟩,
   ⟨areaIndex (2,4,5),false,(164917933371/250000000000)⟩, ⟨areaIndex (2,3,5),false,(192741071/200000000)⟩, ⟨areaIndex (2,3,4),false,(424534359/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(3792001209/4000000000)⟩, ⟨areaIndex (1,4,9),false,(44345441901/50000000000)⟩, ⟨areaIndex (1,3,5),false,(197930471/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(110300459991/125000000000)⟩, ⟨areaIndex (0,3,5),false,(835839/1000000)⟩, ⟨areaIndex (0,3,4),false,(803683739299/1000000000000)⟩,
   ⟨areaIndex (0,2,9),false,(115443472071/200000000000)⟩, ⟨areaIndex (0,2,3),false,(871324242289/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(119522061471/200000000000)⟩,
   ⟨areaIndex (0,1,5),false,(89992277613/200000000000)⟩, ⟨areaIndex (0,1,3),false,(153584037419/200000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(30260982187/250000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(289160767363/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(56874049643/500000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (20331/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (3270438609/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (164917933371/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (192741071/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (424534359/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (3792001209/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (44345441901/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197930471/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (110300459991/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (835839/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (803683739299/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (115443472071/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (871324242289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (119522061471/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (89992277613/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (153584037419/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (30260982187/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (289160767363/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (56874049643/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 1 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 3 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 1 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 9 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 0 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 3 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 0 1 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 9 2 4 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 0 1 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 8 9 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,8) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,4,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 8 0 1 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 1 7 2 3 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 0 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,5,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,4) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 1 7 2 4 8 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 7 0 1 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 7 1 3 4 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 7 0 1 3 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,2,7,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (1,3,5) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (2,3,5) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (3,4,9) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (3,5,9) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨3,4,7,8,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 0 7 1 3 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 1 8 2 3 5 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (2,3,5,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (3,4,8,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (1,5,8) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,2,4,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (1,2,3,7)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (1,3,5,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 41, 25],⟨areaIndex (1,3,8),false,(127601/250000)⟩⟩, .regular ⟨.polynomial 1,[5, 37, 23],⟨areaIndex (2,5,8),false,(388853/500000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 57, 64, 59, 18],⟨areaIndex (0,5,9),true,(28157/250000)⟩⟩, .regular ⟨.polynomial 3,[71, 48, 68, 53, 19],⟨areaIndex (1,2,5),true,(9531/100000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 48, 51, 50, 11],⟨areaIndex (1,2,3),true,(102027/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 37, 42, 38, 8],⟨areaIndex (2,3,7),true,(34293/250000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 31, 62, 52, 17],⟨areaIndex (1,3,8),true,(7037/62500)⟩⟩, .regular ⟨.polynomial 7,[2, 31, 53, 42, 12],⟨areaIndex (1,3,9),true,(5477/50000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 31, 53, 40, 12],⟨areaIndex (1,5,7),true,(18913/200000)⟩⟩, .regular ⟨.polynomial 9,[43, 30, 39, 35, 13],⟨areaIndex (4,5,9),true,(6731/62500)⟩⟩,
   .regular ⟨.polynomial 10,[73, 35, 66, 51, 9],⟨areaIndex (0,4,8),true,(12709/125000)⟩⟩, .regular ⟨.polynomial 11,[57, 69, 35, 79, 3, 72, 24],⟨areaIndex (1,4,9),true,(143537/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(143537/500000)⟩, ⟨areaIndex (0,4,8),true,(12709/125000)⟩, ⟨areaIndex (4,5,9),true,(6731/62500)⟩,
   ⟨areaIndex (1,5,7),true,(18913/200000)⟩, ⟨areaIndex (1,3,9),true,(5477/50000)⟩, ⟨areaIndex (1,3,8),true,(7037/62500)⟩,
   ⟨areaIndex (2,3,7),true,(34293/250000)⟩, ⟨areaIndex (1,2,3),true,(102027/1000000)⟩, ⟨areaIndex (1,2,5),true,(9531/100000)⟩,
   ⟨areaIndex (0,5,9),true,(28157/250000)⟩, ⟨areaIndex (2,5,8),false,(388853/500000)⟩, ⟨areaIndex (1,3,8),false,(127601/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 63, 33, 71, 47, 64, 14],⟨areaIndex (0,3,7),true,(121253/1000000)⟩⟩, .regular ⟨.polynomial 13,[37, 76, 1, 69, 5, 2, 22],⟨areaIndex (0,8,9),true,(131091/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 0, 54, 67, 55, 65, 28],⟨areaIndex (4,7,8),true,(108817/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 66, 47, 68, 48, 12, 27],⟨areaIndex (4,5,7),true,(109687/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 57, 38, 82, 72, 59, 25],⟨areaIndex (0,5,8),true,(353/3125)⟩⟩, .regular ⟨.polynomial 17,[37, 13, 57, 54, 10, 49, 15],⟨areaIndex (1,3,7),true,(107851/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[84, 40, 59, 75, 81, 44, 26],⟨areaIndex (0,4,8),true,(57781/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 54, 51, 43, 52, 40, 22],⟨areaIndex (3,7,9),true,(94129/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 71, 77, 59, 85, 0, 36],⟨areaIndex (5,7,9),true,(32309/250000)⟩⟩, .regular ⟨.polynomial 21,[47, 48, 55, 40, 58, 38, 26],⟨areaIndex (5,8,9),true,(2919/25000)⟩⟩,
   .regular ⟨.polynomial 22,[86, 9, 4],⟨areaIndex (0,1,3),true,(40263/125000)⟩⟩, .regular ⟨.polynomial 23,[82, 10, 17],⟨areaIndex (0,2,3),true,(14057/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(14057/40000)⟩, ⟨areaIndex (0,1,3),true,(40263/125000)⟩, ⟨areaIndex (5,8,9),true,(2919/25000)⟩,
   ⟨areaIndex (5,7,9),true,(32309/250000)⟩, ⟨areaIndex (3,7,9),true,(94129/1000000)⟩, ⟨areaIndex (0,4,8),true,(57781/500000)⟩,
   ⟨areaIndex (1,3,7),true,(107851/1000000)⟩, ⟨areaIndex (0,5,8),true,(353/3125)⟩, ⟨areaIndex (4,5,7),true,(109687/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(108817/1000000)⟩, ⟨areaIndex (0,8,9),true,(131091/1000000)⟩, ⟨areaIndex (0,3,7),true,(121253/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[80, 5, 49],⟨areaIndex (0,3,4),true,(150781/500000)⟩⟩, .regular ⟨.polynomial 25,[81, 8, 47],⟨areaIndex (0,3,5),true,(3737/12500)⟩⟩,
   .regular ⟨.polynomial 26,[68, 66, 11],⟨areaIndex (1,4,8),true,(294817/1000000)⟩⟩, .regular ⟨.polynomial 27,[60, 59, 11],⟨areaIndex (2,4,5),true,(295687/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 56, 7],⟨areaIndex (2,5,9),true,(78809/250000)⟩⟩, .regular ⟨.polynomial 29,[51, 48, 7],⟨areaIndex (3,5,9),true,(7569/25000)⟩⟩,
   .regular ⟨.polynomial 30,[25],⟨areaIndex (1,2,5),true,(102027/1000000)⟩⟩, .regular ⟨.polynomial 31,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[69],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(704313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[50, 16, 21, 98, 92, 81, 69],⟨areaIndex (2,7,9),true,(59561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[49, 74, 86, 99, 10, 81, 59],⟨areaIndex (3,4,7),true,(347093/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(347093/1000000)⟩, ⟨areaIndex (2,7,9),true,(59561/500000)⟩, ⟨areaIndex (2,3,4),false,(704313/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(102027/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(7569/25000)⟩, ⟨areaIndex (2,5,9),true,(78809/250000)⟩, ⟨areaIndex (2,4,5),true,(295687/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(294817/1000000)⟩, ⟨areaIndex (0,3,5),true,(3737/12500)⟩, ⟨areaIndex (0,3,4),true,(150781/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[50, 75, 87, 100, 92, 29, 55],⟨areaIndex (3,7,8),true,(6003/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[51, 76, 88, 101, 18, 10, 54],⟨areaIndex (4,7,8),true,(127917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[50, 3, 89, 97, 12, 75, 8],⟨areaIndex (3,5,7),true,(18161/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[51, 4, 90, 98, 93, 11, 29],⟨areaIndex (4,5,7),true,(16003/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[52, 5, 91, 99, 23, 71, 18],⟨areaIndex (5,7,8),true,(35081/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[52, 66, 22, 97, 18, 87],⟨areaIndex (1,3,8),true,(5879/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[52, 64, 25, 98, 58, 57],⟨areaIndex (0,1,8),false,(6471/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[53, 65, 26, 99, 109, 52, 86],⟨areaIndex (1,4,8),false,(329959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[54, 66, 27, 100, 109, 52],⟨areaIndex (1,5,8),false,(759077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[55, 67, 28, 101, 21, 82],⟨areaIndex (2,3,8),true,(116319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[56, 68, 29, 102, 106, 14],⟨areaIndex (2,5,8),false,(694817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[57, 69, 30, 103, 105, 82, 18],⟨areaIndex (2,8,9),true,(69211/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(69211/500000)⟩, ⟨areaIndex (2,5,8),false,(694817/1000000)⟩, ⟨areaIndex (2,3,8),true,(116319/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(759077/1000000)⟩, ⟨areaIndex (1,4,8),false,(329959/500000)⟩, ⟨areaIndex (0,1,8),false,(6471/10000)⟩,
   ⟨areaIndex (1,3,8),true,(5879/50000)⟩, ⟨areaIndex (5,7,8),true,(35081/250000)⟩, ⟨areaIndex (4,5,7),true,(16003/125000)⟩,
   ⟨areaIndex (3,5,7),true,(18161/50000)⟩, ⟨areaIndex (4,7,8),true,(127917/1000000)⟩, ⟨areaIndex (3,7,8),true,(6003/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[57, 12, 90, 30, 113, 22, 102],⟨areaIndex (0,5,7),true,(57353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[58, 74, 22, 7, 114, 23, 103],⟨areaIndex (0,5,8),true,(40453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[6, 12, 90, 92, 96, 8],⟨areaIndex (1,3,7),true,(114373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 10, 91, 42, 46, 88, 5],⟨areaIndex (2,3,7),true,(88167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[7, 11, 92, 43, 99, 23, 4],⟨areaIndex (2,7,9),true,(62943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[21, 14, 85, 1, 21],⟨areaIndex (2,3,7),false,(22539/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[22, 15, 86, 2, 22],⟨areaIndex (3,5,7),false,(318833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[58, 15, 87, 88, 21, 22],⟨areaIndex (3,4,7),false,(274433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[59, 16, 88, 89, 91, 80, 26],⟨areaIndex (3,7,9),true,(148793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 16, 86, 89, 125, 122, 120],⟨areaIndex (0,1,7),true,(23579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 20, 21, 83, 104, 7],⟨areaIndex (1,3,8),true,(17603/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[60, 76, 78, 84, 7, 92, 6],⟨areaIndex (2,7,8),true,(54287/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(54287/500000)⟩, ⟨areaIndex (1,3,8),true,(17603/125000)⟩, ⟨areaIndex (0,1,7),true,(23579/200000)⟩,
   ⟨areaIndex (3,7,9),true,(148793/1000000)⟩, ⟨areaIndex (3,4,7),false,(274433/500000)⟩, ⟨areaIndex (3,5,7),false,(318833/500000)⟩,
   ⟨areaIndex (2,3,7),false,(22539/50000)⟩, ⟨areaIndex (2,7,9),true,(62943/500000)⟩, ⟨areaIndex (2,3,7),true,(88167/500000)⟩,
   ⟨areaIndex (1,3,7),true,(114373/1000000)⟩, ⟨areaIndex (0,5,8),true,(40453/250000)⟩, ⟨areaIndex (0,5,7),true,(57353/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[61, 77, 79, 85, 21, 20, 39],⟨areaIndex (5,7,8),true,(19963/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 24, 83, 98, 9],⟨areaIndex (2,3,8),true,(521/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[62, 40, 81, 84, 49, 13, 113],⟨areaIndex (0,7,8),true,(49769/500000)⟩⟩, .regular ⟨.polynomial 33,[103, 26],⟨areaIndex (1,3,4),true,(347949/500000)⟩⟩,
   .regular ⟨.polynomial 34,[104, 27],⟨areaIndex (1,3,5),true,(347949/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 28],⟨areaIndex (2,3,5),true,(44467/62500)⟩⟩,
   .regular ⟨.polynomial 36,[8, 53, 15],⟨areaIndex (0,1,3),true,(353521/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 4, 107],⟨areaIndex (0,1,8),true,(310433/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[127, 119, 15],⟨areaIndex (0,2,9),true,(155943/500000)⟩⟩, .regular ⟨.polynomial 39,[125, 19, 91],⟨areaIndex (0,3,5),true,(86953/250000)⟩⟩,
   .regular ⟨.polynomial 0,[79, 11, 95],⟨areaIndex (1,4,8),false,(32429/50000)⟩⟩, .regular ⟨.polynomial 40,[113, 111, 33],⟨areaIndex (1,4,8),true,(313917/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(313917/1000000)⟩, ⟨areaIndex (1,4,8),false,(32429/50000)⟩, ⟨areaIndex (0,3,5),true,(86953/250000)⟩,
   ⟨areaIndex (0,2,9),true,(155943/500000)⟩, ⟨areaIndex (0,1,8),true,(310433/1000000)⟩, ⟨areaIndex (0,1,3),true,(353521/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(44467/62500)⟩, ⟨areaIndex (1,3,5),true,(347949/500000)⟩, ⟨areaIndex (1,3,4),true,(347949/500000)⟩,
   ⟨areaIndex (0,7,8),true,(49769/500000)⟩, ⟨areaIndex (2,3,8),true,(521/4000)⟩, ⟨areaIndex (5,7,8),true,(19963/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[40, 10, 94],⟨areaIndex (2,5,8),false,(547/800)⟩⟩, .regular ⟨.polynomial 41,[106, 105, 33],⟨areaIndex (2,4,5),true,(39253/125000)⟩⟩,
   .regular ⟨.polynomial 42,[106, 14, 13],⟨areaIndex (2,5,8),true,(180639/500000)⟩⟩, .regular ⟨.polynomial 43,[107, 22, 54],⟨areaIndex (2,5,9),true,(174061/500000)⟩⟩,
   .regular ⟨.polynomial 4,[125, 68, 123, 12, 83],⟨areaIndex (1,2,3),true,(107429/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 117, 18, 119, 6],⟨areaIndex (1,3,7),true,(119977/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 102, 14, 113, 44],⟨areaIndex (1,3,9),true,(33611/250000)⟩⟩, .regular ⟨.polynomial 45,[15, 42, 1, 104, 23],⟨areaIndex (1,3,8),true,(71053/500000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 43, 28, 102, 25],⟨areaIndex (2,3,8),true,(66441/500000)⟩⟩, .regular ⟨.polynomial 8,[50, 42, 16, 113, 49],⟨areaIndex (1,5,7),true,(28053/250000)⟩⟩,
   .regular ⟨.polynomial 47,[115, 43, 114, 46, 28],⟨areaIndex (4,5,7),true,(9159/62500)⟩⟩, .regular ⟨.polynomial 12,[17, 134, 53, 142, 118, 34, 85],⟨areaIndex (0,3,7),true,(32103/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(32103/250000)⟩, ⟨areaIndex (4,5,7),true,(9159/62500)⟩, ⟨areaIndex (1,5,7),true,(28053/250000)⟩,
   ⟨areaIndex (2,3,8),true,(66441/500000)⟩, ⟨areaIndex (1,3,8),true,(71053/500000)⟩, ⟨areaIndex (1,3,9),true,(33611/250000)⟩,
   ⟨areaIndex (1,3,7),true,(119977/1000000)⟩, ⟨areaIndex (1,2,3),true,(107429/1000000)⟩, ⟨areaIndex (2,5,9),true,(174061/500000)⟩,
   ⟨areaIndex (2,5,8),true,(180639/500000)⟩, ⟨areaIndex (2,4,5),true,(39253/125000)⟩, ⟨areaIndex (2,5,8),false,(547/800)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[47, 53, 124, 18, 4, 116, 11],⟨areaIndex (1,3,7),true,(130431/1000000)⟩⟩, .regular ⟨.polynomial 48,[18, 103, 15, 13, 150, 110, 93],⟨areaIndex (0,4,8),true,(76143/500000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 103, 10, 111, 121, 104, 86],⟨areaIndex (2,4,8),true,(131807/1000000)⟩⟩, .regular ⟨.polynomial 20,[22, 138, 17, 126, 152, 30, 103],⟨areaIndex (5,7,9),true,(144419/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[114, 40, 14, 107, 22, 105, 54],⟨areaIndex (5,8,9),true,(153687/1000000)⟩⟩, .regular ⟨.polynomial 24,[145, 3, 114],⟨areaIndex (0,3,4),true,(169143/500000)⟩⟩,
   .regular ⟨.polynomial 50,[98, 10, 112],⟨areaIndex (1,5,8),false,(754547/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 4, 116],⟨areaIndex (2,3,4),true,(357689/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[60, 11, 114],⟨areaIndex (2,5,8),false,(340559/500000)⟩⟩, .regular ⟨.polynomial 27,[126, 125, 10],⟨areaIndex (2,4,5),true,(5196/15625)⟩⟩,
   .regular ⟨.polynomial 28,[126, 41, 6],⟨areaIndex (2,5,9),true,(72661/200000)⟩⟩, .regular ⟨.polynomial 29,[117, 114, 6],⟨areaIndex (3,5,9),true,(339687/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(339687/1000000)⟩, ⟨areaIndex (2,5,9),true,(72661/200000)⟩, ⟨areaIndex (2,4,5),true,(5196/15625)⟩,
   ⟨areaIndex (2,5,8),false,(340559/500000)⟩, ⟨areaIndex (2,3,4),true,(357689/1000000)⟩, ⟨areaIndex (1,5,8),false,(754547/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(169143/500000)⟩, ⟨areaIndex (5,8,9),true,(153687/1000000)⟩, ⟨areaIndex (5,7,9),true,(144419/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(131807/1000000)⟩, ⟨areaIndex (0,4,8),true,(76143/500000)⟩, ⟨areaIndex (1,3,7),true,(130431/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[19],⟨areaIndex (1,2,5),true,(107429/1000000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (3,4,5),false,(18033/62500)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(642311/1000000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(10429/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[57, 140, 37, 42, 31, 147, 52],⟨areaIndex (2,7,9),true,(132733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[115, 140, 152, 43, 11, 37, 125],⟨areaIndex (3,4,7),true,(353103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[116, 141, 153, 44, 158, 22, 121],⟨areaIndex (3,7,8),true,(100641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[117, 142, 154, 45, 17, 31, 120],⟨areaIndex (4,7,8),true,(27321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[116, 3, 155, 163, 34, 38, 8],⟨areaIndex (3,5,7),true,(25091/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[117, 4, 156, 164, 55, 30, 16],⟨areaIndex (5,7,8),true,(189001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[116, 128, 56, 162, 37, 141, 11],⟨areaIndex (2,8,9),true,(14743/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[116, 5, 149, 22, 172, 37, 161],⟨areaIndex (0,5,7),true,(23971/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(23971/200000)⟩, ⟨areaIndex (2,8,9),true,(14743/100000)⟩, ⟨areaIndex (5,7,8),true,(189001/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(25091/62500)⟩, ⟨areaIndex (4,7,8),true,(27321/200000)⟩, ⟨areaIndex (3,7,8),true,(100641/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(353103/1000000)⟩, ⟨areaIndex (2,7,9),true,(132733/1000000)⟩, ⟨areaIndex (2,3,4),false,(10429/15625)⟩,
   ⟨areaIndex (2,4,5),false,(642311/1000000)⟩, ⟨areaIndex (3,4,5),false,(18033/62500)⟩, ⟨areaIndex (1,2,5),true,(107429/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[117, 133, 36, 28, 173, 38, 162],⟨areaIndex (0,5,8),true,(183649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 3, 149, 27, 32, 43, 28],⟨areaIndex (2,3,7),true,(2901/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 4, 150, 28, 157, 15, 3],⟨areaIndex (2,7,9),true,(13441/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[79, 6, 143, 1, 79],⟨areaIndex (2,3,7),false,(6446/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[80, 7, 144, 2, 80],⟨areaIndex (3,5,7),false,(39271/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[81, 8, 145, 3, 19, 139],⟨areaIndex (4,5,7),true,(78363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 0, 146, 147, 14, 16],⟨areaIndex (3,4,7),false,(515951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 1, 147, 148, 150, 139, 19],⟨areaIndex (3,7,9),true,(2432/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[23, 10, 56, 148, 184, 181, 48],⟨areaIndex (0,1,7),true,(1917/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[2, 13, 14, 142, 2],⟨areaIndex (4,7,8),false,(32231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[119, 135, 137, 143, 8, 151, 7],⟨areaIndex (2,7,8),true,(55483/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 13, 16, 141, 53, 9],⟨areaIndex (2,3,8),true,(141437/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(141437/1000000)⟩, ⟨areaIndex (2,7,8),true,(55483/500000)⟩, ⟨areaIndex (4,7,8),false,(32231/100000)⟩,
   ⟨areaIndex (0,1,7),true,(1917/15625)⟩, ⟨areaIndex (3,7,9),true,(2432/15625)⟩, ⟨areaIndex (3,4,7),false,(515951/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(78363/500000)⟩, ⟨areaIndex (3,5,7),false,(39271/62500)⟩, ⟨areaIndex (2,3,7),false,(6446/15625)⟩,
   ⟨areaIndex (2,7,9),true,(13441/100000)⟩, ⟨areaIndex (2,3,7),true,(2901/15625)⟩, ⟨areaIndex (0,5,8),true,(183649/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[120, 31, 139, 142, 36, 12, 171],⟨areaIndex (0,7,8),true,(102763/1000000)⟩⟩, .regular ⟨.polynomial 33,[161, 18],⟨areaIndex (1,3,4),true,(700491/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 19],⟨areaIndex (2,3,5),true,(718457/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 39, 38],⟨areaIndex (0,1,3),true,(381531/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 3, 164],⟨areaIndex (0,1,8),true,(318451/1000000)⟩⟩, .regular ⟨.polynomial 38,[184, 176, 14],⟨areaIndex (0,2,9),true,(32041/100000)⟩⟩,
   .regular ⟨.polynomial 39,[182, 17, 148],⟨areaIndex (0,3,5),true,(369649/1000000)⟩⟩, .regular ⟨.polynomial 40,[169, 167, 23],⟨areaIndex (1,4,8),true,(64521/200000)⟩⟩,
   .regular ⟨.polynomial 1,[96, 8, 150],⟨areaIndex (2,5,8),false,(672563/1000000)⟩⟩, .regular ⟨.polynomial 41,[162, 161, 15],⟨areaIndex (2,4,5),true,(171363/500000)⟩⟩,
   .regular ⟨.polynomial 42,[162, 11, 24],⟨areaIndex (2,5,8),true,(392967/1000000)⟩⟩, .regular ⟨.polynomial 43,[163, 20, 43],⟨areaIndex (2,5,9),true,(371829/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(371829/1000000)⟩, ⟨areaIndex (2,5,8),true,(392967/1000000)⟩, ⟨areaIndex (2,4,5),true,(171363/500000)⟩,
   ⟨areaIndex (2,5,8),false,(672563/1000000)⟩, ⟨areaIndex (1,4,8),true,(64521/200000)⟩, ⟨areaIndex (0,3,5),true,(369649/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(32041/100000)⟩, ⟨areaIndex (0,1,8),true,(318451/1000000)⟩, ⟨areaIndex (0,1,3),true,(381531/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(718457/1000000)⟩, ⟨areaIndex (1,3,4),true,(700491/1000000)⟩, ⟨areaIndex (0,7,8),true,(102763/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[181, 53, 179, 10, 139],⟨areaIndex (1,2,3),true,(23149/200000)⟩⟩, .regular ⟨.polynomial 7,[0, 157, 11, 168, 33],⟨areaIndex (1,3,9),true,(2281/15625)⟩⟩,
   .regular ⟨.polynomial 45,[12, 31, 49, 159, 19],⟨areaIndex (1,3,8),true,(160147/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 32, 25, 157, 22],⟨areaIndex (2,3,8),true,(28511/200000)⟩⟩,
   .regular ⟨.polynomial 53,[201, 13, 9, 39, 144],⟨areaIndex (0,2,5),true,(107641/1000000)⟩⟩, .regular ⟨.polynomial 54,[185, 32, 52, 169, 25],⟨areaIndex (1,5,7),true,(119903/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[180, 35, 178, 36, 20],⟨areaIndex (1,3,7),true,(32731/250000)⟩⟩, .regular ⟨.polynomial 47,[172, 34, 171, 37, 27],⟨areaIndex (4,5,7),true,(1701/10000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 191, 44, 199, 175, 32, 142],⟨areaIndex (0,3,7),true,(16749/125000)⟩⟩, .regular ⟨.polynomial 56,[45, 189, 9, 2, 176, 3, 109],⟨areaIndex (1,7,9),true,(100797/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[39, 45, 182, 19, 7, 174, 13],⟨areaIndex (1,3,7),true,(68783/500000)⟩⟩, .regular ⟨.polynomial 48,[19, 161, 16, 15, 208, 168, 151],⟨areaIndex (0,4,8),true,(16509/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(16509/100000)⟩, ⟨areaIndex (1,3,7),true,(68783/500000)⟩, ⟨areaIndex (1,7,9),true,(100797/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(16749/125000)⟩, ⟨areaIndex (4,5,7),true,(1701/10000)⟩, ⟨areaIndex (1,3,7),true,(32731/250000)⟩,
   ⟨areaIndex (1,5,7),true,(119903/1000000)⟩, ⟨areaIndex (0,2,5),true,(107641/1000000)⟩, ⟨areaIndex (2,3,8),true,(28511/200000)⟩,
   ⟨areaIndex (1,3,8),true,(160147/1000000)⟩, ⟨areaIndex (1,3,9),true,(2281/15625)⟩, ⟨areaIndex (1,2,3),true,(23149/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[21, 161, 12, 169, 179, 162, 144],⟨areaIndex (2,4,8),true,(135317/1000000)⟩⟩, .regular ⟨.polynomial 57,[22, 196, 18, 34, 8, 29, 158],⟨areaIndex (5,7,9),true,(76467/500000)⟩⟩,
   .regular ⟨.polynomial 21,[172, 39, 16, 165, 23, 163, 46],⟨areaIndex (5,8,9),true,(84201/500000)⟩⟩, .regular ⟨.polynomial 24,[203, 3, 172],⟨areaIndex (0,3,4),true,(35109/100000)⟩⟩,
   .regular ⟨.polynomial 50,[156, 13, 170],⟨areaIndex (1,5,8),false,(368253/500000)⟩⟩, .regular ⟨.polynomial 58,[11, 189, 43],⟨areaIndex (1,5,8),true,(25119/62500)⟩⟩,
   .regular ⟨.polynomial 51,[14, 5, 175],⟨areaIndex (2,3,4),true,(46359/125000)⟩⟩, .regular ⟨.polynomial 27,[184, 183, 11],⟨areaIndex (2,4,5),true,(3561/10000)⟩⟩,
   .regular ⟨.polynomial 28,[184, 41, 6],⟨areaIndex (2,5,9),true,(47543/125000)⟩⟩, .regular ⟨.polynomial 29,[175, 172, 6],⟨areaIndex (3,5,9),true,(177201/500000)⟩⟩,
   .regular ⟨.polynomial 30,[21],⟨areaIndex (1,2,5),true,(23149/200000)⟩⟩, .regular ⟨.polynomial 31,[32],⟨areaIndex (3,4,5),false,(281543/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(281543/1000000)⟩, ⟨areaIndex (1,2,5),true,(23149/200000)⟩, ⟨areaIndex (3,5,9),true,(177201/500000)⟩,
   ⟨areaIndex (2,5,9),true,(47543/125000)⟩, ⟨areaIndex (2,4,5),true,(3561/10000)⟩, ⟨areaIndex (2,3,4),true,(46359/125000)⟩,
   ⟨areaIndex (1,5,8),true,(25119/62500)⟩, ⟨areaIndex (1,5,8),false,(368253/500000)⟩, ⟨areaIndex (0,3,4),true,(35109/100000)⟩,
   ⟨areaIndex (5,8,9),true,(84201/500000)⟩, ⟨areaIndex (5,7,9),true,(76467/500000)⟩, ⟨areaIndex (2,4,8),true,(135317/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[5],⟨areaIndex (2,4,5),false,(78641/125000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(6439/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[115, 198, 37, 41, 32, 205, 51],⟨areaIndex (2,7,9),true,(68001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[173, 17, 210, 42, 11, 37, 183],⟨areaIndex (3,4,7),true,(356751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[174, 18, 211, 43, 216, 25, 179],⟨areaIndex (3,7,8),true,(103449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[175, 19, 212, 44, 17, 33, 178],⟨areaIndex (4,7,8),true,(14089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[174, 3, 213, 221, 35, 39, 8],⟨areaIndex (3,5,7),true,(8333/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[175, 4, 214, 222, 54, 32, 16],⟨areaIndex (5,7,8),true,(8327/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[174, 186, 55, 220, 38, 199, 11],⟨areaIndex (2,8,9),true,(75137/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[174, 5, 207, 22, 230, 38, 219],⟨areaIndex (0,5,7),true,(122157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[175, 191, 38, 31, 231, 39, 220],⟨areaIndex (0,5,8),true,(97071/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[175, 189, 17, 32, 12, 135],⟨areaIndex (2,5,8),false,(664119/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(664119/1000000)⟩, ⟨areaIndex (0,5,8),true,(97071/500000)⟩, ⟨areaIndex (0,5,7),true,(122157/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(75137/500000)⟩, ⟨areaIndex (5,7,8),true,(8327/40000)⟩, ⟨areaIndex (3,5,7),true,(8333/20000)⟩,
   ⟨areaIndex (4,7,8),true,(14089/100000)⟩, ⟨areaIndex (3,7,8),true,(103449/1000000)⟩, ⟨areaIndex (3,4,7),true,(356751/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(68001/500000)⟩, ⟨areaIndex (2,3,4),false,(6439/10000)⟩, ⟨areaIndex (2,4,5),false,(78641/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[19, 4, 208, 30, 35, 45, 32],⟨areaIndex (2,3,7),true,(39243/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[20, 5, 209, 31, 216, 16, 4],⟨areaIndex (2,7,9),true,(138607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[138, 7, 202, 1, 138],⟨areaIndex (2,3,7),false,(7947/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[139, 8, 203, 2, 139],⟨areaIndex (2,5,7),false,(58827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[140, 9, 204, 3, 140],⟨areaIndex (3,5,7),false,(123557/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[141, 10, 205, 4, 21, 199],⟨areaIndex (4,5,7),true,(86559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 0, 206, 207, 16, 18],⟨areaIndex (3,4,7),false,(30947/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 1, 207, 208, 210, 199, 21],⟨areaIndex (3,7,9),true,(4973/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 12, 57, 208, 244, 241, 51],⟨areaIndex (0,1,7),true,(124571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[178, 194, 196, 202, 8, 210, 7],⟨areaIndex (2,7,8),true,(112943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 14, 17, 200, 55, 9],⟨areaIndex (2,3,8),true,(37461/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[6, 15, 18, 201, 21, 27, 212],⟨areaIndex (2,4,8),false,(182759/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(182759/500000)⟩, ⟨areaIndex (2,3,8),true,(37461/250000)⟩, ⟨areaIndex (2,7,8),true,(112943/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(124571/1000000)⟩, ⟨areaIndex (3,7,9),true,(4973/31250)⟩, ⟨areaIndex (3,4,7),false,(30947/62500)⟩,
   ⟨areaIndex (4,5,7),true,(86559/500000)⟩, ⟨areaIndex (3,5,7),false,(123557/200000)⟩, ⟨areaIndex (2,5,7),false,(58827/200000)⟩,
   ⟨areaIndex (2,3,7),false,(7947/20000)⟩, ⟨areaIndex (2,7,9),true,(138607/1000000)⟩, ⟨areaIndex (2,3,7),true,(39243/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[7, 16, 19, 202, 148, 8],⟨areaIndex (2,5,8),false,(662863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[181, 34, 200, 203, 40, 15, 232],⟨areaIndex (0,7,8),true,(52411/500000)⟩⟩,
   .regular ⟨.polynomial 33,[222, 21],⟨areaIndex (1,3,4),true,(703299/1000000)⟩⟩, .regular ⟨.polynomial 34,[223, 22],⟨areaIndex (1,3,5),true,(703299/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 23],⟨areaIndex (2,3,5),true,(361621/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 44, 42],⟨areaIndex (0,1,3),true,(396129/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 4, 226],⟨areaIndex (0,1,8),true,(322393/1000000)⟩⟩, .regular ⟨.polynomial 38,[246, 238, 17],⟨areaIndex (0,2,9),true,(324607/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[244, 21, 210],⟨areaIndex (0,3,5),true,(190071/500000)⟩⟩, .regular ⟨.polynomial 40,[231, 229, 27],⟨areaIndex (1,4,8),true,(32689/100000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 45, 215],⟨areaIndex (2,3,4),true,(378161/1000000)⟩⟩, .regular ⟨.polynomial 41,[224, 223, 17],⟨areaIndex (2,4,5),true,(179559/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(179559/500000)⟩, ⟨areaIndex (2,3,4),true,(378161/1000000)⟩, ⟨areaIndex (1,4,8),true,(32689/100000)⟩,
   ⟨areaIndex (0,3,5),true,(190071/500000)⟩, ⟨areaIndex (0,2,9),true,(324607/1000000)⟩, ⟨areaIndex (0,1,8),true,(322393/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(396129/1000000)⟩, ⟨areaIndex (2,3,5),true,(361621/500000)⟩, ⟨areaIndex (1,3,5),true,(703299/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(703299/1000000)⟩, ⟨areaIndex (0,7,8),true,(52411/500000)⟩, ⟨areaIndex (2,5,8),false,(662863/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[224, 22, 46],⟨areaIndex (2,5,9),true,(384541/1000000)⟩⟩, .regular ⟨.polynomial 4,[242, 59, 240, 10, 200],⟨areaIndex (1,2,3),true,(119669/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 1, 229, 2, 162],⟨areaIndex (2,4,9),true,(197151/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 219, 12, 230, 37],⟨areaIndex (1,3,9),true,(153431/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 35, 53, 221, 21],⟨areaIndex (1,3,8),true,(172773/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 36, 28, 219, 24],⟨areaIndex (2,3,8),true,(30129/200000)⟩⟩,
   .regular ⟨.polynomial 54,[246, 35, 55, 230, 27],⟨areaIndex (1,5,7),true,(64857/500000)⟩⟩, .regular ⟨.polynomial 47,[232, 36, 231, 39, 28],⟨areaIndex (4,5,7),true,(90507/500000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 251, 46, 259, 235, 34, 202],⟨areaIndex (0,3,7),true,(17059/125000)⟩⟩, .regular ⟨.polynomial 61,[218, 249, 36, 243, 6, 241, 21],⟨areaIndex (1,7,9),true,(56029/500000)⟩⟩,
   .regular ⟨.polynomial 17,[41, 47, 242, 17, 5, 234, 21],⟨areaIndex (1,3,7),true,(71887/500000)⟩⟩, .regular ⟨.polynomial 62,[17, 3, 14, 245, 268, 43, 211],⟨areaIndex (0,4,7),true,(70851/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(70851/500000)⟩, ⟨areaIndex (1,3,7),true,(71887/500000)⟩, ⟨areaIndex (1,7,9),true,(56029/500000)⟩,
   ⟨areaIndex (0,3,7),true,(17059/125000)⟩, ⟨areaIndex (4,5,7),true,(90507/500000)⟩, ⟨areaIndex (1,5,7),true,(64857/500000)⟩,
   ⟨areaIndex (2,3,8),true,(30129/200000)⟩, ⟨areaIndex (1,3,8),true,(172773/1000000)⟩, ⟨areaIndex (1,3,9),true,(153431/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(197151/1000000)⟩, ⟨areaIndex (1,2,3),true,(119669/1000000)⟩, ⟨areaIndex (2,5,9),true,(384541/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[18, 222, 15, 14, 269, 229, 212],⟨areaIndex (0,4,8),true,(21441/125000)⟩⟩, .regular ⟨.polynomial 49,[20, 222, 12, 230, 240, 223, 205],⟨areaIndex (2,4,8),true,(68659/500000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 257, 17, 4, 271, 30, 222],⟨areaIndex (5,7,9),true,(79959/500000)⟩⟩, .regular ⟨.polynomial 21,[233, 42, 15, 226, 22, 224, 49],⟨areaIndex (5,8,9),true,(11127/62500)⟩⟩,
   .regular ⟨.polynomial 24,[264, 3, 233],⟨areaIndex (0,3,4),true,(44691/125000)⟩⟩, .regular ⟨.polynomial 50,[217, 12, 231],⟨areaIndex (1,5,8),false,(18097/25000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 250, 46],⟨areaIndex (1,5,8),true,(430889/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 5, 236],⟨areaIndex (2,3,4),true,(380963/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[245, 244, 12],⟨areaIndex (2,4,5),true,(183507/500000)⟩⟩, .regular ⟨.polynomial 28,[245, 43, 6],⟨areaIndex (2,5,9),true,(15661/40000)⟩⟩,
   .regular ⟨.polynomial 29,[236, 233, 6],⟨areaIndex (3,5,9),true,(5688/15625)⟩⟩, .regular ⟨.polynomial 30,[21],⟨areaIndex (1,2,5),true,(119669/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(119669/1000000)⟩, ⟨areaIndex (3,5,9),true,(5688/15625)⟩, ⟨areaIndex (2,5,9),true,(15661/40000)⟩,
   ⟨areaIndex (2,4,5),true,(183507/500000)⟩, ⟨areaIndex (2,3,4),true,(380963/1000000)⟩, ⟨areaIndex (1,5,8),true,(430889/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(18097/25000)⟩, ⟨areaIndex (0,3,4),true,(44691/125000)⟩, ⟨areaIndex (5,8,9),true,(11127/62500)⟩,
   ⟨areaIndex (5,7,9),true,(79959/500000)⟩, ⟨areaIndex (2,4,8),true,(68659/500000)⟩, ⟨areaIndex (0,4,8),true,(21441/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[31],⟨areaIndex (3,4,5),false,(138379/500000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,4,5),false,(619037/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(316493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[233, 17, 270, 42, 10, 36, 243],⟨areaIndex (3,4,7),true,(179877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[234, 18, 271, 43, 276, 23, 239],⟨areaIndex (3,7,8),true,(52707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[235, 19, 272, 44, 16, 31, 238],⟨areaIndex (4,7,8),true,(72061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[236, 20, 273, 45, 55, 11, 14],⟨areaIndex (5,7,8),true,(110201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[235, 53, 274, 282, 34, 38, 8],⟨areaIndex (3,5,7),true,(17031/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[234, 246, 57, 280, 36, 259, 10],⟨areaIndex (2,8,9),true,(30397/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[234, 5, 267, 22, 290, 36, 279],⟨areaIndex (0,5,7),true,(123263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[235, 251, 36, 29, 291, 37, 280],⟨areaIndex (0,5,8),true,(49843/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[235, 249, 16, 30, 11, 195],⟨areaIndex (2,5,8),false,(326089/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(326089/500000)⟩, ⟨areaIndex (0,5,8),true,(49843/250000)⟩, ⟨areaIndex (0,5,7),true,(123263/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(30397/200000)⟩, ⟨areaIndex (3,5,7),true,(17031/40000)⟩, ⟨areaIndex (5,7,8),true,(110201/500000)⟩,
   ⟨areaIndex (4,7,8),true,(72061/500000)⟩, ⟨areaIndex (3,7,8),true,(52707/500000)⟩, ⟨areaIndex (3,4,7),true,(179877/500000)⟩,
   ⟨areaIndex (2,3,4),false,(316493/500000)⟩, ⟨areaIndex (2,4,5),false,(619037/1000000)⟩, ⟨areaIndex (3,4,5),false,(138379/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 5, 268, 29, 34, 43, 30],⟨areaIndex (2,3,7),true,(202763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 6, 269, 30, 276, 15, 4],⟨areaIndex (2,7,9),true,(70961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[198, 6, 262, 1, 198],⟨areaIndex (2,3,7),false,(15529/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[199, 7, 263, 2, 199],⟨areaIndex (3,5,7),false,(611237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[200, 8, 264, 3, 19, 258],⟨areaIndex (4,5,7),true,(2841/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 0, 265, 266, 14, 16],⟨areaIndex (3,4,7),false,(242187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 1, 266, 267, 269, 258, 19],⟨areaIndex (3,7,9),true,(161661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 12, 57, 267, 303, 300, 48],⟨areaIndex (0,1,7),true,(125711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[2, 14, 15, 261, 2],⟨areaIndex (4,7,8),false,(7149/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[238, 254, 256, 262, 8, 270, 7],⟨areaIndex (2,7,8),true,(14283/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 15, 17, 260, 53, 9],⟨areaIndex (2,3,8),true,(7779/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[7, 16, 18, 261, 20, 26, 272],⟨areaIndex (2,4,8),false,(350067/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(350067/1000000)⟩, ⟨areaIndex (2,3,8),true,(7779/50000)⟩, ⟨areaIndex (2,7,8),true,(14283/125000)⟩,
   ⟨areaIndex (4,7,8),false,(7149/25000)⟩, ⟨areaIndex (0,1,7),true,(125711/1000000)⟩, ⟨areaIndex (3,7,9),true,(161661/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(242187/500000)⟩, ⟨areaIndex (4,5,7),true,(2841/15625)⟩, ⟨areaIndex (3,5,7),false,(611237/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(15529/40000)⟩, ⟨areaIndex (2,7,9),true,(70961/500000)⟩, ⟨areaIndex (2,3,7),true,(202763/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[240, 32, 259, 262, 39, 14, 291],⟨areaIndex (0,7,8),true,(105977/1000000)⟩⟩, .regular ⟨.polynomial 33,[281, 20],⟨areaIndex (1,3,4),true,(44079/62500)⟩⟩,
   .regular ⟨.polynomial 34,[282, 21],⟨areaIndex (1,3,5),true,(44079/62500)⟩⟩, .regular ⟨.polynomial 35,[5, 22],⟨areaIndex (2,3,5),true,(11352/15625)⟩⟩,
   .regular ⟨.polynomial 36,[8, 43, 41],⟨areaIndex (0,1,3),true,(405957/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 4, 285],⟨areaIndex (0,1,8),true,(20293/62500)⟩⟩,
   .regular ⟨.polynomial 39,[302, 19, 268],⟨areaIndex (0,3,5),true,(96343/250000)⟩⟩, .regular ⟨.polynomial 40,[289, 287, 25],⟨areaIndex (1,4,8),true,(165061/500000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 42, 273],⟨areaIndex (2,3,4),true,(192949/500000)⟩⟩, .regular ⟨.polynomial 41,[282, 281, 16],⟨areaIndex (2,4,5),true,(22989/62500)⟩⟩,
   .regular ⟨.polynomial 43,[282, 20, 43],⟨areaIndex (2,5,9),true,(9871/25000)⟩⟩, .regular ⟨.polynomial 4,[300, 55, 298, 9, 258],⟨areaIndex (1,2,3),true,(61109/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(61109/500000)⟩, ⟨areaIndex (2,5,9),true,(9871/25000)⟩, ⟨areaIndex (2,4,5),true,(22989/62500)⟩,
   ⟨areaIndex (2,3,4),true,(192949/500000)⟩, ⟨areaIndex (1,4,8),true,(165061/500000)⟩, ⟨areaIndex (0,3,5),true,(96343/250000)⟩,
   ⟨areaIndex (0,1,8),true,(20293/62500)⟩, ⟨areaIndex (0,1,3),true,(405957/1000000)⟩, ⟨areaIndex (2,3,5),true,(11352/15625)⟩,
   ⟨areaIndex (1,3,5),true,(44079/62500)⟩, ⟨areaIndex (1,3,4),true,(44079/62500)⟩, ⟨areaIndex (0,7,8),true,(105977/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[3, 1, 287, 2, 220],⟨areaIndex (2,4,9),true,(102853/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 277, 11, 288, 34],⟨areaIndex (1,3,9),true,(157489/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 33, 51, 279, 20],⟨areaIndex (1,3,8),true,(18109/100000)⟩⟩, .regular ⟨.polynomial 46,[11, 34, 26, 277, 23],⟨areaIndex (2,3,8),true,(156147/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[304, 32, 53, 288, 25],⟨areaIndex (1,5,7),true,(34109/250000)⟩⟩, .regular ⟨.polynomial 55,[299, 36, 297, 37, 20],⟨areaIndex (1,3,7),true,(75641/500000)⟩⟩,
   .regular ⟨.polynomial 47,[291, 34, 290, 38, 27],⟨areaIndex (4,5,7),true,(94087/500000)⟩⟩, .regular ⟨.polynomial 63,[17, 310, 283, 23, 5, 55, 266],⟨areaIndex (0,3,7),true,(6933/50000)⟩⟩,
   .regular ⟨.polynomial 61,[277, 308, 35, 302, 7, 300, 20],⟨areaIndex (1,7,9),true,(29933/250000)⟩⟩, .regular ⟨.polynomial 64,[16, 293, 14, 309, 326, 32, 269],⟨areaIndex (0,2,7),true,(93417/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 280, 15, 14, 327, 287, 270],⟨areaIndex (0,4,8),true,(87719/500000)⟩⟩, .regular ⟨.polynomial 49,[19, 280, 12, 288, 298, 281, 263],⟨areaIndex (2,4,8),true,(138871/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(138871/1000000)⟩, ⟨areaIndex (0,4,8),true,(87719/500000)⟩, ⟨areaIndex (0,2,7),true,(93417/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(29933/250000)⟩, ⟨areaIndex (0,3,7),true,(6933/50000)⟩, ⟨areaIndex (4,5,7),true,(94087/500000)⟩,
   ⟨areaIndex (1,3,7),true,(75641/500000)⟩, ⟨areaIndex (1,5,7),true,(34109/250000)⟩, ⟨areaIndex (2,3,8),true,(156147/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(18109/100000)⟩, ⟨areaIndex (1,3,9),true,(157489/1000000)⟩, ⟨areaIndex (2,4,9),true,(102853/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[21, 315, 17, 3, 329, 29, 280],⟨areaIndex (5,7,9),true,(41269/250000)⟩⟩, .regular ⟨.polynomial 21,[291, 40, 15, 284, 21, 282, 46],⟨areaIndex (5,8,9),true,(36623/200000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 317, 36],⟨areaIndex (0,2,9),true,(328339/1000000)⟩⟩, .regular ⟨.polynomial 24,[323, 4, 292],⟨areaIndex (0,3,4),true,(180719/500000)⟩⟩,
   .regular ⟨.polynomial 50,[276, 13, 290],⟨areaIndex (1,5,8),false,(715563/1000000)⟩⟩, .regular ⟨.polynomial 58,[12, 309, 46],⟨areaIndex (1,5,8),true,(224919/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 6, 295],⟨areaIndex (2,3,4),true,(194009/500000)⟩⟩, .regular ⟨.polynomial 27,[304, 303, 12],⟨areaIndex (2,4,5),true,(187087/500000)⟩⟩,
   .regular ⟨.polynomial 28,[304, 42, 7],⟨areaIndex (2,5,9),true,(199999/500000)⟩⟩, .regular ⟨.polynomial 29,[295, 292, 7],⟨areaIndex (3,5,9),true,(73823/200000)⟩⟩,
   .regular ⟨.polynomial 30,[22],⟨areaIndex (1,2,5),true,(61109/500000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (3,4,5),false,(4273/15625)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(4273/15625)⟩, ⟨areaIndex (1,2,5),true,(61109/500000)⟩, ⟨areaIndex (3,5,9),true,(73823/200000)⟩,
   ⟨areaIndex (2,5,9),true,(199999/500000)⟩, ⟨areaIndex (2,4,5),true,(187087/500000)⟩, ⟨areaIndex (2,3,4),true,(194009/500000)⟩,
   ⟨areaIndex (1,5,8),true,(224919/500000)⟩, ⟨areaIndex (1,5,8),false,(715563/1000000)⟩, ⟨areaIndex (0,3,4),true,(180719/500000)⟩,
   ⟨areaIndex (0,2,9),true,(328339/1000000)⟩, ⟨areaIndex (5,8,9),true,(36623/200000)⟩, ⟨areaIndex (5,7,9),true,(41269/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[5],⟨areaIndex (2,4,5),false,(305991/500000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(312913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[292, 17, 329, 42, 10, 36, 302],⟨areaIndex (3,4,7),true,(361851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[293, 18, 330, 43, 335, 24, 298],⟨areaIndex (3,7,8),true,(26677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[294, 19, 331, 44, 17, 32, 297],⟨areaIndex (4,7,8),true,(146417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[295, 20, 332, 45, 54, 11, 15],⟨areaIndex (5,7,8),true,(227879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[294, 52, 333, 20, 35, 38, 8],⟨areaIndex (3,5,7),true,(430697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[293, 305, 56, 339, 16, 318, 10],⟨areaIndex (2,8,9),true,(153343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[293, 5, 326, 26, 349, 37, 338],⟨areaIndex (0,5,7),true,(61907/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[294, 310, 37, 30, 350, 38, 339],⟨areaIndex (0,5,8),true,(202381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[294, 308, 16, 31, 11, 254],⟨areaIndex (2,5,8),false,(161079/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 5, 327, 30, 35, 43, 31],⟨areaIndex (2,3,7),true,(207227/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(207227/1000000)⟩, ⟨areaIndex (2,5,8),false,(161079/250000)⟩, ⟨areaIndex (0,5,8),true,(202381/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(61907/500000)⟩, ⟨areaIndex (2,8,9),true,(153343/1000000)⟩, ⟨areaIndex (3,5,7),true,(430697/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(227879/1000000)⟩, ⟨areaIndex (4,7,8),true,(146417/1000000)⟩, ⟨areaIndex (3,7,8),true,(26677/250000)⟩,
   ⟨areaIndex (3,4,7),true,(361851/1000000)⟩, ⟨areaIndex (2,3,4),false,(312913/500000)⟩, ⟨areaIndex (2,4,5),false,(305991/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 6, 328, 31, 335, 15, 4],⟨areaIndex (2,7,9),true,(28881/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[257, 6, 321, 1, 257],⟨areaIndex (2,3,7),false,(383303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[258, 7, 322, 2, 258],⟨areaIndex (3,5,7),false,(606773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 32, 323, 324, 13, 15],⟨areaIndex (3,4,7),false,(477177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 33, 324, 325, 327, 316, 18],⟨areaIndex (3,7,9),true,(6529/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 11, 55, 325, 361, 358, 47],⟨areaIndex (0,1,7),true,(126441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 13, 14, 319, 42, 343, 342],⟨areaIndex (1,2,8),true,(143559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 14, 15, 320, 53, 37],⟨areaIndex (1,3,8),true,(187197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[4, 15, 16, 321, 320, 3],⟨areaIndex (3,8,9),true,(47101/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 16, 17, 322, 5],⟨areaIndex (4,7,8),false,(277469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 16, 18, 320, 54, 10],⟨areaIndex (2,3,8),true,(159529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[8, 17, 19, 321, 21, 27, 332],⟨areaIndex (2,4,8),false,(339791/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(339791/1000000)⟩, ⟨areaIndex (2,3,8),true,(159529/1000000)⟩, ⟨areaIndex (4,7,8),false,(277469/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47101/500000)⟩, ⟨areaIndex (1,3,8),true,(187197/1000000)⟩, ⟨areaIndex (1,2,8),true,(143559/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(126441/1000000)⟩, ⟨areaIndex (3,7,9),true,(6529/40000)⟩, ⟨areaIndex (3,4,7),false,(477177/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(606773/1000000)⟩, ⟨areaIndex (2,3,7),false,(383303/1000000)⟩, ⟨areaIndex (2,7,9),true,(28881/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 18, 20, 322, 335, 27, 11],⟨areaIndex (2,8,9),true,(154867/1000000)⟩⟩, .regular ⟨.polynomial 33,[341, 21],⟨areaIndex (1,3,4),true,(353279/500000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 42, 44],⟨areaIndex (0,1,3),true,(416383/1000000)⟩⟩, .regular ⟨.polynomial 39,[359, 17, 325],⟨areaIndex (0,3,5),true,(388381/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[8, 34, 326],⟨areaIndex (1,3,5),true,(146007/200000)⟩⟩, .regular ⟨.polynomial 66,[313, 9, 327],⟨areaIndex (1,5,8),false,(44341/62500)⟩⟩,
   .regular ⟨.polynomial 40,[348, 346, 25],⟨areaIndex (1,4,8),true,(332417/1000000)⟩⟩, .regular ⟨.polynomial 59,[8, 43, 332],⟨areaIndex (2,3,4),true,(1957/5000)⟩⟩,
   .regular ⟨.polynomial 67,[20, 340, 25],⟨areaIndex (2,3,5),true,(182731/250000)⟩⟩, .regular ⟨.polynomial 43,[341, 20, 44],⟨areaIndex (2,5,9),true,(402481/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[335, 13, 327],⟨areaIndex (3,4,9),true,(140101/500000)⟩⟩, .regular ⟨.polynomial 69,[333, 14, 45],⟨areaIndex (3,5,9),true,(370317/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(370317/1000000)⟩, ⟨areaIndex (3,4,9),true,(140101/500000)⟩, ⟨areaIndex (2,5,9),true,(402481/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(182731/250000)⟩, ⟨areaIndex (2,3,4),true,(1957/5000)⟩, ⟨areaIndex (1,4,8),true,(332417/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(44341/62500)⟩, ⟨areaIndex (1,3,5),true,(146007/200000)⟩, ⟨areaIndex (0,3,5),true,(388381/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(416383/1000000)⟩, ⟨areaIndex (1,3,4),true,(353279/500000)⟩, ⟨areaIndex (2,8,9),true,(154867/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 4,[361, 58, 359, 10, 319],⟨areaIndex (1,2,3),true,(12363/100000)⟩⟩, .regular ⟨.polynomial 60,[5, 3, 348, 41, 281],⟨areaIndex (2,4,9),true,(212049/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 3, 12, 349, 36],⟨areaIndex (1,3,9),true,(3207/20000)⟩⟩, .regular ⟨.polynomial 45,[13, 35, 57, 340, 23],⟨areaIndex (1,3,8),true,(187487/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 36, 28, 338, 25],⟨areaIndex (2,3,8),true,(160303/1000000)⟩⟩, .regular ⟨.polynomial 70,[342, 24, 6, 37, 25],⟨areaIndex (3,8,9),true,(94471/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[60, 59, 360, 35, 26],⟨areaIndex (1,5,7),true,(143599/1000000)⟩⟩, .regular ⟨.polynomial 55,[361, 39, 359, 40, 21],⟨areaIndex (1,3,7),true,(19631/125000)⟩⟩,
   .regular ⟨.polynomial 47,[353, 37, 352, 41, 30],⟨areaIndex (4,5,7),true,(96147/500000)⟩⟩, .regular ⟨.polynomial 72,[16, 372, 9, 27, 6, 36, 327],⟨areaIndex (0,3,7),true,(141951/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[339, 370, 21, 364, 8, 362, 22],⟨areaIndex (1,7,9),true,(125877/1000000)⟩⟩, .regular ⟨.polynomial 73,[14, 363, 40, 28, 355, 7, 17],⟨areaIndex (2,3,7),true,(207543/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(207543/1000000)⟩, ⟨areaIndex (1,7,9),true,(125877/1000000)⟩, ⟨areaIndex (0,3,7),true,(141951/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(96147/500000)⟩, ⟨areaIndex (1,3,7),true,(19631/125000)⟩, ⟨areaIndex (1,5,7),true,(143599/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(94471/1000000)⟩, ⟨areaIndex (2,3,8),true,(160303/1000000)⟩, ⟨areaIndex (1,3,8),true,(187487/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3207/20000)⟩, ⟨areaIndex (2,4,9),true,(212049/1000000)⟩, ⟨areaIndex (1,2,3),true,(12363/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 64,[21, 356, 20, 372, 389, 0, 332],⟨areaIndex (0,2,7),true,(11891/125000)⟩⟩, .regular ⟨.polynomial 48,[22, 343, 21, 18, 390, 350, 333],⟨areaIndex (0,4,8),true,(89161/500000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 343, 16, 351, 361, 344, 326],⟨areaIndex (2,4,8),true,(17531/125000)⟩⟩, .regular ⟨.polynomial 20,[22, 378, 23, 4, 392, 34, 343],⟨areaIndex (5,7,9),true,(85921/500000)⟩⟩,
   .regular ⟨.polynomial 21,[354, 27, 56, 10, 19, 345, 50],⟨areaIndex (5,8,9),true,(94057/500000)⟩⟩, .regular ⟨.polynomial 22,[35, 7, 9],⟨areaIndex (0,1,3),true,(2659/6250)⟩⟩,
   .regular ⟨.polynomial 24,[386, 4, 355],⟨areaIndex (0,3,4),true,(182161/500000)⟩⟩, .regular ⟨.polynomial 50,[339, 15, 353],⟨areaIndex (1,5,8),false,(354583/500000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 372, 50],⟨areaIndex (1,5,8),true,(232239/500000)⟩⟩, .regular ⟨.polynomial 51,[16, 6, 358],⟨areaIndex (2,3,4),true,(393551/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[10, 366, 51],⟨areaIndex (2,3,5),true,(18281/25000)⟩⟩, .regular ⟨.polynomial 27,[368, 367, 14],⟨areaIndex (2,4,5),true,(189147/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(189147/500000)⟩, ⟨areaIndex (2,3,5),true,(18281/25000)⟩, ⟨areaIndex (2,3,4),true,(393551/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(232239/500000)⟩, ⟨areaIndex (1,5,8),false,(354583/500000)⟩, ⟨areaIndex (0,3,4),true,(182161/500000)⟩,
   ⟨areaIndex (0,1,3),true,(2659/6250)⟩, ⟨areaIndex (5,8,9),true,(94057/500000)⟩, ⟨areaIndex (5,7,9),true,(85921/500000)⟩,
   ⟨areaIndex (2,4,8),true,(17531/125000)⟩, ⟨areaIndex (0,4,8),true,(89161/500000)⟩, ⟨areaIndex (0,2,7),true,(11891/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 28,[368, 47, 8],⟨areaIndex (2,5,9),true,(409247/1000000)⟩⟩, .regular ⟨.polynomial 75,[362, 19, 354],⟨areaIndex (3,4,9),true,(280471/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[360, 20, 9],⟨areaIndex (3,5,9),true,(75117/200000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (3,4,5),false,(6719/25000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(606449/1000000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(310853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[356, 19, 393, 48, 11, 40, 4],⟨areaIndex (3,4,7),true,(9111/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[357, 20, 394, 49, 399, 27, 25],⟨areaIndex (3,7,8),true,(21603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[358, 21, 395, 50, 18, 37, 361],⟨areaIndex (4,7,8),true,(148229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[359, 22, 396, 51, 59, 12, 16],⟨areaIndex (5,7,8),true,(117063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[358, 57, 397, 21, 42, 11, 7],⟨areaIndex (3,5,7),true,(54511/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[356, 4, 389, 27, 412, 43, 401],⟨areaIndex (0,5,7),true,(124131/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(124131/1000000)⟩, ⟨areaIndex (3,5,7),true,(54511/125000)⟩, ⟨areaIndex (5,7,8),true,(117063/500000)⟩,
   ⟨areaIndex (4,7,8),true,(148229/1000000)⟩, ⟨areaIndex (3,7,8),true,(21603/200000)⟩, ⟨areaIndex (3,4,7),true,(9111/25000)⟩,
   ⟨areaIndex (2,3,4),false,(310853/500000)⟩, ⟨areaIndex (2,4,5),false,(606449/1000000)⟩, ⟨areaIndex (3,4,5),false,(6719/25000)⟩,
   ⟨areaIndex (3,5,9),true,(75117/200000)⟩, ⟨areaIndex (3,4,9),true,(280471/1000000)⟩, ⟨areaIndex (2,5,9),true,(409247/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[357, 373, 41, 32, 413, 44, 402],⟨areaIndex (0,5,8),true,(8171/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 3, 389, 30, 36, 14, 32],⟨areaIndex (2,3,7),true,(210737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 4, 390, 31, 397, 13, 49],⟨areaIndex (2,7,9),true,(147/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[319, 4, 383, 1, 419, 21, 416],⟨areaIndex (0,1,7),true,(127087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[320, 5, 384, 2, 320],⟨areaIndex (2,3,7),false,(47239/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[321, 6, 385, 3, 321],⟨areaIndex (3,5,7),false,(603263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 33, 386, 387, 12, 14],⟨areaIndex (3,4,7),false,(236121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 34, 387, 388, 390, 17, 16],⟨areaIndex (3,7,9),true,(165083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 11, 12, 381, 43, 405, 404],⟨areaIndex (1,2,8),true,(145157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 12, 13, 382, 55, 37],⟨areaIndex (1,3,8),true,(192537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 13, 14, 383, 20, 2],⟨areaIndex (3,8,9),true,(96661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 14, 15, 384, 4],⟨areaIndex (4,7,8),false,(271227/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(271227/1000000)⟩, ⟨areaIndex (3,8,9),true,(96661/1000000)⟩, ⟨areaIndex (1,3,8),true,(192537/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(145157/1000000)⟩, ⟨areaIndex (3,7,9),true,(165083/1000000)⟩, ⟨areaIndex (3,4,7),false,(236121/500000)⟩,
   ⟨areaIndex (3,5,7),false,(603263/1000000)⟩, ⟨areaIndex (2,3,7),false,(47239/125000)⟩, ⟨areaIndex (0,1,7),true,(127087/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(147/1000)⟩, ⟨areaIndex (2,3,7),true,(210737/1000000)⟩, ⟨areaIndex (0,5,8),true,(8171/40000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 14, 16, 382, 25, 10],⟨areaIndex (2,3,8),true,(20427/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[7, 15, 17, 383, 19, 25, 394],⟨areaIndex (2,4,8),false,(13299/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 16, 18, 384, 397, 25, 11],⟨areaIndex (2,8,9),true,(157949/1000000)⟩⟩, .regular ⟨.polynomial 33,[403, 19],⟨areaIndex (1,3,4),true,(141573/200000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 42, 44],⟨areaIndex (0,1,3),true,(213043/500000)⟩⟩, .regular ⟨.polynomial 39,[421, 16, 387],⟨areaIndex (0,3,5),true,(15611/40000)⟩⟩,
   .regular ⟨.polynomial 66,[8, 33, 388],⟨areaIndex (1,3,5),true,(150003/200000)⟩⟩, .regular ⟨.polynomial 66,[375, 9, 389],⟨areaIndex (1,5,8),false,(176029/250000)⟩⟩,
   .regular ⟨.polynomial 40,[410, 408, 23],⟨areaIndex (1,4,8),true,(334229/1000000)⟩⟩, .regular ⟨.polynomial 76,[50, 409, 23],⟨areaIndex (1,5,8),true,(18829/40000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 43, 395],⟨areaIndex (2,3,4),true,(49583/125000)⟩⟩, .regular ⟨.polynomial 67,[21, 403, 24],⟨areaIndex (2,3,5),true,(29593/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(29593/40000)⟩, ⟨areaIndex (2,3,4),true,(49583/125000)⟩, ⟨areaIndex (1,5,8),true,(18829/40000)⟩,
   ⟨areaIndex (1,4,8),true,(334229/1000000)⟩, ⟨areaIndex (1,5,8),false,(176029/250000)⟩, ⟨areaIndex (1,3,5),true,(150003/200000)⟩,
   ⟨areaIndex (0,3,5),true,(15611/40000)⟩, ⟨areaIndex (0,1,3),true,(213043/500000)⟩, ⟨areaIndex (1,3,4),true,(141573/200000)⟩,
   ⟨areaIndex (2,8,9),true,(157949/1000000)⟩, ⟨areaIndex (2,4,8),false,(13299/40000)⟩, ⟨areaIndex (2,3,8),true,(20427/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 43,[404, 21, 44],⟨areaIndex (2,5,9),true,(205921/500000)⟩⟩, .regular ⟨.polynomial 68,[398, 14, 390],⟨areaIndex (3,4,9),true,(282661/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[396, 15, 45],⟨areaIndex (3,5,9),true,(15111/40000)⟩⟩, .regular ⟨.polynomial 4,[424, 60, 422, 11, 382],⟨areaIndex (1,2,3),true,(124667/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 3, 411, 40, 344],⟨areaIndex (2,4,9),true,(109451/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 3, 13, 412, 35],⟨areaIndex (1,3,9),true,(20321/125000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 34, 58, 403, 23],⟨areaIndex (1,3,8),true,(48209/250000)⟩⟩, .regular ⟨.polynomial 77,[37, 379, 414, 405, 7],⟨areaIndex (3,4,9),false,(67171/100000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 36, 30, 402, 26],⟨areaIndex (2,3,8),true,(82477/500000)⟩⟩, .regular ⟨.polynomial 70,[406, 25, 7, 37, 26],⟨areaIndex (3,8,9),true,(48581/500000)⟩⟩,
   .regular ⟨.polynomial 71,[62, 61, 424, 35, 27],⟨areaIndex (1,5,7),true,(149829/1000000)⟩⟩, .regular ⟨.polynomial 55,[425, 39, 423, 40, 23],⟨areaIndex (1,3,7),true,(80999/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(80999/500000)⟩, ⟨areaIndex (1,5,7),true,(149829/1000000)⟩, ⟨areaIndex (3,8,9),true,(48581/500000)⟩,
   ⟨areaIndex (2,3,8),true,(82477/500000)⟩, ⟨areaIndex (3,4,9),false,(67171/100000)⟩, ⟨areaIndex (1,3,8),true,(48209/250000)⟩,
   ⟨areaIndex (1,3,9),true,(20321/125000)⟩, ⟨areaIndex (2,4,9),true,(109451/500000)⟩, ⟨areaIndex (1,2,3),true,(124667/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(15111/40000)⟩, ⟨areaIndex (3,4,9),true,(282661/1000000)⟩, ⟨areaIndex (2,5,9),true,(205921/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 47,[417, 37, 416, 41, 31],⟨areaIndex (4,5,7),true,(197001/1000000)⟩⟩, .regular ⟨.polynomial 72,[18, 436, 10, 33, 7, 37, 391],⟨areaIndex (0,3,7),true,(145507/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[403, 434, 23, 428, 9, 426, 24],⟨areaIndex (1,7,9),true,(65713/500000)⟩⟩, .regular ⟨.polynomial 73,[15, 427, 40, 30, 419, 8, 19],⟨areaIndex (2,3,7),true,(6659/31250)⟩⟩,
   .regular ⟨.polynomial 48,[23, 406, 22, 19, 453, 413, 396],⟨areaIndex (0,4,8),true,(22573/125000)⟩⟩, .regular ⟨.polynomial 49,[17, 406, 16, 414, 424, 407, 389],⟨areaIndex (2,4,8),true,(2224/15625)⟩⟩,
   .regular ⟨.polynomial 20,[23, 441, 24, 3, 455, 34, 406],⟨areaIndex (5,7,9),true,(177617/1000000)⟩⟩, .regular ⟨.polynomial 21,[417, 28, 55, 9, 19, 408, 49],⟨areaIndex (5,8,9),true,(193417/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 6, 8],⟨areaIndex (0,1,3),true,(13581/31250)⟩⟩, .regular ⟨.polynomial 24,[449, 4, 418],⟨areaIndex (0,3,4),true,(45823/125000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 24, 416],⟨areaIndex (1,3,5),true,(756561/1000000)⟩⟩, .regular ⟨.polynomial 50,[403, 16, 417],⟨areaIndex (1,5,8),false,(703817/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(703817/1000000)⟩, ⟨areaIndex (1,3,5),true,(756561/1000000)⟩, ⟨areaIndex (0,3,4),true,(45823/125000)⟩,
   ⟨areaIndex (0,1,3),true,(13581/31250)⟩, ⟨areaIndex (5,8,9),true,(193417/1000000)⟩, ⟨areaIndex (5,7,9),true,(177617/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(2224/15625)⟩, ⟨areaIndex (0,4,8),true,(22573/125000)⟩, ⟨areaIndex (2,3,7),true,(6659/31250)⟩,
   ⟨areaIndex (1,7,9),true,(65713/500000)⟩, ⟨areaIndex (0,3,7),true,(145507/1000000)⟩, ⟨areaIndex (4,5,7),true,(197001/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 58,[13, 436, 50],⟨areaIndex (1,5,8),true,(95391/200000)⟩⟩, .regular ⟨.polynomial 51,[16, 7, 422],⟨areaIndex (2,3,4),true,(40029/100000)⟩⟩,
   .regular ⟨.polynomial 74,[10, 430, 51],⟨areaIndex (2,3,5),true,(23193/31250)⟩⟩, .regular ⟨.polynomial 27,[432, 431, 14],⟨areaIndex (2,4,5),true,(383001/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[432, 49, 9],⟨areaIndex (2,5,9),true,(417617/1000000)⟩⟩, .regular ⟨.polynomial 75,[426, 19, 418],⟨areaIndex (3,4,9),true,(141581/500000)⟩⟩,
   .regular ⟨.polynomial 29,[424, 20, 10],⟨areaIndex (3,5,9),true,(383579/1000000)⟩⟩, .regular ⟨.polynomial 30,[27],⟨areaIndex (1,2,5),true,(124667/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (3,4,5),false,(8057/31250)⟩⟩, .regular ⟨.polynomial 32,[7],⟨areaIndex (2,4,5),false,(59971/100000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,3,4),false,(616999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[421, 20, 458, 55, 13, 43, 5],⟨areaIndex (3,4,7),true,(919/2500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(919/2500)⟩, ⟨areaIndex (2,3,4),false,(616999/1000000)⟩, ⟨areaIndex (2,4,5),false,(59971/100000)⟩,
   ⟨areaIndex (3,4,5),false,(8057/31250)⟩, ⟨areaIndex (1,2,5),true,(124667/1000000)⟩, ⟨areaIndex (3,5,9),true,(383579/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(141581/500000)⟩, ⟨areaIndex (2,5,9),true,(417617/1000000)⟩, ⟨areaIndex (2,4,5),true,(383001/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(23193/31250)⟩, ⟨areaIndex (2,3,4),true,(40029/100000)⟩, ⟨areaIndex (1,5,8),true,(95391/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[422, 21, 459, 56, 42, 13, 5],⟨areaIndex (3,5,7),true,(221547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[423, 22, 460, 57, 465, 30, 27],⟨areaIndex (3,7,8),true,(109421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[424, 23, 461, 58, 21, 41, 427],⟨areaIndex (4,7,8),true,(149801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[425, 24, 462, 59, 62, 14, 19],⟨areaIndex (5,7,8),true,(239929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[421, 4, 454, 28, 477, 46, 466],⟨areaIndex (0,5,7),true,(12433/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[422, 438, 44, 34, 478, 47, 467],⟨areaIndex (0,5,8),true,(205599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 2, 454, 31, 38, 15, 33],⟨areaIndex (2,3,7),true,(107419/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 3, 455, 32, 462, 14, 52],⟨areaIndex (2,7,9),true,(3743/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[384, 7, 448, 1, 484, 23, 481],⟨areaIndex (0,1,7),true,(5121/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[385, 8, 449, 2, 385],⟨areaIndex (2,3,7),false,(185453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[386, 9, 450, 3, 386],⟨areaIndex (3,5,7),false,(299581/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 34, 451, 452, 12, 14],⟨areaIndex (3,4,7),false,(465619/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(465619/1000000)⟩, ⟨areaIndex (3,5,7),false,(299581/500000)⟩, ⟨areaIndex (2,3,7),false,(185453/500000)⟩,
   ⟨areaIndex (0,1,7),true,(5121/40000)⟩, ⟨areaIndex (2,7,9),true,(3743/25000)⟩, ⟨areaIndex (2,3,7),true,(107419/500000)⟩,
   ⟨areaIndex (0,5,8),true,(205599/1000000)⟩, ⟨areaIndex (0,5,7),true,(12433/100000)⟩, ⟨areaIndex (5,7,8),true,(239929/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(149801/1000000)⟩, ⟨areaIndex (3,7,8),true,(109421/1000000)⟩, ⟨areaIndex (3,5,7),true,(221547/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 35, 452, 453, 455, 18, 17],⟨areaIndex (3,7,9),true,(3351/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 10, 11, 446, 45, 470, 469],⟨areaIndex (1,2,8),true,(73449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 11, 12, 447, 58, 38],⟨areaIndex (1,3,8),true,(39741/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 12, 13, 448, 21, 2],⟨areaIndex (3,8,9),true,(12501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 13, 14, 449, 4],⟨areaIndex (4,7,8),false,(131599/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[45, 442, 1, 450, 10, 458, 9],⟨areaIndex (2,7,8),true,(117721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 14, 16, 448, 27, 11],⟨areaIndex (2,3,8),true,(33777/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[8, 15, 17, 449, 20, 27, 460],⟨areaIndex (2,4,8),false,(81043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 16, 18, 450, 463, 27, 12],⟨areaIndex (2,8,9),true,(80543/500000)⟩⟩, .regular ⟨.polynomial 33,[469, 19],⟨areaIndex (1,3,4),true,(709271/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 44, 46],⟨areaIndex (0,1,3),true,(43553/100000)⟩⟩, .regular ⟨.polynomial 39,[487, 17, 453],⟨areaIndex (0,3,5),true,(391599/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(391599/1000000)⟩, ⟨areaIndex (0,1,3),true,(43553/100000)⟩, ⟨areaIndex (1,3,4),true,(709271/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(80543/500000)⟩, ⟨areaIndex (2,4,8),false,(81043/250000)⟩, ⟨areaIndex (2,3,8),true,(33777/200000)⟩,
   ⟨areaIndex (2,7,8),true,(117721/1000000)⟩, ⟨areaIndex (4,7,8),false,(131599/500000)⟩, ⟨areaIndex (3,8,9),true,(12501/125000)⟩,
   ⟨areaIndex (1,3,8),true,(39741/200000)⟩, ⟨areaIndex (1,2,8),true,(73449/500000)⟩, ⟨areaIndex (3,7,9),true,(3351/20000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 66,[9, 35, 454],⟨areaIndex (1,3,5),true,(38433/50000)⟩⟩, .regular ⟨.polynomial 66,[441, 10, 455],⟨areaIndex (1,5,8),false,(174487/250000)⟩⟩,
   .regular ⟨.polynomial 40,[476, 474, 23],⟨areaIndex (1,4,8),true,(335801/1000000)⟩⟩, .regular ⟨.polynomial 76,[52, 475, 23],⟨areaIndex (1,5,8),true,(241379/500000)⟩⟩,
   .regular ⟨.polynomial 76,[2, 476, 24],⟨areaIndex (1,5,7),false,(365019/1000000)⟩⟩, .regular ⟨.polynomial 59,[10, 47, 462],⟨areaIndex (2,3,4),true,(404221/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[23, 470, 29],⟨areaIndex (2,3,5),true,(187733/250000)⟩⟩, .regular ⟨.polynomial 42,[471, 13, 27],⟨areaIndex (2,5,8),true,(9013/20000)⟩⟩,
   .regular ⟨.polynomial 43,[472, 24, 49],⟨areaIndex (2,5,9),true,(420337/1000000)⟩⟩, .regular ⟨.polynomial 68,[466, 17, 458],⟨areaIndex (3,4,9),true,(35751/125000)⟩⟩,
   .regular ⟨.polynomial 69,[464, 18, 50],⟨areaIndex (3,5,9),true,(15457/40000)⟩⟩, .regular ⟨.polynomial 4,[492, 65, 490, 13, 450],⟨areaIndex (1,2,3),true,(125513/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(125513/1000000)⟩, ⟨areaIndex (3,5,9),true,(15457/40000)⟩, ⟨areaIndex (3,4,9),true,(35751/125000)⟩,
   ⟨areaIndex (2,5,9),true,(420337/1000000)⟩, ⟨areaIndex (2,5,8),true,(9013/20000)⟩, ⟨areaIndex (2,3,5),true,(187733/250000)⟩,
   ⟨areaIndex (2,3,4),true,(404221/1000000)⟩, ⟨areaIndex (1,5,7),false,(365019/1000000)⟩, ⟨areaIndex (1,5,8),true,(241379/500000)⟩,
   ⟨areaIndex (1,4,8),true,(335801/1000000)⟩, ⟨areaIndex (1,5,8),false,(174487/250000)⟩, ⟨areaIndex (1,3,5),true,(38433/50000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 60,[6, 3, 479, 44, 412],⟨areaIndex (2,4,9),true,(113301/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 3, 15, 480, 38],⟨areaIndex (1,3,9),true,(165089/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 36, 62, 471, 26],⟨areaIndex (1,3,8),true,(49759/250000)⟩⟩, .regular ⟨.polynomial 77,[40, 447, 482, 473, 8],⟨areaIndex (3,4,9),false,(656677/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 38, 33, 470, 29],⟨areaIndex (2,3,8),true,(42621/250000)⟩⟩, .regular ⟨.polynomial 70,[474, 28, 7, 39, 29],⟨areaIndex (3,8,9),true,(100677/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[515, 11, 18, 46, 458],⟨areaIndex (0,2,5),true,(14987/125000)⟩⟩, .regular ⟨.polynomial 78,[0, 473, 19, 11, 419],⟨areaIndex (0,5,8),true,(103431/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 34, 68, 484, 43],⟨areaIndex (1,2,7),false,(5431/20000)⟩⟩, .regular ⟨.polynomial 71,[69, 68, 495, 44, 33],⟨areaIndex (1,5,7),true,(157041/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[496, 44, 494, 46, 29],⟨areaIndex (1,3,7),true,(168553/1000000)⟩⟩, .regular ⟨.polynomial 47,[488, 46, 487, 47, 37],⟨areaIndex (4,5,7),true,(203271/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(203271/1000000)⟩, ⟨areaIndex (1,3,7),true,(168553/1000000)⟩, ⟨areaIndex (1,5,7),true,(157041/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(5431/20000)⟩, ⟨areaIndex (0,5,8),true,(103431/500000)⟩, ⟨areaIndex (0,2,5),true,(14987/125000)⟩,
   ⟨areaIndex (3,8,9),true,(100677/1000000)⟩, ⟨areaIndex (2,3,8),true,(42621/250000)⟩, ⟨areaIndex (3,4,9),false,(656677/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(49759/250000)⟩, ⟨areaIndex (1,3,9),true,(165089/1000000)⟩, ⟨areaIndex (2,4,9),true,(113301/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 72,[23, 507, 13, 39, 10, 43, 462],⟨areaIndex (0,3,7),true,(149243/1000000)⟩⟩, .regular ⟨.polynomial 61,[474, 505, 28, 499, 12, 497, 29],⟨areaIndex (1,7,9),true,(68951/500000)⟩⟩,
   .regular ⟨.polynomial 73,[19, 498, 49, 36, 490, 11, 24],⟨areaIndex (2,3,7),true,(219839/1000000)⟩⟩, .regular ⟨.polynomial 64,[28, 491, 27, 507, 524, 0, 467],⟨areaIndex (0,2,7),true,(49193/500000)⟩⟩,
   .regular ⟨.polynomial 62,[29, 4, 28, 502, 525, 52, 468],⟨areaIndex (0,4,7),true,(201/1250)⟩⟩, .regular ⟨.polynomial 48,[30, 479, 29, 26, 526, 486, 469],⟨areaIndex (0,4,8),true,(182541/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[23, 479, 21, 487, 497, 480, 462],⟨areaIndex (2,4,8),true,(72289/500000)⟩⟩, .regular ⟨.polynomial 20,[30, 514, 31, 5, 528, 42, 479],⟨areaIndex (5,7,9),true,(183703/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[490, 35, 64, 14, 25, 481, 57],⟨areaIndex (5,8,9),true,(199963/1000000)⟩⟩, .regular ⟨.polynomial 22,[48, 8, 10],⟨areaIndex (0,1,3),true,(445821/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 9, 7],⟨areaIndex (0,2,3),true,(116867/250000)⟩⟩, .regular ⟨.polynomial 79,[7, 6, 500],⟨areaIndex (0,2,4),true,(176093/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(176093/500000)⟩, ⟨areaIndex (0,2,3),true,(116867/250000)⟩, ⟨areaIndex (0,1,3),true,(445821/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(199963/1000000)⟩, ⟨areaIndex (5,7,9),true,(183703/1000000)⟩, ⟨areaIndex (2,4,8),true,(72289/500000)⟩,
   ⟨areaIndex (0,4,8),true,(182541/1000000)⟩, ⟨areaIndex (0,4,7),true,(201/1250)⟩, ⟨areaIndex (0,2,7),true,(49193/500000)⟩,
   ⟨areaIndex (2,3,7),true,(219839/1000000)⟩, ⟨areaIndex (1,7,9),true,(68951/500000)⟩, ⟨areaIndex (0,3,7),true,(149243/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 65,[8, 519, 52],⟨areaIndex (0,2,9),true,(170553/500000)⟩⟩, .regular ⟨.polynomial 24,[525, 7, 494],⟨areaIndex (0,3,4),true,(368541/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[526, 18, 492],⟨areaIndex (0,3,5),true,(196431/500000)⟩⟩, .regular ⟨.polynomial 80,[18, 16, 53],⟨areaIndex (1,2,3),false,(473903/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[25, 36, 494],⟨areaIndex (1,3,5),true,(387397/500000)⟩⟩, .regular ⟨.polynomial 50,[481, 26, 495],⟨areaIndex (1,5,8),false,(697617/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 514, 62],⟨areaIndex (1,5,8),true,(48997/100000)⟩⟩, .regular ⟨.polynomial 51,[26, 12, 500],⟨areaIndex (2,3,4),true,(204031/500000)⟩⟩,
   .regular ⟨.polynomial 74,[17, 508, 67],⟨areaIndex (2,3,5),true,(755933/1000000)⟩⟩, .regular ⟨.polynomial 74,[445, 18, 509],⟨areaIndex (3,5,7),false,(594161/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[511, 510, 22],⟨areaIndex (2,4,5),true,(389271/1000000)⟩⟩, .regular ⟨.polynomial 28,[511, 63, 15],⟨areaIndex (2,5,9),true,(426423/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(426423/1000000)⟩, ⟨areaIndex (2,4,5),true,(389271/1000000)⟩, ⟨areaIndex (3,5,7),false,(594161/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(755933/1000000)⟩, ⟨areaIndex (2,3,4),true,(204031/500000)⟩, ⟨areaIndex (1,5,8),true,(48997/100000)⟩,
   ⟨areaIndex (1,5,8),false,(697617/1000000)⟩, ⟨areaIndex (1,3,5),true,(387397/500000)⟩, ⟨areaIndex (1,2,3),false,(473903/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(196431/500000)⟩, ⟨areaIndex (0,3,4),true,(368541/1000000)⟩, ⟨areaIndex (0,2,9),true,(170553/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 75,[505, 30, 497],⟨areaIndex (3,4,9),true,(286677/1000000)⟩⟩, .regular ⟨.polynomial 29,[503, 31, 16],⟨areaIndex (3,5,9),true,(9841/25000)⟩⟩,
   .regular ⟨.polynomial 30,[38],⟨areaIndex (1,2,5),true,(125513/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (3,4,5),false,(244067/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8],⟨areaIndex (2,4,5),false,(295969/500000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,3,4),false,(610729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[500, 28, 537, 69, 16, 56, 5],⟨areaIndex (3,4,7),true,(371331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[501, 29, 538, 70, 16, 14, 5],⟨areaIndex (3,5,7),true,(28279/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[502, 30, 539, 71, 544, 41, 38],⟨areaIndex (3,7,8),true,(22229/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[503, 31, 540, 72, 27, 54, 506],⟨areaIndex (4,7,8),true,(75723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[504, 32, 541, 73, 38, 15, 25],⟨areaIndex (5,7,8),true,(49337/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[500, 4, 533, 36, 556, 20, 545],⟨areaIndex (0,5,7),true,(124603/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(124603/1000000)⟩, ⟨areaIndex (5,7,8),true,(49337/200000)⟩, ⟨areaIndex (4,7,8),true,(75723/500000)⟩,
   ⟨areaIndex (3,7,8),true,(22229/200000)⟩, ⟨areaIndex (3,5,7),true,(28279/62500)⟩, ⟨areaIndex (3,4,7),true,(371331/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(610729/1000000)⟩, ⟨areaIndex (2,4,5),false,(295969/500000)⟩, ⟨areaIndex (3,4,5),false,(244067/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(125513/1000000)⟩, ⟨areaIndex (3,5,9),true,(9841/25000)⟩, ⟨areaIndex (3,4,9),true,(286677/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 1, 532, 38, 539, 12, 63],⟨areaIndex (2,7,9),true,(6111/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[461, 5, 525, 34, 561, 27, 558],⟨areaIndex (0,1,7),true,(16147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[462, 6, 526, 35, 462],⟨areaIndex (2,3,7),false,(5649/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[463, 7, 527, 36, 16, 521],⟨areaIndex (4,5,7),true,(101863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[464, 518, 56, 47, 45, 25],⟨areaIndex (0,5,8),true,(20749/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 1, 529, 530, 11, 13],⟨areaIndex (3,4,7),false,(457171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 2, 530, 531, 533, 17, 16],⟨areaIndex (3,7,9),true,(85331/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 9, 10, 524, 55, 548, 547],⟨areaIndex (1,2,8),true,(148989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 10, 11, 525, 70, 45],⟨areaIndex (1,3,8),true,(103361/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[3, 11, 12, 526, 15, 6],⟨areaIndex (2,3,8),false,(357723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[4, 12, 13, 527, 21, 3],⟨areaIndex (3,8,9),true,(26103/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 13, 14, 528, 5],⟨areaIndex (4,7,8),false,(126513/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(126513/500000)⟩, ⟨areaIndex (3,8,9),true,(26103/250000)⟩, ⟨areaIndex (2,3,8),false,(357723/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(103361/500000)⟩, ⟨areaIndex (1,2,8),true,(148989/1000000)⟩, ⟨areaIndex (3,7,9),true,(85331/500000)⟩,
   ⟨areaIndex (3,4,7),false,(457171/1000000)⟩, ⟨areaIndex (0,5,8),true,(20749/100000)⟩, ⟨areaIndex (4,5,7),true,(101863/500000)⟩,
   ⟨areaIndex (2,3,7),false,(5649/15625)⟩, ⟨areaIndex (0,1,7),true,(16147/125000)⟩, ⟨areaIndex (2,7,9),true,(6111/40000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[56, 521, 1, 529, 37, 36, 35],⟨areaIndex (0,2,8),true,(360763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[57, 522, 2, 530, 46, 538, 12],⟨areaIndex (2,7,8),true,(29857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[28, 15, 17, 528, 29, 47],⟨areaIndex (2,3,8),true,(21977/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[29, 16, 18, 529, 21, 28, 540],⟨areaIndex (2,4,8),false,(313517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[30, 17, 19, 530, 543, 28, 15],⟨areaIndex (2,8,9),true,(82363/500000)⟩⟩, .regular ⟨.polynomial 33,[549, 20],⟨areaIndex (1,3,4),true,(142199/200000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 53, 55],⟨areaIndex (0,1,3),true,(111743/250000)⟩⟩, .regular ⟨.polynomial 39,[567, 14, 533],⟨areaIndex (0,3,5),true,(39349/100000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 37, 534],⟨areaIndex (1,3,5),true,(197423/250000)⟩⟩, .regular ⟨.polynomial 66,[521, 12, 535],⟨areaIndex (1,5,8),false,(689931/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[556, 554, 24],⟨areaIndex (1,4,8),true,(168723/500000)⟩⟩, .regular ⟨.polynomial 76,[1, 555, 24],⟨areaIndex (1,5,7),false,(175123/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(175123/500000)⟩, ⟨areaIndex (1,4,8),true,(168723/500000)⟩, ⟨areaIndex (1,5,8),false,(689931/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(197423/250000)⟩, ⟨areaIndex (0,3,5),true,(39349/100000)⟩, ⟨areaIndex (0,1,3),true,(111743/250000)⟩,
   ⟨areaIndex (1,3,4),true,(142199/200000)⟩, ⟨areaIndex (2,8,9),true,(82363/500000)⟩, ⟨areaIndex (2,4,8),false,(313517/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(21977/125000)⟩, ⟨areaIndex (2,7,8),true,(29857/250000)⟩, ⟨areaIndex (0,2,8),true,(360763/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 59,[9, 53, 541],⟨areaIndex (2,3,4),true,(206697/500000)⟩⟩, .regular ⟨.polynomial 67,[58, 549, 29],⟨areaIndex (2,3,5),true,(765303/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[551, 550, 22],⟨areaIndex (2,4,5),true,(194863/500000)⟩⟩, .regular ⟨.polynomial 42,[551, 13, 28],⟨areaIndex (2,5,8),true,(459113/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[552, 27, 56],⟨areaIndex (2,5,9),true,(214739/500000)⟩⟩, .regular ⟨.polynomial 68,[546, 18, 538],⟨areaIndex (3,4,9),true,(72603/250000)⟩⟩,
   .regular ⟨.polynomial 69,[544, 19, 57],⟨areaIndex (3,5,9),true,(3179/8000)⟩⟩, .regular ⟨.polynomial 4,[572, 77, 570, 13, 530],⟨areaIndex (1,2,3),true,(63243/500000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 3, 559, 5, 492],⟨areaIndex (2,4,9),true,(235709/1000000)⟩⟩, .regular ⟨.polynomial 81,[15, 7, 53, 41, 533],⟨areaIndex (2,3,4),true,(216471/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 4, 16, 561, 40],⟨areaIndex (1,3,9),true,(84207/500000)⟩⟩, .regular ⟨.polynomial 45,[17, 38, 72, 552, 29],⟨areaIndex (1,3,8),true,(207141/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(207141/1000000)⟩, ⟨areaIndex (1,3,9),true,(84207/500000)⟩, ⟨areaIndex (2,3,4),true,(216471/500000)⟩,
   ⟨areaIndex (2,4,9),true,(235709/1000000)⟩, ⟨areaIndex (1,2,3),true,(63243/500000)⟩, ⟨areaIndex (3,5,9),true,(3179/8000)⟩,
   ⟨areaIndex (3,4,9),true,(72603/250000)⟩, ⟨areaIndex (2,5,9),true,(214739/500000)⟩, ⟨areaIndex (2,5,8),true,(459113/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(194863/500000)⟩, ⟨areaIndex (2,3,5),true,(765303/1000000)⟩, ⟨areaIndex (2,3,4),true,(206697/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 77,[42, 528, 563, 554, 10],⟨areaIndex (3,4,9),false,(637683/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 40, 70, 551, 51],⟨areaIndex (2,3,8),true,(177569/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[555, 31, 8, 41, 32],⟨areaIndex (3,8,9),true,(2633/25000)⟩⟩, .regular ⟨.polynomial 53,[596, 13, 19, 48, 539],⟨areaIndex (0,2,5),true,(121821/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[13, 44, 564, 558, 500],⟨areaIndex (4,5,7),true,(203953/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 38, 78, 565, 45],⟨areaIndex (1,2,7),false,(7663/31250)⟩⟩,
   .regular ⟨.polynomial 71,[79, 1, 576, 46, 36],⟨areaIndex (1,5,7),true,(167237/1000000)⟩⟩, .regular ⟨.polynomial 55,[577, 46, 575, 48, 31],⟨areaIndex (1,3,7),true,(88667/500000)⟩⟩,
   .regular ⟨.polynomial 47,[569, 48, 568, 49, 41],⟨areaIndex (4,5,7),true,(211909/1000000)⟩⟩, .regular ⟨.polynomial 83,[32, 559, 593, 17, 35],⟨areaIndex (0,5,8),true,(213149/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[25, 589, 15, 44, 11, 46, 544],⟨areaIndex (0,3,7),true,(19219/125000)⟩⟩, .regular ⟨.polynomial 61,[556, 587, 30, 581, 14, 579, 31],⟨areaIndex (1,7,9),true,(146369/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(146369/1000000)⟩, ⟨areaIndex (0,3,7),true,(19219/125000)⟩, ⟨areaIndex (0,5,8),true,(213149/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(211909/1000000)⟩, ⟨areaIndex (1,3,7),true,(88667/500000)⟩, ⟨areaIndex (1,5,7),true,(167237/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(7663/31250)⟩, ⟨areaIndex (4,5,7),true,(203953/1000000)⟩, ⟨areaIndex (0,2,5),true,(121821/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2633/25000)⟩, ⟨areaIndex (2,3,8),true,(177569/1000000)⟩, ⟨areaIndex (3,4,9),false,(637683/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 73,[22, 580, 52, 40, 572, 12, 26],⟨areaIndex (2,3,7),true,(22879/100000)⟩⟩, .regular ⟨.polynomial 64,[30, 573, 29, 589, 606, 0, 549],⟨areaIndex (0,2,7),true,(314/3125)⟩⟩,
   .regular ⟨.polynomial 62,[31, 5, 30, 584, 607, 55, 550],⟨areaIndex (0,4,7),true,(167579/1000000)⟩⟩, .regular ⟨.polynomial 48,[32, 561, 31, 28, 608, 568, 551],⟨areaIndex (0,4,8),true,(11557/62500)⟩⟩,
   .regular ⟨.polynomial 20,[31, 595, 32, 4, 609, 45, 560],⟨areaIndex (5,7,9),true,(38261/200000)⟩⟩, .regular ⟨.polynomial 21,[571, 36, 26, 14, 27, 562, 59],⟨areaIndex (5,8,9),true,(20883/100000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 7, 10],⟨areaIndex (0,1,3),true,(230131/500000)⟩⟩, .regular ⟨.polynomial 23,[5, 8, 6],⟨areaIndex (0,2,3),true,(241511/500000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 5, 581],⟨areaIndex (0,2,4),true,(361059/1000000)⟩⟩, .regular ⟨.polynomial 65,[7, 600, 56],⟨areaIndex (0,2,9),true,(69251/200000)⟩⟩,
   .regular ⟨.polynomial 24,[606, 6, 575],⟨areaIndex (0,3,4),true,(11591/31250)⟩⟩, .regular ⟨.polynomial 25,[607, 13, 573],⟨areaIndex (0,3,5),true,(399149/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(399149/1000000)⟩, ⟨areaIndex (0,3,4),true,(11591/31250)⟩, ⟨areaIndex (0,2,9),true,(69251/200000)⟩,
   ⟨areaIndex (0,2,4),true,(361059/1000000)⟩, ⟨areaIndex (0,2,3),true,(241511/500000)⟩, ⟨areaIndex (0,1,3),true,(230131/500000)⟩,
   ⟨areaIndex (5,8,9),true,(20883/100000)⟩, ⟨areaIndex (5,7,9),true,(38261/200000)⟩, ⟨areaIndex (0,4,8),true,(11557/62500)⟩,
   ⟨areaIndex (0,4,7),true,(167579/1000000)⟩, ⟨areaIndex (0,2,7),true,(314/3125)⟩, ⟨areaIndex (2,3,7),true,(22879/100000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 80,[18, 16, 57],⟨areaIndex (1,2,3),false,(214709/500000)⟩⟩, .regular ⟨.polynomial 84,[17, 18, 65],⟨areaIndex (1,3,5),true,(159407/200000)⟩⟩,
   .regular ⟨.polynomial 50,[562, 26, 576],⟨areaIndex (1,5,8),false,(86189/125000)⟩⟩, .regular ⟨.polynomial 58,[20, 595, 64],⟨areaIndex (1,5,8),true,(253461/500000)⟩⟩,
   .regular ⟨.polynomial 74,[15, 588, 68],⟨areaIndex (2,3,5),true,(387127/500000)⟩⟩, .regular ⟨.polynomial 74,[525, 16, 589],⟨areaIndex (3,5,7),false,(58521/100000)⟩⟩,
   .regular ⟨.polynomial 27,[591, 590, 21],⟨areaIndex (2,4,5),true,(397909/1000000)⟩⟩, .regular ⟨.polynomial 28,[591, 66, 14],⟨areaIndex (2,5,9),true,(10927/25000)⟩⟩,
   .regular ⟨.polynomial 75,[585, 29, 577],⟨areaIndex (3,4,9),true,(7283/25000)⟩⟩, .regular ⟨.polynomial 29,[583, 30, 15],⟨areaIndex (3,5,9),true,(8143/20000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (3,4,5),false,(112873/500000)⟩⟩, .regular ⟨.polynomial 32,[37],⟨areaIndex (2,4,5),false,(283529/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(283529/500000)⟩, ⟨areaIndex (3,4,5),false,(112873/500000)⟩, ⟨areaIndex (3,5,9),true,(8143/20000)⟩,
   ⟨areaIndex (3,4,9),true,(7283/25000)⟩, ⟨areaIndex (2,5,9),true,(10927/25000)⟩, ⟨areaIndex (2,4,5),true,(397909/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(58521/100000)⟩, ⟨areaIndex (2,3,5),true,(387127/500000)⟩, ⟨areaIndex (1,5,8),true,(253461/500000)⟩,
   ⟨areaIndex (1,5,8),false,(86189/125000)⟩, ⟨areaIndex (1,3,5),true,(159407/200000)⟩, ⟨areaIndex (1,2,3),false,(214709/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(602091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[579, 25, 616, 71, 14, 55, 4],⟨areaIndex (3,4,7),true,(376123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[580, 26, 617, 72, 14, 12, 4],⟨areaIndex (3,5,7),true,(462797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[581, 27, 618, 73, 623, 39, 36],⟨areaIndex (3,7,8),true,(4537/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[582, 28, 619, 74, 24, 53, 585],⟨areaIndex (4,7,8),true,(9597/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[583, 29, 620, 75, 31, 13, 23],⟨areaIndex (5,7,8),true,(64069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[579, 4, 612, 34, 635, 18, 624],⟨areaIndex (0,5,7),true,(62633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[579, 593, 15, 43, 618, 606, 11],⟨areaIndex (2,8,9),true,(82509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[17, 2, 612, 37, 619, 12, 0],⟨areaIndex (2,7,9),true,(39219/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[541, 6, 605, 32, 641, 26, 638],⟨areaIndex (0,1,7),true,(130657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[542, 7, 606, 33, 542],⟨areaIndex (2,3,7),false,(351203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[543, 8, 607, 34, 16, 601],⟨areaIndex (4,5,7),true,(212569/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(212569/1000000)⟩, ⟨areaIndex (2,3,7),false,(351203/1000000)⟩, ⟨areaIndex (0,1,7),true,(130657/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(39219/250000)⟩, ⟨areaIndex (2,8,9),true,(82509/500000)⟩, ⟨areaIndex (0,5,7),true,(62633/500000)⟩,
   ⟨areaIndex (5,7,8),true,(64069/250000)⟩, ⟨areaIndex (4,7,8),true,(9597/62500)⟩, ⟨areaIndex (3,7,8),true,(4537/40000)⟩,
   ⟨areaIndex (3,5,7),true,(462797/1000000)⟩, ⟨areaIndex (3,4,7),true,(376123/1000000)⟩, ⟨areaIndex (2,3,4),false,(602091/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[544, 598, 56, 46, 44, 24],⟨areaIndex (0,5,8),true,(42907/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 1, 609, 610, 12, 14],⟨areaIndex (3,4,7),false,(55203/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 2, 610, 611, 613, 17, 16],⟨areaIndex (3,7,9),true,(177047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 10, 11, 604, 55, 628, 627],⟨areaIndex (1,2,8),true,(76207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 11, 12, 605, 70, 44],⟨areaIndex (1,3,8),true,(219953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[3, 12, 13, 606, 16, 6],⟨areaIndex (2,3,8),false,(42489/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[4, 13, 14, 607, 21, 3],⟨areaIndex (3,8,9),true,(22421/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 14, 15, 608, 5],⟨areaIndex (4,7,8),false,(235199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[55, 601, 1, 609, 36, 35, 34],⟨areaIndex (0,2,8),true,(368803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[56, 602, 2, 610, 44, 618, 12],⟨areaIndex (2,7,8),true,(122119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[28, 16, 18, 608, 21, 27, 619],⟨areaIndex (2,4,8),false,(29781/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[29, 17, 19, 609, 622, 27, 14],⟨areaIndex (2,8,9),true,(2123/12500)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(2123/12500)⟩, ⟨areaIndex (2,4,8),false,(29781/100000)⟩, ⟨areaIndex (2,7,8),true,(122119/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(368803/1000000)⟩, ⟨areaIndex (4,7,8),false,(235199/1000000)⟩, ⟨areaIndex (3,8,9),true,(22421/200000)⟩,
   ⟨areaIndex (2,3,8),false,(42489/125000)⟩, ⟨areaIndex (1,3,8),true,(219953/1000000)⟩, ⟨areaIndex (1,2,8),true,(76207/500000)⟩,
   ⟨areaIndex (3,7,9),true,(177047/1000000)⟩, ⟨areaIndex (3,4,7),false,(55203/125000)⟩, ⟨areaIndex (0,5,8),true,(42907/200000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 33,[628, 20],⟨areaIndex (1,3,4),true,(28531/40000)⟩⟩, .regular ⟨.polynomial 36,[15, 50, 53],⟨areaIndex (0,1,3),true,(461743/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[646, 13, 612],⟨areaIndex (0,3,5),true,(80107/200000)⟩⟩, .regular ⟨.polynomial 66,[10, 35, 613],⟨areaIndex (1,3,5),true,(6559/8000)⟩⟩,
   .regular ⟨.polynomial 66,[600, 11, 614],⟨areaIndex (1,5,8),false,(6767/10000)⟩⟩, .regular ⟨.polynomial 40,[635, 633, 24],⟨areaIndex (1,4,8),true,(10611/31250)⟩⟩,
   .regular ⟨.polynomial 67,[53, 626, 27],⟨areaIndex (2,3,5),true,(784587/1000000)⟩⟩, .regular ⟨.polynomial 41,[628, 627, 19],⟨areaIndex (2,4,5),true,(398569/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[628, 10, 26],⟨areaIndex (2,5,8),true,(94279/200000)⟩⟩, .regular ⟨.polynomial 43,[629, 24, 52],⟨areaIndex (2,5,9),true,(441181/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[623, 15, 615],⟨areaIndex (3,4,9),true,(59621/200000)⟩⟩, .regular ⟨.polynomial 69,[621, 16, 53],⟨areaIndex (3,5,9),true,(82787/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(82787/200000)⟩, ⟨areaIndex (3,4,9),true,(59621/200000)⟩, ⟨areaIndex (2,5,9),true,(441181/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(94279/200000)⟩, ⟨areaIndex (2,4,5),true,(398569/1000000)⟩, ⟨areaIndex (2,3,5),true,(784587/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(10611/31250)⟩, ⟨areaIndex (1,5,8),false,(6767/10000)⟩, ⟨areaIndex (1,3,5),true,(6559/8000)⟩,
   ⟨areaIndex (0,3,5),true,(80107/200000)⟩, ⟨areaIndex (0,1,3),true,(461743/1000000)⟩, ⟨areaIndex (1,3,4),true,(28531/40000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 4,[649, 73, 647, 11, 607],⟨areaIndex (1,2,3),true,(127771/1000000)⟩⟩, .regular ⟨.polynomial 60,[75, 3, 636, 5, 569],⟨areaIndex (2,4,9),true,(125729/500000)⟩⟩,
   .regular ⟨.polynomial 81,[13, 7, 49, 39, 610],⟨areaIndex (2,3,4),true,(116881/250000)⟩⟩, .regular ⟨.polynomial 7,[2, 4, 14, 638, 38],⟨areaIndex (1,3,9),true,(34687/200000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 36, 68, 629, 26],⟨areaIndex (1,3,8),true,(110269/500000)⟩⟩, .regular ⟨.polynomial 70,[630, 26, 6, 37, 27],⟨areaIndex (3,8,9),true,(113847/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 39, 638, 632, 574],⟨areaIndex (4,5,7),true,(42581/200000)⟩⟩, .regular ⟨.polynomial 55,[649, 39, 647, 41, 23],⟨areaIndex (1,3,7),true,(48393/250000)⟩⟩,
   .regular ⟨.polynomial 85,[650, 38, 648, 1, 24],⟨areaIndex (1,5,7),true,(92759/500000)⟩⟩, .regular ⟨.polynomial 47,[642, 42, 641, 43, 34],⟨areaIndex (4,5,7),true,(222149/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[25, 632, 666, 13, 28],⟨areaIndex (0,5,8),true,(114939/500000)⟩⟩, .regular ⟨.polynomial 72,[19, 662, 11, 37, 7, 40, 617],⟨areaIndex (0,3,7),true,(80199/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(80199/500000)⟩, ⟨areaIndex (0,5,8),true,(114939/500000)⟩, ⟨areaIndex (4,5,7),true,(222149/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(92759/500000)⟩, ⟨areaIndex (1,3,7),true,(48393/250000)⟩, ⟨areaIndex (4,5,7),true,(42581/200000)⟩,
   ⟨areaIndex (3,8,9),true,(113847/1000000)⟩, ⟨areaIndex (1,3,8),true,(110269/500000)⟩, ⟨areaIndex (1,3,9),true,(34687/200000)⟩,
   ⟨areaIndex (2,3,4),true,(116881/250000)⟩, ⟨areaIndex (2,4,9),true,(125729/500000)⟩, ⟨areaIndex (1,2,3),true,(127771/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 61,[629, 660, 24, 654, 10, 652, 25],⟨areaIndex (1,7,9),true,(40151/250000)⟩⟩, .regular ⟨.polynomial 73,[18, 653, 46, 33, 645, 8, 20],⟨areaIndex (2,3,7),true,(60593/250000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 632, 23, 20, 679, 639, 622],⟨areaIndex (0,4,8),true,(37911/200000)⟩⟩, .regular ⟨.polynomial 21,[641, 27, 19, 9, 20, 632, 50],⟨areaIndex (5,8,9),true,(111393/500000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 4, 8],⟨areaIndex (0,1,3),true,(484627/1000000)⟩⟩, .regular ⟨.polynomial 25,[673, 6, 639],⟨areaIndex (0,3,5),true,(207939/500000)⟩⟩,
   .regular ⟨.polynomial 84,[10, 9, 51],⟨areaIndex (1,3,5),true,(841887/1000000)⟩⟩, .regular ⟨.polynomial 58,[10, 659, 49],⟨areaIndex (1,5,8),true,(267397/500000)⟩⟩,
   .regular ⟨.polynomial 74,[6, 652, 53],⟨areaIndex (2,3,5),true,(798169/1000000)⟩⟩, .regular ⟨.polynomial 27,[654, 653, 11],⟨areaIndex (2,4,5),true,(408149/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[644, 16, 6],⟨areaIndex (3,5,9),true,(429633/1000000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (3,4,5),false,(201831/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(201831/1000000)⟩, ⟨areaIndex (3,5,9),true,(429633/1000000)⟩, ⟨areaIndex (2,4,5),true,(408149/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(798169/1000000)⟩, ⟨areaIndex (1,5,8),true,(267397/500000)⟩, ⟨areaIndex (1,3,5),true,(841887/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(207939/500000)⟩, ⟨areaIndex (0,1,3),true,(484627/1000000)⟩, ⟨areaIndex (5,8,9),true,(111393/500000)⟩,
   ⟨areaIndex (0,4,8),true,(37911/200000)⟩, ⟨areaIndex (2,3,7),true,(60593/250000)⟩, ⟨areaIndex (1,7,9),true,(40151/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 32,[21],⟨areaIndex (2,4,5),false,(133119/250000)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (2,3,4),false,(591851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[640, 13, 677, 52, 8, 7, 3],⟨areaIndex (3,5,7),true,(24259/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[641, 14, 678, 53, 683, 22, 21],⟨areaIndex (3,7,8),true,(23481/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[642, 15, 679, 54, 13, 34, 645],⟨areaIndex (4,7,8),true,(39329/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[643, 16, 680, 55, 18, 9, 13],⟨areaIndex (5,7,8),true,(136623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[598, 3, 662, 16, 698, 13, 695],⟨areaIndex (0,1,7),true,(26631/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[599, 4, 663, 17, 9, 657],⟨areaIndex (4,5,7),true,(113933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 0, 664, 665, 6, 8],⟨areaIndex (3,4,7),false,(210181/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 4, 5, 658, 44, 25],⟨areaIndex (1,3,8),true,(242039/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(242039/1000000)⟩, ⟨areaIndex (3,4,7),false,(210181/500000)⟩, ⟨areaIndex (4,5,7),true,(113933/500000)⟩,
   ⟨areaIndex (0,1,7),true,(26631/200000)⟩, ⟨areaIndex (5,7,8),true,(136623/500000)⟩, ⟨areaIndex (4,7,8),true,(39329/250000)⟩,
   ⟨areaIndex (3,7,8),true,(23481/200000)⟩, ⟨areaIndex (3,5,7),true,(24259/50000)⟩, ⟨areaIndex (2,3,4),false,(591851/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(133119/250000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(26631/200000)⟩, ⟨areaIndex (0,3,7),true,(80199/500000)⟩,
   ⟨areaIndex (1,3,8),true,(242039/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(24259/50000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(23481/200000)⟩, ⟨areaIndex (4,5,7),true,(113933/500000)⟩,
   ⟨areaIndex (5,7,8),true,(136623/500000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmmStage2
