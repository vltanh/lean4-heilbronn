module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((14817/100000),(341761/500000)), ((13647/125000),(201211/500000)), ((573241/1000000),(881577/1000000)), ((608429/1000000),(907/1000)), ((573241/1000000),(881577/1000000)), ((304177/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((329967/1000000),(788577/1000000)), ((120403/1000000),(551537/1000000)), ((13647/125000),(563503/1000000)), ((179577/500000),(223627/250000)), ((366087/500000),(1)), ((120403/1000000),(565373/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(644109160817/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(750853983893/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(946688587/1000000000)⟩, ⟨areaIndex (2,3,4),false,(426759/1000000)⟩, ⟨areaIndex (1,5,9),false,(119068645331/125000000000)⟩,
   ⟨areaIndex (1,4,9),false,(166989836361/200000000000)⟩, ⟨areaIndex (1,2,4),false,(772401/1000000)⟩, ⟨areaIndex (0,4,5),false,(75095373591/100000000000)⟩,
   ⟨areaIndex (0,3,5),false,(85183/100000)⟩, ⟨areaIndex (0,2,9),false,(615794149091/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,9),false,(83827870597/125000000000)⟩, ⟨areaIndex (0,1,4),false,(72993498391/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(193363615929/250000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(249146016107/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(3041810941/5000000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(255891209289/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(573241/1000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (644109160817/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (750853983893/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946688587/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (426759/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (119068645331/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (166989836361/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (772401/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (75095373591/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (85183/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (615794149091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (83827870597/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72993498391/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (193363615929/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (249146016107/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (3041810941/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (255891209289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (573241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 0 4 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 9 0 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,5,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 30],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 30, 20],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 55, 62, 59, 16],⟨areaIndex (0,2,5),true,(54291/500000)⟩⟩, .regular ⟨.polynomial 3,[63, 43, 61, 45, 8],⟨areaIndex (0,1,3),true,(205427/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 41, 1, 50, 16],⟨areaIndex (1,2,5),true,(107703/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 33, 37, 34, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 29, 40, 32, 10],⟨areaIndex (3,5,9),true,(10719/62500)⟩⟩, .regular ⟨.polynomial 7,[40, 23, 1, 26, 6],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 31, 59, 48, 14],⟨areaIndex (0,3,9),true,(58291/500000)⟩⟩, .regular ⟨.polynomial 9,[46, 57, 2, 65, 43, 59, 10],⟨areaIndex (0,3,7),true,(118719/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 57, 38, 61, 41, 58, 20],⟨areaIndex (4,7,8),true,(47413/500000)⟩⟩, .regular ⟨.polynomial 11,[66, 3, 35, 8, 63, 48, 13],⟨areaIndex (0,3,8),true,(99147/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(99147/1000000)⟩, ⟨areaIndex (4,7,8),true,(47413/500000)⟩, ⟨areaIndex (0,3,7),true,(118719/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(58291/500000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (3,5,9),true,(10719/62500)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(107703/1000000)⟩, ⟨areaIndex (0,1,3),true,(205427/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(54291/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[29, 9, 60, 45, 63, 6, 13],⟨areaIndex (0,4,7),true,(135267/1000000)⟩⟩, .regular ⟨.polynomial 13,[56, 7, 38, 8, 54, 46, 16],⟨areaIndex (1,4,7),true,(12109/125000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 62, 68, 53, 74, 34, 29],⟨areaIndex (5,7,9),true,(58939/500000)⟩⟩, .regular ⟨.polynomial 15,[3, 64, 36],⟨areaIndex (0,3,5),true,(285147/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[48, 44, 5],⟨areaIndex (2,4,8),true,(140413/500000)⟩⟩, .regular ⟨.polynomial 17,[50],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .support 18 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [1, 18] ⟨areaIndex (4,8,9),true,(10401/100000)⟩, .regular ⟨.polynomial 19,[65],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 20,[73],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[55],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[36, 62, 71, 82, 78, 66, 46],⟨areaIndex (3,4,7),true,(851/8000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(851/8000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(10401/100000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,8),true,(140413/500000)⟩, ⟨areaIndex (0,3,5),true,(285147/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(58939/500000)⟩, ⟨areaIndex (1,4,7),true,(12109/125000)⟩, ⟨areaIndex (0,4,7),true,(135267/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[35, 56, 11, 80, 15, 58, 47],⟨areaIndex (3,7,9),true,(95487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[35, 52, 73, 81, 78, 58, 43],⟨areaIndex (4,5,7),true,(160419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[36, 53, 74, 82, 78, 9, 7],⟨areaIndex (4,7,8),true,(123029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[36, 48, 76, 15, 75, 2, 12],⟨areaIndex (7,8,9),true,(96167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[36, 47, 77, 80, 18, 4, 50],⟨areaIndex (3,7,8),true,(64641/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[36, 61, 15, 74, 69, 63, 52],⟨areaIndex (3,7,9),true,(23079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 51, 22, 65, 91, 26, 90],⟨areaIndex (0,1,8),true,(21249/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 52, 23, 66, 9],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 53, 24, 67, 70, 34],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 4, 61, 69, 70, 25],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[36, 8, 0, 66, 12, 60],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[37, 9, 1, 67, 37],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (3,5,7),false,(345923/500000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩,
   ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (0,1,8),true,(21249/200000)⟩,
   ⟨areaIndex (3,7,9),true,(23079/200000)⟩, ⟨areaIndex (3,7,8),true,(64641/500000)⟩, ⟨areaIndex (7,8,9),true,(96167/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(123029/1000000)⟩, ⟨areaIndex (4,5,7),true,(160419/500000)⟩, ⟨areaIndex (3,7,9),true,(95487/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[38, 55, 28, 19, 93, 15],⟨areaIndex (0,2,8),true,(79179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[39, 56, 29, 20, 19, 38],⟨areaIndex (2,8,9),false,(154431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 11, 66, 70, 95, 1],⟨areaIndex (0,2,7),true,(101041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 12, 67, 71, 72, 31],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[2, 12, 67, 68, 101, 9, 98],⟨areaIndex (0,1,7),true,(30749/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 57, 12, 62, 37, 101, 0],⟨areaIndex (0,1,8),true,(7009/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 58, 15, 61, 99, 21, 3],⟨areaIndex (0,2,8),true,(197357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[7, 59, 16, 62, 76, 3],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 92, 83],⟨areaIndex (0,1,9),true,(77249/250000)⟩⟩, .regular ⟨.polynomial 24,[86, 84, 15],⟨areaIndex (1,3,9),true,(60279/200000)⟩⟩,
   .regular ⟨.polynomial 25,[82, 74, 17],⟨areaIndex (2,3,8),true,(157641/500000)⟩⟩, .regular ⟨.polynomial 0,[49, 79, 7],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (2,3,8),true,(157641/500000)⟩, ⟨areaIndex (1,3,9),true,(60279/200000)⟩,
   ⟨areaIndex (0,1,9),true,(77249/250000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩, ⟨areaIndex (0,2,8),true,(197357/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(7009/62500)⟩, ⟨areaIndex (0,1,7),true,(30749/250000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101041/1000000)⟩, ⟨areaIndex (2,8,9),false,(154431/250000)⟩, ⟨areaIndex (0,2,8),true,(79179/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[80, 76, 21],⟨areaIndex (2,4,8),true,(309029/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 76, 34],⟨areaIndex (2,5,9),true,(64297/200000)⟩⟩,
   .regular ⟨.polynomial 28,[78, 77, 22],⟨areaIndex (2,8,9),true,(282167/1000000)⟩⟩, .regular ⟨.polynomial 3,[111, 5, 6, 93, 56],⟨areaIndex (0,1,3),true,(226771/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[109, 80, 9, 84, 19],⟨areaIndex (0,2,7),true,(26607/250000)⟩⟩, .regular ⟨.polynomial 30,[91, 3, 87, 86, 31],⟨areaIndex (2,4,9),true,(56567/500000)⟩⟩,
   .regular ⟨.polynomial 5,[87, 82, 86, 10, 21],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩, .regular ⟨.polynomial 6,[92, 78, 89, 81, 32],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 79, 2, 80, 33],⟨areaIndex (4,8,9),true,(8019/62500)⟩⟩, .regular ⟨.polynomial 7,[90, 73, 2, 76, 9],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[92, 1, 7, 81, 40],⟨areaIndex (3,8,9),true,(499/4000)⟩⟩, .regular ⟨.polynomial 11,[114, 1, 83, 38, 111, 96, 61],⟨areaIndex (0,3,8),true,(117607/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(117607/1000000)⟩, ⟨areaIndex (3,8,9),true,(499/4000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(8019/62500)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,5,7),true,(55487/500000)⟩,
   ⟨areaIndex (2,4,9),true,(56567/500000)⟩, ⟨areaIndex (0,2,7),true,(26607/250000)⟩, ⟨areaIndex (0,1,3),true,(226771/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(282167/1000000)⟩, ⟨areaIndex (2,5,9),true,(64297/200000)⟩, ⟨areaIndex (2,4,8),true,(309029/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[103, 5, 36, 40, 101, 93, 38],⟨areaIndex (1,4,7),true,(123823/1000000)⟩⟩, .regular ⟨.polynomial 33,[98, 109, 45, 88, 40, 31, 73],⟨areaIndex (5,7,9),true,(69989/500000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 111, 83],⟨areaIndex (0,3,5),true,(303607/1000000)⟩⟩, .regular ⟨.polynomial 34,[65, 95, 8],⟨areaIndex (4,5,7),false,(677603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[74, 91, 112, 11, 4, 17, 5],⟨areaIndex (3,7,8),true,(29739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[75, 92, 113, 12, 117, 16, 8],⟨areaIndex (4,7,8),true,(131727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[75, 87, 115, 6, 114, 36, 4],⟨areaIndex (7,8,9),true,(10193/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[74, 99, 6, 112, 21, 101, 90],⟨areaIndex (3,7,9),true,(118091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[46, 89, 10, 21, 106, 70],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[71, 43, 14, 101, 47, 95],⟨areaIndex (3,5,7),false,(685437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[72, 89, 12, 21, 52, 71],⟨areaIndex (2,8,9),false,(24637/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[73, 90, 13, 22, 105, 94, 15],⟨areaIndex (3,8,9),true,(36061/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(36061/250000)⟩, ⟨areaIndex (2,8,9),false,(24637/40000)⟩, ⟨areaIndex (3,5,7),false,(685437/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(669441/1000000)⟩, ⟨areaIndex (3,7,9),true,(118091/1000000)⟩, ⟨areaIndex (7,8,9),true,(10193/100000)⟩,
   ⟨areaIndex (4,7,8),true,(131727/1000000)⟩, ⟨areaIndex (3,7,8),true,(29739/200000)⟩, ⟨areaIndex (4,5,7),false,(677603/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(303607/1000000)⟩, ⟨areaIndex (5,7,9),true,(69989/500000)⟩, ⟨areaIndex (1,4,7),true,(123823/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 6, 100, 104, 129, 29],⟨areaIndex (0,2,7),true,(26763/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 7, 101, 105, 106, 15],⟨areaIndex (2,5,7),true,(111751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[3, 7, 101, 102, 135, 32, 29],⟨areaIndex (0,1,7),true,(16063/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 91, 10, 96, 23, 135, 0],⟨areaIndex (0,1,8),true,(115967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[12, 92, 10, 95, 133, 55, 3],⟨areaIndex (0,2,8),true,(102231/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[13, 93, 11, 96, 110, 3],⟨areaIndex (2,5,8),true,(27647/250000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 126, 117],⟨areaIndex (0,1,9),true,(39313/125000)⟩⟩, .regular ⟨.polynomial 24,[120, 118, 11],⟨areaIndex (1,3,9),true,(304091/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[116, 108, 15],⟨areaIndex (2,3,8),true,(66939/200000)⟩⟩, .regular ⟨.polynomial 0,[83, 113, 7],⟨areaIndex (4,5,7),false,(338413/500000)⟩⟩,
   .regular ⟨.polynomial 26,[114, 110, 16],⟨areaIndex (2,4,8),true,(317727/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 110, 21],⟨areaIndex (2,5,9),true,(344729/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(344729/1000000)⟩, ⟨areaIndex (2,4,8),true,(317727/1000000)⟩, ⟨areaIndex (4,5,7),false,(338413/500000)⟩,
   ⟨areaIndex (2,3,8),true,(66939/200000)⟩, ⟨areaIndex (1,3,9),true,(304091/1000000)⟩, ⟨areaIndex (0,1,9),true,(39313/125000)⟩,
   ⟨areaIndex (2,5,8),true,(27647/250000)⟩, ⟨areaIndex (0,2,8),true,(102231/500000)⟩, ⟨areaIndex (0,1,8),true,(115967/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(16063/125000)⟩, ⟨areaIndex (2,5,7),true,(111751/1000000)⟩, ⟨areaIndex (0,2,7),true,(26763/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[144, 4, 5, 126, 89],⟨areaIndex (0,1,3),true,(28819/125000)⟩⟩, .regular ⟨.polynomial 29,[142, 113, 8, 117, 16],⟨areaIndex (0,2,7),true,(108039/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[124, 2, 120, 119, 64],⟨areaIndex (2,4,9),true,(116169/1000000)⟩⟩, .regular ⟨.polynomial 5,[120, 115, 119, 9, 18],⟨areaIndex (2,5,7),true,(55887/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 111, 1, 112, 65],⟨areaIndex (4,8,9),true,(13187/100000)⟩⟩, .regular ⟨.polynomial 7,[122, 105, 1, 108, 7],⟨areaIndex (2,5,8),true,(55359/500000)⟩⟩,
   .regular ⟨.polynomial 11,[145, 0, 114, 69, 142, 127, 92],⟨areaIndex (0,3,8),true,(7353/62500)⟩⟩, .regular ⟨.polynomial 13,[134, 3, 67, 71, 132, 124, 69],⟨areaIndex (1,4,7),true,(61983/500000)⟩⟩,
   .regular ⟨.polynomial 33,[129, 140, 29, 119, 71, 24, 104],⟨areaIndex (5,7,9),true,(71391/500000)⟩⟩, .regular ⟨.polynomial 15,[2, 142, 114],⟨areaIndex (0,3,5),true,(9489/31250)⟩⟩,
   .regular ⟨.polynomial 34,[96, 126, 6],⟨areaIndex (4,5,7),false,(676803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[105, 122, 143, 9, 4, 14, 23],⟨areaIndex (3,7,8),true,(155093/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(155093/1000000)⟩, ⟨areaIndex (4,5,7),false,(676803/1000000)⟩, ⟨areaIndex (0,3,5),true,(9489/31250)⟩,
   ⟨areaIndex (5,7,9),true,(71391/500000)⟩, ⟨areaIndex (1,4,7),true,(61983/500000)⟩, ⟨areaIndex (0,3,8),true,(7353/62500)⟩,
   ⟨areaIndex (2,5,8),true,(55359/500000)⟩, ⟨areaIndex (4,8,9),true,(13187/100000)⟩, ⟨areaIndex (2,5,7),true,(55887/500000)⟩,
   ⟨areaIndex (2,4,9),true,(116169/1000000)⟩, ⟨areaIndex (0,2,7),true,(108039/1000000)⟩, ⟨areaIndex (0,1,3),true,(28819/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[106, 123, 144, 10, 148, 13, 7],⟨areaIndex (4,7,8),true,(66879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[106, 118, 146, 6, 145, 29, 4],⟨areaIndex (7,8,9),true,(51307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[105, 130, 6, 143, 18, 132, 121],⟨areaIndex (3,7,9),true,(7401/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[77, 120, 9, 18, 137, 101],⟨areaIndex (2,4,8),false,(334557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[102, 74, 12, 132, 78, 126],⟨areaIndex (3,5,7),false,(68453/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[103, 120, 11, 18, 83, 102],⟨areaIndex (2,8,9),false,(24631/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[104, 121, 12, 19, 136, 125, 46],⟨areaIndex (3,8,9),true,(72843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 6, 131, 135, 160, 26],⟨areaIndex (0,2,7),true,(27023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 7, 132, 136, 137, 14],⟨areaIndex (2,5,7),true,(111847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[3, 7, 132, 133, 166, 29, 26],⟨areaIndex (0,1,7),true,(64961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 122, 10, 127, 21, 166, 0],⟨areaIndex (0,1,8),true,(116703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[12, 123, 10, 126, 164, 86, 3],⟨areaIndex (0,2,8),true,(41157/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(41157/200000)⟩, ⟨areaIndex (0,1,8),true,(116703/1000000)⟩, ⟨areaIndex (0,1,7),true,(64961/500000)⟩,
   ⟨areaIndex (2,5,7),true,(111847/1000000)⟩, ⟨areaIndex (0,2,7),true,(27023/250000)⟩, ⟨areaIndex (3,8,9),true,(72843/500000)⟩,
   ⟨areaIndex (2,8,9),false,(24631/40000)⟩, ⟨areaIndex (3,5,7),false,(68453/100000)⟩, ⟨areaIndex (2,4,8),false,(334557/500000)⟩,
   ⟨areaIndex (3,7,9),true,(7401/62500)⟩, ⟨areaIndex (7,8,9),true,(51307/500000)⟩, ⟨areaIndex (4,7,8),true,(66879/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[13, 124, 11, 127, 141, 3],⟨areaIndex (2,5,8),true,(27683/250000)⟩⟩, .regular ⟨.polynomial 23,[3, 157, 148],⟨areaIndex (0,1,9),true,(157961/500000)⟩⟩,
   .regular ⟨.polynomial 24,[151, 149, 11],⟨areaIndex (1,3,9),true,(9513/31250)⟩⟩, .regular ⟨.polynomial 25,[147, 139, 15],⟨areaIndex (2,3,8),true,(341093/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[114, 144, 7],⟨areaIndex (4,5,7),false,(67673/100000)⟩⟩, .regular ⟨.polynomial 26,[145, 141, 16],⟨areaIndex (2,4,8),true,(159879/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 141, 21],⟨areaIndex (2,5,9),true,(347629/1000000)⟩⟩, .regular ⟨.polynomial 3,[175, 4, 5, 157, 120],⟨areaIndex (0,1,3),true,(23149/100000)⟩⟩,
   .regular ⟨.polynomial 29,[173, 144, 8, 148, 16],⟨areaIndex (0,2,7),true,(27069/250000)⟩⟩, .regular ⟨.polynomial 30,[155, 2, 151, 150, 95],⟨areaIndex (2,4,9),true,(29137/250000)⟩⟩,
   .regular ⟨.polynomial 5,[151, 146, 150, 9, 18],⟨areaIndex (2,5,7),true,(111849/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 142, 1, 143, 96],⟨areaIndex (4,8,9),true,(66301/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(66301/500000)⟩, ⟨areaIndex (2,5,7),true,(111849/1000000)⟩, ⟨areaIndex (2,4,9),true,(29137/250000)⟩,
   ⟨areaIndex (0,2,7),true,(27069/250000)⟩, ⟨areaIndex (0,1,3),true,(23149/100000)⟩, ⟨areaIndex (2,5,9),true,(347629/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(159879/500000)⟩, ⟨areaIndex (4,5,7),false,(67673/100000)⟩, ⟨areaIndex (2,3,8),true,(341093/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(9513/31250)⟩, ⟨areaIndex (0,1,9),true,(157961/500000)⟩, ⟨areaIndex (2,5,8),true,(27683/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 7,[153, 136, 1, 139, 7],⟨areaIndex (2,5,8),true,(13843/125000)⟩⟩, .regular ⟨.polynomial 11,[176, 0, 145, 100, 173, 158, 123],⟨areaIndex (0,3,8),true,(117651/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[165, 3, 98, 102, 163, 155, 100],⟨areaIndex (1,4,7),true,(6199/50000)⟩⟩, .regular ⟨.polynomial 33,[160, 171, 29, 150, 102, 24, 135],⟨areaIndex (5,7,9),true,(142889/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 173, 145],⟨areaIndex (0,3,5),true,(303651/1000000)⟩⟩, .regular ⟨.polynomial 34,[127, 157, 6],⟨areaIndex (4,5,7),false,(84591/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[136, 153, 174, 9, 4, 14, 23],⟨areaIndex (3,7,8),true,(6253/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[137, 154, 175, 10, 179, 13, 7],⟨areaIndex (4,7,8),true,(134209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[137, 149, 177, 6, 176, 29, 4],⟨areaIndex (7,8,9),true,(20533/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[136, 161, 6, 174, 18, 163, 152],⟨areaIndex (3,7,9),true,(23691/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[108, 151, 9, 18, 168, 132],⟨areaIndex (2,4,8),false,(133817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[133, 105, 12, 163, 109, 157],⟨areaIndex (3,5,7),false,(136889/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(136889/200000)⟩, ⟨areaIndex (2,4,8),false,(133817/200000)⟩, ⟨areaIndex (3,7,9),true,(23691/200000)⟩,
   ⟨areaIndex (7,8,9),true,(20533/200000)⟩, ⟨areaIndex (4,7,8),true,(134209/1000000)⟩, ⟨areaIndex (3,7,8),true,(6253/40000)⟩,
   ⟨areaIndex (4,5,7),false,(84591/125000)⟩, ⟨areaIndex (0,3,5),true,(303651/1000000)⟩, ⟨areaIndex (5,7,9),true,(142889/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(6199/50000)⟩, ⟨areaIndex (0,3,8),true,(117651/1000000)⟩, ⟨areaIndex (2,5,8),true,(13843/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[134, 151, 11, 18, 114, 133],⟨areaIndex (2,8,9),false,(307881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[135, 152, 12, 19, 167, 156, 77],⟨areaIndex (3,8,9),true,(146023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 6, 162, 166, 191, 26],⟨areaIndex (0,2,7),true,(108281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 7, 163, 167, 168, 14],⟨areaIndex (2,5,7),true,(6991/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[3, 7, 163, 164, 197, 29, 26],⟨areaIndex (0,1,7),true,(16281/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 153, 10, 158, 21, 197, 0],⟨areaIndex (0,1,8),true,(58439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[12, 154, 10, 157, 195, 117, 3],⟨areaIndex (0,2,8),true,(41207/200000)⟩⟩, .regular ⟨.polynomial 23,[2, 187, 178],⟨areaIndex (0,1,9),true,(39531/125000)⟩⟩,
   .regular ⟨.polynomial 24,[181, 179, 10],⟨areaIndex (1,3,9),true,(60891/200000)⟩⟩, .regular ⟨.polynomial 25,[177, 169, 14],⟨areaIndex (2,3,8),true,(13693/40000)⟩⟩,
   .regular ⟨.polynomial 0,[144, 174, 6],⟨areaIndex (4,5,7),false,(676721/1000000)⟩⟩, .regular ⟨.polynomial 26,[175, 171, 15],⟨areaIndex (2,4,8),true,(320209/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(320209/1000000)⟩, ⟨areaIndex (4,5,7),false,(676721/1000000)⟩, ⟨areaIndex (2,3,8),true,(13693/40000)⟩,
   ⟨areaIndex (1,3,9),true,(60891/200000)⟩, ⟨areaIndex (0,1,9),true,(39531/125000)⟩, ⟨areaIndex (0,2,8),true,(41207/200000)⟩,
   ⟨areaIndex (0,1,8),true,(58439/500000)⟩, ⟨areaIndex (0,1,7),true,(16281/125000)⟩, ⟨areaIndex (2,5,7),true,(6991/62500)⟩,
   ⟨areaIndex (0,2,7),true,(108281/1000000)⟩, ⟨areaIndex (3,8,9),true,(146023/1000000)⟩, ⟨areaIndex (2,8,9),false,(307881/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[8, 171, 20],⟨areaIndex (2,5,9),true,(69549/200000)⟩⟩, .regular ⟨.polynomial 3,[205, 4, 5, 187, 150],⟨areaIndex (0,1,3),true,(115851/500000)⟩⟩,
   .regular ⟨.polynomial 29,[203, 174, 7, 178, 15],⟨areaIndex (0,2,7),true,(27079/250000)⟩⟩, .regular ⟨.polynomial 30,[185, 2, 181, 180, 125],⟨areaIndex (2,4,9),true,(116563/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 171, 0, 172, 125],⟨areaIndex (4,8,9),true,(16593/125000)⟩⟩, .regular ⟨.polynomial 7,[182, 165, 13, 168, 6],⟨areaIndex (2,5,8),true,(55373/500000)⟩⟩,
   .regular ⟨.polynomial 13,[193, 14, 126, 130, 191, 183, 128],⟨areaIndex (1,4,7),true,(123981/1000000)⟩⟩, .regular ⟨.polynomial 33,[188, 199, 26, 178, 130, 21, 163],⟨areaIndex (5,7,9),true,(71451/500000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 179, 0],⟨areaIndex (2,5,9),true,(173879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[163, 180, 201, 6, 31, 11, 19],⟨areaIndex (3,7,8),true,(39143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[164, 181, 202, 7, 206, 10, 5],⟨areaIndex (4,7,8),true,(4197/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[164, 176, 204, 33, 203, 25, 3],⟨areaIndex (7,8,9),true,(102671/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(102671/1000000)⟩, ⟨areaIndex (4,7,8),true,(4197/31250)⟩, ⟨areaIndex (3,7,8),true,(39143/250000)⟩,
   ⟨areaIndex (2,5,9),true,(173879/500000)⟩, ⟨areaIndex (5,7,9),true,(71451/500000)⟩, ⟨areaIndex (1,4,7),true,(123981/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(55373/500000)⟩, ⟨areaIndex (4,8,9),true,(16593/125000)⟩, ⟨areaIndex (2,4,9),true,(116563/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(27079/250000)⟩, ⟨areaIndex (0,1,3),true,(115851/500000)⟩, ⟨areaIndex (2,5,9),true,(69549/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[163, 188, 5, 201, 15, 190, 179],⟨areaIndex (3,7,9),true,(118459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[135, 178, 7, 15, 195, 159],⟨areaIndex (2,4,8),false,(669083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[160, 132, 22, 190, 136, 184],⟨areaIndex (3,5,7),false,(684437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[161, 178, 9, 15, 141, 160],⟨areaIndex (2,8,9),false,(615761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[162, 179, 10, 16, 194, 183, 104],⟨areaIndex (3,8,9),true,(73049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[1, 5, 188, 189, 222, 23, 21],⟨areaIndex (0,1,7),true,(32581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 178, 8, 183, 16, 222, 0],⟨areaIndex (0,1,8),true,(58459/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[20, 179, 8, 182, 220, 142, 16],⟨areaIndex (0,2,8),true,(206083/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 212, 203],⟨areaIndex (0,1,9),true,(79081/250000)⟩⟩, .regular ⟨.polynomial 24,[206, 204, 8],⟨areaIndex (1,3,9),true,(304459/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[202, 194, 12],⟨areaIndex (2,3,8),true,(85643/250000)⟩⟩, .regular ⟨.polynomial 26,[199, 195, 12],⟨areaIndex (2,4,8),true,(20019/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(20019/62500)⟩, ⟨areaIndex (2,3,8),true,(85643/250000)⟩, ⟨areaIndex (1,3,9),true,(304459/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(79081/250000)⟩, ⟨areaIndex (0,2,8),true,(206083/1000000)⟩, ⟨areaIndex (0,1,8),true,(58459/500000)⟩,
   ⟨areaIndex (0,1,7),true,(32581/250000)⟩, ⟨areaIndex (3,8,9),true,(73049/500000)⟩, ⟨areaIndex (2,8,9),false,(615761/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(684437/1000000)⟩, ⟨areaIndex (2,4,8),false,(669083/1000000)⟩, ⟨areaIndex (3,7,9),true,(118459/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[228, 2, 3, 210, 173],⟨areaIndex (0,1,3),true,(231751/1000000)⟩⟩, .regular ⟨.polynomial 29,[226, 197, 5, 201, 11],⟨areaIndex (0,2,7),true,(108323/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[208, 17, 204, 203, 148],⟨areaIndex (2,4,9),true,(23313/200000)⟩⟩, .regular ⟨.polynomial 31,[3, 194, 0, 195, 148],⟨areaIndex (4,8,9),true,(132773/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[209, 220, 47, 199, 151, 15, 184],⟨areaIndex (5,7,9),true,(142903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[183, 200, 221, 3, 51, 6, 12],⟨areaIndex (3,7,8),true,(156623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[184, 201, 222, 4, 226, 6, 2],⟨areaIndex (4,7,8),true,(33581/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[182, 207, 24, 220, 9, 209, 198],⟨areaIndex (3,7,9),true,(5923/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[178, 195, 26, 8, 210, 199, 120],⟨areaIndex (3,8,9),true,(146113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[17, 21, 204, 205, 238, 14, 12],⟨areaIndex (0,1,7),true,(130341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[19, 194, 4, 199, 9, 238, 0],⟨areaIndex (0,1,8),true,(116927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[36, 195, 4, 198, 236, 158, 9],⟨areaIndex (0,2,8),true,(206093/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(206093/1000000)⟩, ⟨areaIndex (0,1,8),true,(116927/1000000)⟩, ⟨areaIndex (0,1,7),true,(130341/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(146113/1000000)⟩, ⟨areaIndex (3,7,9),true,(5923/50000)⟩, ⟨areaIndex (4,7,8),true,(33581/250000)⟩,
   ⟨areaIndex (3,7,8),true,(156623/1000000)⟩, ⟨areaIndex (5,7,9),true,(142903/1000000)⟩, ⟨areaIndex (4,8,9),true,(132773/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(23313/200000)⟩, ⟨areaIndex (0,2,7),true,(108323/1000000)⟩, ⟨areaIndex (0,1,3),true,(231751/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[2, 228, 219],⟨areaIndex (0,1,9),true,(316341/1000000)⟩⟩, .regular ⟨.polynomial 24,[222, 220, 5],⟨areaIndex (1,3,9),true,(15223/50000)⟩⟩,
   .regular ⟨.polynomial 25,[218, 210, 8],⟨areaIndex (2,3,8),true,(342623/1000000)⟩⟩, .regular ⟨.polynomial 26,[215, 211, 8],⟨areaIndex (2,4,8),true,(80081/250000)⟩⟩,
   .regular ⟨.polynomial 3,[244, 2, 3, 226, 189],⟨areaIndex (0,1,3),true,(231761/1000000)⟩⟩, .regular ⟨.polynomial 29,[242, 213, 5, 217, 27],⟨areaIndex (0,2,7),true,(27081/250000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 209, 15, 210, 163],⟨areaIndex (4,8,9),true,(132779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[197, 214, 235, 1, 65, 4, 10],⟨areaIndex (3,7,8),true,(78317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[198, 215, 236, 2, 240, 4, 1],⟨areaIndex (4,7,8),true,(16791/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[198, 210, 238, 67, 237, 13, 16],⟨areaIndex (7,8,9),true,(6417/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[30, 0, 217, 218, 251, 11, 9],⟨areaIndex (0,1,7),true,(26069/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[32, 207, 3, 212, 6, 251, 0],⟨areaIndex (0,1,8),true,(1827/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(1827/15625)⟩, ⟨areaIndex (0,1,7),true,(26069/200000)⟩, ⟨areaIndex (7,8,9),true,(6417/62500)⟩,
   ⟨areaIndex (4,7,8),true,(16791/125000)⟩, ⟨areaIndex (3,7,8),true,(78317/500000)⟩, ⟨areaIndex (4,8,9),true,(132779/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(27081/250000)⟩, ⟨areaIndex (0,1,3),true,(231761/1000000)⟩, ⟨areaIndex (2,4,8),true,(80081/250000)⟩,
   ⟨areaIndex (2,3,8),true,(342623/1000000)⟩, ⟨areaIndex (1,3,9),true,(15223/50000)⟩, ⟨areaIndex (0,1,9),true,(316341/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[1, 240, 231],⟨areaIndex (0,1,9),true,(63269/200000)⟩⟩, .regular ⟨.polynomial 26,[225, 221, 4],⟨areaIndex (2,4,8),true,(40041/125000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 217, 23, 218, 171],⟨areaIndex (4,8,9),true,(132781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[205, 222, 243, 9, 247, 1, 0],⟨areaIndex (4,7,8),true,(134329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[36, 6, 223, 224, 257, 4, 3],⟨areaIndex (0,1,7),true,(65173/500000)⟩⟩, .regular ⟨.polynomial 23,[0, 245, 236],⟨areaIndex (0,1,9),true,(158173/500000)⟩⟩,
   .regular ⟨.polynomial 26,[230, 226, 2],⟨areaIndex (2,4,8),true,(320329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[209, 226, 247, 13, 251, 0, 4],⟨areaIndex (4,7,8),true,(13433/100000)⟩⟩,
   .regular ⟨.polynomial 26,[232, 228, 0],⟨areaIndex (2,4,8),true,(32033/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(32033/100000)⟩, ⟨areaIndex (4,7,8),true,(13433/100000)⟩, ⟨areaIndex (2,4,8),true,(320329/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(158173/500000)⟩, ⟨areaIndex (0,1,7),true,(65173/500000)⟩, ⟨areaIndex (4,7,8),true,(134329/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(132781/1000000)⟩, ⟨areaIndex (2,4,8),true,(40041/125000)⟩, ⟨areaIndex (0,1,9),true,(63269/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(158173/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(15223/50000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(32033/100000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmStage1
