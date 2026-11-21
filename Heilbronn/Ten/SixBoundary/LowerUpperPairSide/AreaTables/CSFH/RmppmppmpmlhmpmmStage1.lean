module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((626817/1000000),(881577/1000000)), ((736291/1000000),(907/1000)), ((626817/1000000),(881577/1000000)), ((736291/1000000),(1)), ((135111/1000000),(597551/1000000)), ((14411/100000),(24063/40000)), ((63143/125000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(283429/500000)), ((312209/500000),(437703/500000)), ((77867/100000),(1)), ((119863/1000000),(545331/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (5,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(165552226407/500000000000)⟩, ⟨areaIndex (3,5,9),false,(80772069/100000000)⟩, ⟨areaIndex (3,5,8),false,(687974127/2000000000)⟩,
   ⟨areaIndex (3,4,5),false,(263709/1000000)⟩, ⟨areaIndex (2,5,9),false,(715005741427/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,8),false,(297561490119/500000000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,8),false,(146802926353/200000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(736291/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(60662957541/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(565084181121/2000000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (165552226407/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (80772069/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (687974127/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (263709/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (715005741427/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1083693/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (297561490119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1509655531387/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (146802926353/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844492432641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (60662957541/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (565084181121/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 3 0 2 4 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 2 4 0 1 3 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 6 8 0 2 3 4

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 7 8 1 2 5 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (3,5,6,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation9 : Relation := .fan (0,2,8) 6

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (2,4,8) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (3,5,7) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 3 4 6 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,6,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,3,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hs,
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[18, 60, 57],⟨areaIndex (2,3,6),false,(658493/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 33, 60, 39, 6],⟨areaIndex (0,2,7),true,(167609/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 22, 37, 28, 3],⟨areaIndex (2,5,8),true,(116899/1000000)⟩⟩, .regular ⟨.polynomial 3,[64, 51, 41, 68, 1, 53, 16],⟨areaIndex (0,4,7),true,(679/4000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 42, 52, 65, 67, 48, 16],⟨areaIndex (0,3,7),true,(130821/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 28, 49, 59, 63, 38, 22],⟨areaIndex (3,6,8),true,(102109/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 25, 52, 38, 57, 27, 10],⟨areaIndex (1,7,8),true,(138653/1000000)⟩⟩, .regular ⟨.polynomial 7,[33, 1, 29],⟨areaIndex (3,5,6),true,(288109/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[27, 51, 66, 69, 65, 46, 38],⟨areaIndex (4,6,8),true,(113483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[27, 48, 6, 8, 72, 54],⟨areaIndex (2,3,7),true,(95727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[25, 35, 66, 67, 6, 41, 38],⟨areaIndex (3,7,8),true,(119827/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(119827/1000000)⟩, ⟨areaIndex (2,3,7),true,(95727/1000000)⟩, ⟨areaIndex (4,6,8),true,(113483/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,6),true,(288109/1000000)⟩, ⟨areaIndex (1,7,8),true,(138653/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(102109/1000000)⟩, ⟨areaIndex (0,3,7),true,(130821/1000000)⟩, ⟨areaIndex (0,4,7),true,(679/4000)⟩,
   ⟨areaIndex (2,5,8),true,(116899/1000000)⟩, ⟨areaIndex (0,2,7),true,(167609/1000000)⟩, ⟨areaIndex (2,3,6),false,(658493/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[23, 48, 59, 64, 62, 56, 43],⟨areaIndex (3,4,6),true,(20887/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,4,5, true⟩,[23, 5, 60, 62, 22, 16],⟨areaIndex (4,5,6),false,(148149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[22, 33, 59, 7, 64, 43, 42],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 41, 12, 56, 81, 80, 79],⟨areaIndex (0,1,8),true,(29243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[15, 41, 50, 5, 53, 45, 6],⟨areaIndex (4,7,8),true,(61123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[24, 5, 49, 6, 83, 82, 1],⟨areaIndex (0,1,7),true,(62961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[23, 1, 50, 56, 58, 15],⟨areaIndex (2,5,7),true,(69589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[24, 2, 51, 57, 10, 50, 21],⟨areaIndex (3,5,7),false,(159683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[25, 3, 52, 58, 26, 20],⟨areaIndex (4,5,7),false,(635787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 42, 9, 47, 86, 85, 3],⟨areaIndex (0,1,8),true,(999/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 43, 10, 48, 65, 3],⟨areaIndex (2,5,8),true,(127469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[9, 45, 13, 47, 8, 50, 48],⟨areaIndex (3,7,8),true,(122577/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(122577/1000000)⟩, ⟨areaIndex (2,5,8),true,(127469/1000000)⟩, ⟨areaIndex (0,1,8),true,(999/8000)⟩,
   ⟨areaIndex (4,5,7),false,(635787/1000000)⟩, ⟨areaIndex (3,5,7),false,(159683/250000)⟩, ⟨areaIndex (2,5,7),true,(69589/500000)⟩,
   ⟨areaIndex (0,1,7),true,(62961/500000)⟩, ⟨areaIndex (4,7,8),true,(61123/500000)⟩, ⟨areaIndex (0,1,8),true,(29243/250000)⟩,
   ⟨areaIndex (3,4,7),true,(50811/500000)⟩, ⟨areaIndex (4,5,6),false,(148149/200000)⟩, ⟨areaIndex (3,4,6),true,(20887/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[3, 45, 7, 48, 63, 60, 58],⟨areaIndex (2,6,8),true,(120207/1000000)⟩⟩, .regular ⟨.polynomial 9,[85, 79, 0],⟨areaIndex (0,2,8),true,(306207/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 58, 9],⟨areaIndex (2,4,8),true,(154123/500000)⟩⟩, .regular ⟨.polynomial 11,[53, 3, 48],⟨areaIndex (3,5,7),true,(308577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[89, 60, 2, 66, 33],⟨areaIndex (0,2,7),true,(17167/100000)⟩⟩, .regular ⟨.polynomial 12,[73, 10, 72, 67, 35],⟨areaIndex (2,3,7),true,(96369/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[70, 62, 68, 7, 35],⟨areaIndex (2,5,7),true,(140993/1000000)⟩⟩, .regular ⟨.polynomial 14,[74, 52, 0, 57, 11],⟨areaIndex (2,5,8),true,(127733/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[97, 70, 80, 93, 14, 76, 44],⟨areaIndex (0,3,7),true,(67923/500000)⟩⟩, .regular ⟨.polynomial 15,[20, 2, 58, 73, 18, 69, 24],⟨areaIndex (4,6,7),true,(48907/500000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 68, 0],⟨areaIndex (2,4,6),true,(141907/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[53, 5, 2, 6, 91, 8, 64],⟨areaIndex (4,7,8),true,(15953/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(15953/125000)⟩, ⟨areaIndex (2,4,6),true,(141907/500000)⟩, ⟨areaIndex (4,6,7),true,(48907/500000)⟩,
   ⟨areaIndex (0,3,7),true,(67923/500000)⟩, ⟨areaIndex (2,5,8),true,(127733/1000000)⟩, ⟨areaIndex (2,5,7),true,(140993/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(96369/1000000)⟩, ⟨areaIndex (0,2,7),true,(17167/100000)⟩, ⟨areaIndex (3,5,7),true,(308577/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(154123/500000)⟩, ⟨areaIndex (0,2,8),true,(306207/1000000)⟩, ⟨areaIndex (2,6,8),true,(120207/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[51, 11, 90, 96, 94, 80, 65],⟨areaIndex (3,4,6),true,(106457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[51, 61, 92, 93, 4, 22, 9],⟨areaIndex (3,7,8),true,(130529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[45, 0, 70, 8, 104, 103, 16],⟨areaIndex (0,1,7),true,(127227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[44, 3, 71, 77, 79, 7],⟨areaIndex (2,5,7),true,(70519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[20, 61, 2, 66, 105, 104, 1],⟨areaIndex (0,1,8),true,(25013/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 62, 3, 67, 84, 1],⟨areaIndex (2,5,8),true,(127739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[21, 63, 6, 66, 7, 78, 76],⟨areaIndex (2,6,8),true,(120911/1000000)⟩⟩, .regular ⟨.polynomial 9,[103, 97, 0],⟨areaIndex (0,2,8),true,(306911/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 76, 8],⟨areaIndex (2,4,8),true,(39203/125000)⟩⟩, .regular ⟨.polynomial 11,[71, 7, 66],⟨areaIndex (3,5,7),true,(316529/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[107, 78, 2, 84, 51],⟨areaIndex (0,2,7),true,(171791/1000000)⟩⟩, .regular ⟨.polynomial 12,[91, 7, 90, 85, 53],⟨areaIndex (2,3,7),true,(96619/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(96619/1000000)⟩, ⟨areaIndex (0,2,7),true,(171791/1000000)⟩, ⟨areaIndex (3,5,7),true,(316529/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(39203/125000)⟩, ⟨areaIndex (0,2,8),true,(306911/1000000)⟩, ⟨areaIndex (2,6,8),true,(120911/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(127739/1000000)⟩, ⟨areaIndex (0,1,8),true,(25013/200000)⟩, ⟨areaIndex (2,5,7),true,(70519/500000)⟩,
   ⟨areaIndex (0,1,7),true,(127227/1000000)⟩, ⟨areaIndex (3,7,8),true,(130529/1000000)⟩, ⟨areaIndex (3,4,6),true,(106457/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[88, 80, 86, 6, 53],⟨areaIndex (2,5,7),true,(141039/1000000)⟩⟩, .regular ⟨.polynomial 14,[92, 70, 0, 75, 29],⟨areaIndex (2,5,8),true,(6387/50000)⟩⟩,
   .regular ⟨.polynomial 4,[115, 88, 98, 111, 11, 94, 62],⟨areaIndex (0,3,7),true,(27209/200000)⟩⟩, .regular ⟨.polynomial 15,[14, 2, 76, 91, 36, 87, 42],⟨areaIndex (4,6,7),true,(98133/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[90, 86, 0],⟨areaIndex (2,4,6),true,(284133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[71, 5, 2, 6, 109, 8, 82],⟨areaIndex (4,7,8),true,(128541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[69, 11, 108, 114, 112, 98, 83],⟨areaIndex (3,4,6),true,(106517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[69, 79, 110, 111, 4, 40, 9],⟨areaIndex (3,7,8),true,(65753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[63, 0, 88, 8, 122, 121, 15],⟨areaIndex (0,1,7),true,(15909/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[36, 78, 3, 81, 4, 93, 91],⟨areaIndex (2,6,8),true,(60479/500000)⟩⟩,
   .regular ⟨.polynomial 9,[118, 112, 0],⟨areaIndex (0,2,8),true,(153479/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 91, 3],⟨areaIndex (2,3,8),true,(2569/8000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(2569/8000)⟩, ⟨areaIndex (0,2,8),true,(153479/500000)⟩, ⟨areaIndex (2,6,8),true,(60479/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15909/125000)⟩, ⟨areaIndex (3,7,8),true,(65753/500000)⟩, ⟨areaIndex (3,4,6),true,(106517/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(128541/1000000)⟩, ⟨areaIndex (2,4,6),true,(284133/1000000)⟩, ⟨areaIndex (4,6,7),true,(98133/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(27209/200000)⟩, ⟨areaIndex (2,5,8),true,(6387/50000)⟩, ⟨areaIndex (2,5,7),true,(141039/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[98, 92, 6],⟨areaIndex (2,4,8),true,(314541/1000000)⟩⟩, .regular ⟨.polynomial 1,[122, 93, 2, 99, 66],⟨areaIndex (0,2,7),true,(171799/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[127, 100, 110, 123, 5, 106, 74],⟨areaIndex (0,3,7),true,(34013/250000)⟩⟩, .regular ⟨.polynomial 15,[8, 14, 88, 103, 48, 99, 54],⟨areaIndex (4,6,7),true,(98143/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[102, 98, 0],⟨areaIndex (2,4,6),true,(284143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[83, 17, 2, 3, 121, 4, 94],⟨areaIndex (4,7,8),true,(128691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, true⟩,[57, 92, 16, 6, 84, 82],⟨areaIndex (0,2,8),false,(36681/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[46, 88, 1, 91, 2, 103, 101],⟨areaIndex (2,6,8),true,(120959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[1, 0, 122, 128, 126, 112, 97],⟨areaIndex (3,4,6),true,(106529/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 20, 94, 109, 54, 105, 60],⟨areaIndex (4,6,7),true,(19629/200000)⟩⟩,
   .regular ⟨.polynomial 16,[108, 104, 0],⟨areaIndex (2,4,6),true,(56829/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(56829/200000)⟩, ⟨areaIndex (4,6,7),true,(19629/200000)⟩, ⟨areaIndex (3,4,6),true,(106529/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(120959/1000000)⟩, ⟨areaIndex (0,2,8),false,(36681/50000)⟩, ⟨areaIndex (4,7,8),true,(128691/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(284143/1000000)⟩, ⟨areaIndex (4,6,7),true,(98143/1000000)⟩, ⟨areaIndex (0,3,7),true,(34013/250000)⟩,
   ⟨areaIndex (0,2,7),true,(171799/1000000)⟩, ⟨areaIndex (2,4,8),true,(314541/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(56829/200000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hsub : exported.all (state5.contains) = true := by decide +kernel
  intro e he
  exact hb6 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmStage1
