module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((626817/1000000),(881577/1000000)), ((736291/1000000),(907/1000)), ((626817/1000000),(881577/1000000)), ((736291/1000000),(1)), ((135111/1000000),(74679/125000)), ((72063/500000),(75189/125000)), ((63143/125000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(283429/500000)), ((312209/500000),(437703/500000)), ((77867/100000),(1)), ((119863/1000000),(545331/1000000))]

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
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(165552226407/500000000000)⟩, ⟨areaIndex (3,5,9),false,(80772069/100000000)⟩, ⟨areaIndex (3,5,8),false,(687974127/2000000000)⟩,
   ⟨areaIndex (2,5,9),false,(715005741427/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(941706019/1000000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(755543/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(146802926353/200000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩,
   ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(736291/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(60662957541/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(565084181121/2000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941706019/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (755543/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (76655357151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 6 0 2 3 4

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 1 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 1 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 1 2 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,6)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,4,6)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,2,8) 6

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,6) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (3,5,7) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,9) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (4,5,6) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 9 2 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,6,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,6) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 70, 67],⟨areaIndex (2,3,6),false,(658493/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 66, 27],⟨areaIndex (0,4,5),true,(12293/40000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 57, 56],⟨areaIndex (4,5,6),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[75, 70, 73, 71, 20],⟨areaIndex (0,4,6),true,(5847/62500)⟩⟩,
   .regular ⟨.polynomial 4,[76, 41, 73, 48, 8],⟨areaIndex (0,2,7),true,(167609/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 45, 52, 51, 11],⟨areaIndex (2,4,9),true,(51811/500000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 43, 50, 47, 10],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 27, 47, 37, 8],⟨areaIndex (2,5,8),true,(116899/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[81, 63, 59, 83, 76, 69, 24],⟨areaIndex (1,3,6),true,(102109/1000000)⟩⟩, .regular ⟨.polynomial 9,[86, 53, 66, 81, 83, 60, 18],⟨areaIndex (0,3,7),true,(130821/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 4, 30, 61, 39, 53, 15],⟨areaIndex (3,8,9),true,(111721/1000000)⟩⟩, .regular ⟨.polynomial 11,[69, 4, 45, 73, 68, 57, 17],⟨areaIndex (1,4,7),true,(29867/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(29867/250000)⟩, ⟨areaIndex (3,8,9),true,(111721/1000000)⟩, ⟨areaIndex (0,3,7),true,(130821/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(102109/1000000)⟩, ⟨areaIndex (2,5,8),true,(116899/1000000)⟩, ⟨areaIndex (2,5,7),true,(135077/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(51811/500000)⟩, ⟨areaIndex (0,2,7),true,(167609/1000000)⟩, ⟨areaIndex (0,4,6),true,(5847/62500)⟩,
   ⟨areaIndex (4,5,6),false,(695577/1000000)⟩, ⟨areaIndex (0,4,5),true,(12293/40000)⟩, ⟨areaIndex (2,3,6),false,(658493/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[84, 34, 10, 49, 83, 37, 17],⟨areaIndex (0,7,8),true,(27013/200000)⟩⟩, .regular ⟨.polynomial 13,[75, 32, 66, 50, 72, 35, 16],⟨areaIndex (1,7,8),true,(138653/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[89, 81, 5],⟨areaIndex (0,1,3),true,(288109/1000000)⟩⟩, .regular ⟨.polynomial 15,[90, 11, 70],⟨areaIndex (0,1,4),true,(4368/15625)⟩⟩,
   .regular ⟨.polynomial 16,[6, 79, 44],⟨areaIndex (0,3,9),true,(316821/1000000)⟩⟩, .regular ⟨.polynomial 17,[77, 5, 61],⟨areaIndex (1,2,4),true,(76367/250000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 7, 38],⟨areaIndex (3,5,9),true,(297721/1000000)⟩⟩, .support 19 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [3, 37] ⟨areaIndex (0,4,7),true,(34963/200000)⟩,
   .regular ⟨.polynomial 20,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[38, 70, 88, 91, 87, 64, 54],⟨areaIndex (4,6,8),true,(113483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[38, 66, 2, 17, 95, 73],⟨areaIndex (2,3,7),true,(95727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[39, 67, 3, 18, 6, 70, 55],⟨areaIndex (3,7,9),true,(116611/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(116611/1000000)⟩, ⟨areaIndex (2,3,7),true,(95727/1000000)⟩, ⟨areaIndex (4,6,8),true,(113483/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,7),true,(34963/200000)⟩, ⟨areaIndex (3,5,9),true,(297721/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(76367/250000)⟩, ⟨areaIndex (0,3,9),true,(316821/1000000)⟩, ⟨areaIndex (0,1,4),true,(4368/15625)⟩,
   ⟨areaIndex (0,1,3),true,(288109/1000000)⟩, ⟨areaIndex (1,7,8),true,(138653/1000000)⟩, ⟨areaIndex (0,7,8),true,(27013/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[38, 62, 88, 94, 92, 75, 57],⟨areaIndex (3,4,6),true,(5207/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[38, 51, 90, 91, 15, 59, 56],⟨areaIndex (3,7,8),true,(119827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[38, 50, 89, 6, 104, 8, 85],⟨areaIndex (1,2,7),true,(2309/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[38, 46, 90, 14, 95, 60, 59],⟨areaIndex (3,4,7),true,(50347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[38, 5, 85, 1, 12, 100, 96],⟨areaIndex (0,4,7),true,(122389/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[39, 6, 86, 2, 84, 74, 4],⟨areaIndex (4,6,7),true,(59889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[38, 57, 84, 85, 87, 2, 61],⟨areaIndex (3,6,7),true,(113433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[38, 50, 83, 17, 89, 64, 63],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 62, 24, 80, 110, 17, 108],⟨areaIndex (0,1,8),true,(59073/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[32, 2, 72, 10, 76, 66, 11],⟨areaIndex (4,7,8),true,(64009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[39, 60, 26, 77, 81, 66, 15],⟨areaIndex (3,8,9),true,(157789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[39, 1, 72, 79, 113, 19, 2],⟨areaIndex (0,1,7),true,(64667/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64667/500000)⟩, ⟨areaIndex (3,8,9),true,(157789/1000000)⟩, ⟨areaIndex (4,7,8),true,(64009/500000)⟩,
   ⟨areaIndex (0,1,8),true,(59073/500000)⟩, ⟨areaIndex (3,4,7),true,(50811/500000)⟩, ⟨areaIndex (3,6,7),true,(113433/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(59889/500000)⟩, ⟨areaIndex (0,4,7),true,(122389/500000)⟩, ⟨areaIndex (3,4,7),true,(50347/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2309/20000)⟩, ⟨areaIndex (3,7,8),true,(119827/1000000)⟩, ⟨areaIndex (3,4,6),true,(5207/50000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[40, 2, 73, 80, 82, 28],⟨areaIndex (2,5,7),true,(69589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[41, 3, 74, 81, 16, 72, 39],⟨areaIndex (3,5,7),false,(159683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[42, 4, 75, 82, 43, 38],⟨areaIndex (4,5,7),false,(635787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 61, 13, 69, 89, 2],⟨areaIndex (2,5,8),true,(127469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[37, 63, 18, 66, 8, 71, 9],⟨areaIndex (3,7,8),true,(6607/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 63, 7, 67, 86, 83, 80],⟨areaIndex (2,6,8),true,(120207/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[112, 106, 0],⟨areaIndex (0,2,8),true,(306207/1000000)⟩⟩, .regular ⟨.polynomial 22,[87, 82, 13],⟨areaIndex (2,4,6),true,(152889/500000)⟩⟩,
   .regular ⟨.polynomial 23,[88, 81, 10],⟨areaIndex (2,4,8),true,(157009/500000)⟩⟩, .regular ⟨.polynomial 24,[75, 4, 67],⟨areaIndex (3,5,7),true,(15907/50000)⟩⟩,
   .regular ⟨.polynomial 25,[76, 11, 66],⟨areaIndex (3,5,9),true,(343789/1000000)⟩⟩, .regular ⟨.polynomial 26,[73, 25, 70],⟨areaIndex (4,5,6),true,(299483/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(299483/1000000)⟩, ⟨areaIndex (3,5,9),true,(343789/1000000)⟩, ⟨areaIndex (3,5,7),true,(15907/50000)⟩,
   ⟨areaIndex (2,4,8),true,(157009/500000)⟩, ⟨areaIndex (2,4,6),true,(152889/500000)⟩, ⟨areaIndex (0,2,8),true,(306207/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(120207/1000000)⟩, ⟨areaIndex (3,7,8),true,(6607/50000)⟩, ⟨areaIndex (2,5,8),true,(127469/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(635787/1000000)⟩, ⟨areaIndex (3,5,7),false,(159683/250000)⟩, ⟨areaIndex (2,5,7),true,(69589/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[120, 85, 5, 92, 52],⟨areaIndex (0,2,7),true,(17167/100000)⟩⟩, .regular ⟨.polynomial 27,[100, 12, 99, 93, 54],⟨areaIndex (2,3,7),true,(96369/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[96, 87, 94, 10, 54],⟨areaIndex (2,5,7),true,(140993/1000000)⟩⟩, .regular ⟨.polynomial 28,[101, 73, 0, 81, 13],⟨areaIndex (2,5,8),true,(127733/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 96, 109, 124, 16, 103, 61],⟨areaIndex (0,3,7),true,(137459/1000000)⟩⟩, .regular ⟨.polynomial 11,[111, 2, 21, 115, 110, 99, 32],⟨areaIndex (1,4,7),true,(25551/200000)⟩⟩,
   .regular ⟨.polynomial 29,[105, 75, 89, 90, 100, 30, 33],⟨areaIndex (4,7,9),true,(13863/125000)⟩⟩, .regular ⟨.polynomial 16,[2, 118, 31],⟨areaIndex (0,3,9),true,(34707/100000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 113, 6],⟨areaIndex (1,2,3),true,(304819/1000000)⟩⟩, .regular ⟨.polynomial 17,[30, 3, 101],⟨areaIndex (1,2,4),true,(67241/200000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 97, 27],⟨areaIndex (2,3,6),true,(151401/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 96, 18],⟨areaIndex (2,3,8),true,(321509/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(321509/1000000)⟩, ⟨areaIndex (2,3,6),true,(151401/500000)⟩, ⟨areaIndex (1,2,4),true,(67241/200000)⟩,
   ⟨areaIndex (1,2,3),true,(304819/1000000)⟩, ⟨areaIndex (0,3,9),true,(34707/100000)⟩, ⟨areaIndex (4,7,9),true,(13863/125000)⟩,
   ⟨areaIndex (1,4,7),true,(25551/200000)⟩, ⟨areaIndex (0,3,7),true,(137459/1000000)⟩, ⟨areaIndex (2,5,8),true,(127733/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(140993/1000000)⟩, ⟨areaIndex (2,3,7),true,(96369/1000000)⟩, ⟨areaIndex (0,2,7),true,(17167/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[3],⟨areaIndex (1,2,5),true,(304819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[78, 2, 128, 131, 127, 16, 94],⟨areaIndex (4,6,8),true,(117339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[78, 106, 33, 13, 6, 109, 94],⟨areaIndex (3,7,9),true,(59901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[77, 21, 127, 133, 131, 114, 96],⟨areaIndex (3,4,6),true,(106457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[76, 9, 127, 35, 142, 6, 123],⟨areaIndex (1,2,7),true,(59349/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[75, 15, 122, 0, 49, 137, 133],⟨areaIndex (0,4,7),true,(244893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[76, 16, 123, 1, 121, 22, 2],⟨areaIndex (4,6,7),true,(24763/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[75, 19, 121, 122, 124, 35, 21],⟨areaIndex (3,6,7),true,(5883/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, true⟩,[47, 98, 16, 8, 85, 83],⟨areaIndex (0,2,8),false,(733591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[68, 1, 108, 19, 24, 102, 7],⟨areaIndex (4,7,8),true,(136053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[75, 96, 18, 25, 117, 102, 23],⟨areaIndex (3,8,9),true,(182331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[75, 1, 108, 115, 117, 19],⟨areaIndex (2,5,7),true,(70519/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(70519/500000)⟩, ⟨areaIndex (3,8,9),true,(182331/1000000)⟩, ⟨areaIndex (4,7,8),true,(136053/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(733591/1000000)⟩, ⟨areaIndex (3,6,7),true,(5883/50000)⟩, ⟨areaIndex (4,6,7),true,(24763/200000)⟩,
   ⟨areaIndex (0,4,7),true,(244893/1000000)⟩, ⟨areaIndex (1,2,7),true,(59349/500000)⟩, ⟨areaIndex (3,4,6),true,(106457/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(59901/500000)⟩, ⟨areaIndex (4,6,8),true,(117339/1000000)⟩, ⟨areaIndex (1,2,5),true,(304819/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[34, 94, 31, 102, 122, 0],⟨areaIndex (2,5,8),true,(127739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[70, 96, 11, 99, 41, 27, 5],⟨areaIndex (3,7,8),true,(140291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[35, 96, 4, 100, 30, 116, 113],⟨areaIndex (2,6,8),true,(31031/250000)⟩⟩, .regular ⟨.polynomial 22,[119, 114, 8],⟨areaIndex (2,4,6),true,(61963/200000)⟩⟩,
   .regular ⟨.polynomial 23,[120, 113, 6],⟨areaIndex (2,4,8),true,(322053/1000000)⟩⟩, .regular ⟨.polynomial 24,[107, 3, 99],⟨areaIndex (3,5,7),true,(326291/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[108, 7, 98],⟨areaIndex (3,5,9),true,(368331/1000000)⟩⟩, .regular ⟨.polynomial 26,[105, 17, 102],⟨areaIndex (4,5,6),true,(303339/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[106, 10, 102],⟨areaIndex (4,5,7),true,(322053/1000000)⟩⟩, .regular ⟨.polynomial 27,[132, 9, 131, 125, 86],⟨areaIndex (2,3,7),true,(96619/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[128, 119, 126, 9, 86],⟨areaIndex (2,5,7),true,(141039/1000000)⟩⟩, .regular ⟨.polynomial 28,[133, 105, 0, 113, 45],⟨areaIndex (2,5,8),true,(6387/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(6387/50000)⟩, ⟨areaIndex (2,5,7),true,(141039/1000000)⟩, ⟨areaIndex (2,3,7),true,(96619/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(322053/1000000)⟩, ⟨areaIndex (4,5,6),true,(303339/1000000)⟩, ⟨areaIndex (3,5,9),true,(368331/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(326291/1000000)⟩, ⟨areaIndex (2,4,8),true,(322053/1000000)⟩, ⟨areaIndex (2,4,6),true,(61963/200000)⟩,
   ⟨areaIndex (2,6,8),true,(31031/250000)⟩, ⟨areaIndex (3,7,8),true,(140291/1000000)⟩, ⟨areaIndex (2,5,8),true,(127739/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[142, 1, 52, 23, 141, 130, 63],⟨areaIndex (1,4,7),true,(4083/31250)⟩⟩, .regular ⟨.polynomial 29,[136, 106, 120, 121, 131, 22, 64],⟨areaIndex (4,7,9),true,(56673/500000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 143, 4],⟨areaIndex (1,2,3),true,(308317/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 2, 131],⟨areaIndex (1,2,4),true,(171177/500000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 127, 20],⟨areaIndex (2,3,6),true,(307279/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 126, 15],⟨areaIndex (2,3,8),true,(32991/100000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (1,2,5),true,(308317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[108, 2, 158, 161, 157, 14, 124],⟨areaIndex (4,6,8),true,(7389/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[23, 17, 156, 162, 160, 143, 125],⟨areaIndex (3,4,6),true,(106799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[105, 7, 156, 27, 171, 5, 152],⟨areaIndex (1,2,7),true,(29837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[104, 12, 151, 0, 78, 166, 162],⟨areaIndex (0,4,7),true,(122469/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[105, 13, 152, 1, 150, 19, 2],⟨areaIndex (4,6,7),true,(124427/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(124427/1000000)⟩, ⟨areaIndex (0,4,7),true,(122469/500000)⟩, ⟨areaIndex (1,2,7),true,(29837/250000)⟩,
   ⟨areaIndex (3,4,6),true,(106799/1000000)⟩, ⟨areaIndex (4,6,8),true,(7389/62500)⟩, ⟨areaIndex (1,2,5),true,(308317/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(32991/100000)⟩, ⟨areaIndex (2,3,6),true,(307279/1000000)⟩, ⟨areaIndex (1,2,4),true,(171177/500000)⟩,
   ⟨areaIndex (1,2,3),true,(308317/1000000)⟩, ⟨areaIndex (4,7,9),true,(56673/500000)⟩, ⟨areaIndex (1,4,7),true,(4083/31250)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[104, 16, 150, 151, 153, 64, 18],⟨areaIndex (3,6,7),true,(2963/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, true⟩,[76, 127, 13, 7, 114, 112],⟨areaIndex (0,2,8),false,(183239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[97, 1, 137, 16, 21, 131, 6],⟨areaIndex (4,7,8),true,(137927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[104, 18, 16, 143, 146, 131, 20],⟨areaIndex (3,7,9),true,(24409/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[105, 126, 16, 23, 147, 132, 21],⟨areaIndex (3,8,9),true,(96791/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[98, 124, 9, 127, 69, 23, 4],⟨areaIndex (3,7,8),true,(142067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[63, 124, 3, 128, 26, 144, 141],⟨areaIndex (2,6,8),true,(62357/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 160, 21],⟨areaIndex (1,2,3),true,(308967/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 143, 7],⟨areaIndex (2,3,6),true,(308139/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 142, 3],⟨areaIndex (2,3,8),true,(165843/500000)⟩⟩,
   .regular ⟨.polynomial 22,[150, 145, 10],⟨areaIndex (2,4,6),true,(310427/1000000)⟩⟩, .regular ⟨.polynomial 23,[151, 144, 8],⟨areaIndex (2,4,8),true,(323927/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(323927/1000000)⟩, ⟨areaIndex (2,4,6),true,(310427/1000000)⟩, ⟨areaIndex (2,3,8),true,(165843/500000)⟩,
   ⟨areaIndex (2,3,6),true,(308139/1000000)⟩, ⟨areaIndex (1,2,3),true,(308967/1000000)⟩, ⟨areaIndex (2,6,8),true,(62357/500000)⟩,
   ⟨areaIndex (3,7,8),true,(142067/1000000)⟩, ⟨areaIndex (3,8,9),true,(96791/500000)⟩, ⟨areaIndex (3,7,9),true,(24409/200000)⟩,
   ⟨areaIndex (4,7,8),true,(137927/1000000)⟩, ⟨areaIndex (0,2,8),false,(183239/250000)⟩, ⟨areaIndex (3,6,7),true,(2963/25000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[138, 6, 130],⟨areaIndex (3,5,7),true,(328067/1000000)⟩⟩, .regular ⟨.polynomial 25,[139, 8, 129],⟨areaIndex (3,5,9),true,(189791/500000)⟩⟩,
   .regular ⟨.polynomial 26,[136, 18, 133],⟨areaIndex (4,5,6),true,(9507/31250)⟩⟩, .regular ⟨.polynomial 34,[137, 12, 133],⟨areaIndex (4,5,7),true,(323927/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[170, 29, 80, 21, 169, 158, 91],⟨areaIndex (1,4,7),true,(16381/125000)⟩⟩, .regular ⟨.polynomial 29,[164, 134, 148, 149, 159, 13, 92],⟨areaIndex (4,7,9),true,(57531/500000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 1, 158],⟨areaIndex (1,2,4),true,(85849/250000)⟩⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (1,2,5),true,(308967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[133, 11, 183, 186, 182, 8, 149],⟨areaIndex (4,6,8),true,(11843/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[19, 14, 181, 187, 185, 168, 150],⟨areaIndex (3,4,6),true,(106861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[130, 4, 181, 23, 196, 3, 177],⟨areaIndex (1,2,7),true,(59729/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[129, 37, 176, 0, 174, 12, 1],⟨areaIndex (4,6,7),true,(62261/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(62261/500000)⟩, ⟨areaIndex (1,2,7),true,(59729/500000)⟩, ⟨areaIndex (3,4,6),true,(106861/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(11843/100000)⟩, ⟨areaIndex (1,2,5),true,(308967/1000000)⟩, ⟨areaIndex (1,2,4),true,(85849/250000)⟩,
   ⟨areaIndex (4,7,9),true,(57531/500000)⟩, ⟨areaIndex (1,4,7),true,(16381/125000)⟩, ⟨areaIndex (4,5,7),true,(323927/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(9507/31250)⟩, ⟨areaIndex (3,5,9),true,(189791/500000)⟩, ⟨areaIndex (3,5,7),true,(328067/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[128, 9, 174, 175, 177, 88, 11],⟨areaIndex (3,6,7),true,(118707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, true⟩,[100, 151, 37, 15, 138, 136],⟨areaIndex (0,2,8),false,(732821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[121, 1, 161, 40, 14, 155, 5],⟨areaIndex (4,7,8),true,(3459/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[128, 11, 40, 167, 170, 155, 13],⟨areaIndex (3,7,9),true,(3851/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[129, 150, 40, 16, 171, 156, 14],⟨areaIndex (3,8,9),true,(198301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[122, 148, 8, 151, 93, 16, 4],⟨areaIndex (3,7,8),true,(142461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[87, 148, 3, 152, 19, 168, 165],⟨areaIndex (2,6,8),true,(31201/250000)⟩⟩, .regular ⟨.polynomial 35,[8, 184, 45],⟨areaIndex (1,2,3),true,(309077/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[46, 167, 7],⟨areaIndex (2,3,6),true,(154163/500000)⟩⟩, .regular ⟨.polynomial 37,[47, 166, 3],⟨areaIndex (2,3,8),true,(4151/12500)⟩⟩,
   .regular ⟨.polynomial 22,[174, 169, 10],⟨areaIndex (2,4,6),true,(155261/500000)⟩⟩, .regular ⟨.polynomial 23,[175, 168, 8],⟨areaIndex (2,4,8),true,(8109/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(8109/25000)⟩, ⟨areaIndex (2,4,6),true,(155261/500000)⟩, ⟨areaIndex (2,3,8),true,(4151/12500)⟩,
   ⟨areaIndex (2,3,6),true,(154163/500000)⟩, ⟨areaIndex (1,2,3),true,(309077/1000000)⟩, ⟨areaIndex (2,6,8),true,(31201/250000)⟩,
   ⟨areaIndex (3,7,8),true,(142461/1000000)⟩, ⟨areaIndex (3,8,9),true,(198301/1000000)⟩, ⟨areaIndex (3,7,9),true,(3851/31250)⟩,
   ⟨areaIndex (4,7,8),true,(3459/25000)⟩, ⟨areaIndex (0,2,8),false,(732821/1000000)⟩, ⟨areaIndex (3,6,7),true,(118707/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[162, 6, 154],⟨areaIndex (3,5,7),true,(328461/1000000)⟩⟩, .regular ⟨.polynomial 25,[163, 8, 153],⟨areaIndex (3,5,9),true,(384301/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[160, 17, 157],⟨areaIndex (4,5,6),true,(30443/100000)⟩⟩, .regular ⟨.polynomial 34,[161, 12, 157],⟨areaIndex (4,5,7),true,(8109/25000)⟩⟩,
   .regular ⟨.polynomial 11,[194, 53, 104, 20, 193, 182, 115],⟨areaIndex (1,4,7),true,(131121/1000000)⟩⟩, .regular ⟨.polynomial 29,[188, 158, 172, 173, 183, 13, 116],⟨areaIndex (4,7,9),true,(11597/100000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 1, 182],⟨areaIndex (1,2,4),true,(343579/1000000)⟩⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (1,2,5),true,(309077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[157, 11, 207, 210, 206, 8, 173],⟨areaIndex (4,6,8),true,(59239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[19, 14, 205, 211, 209, 192, 174],⟨areaIndex (3,4,6),true,(106871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[154, 4, 205, 47, 220, 3, 201],⟨areaIndex (1,2,7),true,(119477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[153, 61, 200, 0, 198, 12, 1],⟨areaIndex (4,6,7),true,(124537/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(124537/1000000)⟩, ⟨areaIndex (1,2,7),true,(119477/1000000)⟩, ⟨areaIndex (3,4,6),true,(106871/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(59239/500000)⟩, ⟨areaIndex (1,2,5),true,(309077/1000000)⟩, ⟨areaIndex (1,2,4),true,(343579/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(11597/100000)⟩, ⟨areaIndex (1,4,7),true,(131121/1000000)⟩, ⟨areaIndex (4,5,7),true,(8109/25000)⟩,
   ⟨areaIndex (4,5,6),true,(30443/100000)⟩, ⟨areaIndex (3,5,9),true,(384301/1000000)⟩, ⟨areaIndex (3,5,7),true,(328461/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[152, 9, 198, 199, 201, 112, 11],⟨areaIndex (3,6,7),true,(29687/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, true⟩,[124, 175, 61, 15, 162, 160],⟨areaIndex (0,2,8),false,(91599/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[145, 1, 185, 64, 14, 179, 5],⟨areaIndex (4,7,8),true,(6923/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[152, 11, 64, 191, 194, 179, 13],⟨areaIndex (3,7,9),true,(12373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[153, 174, 64, 16, 195, 180, 14],⟨areaIndex (3,8,9),true,(100089/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[146, 172, 8, 175, 117, 16, 4],⟨areaIndex (3,7,8),true,(142549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[111, 172, 3, 176, 19, 192, 189],⟨areaIndex (2,6,8),true,(62409/500000)⟩⟩, .regular ⟨.polynomial 36,[69, 190, 6],⟨areaIndex (2,3,6),true,(308367/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[196, 191, 8],⟨areaIndex (2,4,6),true,(310537/1000000)⟩⟩, .regular ⟨.polynomial 23,[197, 190, 6],⟨areaIndex (2,4,8),true,(16223/50000)⟩⟩,
   .regular ⟨.polynomial 24,[184, 4, 176],⟨areaIndex (3,5,7),true,(328549/1000000)⟩⟩, .regular ⟨.polynomial 25,[185, 6, 175],⟨areaIndex (3,5,9),true,(193089/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(193089/500000)⟩, ⟨areaIndex (3,5,7),true,(328549/1000000)⟩, ⟨areaIndex (2,4,8),true,(16223/50000)⟩,
   ⟨areaIndex (2,4,6),true,(310537/1000000)⟩, ⟨areaIndex (2,3,6),true,(308367/1000000)⟩, ⟨areaIndex (2,6,8),true,(62409/500000)⟩,
   ⟨areaIndex (3,7,8),true,(142549/1000000)⟩, ⟨areaIndex (3,8,9),true,(100089/500000)⟩, ⟨areaIndex (3,7,9),true,(12373/100000)⟩,
   ⟨areaIndex (4,7,8),true,(6923/50000)⟩, ⟨areaIndex (0,2,8),false,(91599/125000)⟩, ⟨areaIndex (3,6,7),true,(29687/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[182, 15, 179],⟨areaIndex (4,5,6),true,(152239/500000)⟩⟩, .regular ⟨.polynomial 11,[215, 74, 125, 17, 214, 203, 136],⟨areaIndex (1,4,7),true,(131133/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[209, 179, 193, 194, 204, 10, 137],⟨areaIndex (4,7,9),true,(116351/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 1, 203],⟨areaIndex (1,2,4),true,(34361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[177, 8, 227, 230, 226, 6, 193],⟨areaIndex (4,6,8),true,(118489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[15, 10, 225, 231, 229, 212, 194],⟨areaIndex (3,4,6),true,(106873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[174, 3, 225, 67, 240, 2, 221],⟨areaIndex (1,2,7),true,(2987/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[173, 81, 220, 0, 218, 10, 1],⟨areaIndex (4,6,7),true,(124539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[172, 7, 218, 219, 221, 132, 9],⟨areaIndex (3,6,7),true,(59379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[164, 0, 204, 83, 11, 198, 4],⟨areaIndex (4,7,8),true,(138483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[171, 192, 82, 12, 213, 198, 10],⟨areaIndex (3,8,9),true,(100451/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[164, 190, 6, 193, 135, 12, 2],⟨areaIndex (3,7,8),true,(142569/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(142569/1000000)⟩, ⟨areaIndex (3,8,9),true,(100451/500000)⟩, ⟨areaIndex (4,7,8),true,(138483/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(59379/500000)⟩, ⟨areaIndex (4,6,7),true,(124539/1000000)⟩, ⟨areaIndex (1,2,7),true,(2987/25000)⟩,
   ⟨areaIndex (3,4,6),true,(106873/1000000)⟩, ⟨areaIndex (4,6,8),true,(118489/1000000)⟩, ⟨areaIndex (1,2,4),true,(34361/100000)⟩,
   ⟨areaIndex (4,7,9),true,(116351/1000000)⟩, ⟨areaIndex (1,4,7),true,(131133/1000000)⟩, ⟨areaIndex (4,5,6),true,(152239/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[86, 207, 3],⟨areaIndex (2,3,6),true,(308377/1000000)⟩⟩, .regular ⟨.polynomial 22,[213, 208, 5],⟨areaIndex (2,4,6),true,(310539/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[214, 207, 4],⟨areaIndex (2,4,8),true,(324483/1000000)⟩⟩, .regular ⟨.polynomial 24,[201, 3, 193],⟨areaIndex (3,5,7),true,(328569/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[202, 5, 192],⟨areaIndex (3,5,9),true,(193451/500000)⟩⟩, .regular ⟨.polynomial 26,[199, 12, 196],⟨areaIndex (4,5,6),true,(304489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[191, 5, 241, 244, 240, 3, 207],⟨areaIndex (4,6,8),true,(29623/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[183, 1, 229, 230, 232, 143, 3],⟨areaIndex (3,6,7),true,(2969/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[175, 0, 215, 94, 5, 209, 1],⟨areaIndex (4,7,8),true,(17311/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[182, 203, 93, 6, 224, 209, 4],⟨areaIndex (3,8,9),true,(25147/125000)⟩⟩,
   .regular ⟨.polynomial 23,[222, 215, 1],⟨areaIndex (2,4,8),true,(40561/125000)⟩⟩, .regular ⟨.polynomial 25,[209, 1, 199],⟨areaIndex (3,5,9),true,(48397/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(48397/125000)⟩, ⟨areaIndex (2,4,8),true,(40561/125000)⟩, ⟨areaIndex (3,8,9),true,(25147/125000)⟩,
   ⟨areaIndex (4,7,8),true,(17311/125000)⟩, ⟨areaIndex (3,6,7),true,(2969/25000)⟩, ⟨areaIndex (4,6,8),true,(29623/250000)⟩,
   ⟨areaIndex (4,5,6),true,(304489/1000000)⟩, ⟨areaIndex (3,5,9),true,(193451/500000)⟩, ⟨areaIndex (3,5,7),true,(328569/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(324483/1000000)⟩, ⟨areaIndex (2,4,6),true,(310539/1000000)⟩, ⟨areaIndex (2,3,6),true,(308377/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[179, 4, 219, 98, 1, 213, 5],⟨areaIndex (4,7,8),true,(138489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[186, 207, 97, 2, 228, 213, 1],⟨areaIndex (3,8,9),true,(201279/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[226, 219, 1],⟨areaIndex (2,4,8),true,(324489/1000000)⟩⟩, .regular ⟨.polynomial 25,[213, 1, 203],⟨areaIndex (3,5,9),true,(387279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[189, 210, 100, 1, 231, 216, 0],⟨areaIndex (3,8,9),true,(201317/1000000)⟩⟩, .regular ⟨.polynomial 25,[215, 0, 205],⟨areaIndex (3,5,9),true,(387317/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(387317/1000000)⟩, ⟨areaIndex (3,8,9),true,(201317/1000000)⟩, ⟨areaIndex (3,5,9),true,(387279/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(324489/1000000)⟩, ⟨areaIndex (3,8,9),true,(201279/1000000)⟩, ⟨areaIndex (4,7,8),true,(138489/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(310539/1000000)⟩, ⟨areaIndex (2,4,8),true,(324489/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(387317/1000000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmpStage0
