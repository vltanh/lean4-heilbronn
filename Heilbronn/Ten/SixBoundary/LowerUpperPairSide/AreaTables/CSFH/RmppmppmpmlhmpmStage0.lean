module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((579439/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(597551/1000000)), ((14411/100000),(341761/500000)), ((125567/250000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(285871/500000)), ((38947/62500),(437703/500000)), ((186837/250000),(1)), ((119863/1000000),(110143/200000))]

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
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(20763783081/62500000000)⟩, ⟨areaIndex (3,5,9),false,(202658409/250000000)⟩, ⟨areaIndex (3,5,8),false,(690506127/2000000000)⟩,
   ⟨areaIndex (2,5,9),false,(147933349777/200000000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(297561490119/500000000000)⟩, ⟨areaIndex (2,3,5),false,(946112173/1000000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(734600042657/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (20763783081/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (202658409/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (690506127/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (147933349777/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946112173/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (734600042657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 0 2 4 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 4 0 1 3 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 3 5 8 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 5 1 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 7 8 1 2 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,2,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,5,8,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation13 : Relation := .fan (0,2,8) 6

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,4,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (3,5,7) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (3,5,9) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 3 4 6 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,6,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[61, 30, 59, 36, 4],⟨areaIndex (0,2,7),true,(167001/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 33, 40, 39, 8],⟨areaIndex (2,4,9),true,(5157/50000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 32, 38, 35, 6],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 21, 35, 27, 4],⟨areaIndex (2,5,8),true,(111627/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 51, 40, 68, 3, 53, 15],⟨areaIndex (0,4,7),true,(4849/31250)⟩⟩, .regular ⟨.polynomial 5,[69, 41, 52, 66, 67, 48, 15],⟨areaIndex (0,3,7),true,(58953/500000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 4, 24, 49, 29, 41, 11],⟨areaIndex (3,8,9),true,(11167/100000)⟩⟩, .regular ⟨.polynomial 7,[56, 4, 35, 60, 54, 45, 14],⟨areaIndex (1,4,7),true,(1858/15625)⟩⟩,
   .regular ⟨.polynomial 8,[72, 29, 56, 65, 71, 35, 22],⟨areaIndex (1,4,8),true,(50627/500000)⟩⟩, .regular ⟨.polynomial 9,[62, 26, 54, 39, 59, 28, 12],⟨areaIndex (1,7,8),true,(13403/100000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 2, 46],⟨areaIndex (1,2,4),true,(19057/62500)⟩⟩, .regular ⟨.polynomial 11,[35, 4, 29],⟨areaIndex (3,5,9),true,(29767/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(29767/100000)⟩, ⟨areaIndex (1,2,4),true,(19057/62500)⟩, ⟨areaIndex (1,7,8),true,(13403/100000)⟩,
   ⟨areaIndex (1,4,8),true,(50627/500000)⟩, ⟨areaIndex (1,4,7),true,(1858/15625)⟩, ⟨areaIndex (3,8,9),true,(11167/100000)⟩,
   ⟨areaIndex (0,3,7),true,(58953/500000)⟩, ⟨areaIndex (0,4,7),true,(4849/31250)⟩, ⟨areaIndex (2,5,8),true,(111627/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(135077/1000000)⟩, ⟨areaIndex (2,4,9),true,(5157/50000)⟩, ⟨areaIndex (0,2,7),true,(167001/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[26, 34, 69, 70, 7, 41, 38],⟨areaIndex (3,7,8),true,(118279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[26, 34, 68, 9, 79, 3, 64],⟨areaIndex (1,2,7),true,(115391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[26, 56, 62, 0, 6, 50, 42],⟨areaIndex (4,7,8),true,(119031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[25, 50, 62, 68, 65, 59, 45],⟨areaIndex (3,4,6),true,(20887/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[25, 34, 61, 7, 66, 44, 43],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 42, 14, 58, 83, 82, 81],⟨areaIndex (0,1,8),true,(10263/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[25, 5, 49, 60, 84, 83, 0],⟨areaIndex (0,1,7),true,(106733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[25, 41, 16, 55, 59, 46, 8],⟨areaIndex (3,8,9),true,(157773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[25, 5, 51, 57, 59, 17],⟨areaIndex (2,5,7),true,(69137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[26, 6, 52, 58, 9, 51, 24],⟨areaIndex (3,5,7),false,(12779/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[27, 7, 53, 59, 28, 23],⟨areaIndex (4,5,7),false,(635979/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(635979/1000000)⟩, ⟨areaIndex (3,5,7),false,(12779/20000)⟩, ⟨areaIndex (2,5,7),true,(69137/500000)⟩,
   ⟨areaIndex (3,8,9),true,(157773/1000000)⟩, ⟨areaIndex (0,1,7),true,(106733/1000000)⟩, ⟨areaIndex (0,1,8),true,(10263/100000)⟩,
   ⟨areaIndex (3,4,7),true,(50811/500000)⟩, ⟨areaIndex (3,4,6),true,(20887/200000)⟩, ⟨areaIndex (4,7,8),true,(119031/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(115391/1000000)⟩, ⟨areaIndex (3,7,8),true,(118279/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 43, 10, 48, 88, 87, 4],⟨areaIndex (0,1,8),true,(26597/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 44, 9, 46, 63, 3],⟨areaIndex (2,5,8),true,(15213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 45, 10, 47, 63, 60, 57],⟨areaIndex (2,6,8),true,(120199/1000000)⟩⟩, .regular ⟨.polynomial 13,[87, 82, 0],⟨areaIndex (0,2,8),true,(306199/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 58, 12],⟨areaIndex (2,4,8),true,(305031/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 15, 48],⟨areaIndex (3,5,7),true,(304279/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 9, 48],⟨areaIndex (3,5,9),true,(343773/1000000)⟩⟩, .regular ⟨.polynomial 0,[92, 61, 3, 67, 35],⟨areaIndex (0,2,7),true,(171669/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 62, 68, 6, 36],⟨areaIndex (2,5,7),true,(140003/1000000)⟩⟩, .regular ⟨.polynomial 17,[71, 52, 0, 54, 9],⟨areaIndex (2,5,8),true,(121957/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[98, 70, 81, 95, 14, 77, 44],⟨areaIndex (0,3,7),true,(60001/500000)⟩⟩, .regular ⟨.polynomial 18,[18, 2, 57, 73, 17, 69, 22],⟨areaIndex (4,6,7),true,(977/10000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(977/10000)⟩, ⟨areaIndex (0,3,7),true,(60001/500000)⟩, ⟨areaIndex (2,5,8),true,(121957/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(140003/1000000)⟩, ⟨areaIndex (0,2,7),true,(171669/1000000)⟩, ⟨areaIndex (3,5,9),true,(343773/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(304279/1000000)⟩, ⟨areaIndex (2,4,8),true,(305031/1000000)⟩, ⟨areaIndex (0,2,8),true,(306199/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(120199/1000000)⟩, ⟨areaIndex (2,5,8),true,(15213/125000)⟩, ⟨areaIndex (0,1,8),true,(26597/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[72, 67, 0],⟨areaIndex (2,4,6),true,(2837/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[53, 78, 2, 5, 94, 8, 64],⟨areaIndex (4,7,8),true,(123129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[53, 11, 93, 98, 96, 81, 65],⟨areaIndex (3,4,6),true,(53223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[52, 60, 95, 96, 4, 21, 9],⟨areaIndex (3,7,8),true,(25623/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[46, 0, 70, 81, 105, 104, 15],⟨areaIndex (0,1,7),true,(2683/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[46, 62, 7, 12, 80, 67, 10],⟨areaIndex (3,8,9),true,(22471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[46, 4, 72, 78, 80, 8],⟨areaIndex (2,5,7),true,(140047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[20, 62, 3, 67, 107, 106, 2],⟨areaIndex (0,1,8),true,(106473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[20, 63, 6, 65, 82, 1],⟨areaIndex (2,5,8),true,(121963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[21, 64, 7, 66, 8, 79, 76],⟨areaIndex (2,6,8),true,(60443/500000)⟩⟩,
   .regular ⟨.polynomial 13,[106, 101, 0],⟨areaIndex (0,2,8),true,(153443/500000)⟩⟩, .regular ⟨.polynomial 14,[83, 77, 9],⟨areaIndex (2,4,8),true,(309129/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(309129/1000000)⟩, ⟨areaIndex (0,2,8),true,(153443/500000)⟩, ⟨areaIndex (2,6,8),true,(60443/500000)⟩,
   ⟨areaIndex (2,5,8),true,(121963/1000000)⟩, ⟨areaIndex (0,1,8),true,(106473/1000000)⟩, ⟨areaIndex (2,5,7),true,(140047/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(22471/125000)⟩, ⟨areaIndex (0,1,7),true,(2683/25000)⟩, ⟨areaIndex (3,7,8),true,(25623/200000)⟩,
   ⟨areaIndex (3,4,6),true,(53223/500000)⟩, ⟨areaIndex (4,7,8),true,(123129/1000000)⟩, ⟨areaIndex (2,4,6),true,(2837/10000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[72, 8, 67],⟨areaIndex (3,5,7),true,(62823/200000)⟩⟩, .regular ⟨.polynomial 16,[73, 7, 67],⟨areaIndex (3,5,9),true,(45721/125000)⟩⟩,
   .regular ⟨.polynomial 0,[111, 80, 3, 86, 54],⟨areaIndex (0,2,7),true,(171787/1000000)⟩⟩, .regular ⟨.polynomial 2,[89, 81, 87, 6, 55],⟨areaIndex (2,5,7),true,(8753/62500)⟩⟩,
   .regular ⟨.polynomial 5,[116, 88, 99, 113, 11, 95, 62],⟨areaIndex (0,3,7),true,(30023/250000)⟩⟩, .regular ⟨.polynomial 18,[14, 1, 75, 91, 35, 87, 40],⟨areaIndex (4,6,7),true,(19603/200000)⟩⟩,
   .regular ⟨.polynomial 19,[90, 85, 0],⟨areaIndex (2,4,6),true,(56803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[71, 96, 2, 4, 112, 7, 82],⟨areaIndex (4,7,8),true,(61867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[69, 77, 112, 113, 3, 38, 7],⟨areaIndex (3,7,8),true,(25861/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[63, 0, 87, 98, 122, 121, 13],⟨areaIndex (0,1,7),true,(107333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[63, 79, 13, 10, 97, 84, 8],⟨areaIndex (3,8,9),true,(188647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[35, 78, 3, 80, 4, 93, 90],⟨areaIndex (2,6,8),true,(30233/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(30233/250000)⟩, ⟨areaIndex (3,8,9),true,(188647/1000000)⟩, ⟨areaIndex (0,1,7),true,(107333/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25861/200000)⟩, ⟨areaIndex (4,7,8),true,(61867/500000)⟩, ⟨areaIndex (2,4,6),true,(56803/200000)⟩,
   ⟨areaIndex (4,6,7),true,(19603/200000)⟩, ⟨areaIndex (0,3,7),true,(30023/250000)⟩, ⟨areaIndex (2,5,7),true,(8753/62500)⟩,
   ⟨areaIndex (0,2,7),true,(171787/1000000)⟩, ⟨areaIndex (3,5,9),true,(45721/125000)⟩, ⟨areaIndex (3,5,7),true,(62823/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[120, 115, 0],⟨areaIndex (0,2,8),true,(76733/250000)⟩⟩, .regular ⟨.polynomial 14,[97, 91, 5],⟨areaIndex (2,4,8),true,(154867/500000)⟩⟩,
   .regular ⟨.polynomial 16,[86, 3, 80],⟨areaIndex (3,5,9),true,(374647/1000000)⟩⟩, .regular ⟨.polynomial 0,[124, 93, 2, 99, 67],⟨areaIndex (0,2,7),true,(34359/200000)⟩⟩,
   .regular ⟨.polynomial 5,[128, 100, 111, 125, 6, 107, 74],⟨areaIndex (0,3,7),true,(60047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[81, 106, 0, 1, 122, 3, 92],⟨areaIndex (4,7,8),true,(123821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[71, 87, 21, 4, 105, 92, 3],⟨areaIndex (3,8,9),true,(95977/500000)⟩⟩, .regular ⟨.polynomial 14,[103, 97, 1],⟨areaIndex (2,4,8),true,(309821/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[92, 1, 86],⟨areaIndex (3,5,9),true,(188977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[85, 110, 4, 5, 126, 1, 96],⟨areaIndex (4,7,8),true,(123833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[75, 91, 25, 2, 109, 96, 1],⟨areaIndex (3,8,9),true,(24143/125000)⟩⟩, .regular ⟨.polynomial 14,[107, 101, 1],⟨areaIndex (2,4,8),true,(309833/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(309833/1000000)⟩, ⟨areaIndex (3,8,9),true,(24143/125000)⟩, ⟨areaIndex (4,7,8),true,(123833/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(188977/500000)⟩, ⟨areaIndex (2,4,8),true,(309821/1000000)⟩, ⟨areaIndex (3,8,9),true,(95977/500000)⟩,
   ⟨areaIndex (4,7,8),true,(123821/1000000)⟩, ⟨areaIndex (0,3,7),true,(60047/500000)⟩, ⟨areaIndex (0,2,7),true,(34359/200000)⟩,
   ⟨areaIndex (3,5,9),true,(374647/1000000)⟩, ⟨areaIndex (2,4,8),true,(154867/500000)⟩, ⟨areaIndex (0,2,8),true,(76733/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[96, 1, 90],⟨areaIndex (3,5,9),true,(47393/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[89, 114, 8, 9, 130, 1, 100],⟨areaIndex (4,7,8),true,(24767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[79, 95, 29, 2, 113, 100, 1],⟨areaIndex (3,8,9),true,(96783/500000)⟩⟩, .regular ⟨.polynomial 14,[111, 105, 1],⟨areaIndex (2,4,8),true,(61967/200000)⟩⟩,
   .regular ⟨.polynomial 16,[100, 1, 94],⟨areaIndex (3,5,9),true,(189783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[82, 98, 32, 1, 116, 103, 0],⟨areaIndex (3,8,9),true,(38743/200000)⟩⟩,
   .regular ⟨.polynomial 16,[102, 0, 96],⟨areaIndex (3,5,9),true,(75943/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[84, 100, 34, 3, 118, 105, 0],⟨areaIndex (3,8,9),true,(193767/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[104, 0, 98],⟨areaIndex (3,5,9),true,(379767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[86, 102, 36, 5, 120, 107, 0],⟨areaIndex (3,8,9),true,(38757/200000)⟩⟩,
   .regular ⟨.polynomial 16,[106, 0, 100],⟨areaIndex (3,5,9),true,(75957/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(75957/200000)⟩, ⟨areaIndex (3,8,9),true,(38757/200000)⟩, ⟨areaIndex (3,5,9),true,(379767/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(193767/1000000)⟩, ⟨areaIndex (3,5,9),true,(75943/200000)⟩, ⟨areaIndex (3,8,9),true,(38743/200000)⟩,
   ⟨areaIndex (3,5,9),true,(189783/500000)⟩, ⟨areaIndex (2,4,8),true,(61967/200000)⟩, ⟨areaIndex (3,8,9),true,(96783/500000)⟩,
   ⟨areaIndex (4,7,8),true,(24767/200000)⟩, ⟨areaIndex (3,5,9),true,(47393/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(75957/200000)⟩]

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
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmStage0
