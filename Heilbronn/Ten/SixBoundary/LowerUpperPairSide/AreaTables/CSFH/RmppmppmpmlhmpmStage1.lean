module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((308913/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((308913/500000),(881577/1000000)), ((88899/125000),(1)), ((2529/20000),(597551/1000000)), ((14411/100000),(341761/500000)), ((63049/125000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(285871/500000)), ((38947/62500),(437703/500000)), ((770867/1000000),(1)), ((119863/1000000),(137133/250000))]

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
  [⟨areaIndex (4,5,8),false,(20763783081/62500000000)⟩, ⟨areaIndex (3,5,9),false,(808446369/1000000000)⟩, ⟨areaIndex (3,5,8),false,(690506127/2000000000)⟩,
   ⟨areaIndex (2,5,9),false,(90133916429/125000000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(471271091/500000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(734600042657/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(9023921541/80000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(559109742207/2000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(167080558053/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (808446369/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (90133916429/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (471271091/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (9023921541/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (559109742207/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (167080558053/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
  [.regular ⟨.polynomial 0,[60, 29, 58, 35, 4],⟨areaIndex (0,2,7),true,(20887/125000)⟩⟩, .regular ⟨.polynomial 1,[43, 32, 39, 38, 7],⟨areaIndex (2,4,9),true,(10353/100000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 31, 37, 34, 6],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 20, 34, 26, 4],⟨areaIndex (2,5,8),true,(111929/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 50, 39, 68, 3, 52, 14],⟨areaIndex (0,4,7),true,(15519/100000)⟩⟩, .regular ⟨.polynomial 5,[69, 40, 51, 65, 66, 47, 14],⟨areaIndex (0,3,7),true,(58953/500000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 4, 23, 48, 28, 40, 11],⟨areaIndex (3,8,9),true,(111711/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 4, 34, 59, 53, 44, 13],⟨areaIndex (1,4,7),true,(59681/500000)⟩⟩,
   .regular ⟨.polynomial 8,[72, 28, 55, 64, 70, 34, 21],⟨areaIndex (1,4,8),true,(50627/500000)⟩⟩, .regular ⟨.polynomial 9,[61, 25, 53, 38, 58, 27, 12],⟨areaIndex (1,7,8),true,(137487/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 2, 45],⟨areaIndex (1,2,4),true,(152681/500000)⟩⟩, .regular ⟨.polynomial 11,[34, 4, 28],⟨areaIndex (3,5,9),true,(297711/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(297711/1000000)⟩, ⟨areaIndex (1,2,4),true,(152681/500000)⟩, ⟨areaIndex (1,7,8),true,(137487/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(50627/500000)⟩, ⟨areaIndex (1,4,7),true,(59681/500000)⟩, ⟨areaIndex (3,8,9),true,(111711/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(58953/500000)⟩, ⟨areaIndex (0,4,7),true,(15519/100000)⟩, ⟨areaIndex (2,5,8),true,(111929/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(135077/1000000)⟩, ⟨areaIndex (2,4,9),true,(10353/100000)⟩, ⟨areaIndex (0,2,7),true,(20887/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[25, 33, 68, 69, 7, 40, 37],⟨areaIndex (3,7,8),true,(118279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[25, 33, 67, 9, 79, 3, 63],⟨areaIndex (1,2,7),true,(115439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[25, 55, 61, 0, 6, 49, 41],⟨areaIndex (4,7,8),true,(119031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[24, 49, 61, 67, 64, 58, 44],⟨areaIndex (3,4,6),true,(20887/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[24, 33, 60, 7, 65, 43, 42],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 41, 14, 57, 83, 82, 80],⟨areaIndex (0,1,8),true,(1604/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[24, 39, 15, 53, 57, 44, 7],⟨areaIndex (3,8,9),true,(78893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[24, 4, 49, 55, 85, 83, 1],⟨areaIndex (0,1,7),true,(26843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[25, 5, 50, 56, 58, 17],⟨areaIndex (2,5,7),true,(5533/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[26, 6, 51, 57, 9, 50, 24],⟨areaIndex (3,5,7),false,(12779/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[27, 7, 52, 58, 28, 23],⟨areaIndex (4,5,7),false,(635979/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(635979/1000000)⟩, ⟨areaIndex (3,5,7),false,(12779/20000)⟩, ⟨areaIndex (2,5,7),true,(5533/40000)⟩,
   ⟨areaIndex (0,1,7),true,(26843/250000)⟩, ⟨areaIndex (3,8,9),true,(78893/500000)⟩, ⟨areaIndex (0,1,8),true,(1604/15625)⟩,
   ⟨areaIndex (3,4,7),true,(50811/500000)⟩, ⟨areaIndex (3,4,6),true,(20887/200000)⟩, ⟨areaIndex (4,7,8),true,(119031/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(115439/1000000)⟩, ⟨areaIndex (3,7,8),true,(118279/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 42, 10, 47, 88, 86, 3],⟨areaIndex (0,1,8),true,(106481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 43, 9, 45, 62, 3],⟨areaIndex (2,5,8),true,(121711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[2, 44, 10, 46, 62, 59, 56],⟨areaIndex (2,6,8),true,(120199/1000000)⟩⟩, .regular ⟨.polynomial 13,[86, 81, 0],⟨areaIndex (0,2,8),true,(306199/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 57, 12],⟨areaIndex (2,4,8),true,(305031/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 15, 47],⟨areaIndex (3,5,7),true,(304279/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 10, 47],⟨areaIndex (3,5,9),true,(171893/500000)⟩⟩, .regular ⟨.polynomial 0,[91, 60, 3, 66, 35],⟨areaIndex (0,2,7),true,(171669/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[69, 61, 67, 6, 36],⟨areaIndex (2,5,7),true,(35001/250000)⟩⟩, .regular ⟨.polynomial 17,[70, 51, 0, 53, 9],⟨areaIndex (2,5,8),true,(121957/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[98, 69, 80, 94, 13, 76, 43],⟨areaIndex (0,3,7),true,(1201/10000)⟩⟩, .regular ⟨.polynomial 18,[18, 2, 56, 72, 17, 68, 22],⟨areaIndex (4,6,7),true,(977/10000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(977/10000)⟩, ⟨areaIndex (0,3,7),true,(1201/10000)⟩, ⟨areaIndex (2,5,8),true,(121957/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(35001/250000)⟩, ⟨areaIndex (0,2,7),true,(171669/1000000)⟩, ⟨areaIndex (3,5,9),true,(171893/500000)⟩,
   ⟨areaIndex (3,5,7),true,(304279/1000000)⟩, ⟨areaIndex (2,4,8),true,(305031/1000000)⟩, ⟨areaIndex (0,2,8),true,(306199/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(120199/1000000)⟩, ⟨areaIndex (2,5,8),true,(121711/1000000)⟩, ⟨areaIndex (0,1,8),true,(106481/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[71, 66, 0],⟨areaIndex (2,4,6),true,(2837/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[52, 77, 2, 5, 93, 8, 63],⟨areaIndex (4,7,8),true,(61577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[52, 11, 92, 97, 95, 80, 64],⟨areaIndex (3,4,6),true,(53223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[51, 59, 94, 95, 4, 21, 9],⟨areaIndex (3,7,8),true,(128127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[45, 60, 6, 11, 78, 65, 9],⟨areaIndex (3,8,9),true,(179773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[45, 3, 70, 76, 106, 104, 16],⟨areaIndex (0,1,7),true,(27007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[46, 4, 71, 77, 79, 8],⟨areaIndex (2,5,7),true,(140047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[20, 61, 3, 66, 107, 105, 1],⟨areaIndex (0,1,8),true,(6661/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[20, 62, 6, 64, 81, 1],⟨areaIndex (2,5,8),true,(121963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[21, 63, 7, 65, 8, 78, 75],⟨areaIndex (2,6,8),true,(60443/500000)⟩⟩,
   .regular ⟨.polynomial 13,[105, 100, 0],⟨areaIndex (0,2,8),true,(153443/500000)⟩⟩, .regular ⟨.polynomial 14,[82, 76, 9],⟨areaIndex (2,4,8),true,(154577/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(154577/500000)⟩, ⟨areaIndex (0,2,8),true,(153443/500000)⟩, ⟨areaIndex (2,6,8),true,(60443/500000)⟩,
   ⟨areaIndex (2,5,8),true,(121963/1000000)⟩, ⟨areaIndex (0,1,8),true,(6661/62500)⟩, ⟨areaIndex (2,5,7),true,(140047/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(27007/250000)⟩, ⟨areaIndex (3,8,9),true,(179773/1000000)⟩, ⟨areaIndex (3,7,8),true,(128127/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(53223/500000)⟩, ⟨areaIndex (4,7,8),true,(61577/500000)⟩, ⟨areaIndex (2,4,6),true,(2837/10000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[71, 8, 66],⟨areaIndex (3,5,7),true,(314127/1000000)⟩⟩, .regular ⟨.polynomial 16,[72, 8, 66],⟨areaIndex (3,5,9),true,(365773/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[110, 79, 3, 85, 54],⟨areaIndex (0,2,7),true,(171787/1000000)⟩⟩, .regular ⟨.polynomial 2,[88, 80, 86, 6, 55],⟨areaIndex (2,5,7),true,(8753/62500)⟩⟩,
   .regular ⟨.polynomial 5,[116, 87, 98, 112, 10, 94, 61],⟨areaIndex (0,3,7),true,(601/5000)⟩⟩, .regular ⟨.polynomial 18,[14, 1, 74, 90, 35, 86, 40],⟨areaIndex (4,6,7),true,(19603/200000)⟩⟩,
   .regular ⟨.polynomial 19,[89, 84, 0],⟨areaIndex (2,4,6),true,(56803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[70, 95, 2, 4, 111, 7, 81],⟨areaIndex (4,7,8),true,(61883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[68, 76, 111, 112, 3, 38, 7],⟨areaIndex (3,7,8),true,(129319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[62, 77, 12, 9, 95, 82, 7],⟨areaIndex (3,8,9),true,(11791/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[62, 2, 87, 93, 123, 121, 14],⟨areaIndex (0,1,7),true,(27011/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[36, 77, 2, 82, 123, 121, 0],⟨areaIndex (0,1,8),true,(106579/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(106579/1000000)⟩, ⟨areaIndex (0,1,7),true,(27011/250000)⟩, ⟨areaIndex (3,8,9),true,(11791/62500)⟩,
   ⟨areaIndex (3,7,8),true,(129319/1000000)⟩, ⟨areaIndex (4,7,8),true,(61883/500000)⟩, ⟨areaIndex (2,4,6),true,(56803/200000)⟩,
   ⟨areaIndex (4,6,7),true,(19603/200000)⟩, ⟨areaIndex (0,3,7),true,(601/5000)⟩, ⟨areaIndex (2,5,7),true,(8753/62500)⟩,
   ⟨areaIndex (0,2,7),true,(171787/1000000)⟩, ⟨areaIndex (3,5,9),true,(365773/1000000)⟩, ⟨areaIndex (3,5,7),true,(314127/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[36, 78, 4, 80, 5, 93, 90],⟨areaIndex (2,6,8),true,(30233/250000)⟩⟩, .regular ⟨.polynomial 13,[120, 115, 0],⟨areaIndex (0,2,8),true,(76733/250000)⟩⟩,
   .regular ⟨.polynomial 14,[97, 91, 6],⟨areaIndex (2,4,8),true,(154883/500000)⟩⟩, .regular ⟨.polynomial 16,[86, 5, 80],⟨areaIndex (3,5,9),true,(5854/15625)⟩⟩,
   .regular ⟨.polynomial 0,[124, 93, 2, 99, 68],⟨areaIndex (0,2,7),true,(34359/200000)⟩⟩, .regular ⟨.polynomial 5,[129, 100, 111, 125, 6, 107, 74],⟨areaIndex (0,3,7),true,(60101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[81, 106, 0, 1, 122, 3, 92],⟨areaIndex (4,7,8),true,(123853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[72, 87, 22, 4, 105, 92, 3],⟨areaIndex (3,8,9),true,(191967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[72, 1, 97, 103, 133, 131, 8],⟨areaIndex (0,1,7),true,(21609/200000)⟩⟩, .regular ⟨.polynomial 14,[104, 98, 2],⟨areaIndex (2,4,8),true,(309853/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[93, 2, 87],⟨areaIndex (3,5,9),true,(377967/1000000)⟩⟩, .regular ⟨.polynomial 5,[135, 106, 117, 131, 2, 113, 80],⟨areaIndex (0,3,7),true,(120203/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(120203/1000000)⟩, ⟨areaIndex (3,5,9),true,(377967/1000000)⟩, ⟨areaIndex (2,4,8),true,(309853/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(21609/200000)⟩, ⟨areaIndex (3,8,9),true,(191967/1000000)⟩, ⟨areaIndex (4,7,8),true,(123853/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(60101/500000)⟩, ⟨areaIndex (0,2,7),true,(34359/200000)⟩, ⟨areaIndex (3,5,9),true,(5854/15625)⟩,
   ⟨areaIndex (2,4,8),true,(154883/500000)⟩, ⟨areaIndex (0,2,8),true,(76733/250000)⟩, ⟨areaIndex (2,6,8),true,(30233/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[87, 112, 0, 7, 128, 2, 98],⟨areaIndex (4,7,8),true,(61933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[78, 93, 28, 3, 111, 98, 2],⟨areaIndex (3,8,9),true,(193159/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[109, 103, 1],⟨areaIndex (2,4,8),true,(154933/500000)⟩⟩, .regular ⟨.polynomial 16,[98, 1, 92],⟨areaIndex (3,5,9),true,(379159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[91, 116, 4, 11, 132, 1, 102],⟨areaIndex (4,7,8),true,(30967/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[82, 97, 32, 2, 115, 102, 1],⟨areaIndex (3,8,9),true,(96791/500000)⟩⟩,
   .regular ⟨.polynomial 14,[113, 107, 1],⟨areaIndex (2,4,8),true,(77467/250000)⟩⟩, .regular ⟨.polynomial 16,[102, 1, 96],⟨areaIndex (3,5,9),true,(189791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[85, 100, 35, 1, 118, 105, 0],⟨areaIndex (3,8,9),true,(193731/1000000)⟩⟩, .regular ⟨.polynomial 16,[104, 0, 98],⟨areaIndex (3,5,9),true,(379731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[87, 102, 37, 3, 120, 107, 0],⟨areaIndex (3,8,9),true,(193783/1000000)⟩⟩, .regular ⟨.polynomial 16,[106, 0, 100],⟨areaIndex (3,5,9),true,(379783/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(379783/1000000)⟩, ⟨areaIndex (3,8,9),true,(193783/1000000)⟩, ⟨areaIndex (3,5,9),true,(379731/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(193731/1000000)⟩, ⟨areaIndex (3,5,9),true,(189791/500000)⟩, ⟨areaIndex (2,4,8),true,(77467/250000)⟩,
   ⟨areaIndex (3,8,9),true,(96791/500000)⟩, ⟨areaIndex (4,7,8),true,(30967/250000)⟩, ⟨areaIndex (3,5,9),true,(379159/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(154933/500000)⟩, ⟨areaIndex (3,8,9),true,(193159/1000000)⟩, ⟨areaIndex (4,7,8),true,(61933/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[89, 104, 39, 5, 122, 109, 0],⟨areaIndex (3,8,9),true,(96901/500000)⟩⟩, .regular ⟨.polynomial 16,[108, 0, 102],⟨areaIndex (3,5,9),true,(189901/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(189901/500000)⟩, ⟨areaIndex (3,8,9),true,(96901/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(77467/250000)⟩, ⟨areaIndex (3,5,9),true,(189901/500000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmStage1
