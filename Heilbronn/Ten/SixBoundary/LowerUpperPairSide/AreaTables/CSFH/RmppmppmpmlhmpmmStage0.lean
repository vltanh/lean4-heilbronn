module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((308913/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((308913/500000),(881577/1000000)), ((88899/125000),(1)), ((2529/20000),(597551/1000000)), ((14411/100000),(341761/500000)), ((63049/125000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(571709/1000000)), ((38947/62500),(437703/500000)), ((770867/1000000),(1)), ((119863/1000000),(137127/250000))]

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
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(20763783081/62500000000)⟩, ⟨areaIndex (3,5,9),false,(808446369/1000000000)⟩, ⟨areaIndex (3,5,8),false,(690506127/2000000000)⟩,
   ⟨areaIndex (2,5,9),false,(90132062951/125000000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(297561490119/500000000000)⟩, ⟨areaIndex (2,3,5),false,(471271091/500000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(47613977653/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,8),false,(367298043589/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(9023921541/80000000000)⟩, ⟨areaIndex (0,5,7),true,(837353769/5000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(559109742207/2000000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(167080558053/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (90132062951/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47613977653/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (367298043589/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (837353769/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (559109742207/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (167080558053/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 1 3 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 1 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 1 2 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,2,8) 6

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (3,5,7) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,5,9) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 5 3 4 6 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 9 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,6,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,6) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (4,5,6) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 72, 69],⟨areaIndex (2,3,6),false,(658493/1000000)⟩⟩, .regular ⟨.polynomial 1,[68, 65, 24],⟨areaIndex (0,5,9),true,(35347/100000)⟩⟩,
   .regular ⟨.polynomial 2,[75, 41, 73, 47, 6],⟨areaIndex (0,2,7),true,(20887/125000)⟩⟩, .regular ⟨.polynomial 3,[55, 44, 51, 50, 10],⟨areaIndex (2,4,9),true,(10353/100000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 43, 49, 46, 8],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 27, 46, 37, 6],⟨areaIndex (2,5,8),true,(111929/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[79, 63, 51, 84, 3, 65, 20],⟨areaIndex (0,4,7),true,(169629/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 85, 71, 65, 5, 64, 18],⟨areaIndex (0,5,7),true,(43811/250000)⟩⟩,
   .regular ⟨.polynomial 8,[86, 53, 65, 81, 83, 60, 21],⟨areaIndex (0,3,7),true,(130821/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 5, 31, 61, 40, 53, 14],⟨areaIndex (3,8,9),true,(111711/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 5, 46, 73, 67, 57, 17],⟨areaIndex (1,4,7),true,(59681/500000)⟩⟩, .regular ⟨.polynomial 11,[74, 32, 66, 50, 71, 35, 14],⟨areaIndex (1,7,8),true,(137489/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(137489/1000000)⟩, ⟨areaIndex (1,4,7),true,(59681/500000)⟩, ⟨areaIndex (3,8,9),true,(111711/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(130821/1000000)⟩, ⟨areaIndex (0,5,7),true,(43811/250000)⟩, ⟨areaIndex (0,4,7),true,(169629/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(111929/1000000)⟩, ⟨areaIndex (2,5,7),true,(135077/1000000)⟩, ⟨areaIndex (2,4,9),true,(10353/100000)⟩,
   ⟨areaIndex (0,2,7),true,(20887/125000)⟩, ⟨areaIndex (0,5,9),true,(35347/100000)⟩, ⟨areaIndex (2,3,6),false,(658493/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 76, 41],⟨areaIndex (0,3,9),true,(316821/1000000)⟩⟩, .regular ⟨.polynomial 13,[74, 2, 58],⟨areaIndex (1,2,4),true,(152681/500000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 59, 9],⟨areaIndex (4,5,7),false,(1307/2000)⟩⟩, .regular ⟨.polynomial 15,[47, 5, 37],⟨areaIndex (3,5,9),true,(297711/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[64],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[38, 68, 87, 90, 86, 62, 53],⟨areaIndex (4,6,8),true,(113483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[38, 64, 12, 16, 93, 71],⟨areaIndex (2,3,7),true,(47829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[39, 65, 13, 17, 7, 68, 54],⟨areaIndex (3,7,9),true,(116611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[38, 49, 87, 89, 12, 57, 54],⟨areaIndex (3,7,8),true,(119827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[38, 49, 86, 15, 101, 8, 82],⟨areaIndex (1,2,7),true,(115439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[38, 46, 87, 15, 99, 32],⟨areaIndex (1,5,7),false,(741207/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(741207/1000000)⟩, ⟨areaIndex (1,2,7),true,(115439/1000000)⟩, ⟨areaIndex (3,7,8),true,(119827/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(116611/1000000)⟩, ⟨areaIndex (2,3,7),true,(47829/500000)⟩, ⟨areaIndex (4,6,8),true,(113483/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(297711/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(1307/2000)⟩, ⟨areaIndex (1,2,4),true,(152681/500000)⟩, ⟨areaIndex (0,3,9),true,(316821/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[38, 4, 81, 1, 101, 97, 94],⟨areaIndex (0,4,7),true,(229263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[37, 68, 81, 87, 84, 77, 62],⟨areaIndex (3,4,6),true,(20887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, true⟩,[2, 52, 80, 82, 36, 11],⟨areaIndex (4,5,6),false,(185587/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[35, 48, 80, 15, 86, 62, 61],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 60, 22, 77, 107, 106, 104],⟨areaIndex (0,1,8),true,(115953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[28, 59, 69, 9, 73, 64, 10],⟨areaIndex (4,7,8),true,(30561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 8, 69, 10, 109, 108, 1],⟨areaIndex (0,1,7),true,(25151/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[36, 59, 25, 75, 79, 65, 15],⟨areaIndex (3,8,9),true,(78893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[36, 2, 71, 77, 79, 26],⟨areaIndex (2,5,7),true,(5533/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[37, 3, 72, 78, 16, 70, 35],⟨areaIndex (3,5,7),false,(12779/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[38, 4, 73, 79, 39, 34],⟨areaIndex (4,5,7),false,(635979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 59, 13, 67, 113, 111, 4],⟨areaIndex (0,1,8),true,(3121/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(3121/25000)⟩, ⟨areaIndex (4,5,7),false,(635979/1000000)⟩, ⟨areaIndex (3,5,7),false,(12779/20000)⟩,
   ⟨areaIndex (2,5,7),true,(5533/40000)⟩, ⟨areaIndex (3,8,9),true,(78893/500000)⟩, ⟨areaIndex (0,1,7),true,(25151/200000)⟩,
   ⟨areaIndex (4,7,8),true,(30561/250000)⟩, ⟨areaIndex (0,1,8),true,(115953/1000000)⟩, ⟨areaIndex (3,4,7),true,(50811/500000)⟩,
   ⟨areaIndex (4,5,6),false,(185587/250000)⟩, ⟨areaIndex (3,4,6),true,(20887/200000)⟩, ⟨areaIndex (0,4,7),true,(229263/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[9, 61, 17, 64, 8, 69, 66],⟨areaIndex (3,7,8),true,(61257/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[2, 61, 7, 65, 84, 4],⟨areaIndex (2,5,8),true,(121711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[3, 62, 8, 66, 84, 81, 78],⟨areaIndex (2,6,8),true,(120199/1000000)⟩⟩, .regular ⟨.polynomial 18,[111, 104, 0],⟨areaIndex (0,2,8),true,(306199/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[85, 79, 10],⟨areaIndex (2,4,8),true,(77061/250000)⟩⟩, .regular ⟨.polynomial 20,[73, 4, 65],⟨areaIndex (3,5,7),true,(154257/500000)⟩⟩,
   .regular ⟨.polynomial 21,[74, 10, 64],⟨areaIndex (3,5,9),true,(171893/500000)⟩⟩, .regular ⟨.polynomial 2,[116, 82, 3, 88, 47],⟨areaIndex (0,2,7),true,(171669/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[91, 83, 89, 6, 48],⟨areaIndex (2,5,7),true,(35001/250000)⟩⟩, .regular ⟨.polynomial 22,[92, 69, 0, 73, 10],⟨areaIndex (2,5,8),true,(121957/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[124, 91, 103, 119, 15, 98, 59],⟨areaIndex (0,3,7),true,(135821/1000000)⟩⟩, .regular ⟨.polynomial 10,[106, 2, 19, 110, 104, 94, 30],⟨areaIndex (1,4,7),true,(127577/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(127577/1000000)⟩, ⟨areaIndex (0,3,7),true,(135821/1000000)⟩, ⟨areaIndex (2,5,8),true,(121957/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(35001/250000)⟩, ⟨areaIndex (0,2,7),true,(171669/1000000)⟩, ⟨areaIndex (3,5,9),true,(171893/500000)⟩,
   ⟨areaIndex (3,5,7),true,(154257/500000)⟩, ⟨areaIndex (2,4,8),true,(77061/250000)⟩, ⟨areaIndex (0,2,8),true,(306199/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(120199/1000000)⟩, ⟨areaIndex (2,5,8),true,(121711/1000000)⟩, ⟨areaIndex (3,7,8),true,(61257/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 23,[22, 3, 78, 95, 20, 91, 31],⟨areaIndex (4,6,7),true,(977/10000)⟩⟩, .regular ⟨.polynomial 24,[101, 72, 86, 87, 96, 28, 32],⟨areaIndex (4,7,9),true,(13863/125000)⟩⟩,
   .regular ⟨.polynomial 13,[27, 2, 95],⟨areaIndex (1,2,4),true,(21001/62500)⟩⟩, .regular ⟨.polynomial 25,[96, 91, 2],⟨areaIndex (2,4,6),true,(2837/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[72, 32, 5, 8, 120, 11, 87],⟨areaIndex (4,7,8),true,(63809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[72, 98, 28, 9, 127, 105],⟨areaIndex (2,3,7),true,(6017/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[72, 15, 119, 126, 124, 106, 89],⟨areaIndex (3,4,6),true,(53223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[72, 83, 121, 123, 8, 27, 13],⟨areaIndex (3,7,8),true,(130519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[72, 6, 120, 31, 135, 5, 116],⟨areaIndex (1,2,7),true,(59339/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[71, 3, 114, 0, 134, 130, 127],⟨areaIndex (0,4,7),true,(114637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[64, 2, 97, 4, 137, 136, 22],⟨areaIndex (0,1,7),true,(7951/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[64, 87, 13, 18, 107, 93, 16],⟨areaIndex (3,8,9),true,(180687/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(180687/1000000)⟩, ⟨areaIndex (0,1,7),true,(7951/62500)⟩, ⟨areaIndex (0,4,7),true,(114637/500000)⟩,
   ⟨areaIndex (1,2,7),true,(59339/500000)⟩, ⟨areaIndex (3,7,8),true,(130519/1000000)⟩, ⟨areaIndex (3,4,6),true,(53223/500000)⟩,
   ⟨areaIndex (2,3,7),true,(6017/62500)⟩, ⟨areaIndex (4,7,8),true,(63809/500000)⟩, ⟨areaIndex (2,4,6),true,(2837/10000)⟩,
   ⟨areaIndex (1,2,4),true,(21001/62500)⟩, ⟨areaIndex (4,7,9),true,(13863/125000)⟩, ⟨areaIndex (4,6,7),true,(977/10000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[64, 7, 99, 105, 107, 14],⟨areaIndex (2,5,7),true,(140047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[27, 85, 5, 93, 139, 137, 2],⟨areaIndex (0,1,8),true,(31263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[27, 86, 9, 90, 109, 1],⟨areaIndex (2,5,8),true,(121963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[28, 87, 10, 91, 11, 106, 103],⟨areaIndex (2,6,8),true,(60443/500000)⟩⟩,
   .regular ⟨.polynomial 18,[136, 129, 0],⟨areaIndex (0,2,8),true,(153443/500000)⟩⟩, .regular ⟨.polynomial 19,[110, 104, 12],⟨areaIndex (2,4,8),true,(156809/500000)⟩⟩,
   .regular ⟨.polynomial 20,[98, 10, 90],⟨areaIndex (3,5,7),true,(316519/1000000)⟩⟩, .regular ⟨.polynomial 21,[99, 7, 89],⟨areaIndex (3,5,9),true,(366687/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[141, 107, 3, 113, 72],⟨areaIndex (0,2,7),true,(171787/1000000)⟩⟩, .regular ⟨.polynomial 4,[116, 108, 114, 6, 73],⟨areaIndex (2,5,7),true,(8753/62500)⟩⟩,
   .regular ⟨.polynomial 8,[148, 115, 127, 143, 11, 122, 83],⟨areaIndex (0,3,7),true,(34011/250000)⟩⟩, .regular ⟨.polynomial 23,[16, 1, 101, 118, 43, 114, 54],⟨areaIndex (4,6,7),true,(19603/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(19603/200000)⟩, ⟨areaIndex (0,3,7),true,(34011/250000)⟩, ⟨areaIndex (2,5,7),true,(8753/62500)⟩,
   ⟨areaIndex (0,2,7),true,(171787/1000000)⟩, ⟨areaIndex (3,5,9),true,(366687/1000000)⟩, ⟨areaIndex (3,5,7),true,(316519/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(156809/500000)⟩, ⟨areaIndex (0,2,8),true,(153443/500000)⟩, ⟨areaIndex (2,6,8),true,(60443/500000)⟩,
   ⟨areaIndex (2,5,8),true,(121963/1000000)⟩, ⟨areaIndex (0,1,8),true,(31263/250000)⟩, ⟨areaIndex (2,5,7),true,(140047/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[117, 112, 0],⟨areaIndex (2,4,6),true,(56803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[93, 19, 2, 4, 141, 7, 108],⟨areaIndex (4,7,8),true,(6427/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[93, 119, 16, 5, 148, 126],⟨areaIndex (2,3,7),true,(3009/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[92, 103, 141, 143, 4, 47, 8],⟨areaIndex (3,7,8),true,(26301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[82, 0, 115, 1, 155, 154, 14],⟨areaIndex (0,1,7),true,(31813/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[82, 105, 14, 11, 125, 111, 9],⟨areaIndex (3,8,9),true,(190363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[43, 102, 4, 106, 5, 121, 118],⟨areaIndex (2,6,8),true,(30233/250000)⟩⟩, .regular ⟨.polynomial 18,[151, 144, 0],⟨areaIndex (0,2,8),true,(76733/250000)⟩⟩,
   .regular ⟨.polynomial 19,[125, 119, 6],⟨areaIndex (2,4,8),true,(15727/50000)⟩⟩, .regular ⟨.polynomial 21,[113, 3, 103],⟨areaIndex (3,5,9),true,(376363/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[155, 121, 2, 127, 86],⟨areaIndex (0,2,7),true,(34359/200000)⟩⟩, .regular ⟨.polynomial 8,[161, 128, 140, 156, 6, 135, 96],⟨areaIndex (0,3,7),true,(136049/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(136049/1000000)⟩, ⟨areaIndex (0,2,7),true,(34359/200000)⟩, ⟨areaIndex (3,5,9),true,(376363/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(15727/50000)⟩, ⟨areaIndex (0,2,8),true,(76733/250000)⟩, ⟨areaIndex (2,6,8),true,(30233/250000)⟩,
   ⟨areaIndex (3,8,9),true,(190363/1000000)⟩, ⟨areaIndex (0,1,7),true,(31813/250000)⟩, ⟨areaIndex (3,7,8),true,(26301/200000)⟩,
   ⟨areaIndex (2,3,7),true,(3009/31250)⟩, ⟨areaIndex (4,7,8),true,(6427/50000)⟩, ⟨areaIndex (2,4,6),true,(56803/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[104, 9, 0, 1, 152, 3, 119],⟨areaIndex (4,7,8),true,(12869/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[104, 130, 27, 2, 159, 137],⟨areaIndex (2,3,7),true,(96289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[91, 114, 23, 5, 134, 120, 4],⟨areaIndex (3,8,9),true,(194101/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 127, 117],⟨areaIndex (2,3,6),true,(282289/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[133, 127, 3],⟨areaIndex (2,4,8),true,(31469/100000)⟩⟩, .regular ⟨.polynomial 21,[121, 2, 111],⟨areaIndex (3,5,9),true,(380101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[110, 4, 6, 7, 158, 1, 125],⟨areaIndex (4,7,8),true,(64357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[96, 119, 28, 2, 139, 125, 1],⟨areaIndex (3,8,9),true,(48871/250000)⟩⟩,
   .regular ⟨.polynomial 19,[137, 131, 1],⟨areaIndex (2,4,8),true,(157357/500000)⟩⟩, .regular ⟨.polynomial 21,[125, 1, 115],⟨areaIndex (3,5,9),true,(95371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[114, 6, 163, 166, 162, 1, 129],⟨areaIndex (4,6,8),true,(14677/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[115, 9, 11, 12, 163, 2, 130],⟨areaIndex (4,7,8),true,(64359/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(64359/500000)⟩, ⟨areaIndex (4,6,8),true,(14677/125000)⟩, ⟨areaIndex (3,5,9),true,(95371/250000)⟩,
   ⟨areaIndex (2,4,8),true,(157357/500000)⟩, ⟨areaIndex (3,8,9),true,(48871/250000)⟩, ⟨areaIndex (4,7,8),true,(64357/500000)⟩,
   ⟨areaIndex (3,5,9),true,(380101/1000000)⟩, ⟨areaIndex (2,4,8),true,(31469/100000)⟩, ⟨areaIndex (2,3,6),true,(282289/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(194101/1000000)⟩, ⟨areaIndex (2,3,7),true,(96289/1000000)⟩, ⟨areaIndex (4,7,8),true,(12869/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[101, 124, 33, 3, 144, 130, 2],⟨areaIndex (3,8,9),true,(39197/200000)⟩⟩, .regular ⟨.polynomial 19,[142, 136, 1],⟨areaIndex (2,4,8),true,(157359/500000)⟩⟩,
   .regular ⟨.polynomial 21,[130, 1, 120],⟨areaIndex (3,5,9),true,(76397/200000)⟩⟩, .regular ⟨.polynomial 27,[127, 4, 124],⟨areaIndex (4,5,6),true,(37927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[120, 14, 16, 17, 168, 2, 135],⟨areaIndex (4,7,8),true,(128719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[106, 129, 38, 3, 149, 135, 2],⟨areaIndex (3,8,9),true,(98083/500000)⟩⟩,
   .regular ⟨.polynomial 19,[147, 141, 1],⟨areaIndex (2,4,8),true,(314719/1000000)⟩⟩, .regular ⟨.polynomial 21,[135, 1, 125],⟨areaIndex (3,5,9),true,(191083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[109, 132, 41, 1, 152, 138, 0],⟨areaIndex (3,8,9),true,(19623/100000)⟩⟩, .regular ⟨.polynomial 21,[137, 0, 127],⟨areaIndex (3,5,9),true,(38223/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[111, 134, 43, 3, 154, 140, 0],⟨areaIndex (3,8,9),true,(196253/1000000)⟩⟩, .regular ⟨.polynomial 21,[139, 0, 129],⟨areaIndex (3,5,9),true,(382253/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(382253/1000000)⟩, ⟨areaIndex (3,8,9),true,(196253/1000000)⟩, ⟨areaIndex (3,5,9),true,(38223/100000)⟩,
   ⟨areaIndex (3,8,9),true,(19623/100000)⟩, ⟨areaIndex (3,5,9),true,(191083/500000)⟩, ⟨areaIndex (2,4,8),true,(314719/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(98083/500000)⟩, ⟨areaIndex (4,7,8),true,(128719/1000000)⟩, ⟨areaIndex (4,5,6),true,(37927/125000)⟩,
   ⟨areaIndex (3,5,9),true,(76397/200000)⟩, ⟨areaIndex (2,4,8),true,(157359/500000)⟩, ⟨areaIndex (3,8,9),true,(39197/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,8),true,(314719/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(382253/1000000)⟩, ⟨areaIndex (4,5,6),true,(37927/125000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmStage0
