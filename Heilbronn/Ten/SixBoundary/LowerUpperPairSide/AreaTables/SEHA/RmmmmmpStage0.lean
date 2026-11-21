module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((127891/1000000),(252571/500000)), ((114499/1000000),(138889/500000)), ((275559/500000),(168333/200000)), ((821881/1000000),(907/1000)), ((114499/1000000),(138889/500000)), ((821881/1000000),(939739/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((604343/1000000),(418691/500000)), ((879/2500),(562651/1000000)), ((89519/250000),(7557/12500)), ((181421/500000),(81891/125000)), ((196939/250000),(1)), ((127893/1000000),(213/1000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(125031870467/250000000000)⟩, ⟨areaIndex (3,5,9),false,(196513914079/250000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,5,9),false,(269610027899/500000000000)⟩, ⟨areaIndex (2,4,9),false,(541881847/1000000000)⟩, ⟨areaIndex (2,3,5),false,(460847973899/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(844895433/1000000000)⟩, ⟨areaIndex (1,5,9),false,(856528111239/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(885501/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(329769781/500000000)⟩, ⟨areaIndex (0,5,9),false,(101481/125000)⟩, ⟨areaIndex (0,4,9),false,(436054385501/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(779107/1000000)⟩, ⟨areaIndex (0,3,7),false,(122512663939/250000000000)⟩, ⟨areaIndex (0,2,4),false,(769548927683/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(84337181357/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(130681853077/1000000000000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(608881/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(140810097559/1000000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(821881/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(254989/500000)⟩, ⟨areaIndex (1,4,5),true,(114499/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(821881/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(361111/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(12013293/125000000)⟩,
   ⟨areaIndex (1,2,4),true,(13667/50000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(211638662753/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(316739/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(95807672119/250000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(165281702551/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (125031870467/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (196513914079/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (269610027899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (541881847/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (460847973899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (844895433/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (856528111239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (885501/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (329769781/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (101481/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (436054385501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (122512663939/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (769548927683/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (84337181357/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (130681853077/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (608881/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (140810097559/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (821881/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (254989/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (114499/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (821881/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (361111/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (12013293/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (13667/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (211638662753/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (316739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (95807672119/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (165281702551/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,3,5,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 1 2 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 8 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 2 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 3 4 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 0 5 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 1 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 3 5 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 5 1 2 4 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 3 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 9 0 2 3 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 9 1 2 3 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 9 0 2 4 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 0 3 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 5 9 2 3 4 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 2 3 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 1 2 3 4

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,1,3,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,3,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,5,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((872107/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,1,3) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,5,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,5,7) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (3,8,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 8 2 3 5 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 3 0 4 7 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 3 0 5 7 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 8 1 3 4 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 5 7 0 2 4 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 5 7 2 3 4 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 5 8 0 2 3 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 8 9 0 3 4 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 8 9 2 3 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,2,3,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,2,4,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,2,5,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,4,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (2,3,5,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,4,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,5,7,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (3,7,8,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (0,2,3) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (0,4,7) 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (2,3,4) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,3,5) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,4,7) 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 2 4 3 5 7 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 2 4 5 7 8 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 3 4 2 5 7 8

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 3 8 0 4 5 9

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 4 7 0 5 8 9

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 4 8 0 2 3 7

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 4 9 0 2 7 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hbox hs,
   clause45_holds S hbox hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 20],⟨areaIndex (3,7,8),false,(122523/500000)⟩⟩, .regular ⟨.polynomial 1,[45, 41, 34],⟨areaIndex (1,2,3),true,(141053/500000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 35, 31],⟨areaIndex (3,4,7),false,(7389/15625)⟩⟩, .regular ⟨.polynomial 3,[8, 35, 30],⟨areaIndex (3,5,8),false,(8589/15625)⟩⟩,
   .regular ⟨.polynomial 4,[64, 54, 63, 59, 19],⟨areaIndex (0,1,9),true,(53647/500000)⟩⟩, .regular ⟨.polynomial 5,[56, 51, 55, 52, 18],⟨areaIndex (0,8,9),true,(149353/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 37, 63, 49, 15],⟨areaIndex (0,2,9),true,(27743/250000)⟩⟩, .regular ⟨.polynomial 7,[64, 35, 63, 39, 13],⟨areaIndex (0,2,8),true,(46387/250000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 36, 53, 40, 14],⟨areaIndex (1,2,8),true,(60657/500000)⟩⟩, .regular ⟨.polynomial 9,[43, 37, 41, 39, 15],⟨areaIndex (2,5,8),true,(34241/250000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 43, 62, 45, 25],⟨areaIndex (3,4,7),true,(54369/200000)⟩⟩, .regular ⟨.polynomial 11,[63, 42, 61, 44, 26],⟨areaIndex (3,7,9),true,(53647/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(53647/500000)⟩, ⟨areaIndex (3,4,7),true,(54369/200000)⟩, ⟨areaIndex (2,5,8),true,(34241/250000)⟩,
   ⟨areaIndex (1,2,8),true,(60657/500000)⟩, ⟨areaIndex (0,2,8),true,(46387/250000)⟩, ⟨areaIndex (0,2,9),true,(27743/250000)⟩,
   ⟨areaIndex (0,8,9),true,(149353/1000000)⟩, ⟨areaIndex (0,1,9),true,(53647/500000)⟩, ⟨areaIndex (3,5,8),false,(8589/15625)⟩,
   ⟨areaIndex (3,4,7),false,(7389/15625)⟩, ⟨areaIndex (1,2,3),true,(141053/500000)⟩, ⟨areaIndex (3,7,8),false,(122523/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 29, 2, 36, 15],⟨areaIndex (3,5,8),true,(296409/1000000)⟩⟩, .regular ⟨.polynomial 13,[64, 31, 60, 0, 12],⟨areaIndex (0,5,8),true,(36947/250000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 31, 4, 37, 10],⟨areaIndex (2,8,9),true,(58359/500000)⟩⟩, .regular ⟨.polynomial 15,[65, 32, 9, 39, 15],⟨areaIndex (0,5,9),true,(310881/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 76, 6, 75, 48, 74, 21],⟨areaIndex (0,1,8),true,(49759/500000)⟩⟩, .regular ⟨.polynomial 17,[52, 3, 42, 9, 47, 68, 22],⟨areaIndex (0,4,8),true,(9013/62500)⟩⟩,
   .regular ⟨.polynomial 18,[53, 65, 47, 69, 51, 0, 15],⟨areaIndex (0,2,8),true,(21971/100000)⟩⟩, .regular ⟨.polynomial 19,[41, 50, 38, 53, 40, 52, 25],⟨areaIndex (5,7,9),true,(7193/62500)⟩⟩,
   .regular ⟨.polynomial 20,[37, 76, 14, 50, 4, 48, 24],⟨areaIndex (0,5,8),true,(148897/1000000)⟩⟩, .regular ⟨.polynomial 21,[62, 49, 8, 66, 60, 51, 27],⟨areaIndex (1,5,8),true,(10093/50000)⟩⟩,
   .regular ⟨.polynomial 22,[39, 57, 45, 52, 46, 50, 18],⟨areaIndex (2,4,9),true,(58379/200000)⟩⟩, .regular ⟨.polynomial 23,[68, 10, 51, 64, 14, 48, 28],⟨areaIndex (1,4,8),true,(5721/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(5721/31250)⟩, ⟨areaIndex (2,4,9),true,(58379/200000)⟩, ⟨areaIndex (1,5,8),true,(10093/50000)⟩,
   ⟨areaIndex (0,5,8),true,(148897/1000000)⟩, ⟨areaIndex (5,7,9),true,(7193/62500)⟩, ⟨areaIndex (0,2,8),true,(21971/100000)⟩,
   ⟨areaIndex (0,4,8),true,(9013/62500)⟩, ⟨areaIndex (0,1,8),true,(49759/500000)⟩, ⟨areaIndex (0,5,9),true,(310881/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(58359/500000)⟩, ⟨areaIndex (0,5,8),true,(36947/250000)⟩, ⟨areaIndex (3,5,8),true,(296409/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[11, 43, 41, 13, 47, 46, 25],⟨areaIndex (4,7,8),true,(1253/12500)⟩⟩, .regular ⟨.polynomial 25,[82, 44, 58, 73, 77, 2, 27],⟨areaIndex (0,2,7),true,(66767/250000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 45, 59, 63, 66, 3, 28],⟨areaIndex (1,2,7),true,(145259/1000000)⟩⟩, .regular ⟨.polynomial 27,[83, 44, 55, 11, 8, 48, 30],⟨areaIndex (0,4,8),true,(81939/500000)⟩⟩,
   .regular ⟨.polynomial 28,[80, 45, 75, 52, 79, 8, 38],⟨areaIndex (3,7,8),true,(114893/1000000)⟩⟩, .regular ⟨.polynomial 29,[64, 46, 57, 53, 61, 50, 32],⟨areaIndex (3,4,8),true,(146163/500000)⟩⟩,
   .regular ⟨.polynomial 30,[87, 46, 61, 77, 23, 1, 42],⟨areaIndex (2,7,8),true,(55153/500000)⟩⟩, .regular ⟨.polynomial 31,[29, 50, 73, 57, 76, 19, 37],⟨areaIndex (1,7,9),true,(7263/50000)⟩⟩,
   .regular ⟨.polynomial 32,[57, 58, 62, 20, 66, 51, 38],⟨areaIndex (5,7,9),true,(23717/200000)⟩⟩, .regular ⟨.polynomial 33,[16, 84, 72],⟨areaIndex (0,1,3),true,(142759/500000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 81, 5],⟨areaIndex (0,3,7),true,(300893/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 82, 53],⟨areaIndex (0,5,7),true,(334897/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(334897/1000000)⟩, ⟨areaIndex (0,3,7),true,(300893/1000000)⟩, ⟨areaIndex (0,1,3),true,(142759/500000)⟩,
   ⟨areaIndex (5,7,9),true,(23717/200000)⟩, ⟨areaIndex (1,7,9),true,(7263/50000)⟩, ⟨areaIndex (2,7,8),true,(55153/500000)⟩,
   ⟨areaIndex (3,4,8),true,(146163/500000)⟩, ⟨areaIndex (3,7,8),true,(114893/1000000)⟩, ⟨areaIndex (0,4,8),true,(81939/500000)⟩,
   ⟨areaIndex (1,2,7),true,(145259/1000000)⟩, ⟨areaIndex (0,2,7),true,(66767/250000)⟩, ⟨areaIndex (4,7,8),true,(1253/12500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[15, 30, 53],⟨areaIndex (0,5,9),true,(313/800)⟩⟩, .regular ⟨.polynomial 37,[10, 77, 70],⟨areaIndex (1,2,3),true,(331259/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 74, 13],⟨areaIndex (1,4,7),true,(47039/125000)⟩⟩, .regular ⟨.polynomial 39,[45, 67, 9],⟨areaIndex (2,3,8),false,(45957/100000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 9, 11],⟨areaIndex (2,3,7),false,(234371/1000000)⟩⟩, .regular ⟨.polynomial 40,[74, 10, 12],⟨areaIndex (2,3,8),true,(318199/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[70, 11, 17],⟨areaIndex (2,4,7),true,(151773/500000)⟩⟩, .regular ⟨.polynomial 42,[33, 28, 60],⟨areaIndex (2,5,9),true,(173341/500000)⟩⟩,
   .regular ⟨.polynomial 43,[33, 32, 63],⟨areaIndex (3,4,9),true,(472139/1000000)⟩⟩, .regular ⟨.polynomial 44,[11],⟨areaIndex (0,3,4),false,(357241/500000)⟩⟩,
   .regular ⟨.polynomial 45,[71],⟨areaIndex (3,5,9),false,(779107/1000000)⟩⟩, .support 46 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [10, 50] ⟨areaIndex (0,2,5),true,(185023/1000000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(185023/1000000)⟩, ⟨areaIndex (3,5,9),false,(779107/1000000)⟩, ⟨areaIndex (0,3,4),false,(357241/500000)⟩,
   ⟨areaIndex (3,4,9),true,(472139/1000000)⟩, ⟨areaIndex (2,5,9),true,(173341/500000)⟩, ⟨areaIndex (2,4,7),true,(151773/500000)⟩,
   ⟨areaIndex (2,3,8),true,(318199/1000000)⟩, ⟨areaIndex (2,3,7),false,(234371/1000000)⟩, ⟨areaIndex (2,3,8),false,(45957/100000)⟩,
   ⟨areaIndex (1,4,7),true,(47039/125000)⟩, ⟨areaIndex (1,2,3),true,(331259/1000000)⟩, ⟨areaIndex (0,5,9),true,(313/800)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[10],⟨areaIndex (1,2,5),true,(331259/1000000)⟩⟩, .regular ⟨.polynomial 48,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[65, 83, 15, 24, 65],⟨areaIndex (0,2,7),false,(449479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,4, false⟩,[66, 84, 16, 25, 65, 5],⟨areaIndex (0,4,7),false,(166813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[67, 85, 17, 26, 108, 58],⟨areaIndex (2,4,7),false,(5173/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[68, 86, 18, 27, 5, 3],⟨areaIndex (2,5,7),false,(462987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[69, 87, 19, 28, 108, 89],⟨areaIndex (3,4,7),true,(14493/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[70, 88, 20, 29, 108, 89],⟨areaIndex (3,5,7),true,(41019/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[71, 89, 21, 30, 106, 87],⟨areaIndex (3,7,9),true,(27427/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[72, 90, 22, 31, 106, 87, 82],⟨areaIndex (4,5,7),true,(110057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[73, 16, 109, 39, 107, 88, 83],⟨areaIndex (4,5,8),true,(3071/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[7, 34, 106, 31, 54, 96, 27],⟨areaIndex (1,8,9),true,(172743/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(172743/1000000)⟩, ⟨areaIndex (4,5,8),true,(3071/31250)⟩, ⟨areaIndex (4,5,7),true,(110057/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(27427/250000)⟩, ⟨areaIndex (3,5,7),true,(41019/125000)⟩, ⟨areaIndex (3,4,7),true,(14493/50000)⟩,
   ⟨areaIndex (2,5,7),false,(462987/1000000)⟩, ⟨areaIndex (2,4,7),false,(5173/12500)⟩, ⟨areaIndex (0,4,7),false,(166813/250000)⟩,
   ⟨areaIndex (0,2,7),false,(449479/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(331259/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[67, 77, 0, 38, 21, 2, 79],⟨areaIndex (4,7,8),true,(127201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[67, 6, 18, 94, 67],⟨areaIndex (3,4,7),false,(8967/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[68, 7, 19, 95, 12, 87],⟨areaIndex (3,5,7),false,(471069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[69, 33, 91, 21, 97, 93],⟨areaIndex (2,5,8),true,(143497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[70, 34, 92, 22, 70],⟨areaIndex (3,4,8),false,(433697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[71, 35, 93, 23, 15, 90],⟨areaIndex (3,5,8),false,(430551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,9, false⟩,[72, 36, 94, 24, 70, 21],⟨areaIndex (4,8,9),false,(113093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 54, 3, 25, 127, 33, 125],⟨areaIndex (0,1,8),true,(61729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[18, 55, 4, 26, 99, 24],⟨areaIndex (2,8,9),true,(68169/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[16, 8, 38, 97, 21, 118, 33],⟨areaIndex (0,5,8),true,(35129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,2,3, true⟩,[17, 9, 39, 98, 76, 29],⟨areaIndex (2,3,8),false,(448003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,7, false⟩,[18, 10, 40, 99, 104, 9],⟨areaIndex (3,7,8),false,(90601/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(90601/500000)⟩, ⟨areaIndex (2,3,8),false,(448003/1000000)⟩, ⟨areaIndex (0,5,8),true,(35129/200000)⟩,
   ⟨areaIndex (2,8,9),true,(68169/500000)⟩, ⟨areaIndex (0,1,8),true,(61729/500000)⟩, ⟨areaIndex (4,8,9),false,(113093/500000)⟩,
   ⟨areaIndex (3,5,8),false,(430551/1000000)⟩, ⟨areaIndex (3,4,8),false,(433697/1000000)⟩, ⟨areaIndex (2,5,8),true,(143497/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(471069/1000000)⟩, ⟨areaIndex (3,4,7),false,(8967/20000)⟩, ⟨areaIndex (4,7,8),true,(127201/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[75, 89, 3, 8, 106, 96],⟨areaIndex (3,5,8),true,(151893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[76, 90, 4, 9, 30, 15, 92],⟨areaIndex (4,7,8),true,(1069/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[76, 93, 17, 19, 1, 15, 91],⟨areaIndex (5,7,8),true,(122079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[28, 42, 18, 19, 37, 26, 118],⟨areaIndex (1,2,7),true,(81407/500000)⟩⟩,
   .regular ⟨.polynomial 49,[123, 45],⟨areaIndex (0,2,3),true,(177539/250000)⟩⟩, .regular ⟨.polynomial 0,[48, 3],⟨areaIndex (2,3,4),true,(94421/125000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 129, 117],⟨areaIndex (0,1,3),true,(154729/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 126, 4],⟨areaIndex (0,5,7),true,(97681/250000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 120, 113],⟨areaIndex (1,2,3),true,(174407/500000)⟩⟩, .regular ⟨.polynomial 52,[17, 50, 6],⟨areaIndex (2,5,7),true,(187941/500000)⟩⟩,
   .regular ⟨.polynomial 53,[53, 25, 98],⟨areaIndex (3,8,9),true,(317601/1000000)⟩⟩, .regular ⟨.polynomial 54,[2, 19, 34, 41, 33],⟨areaIndex (1,2,8),true,(857/5000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(857/5000)⟩, ⟨areaIndex (3,8,9),true,(317601/1000000)⟩, ⟨areaIndex (2,5,7),true,(187941/500000)⟩,
   ⟨areaIndex (1,2,3),true,(174407/500000)⟩, ⟨areaIndex (0,5,7),true,(97681/250000)⟩, ⟨areaIndex (0,1,3),true,(154729/500000)⟩,
   ⟨areaIndex (2,3,4),true,(94421/125000)⟩, ⟨areaIndex (0,2,3),true,(177539/250000)⟩, ⟨areaIndex (1,2,7),true,(81407/500000)⟩,
   ⟨areaIndex (5,7,8),true,(122079/1000000)⟩, ⟨areaIndex (4,7,8),true,(1069/8000)⟩, ⟨areaIndex (3,5,8),true,(151893/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[138, 117, 49, 6, 99],⟨areaIndex (3,4,7),true,(62351/200000)⟩⟩, .regular ⟨.polynomial 55,[141, 110, 134, 7, 39],⟨areaIndex (2,4,5),true,(141349/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 12, 114, 1, 33],⟨areaIndex (3,4,8),true,(7849/25000)⟩⟩, .regular ⟨.polynomial 57,[121, 12, 23, 31, 33],⟨areaIndex (3,5,8),true,(318417/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[113, 105, 112, 29, 22],⟨areaIndex (4,5,9),true,(159063/1000000)⟩⟩, .regular ⟨.polynomial 59,[54, 7, 9, 122, 38],⟨areaIndex (3,5,7),true,(83117/250000)⟩⟩,
   .regular ⟨.polynomial 60,[55, 106, 137, 33, 18],⟨areaIndex (0,7,9),true,(13171/62500)⟩⟩, .regular ⟨.polynomial 61,[142, 17, 138, 4, 19],⟨areaIndex (0,4,8),true,(114859/500000)⟩⟩,
   .regular ⟨.polynomial 13,[143, 17, 139, 4, 20],⟨areaIndex (0,5,8),true,(226079/1000000)⟩⟩, .regular ⟨.polynomial 62,[144, 109, 140, 10, 21],⟨areaIndex (0,8,9),true,(13171/62500)⟩⟩,
   .regular ⟨.polynomial 63,[52, 19, 30, 65, 28],⟨areaIndex (2,7,8),true,(64257/500000)⟩⟩, .regular ⟨.polynomial 14,[53, 112, 31, 12, 29],⟨areaIndex (2,8,9),true,(174583/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(174583/1000000)⟩, ⟨areaIndex (2,7,8),true,(64257/500000)⟩, ⟨areaIndex (0,8,9),true,(13171/62500)⟩,
   ⟨areaIndex (0,5,8),true,(226079/1000000)⟩, ⟨areaIndex (0,4,8),true,(114859/500000)⟩, ⟨areaIndex (0,7,9),true,(13171/62500)⟩,
   ⟨areaIndex (3,5,7),true,(83117/250000)⟩, ⟨areaIndex (4,5,9),true,(159063/1000000)⟩, ⟨areaIndex (3,5,8),true,(318417/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(7849/25000)⟩, ⟨areaIndex (2,4,5),true,(141349/1000000)⟩, ⟨areaIndex (3,4,7),true,(62351/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[130, 143, 14, 147, 129, 3, 33],⟨areaIndex (0,2,8),true,(281099/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 20, 144, 19, 5, 130, 26],⟨areaIndex (0,4,7),true,(104077/250000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 21, 145, 132, 5, 131, 27],⟨areaIndex (0,5,7),true,(205529/500000)⟩⟩, .regular ⟨.polynomial 19,[41, 130, 118, 133, 10, 132, 105],⟨areaIndex (5,7,9),true,(120089/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[125, 16, 138, 58, 141, 128, 108],⟨areaIndex (2,5,8),true,(18183/125000)⟩⟩, .regular ⟨.polynomial 68,[157, 26, 129, 2, 4, 43, 47],⟨areaIndex (0,4,8),true,(236551/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[24, 27, 130, 12, 60, 44, 48],⟨areaIndex (3,4,8),true,(68319/200000)⟩⟩, .regular ⟨.polynomial 70,[26, 28, 136, 10, 68, 2, 37],⟨areaIndex (0,2,7),true,(7037/20000)⟩⟩,
   .regular ⟨.polynomial 70,[27, 29, 137, 11, 69, 3, 53],⟨areaIndex (3,5,8),true,(337033/1000000)⟩⟩, .regular ⟨.polynomial 28,[70, 122, 152, 129, 156, 5, 115],⟨areaIndex (3,7,8),true,(58987/500000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 123, 134, 130, 64, 17, 41],⟨areaIndex (2,5,9),true,(204623/500000)⟩⟩, .regular ⟨.polynomial 71,[161, 124, 132, 13, 156, 24, 40],⟨areaIndex (0,3,5),true,(74961/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(74961/200000)⟩, ⟨areaIndex (2,5,9),true,(204623/500000)⟩, ⟨areaIndex (3,7,8),true,(58987/500000)⟩,
   ⟨areaIndex (3,5,8),true,(337033/1000000)⟩, ⟨areaIndex (0,2,7),true,(7037/20000)⟩, ⟨areaIndex (3,4,8),true,(68319/200000)⟩,
   ⟨areaIndex (0,4,8),true,(236551/1000000)⟩, ⟨areaIndex (2,5,8),true,(18183/125000)⟩, ⟨areaIndex (5,7,9),true,(120089/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(205529/500000)⟩, ⟨areaIndex (0,4,7),true,(104077/250000)⟩, ⟨areaIndex (0,2,8),true,(281099/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[30, 125, 133, 12, 22, 25, 58],⟨areaIndex (4,8,9),true,(9053/62500)⟩⟩, .regular ⟨.polynomial 73,[5, 74, 142],⟨areaIndex (0,2,3),true,(745743/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[125, 6, 143],⟨areaIndex (0,3,7),false,(199261/500000)⟩⟩, .regular ⟨.polynomial 74,[7, 13, 58],⟨areaIndex (0,2,4),true,(177159/500000)⟩⟩,
   .regular ⟨.polynomial 75,[8, 13, 58],⟨areaIndex (0,2,5),true,(299921/1000000)⟩⟩, .regular ⟨.polynomial 34,[164, 160, 7],⟨areaIndex (0,3,7),true,(151987/500000)⟩⟩,
   .regular ⟨.polynomial 76,[12, 161, 40],⟨areaIndex (0,4,7),true,(57897/125000)⟩⟩, .regular ⟨.polynomial 35,[22, 162, 40],⟨areaIndex (0,5,7),true,(220579/500000)⟩⟩,
   .regular ⟨.polynomial 77,[66, 9, 140],⟨areaIndex (2,3,9),true,(111127/1000000)⟩⟩, .regular ⟨.polynomial 40,[150, 22, 11],⟨areaIndex (2,3,8),true,(10609/31250)⟩⟩,
   .regular ⟨.polynomial 41,[146, 23, 44],⟨areaIndex (2,4,7),true,(355139/1000000)⟩⟩, .regular ⟨.polynomial 78,[147, 23, 10],⟨areaIndex (2,4,9),true,(412431/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(412431/1000000)⟩, ⟨areaIndex (2,4,7),true,(355139/1000000)⟩, ⟨areaIndex (2,3,8),true,(10609/31250)⟩,
   ⟨areaIndex (2,3,9),true,(111127/1000000)⟩, ⟨areaIndex (0,5,7),true,(220579/500000)⟩, ⟨areaIndex (0,4,7),true,(57897/125000)⟩,
   ⟨areaIndex (0,3,7),true,(151987/500000)⟩, ⟨areaIndex (0,2,5),true,(299921/1000000)⟩, ⟨areaIndex (0,2,4),true,(177159/500000)⟩,
   ⟨areaIndex (0,3,7),false,(199261/500000)⟩, ⟨areaIndex (0,2,3),true,(745743/1000000)⟩, ⟨areaIndex (4,8,9),true,(9053/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 79,[19, 25, 45],⟨areaIndex (2,5,7),true,(396057/1000000)⟩⟩, .regular ⟨.polynomial 80,[15, 64, 137],⟨areaIndex (3,8,9),true,(160341/500000)⟩⟩,
   .regular ⟨.polynomial 44,[43],⟨areaIndex (0,3,4),false,(345271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[138, 156, 9, 19, 138],⟨areaIndex (0,2,7),false,(223199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[139, 157, 10, 20, 12, 130],⟨areaIndex (2,4,7),false,(204067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[140, 158, 11, 21, 12, 75],⟨areaIndex (2,5,7),false,(111751/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[141, 159, 12, 22, 180, 48],⟨areaIndex (3,4,7),true,(157257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[142, 160, 13, 23, 19, 161],⟨areaIndex (3,5,7),true,(168779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[143, 161, 14, 24, 178, 11],⟨areaIndex (3,7,9),true,(116581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[18, 23, 176, 180, 179, 38],⟨areaIndex (0,8,9),true,(211131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[142, 1, 39, 16, 179, 155, 41],⟨areaIndex (4,5,7),true,(59387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[143, 9, 1, 182, 180, 156, 42],⟨areaIndex (4,5,8),true,(20177/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(20177/200000)⟩, ⟨areaIndex (4,5,7),true,(59387/500000)⟩, ⟨areaIndex (0,8,9),true,(211131/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(116581/1000000)⟩, ⟨areaIndex (3,5,7),true,(168779/500000)⟩, ⟨areaIndex (3,4,7),true,(157257/500000)⟩,
   ⟨areaIndex (2,5,7),false,(111751/250000)⟩, ⟨areaIndex (2,4,7),false,(204067/500000)⟩, ⟨areaIndex (0,2,7),false,(223199/500000)⟩,
   ⟨areaIndex (0,3,4),false,(345271/500000)⟩, ⟨areaIndex (3,8,9),true,(160341/500000)⟩, ⟨areaIndex (2,5,7),true,(396057/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[142, 149, 2, 39, 17, 1, 151],⟨areaIndex (4,7,8),true,(142107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[139, 6, 14, 166, 139],⟨areaIndex (3,4,7),false,(396757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[140, 31, 162, 16, 168, 48],⟨areaIndex (2,5,8),true,(73631/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,9, false⟩,[141, 32, 163, 17, 18, 15],⟨areaIndex (2,8,9),true,(177951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[142, 33, 164, 18, 142],⟨areaIndex (3,4,8),false,(51551/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[143, 34, 165, 19, 87, 162],⟨areaIndex (3,5,8),false,(202677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,7, false⟩,[144, 35, 166, 20, 13, 11],⟨areaIndex (4,7,8),false,(82299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,7, false⟩,[145, 36, 167, 21, 13, 11, 8],⟨areaIndex (5,7,8),false,(13331/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[90, 12, 19, 173, 30, 27],⟨areaIndex (0,2,7),true,(178197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[91, 13, 20, 174, 155, 18, 190],⟨areaIndex (0,4,7),false,(40413/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[17, 9, 47, 170, 29, 191, 26],⟨areaIndex (0,5,8),true,(12219/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,7, false⟩,[18, 10, 48, 171, 176, 9],⟨areaIndex (3,7,8),false,(135823/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(135823/1000000)⟩, ⟨areaIndex (0,5,8),true,(12219/50000)⟩, ⟨areaIndex (0,4,7),false,(40413/62500)⟩,
   ⟨areaIndex (0,2,7),true,(178197/500000)⟩, ⟨areaIndex (5,7,8),false,(13331/100000)⟩, ⟨areaIndex (4,7,8),false,(82299/500000)⟩,
   ⟨areaIndex (3,5,8),false,(202677/500000)⟩, ⟨areaIndex (3,4,8),false,(51551/125000)⟩, ⟨areaIndex (2,8,9),true,(177951/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(73631/500000)⟩, ⟨areaIndex (3,4,7),false,(396757/1000000)⟩, ⟨areaIndex (4,7,8),true,(142107/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[18, 69, 49, 9, 66, 169, 17],⟨areaIndex (3,4,8),true,(43359/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[148, 162, 9, 10, 26, 14, 164],⟨areaIndex (4,7,8),true,(146717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[148, 165, 17, 19, 41, 14, 163],⟨areaIndex (5,7,8),true,(63513/500000)⟩⟩, .regular ⟨.polynomial 81,[6, 33, 180],⟨areaIndex (0,2,3),true,(94171/125000)⟩⟩,
   .regular ⟨.polynomial 82,[46, 195, 2],⟨areaIndex (0,4,7),true,(119067/250000)⟩⟩, .regular ⟨.polynomial 51,[6, 196, 2],⟨areaIndex (0,5,7),true,(232203/500000)⟩⟩,
   .regular ⟨.polynomial 83,[32, 178, 5],⟨areaIndex (2,3,4),true,(4871/6250)⟩⟩, .regular ⟨.polynomial 84,[184, 30, 23],⟨areaIndex (2,3,5),true,(165323/200000)⟩⟩,
   .regular ⟨.polynomial 85,[180, 57, 6],⟨areaIndex (2,4,7),true,(368231/1000000)⟩⟩, .regular ⟨.polynomial 85,[28, 181, 7],⟨areaIndex (2,7,8),false,(168417/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 59, 7],⟨areaIndex (2,5,7),true,(201401/500000)⟩⟩, .regular ⟨.polynomial 86,[7, 69, 42, 4, 105],⟨areaIndex (0,2,4),true,(4689/12500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(4689/12500)⟩, ⟨areaIndex (2,5,7),true,(201401/500000)⟩, ⟨areaIndex (2,7,8),false,(168417/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(368231/1000000)⟩, ⟨areaIndex (2,3,5),true,(165323/200000)⟩, ⟨areaIndex (2,3,4),true,(4871/6250)⟩,
   ⟨areaIndex (0,5,7),true,(232203/500000)⟩, ⟨areaIndex (0,4,7),true,(119067/250000)⟩, ⟨areaIndex (0,2,3),true,(94171/125000)⟩,
   ⟨areaIndex (5,7,8),true,(63513/500000)⟩, ⟨areaIndex (4,7,8),true,(146717/1000000)⟩, ⟨areaIndex (3,4,8),true,(43359/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 9,[4, 184, 38, 70, 162],⟨areaIndex (2,5,8),true,(147783/1000000)⟩⟩, .regular ⟨.polynomial 87,[9, 182, 49, 6, 107],⟨areaIndex (0,3,4),true,(199653/500000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 191, 44, 7, 173],⟨areaIndex (3,4,7),true,(162467/500000)⟩⟩, .regular ⟨.polynomial 88,[51, 192, 45, 7, 174],⟨areaIndex (3,5,7),true,(5301/15625)⟩⟩,
   .regular ⟨.polynomial 55,[4, 185, 209, 9, 37],⟨areaIndex (2,4,5),true,(155481/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 15, 189, 2, 36],⟨areaIndex (3,4,8),true,(354207/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 15, 5, 2, 36],⟨areaIndex (3,5,8),true,(43383/125000)⟩⟩, .regular ⟨.polynomial 89,[32, 180, 31, 63, 23],⟨areaIndex (4,5,9),true,(173739/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[50, 11, 15, 197, 40],⟨areaIndex (3,4,7),true,(349969/1000000)⟩⟩, .regular ⟨.polynomial 59,[51, 10, 15, 198, 41],⟨areaIndex (3,5,7),true,(371039/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[52, 20, 213, 1, 22],⟨areaIndex (0,4,7),true,(567983/1000000)⟩⟩, .regular ⟨.polynomial 91,[53, 21, 214, 2, 25],⟨areaIndex (3,7,8),true,(119307/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(119307/1000000)⟩, ⟨areaIndex (0,4,7),true,(567983/1000000)⟩, ⟨areaIndex (3,5,7),true,(371039/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(349969/1000000)⟩, ⟨areaIndex (4,5,9),true,(173739/1000000)⟩, ⟨areaIndex (3,5,8),true,(43383/125000)⟩,
   ⟨areaIndex (3,4,8),true,(354207/1000000)⟩, ⟨areaIndex (2,4,5),true,(155481/1000000)⟩, ⟨areaIndex (3,5,7),true,(5301/15625)⟩,
   ⟨areaIndex (3,4,7),true,(162467/500000)⟩, ⟨areaIndex (0,3,4),true,(199653/500000)⟩, ⟨areaIndex (2,5,8),true,(147783/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 92,[201, 22, 15, 0, 34],⟨areaIndex (2,7,8),true,(145119/1000000)⟩⟩, .regular ⟨.polynomial 93,[38, 185, 188, 22, 30],⟨areaIndex (5,7,9),true,(434/3125)⟩⟩,
   .regular ⟨.polynomial 94,[221, 1, 217, 52, 26],⟨areaIndex (0,2,8),true,(331817/1000000)⟩⟩, .regular ⟨.polynomial 95,[0, 24, 218, 14, 17],⟨areaIndex (0,5,8),true,(331873/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[223, 26, 219, 10, 28],⟨areaIndex (0,4,8),true,(34299/100000)⟩⟩, .regular ⟨.polynomial 96,[1, 189, 220, 190, 33],⟨areaIndex (0,8,9),true,(741/2500)⟩⟩,
   .regular ⟨.polynomial 97,[56, 42, 202, 11, 37],⟨areaIndex (2,5,8),true,(161311/1000000)⟩⟩, .regular ⟨.polynomial 63,[57, 28, 0, 7, 37],⟨areaIndex (2,7,8),true,(153863/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[58, 29, 1, 8, 22],⟨areaIndex (3,5,8),true,(185163/500000)⟩⟩, .regular ⟨.polynomial 98,[205, 30, 1, 45, 38],⟨areaIndex (2,5,8),true,(41519/250000)⟩⟩,
   .regular ⟨.polynomial 99,[1, 194, 10, 195, 38],⟨areaIndex (3,8,9),true,(170789/500000)⟩⟩, .regular ⟨.polynomial 100,[47, 195, 33, 196, 39],⟨areaIndex (4,8,9),true,(43183/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(43183/250000)⟩, ⟨areaIndex (3,8,9),true,(170789/500000)⟩, ⟨areaIndex (2,5,8),true,(41519/250000)⟩,
   ⟨areaIndex (3,5,8),true,(185163/500000)⟩, ⟨areaIndex (2,7,8),true,(153863/1000000)⟩, ⟨areaIndex (2,5,8),true,(161311/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(741/2500)⟩, ⟨areaIndex (0,4,8),true,(34299/100000)⟩, ⟨areaIndex (0,5,8),true,(331873/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(331817/1000000)⟩, ⟨areaIndex (5,7,9),true,(434/3125)⟩, ⟨areaIndex (2,7,8),true,(145119/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[29, 227, 27, 231, 213, 7, 46],⟨areaIndex (0,2,8),true,(21837/62500)⟩⟩, .regular ⟨.polynomial 101,[15, 209, 34, 30, 13, 20, 43],⟨areaIndex (2,4,7),true,(187559/500000)⟩⟩,
   .regular ⟨.polynomial 102,[198, 21, 199, 0, 12, 210, 42],⟨areaIndex (2,4,9),true,(467043/1000000)⟩⟩, .regular ⟨.polynomial 103,[36, 32, 7, 208, 5, 18, 57],⟨areaIndex (3,4,8),true,(95877/250000)⟩⟩,
   .regular ⟨.polynomial 104,[195, 46, 233, 5, 20, 235, 0],⟨areaIndex (0,5,9),false,(99603/125000)⟩⟩, .regular ⟨.polynomial 105,[13, 204, 202, 18, 11, 54, 0],⟨areaIndex (4,7,8),true,(74603/500000)⟩⟩,
   .regular ⟨.polynomial 106,[38, 0, 219, 13, 72, 214, 49],⟨areaIndex (0,2,7),true,(52307/125000)⟩⟩, .regular ⟨.polynomial 107,[33, 198, 234, 4, 6, 206, 7],⟨areaIndex (0,2,7),false,(410749/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(410749/1000000)⟩, ⟨areaIndex (0,2,7),true,(52307/125000)⟩, ⟨areaIndex (4,7,8),true,(74603/500000)⟩,
   ⟨areaIndex (0,5,9),false,(99603/125000)⟩, ⟨areaIndex (3,4,8),true,(95877/250000)⟩, ⟨areaIndex (2,4,9),true,(467043/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(187559/500000)⟩, ⟨areaIndex (0,2,8),true,(21837/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (0,2,7)) (low := (52307/125000))
    (high := (410749/1000000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmpStage0
