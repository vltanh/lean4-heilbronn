module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmHp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((409479/1000000),(318567/500000)), ((210719/1000000),(285909/500000)), ((63519/100000),(878879/1000000)), ((736571/1000000),(907/1000)), ((63519/100000),(868261/1000000)), ((75867/100000),(1)), ((9843/62500),(537259/1000000)), ((34797/250000),(25987/50000)), ((20701/50000),(195781/250000)), ((16241/62500),(159779/250000)), ((9843/62500),(22103/40000)), ((6237/10000),(446177/500000)), ((49571/62500),(1)), ((34797/250000),(550613/1000000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,6,9) true,
   Bracket.fact (1,4,6) true, Bracket.fact (0,6,7) true, Bracket.fact (1,6,7) false,
   Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(186852371983/250000000000)⟩, ⟨areaIndex (3,5,9),false,(49190647/62500000)⟩, ⟨areaIndex (3,5,7),false,(35082007/50000000)⟩,
   ⟨areaIndex (3,4,5),false,(260517699839/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(43541172097/50000000000)⟩, ⟨areaIndex (2,3,5),false,(94092733/100000000)⟩,
   ⟨areaIndex (1,8,9),false,(733627738077/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(182549932613/250000000000)⟩, ⟨areaIndex (1,4,5),false,(868261/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(189471807607/250000000000)⟩, ⟨areaIndex (1,3,5),false,(980403133/1000000000)⟩, ⟨areaIndex (1,3,4),false,(476627971059/1000000000000)⟩,
   ⟨areaIndex (0,5,9),false,(590521/1000000)⟩, ⟨areaIndex (0,4,9),false,(825204133951/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(512726353981/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(590521/1000000)⟩, ⟨areaIndex (0,2,4),false,(437265575989/500000000000)⟩, ⟨areaIndex (0,2,3),false,(437156780107/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(618902381401/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(83145987/195312500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(739247652979/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(64470955439/500000000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(53275241357/100000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(373016697009/500000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(171379680883/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(63519/100000)⟩, ⟨areaIndex (0,2,3),true,(15431114187/25000000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (186852371983/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (49190647/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (35082007/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (260517699839/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (43541172097/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94092733/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (733627738077/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (182549932613/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (868261/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (189471807607/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (980403133/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (476627971059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (590521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (825204133951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (512726353981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (590521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (437265575989/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437156780107/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (618902381401/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (83145987/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (739247652979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (64470955439/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (53275241357/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (373016697009/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (171379680883/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (63519/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15431114187/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,4,6⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 1 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 1 3 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 4 3 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 8 1 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 0 2 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 0 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 7 0 1 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 8 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 8 1 3 4 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 2 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 1 4 3 5 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 8 0 2 3 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 24],⟨areaIndex (1,7,8),false,(190277/500000)⟩⟩, .regular ⟨.polynomial 1,[13, 59, 24],⟨areaIndex (0,5,7),false,(404521/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 52, 49],⟨areaIndex (3,4,7),false,(72657/250000)⟩⟩, .regular ⟨.polynomial 3,[79, 52, 78, 56, 21],⟨areaIndex (1,2,3),true,(118259/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[79, 52, 78, 56, 14],⟨areaIndex (0,1,4),true,(201793/500000)⟩⟩, .regular ⟨.polynomial 5,[56, 52, 55, 53, 16],⟨areaIndex (1,5,7),true,(249517/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[81, 42, 75, 58, 16],⟨areaIndex (0,3,4),true,(145229/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 39, 57, 51, 17],⟨areaIndex (2,3,7),true,(51889/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 36, 74, 55, 16],⟨areaIndex (0,4,7),true,(9973/62500)⟩⟩, .regular ⟨.polynomial 9,[75, 48, 72, 51, 9],⟨areaIndex (0,2,5),true,(12107/100000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 32, 48, 41, 11],⟨areaIndex (2,5,8),true,(60159/500000)⟩⟩, .regular ⟨.polynomial 11,[83, 34, 69, 5, 9],⟨areaIndex (1,7,9),true,(60753/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(60753/500000)⟩, ⟨areaIndex (2,5,8),true,(60159/500000)⟩, ⟨areaIndex (0,2,5),true,(12107/100000)⟩,
   ⟨areaIndex (0,4,7),true,(9973/62500)⟩, ⟨areaIndex (2,3,7),true,(51889/500000)⟩, ⟨areaIndex (0,3,4),true,(145229/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(249517/1000000)⟩, ⟨areaIndex (0,1,4),true,(201793/500000)⟩, ⟨areaIndex (1,2,3),true,(118259/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(72657/250000)⟩, ⟨areaIndex (0,5,7),false,(404521/1000000)⟩, ⟨areaIndex (1,7,8),false,(190277/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 35, 70, 40, 10],⟨areaIndex (4,7,9),true,(100827/1000000)⟩⟩, .regular ⟨.polynomial 13,[58, 87, 55, 88, 16, 32, 18],⟨areaIndex (0,1,4),true,(406751/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 89, 43, 88, 45, 86, 16],⟨areaIndex (0,1,8),true,(70647/500000)⟩⟩, .regular ⟨.polynomial 15,[47, 80, 39, 8, 46, 6, 29],⟨areaIndex (3,7,8),true,(105891/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 80, 38, 9, 46, 81, 30],⟨areaIndex (3,8,9),true,(69559/500000)⟩⟩, .regular ⟨.polynomial 17,[69, 79, 53, 2, 68, 82, 25],⟨areaIndex (0,3,8),true,(62463/500000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 14, 55, 69, 7, 68, 27],⟨areaIndex (2,5,7),true,(120821/1000000)⟩⟩, .regular ⟨.polynomial 19,[42, 5, 77, 67, 80, 66, 26],⟨areaIndex (0,5,7),true,(155191/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 92, 86, 74, 10, 67, 36],⟨areaIndex (1,5,7),true,(5279/20000)⟩⟩, .regular ⟨.polynomial 21,[86, 51, 78, 57, 85, 52, 36],⟨areaIndex (4,8,9),true,(70929/500000)⟩⟩,
   .regular ⟨.polynomial 22,[97, 50, 91, 69, 96, 57, 32],⟨areaIndex (0,4,7),true,(232783/1000000)⟩⟩, .regular ⟨.polynomial 23,[98, 50, 74, 88, 97, 57, 38],⟨areaIndex (1,4,8),true,(120717/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(120717/500000)⟩, ⟨areaIndex (0,4,7),true,(232783/1000000)⟩, ⟨areaIndex (4,8,9),true,(70929/500000)⟩,
   ⟨areaIndex (1,5,7),true,(5279/20000)⟩, ⟨areaIndex (0,5,7),true,(155191/1000000)⟩, ⟨areaIndex (2,5,7),true,(120821/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(62463/500000)⟩, ⟨areaIndex (3,8,9),true,(69559/500000)⟩, ⟨areaIndex (3,7,8),true,(105891/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(70647/500000)⟩, ⟨areaIndex (0,1,4),true,(406751/1000000)⟩, ⟨areaIndex (4,7,9),true,(100827/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[76, 48, 71, 55, 74, 51, 21],⟨areaIndex (1,5,8),true,(74399/500000)⟩⟩, .regular ⟨.polynomial 25,[95, 49, 91, 62, 15, 50, 29],⟨areaIndex (0,7,8),true,(110561/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 88, 57],⟨areaIndex (0,3,5),true,(155463/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 85, 14],⟨areaIndex (0,4,9),true,(42661/100000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 86, 48],⟨areaIndex (0,8,9),true,(296561/1000000)⟩⟩, .regular ⟨.polynomial 29,[60, 13, 53],⟨areaIndex (3,5,7),true,(291891/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 13, 52],⟨areaIndex (3,5,9),true,(162559/500000)⟩⟩, .regular ⟨.polynomial 31,[58, 9, 53],⟨areaIndex (4,5,9),true,(163929/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [104, 51] ⟨areaIndex (0,2,7),true,(162897/1000000)⟩, .support 33 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [105, 32] ⟨areaIndex (0,1,8),true,(43803/250000)⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [90, 45] ⟨areaIndex (1,2,3),true,(14901/100000)⟩, .regular ⟨.polynomial 35,[101],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(14901/100000)⟩, ⟨areaIndex (0,1,8),true,(43803/250000)⟩,
   ⟨areaIndex (0,2,7),true,(162897/1000000)⟩, ⟨areaIndex (4,5,9),true,(163929/500000)⟩, ⟨areaIndex (3,5,9),true,(162559/500000)⟩,
   ⟨areaIndex (3,5,7),true,(291891/1000000)⟩, ⟨areaIndex (0,8,9),true,(296561/1000000)⟩, ⟨areaIndex (0,4,9),true,(42661/100000)⟩,
   ⟨areaIndex (0,3,5),true,(155463/500000)⟩, ⟨areaIndex (0,7,8),true,(110561/1000000)⟩, ⟨areaIndex (1,5,8),true,(74399/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[79],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,9, false⟩,[56, 84, 97, 111, 51, 45],⟨areaIndex (4,6,9),false,(686929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[56, 31, 107, 6, 104, 79, 73],⟨areaIndex (4,7,8),true,(7049/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[54, 67, 102, 105, 115, 92, 91],⟨areaIndex (1,3,8),true,(219493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[55, 68, 103, 106, 113, 88, 20],⟨areaIndex (1,7,8),true,(9859/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[56, 69, 104, 107, 110, 77, 12],⟨areaIndex (3,7,8),true,(5163/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[57, 70, 105, 108, 110, 76, 12],⟨areaIndex (3,8,9),true,(168839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[56, 67, 102, 24, 37, 80, 77],⟨areaIndex (3,4,7),true,(4049/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[57, 68, 103, 25, 17, 13],⟨areaIndex (4,7,9),true,(118819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[57, 1, 93, 96, 120, 19, 112],⟨areaIndex (0,5,7),true,(85907/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[58, 2, 94, 97, 58],⟨areaIndex (1,3,7),false,(282403/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(282403/1000000)⟩, ⟨areaIndex (0,5,7),true,(85907/500000)⟩, ⟨areaIndex (4,7,9),true,(118819/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4049/40000)⟩, ⟨areaIndex (3,8,9),true,(168839/1000000)⟩, ⟨areaIndex (3,7,8),true,(5163/40000)⟩,
   ⟨areaIndex (1,7,8),true,(9859/62500)⟩, ⟨areaIndex (1,3,8),true,(219493/500000)⟩, ⟨areaIndex (4,7,8),true,(7049/62500)⟩,
   ⟨areaIndex (4,6,9),false,(686929/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[59, 3, 95, 98, 58, 84],⟨areaIndex (3,5,7),false,(579663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[59, 19, 28, 99, 14, 93],⟨areaIndex (2,3,7),true,(14311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[60, 81, 25, 9, 15, 94],⟨areaIndex (2,3,8),true,(17257/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[58, 5, 39, 98, 17, 116, 22],⟨areaIndex (0,7,8),true,(132303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[58, 72, 40, 10, 104, 86, 85],⟨areaIndex (3,4,7),true,(58289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[16, 84, 42, 2, 98, 57],⟨areaIndex (2,4,8),false,(64891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[17, 85, 43, 3, 16, 57],⟨areaIndex (3,4,8),false,(248101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[1, 15, 92, 96, 17, 0],⟨areaIndex (3,4,7),false,(253847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[7, 80, 13, 87, 131, 130, 128],⟨areaIndex (0,1,8),true,(3426/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[8, 81, 14, 88, 67, 9],⟨areaIndex (1,3,8),false,(177781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[9, 82, 15, 89, 102, 39],⟨areaIndex (2,5,8),true,(137987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[10, 83, 16, 90, 62, 3],⟨areaIndex (3,4,8),false,(217651/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(217651/1000000)⟩, ⟨areaIndex (2,5,8),true,(137987/1000000)⟩, ⟨areaIndex (1,3,8),false,(177781/250000)⟩,
   ⟨areaIndex (0,1,8),true,(3426/15625)⟩, ⟨areaIndex (3,4,7),false,(253847/1000000)⟩, ⟨areaIndex (3,4,8),false,(248101/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(64891/100000)⟩, ⟨areaIndex (3,4,7),true,(58289/500000)⟩, ⟨areaIndex (0,7,8),true,(132303/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(17257/50000)⟩, ⟨areaIndex (2,3,7),true,(14311/125000)⟩, ⟨areaIndex (3,5,7),false,(579663/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[21, 81, 14, 86, 116, 115, 113],⟨areaIndex (1,2,7),true,(118181/1000000)⟩⟩, .regular ⟨.polynomial 0,[19, 85],⟨areaIndex (1,3,5),true,(378797/500000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 120, 16],⟨areaIndex (0,4,9),true,(222301/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 121, 83],⟨areaIndex (0,8,9),true,(318303/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 111, 105],⟨areaIndex (1,2,4),true,(304181/1000000)⟩⟩, .regular ⟨.polynomial 2,[115, 112, 12],⟨areaIndex (1,3,4),true,(151289/500000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 7, 97],⟨areaIndex (2,3,8),false,(676013/1000000)⟩⟩, .regular ⟨.polynomial 42,[108, 104, 27],⟨areaIndex (2,4,8),true,(9337/31250)⟩⟩,
   .regular ⟨.polynomial 43,[99, 25, 92],⟨areaIndex (3,5,7),true,(12603/40000)⟩⟩, .regular ⟨.polynomial 44,[100, 25, 91],⟨areaIndex (3,5,9),true,(354839/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[97, 30, 94],⟨areaIndex (4,5,7),true,(9337/31250)⟩⟩, .regular ⟨.polynomial 46,[115, 108, 21, 12, 4],⟨areaIndex (2,5,7),true,(31267/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(31267/250000)⟩, ⟨areaIndex (4,5,7),true,(9337/31250)⟩, ⟨areaIndex (3,5,9),true,(354839/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(12603/40000)⟩, ⟨areaIndex (2,4,8),true,(9337/31250)⟩, ⟨areaIndex (2,3,8),false,(676013/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(151289/500000)⟩, ⟨areaIndex (1,2,4),true,(304181/1000000)⟩, ⟨areaIndex (0,8,9),true,(318303/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(222301/500000)⟩, ⟨areaIndex (1,3,5),true,(378797/500000)⟩, ⟨areaIndex (1,2,7),true,(118181/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[147, 108, 45, 6, 82],⟨areaIndex (0,3,4),true,(161791/1000000)⟩⟩, .regular ⟨.polynomial 7,[38, 4, 123, 117, 83],⟨areaIndex (2,3,7),true,(29503/250000)⟩⟩,
   .regular ⟨.polynomial 47,[118, 98, 2, 105, 25],⟨areaIndex (2,5,8),true,(138669/1000000)⟩⟩, .regular ⟨.polynomial 11,[147, 98, 133, 54, 73],⟨areaIndex (1,7,9),true,(4993/40000)⟩⟩,
   .regular ⟨.polynomial 12,[53, 99, 134, 5, 74],⟨areaIndex (4,7,9),true,(3819/31250)⟩⟩, .regular ⟨.polynomial 16,[108, 14, 99, 4, 7, 142, 91],⟨areaIndex (3,8,9),true,(174351/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 140, 114, 21, 16, 143, 86],⟨areaIndex (0,3,8),true,(137041/1000000)⟩⟩, .regular ⟨.polynomial 18,[103, 44, 116, 17, 4, 129, 21],⟨areaIndex (2,5,7),true,(136699/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 56, 104, 14, 111, 127, 88],⟨areaIndex (3,7,8),true,(64991/500000)⟩⟩, .regular ⟨.polynomial 20,[123, 153, 147, 20, 45, 128, 97],⟨areaIndex (1,5,7),true,(144389/500000)⟩⟩,
   .regular ⟨.polynomial 21,[147, 12, 18, 118, 19, 113, 97],⟨areaIndex (4,8,9),true,(176031/1000000)⟩⟩, .regular ⟨.polynomial 22,[158, 12, 56, 130, 157, 30, 93],⟨areaIndex (0,4,7),true,(252053/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(252053/1000000)⟩, ⟨areaIndex (4,8,9),true,(176031/1000000)⟩, ⟨areaIndex (1,5,7),true,(144389/500000)⟩,
   ⟨areaIndex (3,7,8),true,(64991/500000)⟩, ⟨areaIndex (2,5,7),true,(136699/1000000)⟩, ⟨areaIndex (0,3,8),true,(137041/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(174351/1000000)⟩, ⟨areaIndex (4,7,9),true,(3819/31250)⟩, ⟨areaIndex (1,7,9),true,(4993/40000)⟩,
   ⟨areaIndex (2,5,8),true,(138669/1000000)⟩, ⟨areaIndex (2,3,7),true,(29503/250000)⟩, ⟨areaIndex (0,3,4),true,(161791/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[18, 108, 131, 115, 134, 111, 28],⟨areaIndex (1,5,8),true,(44749/250000)⟩⟩, .regular ⟨.polynomial 49,[156, 109, 58, 122, 49, 4, 48],⟨areaIndex (0,7,8),true,(67577/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 148, 117],⟨areaIndex (0,3,5),true,(323041/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 145, 10],⟨areaIndex (0,4,9),true,(467261/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 146, 108],⟨areaIndex (0,8,9),true,(160577/500000)⟩⟩, .regular ⟨.polynomial 50,[99, 4, 120],⟨areaIndex (1,3,8),false,(88551/125000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 9, 114],⟨areaIndex (3,5,7),true,(157991/500000)⟩⟩, .regular ⟨.polynomial 30,[122, 13, 113],⟨areaIndex (3,5,9),true,(360351/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[119, 9, 114],⟨areaIndex (4,5,9),true,(362031/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [28, 104] ⟨areaIndex (1,2,3),true,(162459/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[111, 20, 162, 61, 159, 26, 128],⟨areaIndex (4,7,8),true,(114889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[109, 122, 157, 160, 170, 29, 33],⟨areaIndex (1,3,8),true,(456107/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(456107/1000000)⟩, ⟨areaIndex (4,7,8),true,(114889/1000000)⟩, ⟨areaIndex (1,2,3),true,(162459/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(362031/1000000)⟩, ⟨areaIndex (3,5,9),true,(360351/1000000)⟩, ⟨areaIndex (3,5,7),true,(157991/500000)⟩,
   ⟨areaIndex (1,3,8),false,(88551/125000)⟩, ⟨areaIndex (0,8,9),true,(160577/500000)⟩, ⟨areaIndex (0,4,9),true,(467261/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(323041/1000000)⟩, ⟨areaIndex (0,7,8),true,(67577/500000)⟩, ⟨areaIndex (1,5,8),true,(44749/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[110, 123, 158, 161, 168, 143, 14],⟨areaIndex (1,7,8),true,(20281/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[111, 124, 159, 162, 165, 44, 6],⟨areaIndex (3,7,8),true,(137721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[110, 121, 156, 51, 10, 5],⟨areaIndex (4,7,9),true,(130603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[110, 46, 146, 149, 173, 12, 165],⟨areaIndex (0,5,7),true,(87089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[110, 131, 15, 4, 6, 144],⟨areaIndex (2,3,8),true,(179663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[108, 2, 25, 148, 44, 166, 12],⟨areaIndex (0,7,8),true,(144641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[108, 122, 26, 5, 36, 136, 135],⟨areaIndex (3,4,7),true,(119567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[66, 134, 28, 2, 148, 107],⟨areaIndex (2,4,8),false,(314341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[108, 131, 29, 36, 147, 137, 12],⟨areaIndex (3,8,9),true,(184729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[1, 10, 142, 146, 67, 45],⟨areaIndex (3,4,7),false,(49533/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[57, 130, 8, 137, 150, 26],⟨areaIndex (2,5,8),true,(28107/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[58, 131, 9, 138, 110, 1],⟨areaIndex (3,4,8),false,(216659/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(216659/1000000)⟩, ⟨areaIndex (2,5,8),true,(28107/200000)⟩, ⟨areaIndex (3,4,7),false,(49533/200000)⟩,
   ⟨areaIndex (3,8,9),true,(184729/1000000)⟩, ⟨areaIndex (2,4,8),false,(314341/500000)⟩, ⟨areaIndex (3,4,7),true,(119567/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(144641/1000000)⟩, ⟨areaIndex (2,3,8),true,(179663/500000)⟩, ⟨areaIndex (0,5,7),true,(87089/500000)⟩,
   ⟨areaIndex (4,7,9),true,(130603/1000000)⟩, ⟨areaIndex (3,7,8),true,(137721/1000000)⟩, ⟨areaIndex (1,7,8),true,(20281/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[69, 129, 9, 134, 43, 163, 161],⟨areaIndex (1,2,7),true,(12159/100000)⟩⟩, .regular ⟨.polynomial 0,[12, 133],⟨areaIndex (1,3,5),true,(381049/500000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 168, 11],⟨areaIndex (0,4,9),true,(59457/125000)⟩⟩, .regular ⟨.polynomial 39,[9, 169, 131],⟨areaIndex (0,8,9),true,(330641/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 159, 153],⟨areaIndex (1,2,4),true,(30759/100000)⟩⟩, .regular ⟨.polynomial 2,[163, 160, 10],⟨areaIndex (1,3,4),true,(305567/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[77, 7, 145],⟨areaIndex (2,3,8),false,(134693/200000)⟩⟩, .regular ⟨.polynomial 42,[156, 152, 20],⟨areaIndex (2,4,8),true,(300889/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[147, 18, 140],⟨areaIndex (3,5,7),true,(323721/1000000)⟩⟩, .regular ⟨.polynomial 44,[148, 12, 139],⟨areaIndex (3,5,9),true,(370729/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[145, 23, 142],⟨areaIndex (4,5,7),true,(300889/1000000)⟩⟩, .regular ⟨.polynomial 7,[25, 2, 169, 163, 129],⟨areaIndex (2,3,7),true,(61883/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(61883/500000)⟩, ⟨areaIndex (4,5,7),true,(300889/1000000)⟩, ⟨areaIndex (3,5,9),true,(370729/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(323721/1000000)⟩, ⟨areaIndex (2,4,8),true,(300889/1000000)⟩, ⟨areaIndex (2,3,8),false,(134693/200000)⟩,
   ⟨areaIndex (1,3,4),true,(305567/1000000)⟩, ⟨areaIndex (1,2,4),true,(30759/100000)⟩, ⟨areaIndex (0,8,9),true,(330641/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(59457/125000)⟩, ⟨areaIndex (1,3,5),true,(381049/500000)⟩, ⟨areaIndex (1,2,7),true,(12159/100000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[26, 2, 10, 163, 83],⟨areaIndex (1,3,9),true,(72273/500000)⟩⟩, .regular ⟨.polynomial 52,[25, 3, 0, 152, 131],⟨areaIndex (3,8,9),true,(186183/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[194, 145, 180, 40, 120],⟨areaIndex (1,7,9),true,(130533/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 146, 181, 30, 135],⟨areaIndex (4,7,9),true,(5277/40000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 186, 160, 67, 14, 189, 132],⟨areaIndex (0,3,8),true,(137843/1000000)⟩⟩, .regular ⟨.polynomial 18,[149, 31, 162, 15, 18, 175, 35],⟨areaIndex (2,5,7),true,(5593/40000)⟩⟩,
   .regular ⟨.polynomial 20,[168, 198, 192, 17, 90, 173, 142],⟨areaIndex (1,5,7),true,(57973/200000)⟩⟩, .regular ⟨.polynomial 21,[192, 9, 15, 163, 16, 158, 142],⟨areaIndex (4,8,9),true,(185367/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[203, 9, 41, 175, 202, 25, 138],⟨areaIndex (0,4,7),true,(3984/15625)⟩⟩, .regular ⟨.polynomial 24,[15, 153, 176, 160, 179, 156, 23],⟨areaIndex (1,5,8),true,(92293/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 192, 161],⟨areaIndex (0,3,5),true,(323843/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 189, 7],⟨areaIndex (0,4,9),true,(479901/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(479901/1000000)⟩, ⟨areaIndex (0,3,5),true,(323843/1000000)⟩, ⟨areaIndex (1,5,8),true,(92293/500000)⟩,
   ⟨areaIndex (0,4,7),true,(3984/15625)⟩, ⟨areaIndex (4,8,9),true,(185367/1000000)⟩, ⟨areaIndex (1,5,7),true,(57973/200000)⟩,
   ⟨areaIndex (2,5,7),true,(5593/40000)⟩, ⟨areaIndex (0,3,8),true,(137843/1000000)⟩, ⟨areaIndex (4,7,9),true,(5277/40000)⟩,
   ⟨areaIndex (1,7,9),true,(130533/1000000)⟩, ⟨areaIndex (3,8,9),true,(186183/1000000)⟩, ⟨areaIndex (1,3,9),true,(72273/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 50,[142, 2, 163],⟨areaIndex (1,3,8),false,(351409/500000)⟩⟩, .regular ⟨.polynomial 30,[164, 11, 155],⟨areaIndex (3,5,9),true,(372183/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[161, 6, 156],⟨areaIndex (4,5,9),true,(371367/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [22, 146] ⟨areaIndex (1,2,3),true,(4107/25000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[153, 16, 204, 103, 201, 20, 170],⟨areaIndex (4,7,8),true,(14389/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[151, 164, 199, 202, 212, 23, 27],⟨areaIndex (1,3,8),true,(458829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[152, 165, 200, 203, 210, 185, 11],⟨areaIndex (1,7,8),true,(32489/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[153, 166, 201, 204, 207, 36, 22],⟨areaIndex (3,7,8),true,(139667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[152, 163, 198, 40, 8, 5],⟨areaIndex (4,7,9),true,(8379/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[152, 38, 188, 191, 215, 10, 207],⟨areaIndex (0,5,7),true,(87167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[152, 25, 15, 192, 6, 186],⟨areaIndex (2,3,7),true,(7773/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[150, 2, 20, 190, 86, 208, 31],⟨areaIndex (0,7,8),true,(9153/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(9153/62500)⟩, ⟨areaIndex (2,3,7),true,(7773/62500)⟩, ⟨areaIndex (0,5,7),true,(87167/500000)⟩,
   ⟨areaIndex (4,7,9),true,(8379/62500)⟩, ⟨areaIndex (3,7,8),true,(139667/1000000)⟩, ⟨areaIndex (1,7,8),true,(32489/200000)⟩,
   ⟨areaIndex (1,3,8),true,(458829/1000000)⟩, ⟨areaIndex (4,7,8),true,(14389/125000)⟩, ⟨areaIndex (1,2,3),true,(4107/25000)⟩,
   ⟨areaIndex (4,5,9),true,(371367/1000000)⟩, ⟨areaIndex (3,5,9),true,(372183/1000000)⟩, ⟨areaIndex (1,3,8),false,(351409/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[150, 164, 21, 5, 30, 178, 177],⟨areaIndex (3,4,7),true,(59973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[30, 5, 182, 2, 107, 37],⟨areaIndex (3,4,7),false,(123623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[150, 173, 39, 30, 189, 179, 12],⟨areaIndex (3,8,9),true,(189463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[98, 171, 7, 178, 191, 21],⟨areaIndex (2,5,8),true,(35259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[99, 172, 8, 179, 151, 2],⟨areaIndex (3,4,8),false,(13537/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[110, 170, 8, 175, 36, 204, 202],⟨areaIndex (1,2,7),true,(30513/250000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 174],⟨areaIndex (1,3,5),true,(152459/200000)⟩⟩, .regular ⟨.polynomial 38,[22, 209, 10],⟨areaIndex (0,4,9),true,(12051/25000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 210, 172],⟨areaIndex (0,8,9),true,(10389/31250)⟩⟩, .regular ⟨.polynomial 40,[3, 200, 194],⟨areaIndex (1,2,4),true,(77013/250000)⟩⟩,
   .regular ⟨.polynomial 2,[204, 201, 9],⟨areaIndex (1,3,4),true,(152973/500000)⟩⟩, .regular ⟨.polynomial 41,[118, 7, 186],⟨areaIndex (2,3,8),false,(168241/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(168241/250000)⟩, ⟨areaIndex (1,3,4),true,(152973/500000)⟩, ⟨areaIndex (1,2,4),true,(77013/250000)⟩,
   ⟨areaIndex (0,8,9),true,(10389/31250)⟩, ⟨areaIndex (0,4,9),true,(12051/25000)⟩, ⟨areaIndex (1,3,5),true,(152459/200000)⟩,
   ⟨areaIndex (1,2,7),true,(30513/250000)⟩, ⟨areaIndex (3,4,8),false,(13537/62500)⟩, ⟨areaIndex (2,5,8),true,(35259/250000)⟩,
   ⟨areaIndex (3,8,9),true,(189463/1000000)⟩, ⟨areaIndex (3,4,7),false,(123623/500000)⟩, ⟨areaIndex (3,4,7),true,(59973/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 42,[197, 193, 19],⟨areaIndex (2,4,8),true,(37639/125000)⟩⟩, .regular ⟨.polynomial 43,[188, 17, 181],⟨areaIndex (3,5,7),true,(325667/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[189, 11, 180],⟨areaIndex (3,5,9),true,(375463/1000000)⟩⟩, .regular ⟨.polynomial 45,[186, 22, 183],⟨areaIndex (4,5,7),true,(37639/125000)⟩⟩,
   .regular ⟨.polynomial 7,[24, 2, 210, 204, 170],⟨areaIndex (2,3,7),true,(62347/500000)⟩⟩, .regular ⟨.polynomial 51,[25, 2, 10, 204, 124],⟨areaIndex (1,3,9),true,(18271/125000)⟩⟩,
   .regular ⟨.polynomial 52,[24, 3, 0, 193, 172],⟨areaIndex (3,8,9),true,(94791/500000)⟩⟩, .regular ⟨.polynomial 11,[235, 186, 221, 36, 161],⟨areaIndex (1,7,9),true,(65391/500000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 187, 222, 29, 176],⟨areaIndex (4,7,9),true,(134401/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 227, 201, 108, 14, 230, 173],⟨areaIndex (0,3,8),true,(27581/200000)⟩⟩,
   .regular ⟨.polynomial 18,[190, 30, 203, 15, 18, 216, 33],⟨areaIndex (2,5,7),true,(141271/1000000)⟩⟩, .regular ⟨.polynomial 20,[209, 239, 233, 17, 131, 214, 183],⟨areaIndex (1,5,7),true,(290013/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(290013/1000000)⟩, ⟨areaIndex (2,5,7),true,(141271/1000000)⟩, ⟨areaIndex (0,3,8),true,(27581/200000)⟩,
   ⟨areaIndex (4,7,9),true,(134401/1000000)⟩, ⟨areaIndex (1,7,9),true,(65391/500000)⟩, ⟨areaIndex (3,8,9),true,(94791/500000)⟩,
   ⟨areaIndex (1,3,9),true,(18271/125000)⟩, ⟨areaIndex (2,3,7),true,(62347/500000)⟩, ⟨areaIndex (4,5,7),true,(37639/125000)⟩,
   ⟨areaIndex (3,5,9),true,(375463/1000000)⟩, ⟨areaIndex (3,5,7),true,(325667/1000000)⟩, ⟨areaIndex (2,4,8),true,(37639/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[233, 9, 15, 204, 16, 199, 183],⟨areaIndex (4,8,9),true,(187403/1000000)⟩⟩, .regular ⟨.polynomial 22,[244, 9, 38, 216, 243, 24, 179],⟨areaIndex (0,4,7),true,(127623/500000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 194, 217, 201, 220, 197, 24],⟨areaIndex (1,5,8),true,(92521/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 233, 202],⟨areaIndex (0,3,5),true,(64781/200000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 230, 7],⟨areaIndex (0,4,9),true,(482647/1000000)⟩⟩, .regular ⟨.polynomial 50,[183, 2, 204],⟨areaIndex (1,3,8),false,(351181/500000)⟩⟩,
   .regular ⟨.polynomial 30,[205, 11, 196],⟨areaIndex (3,5,9),true,(187791/500000)⟩⟩, .regular ⟨.polynomial 31,[202, 6, 197],⟨areaIndex (4,5,9),true,(373403/1000000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [22, 187] ⟨areaIndex (1,2,3),true,(82263/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[194, 16, 245, 144, 242, 20, 211],⟨areaIndex (4,7,8),true,(1799/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[192, 205, 240, 243, 250, 225, 10],⟨areaIndex (1,7,8),true,(20309/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[193, 206, 241, 244, 247, 34, 21],⟨areaIndex (3,7,8),true,(140089/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(140089/1000000)⟩, ⟨areaIndex (1,7,8),true,(20309/125000)⟩, ⟨areaIndex (4,7,8),true,(1799/15625)⟩,
   ⟨areaIndex (1,2,3),true,(82263/500000)⟩, ⟨areaIndex (4,5,9),true,(373403/1000000)⟩, ⟨areaIndex (3,5,9),true,(187791/500000)⟩,
   ⟨areaIndex (1,3,8),false,(351181/500000)⟩, ⟨areaIndex (0,4,9),true,(482647/1000000)⟩, ⟨areaIndex (0,3,5),true,(64781/200000)⟩,
   ⟨areaIndex (1,5,8),true,(92521/500000)⟩, ⟨areaIndex (0,4,7),true,(127623/500000)⟩, ⟨areaIndex (4,8,9),true,(187403/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[192, 203, 238, 38, 7, 4],⟨areaIndex (4,7,9),true,(134817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[192, 36, 228, 231, 255, 9, 247],⟨areaIndex (0,5,7),true,(87173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[192, 24, 14, 232, 5, 226],⟨areaIndex (2,3,7),true,(4991/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[190, 2, 19, 230, 126, 248, 30],⟨areaIndex (0,7,8),true,(18351/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[190, 204, 20, 5, 29, 218, 217],⟨areaIndex (3,4,7),true,(59997/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[29, 5, 222, 2, 147, 36],⟨areaIndex (3,4,7),false,(7723/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[190, 213, 38, 29, 229, 219, 11],⟨areaIndex (3,8,9),true,(19071/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[138, 211, 7, 218, 231, 20],⟨areaIndex (2,5,8),true,(35317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[139, 212, 8, 219, 191, 2],⟨areaIndex (3,4,8),false,(108287/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[150, 210, 8, 215, 35, 244, 242],⟨areaIndex (1,2,7),true,(61057/500000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 214],⟨areaIndex (1,3,5),true,(381161/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 249, 10],⟨areaIndex (0,4,9),true,(483063/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(483063/1000000)⟩, ⟨areaIndex (1,3,5),true,(381161/500000)⟩, ⟨areaIndex (1,2,7),true,(61057/500000)⟩,
   ⟨areaIndex (3,4,8),false,(108287/500000)⟩, ⟨areaIndex (2,5,8),true,(35317/250000)⟩, ⟨areaIndex (3,8,9),true,(19071/100000)⟩,
   ⟨areaIndex (3,4,7),false,(7723/31250)⟩, ⟨areaIndex (3,4,7),true,(59997/500000)⟩, ⟨areaIndex (0,7,8),true,(18351/125000)⟩,
   ⟨areaIndex (2,3,7),true,(4991/40000)⟩, ⟨areaIndex (0,5,7),true,(87173/500000)⟩, ⟨areaIndex (4,7,9),true,(134817/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 39,[8, 250, 212],⟨areaIndex (0,8,9),true,(41601/125000)⟩⟩, .regular ⟨.polynomial 40,[3, 240, 234],⟨areaIndex (1,2,4),true,(154057/500000)⟩⟩,
   .regular ⟨.polynomial 2,[244, 241, 9],⟨areaIndex (1,3,4),true,(152997/500000)⟩⟩, .regular ⟨.polynomial 41,[158, 7, 226],⟨areaIndex (2,3,8),false,(168183/250000)⟩⟩,
   .regular ⟨.polynomial 42,[237, 233, 18],⟨areaIndex (2,4,8),true,(18821/62500)⟩⟩, .regular ⟨.polynomial 43,[228, 17, 221],⟨areaIndex (3,5,7),true,(326089/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[229, 11, 220],⟨areaIndex (3,5,9),true,(37671/100000)⟩⟩, .regular ⟨.polynomial 45,[226, 21, 223],⟨areaIndex (4,5,7),true,(18821/62500)⟩⟩,
   .regular ⟨.polynomial 7,[23, 2, 250, 244, 210],⟨areaIndex (2,3,7),true,(62423/500000)⟩⟩, .regular ⟨.polynomial 11,[273, 224, 259, 33, 199],⟨areaIndex (1,7,9),true,(2044/15625)⟩⟩,
   .regular ⟨.polynomial 53,[10, 225, 260, 26, 214],⟨areaIndex (4,7,9),true,(134883/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 265, 239, 146, 12, 268, 211],⟨areaIndex (0,3,8),true,(137913/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(137913/1000000)⟩, ⟨areaIndex (4,7,9),true,(134883/1000000)⟩, ⟨areaIndex (1,7,9),true,(2044/15625)⟩,
   ⟨areaIndex (2,3,7),true,(62423/500000)⟩, ⟨areaIndex (4,5,7),true,(18821/62500)⟩, ⟨areaIndex (3,5,9),true,(37671/100000)⟩,
   ⟨areaIndex (3,5,7),true,(326089/1000000)⟩, ⟨areaIndex (2,4,8),true,(18821/62500)⟩, ⟨areaIndex (2,3,8),false,(168183/250000)⟩,
   ⟨areaIndex (1,3,4),true,(152997/500000)⟩, ⟨areaIndex (1,2,4),true,(154057/500000)⟩, ⟨areaIndex (0,8,9),true,(41601/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 18,[228, 27, 241, 13, 16, 254, 30],⟨areaIndex (2,5,7),true,(141429/1000000)⟩⟩, .regular ⟨.polynomial 20,[247, 277, 271, 15, 169, 252, 221],⟨areaIndex (1,5,7),true,(18127/62500)⟩⟩,
   .regular ⟨.polynomial 21,[271, 7, 13, 242, 14, 237, 221],⟨areaIndex (4,8,9),true,(187817/1000000)⟩⟩, .regular ⟨.polynomial 22,[282, 7, 35, 254, 281, 22, 217],⟨areaIndex (0,4,7),true,(255273/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 232, 255, 239, 258, 235, 22],⟨areaIndex (1,5,8),true,(92571/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 271, 240],⟨areaIndex (0,3,5),true,(323913/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 268, 7],⟨areaIndex (0,4,9),true,(120789/250000)⟩⟩, .regular ⟨.polynomial 50,[221, 2, 242],⟨areaIndex (1,3,8),false,(351131/500000)⟩⟩,
   .regular ⟨.polynomial 31,[239, 5, 234],⟨areaIndex (4,5,9),true,(373817/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [19, 224] ⟨areaIndex (1,2,3),true,(164559/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[231, 13, 282, 181, 279, 17, 248],⟨areaIndex (4,7,8),true,(115139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[229, 242, 277, 280, 287, 262, 9],⟨areaIndex (1,7,8),true,(6499/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6499/40000)⟩, ⟨areaIndex (4,7,8),true,(115139/1000000)⟩, ⟨areaIndex (1,2,3),true,(164559/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(373817/1000000)⟩, ⟨areaIndex (1,3,8),false,(351131/500000)⟩, ⟨areaIndex (0,4,9),true,(120789/250000)⟩,
   ⟨areaIndex (0,3,5),true,(323913/1000000)⟩, ⟨areaIndex (1,5,8),true,(92571/500000)⟩, ⟨areaIndex (0,4,7),true,(255273/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(187817/1000000)⟩, ⟨areaIndex (1,5,7),true,(18127/62500)⟩, ⟨areaIndex (2,5,7),true,(141429/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[230, 243, 278, 281, 284, 31, 18],⟨areaIndex (3,7,8),true,(70087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[229, 240, 275, 35, 6, 4],⟨areaIndex (4,7,9),true,(134963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[229, 33, 265, 268, 292, 8, 284],⟨areaIndex (0,5,7),true,(43587/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[229, 21, 13, 269, 5, 263],⟨areaIndex (2,3,7),true,(124857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[227, 2, 18, 267, 163, 285, 27],⟨areaIndex (0,7,8),true,(146879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[227, 241, 19, 5, 26, 255, 254],⟨areaIndex (3,4,7),true,(3/25)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[26, 5, 259, 2, 184, 33],⟨areaIndex (3,4,7),false,(247101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[227, 250, 35, 26, 266, 256, 24],⟨areaIndex (3,8,9),true,(47777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[175, 248, 7, 255, 268, 19],⟨areaIndex (2,5,8),true,(70647/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[186, 246, 7, 251, 31, 280, 278],⟨areaIndex (1,2,7),true,(122123/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 250],⟨areaIndex (1,3,5),true,(30493/40000)⟩⟩, .regular ⟨.polynomial 38,[19, 285, 9],⟨areaIndex (0,4,9),true,(120809/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(120809/250000)⟩, ⟨areaIndex (1,3,5),true,(30493/40000)⟩, ⟨areaIndex (1,2,7),true,(122123/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(70647/500000)⟩, ⟨areaIndex (3,8,9),true,(47777/250000)⟩, ⟨areaIndex (3,4,7),false,(247101/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3/25)⟩, ⟨areaIndex (0,7,8),true,(146879/1000000)⟩, ⟨areaIndex (2,3,7),true,(124857/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(43587/250000)⟩, ⟨areaIndex (4,7,9),true,(134963/1000000)⟩, ⟨areaIndex (3,7,8),true,(70087/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 1,[9, 286, 251],⟨areaIndex (0,5,9),true,(90087/250000)⟩⟩, .regular ⟨.polynomial 39,[8, 287, 249],⟨areaIndex (0,8,9),true,(332879/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 277, 271],⟨areaIndex (1,2,4),true,(308123/1000000)⟩⟩, .regular ⟨.polynomial 2,[281, 278, 9],⟨areaIndex (1,3,4),true,(153/500)⟩⟩,
   .regular ⟨.polynomial 42,[273, 269, 17],⟨areaIndex (2,4,8),true,(301139/1000000)⟩⟩, .regular ⟨.polynomial 43,[264, 16, 257],⟨areaIndex (3,5,7),true,(163087/500000)⟩⟩,
   .regular ⟨.polynomial 44,[265, 10, 256],⟨areaIndex (3,5,9),true,(94277/250000)⟩⟩, .regular ⟨.polynomial 45,[262, 20, 259],⟨areaIndex (4,5,7),true,(301139/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[308, 259, 294, 30, 234],⟨areaIndex (1,7,9),true,(130821/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 260, 295, 24, 249],⟨areaIndex (4,7,9),true,(5399/40000)⟩⟩,
   .regular ⟨.polynomial 18,[262, 24, 275, 11, 13, 288, 26],⟨areaIndex (2,5,7),true,(141457/1000000)⟩⟩, .regular ⟨.polynomial 20,[281, 311, 305, 13, 203, 286, 255],⟨areaIndex (1,5,7),true,(58007/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(58007/200000)⟩, ⟨areaIndex (2,5,7),true,(141457/1000000)⟩, ⟨areaIndex (4,7,9),true,(5399/40000)⟩,
   ⟨areaIndex (1,7,9),true,(130821/1000000)⟩, ⟨areaIndex (4,5,7),true,(301139/1000000)⟩, ⟨areaIndex (3,5,9),true,(94277/250000)⟩,
   ⟨areaIndex (3,5,7),true,(163087/500000)⟩, ⟨areaIndex (2,4,8),true,(301139/1000000)⟩, ⟨areaIndex (1,3,4),true,(153/500)⟩,
   ⟨areaIndex (1,2,4),true,(308123/1000000)⟩, ⟨areaIndex (0,8,9),true,(332879/1000000)⟩, ⟨areaIndex (0,5,9),true,(90087/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[305, 5, 10, 276, 12, 271, 255],⟨areaIndex (4,8,9),true,(93959/500000)⟩⟩, .regular ⟨.polynomial 22,[316, 5, 31, 288, 315, 19, 251],⟨areaIndex (0,4,7),true,(255277/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 266, 289, 273, 292, 269, 19],⟨areaIndex (1,5,8),true,(185171/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 301, 5],⟨areaIndex (0,4,9),true,(120813/250000)⟩⟩,
   .regular ⟨.polynomial 50,[254, 1, 275],⟨areaIndex (1,3,8),false,(702233/1000000)⟩⟩, .regular ⟨.polynomial 31,[272, 4, 267],⟨areaIndex (4,5,9),true,(186959/500000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [15, 257] ⟨areaIndex (1,2,3),true,(41141/250000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[261, 274, 309, 312, 319, 294, 7],⟨areaIndex (1,7,8),true,(40619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[262, 275, 310, 313, 316, 26, 14],⟨areaIndex (3,7,8),true,(140191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[261, 272, 307, 30, 5, 3],⟨areaIndex (4,7,9),true,(67497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[256, 270, 13, 2, 18, 284, 283],⟨areaIndex (3,4,7),true,(120001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[255, 278, 26, 18, 294, 284, 16],⟨areaIndex (3,8,9),true,(191247/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(191247/1000000)⟩, ⟨areaIndex (3,4,7),true,(120001/1000000)⟩, ⟨areaIndex (4,7,9),true,(67497/500000)⟩,
   ⟨areaIndex (3,7,8),true,(140191/1000000)⟩, ⟨areaIndex (1,7,8),true,(40619/250000)⟩, ⟨areaIndex (1,2,3),true,(41141/250000)⟩,
   ⟨areaIndex (4,5,9),true,(186959/500000)⟩, ⟨areaIndex (1,3,8),false,(702233/1000000)⟩, ⟨areaIndex (0,4,9),true,(120813/250000)⟩,
   ⟨areaIndex (1,5,8),true,(185171/1000000)⟩, ⟨areaIndex (0,4,7),true,(255277/1000000)⟩, ⟨areaIndex (4,8,9),true,(93959/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[203, 276, 3, 283, 296, 13],⟨areaIndex (2,5,8),true,(70649/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[214, 274, 3, 279, 22, 308, 306],⟨areaIndex (1,2,7),true,(30531/250000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 278],⟨areaIndex (1,3,5),true,(381163/500000)⟩⟩, .regular ⟨.polynomial 40,[1, 302, 296],⟨areaIndex (1,2,4),true,(77031/250000)⟩⟩,
   .regular ⟨.polynomial 2,[306, 303, 5],⟨areaIndex (1,3,4),true,(306001/1000000)⟩⟩, .regular ⟨.polynomial 43,[288, 8, 281],⟨areaIndex (3,5,7),true,(326191/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[289, 6, 280],⟨areaIndex (3,5,9),true,(377247/1000000)⟩⟩, .regular ⟨.polynomial 18,[283, 12, 296, 4, 6, 309, 14],⟨areaIndex (2,5,7),true,(28293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[274, 287, 322, 325, 335, 3, 5],⟨areaIndex (1,3,8),true,(459147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[275, 288, 323, 326, 329, 10, 3],⟨areaIndex (3,7,8),true,(70097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[266, 289, 9, 29, 305, 295, 3],⟨areaIndex (3,8,9),true,(38259/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[214, 287, 1, 294, 307, 3],⟨areaIndex (2,5,8),true,(141299/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(141299/1000000)⟩, ⟨areaIndex (3,8,9),true,(38259/200000)⟩, ⟨areaIndex (3,7,8),true,(70097/500000)⟩,
   ⟨areaIndex (1,3,8),true,(459147/1000000)⟩, ⟨areaIndex (2,5,7),true,(28293/200000)⟩, ⟨areaIndex (3,5,9),true,(377247/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(326191/1000000)⟩, ⟨areaIndex (1,3,4),true,(306001/1000000)⟩, ⟨areaIndex (1,2,4),true,(77031/250000)⟩,
   ⟨areaIndex (1,3,5),true,(381163/500000)⟩, ⟨areaIndex (1,2,7),true,(30531/250000)⟩, ⟨areaIndex (2,5,8),true,(70649/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 43,[295, 2, 288],⟨areaIndex (3,5,7),true,(163097/500000)⟩⟩, .regular ⟨.polynomial 44,[296, 2, 287],⟨areaIndex (3,5,9),true,(75459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[280, 293, 328, 331, 334, 15, 1],⟨areaIndex (3,7,8),true,(28039/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[271, 294, 3, 34, 310, 300, 1],⟨areaIndex (3,8,9),true,(191311/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[299, 1, 292],⟨areaIndex (3,5,7),true,(65239/200000)⟩⟩, .regular ⟨.polynomial 44,[300, 1, 291],⟨areaIndex (3,5,9),true,(377311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[274, 297, 6, 37, 313, 303, 0],⟨areaIndex (3,8,9),true,(191317/1000000)⟩⟩, .regular ⟨.polynomial 44,[302, 0, 293],⟨areaIndex (3,5,9),true,(377317/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(377317/1000000)⟩, ⟨areaIndex (3,8,9),true,(191317/1000000)⟩, ⟨areaIndex (3,5,9),true,(377311/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(65239/200000)⟩, ⟨areaIndex (3,8,9),true,(191311/1000000)⟩, ⟨areaIndex (3,7,8),true,(28039/200000)⟩,
   ⟨areaIndex (3,5,9),true,(75459/200000)⟩, ⟨areaIndex (3,5,7),true,(163097/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(90087/250000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(77031/250000)⟩, ⟨areaIndex (1,3,4),true,(306001/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(459147/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(65239/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(377317/1000000)⟩]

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
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhpStage1
