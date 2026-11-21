module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmHp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(277687/500000)), ((21139/200000),(285287/1000000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((458097/1000000),(721003/1000000)), ((89229/125000),(1)), ((106181/1000000),(53509/125000)), ((119863/1000000),(96767/125000)), ((116437/200000),(13504/15625)), ((212863/1000000),(629457/1000000)), ((368377/1000000),(137153/200000)), ((240751/500000),(872741/1000000)), ((420967/500000),(1)), ((119863/1000000),(52619/100000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (4,6,7) true, Bracket.fact (1,7,9) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,9) true, Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,8) false, Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(714421430907/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(18579827119/25000000000)⟩, ⟨areaIndex (2,4,9),false,(50214702433/100000000000)⟩,
   ⟨areaIndex (2,3,4),false,(534099649/1000000000)⟩, ⟨areaIndex (1,4,9),false,(426032519537/500000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(20413067479/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(634581417411/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(251091644319/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(458097/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(22328176529/62500000000)⟩, ⟨areaIndex (1,3,4),true,(79879647/250000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(61804874467/500000000000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(247702116891/500000000000)⟩,
   ⟨areaIndex (0,1,4),true,(73967480463/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (714421430907/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (18579827119/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (50214702433/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (534099649/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (426032519537/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (20413067479/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (634581417411/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (251091644319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (22328176529/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (79879647/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (61804874467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (247702116891/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (73967480463/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,4,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 1 2 5 6

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 8 0 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 9 1 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 9 1 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 9 2 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,5)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,4,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,7,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,5,6)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,7,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,2,5) 6

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 4 1 7 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 46, 15],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 39, 29],⟨areaIndex (1,2,4),true,(309609/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 40, 19],⟨areaIndex (1,8,9),false,(333033/500000)⟩⟩, .regular ⟨.polynomial 3,[43, 31, 41, 33, 11],⟨areaIndex (4,5,8),true,(9773/100000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 31, 41, 32, 12],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 5,[45, 31, 41, 35, 12],⟨areaIndex (4,5,6),true,(9773/100000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 20, 41, 29, 3],⟨areaIndex (2,5,9),true,(151843/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 20, 41, 2, 4],⟨areaIndex (4,7,9),true,(3537/31250)⟩⟩,
   .regular ⟨.polynomial 8,[52, 59, 34, 62, 44, 61, 19],⟨areaIndex (1,2,6),true,(135171/1000000)⟩⟩, .regular ⟨.polynomial 9,[24, 62, 55, 39, 56, 38, 11],⟨areaIndex (0,5,7),true,(2441/8000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 63, 55, 39, 56, 38, 12],⟨areaIndex (0,7,8),true,(160647/1000000)⟩⟩, .regular ⟨.polynomial 11,[26, 61, 57, 7, 58, 29, 10],⟨areaIndex (4,8,9),true,(23707/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(23707/200000)⟩, ⟨areaIndex (0,7,8),true,(160647/1000000)⟩, ⟨areaIndex (0,5,7),true,(2441/8000)⟩,
   ⟨areaIndex (1,2,6),true,(135171/1000000)⟩, ⟨areaIndex (4,7,9),true,(3537/31250)⟩, ⟨areaIndex (2,5,9),true,(151843/500000)⟩,
   ⟨areaIndex (4,5,6),true,(9773/100000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (4,5,8),true,(9773/100000)⟩,
   ⟨areaIndex (1,8,9),false,(333033/500000)⟩, ⟨areaIndex (1,2,4),true,(309609/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[10, 26, 40, 47, 50, 5, 12],⟨areaIndex (1,2,8),true,(170177/1000000)⟩⟩, .regular ⟨.polynomial 13,[52, 27, 31, 48, 51, 28, 13],⟨areaIndex (1,7,8),true,(69383/500000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 29, 43, 34, 45, 33, 15],⟨areaIndex (3,4,7),true,(52369/500000)⟩⟩, .regular ⟨.polynomial 15,[27, 67, 20],⟨areaIndex (0,1,3),false,(547263/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[66, 5, 34],⟨areaIndex (0,4,7),true,(346647/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 63, 30],⟨areaIndex (0,8,9),true,(346647/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 56, 46],⟨areaIndex (1,2,4),true,(356177/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 55, 45],⟨areaIndex (1,2,5),true,(321171/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 54, 33],⟨areaIndex (1,8,9),true,(162383/500000)⟩⟩, .regular ⟨.polynomial 21,[52, 50, 6],⟨areaIndex (2,3,4),true,(145369/500000)⟩⟩,
   .regular ⟨.polynomial 22,[54],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,4,5),false,(354631/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(354631/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,4),true,(145369/500000)⟩,
   ⟨areaIndex (1,8,9),true,(162383/500000)⟩, ⟨areaIndex (1,2,5),true,(321171/1000000)⟩, ⟨areaIndex (1,2,4),true,(356177/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(346647/1000000)⟩, ⟨areaIndex (0,4,7),true,(346647/1000000)⟩, ⟨areaIndex (0,1,3),false,(547263/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(52369/500000)⟩, ⟨areaIndex (1,7,8),true,(69383/500000)⟩, ⟨areaIndex (1,2,8),true,(170177/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[35, 18, 72, 75, 79, 5, 4],⟨areaIndex (1,2,6),true,(10313/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[35, 17, 71, 8, 80, 6, 67],⟨areaIndex (1,2,7),true,(15101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[36, 14, 8, 76, 81, 7, 68],⟨areaIndex (1,2,8),true,(196653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[36, 42, 73, 17, 81, 67, 31],⟨areaIndex (1,4,7),false,(618617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[36, 56, 66, 1, 70, 32],⟨areaIndex (1,8,9),false,(127331/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[37, 57, 67, 2, 35, 31],⟨areaIndex (2,8,9),false,(86141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[2, 48, 16, 68, 67, 22],⟨areaIndex (4,8,9),true,(30337/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[35, 0, 10, 69, 85, 80],⟨areaIndex (0,4,8),true,(6051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[3, 45, 66, 18, 73, 54, 53],⟨areaIndex (3,4,7),true,(15761/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[4, 46, 67, 19, 70, 2],⟨areaIndex (4,7,9),true,(59551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[37, 1, 63, 65, 10, 11],⟨areaIndex (4,5,7),false,(64443/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 48, 59, 60, 13, 57, 56],⟨areaIndex (3,4,7),true,(8481/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(8481/62500)⟩, ⟨areaIndex (4,5,7),false,(64443/125000)⟩, ⟨areaIndex (4,7,9),true,(59551/500000)⟩,
   ⟨areaIndex (3,4,7),true,(15761/125000)⟩, ⟨areaIndex (0,4,8),true,(6051/62500)⟩, ⟨areaIndex (4,8,9),true,(30337/250000)⟩,
   ⟨areaIndex (2,8,9),false,(86141/200000)⟩, ⟨areaIndex (1,8,9),false,(127331/200000)⟩, ⟨areaIndex (1,4,7),false,(618617/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(196653/1000000)⟩, ⟨areaIndex (1,2,7),true,(15101/125000)⟩, ⟨areaIndex (1,2,6),true,(10313/62500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 52, 54, 32, 17, 16, 10],⟨areaIndex (1,2,8),true,(19941/100000)⟩⟩, .regular ⟨.polynomial 1,[0, 75, 65],⟨areaIndex (1,2,4),true,(38541/100000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 74, 64],⟨areaIndex (1,2,5),true,(10969/31250)⟩⟩, .regular ⟨.polynomial 25,[70, 68, 3],⟨areaIndex (2,3,4),true,(10053/31250)⟩⟩,
   .regular ⟨.polynomial 26,[78, 6, 77, 58, 12],⟨areaIndex (4,8,9),true,(122237/1000000)⟩⟩, .regular ⟨.polynomial 7,[78, 54, 75, 0, 12],⟨areaIndex (4,7,9),true,(1863/15625)⟩⟩,
   .regular ⟨.polynomial 10,[55, 95, 24, 71, 88, 70, 44],⟨areaIndex (0,7,8),true,(6927/40000)⟩⟩, .regular ⟨.polynomial 27,[56, 5, 22, 72, 77, 71, 45],⟨areaIndex (1,7,8),true,(148751/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 1, 62],⟨areaIndex (0,4,7),true,(362991/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 91, 58],⟨areaIndex (0,8,9),true,(14367/40000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 80, 59],⟨areaIndex (1,8,9),true,(334751/1000000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(21197/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(21197/31250)⟩, ⟨areaIndex (1,8,9),true,(334751/1000000)⟩, ⟨areaIndex (0,8,9),true,(14367/40000)⟩,
   ⟨areaIndex (0,4,7),true,(362991/1000000)⟩, ⟨areaIndex (1,7,8),true,(148751/1000000)⟩, ⟨areaIndex (0,7,8),true,(6927/40000)⟩,
   ⟨areaIndex (4,7,9),true,(1863/15625)⟩, ⟨areaIndex (4,8,9),true,(122237/1000000)⟩, ⟨areaIndex (2,3,4),true,(10053/31250)⟩,
   ⟨areaIndex (1,2,5),true,(10969/31250)⟩, ⟨areaIndex (1,2,4),true,(38541/100000)⟩, ⟨areaIndex (1,2,8),true,(19941/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[59, 42, 96, 99, 103, 10, 9],⟨areaIndex (1,2,6),true,(34733/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[59, 7, 95, 4, 104, 11, 91],⟨areaIndex (1,2,7),true,(123897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[22, 68, 6, 88, 87, 8],⟨areaIndex (4,8,9),true,(122257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[55, 0, 4, 89, 105, 100],⟨areaIndex (0,4,8),true,(96973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[23, 65, 86, 8, 89, 1],⟨areaIndex (4,7,9),true,(23847/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[56, 17, 82, 84, 5, 30],⟨areaIndex (4,5,7),false,(61921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[24, 67, 78, 79, 14, 76, 75],⟨areaIndex (3,4,7),true,(142381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 71, 73, 51, 17, 16, 5],⟨areaIndex (1,2,8),true,(21563/100000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 94, 84],⟨areaIndex (1,2,4),true,(40163/100000)⟩⟩, .regular ⟨.polynomial 24,[8, 93, 83],⟨areaIndex (1,2,5),true,(71933/200000)⟩⟩,
   .regular ⟨.polynomial 25,[89, 87, 3],⟨areaIndex (2,3,4),true,(328381/1000000)⟩⟩, .regular ⟨.polynomial 10,[72, 112, 13, 88, 105, 87, 61],⟨areaIndex (0,7,8),true,(21937/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(21937/125000)⟩, ⟨areaIndex (2,3,4),true,(328381/1000000)⟩, ⟨areaIndex (1,2,5),true,(71933/200000)⟩,
   ⟨areaIndex (1,2,4),true,(40163/100000)⟩, ⟨areaIndex (1,2,8),true,(21563/100000)⟩, ⟨areaIndex (3,4,7),true,(142381/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(61921/125000)⟩, ⟨areaIndex (4,7,9),true,(23847/200000)⟩, ⟨areaIndex (0,4,8),true,(96973/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(122257/1000000)⟩, ⟨areaIndex (1,2,7),true,(123897/1000000)⟩, ⟨areaIndex (1,2,6),true,(34733/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[8, 0, 78],⟨areaIndex (0,4,7),true,(365469/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 107, 74],⟨areaIndex (0,8,9),true,(45187/125000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(671619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[74, 57, 111, 114, 118, 6, 5],⟨areaIndex (1,2,6),true,(177311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[74, 11, 110, 3, 119, 7, 106],⟨areaIndex (1,2,7),true,(125611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[68, 10, 94, 96, 2, 42],⟨areaIndex (4,5,7),false,(491011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[36, 79, 90, 91, 7, 88, 87],⟨areaIndex (3,4,7),true,(8989/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 83, 85, 63, 10, 9, 2],⟨areaIndex (1,2,8),true,(222221/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 106, 96],⟨areaIndex (1,2,4),true,(408221/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 105, 95],⟨areaIndex (1,2,5),true,(363311/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[101, 99, 3],⟨areaIndex (2,3,4),true,(10307/31250)⟩⟩, .regular ⟨.polynomial 10,[84, 124, 9, 100, 117, 99, 73],⟨areaIndex (0,7,8),true,(87963/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(87963/500000)⟩, ⟨areaIndex (2,3,4),true,(10307/31250)⟩, ⟨areaIndex (1,2,5),true,(363311/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(408221/1000000)⟩, ⟨areaIndex (1,2,8),true,(222221/1000000)⟩, ⟨areaIndex (3,4,7),true,(8989/62500)⟩,
   ⟨areaIndex (4,5,7),false,(491011/1000000)⟩, ⟨areaIndex (1,2,7),true,(125611/1000000)⟩, ⟨areaIndex (1,2,6),true,(177311/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(671619/1000000)⟩, ⟨areaIndex (0,8,9),true,(45187/125000)⟩, ⟨areaIndex (0,4,7),true,(365469/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[20, 0, 90],⟨areaIndex (0,4,7),true,(365899/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 119, 86],⟨areaIndex (0,8,9),true,(180963/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(20943/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[86, 69, 123, 126, 130, 6, 5],⟨areaIndex (1,2,6),true,(178811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[86, 23, 122, 3, 131, 7, 118],⟨areaIndex (1,2,7),true,(126307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[80, 10, 106, 108, 2, 54],⟨areaIndex (4,5,7),false,(49007/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[48, 91, 102, 103, 7, 100, 99],⟨areaIndex (3,4,7),true,(18017/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 95, 97, 75, 10, 9, 2],⟨areaIndex (1,2,8),true,(224781/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 118, 108],⟨areaIndex (1,2,4),true,(410781/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 117, 107],⟨areaIndex (1,2,5),true,(364811/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 111, 3],⟨areaIndex (2,3,4),true,(41267/125000)⟩⟩, .regular ⟨.polynomial 10,[96, 136, 9, 112, 129, 111, 85],⟨areaIndex (0,7,8),true,(35201/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(35201/200000)⟩, ⟨areaIndex (2,3,4),true,(41267/125000)⟩, ⟨areaIndex (1,2,5),true,(364811/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(410781/1000000)⟩, ⟨areaIndex (1,2,8),true,(224781/1000000)⟩, ⟨areaIndex (3,4,7),true,(18017/125000)⟩,
   ⟨areaIndex (4,5,7),false,(49007/100000)⟩, ⟨areaIndex (1,2,7),true,(126307/1000000)⟩, ⟨areaIndex (1,2,6),true,(178811/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(20943/31250)⟩, ⟨areaIndex (0,8,9),true,(180963/500000)⟩, ⟨areaIndex (0,4,7),true,(365899/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[32, 0, 102],⟨areaIndex (0,4,7),true,(182989/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 131, 98],⟨areaIndex (0,8,9),true,(72401/200000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(83733/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[98, 81, 135, 138, 142, 6, 5],⟨areaIndex (1,2,6),true,(89703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[98, 35, 134, 3, 143, 7, 130],⟨areaIndex (1,2,7),true,(63289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[92, 10, 118, 120, 2, 66],⟨areaIndex (4,5,7),false,(489867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[60, 103, 114, 115, 7, 112, 111],⟨areaIndex (3,4,7),true,(144203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 107, 109, 87, 10, 9, 2],⟨areaIndex (1,2,8),true,(225761/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 130, 120],⟨areaIndex (1,2,4),true,(411761/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 129, 119],⟨areaIndex (1,2,5),true,(182703/500000)⟩⟩,
   .regular ⟨.polynomial 25,[125, 123, 3],⟨areaIndex (2,3,4),true,(330203/1000000)⟩⟩, .regular ⟨.polynomial 10,[108, 148, 9, 124, 141, 123, 97],⟨areaIndex (0,7,8),true,(8801/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(8801/50000)⟩, ⟨areaIndex (2,3,4),true,(330203/1000000)⟩, ⟨areaIndex (1,2,5),true,(182703/500000)⟩,
   ⟨areaIndex (1,2,4),true,(411761/1000000)⟩, ⟨areaIndex (1,2,8),true,(225761/1000000)⟩, ⟨areaIndex (3,4,7),true,(144203/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(489867/1000000)⟩, ⟨areaIndex (1,2,7),true,(63289/500000)⟩, ⟨areaIndex (1,2,6),true,(89703/500000)⟩,
   ⟨areaIndex (2,4,5),false,(83733/125000)⟩, ⟨areaIndex (0,8,9),true,(72401/200000)⟩, ⟨areaIndex (0,4,7),true,(182989/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[44, 0, 114],⟨areaIndex (0,4,7),true,(365993/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 143, 110],⟨areaIndex (0,8,9),true,(18101/50000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(669797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[110, 93, 147, 150, 154, 6, 5],⟨areaIndex (1,2,6),true,(179637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[110, 47, 146, 3, 155, 7, 142],⟨areaIndex (1,2,7),true,(126681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[104, 10, 130, 132, 2, 78],⟨areaIndex (4,5,7),false,(489823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[72, 115, 126, 127, 7, 124, 123],⟨areaIndex (3,4,7),true,(72109/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 119, 121, 99, 10, 9, 2],⟨areaIndex (1,2,8),true,(56533/250000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 142, 132],⟨areaIndex (1,2,4),true,(103033/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 141, 131],⟨areaIndex (1,2,5),true,(365637/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[137, 135, 3],⟨areaIndex (2,3,4),true,(165109/500000)⟩⟩, .regular ⟨.polynomial 10,[120, 160, 9, 136, 153, 135, 109],⟨areaIndex (0,7,8),true,(176023/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(176023/1000000)⟩, ⟨areaIndex (2,3,4),true,(165109/500000)⟩, ⟨areaIndex (1,2,5),true,(365637/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(103033/250000)⟩, ⟨areaIndex (1,2,8),true,(56533/250000)⟩, ⟨areaIndex (3,4,7),true,(72109/500000)⟩,
   ⟨areaIndex (4,5,7),false,(489823/1000000)⟩, ⟨areaIndex (1,2,7),true,(126681/1000000)⟩, ⟨areaIndex (1,2,6),true,(179637/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(669797/1000000)⟩, ⟨areaIndex (0,8,9),true,(18101/50000)⟩, ⟨areaIndex (0,4,7),true,(365993/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[56, 0, 126],⟨areaIndex (0,4,7),true,(91499/250000)⟩⟩, .regular ⟨.polynomial 17,[1, 155, 122],⟨areaIndex (0,8,9),true,(362023/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(334891/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[122, 105, 159, 162, 166, 6, 5],⟨areaIndex (1,2,6),true,(7189/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[122, 59, 158, 3, 167, 7, 154],⟨areaIndex (1,2,7),true,(126721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[116, 10, 142, 144, 2, 90],⟨areaIndex (4,5,7),false,(489813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[84, 127, 138, 139, 7, 136, 135],⟨areaIndex (3,4,7),true,(144221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 131, 133, 111, 10, 9, 2],⟨areaIndex (1,2,8),true,(113137/500000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 154, 144],⟨areaIndex (1,2,4),true,(206137/500000)⟩⟩, .regular ⟨.polynomial 24,[5, 153, 143],⟨areaIndex (1,2,5),true,(14629/40000)⟩⟩,
   .regular ⟨.polynomial 25,[149, 147, 3],⟨areaIndex (2,3,4),true,(330221/1000000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,4,5),false,(669779/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(669779/1000000)⟩, ⟨areaIndex (2,3,4),true,(330221/1000000)⟩, ⟨areaIndex (1,2,5),true,(14629/40000)⟩,
   ⟨areaIndex (1,2,4),true,(206137/500000)⟩, ⟨areaIndex (1,2,8),true,(113137/500000)⟩, ⟨areaIndex (3,4,7),true,(144221/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(489813/1000000)⟩, ⟨areaIndex (1,2,7),true,(126721/1000000)⟩, ⟨areaIndex (1,2,6),true,(7189/40000)⟩,
   ⟨areaIndex (2,4,5),false,(334891/500000)⟩, ⟨areaIndex (0,8,9),true,(362023/1000000)⟩, ⟨areaIndex (0,4,7),true,(91499/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[131, 114, 168, 171, 175, 3, 2],⟨areaIndex (1,2,6),true,(179759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[131, 68, 167, 12, 176, 4, 163],⟨areaIndex (1,2,7),true,(7921/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[125, 7, 151, 153, 2, 99],⟨areaIndex (4,5,7),false,(489811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 139, 141, 119, 6, 5, 1],⟨areaIndex (1,2,8),true,(226327/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 162, 152],⟨areaIndex (1,2,4),true,(412327/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 161, 151],⟨areaIndex (1,2,5),true,(365759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[137, 120, 174, 177, 181, 1, 0],⟨areaIndex (1,2,6),true,(44943/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[137, 74, 173, 18, 182, 2, 169],⟨areaIndex (1,2,7),true,(126741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 144, 146, 124, 3, 2, 0],⟨areaIndex (1,2,8),true,(226347/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 167, 157],⟨areaIndex (1,2,4),true,(412347/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 166, 156],⟨areaIndex (1,2,5),true,(91443/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[142, 125, 179, 182, 186, 1, 0],⟨areaIndex (1,2,6),true,(2809/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(2809/15625)⟩, ⟨areaIndex (1,2,5),true,(91443/250000)⟩, ⟨areaIndex (1,2,4),true,(412347/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(226347/1000000)⟩, ⟨areaIndex (1,2,7),true,(126741/1000000)⟩, ⟨areaIndex (1,2,6),true,(44943/250000)⟩,
   ⟨areaIndex (1,2,5),true,(365759/1000000)⟩, ⟨areaIndex (1,2,4),true,(412327/1000000)⟩, ⟨areaIndex (1,2,8),true,(226327/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(489811/1000000)⟩, ⟨areaIndex (1,2,7),true,(7921/62500)⟩, ⟨areaIndex (1,2,6),true,(179759/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(547263/1000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,8,9),true,(362023/1000000)⟩, ⟨areaIndex (1,2,6),true,(2809/15625)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(669779/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(9773/100000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhpStage0
