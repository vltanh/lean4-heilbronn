module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmHm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhmStage0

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
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) true, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(714421430907/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(18579827119/25000000000)⟩, ⟨areaIndex (2,4,9),false,(50214702433/100000000000)⟩,
   ⟨areaIndex (2,4,5),false,(47934633777/62500000000)⟩, ⟨areaIndex (2,3,9),false,(90126399363/250000000000)⟩, ⟨areaIndex (2,3,4),false,(534099649/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(18998413041/20000000000)⟩, ⟨areaIndex (1,4,9),false,(426032519537/500000000000)⟩, ⟨areaIndex (1,4,5),false,(721003/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(340363945739/500000000000)⟩, ⟨areaIndex (1,2,9),false,(20413067479/50000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(4215282463/7812500000)⟩, ⟨areaIndex (0,2,4),false,(431165059319/500000000000)⟩, ⟨areaIndex (0,1,9),false,(862952183/1562500000)⟩,
   ⟨areaIndex (0,1,7),false,(100224045713/200000000000)⟩, ⟨areaIndex (0,1,4),false,(65909042223/125000000000)⟩, ⟨areaIndex (0,1,3),false,(327844163331/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(458097/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(22328176529/62500000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(79879647/250000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(61804874467/500000000000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(247702116891/500000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (47934633777/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (90126399363/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (18998413041/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (721003/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (340363945739/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (4215282463/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (431165059319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (862952183/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (100224045713/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (65909042223/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (327844163331/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (22328176529/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (247702116891/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 1 4 5 6

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 0 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 4 0 5 6 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 1 3 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 3 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 6 1 2 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 1 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 9 1 4 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 2 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 6 8 1 2 3 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 6 8 1 3 4 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,6,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (4,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (1,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,2,3,6,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 4 1 7 8 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 3 7 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 6 8 1 2 3 4

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (2,3,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 4 2 3 6 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 8 1 2 4 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,2,4,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[61, 52, 41],⟨areaIndex (1,2,4),true,(309609/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 53, 26],⟨areaIndex (1,8,9),false,(333033/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 44, 39],⟨areaIndex (4,7,9),false,(79037/250000)⟩⟩, .regular ⟨.polynomial 3,[62, 53, 61, 57, 11],⟨areaIndex (1,3,6),true,(13073/100000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 53, 55, 54, 12],⟨areaIndex (1,6,9),true,(179033/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 47, 49, 48, 10],⟨areaIndex (2,5,7),true,(6269/31250)⟩⟩,
   .regular ⟨.polynomial 6,[85, 31, 74, 58, 13],⟨areaIndex (0,4,8),true,(106199/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 48, 59, 50, 19],⟨areaIndex (4,5,8),true,(9773/100000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 48, 59, 49, 20],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 9,[77, 32, 74, 37, 6],⟨areaIndex (0,5,9),true,(286223/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[70, 32, 59, 46, 8],⟨areaIndex (2,5,9),true,(151843/500000)⟩⟩, .regular ⟨.polynomial 11,[62, 32, 58, 2, 9],⟨areaIndex (4,7,9),true,(3537/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(3537/31250)⟩, ⟨areaIndex (2,5,9),true,(151843/500000)⟩, ⟨areaIndex (0,5,9),true,(286223/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (4,5,8),true,(9773/100000)⟩, ⟨areaIndex (0,4,8),true,(106199/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6269/31250)⟩, ⟨areaIndex (1,6,9),true,(179033/1000000)⟩, ⟨areaIndex (1,3,6),true,(13073/100000)⟩,
   ⟨areaIndex (4,7,9),false,(79037/250000)⟩, ⟨areaIndex (1,8,9),false,(333033/500000)⟩, ⟨areaIndex (1,2,4),true,(309609/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 84, 62, 86, 66, 85, 32],⟨areaIndex (4,5,6),true,(25963/200000)⟩⟩, .regular ⟨.polynomial 13,[86, 65, 45, 92, 84, 68, 23],⟨areaIndex (0,5,8),true,(1563/12500)⟩⟩,
   .regular ⟨.polynomial 14,[81, 66, 80, 69, 0, 68, 33],⟨areaIndex (5,6,8),true,(101469/1000000)⟩⟩, .regular ⟨.polynomial 15,[95, 56, 86, 14, 91, 61, 31],⟨areaIndex (1,3,8),true,(38437/250000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 91, 81, 59, 6, 58, 18],⟨areaIndex (0,5,7),true,(114801/500000)⟩⟩, .regular ⟨.polynomial 17,[38, 92, 81, 59, 82, 58, 19],⟨areaIndex (0,7,8),true,(160647/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 58, 40, 64, 49, 59, 21],⟨areaIndex (3,8,9),true,(101493/1000000)⟩⟩, .regular ⟨.polynomial 19,[59, 69, 70, 58, 79, 6, 31],⟨areaIndex (5,6,9),true,(132187/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 42, 61, 69, 72, 9, 20],⟨areaIndex (1,2,8),true,(170177/1000000)⟩⟩, .regular ⟨.polynomial 21,[74, 43, 47, 70, 73, 44, 21],⟨areaIndex (1,7,8),true,(69383/500000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 45, 64, 53, 66, 50, 23],⟨areaIndex (3,4,7),true,(52369/500000)⟩⟩, .regular ⟨.polynomial 23,[86, 8, 68, 71, 85, 53, 32],⟨areaIndex (2,6,8),true,(59989/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(59989/500000)⟩, ⟨areaIndex (3,4,7),true,(52369/500000)⟩, ⟨areaIndex (1,7,8),true,(69383/500000)⟩,
   ⟨areaIndex (1,2,8),true,(170177/1000000)⟩, ⟨areaIndex (5,6,9),true,(132187/1000000)⟩, ⟨areaIndex (3,8,9),true,(101493/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(160647/1000000)⟩, ⟨areaIndex (0,5,7),true,(114801/500000)⟩, ⟨areaIndex (1,3,8),true,(38437/250000)⟩,
   ⟨areaIndex (5,6,8),true,(101469/1000000)⟩, ⟨areaIndex (0,5,8),true,(1563/12500)⟩, ⟨areaIndex (4,5,6),true,(25963/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[57, 72, 75, 54, 80, 51, 34],⟨areaIndex (6,8,9),true,(29127/200000)⟩⟩, .regular ⟨.polynomial 25,[18, 7, 51],⟨areaIndex (0,4,7),true,(179923/500000)⟩⟩,
   .regular ⟨.polynomial 26,[40, 91, 14],⟨areaIndex (0,4,7),false,(673953/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 41, 18],⟨areaIndex (0,8,9),false,(657311/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 93, 51],⟨areaIndex (0,5,9),true,(207801/500000)⟩⟩, .regular ⟨.polynomial 29,[11, 94, 50],⟨areaIndex (0,8,9),true,(346647/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 82, 71],⟨areaIndex (1,2,4),true,(356177/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 83, 65],⟨areaIndex (1,3,4),true,(84937/250000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 79, 53],⟨areaIndex (1,8,9),true,(162383/500000)⟩⟩, .regular ⟨.polynomial 33,[77, 75, 10],⟨areaIndex (2,3,4),true,(145369/500000)⟩⟩,
   .regular ⟨.polynomial 34,[76, 71, 22],⟨areaIndex (2,4,9),true,(18699/62500)⟩⟩, .regular ⟨.polynomial 35,[29, 72, 58],⟨areaIndex (2,5,9),true,(24163/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(24163/62500)⟩, ⟨areaIndex (2,4,9),true,(18699/62500)⟩, ⟨areaIndex (2,3,4),true,(145369/500000)⟩,
   ⟨areaIndex (1,8,9),true,(162383/500000)⟩, ⟨areaIndex (1,3,4),true,(84937/250000)⟩, ⟨areaIndex (1,2,4),true,(356177/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(346647/1000000)⟩, ⟨areaIndex (0,5,9),true,(207801/500000)⟩, ⟨areaIndex (0,8,9),false,(657311/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(673953/1000000)⟩, ⟨areaIndex (0,4,7),true,(179923/500000)⟩, ⟨areaIndex (6,8,9),true,(29127/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[68, 66, 21],⟨areaIndex (3,5,6),true,(287469/1000000)⟩⟩, .regular ⟨.polynomial 37,[69, 18, 59],⟨areaIndex (3,5,9),true,(287493/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 64, 62],⟨areaIndex (4,5,7),true,(28373/100000)⟩⟩, .regular ⟨.polynomial 39,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 39,[85],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 40,[7],⟨areaIndex (2,4,5),false,(354631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 6,2,9, true⟩,[62, 38, 114, 119, 57, 53, 46],⟨areaIndex (2,6,9),false,(495539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,4,9, false⟩,[62, 97, 112, 120, 57, 50],⟨areaIndex (4,6,9),false,(179987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[17, 70, 26, 37, 63, 62],⟨areaIndex (0,1,8),false,(450393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[59, 33, 110, 19, 126, 14, 105],⟨areaIndex (1,2,7),true,(15101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[60, 37, 16, 39, 127, 15, 106],⟨areaIndex (1,2,8),true,(196653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[60, 70, 112, 30, 126, 102, 54],⟨areaIndex (1,4,7),false,(18899/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(18899/31250)⟩, ⟨areaIndex (1,2,8),true,(196653/1000000)⟩, ⟨areaIndex (1,2,7),true,(15101/125000)⟩,
   ⟨areaIndex (0,1,8),false,(450393/1000000)⟩, ⟨areaIndex (4,6,9),false,(179987/250000)⟩, ⟨areaIndex (2,6,9),false,(495539/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(354631/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (4,5,7),true,(28373/100000)⟩, ⟨areaIndex (3,5,9),true,(287493/1000000)⟩, ⟨areaIndex (3,5,6),true,(287469/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[20, 69, 113, 30, 3, 65],⟨areaIndex (0,1,7),false,(114933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[21, 70, 114, 31, 117, 40],⟨areaIndex (4,7,9),true,(114691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[2, 76, 28, 102, 69, 1],⟨areaIndex (0,1,8),false,(108951/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[3, 77, 29, 103, 106, 12],⟨areaIndex (4,5,8),true,(12321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 78, 30, 104, 103, 2],⟨areaIndex (4,8,9),true,(62179/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[60, 0, 20, 105, 132, 121],⟨areaIndex (0,4,8),true,(116467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[61, 1, 21, 106, 61],⟨areaIndex (1,8,9),false,(158677/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[61, 35, 50, 105, 67, 13, 20],⟨areaIndex (2,4,6),false,(329037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[1, 77, 103, 34, 5, 73],⟨areaIndex (0,1,7),false,(227149/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 78, 104, 35, 25, 91, 90],⟨areaIndex (3,4,7),true,(64577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[3, 79, 105, 36, 109, 5],⟨areaIndex (4,7,9),true,(119909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[64, 1, 101, 103, 17, 18],⟨areaIndex (4,5,7),false,(64443/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(64443/125000)⟩, ⟨areaIndex (4,7,9),true,(119909/1000000)⟩, ⟨areaIndex (3,4,7),true,(64577/500000)⟩,
   ⟨areaIndex (0,1,7),false,(227149/500000)⟩, ⟨areaIndex (2,4,6),false,(329037/500000)⟩, ⟨areaIndex (1,8,9),false,(158677/250000)⟩,
   ⟨areaIndex (0,4,8),true,(116467/1000000)⟩, ⟨areaIndex (4,8,9),true,(62179/500000)⟩, ⟨areaIndex (4,5,8),true,(12321/125000)⟩,
   ⟨areaIndex (0,1,8),false,(108951/250000)⟩, ⟨areaIndex (4,7,9),true,(114691/1000000)⟩, ⟨areaIndex (0,1,7),false,(114933/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[4, 87, 36, 101, 62, 17],⟨areaIndex (2,8,9),false,(1721/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 82, 98, 99, 27, 95, 94],⟨areaIndex (3,4,7),true,(135741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 86, 88, 10, 95, 24, 91],⟨areaIndex (3,8,9),true,(32021/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[19, 38, 10, 90, 133, 130, 34],⟨areaIndex (0,5,8),true,(8417/62500)⟩⟩,
   .regular ⟨.polynomial 41,[18, 121, 108],⟨areaIndex (1,2,3),true,(38351/125000)⟩⟩, .regular ⟨.polynomial 0,[18, 117, 106],⟨areaIndex (1,2,4),true,(382653/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[110, 108, 4],⟨areaIndex (2,3,4),true,(321741/1000000)⟩⟩, .regular ⟨.polynomial 43,[99, 4, 89],⟨areaIndex (3,5,9),true,(78521/250000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 94, 92],⟨areaIndex (4,5,7),true,(35571/125000)⟩⟩, .regular ⟨.polynomial 45,[124, 95, 121, 0, 21],⟨areaIndex (4,5,8),true,(98697/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[122, 11, 121, 96, 22],⟨areaIndex (4,8,9),true,(125161/1000000)⟩⟩, .regular ⟨.polynomial 47,[110, 3, 35, 34, 31],⟨areaIndex (5,6,9),true,(77369/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(77369/500000)⟩, ⟨areaIndex (4,8,9),true,(125161/1000000)⟩, ⟨areaIndex (4,5,8),true,(98697/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(35571/125000)⟩, ⟨areaIndex (3,5,9),true,(78521/250000)⟩, ⟨areaIndex (2,3,4),true,(321741/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(382653/1000000)⟩, ⟨areaIndex (1,2,3),true,(38351/125000)⟩, ⟨areaIndex (0,5,8),true,(8417/62500)⟩,
   ⟨areaIndex (3,8,9),true,(32021/250000)⟩, ⟨areaIndex (3,4,7),true,(135741/1000000)⟩, ⟨areaIndex (2,8,9),false,(1721/4000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[123, 93, 119, 1, 17],⟨areaIndex (4,7,9),true,(60013/500000)⟩⟩, .regular ⟨.polynomial 14,[140, 125, 139, 128, 9, 127, 92],⟨areaIndex (5,6,8),true,(1612/15625)⟩⟩,
   .regular ⟨.polynomial 16,[97, 149, 139, 117, 45, 116, 76],⟨areaIndex (0,5,7),true,(63391/250000)⟩⟩, .regular ⟨.polynomial 17,[96, 150, 45, 117, 140, 116, 77],⟨areaIndex (0,7,8),true,(6927/40000)⟩⟩,
   .regular ⟨.polynomial 48,[97, 10, 43, 118, 123, 117, 78],⟨areaIndex (1,7,8),true,(148241/1000000)⟩⟩, .regular ⟨.polynomial 49,[98, 10, 14, 119, 106, 118, 79],⟨areaIndex (3,7,8),true,(100533/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 105, 11, 126, 12, 108, 88],⟨areaIndex (2,6,8),true,(34537/250000)⟩⟩, .regular ⟨.polynomial 25,[25, 3, 105],⟨areaIndex (0,4,7),true,(191321/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 145, 103],⟨areaIndex (0,5,9),true,(109891/250000)⟩⟩, .regular ⟨.polynomial 29,[5, 146, 102],⟨areaIndex (0,8,9),true,(14367/40000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 129, 103],⟨areaIndex (1,8,9),true,(334241/1000000)⟩⟩, .regular ⟨.polynomial 51,[127, 121, 5],⟨areaIndex (2,3,8),true,(286533/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(286533/1000000)⟩, ⟨areaIndex (1,8,9),true,(334241/1000000)⟩, ⟨areaIndex (0,8,9),true,(14367/40000)⟩,
   ⟨areaIndex (0,5,9),true,(109891/250000)⟩, ⟨areaIndex (0,4,7),true,(191321/500000)⟩, ⟨areaIndex (2,6,8),true,(34537/250000)⟩,
   ⟨areaIndex (3,7,8),true,(100533/1000000)⟩, ⟨areaIndex (1,7,8),true,(148241/1000000)⟩, ⟨areaIndex (0,7,8),true,(6927/40000)⟩,
   ⟨areaIndex (0,5,7),true,(63391/250000)⟩, ⟨areaIndex (5,6,8),true,(1612/15625)⟩, ⟨areaIndex (4,7,9),true,(60013/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[126, 121, 11],⟨areaIndex (2,4,9),true,(153013/500000)⟩⟩, .regular ⟨.polynomial 36,[117, 115, 11],⟨areaIndex (3,5,6),true,(18073/62500)⟩⟩,
   .regular ⟨.polynomial 38,[16, 112, 110],⟨areaIndex (4,5,7),true,(284697/1000000)⟩⟩, .regular ⟨.polynomial 40,[20],⟨areaIndex (2,4,5),false,(678259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, true⟩,[37, 136, 154, 165, 103, 99, 27],⟨areaIndex (2,6,9),false,(488213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[38, 137, 155, 166, 159, 144, 19],⟨areaIndex (4,5,6),true,(75303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, true⟩,[39, 138, 156, 167, 8, 7],⟨areaIndex (6,8,9),true,(73987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[105, 18, 156, 11, 172, 25, 151],⟨areaIndex (1,2,7),true,(61803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[106, 21, 10, 38, 173, 26, 152],⟨areaIndex (1,2,8),true,(52801/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[101, 3, 143, 147, 28, 26, 138],⟨areaIndex (2,3,6),true,(89669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[46, 120, 17, 146, 113, 37],⟨areaIndex (0,1,8),false,(54371/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[47, 121, 18, 147, 150, 8],⟨areaIndex (4,5,8),true,(98717/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(98717/1000000)⟩, ⟨areaIndex (0,1,8),false,(54371/125000)⟩, ⟨areaIndex (2,3,6),true,(89669/250000)⟩,
   ⟨areaIndex (1,2,8),true,(52801/250000)⟩, ⟨areaIndex (1,2,7),true,(61803/500000)⟩, ⟨areaIndex (6,8,9),true,(73987/500000)⟩,
   ⟨areaIndex (4,5,6),true,(75303/500000)⟩, ⟨areaIndex (2,6,9),false,(488213/1000000)⟩, ⟨areaIndex (2,4,5),false,(678259/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(284697/1000000)⟩, ⟨areaIndex (3,5,6),true,(18073/62500)⟩, ⟨areaIndex (2,4,9),true,(153013/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[48, 122, 19, 148, 147, 23],⟨areaIndex (4,8,9),true,(125179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[104, 0, 14, 149, 176, 165],⟨areaIndex (0,4,8),true,(1824/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[105, 1, 15, 150, 105],⟨areaIndex (1,8,9),false,(633887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[105, 27, 94, 149, 111, 11, 14],⟨areaIndex (2,4,6),false,(651561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[1, 121, 147, 23, 5, 117],⟨areaIndex (0,1,7),false,(454049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[2, 122, 148, 24, 152, 4],⟨areaIndex (4,7,9),true,(15023/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[107, 40, 144, 146, 14, 61],⟨areaIndex (4,5,7),false,(247669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[3, 130, 24, 144, 105, 14],⟨areaIndex (2,8,9),false,(85697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 125, 141, 142, 37, 138, 137],⟨areaIndex (3,4,7),true,(71323/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 129, 131, 9, 138, 37, 134],⟨areaIndex (3,8,9),true,(33627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[62, 15, 9, 133, 176, 173, 25],⟨areaIndex (0,5,8),true,(137767/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 164, 151],⟨areaIndex (1,2,3),true,(154803/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(154803/500000)⟩, ⟨areaIndex (0,5,8),true,(137767/1000000)⟩, ⟨areaIndex (3,8,9),true,(33627/250000)⟩,
   ⟨areaIndex (3,4,7),true,(71323/500000)⟩, ⟨areaIndex (2,8,9),false,(85697/200000)⟩, ⟨areaIndex (4,5,7),false,(247669/500000)⟩,
   ⟨areaIndex (4,7,9),true,(15023/125000)⟩, ⟨areaIndex (0,1,7),false,(454049/1000000)⟩, ⟨areaIndex (2,4,6),false,(651561/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(633887/1000000)⟩, ⟨areaIndex (0,4,8),true,(1824/15625)⟩, ⟨areaIndex (4,8,9),true,(125179/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[15, 160, 149],⟨areaIndex (1,2,4),true,(99301/250000)⟩⟩, .regular ⟨.polynomial 42,[153, 151, 4],⟨areaIndex (2,3,4),true,(164323/500000)⟩⟩,
   .regular ⟨.polynomial 43,[142, 4, 132],⟨areaIndex (3,5,9),true,(80127/250000)⟩⟩, .regular ⟨.polynomial 44,[15, 137, 135],⟨areaIndex (4,5,7),true,(284717/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[167, 138, 164, 0, 64],⟨areaIndex (4,5,8),true,(617/6250)⟩⟩, .regular ⟨.polynomial 46,[165, 11, 164, 139, 65],⟨areaIndex (4,8,9),true,(125203/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[153, 3, 78, 28, 74],⟨areaIndex (5,6,9),true,(156121/1000000)⟩⟩, .regular ⟨.polynomial 11,[166, 136, 162, 1, 16],⟨areaIndex (4,7,9),true,(30047/250000)⟩⟩,
   .regular ⟨.polynomial 14,[183, 168, 182, 171, 9, 170, 135],⟨areaIndex (5,6,8),true,(51857/500000)⟩⟩, .regular ⟨.polynomial 52,[23, 169, 147, 8, 33, 171, 127],⟨areaIndex (2,6,8),true,(35603/250000)⟩⟩,
   .regular ⟨.polynomial 16,[141, 193, 183, 161, 37, 160, 120],⟨areaIndex (0,5,7),true,(129001/500000)⟩⟩, .regular ⟨.polynomial 17,[140, 194, 37, 161, 184, 160, 121],⟨areaIndex (0,7,8),true,(21937/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(21937/125000)⟩, ⟨areaIndex (0,5,7),true,(129001/500000)⟩, ⟨areaIndex (2,6,8),true,(35603/250000)⟩,
   ⟨areaIndex (5,6,8),true,(51857/500000)⟩, ⟨areaIndex (4,7,9),true,(30047/250000)⟩, ⟨areaIndex (5,6,9),true,(156121/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(125203/1000000)⟩, ⟨areaIndex (4,5,8),true,(617/6250)⟩, ⟨areaIndex (4,5,7),true,(284717/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(80127/250000)⟩, ⟨areaIndex (2,3,4),true,(164323/500000)⟩, ⟨areaIndex (1,2,4),true,(99301/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[141, 11, 37, 162, 167, 161, 122],⟨areaIndex (1,7,8),true,(152691/1000000)⟩⟩, .regular ⟨.polynomial 49,[142, 11, 15, 163, 150, 162, 123],⟨areaIndex (3,7,8),true,(51501/500000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 2, 148],⟨areaIndex (0,4,7),true,(24077/62500)⟩⟩, .regular ⟨.polynomial 28,[4, 188, 146],⟨areaIndex (0,5,9),true,(222001/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 189, 145],⟨areaIndex (0,8,9),true,(45187/125000)⟩⟩, .regular ⟨.polynomial 32,[4, 172, 146],⟨areaIndex (1,8,9),true,(338691/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[170, 164, 4],⟨areaIndex (2,3,8),true,(144501/500000)⟩⟩, .regular ⟨.polynomial 34,[169, 164, 11],⟨areaIndex (2,4,9),true,(76547/250000)⟩⟩,
   .regular ⟨.polynomial 36,[160, 158, 11],⟨areaIndex (3,5,6),true,(144857/500000)⟩⟩, .regular ⟨.polynomial 40,[19],⟨areaIndex (2,4,5),false,(335677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, true⟩,[35, 178, 196, 207, 145, 141, 26],⟨areaIndex (2,6,9),false,(487737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[36, 179, 197, 208, 201, 186, 18],⟨areaIndex (4,5,6),true,(75361/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(75361/500000)⟩, ⟨areaIndex (2,6,9),false,(487737/1000000)⟩, ⟨areaIndex (2,4,5),false,(335677/500000)⟩,
   ⟨areaIndex (3,5,6),true,(144857/500000)⟩, ⟨areaIndex (2,4,9),true,(76547/250000)⟩, ⟨areaIndex (2,3,8),true,(144501/500000)⟩,
   ⟨areaIndex (1,8,9),true,(338691/1000000)⟩, ⟨areaIndex (0,8,9),true,(45187/125000)⟩, ⟨areaIndex (0,5,9),true,(222001/500000)⟩,
   ⟨areaIndex (0,4,7),true,(24077/62500)⟩, ⟨areaIndex (3,7,8),true,(51501/500000)⟩, ⟨areaIndex (1,7,8),true,(152691/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,8,9, true⟩,[37, 180, 198, 209, 7, 6],⟨areaIndex (6,8,9),true,(74853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[147, 17, 198, 10, 214, 24, 193],⟨areaIndex (1,2,7),true,(125143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[148, 20, 9, 36, 215, 25, 194],⟨areaIndex (1,2,8),true,(27243/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[143, 3, 185, 189, 27, 25, 180],⟨areaIndex (2,3,6),true,(361643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[88, 162, 15, 188, 155, 35],⟨areaIndex (0,1,8),false,(43493/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[89, 163, 16, 189, 188, 21],⟨areaIndex (4,8,9),true,(31301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[145, 0, 12, 190, 217, 206],⟨areaIndex (0,4,8),true,(14593/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[146, 1, 13, 191, 146],⟨areaIndex (1,8,9),false,(316931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[146, 25, 135, 190, 152, 10, 12],⟨areaIndex (2,4,6),false,(162561/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[1, 162, 188, 20, 4, 158],⟨areaIndex (0,1,7),false,(454039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[2, 163, 189, 21, 193, 4],⟨areaIndex (4,7,9),true,(120193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[148, 38, 185, 187, 13, 102],⟨areaIndex (4,5,7),false,(245419/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(245419/500000)⟩, ⟨areaIndex (4,7,9),true,(120193/1000000)⟩, ⟨areaIndex (0,1,7),false,(454039/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(162561/250000)⟩, ⟨areaIndex (1,8,9),false,(316931/500000)⟩, ⟨areaIndex (0,4,8),true,(14593/125000)⟩,
   ⟨areaIndex (4,8,9),true,(31301/250000)⟩, ⟨areaIndex (0,1,8),false,(43493/100000)⟩, ⟨areaIndex (2,3,6),true,(361643/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(27243/125000)⟩, ⟨areaIndex (1,2,7),true,(125143/1000000)⟩, ⟨areaIndex (6,8,9),true,(74853/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[3, 171, 26, 185, 146, 13],⟨areaIndex (2,8,9),false,(107067/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 166, 182, 183, 35, 179, 178],⟨areaIndex (3,4,7),true,(144171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 170, 172, 33, 179, 35, 175],⟨areaIndex (3,8,9),true,(68053/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[103, 14, 9, 174, 217, 214, 23],⟨areaIndex (0,5,8),true,(138341/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 205, 192],⟨areaIndex (1,2,3),true,(311143/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 201, 190],⟨areaIndex (1,2,4),true,(50493/125000)⟩⟩,
   .regular ⟨.polynomial 42,[194, 192, 4],⟨areaIndex (2,3,4),true,(330171/1000000)⟩⟩, .regular ⟨.polynomial 2,[193, 188, 8],⟨areaIndex (2,4,9),true,(306193/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[184, 5, 174],⟨areaIndex (3,5,9),true,(161053/500000)⟩⟩, .regular ⟨.polynomial 47,[192, 0, 117, 24, 113],⟨areaIndex (5,6,9),true,(156517/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[221, 206, 220, 209, 6, 208, 173],⟨areaIndex (5,6,8),true,(20763/200000)⟩⟩, .regular ⟨.polynomial 52,[19, 207, 185, 5, 28, 209, 165],⟨areaIndex (2,6,8),true,(36019/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(36019/250000)⟩, ⟨areaIndex (5,6,8),true,(20763/200000)⟩, ⟨areaIndex (5,6,9),true,(156517/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(161053/500000)⟩, ⟨areaIndex (2,4,9),true,(306193/1000000)⟩, ⟨areaIndex (2,3,4),true,(330171/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(50493/125000)⟩, ⟨areaIndex (1,2,3),true,(311143/1000000)⟩, ⟨areaIndex (0,5,8),true,(138341/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(68053/500000)⟩, ⟨areaIndex (3,4,7),true,(144171/1000000)⟩, ⟨areaIndex (2,8,9),false,(107067/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[179, 231, 221, 199, 32, 198, 158],⟨areaIndex (0,5,7),true,(32353/125000)⟩⟩, .regular ⟨.polynomial 17,[178, 232, 32, 199, 222, 198, 159],⟨areaIndex (0,7,8),true,(87963/500000)⟩⟩,
   .regular ⟨.polynomial 48,[179, 8, 32, 200, 205, 199, 160],⟨areaIndex (1,7,8),true,(154763/1000000)⟩⟩, .regular ⟨.polynomial 49,[180, 8, 12, 201, 188, 200, 161],⟨areaIndex (3,7,8),true,(5179/50000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 2, 186],⟨areaIndex (0,4,7),true,(38567/100000)⟩⟩, .regular ⟨.polynomial 28,[4, 226, 184],⟨areaIndex (0,5,9),true,(55603/125000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 227, 183],⟨areaIndex (0,8,9),true,(180963/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 210, 184],⟨areaIndex (1,8,9),true,(340763/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[208, 202, 4],⟨areaIndex (2,3,8),true,(14479/50000)⟩⟩, .regular ⟨.polynomial 36,[197, 195, 10],⟨areaIndex (3,5,6),true,(57963/200000)⟩⟩,
   .regular ⟨.polynomial 40,[15],⟨areaIndex (2,4,5),false,(669829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, true⟩,[30, 215, 233, 244, 182, 178, 22],⟨areaIndex (2,6,9),false,(243843/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,6,9),false,(243843/500000)⟩, ⟨areaIndex (2,4,5),false,(669829/1000000)⟩, ⟨areaIndex (3,5,6),true,(57963/200000)⟩,
   ⟨areaIndex (2,3,8),true,(14479/50000)⟩, ⟨areaIndex (1,8,9),true,(340763/1000000)⟩, ⟨areaIndex (0,8,9),true,(180963/500000)⟩,
   ⟨areaIndex (0,5,9),true,(55603/125000)⟩, ⟨areaIndex (0,4,7),true,(38567/100000)⟩, ⟨areaIndex (3,7,8),true,(5179/50000)⟩,
   ⟨areaIndex (1,7,8),true,(154763/1000000)⟩, ⟨areaIndex (0,7,8),true,(87963/500000)⟩, ⟨areaIndex (0,5,7),true,(32353/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,4,5, false⟩,[31, 216, 234, 245, 238, 223, 55],⟨areaIndex (4,5,6),true,(150727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, true⟩,[32, 217, 235, 246, 6, 5],⟨areaIndex (6,8,9),true,(75127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[184, 27, 235, 9, 251, 20, 230],⟨areaIndex (1,2,7),true,(3933/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[185, 33, 8, 32, 252, 21, 231],⟨areaIndex (1,2,8),true,(44173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[180, 3, 222, 226, 23, 21, 217],⟨areaIndex (2,3,6),true,(18149/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[125, 199, 14, 225, 192, 31],⟨areaIndex (0,1,8),false,(27183/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[180, 20, 169, 224, 186, 7, 22],⟨areaIndex (2,4,6),false,(162489/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[180, 29, 217, 219, 8, 134],⟨areaIndex (4,5,7),false,(122461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[1, 203, 20, 217, 178, 8],⟨areaIndex (2,8,9),false,(107057/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 198, 214, 215, 26, 211, 210],⟨areaIndex (3,4,7),true,(144507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 202, 204, 65, 211, 25, 207],⟨areaIndex (3,8,9),true,(136497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[135, 9, 41, 206, 249, 246, 17],⟨areaIndex (0,5,8),true,(138447/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(138447/1000000)⟩, ⟨areaIndex (3,8,9),true,(136497/1000000)⟩, ⟨areaIndex (3,4,7),true,(144507/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(107057/250000)⟩, ⟨areaIndex (4,5,7),false,(122461/250000)⟩, ⟨areaIndex (2,4,6),false,(162489/250000)⟩,
   ⟨areaIndex (0,1,8),false,(27183/62500)⟩, ⟨areaIndex (2,3,6),true,(18149/50000)⟩, ⟨areaIndex (1,2,8),true,(44173/200000)⟩,
   ⟨areaIndex (1,2,7),true,(3933/31250)⟩, ⟨areaIndex (6,8,9),true,(75127/500000)⟩, ⟨areaIndex (4,5,6),true,(150727/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[9, 237, 224],⟨areaIndex (1,2,3),true,(19491/62500)⟩⟩, .regular ⟨.polynomial 0,[9, 233, 222],⟨areaIndex (1,2,4),true,(81373/200000)⟩⟩,
   .regular ⟨.polynomial 42,[226, 224, 4],⟨areaIndex (2,3,4),true,(330507/1000000)⟩⟩, .regular ⟨.polynomial 43,[215, 4, 205],⟨areaIndex (3,5,9),true,(322497/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[223, 0, 148, 18, 144],⟨areaIndex (5,6,9),true,(783/5000)⟩⟩, .regular ⟨.polynomial 53,[3, 22, 33, 261, 245, 46, 192],⟨areaIndex (0,2,8),true,(285823/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[253, 238, 252, 241, 6, 240, 205],⟨areaIndex (5,6,8),true,(51917/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 239, 217, 5, 22, 241, 197],⟨areaIndex (2,6,8),true,(144737/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[211, 263, 253, 231, 26, 230, 190],⟨areaIndex (0,5,7),true,(8093/31250)⟩⟩, .regular ⟨.polynomial 17,[210, 264, 26, 231, 254, 230, 191],⟨areaIndex (0,7,8),true,(35201/200000)⟩⟩,
   .regular ⟨.polynomial 48,[211, 8, 26, 232, 237, 231, 192],⟨areaIndex (1,7,8),true,(19461/125000)⟩⟩, .regular ⟨.polynomial 49,[212, 8, 12, 233, 220, 232, 193],⟨areaIndex (3,7,8),true,(20743/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(20743/200000)⟩, ⟨areaIndex (1,7,8),true,(19461/125000)⟩, ⟨areaIndex (0,7,8),true,(35201/200000)⟩,
   ⟨areaIndex (0,5,7),true,(8093/31250)⟩, ⟨areaIndex (2,6,8),true,(144737/1000000)⟩, ⟨areaIndex (5,6,8),true,(51917/500000)⟩,
   ⟨areaIndex (0,2,8),true,(285823/1000000)⟩, ⟨areaIndex (5,6,9),true,(783/5000)⟩, ⟨areaIndex (3,5,9),true,(322497/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(330507/1000000)⟩, ⟨areaIndex (1,2,4),true,(81373/200000)⟩, ⟨areaIndex (1,2,3),true,(19491/62500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 54,[6, 53, 233],⟨areaIndex (0,2,4),true,(495567/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 258, 216],⟨areaIndex (0,5,9),true,(27811/62500)⟩⟩,
   .regular ⟨.polynomial 29,[4, 259, 215],⟨areaIndex (0,8,9),true,(72401/200000)⟩⟩, .regular ⟨.polynomial 32,[4, 242, 216],⟨areaIndex (1,8,9),true,(42711/125000)⟩⟩,
   .regular ⟨.polynomial 51,[240, 234, 4],⟨areaIndex (2,3,8),true,(57943/200000)⟩⟩, .regular ⟨.polynomial 36,[229, 227, 10],⟨areaIndex (3,5,6),true,(144917/500000)⟩⟩,
   .regular ⟨.polynomial 40,[15],⟨areaIndex (2,4,5),false,(669493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, true⟩,[25, 247, 265, 276, 214, 210, 22],⟨areaIndex (2,6,9),false,(487677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[214, 62, 5, 61, 281, 18, 260],⟨areaIndex (1,2,8),true,(111047/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,3, false⟩,[209, 32, 251, 255, 20, 18, 246],⟨areaIndex (2,3,6),true,(363553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[208, 17, 197, 252, 214, 3, 50],⟨areaIndex (2,4,6),false,(649893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[208, 25, 245, 247, 4, 162],⟨areaIndex (4,5,7),false,(3917/8000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(3917/8000)⟩, ⟨areaIndex (2,4,6),false,(649893/1000000)⟩, ⟨areaIndex (2,3,6),true,(363553/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(111047/500000)⟩, ⟨areaIndex (2,6,9),false,(487677/1000000)⟩, ⟨areaIndex (2,4,5),false,(669493/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(144917/500000)⟩, ⟨areaIndex (2,3,8),true,(57943/200000)⟩, ⟨areaIndex (1,8,9),true,(42711/125000)⟩,
   ⟨areaIndex (0,8,9),true,(72401/200000)⟩, ⟨areaIndex (0,5,9),true,(27811/62500)⟩, ⟨areaIndex (0,2,4),true,(495567/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[1, 231, 16, 245, 206, 4],⟨areaIndex (2,8,9),false,(428219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 226, 242, 243, 22, 239, 238],⟨areaIndex (3,4,7),true,(144581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 230, 232, 93, 239, 22, 235],⟨areaIndex (3,8,9),true,(13659/100000)⟩⟩, .regular ⟨.polynomial 0,[6, 259, 248],⟨areaIndex (1,2,4),true,(204047/500000)⟩⟩,
   .regular ⟨.polynomial 42,[252, 250, 2],⟨areaIndex (2,3,4),true,(330581/1000000)⟩⟩, .regular ⟨.polynomial 43,[241, 2, 231],⟨areaIndex (3,5,9),true,(32259/100000)⟩⟩,
   .regular ⟨.polynomial 47,[249, 0, 174, 12, 170],⟨areaIndex (5,6,9),true,(78309/500000)⟩⟩, .regular ⟨.polynomial 53,[3, 16, 59, 287, 271, 72, 218],⟨areaIndex (0,2,8),true,(286383/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 264, 242, 4, 15, 266, 222],⟨areaIndex (2,6,8),true,(145001/1000000)⟩⟩, .regular ⟨.polynomial 16,[236, 20, 278, 256, 19, 255, 215],⟨areaIndex (0,5,7),true,(129517/500000)⟩⟩,
   .regular ⟨.polynomial 17,[235, 21, 19, 256, 279, 255, 216],⟨areaIndex (0,7,8),true,(3521/20000)⟩⟩, .regular ⟨.polynomial 48,[236, 7, 19, 257, 262, 256, 217],⟨areaIndex (1,7,8),true,(156087/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(156087/1000000)⟩, ⟨areaIndex (0,7,8),true,(3521/20000)⟩, ⟨areaIndex (0,5,7),true,(129517/500000)⟩,
   ⟨areaIndex (2,6,8),true,(145001/1000000)⟩, ⟨areaIndex (0,2,8),true,(286383/1000000)⟩, ⟨areaIndex (5,6,9),true,(78309/500000)⟩,
   ⟨areaIndex (3,5,9),true,(32259/100000)⟩, ⟨areaIndex (2,3,4),true,(330581/1000000)⟩, ⟨areaIndex (1,2,4),true,(204047/500000)⟩,
   ⟨areaIndex (3,8,9),true,(13659/100000)⟩, ⟨areaIndex (3,4,7),true,(144581/1000000)⟩, ⟨areaIndex (2,8,9),false,(428219/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 54,[4, 77, 257],⟨areaIndex (0,2,4),true,(496127/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 282, 240],⟨areaIndex (0,5,9),true,(222517/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 283, 239],⟨areaIndex (0,8,9),true,(7241/20000)⟩⟩, .regular ⟨.polynomial 32,[3, 266, 240],⟨areaIndex (1,8,9),true,(342087/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11],⟨areaIndex (2,4,5),false,(669419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, true⟩,[47, 269, 287, 298, 236, 232, 16],⟨areaIndex (2,6,9),false,(19507/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[236, 84, 3, 83, 303, 14, 282],⟨areaIndex (1,2,8),true,(44523/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,2,4, true⟩,[229, 12, 218, 273, 235, 2, 71],⟨areaIndex (2,4,6),false,(649879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,2,9, true⟩,[0, 251, 11, 265, 226, 2],⟨areaIndex (2,8,9),false,(428217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 246, 262, 263, 16, 259, 258],⟨areaIndex (3,4,7),true,(144597/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 278, 267],⟨areaIndex (1,2,4),true,(81723/200000)⟩⟩, .regular ⟨.polynomial 42,[271, 269, 1],⟨areaIndex (2,3,4),true,(330597/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(330597/1000000)⟩, ⟨areaIndex (1,2,4),true,(81723/200000)⟩, ⟨areaIndex (3,4,7),true,(144597/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(428217/1000000)⟩, ⟨areaIndex (2,4,6),false,(649879/1000000)⟩, ⟨areaIndex (1,2,8),true,(44523/200000)⟩,
   ⟨areaIndex (2,6,9),false,(19507/40000)⟩, ⟨areaIndex (2,4,5),false,(669419/1000000)⟩, ⟨areaIndex (1,8,9),true,(342087/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(7241/20000)⟩, ⟨areaIndex (0,5,9),true,(222517/500000)⟩, ⟨areaIndex (0,2,4),true,(496127/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 53,[1, 9, 76, 304, 288, 89, 235],⟨areaIndex (0,2,8),true,(143313/500000)⟩⟩, .regular ⟨.polynomial 16,[252, 12, 294, 272, 11, 271, 231],⟨areaIndex (0,5,7),true,(259149/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[251, 13, 11, 272, 295, 271, 232],⟨areaIndex (0,7,8),true,(88081/500000)⟩⟩, .regular ⟨.polynomial 48,[252, 4, 11, 273, 278, 272, 233],⟨areaIndex (1,7,8),true,(156257/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 93, 273],⟨areaIndex (0,2,4),true,(49637/100000)⟩⟩, .regular ⟨.polynomial 28,[3, 298, 256],⟨areaIndex (0,5,9),true,(445149/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 299, 255],⟨areaIndex (0,8,9),true,(181081/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 282, 256],⟨areaIndex (1,8,9),true,(342257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[250, 98, 1, 97, 317, 9, 296],⟨areaIndex (1,2,8),true,(22287/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[12, 258, 274, 275, 9, 271, 270],⟨areaIndex (3,4,7),true,(144601/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 290, 279],⟨areaIndex (1,2,4),true,(40887/100000)⟩⟩, .regular ⟨.polynomial 42,[283, 281, 1],⟨areaIndex (2,3,4),true,(330601/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(330601/1000000)⟩, ⟨areaIndex (1,2,4),true,(40887/100000)⟩, ⟨areaIndex (3,4,7),true,(144601/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(22287/100000)⟩, ⟨areaIndex (1,8,9),true,(342257/1000000)⟩, ⟨areaIndex (0,8,9),true,(181081/500000)⟩,
   ⟨areaIndex (0,5,9),true,(445149/1000000)⟩, ⟨areaIndex (0,2,4),true,(49637/100000)⟩, ⟨areaIndex (1,7,8),true,(156257/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(88081/500000)⟩, ⟨areaIndex (0,5,7),true,(259149/1000000)⟩, ⟨areaIndex (0,2,8),true,(143313/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[1, 5, 88, 316, 300, 101, 247],⟨areaIndex (0,2,8),true,(71697/250000)⟩⟩, .regular ⟨.polynomial 16,[264, 8, 306, 284, 7, 283, 243],⟨areaIndex (0,5,7),true,(51843/200000)⟩⟩,
   .regular ⟨.polynomial 17,[263, 9, 7, 284, 307, 283, 244],⟨areaIndex (0,7,8),true,(44057/250000)⟩⟩, .regular ⟨.polynomial 48,[264, 4, 7, 285, 290, 284, 245],⟨areaIndex (1,7,8),true,(9771/62500)⟩⟩,
   .regular ⟨.polynomial 54,[3, 105, 285],⟨areaIndex (0,2,4),true,(124133/250000)⟩⟩, .regular ⟨.polynomial 28,[3, 310, 268],⟨areaIndex (0,5,9),true,(89043/200000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 311, 267],⟨areaIndex (0,8,9),true,(90557/250000)⟩⟩, .regular ⟨.polynomial 32,[3, 294, 268],⟨areaIndex (1,8,9),true,(5349/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[262, 110, 1, 109, 329, 9, 308],⟨areaIndex (1,2,8),true,(222999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[24, 270, 286, 287, 9, 283, 282],⟨areaIndex (3,4,7),true,(72301/500000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 302, 291],⟨areaIndex (1,2,4),true,(408999/1000000)⟩⟩, .regular ⟨.polynomial 42,[295, 293, 1],⟨areaIndex (2,3,4),true,(165301/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(165301/500000)⟩, ⟨areaIndex (1,2,4),true,(408999/1000000)⟩, ⟨areaIndex (3,4,7),true,(72301/500000)⟩,
   ⟨areaIndex (1,2,8),true,(222999/1000000)⟩, ⟨areaIndex (1,8,9),true,(5349/15625)⟩, ⟨areaIndex (0,8,9),true,(90557/250000)⟩,
   ⟨areaIndex (0,5,9),true,(89043/200000)⟩, ⟨areaIndex (0,2,4),true,(124133/250000)⟩, ⟨areaIndex (1,7,8),true,(9771/62500)⟩,
   ⟨areaIndex (0,7,8),true,(44057/250000)⟩, ⟨areaIndex (0,5,7),true,(51843/200000)⟩, ⟨areaIndex (0,2,8),true,(71697/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 53,[1, 5, 100, 328, 312, 113, 259],⟨areaIndex (0,2,8),true,(143437/500000)⟩⟩, .regular ⟨.polynomial 16,[276, 8, 318, 296, 7, 295, 255],⟨areaIndex (0,5,7),true,(259257/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[275, 9, 7, 296, 319, 295, 256],⟨areaIndex (0,7,8),true,(17627/100000)⟩⟩, .regular ⟨.polynomial 48,[276, 4, 7, 297, 302, 296, 257],⟨areaIndex (1,7,8),true,(78187/500000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 117, 297],⟨areaIndex (0,2,4),true,(248309/500000)⟩⟩, .regular ⟨.polynomial 25,[118, 2, 283],⟨areaIndex (0,4,7),true,(193007/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 323, 281],⟨areaIndex (0,5,9),true,(445257/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 324, 280],⟨areaIndex (0,8,9),true,(36227/100000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 307, 281],⟨areaIndex (1,8,9),true,(171187/500000)⟩⟩, .regular ⟨.polynomial 40,[9],⟨areaIndex (2,4,5),false,(334699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, true⟩,[88, 310, 328, 339, 2, 1],⟨areaIndex (6,8,9),true,(9417/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[277, 120, 328, 5, 344, 12, 323],⟨areaIndex (1,2,7),true,(12639/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12639/100000)⟩, ⟨areaIndex (6,8,9),true,(9417/62500)⟩, ⟨areaIndex (2,4,5),false,(334699/500000)⟩,
   ⟨areaIndex (1,8,9),true,(171187/500000)⟩, ⟨areaIndex (0,8,9),true,(36227/100000)⟩, ⟨areaIndex (0,5,9),true,(445257/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(193007/500000)⟩, ⟨areaIndex (0,2,4),true,(248309/500000)⟩, ⟨areaIndex (1,7,8),true,(78187/500000)⟩,
   ⟨areaIndex (0,7,8),true,(17627/100000)⟩, ⟨areaIndex (0,5,7),true,(259257/1000000)⟩, ⟨areaIndex (0,2,8),true,(143437/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[278, 126, 4, 125, 345, 13, 324],⟨areaIndex (1,2,8),true,(223067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 8,0,5, true⟩,[221, 2, 127, 292, 335, 332, 6],⟨areaIndex (0,5,8),true,(138503/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 323, 310],⟨areaIndex (1,2,3),true,(31239/100000)⟩⟩, .regular ⟨.polynomial 0,[2, 319, 308],⟨areaIndex (1,2,4),true,(409067/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[335, 320, 334, 323, 2, 322, 287],⟨areaIndex (5,6,8),true,(25961/250000)⟩⟩, .regular ⟨.polynomial 16,[292, 12, 334, 312, 10, 311, 271],⟨areaIndex (0,5,7),true,(259281/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[291, 13, 10, 312, 335, 311, 272],⟨areaIndex (0,7,8),true,(88147/500000)⟩⟩, .regular ⟨.polynomial 28,[1, 336, 294],⟨areaIndex (0,5,9),true,(445281/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 337, 293],⟨areaIndex (0,8,9),true,(181147/500000)⟩⟩, .regular ⟨.polynomial 36,[305, 303, 4],⟨areaIndex (3,5,6),true,(72461/250000)⟩⟩,
   .regular ⟨.polynomial 55,[7],⟨areaIndex (1,2,5),true,(31239/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,1,2, false⟩,[283, 106, 325, 329, 7, 0],⟨areaIndex (1,2,6),true,(46529/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(46529/500000)⟩, ⟨areaIndex (1,2,5),true,(31239/100000)⟩, ⟨areaIndex (3,5,6),true,(72461/250000)⟩,
   ⟨areaIndex (0,8,9),true,(181147/500000)⟩, ⟨areaIndex (0,5,9),true,(445281/1000000)⟩, ⟨areaIndex (0,7,8),true,(88147/500000)⟩,
   ⟨areaIndex (0,5,7),true,(259281/1000000)⟩, ⟨areaIndex (5,6,8),true,(25961/250000)⟩, ⟨areaIndex (1,2,4),true,(409067/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(31239/100000)⟩, ⟨areaIndex (0,5,8),true,(138503/1000000)⟩, ⟨areaIndex (1,2,8),true,(223067/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,9),true,(445281/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(181147/500000)⟩, ⟨areaIndex (1,2,6),true,(46529/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,6,9),true,(179033/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(334699/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(72461/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhmStage0
