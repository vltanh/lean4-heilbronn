module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((125141/1000000),(58137/250000)), ((113967/1000000),(388819/1000000)), ((347/500),(84679/100000)), ((32707/40000),(907/1000)), ((347/500),(84679/100000)), ((113893/125000),(1)), ((30521/200000),(98727/200000)), ((218303/1000000),(236869/500000)), ((102969/200000),(151169/200000)), ((130971/500000),(504027/1000000)), ((178273/1000000),(679461/2000000)), ((819331/1000000),(890421/1000000)), ((453553/500000),(1)), ((126209/1000000),(213/1000))]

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
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) true, Bracket.fact (6,7,9) false,
   Bracket.fact (0,6,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,8,9) false, Bracket.fact (5,6,7) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(394715071/500000000)⟩, ⟨areaIndex (3,5,8),false,(164089611/1000000000)⟩, ⟨areaIndex (2,8,9),false,(382318677/1000000000)⟩,
   ⟨areaIndex (2,5,9),false,(226911/500000)⟩, ⟨areaIndex (2,4,5),false,(84679/100000)⟩, ⟨areaIndex (2,3,9),false,(119461023/500000000)⟩,
   ⟨areaIndex (1,8,9),false,(780826393939/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(910307971/1000000000)⟩, ⟨areaIndex (1,4,5),false,(84679/100000)⟩,
   ⟨areaIndex (1,3,9),false,(691806592103/1000000000000)⟩, ⟨areaIndex (0,8,9),false,(191272401109/250000000000)⟩, ⟨areaIndex (0,5,9),false,(874859/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(54632363/62500000)⟩, ⟨areaIndex (0,3,9),false,(780791/1000000)⟩, ⟨areaIndex (0,3,5),false,(874859/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(27372711/125000000)⟩, ⟨areaIndex (0,2,3),false,(20091680227/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,8,9),true,(279/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(273089/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(31939876793/80000000000)⟩,
   ⟨areaIndex (3,5,9),true,(24187/40000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(708539/2000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(216055831669/400000000000)⟩, ⟨areaIndex (2,3,5),true,(83199538549/100000000000)⟩, ⟨areaIndex (2,3,4),true,(15321/100000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(521186809423/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(874801476889/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(195801303/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(17468587881/50000000000)⟩,
   ⟨areaIndex (0,4,9),true,(88715828239/125000000000)⟩, ⟨areaIndex (0,4,5),true,(58868203/125000000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(178825542407/500000000000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(169649/250000)⟩,
   ⟨areaIndex (0,3,4),true,(4908319773/25000000000)⟩, ⟨areaIndex (0,2,9),true,(57128671973/500000000000)⟩, ⟨areaIndex (0,2,8),true,(112171107901/250000000000)⟩,
   ⟨areaIndex (0,2,5),true,(58868203/125000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (394715071/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (164089611/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (382318677/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (226911/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (84679/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (119461023/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (780826393939/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (910307971/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (84679/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (691806592103/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (191272401109/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (874859/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (54632363/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (780791/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (874859/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (27372711/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (20091680227/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (273089/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (31939876793/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (24187/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (708539/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (216055831669/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83199538549/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (15321/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (521186809423/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (874801476889/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (195801303/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (17468587881/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (88715828239/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (58868203/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,8) true true
      [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10])] (178825542407/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (169649/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (4908319773/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (57128671973/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (112171107901/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (58868203/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 6

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,5,6,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,6,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,3,6,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 5 6 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 6 7 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 6 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 7 0 3 4 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 3 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 1 3 6 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 2 3 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 9 2 4 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,1,3,6)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,6,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (5,6,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (6,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (1,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 6 7 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 9 1 3 5 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,6,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (4,6,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 6 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 7 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,2,4,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,6,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,1,4,6)

def clause48 : Clause := [(relation48.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 64, 57],⟨areaIndex (3,6,9),false,(594791/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 38, 26],⟨areaIndex (2,4,8),false,(66079/100000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 30, 22],⟨areaIndex (3,8,9),false,(603431/1000000)⟩⟩, .regular ⟨.polynomial 3,[78, 65, 77, 70, 19],⟨areaIndex (0,1,9),true,(59987/500000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 61, 68, 62, 17],⟨areaIndex (0,5,6),true,(163489/1000000)⟩⟩, .regular ⟨.polynomial 5,[69, 60, 68, 62, 18],⟨areaIndex (0,6,8),true,(62631/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 53, 57, 54, 14],⟨areaIndex (1,3,6),true,(5879/50000)⟩⟩, .regular ⟨.polynomial 7,[82, 48, 78, 60, 22],⟨areaIndex (1,2,3),true,(334233/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[78, 42, 76, 47, 6],⟨areaIndex (0,2,7),true,(80411/500000)⟩⟩, .regular ⟨.polynomial 9,[60, 29, 55, 37, 9],⟨areaIndex (1,5,8),true,(36963/200000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 30, 46, 38, 10],⟨areaIndex (2,5,8),true,(65441/500000)⟩⟩, .regular ⟨.polynomial 11,[79, 28, 66, 45, 13],⟨areaIndex (0,7,8),true,(6949/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6949/25000)⟩, ⟨areaIndex (2,5,8),true,(65441/500000)⟩, ⟨areaIndex (1,5,8),true,(36963/200000)⟩,
   ⟨areaIndex (0,2,7),true,(80411/500000)⟩, ⟨areaIndex (1,2,3),true,(334233/1000000)⟩, ⟨areaIndex (1,3,6),true,(5879/50000)⟩,
   ⟨areaIndex (0,6,8),true,(62631/500000)⟩, ⟨areaIndex (0,5,6),true,(163489/1000000)⟩, ⟨areaIndex (0,1,9),true,(59987/500000)⟩,
   ⟨areaIndex (3,8,9),false,(603431/1000000)⟩, ⟨areaIndex (2,4,8),false,(66079/100000)⟩, ⟨areaIndex (3,6,9),false,(594791/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[75, 32, 67, 40, 9],⟨areaIndex (0,5,8),true,(162079/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 45, 68, 66, 19],⟨areaIndex (0,2,9),true,(62763/500000)⟩⟩,
   .regular ⟨.polynomial 14,[76, 35, 70, 41, 25],⟨areaIndex (3,7,9),true,(34513/250000)⟩⟩, .regular ⟨.polynomial 15,[77, 34, 72, 0, 14],⟨areaIndex (0,7,9),true,(130097/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 33, 0, 42, 26],⟨areaIndex (3,7,9),true,(152247/1000000)⟩⟩, .regular ⟨.polynomial 17,[36, 68, 38, 10, 40, 67, 26],⟨areaIndex (5,6,7),true,(5341/31250)⟩⟩,
   .regular ⟨.polynomial 18,[35, 11, 36, 68, 37, 67, 27],⟨areaIndex (6,7,8),true,(987/8000)⟩⟩, .regular ⟨.polynomial 19,[63, 66, 50, 73, 62, 67, 23],⟨areaIndex (1,3,6),true,(23683/200000)⟩⟩,
   .regular ⟨.polynomial 20,[86, 53, 49, 11, 82, 59, 32],⟨areaIndex (2,3,7),true,(22367/200000)⟩⟩, .regular ⟨.polynomial 21,[49, 54, 41, 0, 48, 55, 18],⟨areaIndex (2,5,7),true,(3119/25000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 43, 67, 49, 72, 45, 29],⟨areaIndex (3,6,7),true,(12797/125000)⟩⟩, .regular ⟨.polynomial 23,[2, 43, 57, 50, 65, 44, 26],⟨areaIndex (3,7,8),true,(3219/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3219/12500)⟩, ⟨areaIndex (3,6,7),true,(12797/125000)⟩, ⟨areaIndex (2,5,7),true,(3119/25000)⟩,
   ⟨areaIndex (2,3,7),true,(22367/200000)⟩, ⟨areaIndex (1,3,6),true,(23683/200000)⟩, ⟨areaIndex (6,7,8),true,(987/8000)⟩,
   ⟨areaIndex (5,6,7),true,(5341/31250)⟩, ⟨areaIndex (3,7,9),true,(152247/1000000)⟩, ⟨areaIndex (0,7,9),true,(130097/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(34513/250000)⟩, ⟨areaIndex (0,2,9),true,(62763/500000)⟩, ⟨areaIndex (0,5,8),true,(162079/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[63, 44, 58, 48, 62, 45, 27],⟨areaIndex (4,7,8),true,(203583/1000000)⟩⟩, .regular ⟨.polynomial 25,[97, 89, 5],⟨areaIndex (0,1,3),true,(60883/200000)⟩⟩,
   .regular ⟨.polynomial 26,[65, 60, 1],⟨areaIndex (2,4,8),true,(389583/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 60, 48],⟨areaIndex (2,5,9),true,(7769/25000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 4, 50],⟨areaIndex (3,5,7),true,(1386/3125)⟩⟩, .regular ⟨.polynomial 29,[6, 12, 48],⟨areaIndex (3,6,9),true,(347623/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[55, 5, 52],⟨areaIndex (4,5,7),true,(389583/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 52, 50],⟨areaIndex (5,6,9),true,(22307/62500)⟩⟩,
   .regular ⟨.polynomial 32,[13, 51, 49],⟨areaIndex (6,8,9),true,(99/320)⟩⟩, .regular ⟨.polynomial 33,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, true⟩,[48, 62, 21, 97, 47, 45],⟨areaIndex (0,8,9),false,(47777/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[48, 5, 92, 99, 110, 27, 88],⟨areaIndex (1,2,6),true,(121733/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(121733/1000000)⟩, ⟨areaIndex (0,8,9),false,(47777/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (6,8,9),true,(99/320)⟩, ⟨areaIndex (5,6,9),true,(22307/62500)⟩, ⟨areaIndex (4,5,7),true,(389583/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(347623/1000000)⟩, ⟨areaIndex (3,5,7),true,(1386/3125)⟩, ⟨areaIndex (2,5,9),true,(7769/25000)⟩,
   ⟨areaIndex (2,4,8),true,(389583/1000000)⟩, ⟨areaIndex (0,1,3),true,(60883/200000)⟩, ⟨areaIndex (4,7,8),true,(203583/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 6,3,5, true⟩,[49, 6, 93, 100, 50, 36],⟨areaIndex (3,5,6),false,(4753/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[50, 7, 94, 101, 48, 64],⟨areaIndex (5,6,9),false,(148607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[49, 59, 22, 97, 111, 45],⟨areaIndex (1,5,7),false,(133657/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[50, 60, 23, 98, 101, 66],⟨areaIndex (3,7,9),true,(163693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 6,4,5, false⟩,[5, 7, 97, 34, 101, 65, 64],⟨areaIndex (4,5,6),true,(160109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 58, 25, 29, 107, 71, 70],⟨areaIndex (3,4,7),true,(105571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[50, 1, 89, 90, 92, 0, 13],⟨areaIndex (3,6,7),true,(132877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[4, 25, 88, 90, 96, 15, 76],⟨areaIndex (2,6,9),true,(123303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[10, 72, 33, 86, 97, 53, 51],⟨areaIndex (1,8,9),false,(775903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 73, 34, 87, 11],⟨areaIndex (2,3,8),false,(341559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 74, 35, 88, 90, 50],⟨areaIndex (2,4,8),false,(307831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[13, 75, 36, 89, 52, 50],⟨areaIndex (2,8,9),false,(376279/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(376279/1000000)⟩, ⟨areaIndex (2,4,8),false,(307831/500000)⟩, ⟨areaIndex (2,3,8),false,(341559/500000)⟩,
   ⟨areaIndex (1,8,9),false,(775903/1000000)⟩, ⟨areaIndex (2,6,9),true,(123303/1000000)⟩, ⟨areaIndex (3,6,7),true,(132877/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(105571/1000000)⟩, ⟨areaIndex (4,5,6),true,(160109/500000)⟩, ⟨areaIndex (3,7,9),true,(163693/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(133657/200000)⟩, ⟨areaIndex (5,6,9),false,(148607/250000)⟩, ⟨areaIndex (3,5,6),false,(4753/6250)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[14, 76, 37, 90, 4, 47, 10],⟨areaIndex (6,8,9),false,(104189/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 25, 83, 28, 92, 38],⟨areaIndex (2,5,7),true,(26939/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[54, 19, 0, 89, 94, 93],⟨areaIndex (2,3,7),true,(23149/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[4, 26, 85, 90, 17, 82, 52],⟨areaIndex (3,5,7),false,(321861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 69, 85, 86, 121, 39, 110],⟨areaIndex (0,5,7),true,(73977/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 70, 86, 87, 97, 83, 82],⟨areaIndex (3,4,7),true,(107881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 76, 30, 82, 97, 4],⟨areaIndex (2,5,8),true,(139659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[54, 74, 15, 12, 47, 19, 108],⟨areaIndex (1,2,7),true,(69313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[7, 73, 75, 37, 113, 111],⟨areaIndex (0,7,9),true,(8781/62500)⟩⟩, .regular ⟨.polynomial 34,[1, 107, 6],⟨areaIndex (1,2,3),true,(347371/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 3, 86],⟨areaIndex (2,3,8),false,(674341/1000000)⟩⟩, .regular ⟨.polynomial 3,[134, 121, 33, 45, 75],⟨areaIndex (0,1,9),true,(7991/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(7991/62500)⟩, ⟨areaIndex (2,3,8),false,(674341/1000000)⟩, ⟨areaIndex (1,2,3),true,(347371/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(8781/62500)⟩, ⟨areaIndex (1,2,7),true,(69313/500000)⟩, ⟨areaIndex (2,5,8),true,(139659/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(107881/1000000)⟩, ⟨areaIndex (0,5,7),true,(73977/200000)⟩, ⟨areaIndex (3,5,7),false,(321861/500000)⟩,
   ⟨areaIndex (2,3,7),true,(23149/200000)⟩, ⟨areaIndex (2,5,7),true,(26939/200000)⟩, ⟨areaIndex (6,8,9),false,(104189/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[103, 94, 9, 5, 1],⟨areaIndex (2,5,7),true,(138713/1000000)⟩⟩, .regular ⟨.polynomial 37,[104, 83, 0, 89, 9],⟨areaIndex (2,5,8),true,(1753/12500)⟩⟩,
   .regular ⟨.polynomial 13,[2, 94, 117, 115, 17],⟨areaIndex (0,2,9),true,(129157/1000000)⟩⟩, .regular ⟨.polynomial 14,[125, 84, 6, 90, 74],⟨areaIndex (3,7,9),true,(534/3125)⟩⟩,
   .regular ⟨.polynomial 38,[124, 85, 7, 88, 75],⟨areaIndex (4,7,9),true,(81579/500000)⟩⟩, .regular ⟨.polynomial 17,[84, 116, 86, 45, 33, 115, 74],⟨areaIndex (5,6,7),true,(90749/500000)⟩⟩,
   .regular ⟨.polynomial 18,[83, 46, 33, 116, 85, 115, 75],⟨areaIndex (6,7,8),true,(127571/1000000)⟩⟩, .regular ⟨.polynomial 19,[111, 114, 98, 31, 110, 115, 71],⟨areaIndex (1,3,6),true,(121571/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 88, 102, 95, 110, 89, 71],⟨areaIndex (3,7,8),true,(258321/1000000)⟩⟩, .regular ⟨.polynomial 24,[108, 89, 103, 93, 42, 90, 72],⟨areaIndex (4,7,8),true,(10541/50000)⟩⟩,
   .regular ⟨.polynomial 39,[114, 4, 101, 105, 110, 27, 36],⟨areaIndex (4,6,7),true,(70933/500000)⟩⟩, .regular ⟨.polynomial 40,[122, 90, 118, 7, 3, 92, 34],⟨areaIndex (1,7,9),true,(17843/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(17843/125000)⟩, ⟨areaIndex (4,6,7),true,(70933/500000)⟩, ⟨areaIndex (4,7,8),true,(10541/50000)⟩,
   ⟨areaIndex (3,7,8),true,(258321/1000000)⟩, ⟨areaIndex (1,3,6),true,(121571/1000000)⟩, ⟨areaIndex (6,7,8),true,(127571/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(90749/500000)⟩, ⟨areaIndex (4,7,9),true,(81579/500000)⟩, ⟨areaIndex (3,7,9),true,(534/3125)⟩,
   ⟨areaIndex (0,2,9),true,(129157/1000000)⟩, ⟨areaIndex (2,5,8),true,(1753/12500)⟩, ⟨areaIndex (2,5,7),true,(138713/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[144, 136, 4],⟨areaIndex (0,1,3),true,(307571/1000000)⟩⟩, .regular ⟨.polynomial 41,[120, 118, 7],⟨areaIndex (1,5,7),true,(183749/500000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 12, 102],⟨areaIndex (2,3,8),false,(4211/6250)⟩⟩, .regular ⟨.polynomial 26,[114, 109, 5],⟨areaIndex (2,4,8),true,(19841/50000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 109, 97],⟨areaIndex (2,5,9),true,(324713/1000000)⟩⟩, .regular ⟨.polynomial 28,[105, 8, 99],⟨areaIndex (3,5,7),true,(444321/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 14, 97],⟨areaIndex (3,6,9),true,(396757/1000000)⟩⟩, .regular ⟨.polynomial 30,[104, 9, 101],⟨areaIndex (4,5,7),true,(19841/50000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 15, 99],⟨areaIndex (4,6,9),true,(49753/125000)⟩⟩, .regular ⟨.polynomial 31,[15, 102, 100],⟨areaIndex (5,6,9),true,(183749/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 101, 99],⟨areaIndex (6,8,9),true,(313571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[96, 4, 140, 147, 154, 20],⟨areaIndex (0,2,6),true,(49023/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(49023/500000)⟩, ⟨areaIndex (6,8,9),true,(313571/1000000)⟩, ⟨areaIndex (5,6,9),true,(183749/500000)⟩,
   ⟨areaIndex (4,6,9),true,(49753/125000)⟩, ⟨areaIndex (4,5,7),true,(19841/50000)⟩, ⟨areaIndex (3,6,9),true,(396757/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(444321/1000000)⟩, ⟨areaIndex (2,5,9),true,(324713/1000000)⟩, ⟨areaIndex (2,4,8),true,(19841/50000)⟩,
   ⟨areaIndex (2,3,8),false,(4211/6250)⟩, ⟨areaIndex (1,5,7),true,(183749/500000)⟩, ⟨areaIndex (0,1,3),true,(307571/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[97, 5, 141, 148, 159, 26, 137],⟨areaIndex (1,2,6),true,(61649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,4,5, false⟩,[98, 6, 142, 149, 146, 116, 109],⟨areaIndex (4,5,6),true,(33903/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,3,4, false⟩,[97, 4, 143, 81, 152, 117, 115],⟨areaIndex (3,4,6),true,(68203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[98, 108, 30, 34, 160, 94],⟨areaIndex (1,5,7),false,(131493/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[97, 24, 16, 138, 136, 1, 7],⟨areaIndex (4,6,7),true,(1787/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[97, 3, 136, 137, 139, 35, 11],⟨areaIndex (3,6,7),true,(66609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[2, 24, 135, 137, 143, 13, 123],⟨areaIndex (2,6,9),true,(7861/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[57, 119, 29, 133, 144, 100, 98],⟨areaIndex (1,8,9),false,(773649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[58, 120, 30, 134, 136, 96],⟨areaIndex (2,4,8),false,(121069/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[59, 121, 31, 135, 98, 96],⟨areaIndex (2,8,9),false,(187031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[60, 122, 32, 136, 3, 93, 56],⟨areaIndex (6,8,9),false,(520691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[20, 26, 129, 44, 138, 33],⟨areaIndex (2,5,7),true,(138933/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(138933/1000000)⟩, ⟨areaIndex (6,8,9),false,(520691/1000000)⟩, ⟨areaIndex (2,8,9),false,(187031/500000)⟩,
   ⟨areaIndex (2,4,8),false,(121069/200000)⟩, ⟨areaIndex (1,8,9),false,(773649/1000000)⟩, ⟨areaIndex (2,6,9),true,(7861/62500)⟩,
   ⟨areaIndex (3,6,7),true,(66609/500000)⟩, ⟨areaIndex (4,6,7),true,(1787/12500)⟩, ⟨areaIndex (1,5,7),false,(131493/200000)⟩,
   ⟨areaIndex (3,4,6),true,(68203/500000)⟩, ⟨areaIndex (4,5,6),true,(33903/100000)⟩, ⟨areaIndex (1,2,6),true,(61649/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[100, 16, 0, 135, 140, 139],⟨areaIndex (2,3,7),true,(3641/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[4, 27, 131, 136, 63, 128, 98],⟨areaIndex (3,5,7),false,(127847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 115, 131, 132, 167, 85, 156],⟨areaIndex (0,5,7),true,(371117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 116, 132, 133, 143, 129, 128],⟨areaIndex (3,4,7),true,(107969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 122, 31, 128, 143, 4],⟨areaIndex (2,5,8),true,(17657/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[100, 120, 37, 11, 43, 16, 154],⟨areaIndex (1,2,7),true,(141477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[7, 119, 121, 35, 159, 157],⟨areaIndex (0,7,9),true,(28113/200000)⟩⟩, .regular ⟨.polynomial 35,[69, 2, 131],⟨areaIndex (2,3,8),false,(84093/125000)⟩⟩,
   .regular ⟨.polynomial 3,[179, 166, 31, 41, 120],⟨areaIndex (0,1,9),true,(64869/500000)⟩⟩, .regular ⟨.polynomial 36,[148, 139, 8, 4, 1],⟨areaIndex (2,5,7),true,(69739/500000)⟩⟩,
   .regular ⟨.polynomial 37,[149, 128, 0, 134, 8],⟨areaIndex (2,5,8),true,(17667/125000)⟩⟩, .regular ⟨.polynomial 13,[2, 139, 162, 160, 15],⟨areaIndex (0,2,9),true,(32553/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(32553/250000)⟩, ⟨areaIndex (2,5,8),true,(17667/125000)⟩, ⟨areaIndex (2,5,7),true,(69739/500000)⟩,
   ⟨areaIndex (0,1,9),true,(64869/500000)⟩, ⟨areaIndex (2,3,8),false,(84093/125000)⟩, ⟨areaIndex (0,7,9),true,(28113/200000)⟩,
   ⟨areaIndex (1,2,7),true,(141477/1000000)⟩, ⟨areaIndex (2,5,8),true,(17657/125000)⟩, ⟨areaIndex (3,4,7),true,(107969/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(371117/1000000)⟩, ⟨areaIndex (3,5,7),false,(127847/200000)⟩, ⟨areaIndex (2,3,7),true,(3641/31250)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[170, 129, 5, 135, 119],⟨areaIndex (3,7,9),true,(10683/62500)⟩⟩, .regular ⟨.polynomial 38,[169, 130, 6, 133, 120],⟨areaIndex (4,7,9),true,(163201/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[154, 105, 141, 26, 150, 174, 76],⟨areaIndex (0,4,6),true,(108829/1000000)⟩⟩, .regular ⟨.polynomial 17,[130, 162, 132, 43, 29, 161, 120],⟨areaIndex (5,6,7),true,(36669/200000)⟩⟩,
   .regular ⟨.polynomial 18,[129, 44, 29, 162, 131, 161, 121],⟨areaIndex (6,7,8),true,(128559/1000000)⟩⟩, .regular ⟨.polynomial 19,[157, 160, 144, 28, 156, 161, 117],⟨areaIndex (1,3,6),true,(121743/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[158, 40, 145, 12, 154, 164, 80],⟨areaIndex (1,4,7),true,(147743/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 135, 149, 142, 157, 136, 118],⟨areaIndex (3,7,8),true,(129239/500000)⟩⟩,
   .regular ⟨.polynomial 24,[155, 136, 150, 140, 40, 137, 119],⟨areaIndex (4,7,8),true,(212303/1000000)⟩⟩, .regular ⟨.polynomial 25,[189, 181, 3],⟨areaIndex (0,1,3),true,(307743/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 3, 157],⟨areaIndex (1,2,4),true,(19111/50000)⟩⟩, .regular ⟨.polynomial 42,[85, 12, 147],⟨areaIndex (2,3,8),false,(84083/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(84083/125000)⟩, ⟨areaIndex (1,2,4),true,(19111/50000)⟩, ⟨areaIndex (0,1,3),true,(307743/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(212303/1000000)⟩, ⟨areaIndex (3,7,8),true,(129239/500000)⟩, ⟨areaIndex (1,4,7),true,(147743/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(121743/1000000)⟩, ⟨areaIndex (6,7,8),true,(128559/1000000)⟩, ⟨areaIndex (5,6,7),true,(36669/200000)⟩,
   ⟨areaIndex (0,4,6),true,(108829/1000000)⟩, ⟨areaIndex (4,7,9),true,(163201/1000000)⟩, ⟨areaIndex (3,7,9),true,(10683/62500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[14, 153, 141],⟨areaIndex (2,5,9),true,(162739/500000)⟩⟩, .regular ⟨.polynomial 28,[149, 5, 143],⟨areaIndex (3,5,7),true,(222239/500000)⟩⟩,
   .regular ⟨.polynomial 29,[32, 13, 141],⟨areaIndex (3,6,9),true,(198573/500000)⟩⟩, .regular ⟨.polynomial 30,[148, 6, 145],⟨areaIndex (4,5,7),true,(398303/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 14, 143],⟨areaIndex (4,6,9),true,(399161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,4,5, false⟩,[138, 2, 182, 189, 186, 156, 149],⟨areaIndex (4,5,6),true,(169609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[138, 1, 183, 15, 201, 7, 179],⟨areaIndex (1,2,6),true,(12377/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[138, 148, 24, 28, 200, 134],⟨areaIndex (1,5,7),false,(657393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[136, 2, 175, 176, 178, 28, 6],⟨areaIndex (3,6,7),true,(26649/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[1, 17, 174, 176, 182, 8, 162],⟨areaIndex (2,6,9),true,(1967/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[96, 158, 23, 172, 183, 139, 137],⟨areaIndex (1,8,9),false,(154677/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[97, 159, 24, 173, 175, 135],⟨areaIndex (2,4,8),false,(75517/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(75517/125000)⟩, ⟨areaIndex (1,8,9),false,(154677/200000)⟩, ⟨areaIndex (2,6,9),true,(1967/15625)⟩,
   ⟨areaIndex (3,6,7),true,(26649/200000)⟩, ⟨areaIndex (1,5,7),false,(657393/1000000)⟩, ⟨areaIndex (1,2,6),true,(12377/100000)⟩,
   ⟨areaIndex (4,5,6),true,(169609/500000)⟩, ⟨areaIndex (4,6,9),true,(399161/1000000)⟩, ⟨areaIndex (4,5,7),true,(398303/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(198573/500000)⟩, ⟨areaIndex (3,5,7),true,(222239/500000)⟩, ⟨areaIndex (2,5,9),true,(162739/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[98, 160, 25, 174, 137, 135],⟨areaIndex (2,8,9),false,(186901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[99, 161, 26, 175, 3, 132, 95],⟨areaIndex (6,8,9),false,(13017/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[14, 18, 168, 37, 177, 27],⟨areaIndex (2,5,7),true,(139509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[139, 11, 0, 174, 179, 178],⟨areaIndex (2,3,7),true,(14577/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[4, 19, 170, 175, 102, 167, 137],⟨areaIndex (3,5,7),false,(638699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 154, 170, 171, 181, 167, 166],⟨areaIndex (3,4,7),true,(107979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 160, 22, 166, 181, 3],⟨areaIndex (2,5,8),true,(141459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[5, 156, 158, 26, 196, 194],⟨areaIndex (0,7,9),true,(17571/125000)⟩⟩,
   .regular ⟨.polynomial 35,[106, 1, 168],⟨areaIndex (2,3,8),false,(672541/1000000)⟩⟩, .regular ⟨.polynomial 3,[216, 203, 23, 33, 157],⟨areaIndex (0,1,9),true,(13017/100000)⟩⟩,
   .regular ⟨.polynomial 36,[185, 176, 6, 3, 1],⟨areaIndex (2,5,7),true,(69789/500000)⟩⟩, .regular ⟨.polynomial 37,[186, 165, 0, 171, 6],⟨areaIndex (2,5,8),true,(141469/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(141469/1000000)⟩, ⟨areaIndex (2,5,7),true,(69789/500000)⟩, ⟨areaIndex (0,1,9),true,(13017/100000)⟩,
   ⟨areaIndex (2,3,8),false,(672541/1000000)⟩, ⟨areaIndex (0,7,9),true,(17571/125000)⟩, ⟨areaIndex (2,5,8),true,(141459/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(107979/1000000)⟩, ⟨areaIndex (3,5,7),false,(638699/1000000)⟩, ⟨areaIndex (2,3,7),true,(14577/125000)⟩,
   ⟨areaIndex (2,5,7),true,(139509/1000000)⟩, ⟨areaIndex (6,8,9),false,(13017/25000)⟩, ⟨areaIndex (2,8,9),false,(186901/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[2, 176, 199, 197, 13],⟨areaIndex (0,2,9),true,(32603/250000)⟩⟩, .regular ⟨.polynomial 14,[207, 166, 5, 172, 156],⟨areaIndex (3,7,9),true,(17093/100000)⟩⟩,
   .regular ⟨.polynomial 19,[190, 193, 177, 19, 189, 194, 150],⟨areaIndex (1,3,6),true,(60897/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 167, 181, 174, 189, 168, 150],⟨areaIndex (3,7,8),true,(517/2000)⟩⟩,
   .regular ⟨.polynomial 25,[220, 212, 1],⟨areaIndex (0,1,3),true,(153897/500000)⟩⟩, .regular ⟨.polynomial 28,[177, 1, 171],⟨areaIndex (3,5,7),true,(889/2000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 4, 169],⟨areaIndex (3,6,9),true,(15887/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,4,5, false⟩,[164, 0, 208, 215, 212, 182, 175],⟨areaIndex (4,5,6),true,(10601/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[160, 0, 199, 200, 202, 14, 2],⟨areaIndex (3,6,7),true,(133249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[119, 181, 9, 195, 206, 162, 160],⟨areaIndex (1,8,9),false,(773353/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 8, 173],⟨areaIndex (3,6,9),true,(397179/1000000)⟩⟩, .regular ⟨.polynomial 3,[230, 217, 6, 10, 171],⟨areaIndex (0,1,9),true,(26051/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(26051/200000)⟩, ⟨areaIndex (3,6,9),true,(397179/1000000)⟩, ⟨areaIndex (1,8,9),false,(773353/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(133249/1000000)⟩, ⟨areaIndex (4,5,6),true,(10601/31250)⟩, ⟨areaIndex (3,6,9),true,(15887/40000)⟩,
   ⟨areaIndex (3,5,7),true,(889/2000)⟩, ⟨areaIndex (0,1,3),true,(153897/500000)⟩, ⟨areaIndex (3,7,8),true,(517/2000)⟩,
   ⟨areaIndex (1,3,6),true,(60897/500000)⟩, ⟨areaIndex (3,7,9),true,(17093/100000)⟩, ⟨areaIndex (0,2,9),true,(32603/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[0, 188, 211, 209, 2],⟨areaIndex (0,2,9),true,(130449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[170, 2, 214, 221, 228, 0],⟨areaIndex (0,2,6),true,(491/5000)⟩⟩,
   .regular ⟨.polynomial 44,[202, 153, 189, 0, 198, 222, 124],⟨areaIndex (0,4,6),true,(21769/200000)⟩⟩, .regular ⟨.polynomial 48,[231, 0, 207],⟨areaIndex (0,1,4),true,(58969/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(58969/200000)⟩, ⟨areaIndex (0,4,6),true,(21769/200000)⟩, ⟨areaIndex (0,2,6),true,(491/5000)⟩,
   ⟨areaIndex (0,2,9),true,(130449/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(58969/200000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(163489/1000000)⟩, ⟨areaIndex (0,5,8),true,(162079/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(62631/500000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(17571/125000)⟩,
   ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(36963/200000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(397179/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmmStage1
