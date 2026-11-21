module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(597411/1000000)), ((74899/500000),(201211/500000)), ((641869/1000000),(440367/500000)), ((51/80),(907/1000)), ((641869/1000000),(440367/500000)), ((195439/250000),(1)), ((171849/1000000),(592529/1000000)), ((63617/500000),(473627/1000000)), ((49613/100000),(393867/500000)), ((246457/1000000),(17849/31250)), ((38497/250000),(70551/200000)), ((324287/500000),(892681/1000000)), ((794643/1000000),(1)), ((127233/1000000),(93217/200000))]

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
   Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (0,6,9) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (0,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(397352329941/500000000000)⟩, ⟨areaIndex (3,5,9),false,(798865201/1000000000)⟩, ⟨areaIndex (2,3,5),false,(940306183/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(189606516323/250000000000)⟩, ⟨areaIndex (1,5,9),false,(92002060083/100000000000)⟩, ⟨areaIndex (1,5,8),false,(168339414219/500000000000)⟩,
   ⟨areaIndex (1,5,7),false,(11304622251/15625000000)⟩, ⟨areaIndex (1,3,9),false,(331479731467/500000000000)⟩, ⟨areaIndex (1,2,5),false,(91367/125000)⟩,
   ⟨areaIndex (1,2,3),false,(82869869/125000000)⟩, ⟨areaIndex (0,5,9),false,(620833/1000000)⟩, ⟨areaIndex (0,4,5),false,(273394365711/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(620833/1000000)⟩, ⟨areaIndex (0,2,4),false,(440367/500000)⟩, ⟨areaIndex (0,1,9),false,(144434656963/250000000000)⟩,
   ⟨areaIndex (0,1,5),false,(124918428763/500000000000)⟩, ⟨areaIndex (0,1,4),false,(86021356279/125000000000)⟩, ⟨areaIndex (0,1,3),false,(360998212279/500000000000)⟩,
   ⟨areaIndex (0,1,2),false,(54583650837/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(25871214949/62500000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(91834228237/250000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(1413484789/1953125000)⟩, ⟨areaIndex (1,3,4),true,(20468627/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(34728016889/250000000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(64961720837/500000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(641869/1000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(49371898891/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(336375084857/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(208932383367/500000000000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (397352329941/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (798865201/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (940306183/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (189606516323/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (92002060083/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (168339414219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (11304622251/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (331479731467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (91367/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (82869869/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (273394365711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (144434656963/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (124918428763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (86021356279/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (360998212279/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (54583650837/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (25871214949/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (91834228237/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1413484789/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (20468627/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (34728016889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (64961720837/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (641869/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (49371898891/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (336375084857/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (208932383367/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 6 1 2 3 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 6 1 2 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 2 0 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 0 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 5 6 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 9 2 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 1 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 6 0 1 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 8 0 1 3 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 8 0 1 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,6,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,5,6)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,5,6,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,7) 6

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,1,9) 6

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,5,7) 6

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,1,2,6)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,2) 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,5,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 5 9 1 3 6 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,6,7,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[68, 58, 66, 59, 16],⟨areaIndex (0,5,7),true,(26377/200000)⟩⟩, .regular ⟨.polynomial 1,[72, 44, 69, 51, 15],⟨areaIndex (1,2,5),true,(70023/200000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 47, 67, 48, 19],⟨areaIndex (1,7,8),true,(38667/250000)⟩⟩, .regular ⟨.polynomial 3,[47, 44, 46, 45, 9],⟨areaIndex (1,6,9),true,(50581/500000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 25, 47, 30, 5],⟨areaIndex (1,5,8),true,(82521/500000)⟩⟩, .regular ⟨.polynomial 4,[53, 26, 48, 31, 10],⟨areaIndex (3,5,9),true,(391609/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[42, 27, 40, 31, 6],⟨areaIndex (2,5,8),true,(14233/125000)⟩⟩, .regular ⟨.polynomial 6,[52, 30, 4, 33, 12],⟨areaIndex (3,7,8),true,(2253/15625)⟩⟩,
   .regular ⟨.polynomial 7,[72, 30, 61, 51, 18],⟨areaIndex (1,7,9),true,(72877/500000)⟩⟩, .regular ⟨.polynomial 8,[69, 31, 62, 3, 19],⟨areaIndex (3,7,9),true,(12557/125000)⟩⟩,
   .regular ⟨.polynomial 9,[62, 66, 50, 77, 58, 72, 18],⟨areaIndex (0,3,6),true,(107939/500000)⟩⟩, .regular ⟨.polynomial 10,[45, 78, 54, 73, 61, 67, 19],⟨areaIndex (0,6,9),true,(135631/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(135631/1000000)⟩, ⟨areaIndex (0,3,6),true,(107939/500000)⟩, ⟨areaIndex (3,7,9),true,(12557/125000)⟩,
   ⟨areaIndex (1,7,9),true,(72877/500000)⟩, ⟨areaIndex (3,7,8),true,(2253/15625)⟩, ⟨areaIndex (2,5,8),true,(14233/125000)⟩,
   ⟨areaIndex (3,5,9),true,(391609/1000000)⟩, ⟨areaIndex (1,5,8),true,(82521/500000)⟩, ⟨areaIndex (1,6,9),true,(50581/500000)⟩,
   ⟨areaIndex (1,7,8),true,(38667/250000)⟩, ⟨areaIndex (1,2,5),true,(70023/200000)⟩, ⟨areaIndex (0,5,7),true,(26377/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[11, 62, 34, 83, 65, 10, 22],⟨areaIndex (1,2,7),true,(28499/250000)⟩⟩, .regular ⟨.polynomial 12,[35, 83, 66, 61, 67, 59, 20],⟨areaIndex (0,5,7),true,(199277/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 62, 36, 61, 38, 60, 21],⟨areaIndex (5,6,7),true,(30741/200000)⟩⟩, .regular ⟨.polynomial 14,[38, 65, 47, 58, 8, 6, 18],⟨areaIndex (2,5,7),true,(59193/500000)⟩⟩,
   .regular ⟨.polynomial 15,[65, 0, 45, 14, 62, 52, 18],⟨areaIndex (1,4,7),true,(123883/1000000)⟩⟩, .regular ⟨.polynomial 16,[85, 50, 60, 79, 71, 68, 31],⟨areaIndex (2,5,6),true,(42899/250000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 49, 39, 5, 61, 50, 21],⟨areaIndex (2,5,7),true,(29829/250000)⟩⟩, .regular ⟨.polynomial 18,[89, 42, 65, 74, 85, 45, 24],⟨areaIndex (0,3,7),true,(109091/500000)⟩⟩,
   .regular ⟨.polynomial 19,[89, 43, 3, 75, 86, 45, 25],⟨areaIndex (0,4,7),true,(204203/1000000)⟩⟩, .regular ⟨.polynomial 20,[88, 9, 17],⟨areaIndex (0,1,9),true,(329793/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 75, 12],⟨areaIndex (0,3,9),true,(205819/500000)⟩⟩, .regular ⟨.polynomial 22,[9, 76, 45],⟨areaIndex (0,5,9),true,(385277/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(385277/1000000)⟩, ⟨areaIndex (0,3,9),true,(205819/500000)⟩, ⟨areaIndex (0,1,9),true,(329793/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(204203/1000000)⟩, ⟨areaIndex (0,3,7),true,(109091/500000)⟩, ⟨areaIndex (2,5,7),true,(29829/250000)⟩,
   ⟨areaIndex (2,5,6),true,(42899/250000)⟩, ⟨areaIndex (1,4,7),true,(123883/1000000)⟩, ⟨areaIndex (2,5,7),true,(59193/500000)⟩,
   ⟨areaIndex (5,6,7),true,(30741/200000)⟩, ⟨areaIndex (0,5,7),true,(199277/1000000)⟩, ⟨areaIndex (1,2,7),true,(28499/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[75, 68, 6],⟨areaIndex (1,2,5),true,(89399/250000)⟩⟩, .regular ⟨.polynomial 24,[69, 67, 10],⟨areaIndex (1,5,7),true,(67941/200000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 57, 48],⟨areaIndex (2,5,9),true,(76329/250000)⟩⟩, .regular ⟨.polynomial 26,[53, 19, 50],⟨areaIndex (3,5,7),true,(20637/62500)⟩⟩,
   .support 27 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [94, 46] ⟨areaIndex (0,2,7),true,(39977/250000)⟩, .regular ⟨.polynomial 28,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[48, 81, 92, 97, 16, 4, 11],⟨areaIndex (5,6,7),true,(183283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[49, 82, 93, 98, 7, 74, 4],⟨areaIndex (5,6,9),true,(202563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[50, 83, 94, 99, 85, 23, 63],⟨areaIndex (6,7,9),true,(20847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[46, 68, 12, 4, 10, 70, 60],⟨areaIndex (3,7,9),true,(63323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[45, 59, 89, 91, 100, 17, 8],⟨areaIndex (1,7,8),true,(186973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[46, 60, 90, 92, 15, 64, 7],⟨areaIndex (3,7,8),true,(77317/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(77317/500000)⟩, ⟨areaIndex (1,7,8),true,(186973/1000000)⟩, ⟨areaIndex (3,7,9),true,(63323/500000)⟩,
   ⟨areaIndex (6,7,9),true,(20847/200000)⟩, ⟨areaIndex (5,6,9),true,(202563/500000)⟩, ⟨areaIndex (5,6,7),true,(183283/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,7),true,(39977/250000)⟩, ⟨areaIndex (3,5,7),true,(20637/62500)⟩,
   ⟨areaIndex (2,5,9),true,(76329/250000)⟩, ⟨areaIndex (1,5,7),true,(67941/200000)⟩, ⟨areaIndex (1,2,5),true,(89399/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[47, 61, 91, 93, 13, 63, 30],⟨areaIndex (3,8,9),true,(197983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[47, 59, 90, 23, 52, 51],⟨areaIndex (0,1,7),false,(17683/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[48, 60, 91, 24, 109, 13, 88],⟨areaIndex (1,2,7),true,(80249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[49, 61, 92, 25, 107, 43],⟨areaIndex (1,5,7),false,(315227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[50, 62, 93, 26, 18, 83],⟨areaIndex (1,7,9),true,(76681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, true⟩,[51, 63, 94, 27, 53, 42],⟨areaIndex (3,5,7),false,(40783/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[51, 81, 88, 3, 111, 105, 103],⟨areaIndex (0,4,7),true,(2307/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[3, 12, 85, 87, 86, 2],⟨areaIndex (1,6,9),true,(31249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[4, 13, 86, 88, 94, 17, 75],⟨areaIndex (2,6,9),true,(124319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[48, 64, 4, 10, 94, 73, 72],⟨areaIndex (3,4,7),true,(4067/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,6, false⟩,[16, 72, 39, 84, 108, 35, 102],⟨areaIndex (0,6,8),true,(4337/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[17, 73, 40, 85, 17],⟨areaIndex (2,3,8),false,(87517/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(87517/125000)⟩, ⟨areaIndex (0,6,8),true,(4337/40000)⟩, ⟨areaIndex (3,4,7),true,(4067/40000)⟩,
   ⟨areaIndex (2,6,9),true,(124319/1000000)⟩, ⟨areaIndex (1,6,9),true,(31249/250000)⟩, ⟨areaIndex (0,4,7),true,(2307/10000)⟩,
   ⟨areaIndex (3,5,7),false,(40783/62500)⟩, ⟨areaIndex (1,7,9),true,(76681/500000)⟩, ⟨areaIndex (1,5,7),false,(315227/500000)⟩,
   ⟨areaIndex (1,2,7),true,(80249/500000)⟩, ⟨areaIndex (0,1,7),false,(17683/40000)⟩, ⟨areaIndex (3,8,9),true,(197983/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[0, 12, 80, 87, 110, 37, 1],⟨areaIndex (0,6,7),true,(11137/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[7, 72, 13, 75, 38, 105, 0],⟨areaIndex (0,6,8),true,(113131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[51, 71, 13, 76, 20, 87],⟨areaIndex (2,3,8),false,(684997/1000000)⟩⟩, .regular ⟨.polynomial 29,[93, 18],⟨areaIndex (1,5,9),true,(140817/200000)⟩⟩,
   .regular ⟨.polynomial 30,[119, 3, 94],⟨areaIndex (0,1,7),true,(29737/100000)⟩⟩, .regular ⟨.polynomial 31,[120, 41, 9],⟨areaIndex (0,1,9),true,(353627/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 100, 93],⟨areaIndex (1,2,3),true,(173249/500000)⟩⟩, .regular ⟨.polynomial 33,[81, 19, 78],⟨areaIndex (3,5,7),true,(170317/500000)⟩⟩,
   .regular ⟨.polynomial 3,[100, 15, 4, 98, 16],⟨areaIndex (1,6,9),true,(31621/250000)⟩⟩, .regular ⟨.polynomial 4,[105, 78, 5, 83, 58],⟨areaIndex (1,5,8),true,(20777/125000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 80, 111, 6, 68],⟨areaIndex (1,7,9),true,(158443/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 115, 99, 126, 107, 121, 67],⟨areaIndex (0,3,6),true,(112233/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(112233/500000)⟩, ⟨areaIndex (1,7,9),true,(158443/1000000)⟩, ⟨areaIndex (1,5,8),true,(20777/125000)⟩,
   ⟨areaIndex (1,6,9),true,(31621/250000)⟩, ⟨areaIndex (3,5,7),true,(170317/500000)⟩, ⟨areaIndex (1,2,3),true,(173249/500000)⟩,
   ⟨areaIndex (0,1,9),true,(353627/1000000)⟩, ⟨areaIndex (0,1,7),true,(29737/100000)⟩, ⟨areaIndex (1,5,9),true,(140817/200000)⟩,
   ⟨areaIndex (2,3,8),false,(684997/1000000)⟩, ⟨areaIndex (0,6,8),true,(113131/1000000)⟩, ⟨areaIndex (0,6,7),true,(11137/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[33, 127, 8, 122, 110, 116, 68],⟨areaIndex (0,6,9),true,(140263/1000000)⟩⟩, .regular ⟨.polynomial 12,[83, 131, 114, 109, 37, 107, 68],⟨areaIndex (0,5,7),true,(107093/500000)⟩⟩,
   .regular ⟨.polynomial 13,[29, 110, 84, 109, 30, 108, 69],⟨areaIndex (5,6,7),true,(91831/500000)⟩⟩, .regular ⟨.polynomial 16,[131, 18, 11, 125, 39, 114, 77],⟨areaIndex (2,5,6),true,(195369/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 95, 85, 25, 12, 96, 67],⟨areaIndex (2,5,7),true,(126399/1000000)⟩⟩, .regular ⟨.polynomial 18,[135, 88, 111, 120, 12, 91, 70],⟨areaIndex (0,3,7),true,(27907/125000)⟩⟩,
   .regular ⟨.polynomial 20,[133, 5, 9],⟨areaIndex (0,1,9),true,(359747/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 120, 33],⟨areaIndex (0,3,9),true,(221451/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 121, 90],⟨areaIndex (0,5,9),true,(200093/500000)⟩⟩, .regular ⟨.polynomial 23,[120, 113, 5],⟨areaIndex (1,2,5),true,(381369/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[114, 112, 7],⟨areaIndex (1,5,7),true,(184831/500000)⟩⟩, .regular ⟨.polynomial 25,[6, 102, 93],⟨areaIndex (2,5,9),true,(312399/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(312399/1000000)⟩, ⟨areaIndex (1,5,7),true,(184831/500000)⟩, ⟨areaIndex (1,2,5),true,(381369/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(200093/500000)⟩, ⟨areaIndex (0,3,9),true,(221451/500000)⟩, ⟨areaIndex (0,1,9),true,(359747/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(27907/125000)⟩, ⟨areaIndex (2,5,7),true,(126399/1000000)⟩, ⟨areaIndex (2,5,6),true,(195369/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(91831/500000)⟩, ⟨areaIndex (0,5,7),true,(107093/500000)⟩, ⟨areaIndex (0,6,9),true,(140263/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 27 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [19, 90] ⟨areaIndex (0,2,7),true,(170437/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[91, 124, 135, 140, 11, 2, 8],⟨areaIndex (5,6,7),true,(24613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[92, 125, 136, 141, 127, 15, 105],⟨areaIndex (6,7,9),true,(106937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[88, 110, 32, 2, 7, 112, 102],⟨areaIndex (3,7,9),true,(129947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[87, 101, 131, 133, 10, 30, 20],⟨areaIndex (3,7,8),true,(162997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[87, 99, 130, 15, 148, 7, 127],⟨areaIndex (1,2,7),true,(164059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[88, 100, 131, 16, 11, 26],⟨areaIndex (1,7,9),true,(498/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[39, 5, 121, 123, 27, 0],⟨areaIndex (1,6,9),true,(127369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[40, 6, 122, 124, 130, 8, 111],⟨areaIndex (2,6,9),true,(31341/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[30, 4, 113, 120, 143, 21, 31],⟨areaIndex (0,6,7),true,(113581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[40, 105, 5, 108, 22, 138, 0],⟨areaIndex (0,6,8),true,(11467/100000)⟩⟩, .regular ⟨.polynomial 29,[125, 8],⟨areaIndex (1,5,9),true,(706787/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(706787/1000000)⟩, ⟨areaIndex (0,6,8),true,(11467/100000)⟩, ⟨areaIndex (0,6,7),true,(113581/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(31341/250000)⟩, ⟨areaIndex (1,6,9),true,(127369/1000000)⟩, ⟨areaIndex (1,7,9),true,(498/3125)⟩,
   ⟨areaIndex (1,2,7),true,(164059/1000000)⟩, ⟨areaIndex (3,7,8),true,(162997/1000000)⟩, ⟨areaIndex (3,7,9),true,(129947/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(106937/1000000)⟩, ⟨areaIndex (5,6,7),true,(24613/125000)⟩, ⟨areaIndex (0,2,7),true,(170437/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[151, 2, 126],⟨areaIndex (0,1,7),true,(299581/1000000)⟩⟩, .regular ⟨.polynomial 31,[152, 24, 5],⟨areaIndex (0,1,9),true,(45079/125000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 132, 125],⟨areaIndex (1,2,3),true,(350059/1000000)⟩⟩, .regular ⟨.polynomial 34,[131, 129, 13],⟨areaIndex (1,5,7),true,(47863/125000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 11, 111],⟨areaIndex (3,5,7),true,(348997/1000000)⟩⟩, .regular ⟨.polynomial 35,[160, 131, 156, 11, 51],⟨areaIndex (1,2,6),true,(93207/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[134, 11, 6, 132, 50],⟨areaIndex (1,6,9),true,(127767/1000000)⟩⟩, .regular ⟨.polynomial 4,[139, 112, 7, 117, 92],⟨areaIndex (1,5,8),true,(16653/100000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 114, 145, 8, 102],⟨areaIndex (1,7,9),true,(79949/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 149, 133, 160, 141, 155, 101],⟨areaIndex (0,3,6),true,(224919/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 161, 10, 156, 144, 150, 102],⟨areaIndex (0,6,9),true,(35377/250000)⟩⟩, .regular ⟨.polynomial 12,[117, 165, 148, 143, 26, 141, 102],⟨areaIndex (0,5,7),true,(216277/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(216277/1000000)⟩, ⟨areaIndex (0,6,9),true,(35377/250000)⟩, ⟨areaIndex (0,3,6),true,(224919/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(79949/500000)⟩, ⟨areaIndex (1,5,8),true,(16653/100000)⟩, ⟨areaIndex (1,6,9),true,(127767/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(93207/1000000)⟩, ⟨areaIndex (3,5,7),true,(348997/1000000)⟩, ⟨areaIndex (1,5,7),true,(47863/125000)⟩,
   ⟨areaIndex (1,2,3),true,(350059/1000000)⟩, ⟨areaIndex (0,1,9),true,(45079/125000)⟩, ⟨areaIndex (0,1,7),true,(299581/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[164, 15, 12, 158, 27, 6, 110],⟨areaIndex (2,5,6),true,(39703/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 128, 118, 19, 13, 129, 100],⟨areaIndex (2,5,7),true,(25441/200000)⟩⟩,
   .regular ⟨.polynomial 18,[168, 121, 144, 153, 13, 124, 103],⟨areaIndex (0,3,7),true,(223867/1000000)⟩⟩, .regular ⟨.polynomial 36,[166, 161, 9],⟨areaIndex (0,1,2),true,(279207/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[167, 5, 9],⟨areaIndex (0,1,9),true,(14491/40000)⟩⟩, .regular ⟨.polynomial 21,[2, 154, 25],⟨areaIndex (0,3,9),true,(223407/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 155, 124],⟨areaIndex (0,5,9),true,(402277/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 147, 6],⟨areaIndex (1,2,5),true,(192361/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 135, 126],⟨areaIndex (2,5,9),true,(62641/200000)⟩⟩, .support 27 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [20, 123] ⟨areaIndex (0,2,7),true,(21463/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[124, 16, 168, 173, 10, 18, 8],⟨areaIndex (5,6,7),true,(8027/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[125, 17, 169, 174, 160, 14, 138],⟨areaIndex (6,7,9),true,(107247/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(107247/1000000)⟩, ⟨areaIndex (5,6,7),true,(8027/40000)⟩, ⟨areaIndex (0,2,7),true,(21463/125000)⟩,
   ⟨areaIndex (2,5,9),true,(62641/200000)⟩, ⟨areaIndex (1,2,5),true,(192361/500000)⟩, ⟨areaIndex (0,5,9),true,(402277/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(223407/500000)⟩, ⟨areaIndex (0,1,9),true,(14491/40000)⟩, ⟨areaIndex (0,1,2),true,(279207/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(223867/1000000)⟩, ⟨areaIndex (2,5,7),true,(25441/200000)⟩, ⟨areaIndex (2,5,6),true,(39703/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[70, 150, 26, 175, 8, 30],⟨areaIndex (1,2,6),true,(373/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[122, 144, 66, 3, 7, 146, 136],⟨areaIndex (3,7,9),true,(3259/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[121, 135, 165, 167, 11, 64, 21],⟨areaIndex (3,7,8),true,(164523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[121, 133, 164, 15, 11, 7, 161],⟨areaIndex (1,2,7),true,(164593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[122, 134, 165, 16, 11, 28],⟨areaIndex (1,7,9),true,(10009/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[73, 6, 155, 157, 29, 0],⟨areaIndex (1,6,9),true,(127883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[74, 7, 156, 158, 164, 9, 145],⟨areaIndex (2,6,9),true,(125483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[64, 4, 147, 154, 177, 21, 32],⟨areaIndex (0,6,7),true,(28463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[74, 139, 5, 142, 22, 172, 0],⟨areaIndex (0,6,8),true,(114773/1000000)⟩⟩, .regular ⟨.polynomial 29,[159, 9],⟨areaIndex (1,5,9),true,(707097/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[185, 180, 9],⟨areaIndex (0,1,2),true,(1117/4000)⟩⟩, .regular ⟨.polynomial 30,[186, 3, 161],⟨areaIndex (0,1,7),true,(74963/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(74963/250000)⟩, ⟨areaIndex (0,1,2),true,(1117/4000)⟩, ⟨areaIndex (1,5,9),true,(707097/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(114773/1000000)⟩, ⟨areaIndex (0,6,7),true,(28463/250000)⟩, ⟨areaIndex (2,6,9),true,(125483/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(127883/1000000)⟩, ⟨areaIndex (1,7,9),true,(10009/62500)⟩, ⟨areaIndex (1,2,7),true,(164593/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(164523/1000000)⟩, ⟨areaIndex (3,7,9),true,(3259/25000)⟩, ⟨areaIndex (1,2,6),true,(373/4000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[187, 25, 6],⟨areaIndex (0,1,9),true,(362391/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 167, 160],⟨areaIndex (1,2,3),true,(350593/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[166, 164, 15],⟨areaIndex (1,5,7),true,(15467/40000)⟩⟩, .regular ⟨.polynomial 33,[149, 12, 146],⟨areaIndex (3,5,7),true,(350523/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 166, 191, 12, 86],⟨areaIndex (1,2,6),true,(93371/1000000)⟩⟩, .regular ⟨.polynomial 3,[169, 12, 7, 167, 85],⟨areaIndex (1,6,9),true,(127929/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[174, 147, 8, 152, 127],⟨areaIndex (1,5,8),true,(83283/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 149, 180, 9, 137],⟨areaIndex (1,7,9),true,(160207/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 184, 168, 195, 176, 190, 136],⟨areaIndex (0,3,6),true,(224987/1000000)⟩⟩, .regular ⟨.polynomial 10,[24, 196, 11, 191, 179, 185, 137],⟨areaIndex (0,6,9),true,(2833/20000)⟩⟩,
   .regular ⟨.polynomial 12,[152, 200, 183, 178, 27, 176, 137],⟨areaIndex (0,5,7),true,(21657/100000)⟩⟩, .regular ⟨.polynomial 16,[199, 16, 13, 193, 28, 6, 145],⟨areaIndex (2,5,6),true,(49759/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(49759/250000)⟩, ⟨areaIndex (0,5,7),true,(21657/100000)⟩, ⟨areaIndex (0,6,9),true,(2833/20000)⟩,
   ⟨areaIndex (0,3,6),true,(224987/1000000)⟩, ⟨areaIndex (1,7,9),true,(160207/1000000)⟩, ⟨areaIndex (1,5,8),true,(83283/500000)⟩,
   ⟨areaIndex (1,6,9),true,(127929/1000000)⟩, ⟨areaIndex (1,2,6),true,(93371/1000000)⟩, ⟨areaIndex (3,5,7),true,(350523/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(15467/40000)⟩, ⟨areaIndex (1,2,3),true,(350593/1000000)⟩, ⟨areaIndex (0,1,9),true,(362391/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[5, 163, 153, 20, 14, 164, 135],⟨areaIndex (2,5,7),true,(127313/1000000)⟩⟩, .regular ⟨.polynomial 18,[203, 156, 179, 188, 13, 159, 138],⟨areaIndex (0,3,7),true,(111971/500000)⟩⟩,
   .regular ⟨.polynomial 36,[201, 196, 9],⟨areaIndex (0,1,2),true,(279371/1000000)⟩⟩, .regular ⟨.polynomial 20,[202, 5, 9],⟨areaIndex (0,1,9),true,(362579/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 189, 26],⟨areaIndex (0,3,9),true,(223651/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 190, 159],⟨areaIndex (0,5,9),true,(40257/100000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 182, 6],⟨areaIndex (1,2,5),true,(385407/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 170, 161],⟨areaIndex (2,5,9),true,(313313/1000000)⟩⟩,
   .support 27 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [20, 158] ⟨areaIndex (0,2,7),true,(171859/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[159, 16, 203, 208, 10, 18, 8],⟨areaIndex (5,6,7),true,(50409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[160, 17, 204, 209, 195, 14, 173],⟨areaIndex (6,7,9),true,(107313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[105, 185, 27, 210, 8, 31],⟨areaIndex (1,2,6),true,(93397/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(93397/1000000)⟩, ⟨areaIndex (6,7,9),true,(107313/1000000)⟩, ⟨areaIndex (5,6,7),true,(50409/250000)⟩,
   ⟨areaIndex (0,2,7),true,(171859/1000000)⟩, ⟨areaIndex (2,5,9),true,(313313/1000000)⟩, ⟨areaIndex (1,2,5),true,(385407/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(40257/100000)⟩, ⟨areaIndex (0,3,9),true,(223651/500000)⟩, ⟨areaIndex (0,1,9),true,(362579/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(279371/1000000)⟩, ⟨areaIndex (0,3,7),true,(111971/500000)⟩, ⟨areaIndex (2,5,7),true,(127313/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[157, 179, 101, 3, 7, 181, 171],⟨areaIndex (3,7,9),true,(32603/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[156, 170, 200, 202, 11, 99, 21],⟨areaIndex (3,7,8),true,(32959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[156, 168, 199, 15, 11, 7, 196],⟨areaIndex (1,2,7),true,(2059/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[157, 169, 200, 16, 11, 29],⟨areaIndex (1,7,9),true,(40059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[108, 6, 190, 192, 30, 0],⟨areaIndex (1,6,9),true,(63971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[109, 7, 191, 193, 199, 9, 180],⟨areaIndex (2,6,9),true,(62749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[99, 4, 182, 189, 212, 21, 33],⟨areaIndex (0,6,7),true,(911/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[109, 174, 5, 177, 22, 207, 0],⟨areaIndex (0,6,8),true,(57393/500000)⟩⟩,
   .regular ⟨.polynomial 29,[194, 9],⟨areaIndex (1,5,9),true,(707163/1000000)⟩⟩, .regular ⟨.polynomial 37,[220, 215, 9],⟨areaIndex (0,1,2),true,(279397/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[221, 3, 196],⟨areaIndex (0,1,7),true,(2399/8000)⟩⟩, .regular ⟨.polynomial 31,[222, 25, 6],⟨areaIndex (0,1,9),true,(11331/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(11331/31250)⟩, ⟨areaIndex (0,1,7),true,(2399/8000)⟩, ⟨areaIndex (0,1,2),true,(279397/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(707163/1000000)⟩, ⟨areaIndex (0,6,8),true,(57393/500000)⟩, ⟨areaIndex (0,6,7),true,(911/8000)⟩,
   ⟨areaIndex (2,6,9),true,(62749/500000)⟩, ⟨areaIndex (1,6,9),true,(63971/500000)⟩, ⟨areaIndex (1,7,9),true,(40059/250000)⟩,
   ⟨areaIndex (1,2,7),true,(2059/12500)⟩, ⟨areaIndex (3,7,8),true,(32959/200000)⟩, ⟨areaIndex (3,7,9),true,(32603/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[9, 202, 195],⟨areaIndex (1,2,3),true,(1096/3125)⟩⟩, .regular ⟨.polynomial 34,[201, 199, 15],⟨areaIndex (1,5,7),true,(96909/250000)⟩⟩,
   .regular ⟨.polynomial 33,[184, 12, 181],⟨areaIndex (3,5,7),true,(70159/200000)⟩⟩, .regular ⟨.polynomial 35,[5, 201, 226, 12, 121],⟨areaIndex (1,2,6),true,(93429/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[204, 12, 7, 202, 120],⟨areaIndex (1,6,9),true,(7997/62500)⟩⟩, .regular ⟨.polynomial 4,[209, 182, 8, 187, 162],⟨areaIndex (1,5,8),true,(83287/500000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 184, 215, 9, 172],⟨areaIndex (1,7,9),true,(160247/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 219, 203, 230, 211, 225, 171],⟨areaIndex (0,3,6),true,(225003/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 231, 11, 226, 214, 220, 172],⟨areaIndex (0,6,9),true,(17709/125000)⟩⟩, .regular ⟨.polynomial 12,[187, 235, 218, 213, 27, 211, 172],⟨areaIndex (0,5,7),true,(216611/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[234, 16, 13, 228, 28, 6, 180],⟨areaIndex (2,5,6),true,(199137/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 198, 188, 20, 14, 199, 170],⟨areaIndex (2,5,7),true,(63669/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(63669/500000)⟩, ⟨areaIndex (2,5,6),true,(199137/1000000)⟩, ⟨areaIndex (0,5,7),true,(216611/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(17709/125000)⟩, ⟨areaIndex (0,3,6),true,(225003/1000000)⟩, ⟨areaIndex (1,7,9),true,(160247/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(83287/500000)⟩, ⟨areaIndex (1,6,9),true,(7997/62500)⟩, ⟨areaIndex (1,2,6),true,(93429/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(70159/200000)⟩, ⟨areaIndex (1,5,7),true,(96909/250000)⟩, ⟨areaIndex (1,2,3),true,(1096/3125)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 18,[238, 191, 214, 223, 13, 194, 173],⟨areaIndex (0,3,7),true,(55987/250000)⟩⟩, .regular ⟨.polynomial 36,[236, 231, 9],⟨areaIndex (0,1,2),true,(279429/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[237, 5, 9],⟨areaIndex (0,1,9),true,(5666/15625)⟩⟩, .regular ⟨.polynomial 21,[2, 224, 26],⟨areaIndex (0,3,9),true,(1398/3125)⟩⟩,
   .regular ⟨.polynomial 22,[6, 225, 194],⟨areaIndex (0,5,9),true,(402611/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 217, 6],⟨areaIndex (1,2,5),true,(192783/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 205, 196],⟨areaIndex (2,5,9),true,(156669/500000)⟩⟩, .support 27 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [20, 193] ⟨areaIndex (0,2,7),true,(5371/31250)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[194, 16, 238, 243, 10, 18, 8],⟨areaIndex (5,6,7),true,(323/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[195, 17, 239, 244, 230, 14, 208],⟨areaIndex (6,7,9),true,(107321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[140, 220, 27, 245, 8, 31],⟨areaIndex (1,2,6),true,(23359/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[192, 214, 136, 3, 7, 216, 206],⟨areaIndex (3,7,9),true,(65209/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(65209/500000)⟩, ⟨areaIndex (1,2,6),true,(23359/250000)⟩, ⟨areaIndex (6,7,9),true,(107321/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(323/1600)⟩, ⟨areaIndex (0,2,7),true,(5371/31250)⟩, ⟨areaIndex (2,5,9),true,(156669/500000)⟩,
   ⟨areaIndex (1,2,5),true,(192783/500000)⟩, ⟨areaIndex (0,5,9),true,(402611/1000000)⟩, ⟨areaIndex (0,3,9),true,(1398/3125)⟩,
   ⟨areaIndex (0,1,9),true,(5666/15625)⟩, ⟨areaIndex (0,1,2),true,(279429/1000000)⟩, ⟨areaIndex (0,3,7),true,(55987/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[191, 205, 235, 237, 11, 134, 21],⟨areaIndex (3,7,8),true,(82421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[191, 203, 234, 15, 11, 7, 231],⟨areaIndex (1,2,7),true,(10297/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[192, 204, 235, 16, 11, 29],⟨areaIndex (1,7,9),true,(40063/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[143, 6, 225, 227, 30, 0],⟨areaIndex (1,6,9),true,(63977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[144, 7, 226, 228, 234, 9, 215],⟨areaIndex (2,6,9),true,(62751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[134, 4, 217, 224, 247, 21, 33],⟨areaIndex (0,6,7),true,(113879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[144, 209, 5, 212, 22, 242, 0],⟨areaIndex (0,6,8),true,(114789/1000000)⟩⟩, .regular ⟨.polynomial 29,[229, 9],⟨areaIndex (1,5,9),true,(707171/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[255, 250, 9],⟨areaIndex (0,1,2),true,(69859/250000)⟩⟩, .regular ⟨.polynomial 30,[256, 3, 231],⟨areaIndex (0,1,7),true,(299879/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[257, 25, 6],⟨areaIndex (0,1,9),true,(181313/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 237, 230],⟨areaIndex (1,2,3),true,(10961/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(10961/31250)⟩, ⟨areaIndex (0,1,9),true,(181313/500000)⟩, ⟨areaIndex (0,1,7),true,(299879/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(69859/250000)⟩, ⟨areaIndex (1,5,9),true,(707171/1000000)⟩, ⟨areaIndex (0,6,8),true,(114789/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(113879/1000000)⟩, ⟨areaIndex (2,6,9),true,(62751/500000)⟩, ⟨areaIndex (1,6,9),true,(63977/500000)⟩,
   ⟨areaIndex (1,7,9),true,(40063/250000)⟩, ⟨areaIndex (1,2,7),true,(10297/62500)⟩, ⟨areaIndex (3,7,8),true,(82421/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[236, 234, 15],⟨areaIndex (1,5,7),true,(3103/8000)⟩⟩, .regular ⟨.polynomial 33,[219, 12, 216],⟨areaIndex (3,5,7),true,(175421/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 236, 261, 12, 156],⟨areaIndex (1,2,6),true,(23361/250000)⟩⟩, .regular ⟨.polynomial 4,[243, 216, 7, 221, 196],⟨areaIndex (1,5,8),true,(6663/40000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 218, 249, 8, 206],⟨areaIndex (1,7,9),true,(80127/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 253, 237, 264, 245, 259, 205],⟨areaIndex (0,3,6),true,(225007/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 265, 10, 260, 248, 254, 206],⟨areaIndex (0,6,9),true,(35419/250000)⟩⟩, .regular ⟨.polynomial 12,[221, 269, 252, 247, 26, 245, 206],⟨areaIndex (0,5,7),true,(216617/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[268, 15, 12, 262, 27, 5, 214],⟨areaIndex (2,5,6),true,(49789/250000)⟩⟩, .regular ⟨.polynomial 17,[5, 232, 222, 19, 13, 233, 204],⟨areaIndex (2,5,7),true,(127343/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[272, 225, 248, 257, 12, 228, 207],⟨areaIndex (0,3,7),true,(223949/1000000)⟩⟩, .regular ⟨.polynomial 36,[270, 265, 8],⟨areaIndex (0,1,2),true,(69861/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(69861/250000)⟩, ⟨areaIndex (0,3,7),true,(223949/1000000)⟩, ⟨areaIndex (2,5,7),true,(127343/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(49789/250000)⟩, ⟨areaIndex (0,5,7),true,(216617/1000000)⟩, ⟨areaIndex (0,6,9),true,(35419/250000)⟩,
   ⟨areaIndex (0,3,6),true,(225007/1000000)⟩, ⟨areaIndex (1,7,9),true,(80127/500000)⟩, ⟨areaIndex (1,5,8),true,(6663/40000)⟩,
   ⟨areaIndex (1,2,6),true,(23361/250000)⟩, ⟨areaIndex (3,5,7),true,(175421/500000)⟩, ⟨areaIndex (1,5,7),true,(3103/8000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[4, 257, 226],⟨areaIndex (0,5,9),true,(402617/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 249, 4],⟨areaIndex (1,2,5),true,(241/625)⟩⟩,
   .regular ⟨.polynomial 38,[211, 18, 227],⟨areaIndex (1,8,9),true,(115873/250000)⟩⟩, .regular ⟨.polynomial 25,[5, 238, 229],⟨areaIndex (2,5,9),true,(313343/1000000)⟩⟩,
   .support 27 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [18, 226] ⟨areaIndex (0,2,7),true,(11/64)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[227, 14, 271, 276, 9, 16, 7],⟨areaIndex (5,6,7),true,(100967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[228, 15, 272, 277, 263, 13, 241],⟨areaIndex (6,7,9),true,(107323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[173, 253, 25, 278, 7, 29],⟨areaIndex (1,2,6),true,(46723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[223, 237, 267, 269, 9, 166, 18],⟨areaIndex (3,7,8),true,(164851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[223, 235, 266, 13, 9, 7, 263],⟨areaIndex (1,2,7),true,(4119/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[174, 4, 256, 258, 26, 17],⟨areaIndex (1,6,9),true,(31989/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[175, 5, 257, 259, 265, 7, 246],⟨areaIndex (2,6,9),true,(125503/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(125503/1000000)⟩, ⟨areaIndex (1,6,9),true,(31989/250000)⟩, ⟨areaIndex (1,2,7),true,(4119/25000)⟩,
   ⟨areaIndex (3,7,8),true,(164851/1000000)⟩, ⟨areaIndex (1,2,6),true,(46723/500000)⟩, ⟨areaIndex (6,7,9),true,(107323/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(100967/500000)⟩, ⟨areaIndex (0,2,7),true,(11/64)⟩, ⟨areaIndex (2,5,9),true,(313343/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(115873/250000)⟩, ⟨areaIndex (1,2,5),true,(241/625)⟩, ⟨areaIndex (0,5,9),true,(402617/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[165, 3, 248, 255, 278, 18, 29],⟨areaIndex (0,6,7),true,(2847/25000)⟩⟩, .regular ⟨.polynomial 29,[259, 6],⟨areaIndex (1,5,9),true,(707173/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[285, 280, 6],⟨areaIndex (0,1,2),true,(139723/500000)⟩⟩, .regular ⟨.polynomial 30,[286, 2, 261],⟨areaIndex (0,1,7),true,(7497/25000)⟩⟩,
   .regular ⟨.polynomial 31,[287, 21, 5],⟨areaIndex (0,1,9),true,(45329/125000)⟩⟩, .regular ⟨.polynomial 35,[2, 263, 288, 7, 183],⟨areaIndex (1,2,6),true,(11681/125000)⟩⟩,
   .regular ⟨.polynomial 39,[267, 243, 15, 248, 227],⟨areaIndex (3,8,9),true,(229497/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 245, 276, 5, 233],⟨areaIndex (1,7,9),true,(32051/200000)⟩⟩,
   .regular ⟨.polynomial 12,[246, 294, 277, 272, 19, 270, 231],⟨areaIndex (0,5,7),true,(108309/500000)⟩⟩, .regular ⟨.polynomial 16,[293, 9, 7, 287, 20, 3, 239],⟨areaIndex (2,5,6),true,(4979/25000)⟩⟩,
   .regular ⟨.polynomial 17,[30, 257, 247, 12, 8, 258, 229],⟨areaIndex (2,5,7),true,(7959/62500)⟩⟩, .regular ⟨.polynomial 18,[297, 250, 273, 282, 7, 253, 232],⟨areaIndex (0,3,7),true,(4479/20000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(4479/20000)⟩, ⟨areaIndex (2,5,7),true,(7959/62500)⟩, ⟨areaIndex (2,5,6),true,(4979/25000)⟩,
   ⟨areaIndex (0,5,7),true,(108309/500000)⟩, ⟨areaIndex (1,7,9),true,(32051/200000)⟩, ⟨areaIndex (3,8,9),true,(229497/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(11681/125000)⟩, ⟨areaIndex (0,1,9),true,(45329/125000)⟩, ⟨areaIndex (0,1,7),true,(7497/25000)⟩,
   ⟨areaIndex (0,1,2),true,(139723/500000)⟩, ⟨areaIndex (1,5,9),true,(707173/1000000)⟩, ⟨areaIndex (0,6,7),true,(2847/25000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[295, 290, 6],⟨areaIndex (0,1,2),true,(34931/125000)⟩⟩, .regular ⟨.polynomial 21,[1, 282, 49],⟨areaIndex (0,3,9),true,(55921/125000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 283, 252],⟨areaIndex (0,5,9),true,(201309/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 262, 253],⟨areaIndex (2,5,9),true,(4896/15625)⟩⟩,
   .regular ⟨.polynomial 40,[258, 9, 253],⟨areaIndex (3,5,9),true,(415497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[251, 11, 295, 300, 2, 15, 1],⟨areaIndex (5,6,9),true,(104081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[247, 269, 191, 25, 4, 271, 261],⟨areaIndex (3,7,9),true,(130419/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 288, 0],⟨areaIndex (0,3,9),true,(447369/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[282, 12, 1],⟨areaIndex (1,3,9),true,(191837/500000)⟩⟩, .regular ⟨.polynomial 43,[284, 259, 279, 4, 283, 3, 241],⟨areaIndex (3,6,7),true,(18697/200000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 3, 27],⟨areaIndex (3,6,9),true,(331227/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(331227/1000000)⟩, ⟨areaIndex (3,6,7),true,(18697/200000)⟩, ⟨areaIndex (1,3,9),true,(191837/500000)⟩,
   ⟨areaIndex (0,3,9),true,(447369/1000000)⟩, ⟨areaIndex (3,7,9),true,(130419/1000000)⟩, ⟨areaIndex (5,6,9),true,(104081/250000)⟩,
   ⟨areaIndex (3,5,9),true,(415497/1000000)⟩, ⟨areaIndex (2,5,9),true,(4896/15625)⟩, ⟨areaIndex (0,5,9),true,(201309/500000)⟩,
   ⟨areaIndex (0,3,9),true,(55921/125000)⟩, ⟨areaIndex (0,1,2),true,(34931/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(34931/125000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(7497/25000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(447369/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(201309/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(11681/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(191837/500000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(6663/40000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(4979/25000)⟩,
   ⟨areaIndex (3,5,7),false,(40783/62500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(331227/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(107323/1000000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlmStage0
