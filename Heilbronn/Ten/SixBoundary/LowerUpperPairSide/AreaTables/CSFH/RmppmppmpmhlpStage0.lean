module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage0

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,5,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,7) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(397352329941/500000000000)⟩, ⟨areaIndex (2,4,5),false,(440367/500000)⟩, ⟨areaIndex (2,3,9),false,(279258735477/1000000000000)⟩,
   ⟨areaIndex (1,8,9),false,(189606516323/250000000000)⟩, ⟨areaIndex (1,5,9),false,(92002060083/100000000000)⟩, ⟨areaIndex (1,5,8),false,(168339414219/500000000000)⟩,
   ⟨areaIndex (1,3,9),false,(331479731467/500000000000)⟩, ⟨areaIndex (1,2,3),false,(82869869/125000000)⟩, ⟨areaIndex (0,5,9),false,(620833/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(273394365711/500000000000)⟩, ⟨areaIndex (0,3,9),false,(779767/1000000)⟩, ⟨areaIndex (0,3,5),false,(620833/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(256558455853/500000000000)⟩, ⟨areaIndex (0,2,7),false,(58473068289/125000000000)⟩, ⟨areaIndex (0,2,5),false,(273394365711/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(440367/500000)⟩, ⟨areaIndex (0,2,3),false,(435038279163/500000000000)⟩, ⟨areaIndex (0,1,9),false,(144434656963/250000000000)⟩,
   ⟨areaIndex (0,1,7),false,(5833372597/12500000000)⟩, ⟨areaIndex (0,1,5),false,(124918428763/500000000000)⟩, ⟨areaIndex (0,1,3),false,(360998212279/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(25871214949/62500000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(59633/500000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(91834228237/250000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(1413484789/1953125000)⟩,
   ⟨areaIndex (1,3,4),true,(20468627/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(64961720837/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(49371898891/500000000000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(336375084857/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(208932383367/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (279258735477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (331479731467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (256558455853/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (58473068289/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (273394365711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (435038279163/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (5833372597/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (360998212279/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59633/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (64961720837/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,9) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 2 1 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 1 6 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 0 2 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 0 2 6 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 7 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 5 6 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 0 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 8 0 1 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 8 0 2 3 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 6 7 0 2 3 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,6,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,5,6)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,6,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,5,6,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (5,6,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[(0,2,7),(0,2,5)]), ((-1023/1000),[(0,2,7)]), ((-1023/1000),[(2,5,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 8) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,6,7)]), ((-1),[(4,6,7)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,9) 6

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,5) 6

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,8,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,6,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 9 2 5 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 6 7 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,5,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,5,7) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 1 6 0 5 7 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 67, 43],⟨areaIndex (0,3,7),false,(498077/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 68, 40],⟨areaIndex (0,4,7),false,(254367/500000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 70, 61],⟨areaIndex (2,6,9),false,(327117/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 61, 27],⟨areaIndex (0,5,7),false,(434833/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[78, 54, 77, 55, 24],⟨areaIndex (1,7,8),true,(38667/250000)⟩⟩, .regular ⟨.polynomial 5,[76, 44, 72, 50, 20],⟨areaIndex (2,3,7),true,(111063/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 29, 53, 35, 11],⟨areaIndex (3,5,9),true,(391609/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 30, 44, 34, 7],⟨areaIndex (2,5,8),true,(14233/125000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 34, 67, 46, 5],⟨areaIndex (0,5,6),true,(661/6250)⟩⟩, .regular ⟨.polynomial 9,[83, 3, 76, 60, 8],⟨areaIndex (1,2,7),true,(57153/500000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 35, 5, 39, 15],⟨areaIndex (3,7,8),true,(2253/15625)⟩⟩, .regular ⟨.polynomial 11,[83, 35, 69, 58, 19],⟨areaIndex (1,7,9),true,(72877/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(72877/500000)⟩, ⟨areaIndex (3,7,8),true,(2253/15625)⟩, ⟨areaIndex (1,2,7),true,(57153/500000)⟩,
   ⟨areaIndex (0,5,6),true,(661/6250)⟩, ⟨areaIndex (2,5,8),true,(14233/125000)⟩, ⟨areaIndex (3,5,9),true,(391609/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(111063/1000000)⟩, ⟨areaIndex (1,7,8),true,(38667/250000)⟩, ⟨areaIndex (0,5,7),false,(434833/1000000)⟩,
   ⟨areaIndex (2,6,9),false,(327117/1000000)⟩, ⟨areaIndex (0,4,7),false,(254367/500000)⟩, ⟨areaIndex (0,3,7),false,(498077/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 36, 70, 5, 20],⟨areaIndex (3,7,9),true,(12557/125000)⟩⟩, .regular ⟨.polynomial 13,[67, 80, 45, 92, 64, 83, 29],⟨areaIndex (1,4,7),true,(34157/250000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 80, 36, 93, 2, 82, 27],⟨areaIndex (1,6,9),true,(51467/500000)⟩⟩, .regular ⟨.polynomial 15,[85, 66, 54, 93, 82, 69, 22],⟨areaIndex (0,4,7),true,(56221/250000)⟩⟩,
   .regular ⟨.polynomial 15,[86, 67, 55, 94, 83, 70, 14],⟨areaIndex (1,2,3),true,(293059/1000000)⟩⟩, .regular ⟨.polynomial 16,[85, 66, 76, 0, 83, 69, 37],⟨areaIndex (2,6,9),true,(13703/125000)⟩⟩,
   .regular ⟨.polynomial 17,[42, 96, 76, 71, 79, 69, 24],⟨areaIndex (0,5,7),true,(199277/1000000)⟩⟩, .regular ⟨.polynomial 18,[40, 97, 76, 70, 77, 69, 25],⟨areaIndex (0,7,8),true,(74643/500000)⟩⟩,
   .regular ⟨.polynomial 19,[42, 73, 44, 72, 46, 71, 26],⟨areaIndex (5,6,7),true,(30741/200000)⟩⟩, .regular ⟨.polynomial 20,[86, 13, 52, 90, 84, 65, 22],⟨areaIndex (0,3,8),true,(119539/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[100, 47, 73, 84, 96, 51, 27],⟨areaIndex (0,3,7),true,(109091/500000)⟩⟩, .regular ⟨.polynomial 22,[94, 46, 64, 85, 89, 52, 33],⟨areaIndex (2,5,8),true,(127137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127137/1000000)⟩, ⟨areaIndex (0,3,7),true,(109091/500000)⟩, ⟨areaIndex (0,3,8),true,(119539/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(30741/200000)⟩, ⟨areaIndex (0,7,8),true,(74643/500000)⟩, ⟨areaIndex (0,5,7),true,(199277/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(13703/125000)⟩, ⟨areaIndex (1,2,3),true,(293059/1000000)⟩, ⟨areaIndex (0,4,7),true,(56221/250000)⟩,
   ⟨areaIndex (1,6,9),true,(51467/500000)⟩, ⟨areaIndex (1,4,7),true,(34157/250000)⟩, ⟨areaIndex (3,7,9),true,(12557/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[69, 84, 89, 60, 94, 52, 40],⟨areaIndex (4,6,7),true,(50407/500000)⟩⟩, .regular ⟨.polynomial 24,[100, 84, 10],⟨areaIndex (0,1,9),true,(144467/500000)⟩⟩,
   .regular ⟨.polynomial 25,[94, 17, 64],⟨areaIndex (0,2,5),true,(3647/12500)⟩⟩, .regular ⟨.polynomial 26,[95, 86, 9],⟨areaIndex (0,2,9),true,(36953/125000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 86, 15],⟨areaIndex (0,3,9),true,(205819/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 87, 53],⟨areaIndex (0,5,9),true,(385277/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 88, 51],⟨areaIndex (0,8,9),true,(167643/500000)⟩⟩, .regular ⟨.polynomial 30,[21, 82, 25],⟨areaIndex (1,2,3),true,(318369/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[80, 78, 11],⟨areaIndex (1,5,7),true,(67941/200000)⟩⟩, .regular ⟨.polynomial 32,[62, 22, 58],⟨areaIndex (3,5,7),true,(20637/62500)⟩⟩,
   .regular ⟨.polynomial 33,[13, 58, 56],⟨areaIndex (5,6,9),true,(67941/200000)⟩⟩, .support 34 ⟨areaIndex (0,2,7), areaIndex (0,2,5), areaIndex (2,5,7), (1023/1000)⟩ [102, 49] ⟨areaIndex (2,5,7),true,(1039/8000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(1039/8000)⟩, ⟨areaIndex (5,6,9),true,(67941/200000)⟩, ⟨areaIndex (3,5,7),true,(20637/62500)⟩,
   ⟨areaIndex (1,5,7),true,(67941/200000)⟩, ⟨areaIndex (1,2,3),true,(318369/1000000)⟩, ⟨areaIndex (0,8,9),true,(167643/500000)⟩,
   ⟨areaIndex (0,5,9),true,(385277/1000000)⟩, ⟨areaIndex (0,3,9),true,(205819/500000)⟩, ⟨areaIndex (0,2,9),true,(36953/125000)⟩,
   ⟨areaIndex (0,2,5),true,(3647/12500)⟩, ⟨areaIndex (0,1,9),true,(144467/500000)⟩, ⟨areaIndex (4,6,7),true,(50407/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[4],⟨areaIndex (1,2,5),true,(318369/1000000)⟩⟩, .regular ⟨.polynomial 36,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[56, 84, 98, 113, 10, 93, 72],⟨areaIndex (2,6,9),true,(133379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[54, 78, 23, 106, 50, 1, 72],⟨areaIndex (3,5,7),false,(280001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[55, 79, 24, 107, 11, 81, 70],⟨areaIndex (3,7,9),true,(63323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,3, true⟩,[53, 2, 100, 109, 112, 12],⟨areaIndex (0,3,6),true,(200391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[54, 3, 101, 110, 15, 12],⟨areaIndex (0,5,6),true,(122709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[55, 4, 102, 111, 53, 45],⟨areaIndex (3,6,9),false,(136931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[53, 71, 106, 107, 118, 30, 11],⟨areaIndex (1,7,8),true,(195383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[54, 72, 107, 108, 22, 77, 11],⟨areaIndex (3,7,8),true,(77317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[54, 70, 104, 27, 65, 63],⟨areaIndex (0,1,7),false,(17683/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[55, 71, 105, 28, 126, 10, 102],⟨areaIndex (1,2,7),true,(126759/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(126759/1000000)⟩, ⟨areaIndex (0,1,7),false,(17683/40000)⟩, ⟨areaIndex (3,7,8),true,(77317/500000)⟩,
   ⟨areaIndex (1,7,8),true,(195383/1000000)⟩, ⟨areaIndex (3,6,9),false,(136931/250000)⟩, ⟨areaIndex (0,5,6),true,(122709/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(200391/1000000)⟩, ⟨areaIndex (3,7,9),true,(63323/500000)⟩, ⟨areaIndex (3,5,7),false,(280001/500000)⟩,
   ⟨areaIndex (2,6,9),true,(133379/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(318369/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[56, 72, 106, 29, 124, 52],⟨areaIndex (1,5,7),false,(315227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[57, 73, 107, 30, 23, 96],⟨areaIndex (1,7,9),true,(73621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[57, 44, 101, 2, 127, 120, 115],⟨areaIndex (0,4,7),true,(121819/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[2, 30, 97, 99, 98, 1],⟨areaIndex (1,6,9),true,(124093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[55, 73, 2, 7, 106, 83, 82],⟨areaIndex (3,4,7),true,(4067/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[15, 82, 29, 95, 25, 63, 61],⟨areaIndex (0,8,9),false,(596967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[14, 79, 8, 83, 132, 130, 128],⟨areaIndex (0,1,8),true,(177839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[15, 80, 9, 84, 13, 12, 115],⟨areaIndex (0,6,8),true,(59519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 81, 10, 85, 100, 20],⟨areaIndex (2,5,8),true,(136821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[13, 79, 16, 85, 35, 1, 26],⟨areaIndex (0,7,8),true,(487/3125)⟩⟩,
   .regular ⟨.polynomial 37,[118, 33],⟨areaIndex (0,2,4),true,(87583/125000)⟩⟩, .regular ⟨.polynomial 38,[134, 118, 7],⟨areaIndex (0,1,9),true,(310093/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(310093/1000000)⟩, ⟨areaIndex (0,2,4),true,(87583/125000)⟩, ⟨areaIndex (0,7,8),true,(487/3125)⟩,
   ⟨areaIndex (2,5,8),true,(136821/1000000)⟩, ⟨areaIndex (0,6,8),true,(59519/500000)⟩, ⟨areaIndex (0,1,8),true,(177839/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(596967/1000000)⟩, ⟨areaIndex (3,4,7),true,(4067/40000)⟩, ⟨areaIndex (1,6,9),true,(124093/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(121819/500000)⟩, ⟨areaIndex (1,7,9),true,(73621/500000)⟩, ⟨areaIndex (1,5,7),false,(315227/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[128, 17, 98],⟨areaIndex (0,2,5),true,(308709/1000000)⟩⟩, .regular ⟨.polynomial 2,[129, 120, 22],⟨areaIndex (0,2,9),true,(319379/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 120, 21],⟨areaIndex (0,3,9),true,(109457/250000)⟩⟩, .regular ⟨.polynomial 41,[5, 121, 84],⟨areaIndex (0,8,9),true,(4273/12500)⟩⟩,
   .regular ⟨.polynomial 42,[28, 98, 88],⟨areaIndex (2,5,9),true,(2527/8000)⟩⟩, .regular ⟨.polynomial 43,[93, 24, 87],⟨areaIndex (3,6,9),true,(156323/500000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 125, 134, 36, 78],⟨areaIndex (0,5,6),true,(125781/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 108, 5, 112, 83],⟨areaIndex (2,4,9),true,(11867/100000)⟩⟩,
   .regular ⟨.polynomial 10,[118, 93, 23, 97, 73],⟨areaIndex (3,7,8),true,(77719/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 93, 127, 116, 77],⟨areaIndex (1,7,9),true,(150411/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 94, 128, 5, 78],⟨areaIndex (2,7,9),true,(2379/25000)⟩⟩, .regular ⟨.polynomial 47,[96, 9, 106, 41, 14, 129, 17],⟨areaIndex (2,5,7),true,(131091/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(131091/1000000)⟩, ⟨areaIndex (2,7,9),true,(2379/25000)⟩, ⟨areaIndex (1,7,9),true,(150411/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(77719/500000)⟩, ⟨areaIndex (2,4,9),true,(11867/100000)⟩, ⟨areaIndex (0,5,6),true,(125781/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(156323/500000)⟩, ⟨areaIndex (2,5,9),true,(2527/8000)⟩, ⟨areaIndex (0,8,9),true,(4273/12500)⟩,
   ⟨areaIndex (0,3,9),true,(109457/250000)⟩, ⟨areaIndex (0,2,9),true,(319379/1000000)⟩, ⟨areaIndex (0,2,5),true,(308709/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[96, 150, 130, 125, 42, 123, 78],⟨areaIndex (0,5,7),true,(107093/500000)⟩⟩, .regular ⟨.polynomial 18,[94, 151, 9, 124, 131, 123, 79],⟨areaIndex (0,7,8),true,(158101/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[96, 127, 98, 126, 39, 125, 80],⟨areaIndex (5,6,7),true,(162221/1000000)⟩⟩, .regular ⟨.polynomial 20,[140, 18, 106, 14, 138, 119, 76],⟨areaIndex (0,3,8),true,(126063/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[121, 1, 109, 112, 116, 104, 38],⟨areaIndex (4,6,7),true,(51013/500000)⟩⟩, .regular ⟨.polynomial 25,[145, 10, 115],⟨areaIndex (0,2,5),true,(311781/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 136, 102],⟨areaIndex (0,5,9),true,(200093/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 137, 100],⟨areaIndex (0,8,9),true,(344101/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 9, 104],⟨areaIndex (2,5,9),true,(319251/1000000)⟩⟩, .regular ⟨.polynomial 32,[110, 12, 106],⟨areaIndex (3,5,7),true,(170719/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 106, 104],⟨areaIndex (5,6,9),true,(348221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[36, 129, 143, 158, 21, 138, 12],⟨areaIndex (2,6,9),true,(70539/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(70539/500000)⟩, ⟨areaIndex (5,6,9),true,(348221/1000000)⟩, ⟨areaIndex (3,5,7),true,(170719/500000)⟩,
   ⟨areaIndex (2,5,9),true,(319251/1000000)⟩, ⟨areaIndex (0,8,9),true,(344101/1000000)⟩, ⟨areaIndex (0,5,9),true,(200093/500000)⟩,
   ⟨areaIndex (0,2,5),true,(311781/1000000)⟩, ⟨areaIndex (4,6,7),true,(51013/500000)⟩, ⟨areaIndex (0,3,8),true,(126063/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(162221/1000000)⟩, ⟨areaIndex (0,7,8),true,(158101/1000000)⟩, ⟨areaIndex (0,5,7),true,(107093/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[99, 123, 33, 151, 21, 125, 114],⟨areaIndex (3,7,9),true,(129411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[97, 1, 144, 153, 7, 6],⟨areaIndex (0,5,6),true,(1613/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[98, 2, 145, 154, 101, 18],⟨areaIndex (2,4,6),false,(8437/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[96, 114, 149, 150, 64, 34, 5],⟨areaIndex (3,7,8),true,(16227/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[96, 112, 146, 15, 26, 7],⟨areaIndex (2,7,9),true,(19133/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[95, 4, 19, 140, 34, 13, 9],⟨areaIndex (0,7,8),true,(41689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[52, 119, 33, 132, 28, 100, 98],⟨areaIndex (0,8,9),false,(594531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[4, 14, 127, 130, 132, 121, 25],⟨areaIndex (3,7,9),true,(13083/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[52, 117, 4, 121, 136, 20],⟨areaIndex (2,5,8),true,(137023/1000000)⟩⟩, .regular ⟨.polynomial 37,[153, 16],⟨areaIndex (0,2,4),true,(175469/250000)⟩⟩,
   .regular ⟨.polynomial 39,[162, 8, 132],⟨areaIndex (0,2,5),true,(1969/6250)⟩⟩, .regular ⟨.polynomial 2,[163, 154, 11],⟨areaIndex (0,2,9),true,(163539/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(163539/500000)⟩, ⟨areaIndex (0,2,5),true,(1969/6250)⟩, ⟨areaIndex (0,2,4),true,(175469/250000)⟩,
   ⟨areaIndex (2,5,8),true,(137023/1000000)⟩, ⟨areaIndex (3,7,9),true,(13083/100000)⟩, ⟨areaIndex (0,8,9),false,(594531/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(41689/250000)⟩, ⟨areaIndex (2,7,9),true,(19133/200000)⟩, ⟨areaIndex (3,7,8),true,(16227/100000)⟩,
   ⟨areaIndex (2,4,6),false,(8437/15625)⟩, ⟨areaIndex (0,5,6),true,(1613/12500)⟩, ⟨areaIndex (3,7,9),true,(129411/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 41,[6, 154, 117],⟨areaIndex (0,8,9),true,(88189/250000)⟩⟩, .regular ⟨.polynomial 42,[25, 8, 121],⟨areaIndex (2,5,9),true,(79939/250000)⟩⟩,
   .regular ⟨.polynomial 50,[127, 10, 123],⟨areaIndex (3,5,7),true,(34827/100000)⟩⟩, .regular ⟨.polynomial 43,[127, 7, 121],⟨areaIndex (3,6,9),true,(31683/100000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 159, 168, 21, 112],⟨areaIndex (0,5,6),true,(129631/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 142, 5, 146, 117],⟨areaIndex (2,4,9),true,(23971/200000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 126, 160, 4, 110],⟨areaIndex (2,7,9),true,(48447/500000)⟩⟩, .regular ⟨.polynomial 47,[128, 7, 138, 24, 10, 161, 12],⟨areaIndex (2,5,7),true,(33799/250000)⟩⟩,
   .regular ⟨.polynomial 17,[128, 182, 162, 157, 25, 155, 110],⟨areaIndex (0,5,7),true,(216277/1000000)⟩⟩, .regular ⟨.polynomial 19,[127, 158, 129, 157, 22, 156, 111],⟨areaIndex (5,6,7),true,(32683/200000)⟩⟩,
   .regular ⟨.polynomial 51,[130, 181, 164, 154, 27, 152, 102],⟨areaIndex (1,6,9),true,(12537/100000)⟩⟩, .regular ⟨.polynomial 20,[172, 14, 138, 12, 170, 151, 108],⟨areaIndex (0,3,8),true,(126761/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(126761/1000000)⟩, ⟨areaIndex (1,6,9),true,(12537/100000)⟩, ⟨areaIndex (5,6,7),true,(32683/200000)⟩,
   ⟨areaIndex (0,5,7),true,(216277/1000000)⟩, ⟨areaIndex (2,5,7),true,(33799/250000)⟩, ⟨areaIndex (2,7,9),true,(48447/500000)⟩,
   ⟨areaIndex (2,4,9),true,(23971/200000)⟩, ⟨areaIndex (0,5,6),true,(129631/1000000)⟩, ⟨areaIndex (3,6,9),true,(31683/100000)⟩,
   ⟨areaIndex (3,5,7),true,(34827/100000)⟩, ⟨areaIndex (2,5,9),true,(79939/250000)⟩, ⟨areaIndex (0,8,9),true,(88189/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[153, 2, 141, 144, 148, 136, 70],⟨areaIndex (4,6,7),true,(102183/1000000)⟩⟩, .regular ⟨.polynomial 24,[184, 168, 2],⟨areaIndex (0,1,9),true,(31137/100000)⟩⟩,
   .regular ⟨.polynomial 25,[178, 9, 148],⟨areaIndex (0,2,5),true,(315631/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 169, 135],⟨areaIndex (0,5,9),true,(402277/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 9, 136],⟨areaIndex (2,5,9),true,(32509/100000)⟩⟩, .regular ⟨.polynomial 33,[7, 137, 135],⟨areaIndex (5,6,9),true,(69883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[67, 160, 174, 189, 18, 169, 11],⟨areaIndex (2,6,9),true,(71531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[127, 0, 174, 183, 4, 3],⟨areaIndex (0,5,6),true,(130117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[128, 1, 175, 184, 131, 14],⟨areaIndex (2,4,6),false,(269877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[126, 144, 179, 180, 94, 64, 18],⟨areaIndex (3,7,8),true,(20429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[126, 142, 176, 13, 8, 165],⟨areaIndex (1,7,9),true,(150603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[127, 143, 177, 14, 23, 6],⟨areaIndex (2,7,9),true,(97693/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(97693/1000000)⟩, ⟨areaIndex (1,7,9),true,(150603/1000000)⟩, ⟨areaIndex (3,7,8),true,(20429/125000)⟩,
   ⟨areaIndex (2,4,6),false,(269877/500000)⟩, ⟨areaIndex (0,5,6),true,(130117/1000000)⟩, ⟨areaIndex (2,6,9),true,(71531/500000)⟩,
   ⟨areaIndex (5,6,9),true,(69883/200000)⟩, ⟨areaIndex (2,5,9),true,(32509/100000)⟩, ⟨areaIndex (0,5,9),true,(402277/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(315631/1000000)⟩, ⟨areaIndex (0,1,9),true,(31137/100000)⟩, ⟨areaIndex (4,6,7),true,(102183/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[126, 28, 1, 171, 65, 12, 23],⟨areaIndex (0,7,8),true,(168543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[83, 150, 28, 163, 25, 131, 129],⟨areaIndex (0,8,9),false,(593741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[5, 13, 158, 161, 163, 152, 22],⟨areaIndex (3,7,9),true,(65783/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[83, 148, 5, 152, 167, 19],⟨areaIndex (2,5,8),true,(27541/200000)⟩⟩,
   .regular ⟨.polynomial 37,[184, 15],⟨areaIndex (0,2,4),true,(702033/1000000)⟩⟩, .regular ⟨.polynomial 39,[193, 9, 163],⟨areaIndex (0,2,5),true,(316117/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[194, 185, 11],⟨areaIndex (0,2,9),true,(164531/500000)⟩⟩, .regular ⟨.polynomial 41,[6, 185, 148],⟨areaIndex (0,8,9),true,(354543/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 8, 152],⟨areaIndex (2,5,9),true,(325889/1000000)⟩⟩, .regular ⟨.polynomial 50,[158, 11, 154],⟨areaIndex (3,5,7),true,(43679/125000)⟩⟩,
   .regular ⟨.polynomial 43,[158, 7, 152],⟨areaIndex (3,6,9),true,(158783/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 190, 199, 19, 143],⟨areaIndex (0,5,6),true,(26041/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(26041/200000)⟩, ⟨areaIndex (3,6,9),true,(158783/500000)⟩, ⟨areaIndex (3,5,7),true,(43679/125000)⟩,
   ⟨areaIndex (2,5,9),true,(325889/1000000)⟩, ⟨areaIndex (0,8,9),true,(354543/1000000)⟩, ⟨areaIndex (0,2,9),true,(164531/500000)⟩,
   ⟨areaIndex (0,2,5),true,(316117/1000000)⟩, ⟨areaIndex (0,2,4),true,(702033/1000000)⟩, ⟨areaIndex (2,5,8),true,(27541/200000)⟩,
   ⟨areaIndex (3,7,9),true,(65783/500000)⟩, ⟨areaIndex (0,8,9),false,(593741/1000000)⟩, ⟨areaIndex (0,7,8),true,(168543/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[7, 173, 5, 177, 148],⟨areaIndex (2,4,9),true,(7509/62500)⟩⟩, .regular ⟨.polynomial 46,[6, 157, 191, 4, 141],⟨areaIndex (2,7,9),true,(9811/100000)⟩⟩,
   .regular ⟨.polynomial 47,[159, 7, 169, 22, 10, 192, 12],⟨areaIndex (2,5,7),true,(136121/1000000)⟩⟩, .regular ⟨.polynomial 17,[159, 213, 193, 188, 23, 186, 141],⟨areaIndex (0,5,7),true,(21657/100000)⟩⟩,
   .regular ⟨.polynomial 19,[158, 189, 160, 188, 22, 187, 142],⟨areaIndex (5,6,7),true,(163583/1000000)⟩⟩, .regular ⟨.polynomial 51,[161, 212, 195, 185, 25, 183, 133],⟨areaIndex (1,6,9),true,(125817/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[203, 14, 169, 12, 201, 182, 139],⟨areaIndex (0,3,8),true,(5079/40000)⟩⟩, .regular ⟨.polynomial 48,[184, 2, 172, 175, 179, 167, 101],⟨areaIndex (4,6,7),true,(51103/500000)⟩⟩,
   .regular ⟨.polynomial 24,[215, 199, 2],⟨areaIndex (0,1,9),true,(311817/1000000)⟩⟩, .regular ⟨.polynomial 25,[209, 9, 179],⟨areaIndex (0,2,5),true,(63241/200000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 200, 166],⟨areaIndex (0,5,9),true,(40257/100000)⟩⟩, .regular ⟨.polynomial 49,[8, 9, 167],⟨areaIndex (2,5,9),true,(327231/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(327231/1000000)⟩, ⟨areaIndex (0,5,9),true,(40257/100000)⟩, ⟨areaIndex (0,2,5),true,(63241/200000)⟩,
   ⟨areaIndex (0,1,9),true,(311817/1000000)⟩, ⟨areaIndex (4,6,7),true,(51103/500000)⟩, ⟨areaIndex (0,3,8),true,(5079/40000)⟩,
   ⟨areaIndex (1,6,9),true,(125817/1000000)⟩, ⟨areaIndex (5,6,7),true,(163583/1000000)⟩, ⟨areaIndex (0,5,7),true,(21657/100000)⟩,
   ⟨areaIndex (2,5,7),true,(136121/1000000)⟩, ⟨areaIndex (2,7,9),true,(9811/100000)⟩, ⟨areaIndex (2,4,9),true,(7509/62500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[7, 168, 166],⟨areaIndex (5,6,9),true,(349583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[98, 191, 205, 220, 18, 200, 11],⟨areaIndex (2,6,9),true,(28747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[158, 0, 205, 214, 4, 3],⟨areaIndex (0,5,6),true,(65137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[159, 1, 206, 215, 162, 14],⟨areaIndex (2,4,6),false,(539701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[157, 175, 210, 211, 125, 95, 18],⟨areaIndex (3,7,8),true,(16363/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[157, 173, 207, 13, 8, 196],⟨areaIndex (1,7,9),true,(15067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[158, 174, 208, 14, 23, 6],⟨areaIndex (2,7,9),true,(98311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[157, 28, 1, 202, 96, 12, 23],⟨areaIndex (0,7,8),true,(5281/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[114, 181, 28, 194, 25, 162, 160],⟨areaIndex (0,8,9),false,(296769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[5, 13, 189, 192, 194, 183, 22],⟨areaIndex (3,7,9),true,(8231/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[114, 179, 5, 183, 198, 19],⟨areaIndex (2,5,8),true,(68929/500000)⟩⟩, .regular ⟨.polynomial 37,[215, 15],⟨areaIndex (0,2,4),true,(87757/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(87757/125000)⟩, ⟨areaIndex (2,5,8),true,(68929/500000)⟩, ⟨areaIndex (3,7,9),true,(8231/62500)⟩,
   ⟨areaIndex (0,8,9),false,(296769/500000)⟩, ⟨areaIndex (0,7,8),true,(5281/31250)⟩, ⟨areaIndex (2,7,9),true,(98311/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(15067/100000)⟩, ⟨areaIndex (3,7,8),true,(16363/100000)⟩, ⟨areaIndex (2,4,6),false,(539701/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(65137/500000)⟩, ⟨areaIndex (2,6,9),true,(28747/200000)⟩, ⟨areaIndex (5,6,9),true,(349583/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[224, 9, 194],⟨areaIndex (0,2,5),true,(158137/500000)⟩⟩, .regular ⟨.polynomial 2,[225, 216, 11],⟨areaIndex (0,2,9),true,(65947/200000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 216, 179],⟨areaIndex (0,8,9),true,(22187/62500)⟩⟩, .regular ⟨.polynomial 42,[24, 8, 183],⟨areaIndex (2,5,9),true,(40929/125000)⟩⟩,
   .regular ⟨.polynomial 50,[189, 11, 185],⟨areaIndex (3,5,7),true,(34963/100000)⟩⟩, .regular ⟨.polynomial 43,[189, 7, 183],⟨areaIndex (3,6,9),true,(4964/15625)⟩⟩,
   .regular ⟨.polynomial 44,[5, 221, 230, 19, 174],⟨areaIndex (0,5,6),true,(130287/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 204, 5, 208, 179],⟨areaIndex (2,4,9),true,(120239/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 188, 222, 4, 172],⟨areaIndex (2,7,9),true,(49221/500000)⟩⟩, .regular ⟨.polynomial 47,[190, 7, 200, 22, 10, 223, 12],⟨areaIndex (2,5,7),true,(136343/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[190, 244, 224, 219, 23, 217, 172],⟨areaIndex (0,5,7),true,(216611/1000000)⟩⟩, .regular ⟨.polynomial 19,[189, 220, 191, 219, 22, 218, 173],⟨areaIndex (5,6,7),true,(81803/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(81803/500000)⟩, ⟨areaIndex (0,5,7),true,(216611/1000000)⟩, ⟨areaIndex (2,5,7),true,(136343/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(49221/500000)⟩, ⟨areaIndex (2,4,9),true,(120239/1000000)⟩, ⟨areaIndex (0,5,6),true,(130287/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(4964/15625)⟩, ⟨areaIndex (3,5,7),true,(34963/100000)⟩, ⟨areaIndex (2,5,9),true,(40929/125000)⟩,
   ⟨areaIndex (0,8,9),true,(22187/62500)⟩, ⟨areaIndex (0,2,9),true,(65947/200000)⟩, ⟨areaIndex (0,2,5),true,(158137/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[192, 243, 226, 216, 25, 214, 164],⟨areaIndex (1,6,9),true,(3147/25000)⟩⟩, .regular ⟨.polynomial 20,[234, 14, 200, 12, 232, 213, 170],⟨areaIndex (0,3,8),true,(25403/200000)⟩⟩,
   .regular ⟨.polynomial 48,[215, 2, 203, 206, 210, 198, 132],⟨areaIndex (4,6,7),true,(102209/1000000)⟩⟩, .regular ⟨.polynomial 24,[246, 230, 2],⟨areaIndex (0,1,9),true,(7797/25000)⟩⟩,
   .regular ⟨.polynomial 25,[240, 9, 210],⟨areaIndex (0,2,5),true,(316287/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 231, 197],⟨areaIndex (0,5,9),true,(402611/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 9, 198],⟨areaIndex (2,5,9),true,(65557/200000)⟩⟩, .regular ⟨.polynomial 33,[7, 199, 197],⟨areaIndex (5,6,9),true,(174803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[129, 222, 236, 251, 18, 231, 11],⟨areaIndex (2,6,9),true,(143947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[189, 0, 236, 245, 4, 3],⟨areaIndex (0,5,6),true,(16287/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[190, 1, 237, 246, 193, 14],⟨areaIndex (2,4,6),false,(134921/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[188, 206, 241, 242, 156, 126, 18],⟨areaIndex (3,7,8),true,(10229/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(10229/62500)⟩, ⟨areaIndex (2,4,6),false,(134921/250000)⟩, ⟨areaIndex (0,5,6),true,(16287/125000)⟩,
   ⟨areaIndex (2,6,9),true,(143947/1000000)⟩, ⟨areaIndex (5,6,9),true,(174803/500000)⟩, ⟨areaIndex (2,5,9),true,(65557/200000)⟩,
   ⟨areaIndex (0,5,9),true,(402611/1000000)⟩, ⟨areaIndex (0,2,5),true,(316287/1000000)⟩, ⟨areaIndex (0,1,9),true,(7797/25000)⟩,
   ⟨areaIndex (4,6,7),true,(102209/1000000)⟩, ⟨areaIndex (0,3,8),true,(25403/200000)⟩, ⟨areaIndex (1,6,9),true,(3147/25000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[188, 204, 238, 13, 8, 227],⟨areaIndex (1,7,9),true,(150679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[189, 205, 239, 14, 23, 6],⟨areaIndex (2,7,9),true,(19699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[188, 28, 1, 233, 127, 12, 23],⟨areaIndex (0,7,8),true,(169091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[145, 212, 28, 225, 25, 193, 191],⟨areaIndex (0,8,9),false,(593469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[5, 13, 220, 223, 225, 214, 22],⟨areaIndex (3,7,9),true,(3293/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[145, 210, 5, 214, 229, 19],⟨areaIndex (2,5,8),true,(27579/200000)⟩⟩,
   .regular ⟨.polynomial 37,[246, 15],⟨areaIndex (0,2,4),true,(702059/1000000)⟩⟩, .regular ⟨.polynomial 39,[255, 9, 225],⟨areaIndex (0,2,5),true,(39537/125000)⟩⟩,
   .regular ⟨.polynomial 2,[256, 247, 11],⟨areaIndex (0,2,9),true,(329947/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 247, 210],⟨areaIndex (0,8,9),true,(355091/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 8, 214],⟨areaIndex (2,5,9),true,(163919/500000)⟩⟩, .regular ⟨.polynomial 50,[220, 11, 216],⟨areaIndex (3,5,7),true,(10927/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(10927/31250)⟩, ⟨areaIndex (2,5,9),true,(163919/500000)⟩, ⟨areaIndex (0,8,9),true,(355091/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(329947/1000000)⟩, ⟨areaIndex (0,2,5),true,(39537/125000)⟩, ⟨areaIndex (0,2,4),true,(702059/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(27579/200000)⟩, ⟨areaIndex (3,7,9),true,(3293/25000)⟩, ⟨areaIndex (0,8,9),false,(593469/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(169091/1000000)⟩, ⟨areaIndex (2,7,9),true,(19699/200000)⟩, ⟨areaIndex (1,7,9),true,(150679/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[220, 7, 214],⟨areaIndex (3,6,9),true,(7943/25000)⟩⟩, .regular ⟨.polynomial 44,[5, 252, 261, 19, 205],⟨areaIndex (0,5,6),true,(65149/500000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 235, 5, 239, 210],⟨areaIndex (2,4,9),true,(30067/250000)⟩⟩, .regular ⟨.polynomial 46,[6, 219, 253, 4, 203],⟨areaIndex (2,7,9),true,(19707/200000)⟩⟩,
   .regular ⟨.polynomial 47,[221, 7, 231, 22, 10, 254, 12],⟨areaIndex (2,5,7),true,(34101/250000)⟩⟩, .regular ⟨.polynomial 17,[221, 275, 255, 250, 23, 248, 203],⟨areaIndex (0,5,7),true,(216617/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[220, 251, 222, 250, 22, 249, 204],⟨areaIndex (5,6,7),true,(16361/100000)⟩⟩, .regular ⟨.polynomial 51,[223, 274, 257, 247, 25, 245, 195],⟨areaIndex (1,6,9),true,(125889/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[265, 14, 231, 12, 263, 244, 201],⟨areaIndex (0,3,8),true,(63511/500000)⟩⟩, .regular ⟨.polynomial 24,[276, 260, 1],⟨areaIndex (0,1,9),true,(311889/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[270, 8, 240],⟨areaIndex (0,2,5),true,(158149/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 261, 227],⟨areaIndex (0,5,9),true,(402617/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(402617/1000000)⟩, ⟨areaIndex (0,2,5),true,(158149/500000)⟩, ⟨areaIndex (0,1,9),true,(311889/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(63511/500000)⟩, ⟨areaIndex (1,6,9),true,(125889/1000000)⟩, ⟨areaIndex (5,6,7),true,(16361/100000)⟩,
   ⟨areaIndex (0,5,7),true,(216617/1000000)⟩, ⟨areaIndex (2,5,7),true,(34101/250000)⟩, ⟨areaIndex (2,7,9),true,(19707/200000)⟩,
   ⟨areaIndex (2,4,9),true,(30067/250000)⟩, ⟨areaIndex (0,5,6),true,(65149/500000)⟩, ⟨areaIndex (3,6,9),true,(7943/25000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[252, 250, 5],⟨areaIndex (1,5,7),true,(34961/100000)⟩⟩, .regular ⟨.polynomial 49,[8, 9, 229],⟨areaIndex (2,5,9),true,(327939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[159, 252, 266, 281, 17, 261, 10],⟨areaIndex (2,6,9),true,(144011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[219, 0, 266, 275, 4, 3],⟨areaIndex (0,5,6),true,(130299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[220, 1, 267, 276, 223, 13],⟨areaIndex (2,4,6),false,(539679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[218, 236, 271, 272, 186, 156, 17],⟨areaIndex (3,7,8),true,(163669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[218, 234, 268, 12, 8, 257],⟨areaIndex (1,7,9),true,(3767/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[219, 235, 269, 13, 22, 5],⟨areaIndex (2,7,9),true,(1971/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[218, 27, 1, 263, 157, 11, 22],⟨areaIndex (0,7,8),true,(21139/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[175, 242, 27, 255, 24, 223, 221],⟨areaIndex (0,8,9),false,(593447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[5, 43, 250, 253, 255, 244, 21],⟨areaIndex (3,7,9),true,(32931/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[175, 240, 5, 244, 268, 10],⟨areaIndex (1,5,8),true,(89123/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(89123/500000)⟩, ⟨areaIndex (3,7,9),true,(32931/250000)⟩, ⟨areaIndex (0,8,9),false,(593447/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(21139/125000)⟩, ⟨areaIndex (2,7,9),true,(1971/20000)⟩, ⟨areaIndex (1,7,9),true,(3767/25000)⟩,
   ⟨areaIndex (3,7,8),true,(163669/1000000)⟩, ⟨areaIndex (2,4,6),false,(539679/1000000)⟩, ⟨areaIndex (0,5,6),true,(130299/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(144011/1000000)⟩, ⟨areaIndex (2,5,9),true,(327939/1000000)⟩, ⟨areaIndex (1,5,7),true,(34961/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[176, 241, 6, 245, 260, 19],⟨areaIndex (2,5,8),true,(27581/200000)⟩⟩, .regular ⟨.polynomial 39,[285, 9, 255],⟨areaIndex (0,2,5),true,(316299/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[286, 277, 11],⟨areaIndex (0,2,9),true,(330011/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 277, 240],⟨areaIndex (0,8,9),true,(44389/125000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 8, 244],⟨areaIndex (2,5,9),true,(163977/500000)⟩⟩, .regular ⟨.polynomial 50,[250, 11, 246],⟨areaIndex (3,5,7),true,(349669/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[250, 7, 244],⟨areaIndex (3,6,9),true,(79431/250000)⟩⟩, .regular ⟨.polynomial 44,[5, 282, 291, 19, 235],⟨areaIndex (0,5,6),true,(1303/10000)⟩⟩,
   .regular ⟨.polynomial 45,[37, 265, 5, 269, 240],⟨areaIndex (2,4,9),true,(120277/1000000)⟩⟩, .regular ⟨.polynomial 46,[6, 249, 283, 4, 233],⟨areaIndex (2,7,9),true,(49281/500000)⟩⟩,
   .regular ⟨.polynomial 47,[251, 7, 261, 22, 9, 284, 12],⟨areaIndex (2,5,7),true,(68211/500000)⟩⟩, .regular ⟨.polynomial 17,[251, 305, 285, 280, 23, 278, 233],⟨areaIndex (0,5,7),true,(108309/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(108309/500000)⟩, ⟨areaIndex (2,5,7),true,(68211/500000)⟩, ⟨areaIndex (2,7,9),true,(49281/500000)⟩,
   ⟨areaIndex (2,4,9),true,(120277/1000000)⟩, ⟨areaIndex (0,5,6),true,(1303/10000)⟩, ⟨areaIndex (3,6,9),true,(79431/250000)⟩,
   ⟨areaIndex (3,5,7),true,(349669/1000000)⟩, ⟨areaIndex (2,5,9),true,(163977/500000)⟩, ⟨areaIndex (0,8,9),true,(44389/125000)⟩,
   ⟨areaIndex (0,2,9),true,(330011/1000000)⟩, ⟨areaIndex (0,2,5),true,(316299/1000000)⟩, ⟨areaIndex (2,5,8),true,(27581/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 51,[252, 303, 286, 276, 24, 274, 224],⟨areaIndex (1,6,9),true,(12589/100000)⟩⟩, .regular ⟨.polynomial 20,[294, 12, 260, 11, 292, 273, 230],⟨areaIndex (0,3,8),true,(7939/62500)⟩⟩,
   .regular ⟨.polynomial 24,[305, 289, 1],⟨areaIndex (0,1,9),true,(31189/100000)⟩⟩, .regular ⟨.polynomial 25,[299, 7, 269],⟨areaIndex (0,2,5),true,(3163/10000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 290, 256],⟨areaIndex (0,5,9),true,(201309/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 7, 257],⟨areaIndex (2,5,9),true,(20499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[187, 280, 294, 309, 15, 289, 8],⟨areaIndex (2,6,9),true,(14403/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[247, 0, 294, 303, 250, 10],⟨areaIndex (2,4,6),false,(539677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[245, 263, 298, 299, 213, 183, 14],⟨areaIndex (3,7,8),true,(16367/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[245, 261, 295, 9, 6, 284],⟨areaIndex (1,7,9),true,(150681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[246, 262, 296, 10, 19, 4],⟨areaIndex (2,7,9),true,(49283/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[245, 24, 1, 290, 184, 9, 19],⟨areaIndex (0,7,8),true,(42279/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(42279/250000)⟩, ⟨areaIndex (2,7,9),true,(49283/500000)⟩, ⟨areaIndex (1,7,9),true,(150681/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(16367/100000)⟩, ⟨areaIndex (2,4,6),false,(539677/1000000)⟩, ⟨areaIndex (2,6,9),true,(14403/100000)⟩,
   ⟨areaIndex (2,5,9),true,(20499/62500)⟩, ⟨areaIndex (0,5,9),true,(201309/500000)⟩, ⟨areaIndex (0,2,5),true,(3163/10000)⟩,
   ⟨areaIndex (0,1,9),true,(31189/100000)⟩, ⟨areaIndex (0,3,8),true,(7939/62500)⟩, ⟨areaIndex (1,6,9),true,(12589/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[202, 269, 23, 282, 21, 250, 248],⟨areaIndex (0,8,9),false,(593441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[5, 70, 277, 280, 282, 271, 18],⟨areaIndex (3,7,9),true,(5269/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[202, 267, 5, 271, 286, 15],⟨areaIndex (2,5,8),true,(34477/250000)⟩⟩, .regular ⟨.polynomial 2,[311, 302, 8],⟨areaIndex (0,2,9),true,(33003/100000)⟩⟩,
   .regular ⟨.polynomial 40,[221, 302, 2],⟨areaIndex (0,3,9),true,(442907/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 303, 266],⟨areaIndex (0,8,9),true,(88779/250000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 7, 270],⟨areaIndex (2,5,9),true,(81997/250000)⟩⟩, .regular ⟨.polynomial 43,[275, 5, 269],⟨areaIndex (3,6,9),true,(12709/40000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 272, 306, 1, 256],⟨areaIndex (2,7,9),true,(9857/100000)⟩⟩, .regular ⟨.polynomial 47,[274, 5, 284, 16, 6, 307, 8],⟨areaIndex (2,5,7),true,(136427/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[315, 7, 281, 18, 313, 294, 251],⟨areaIndex (0,3,8),true,(5081/40000)⟩⟩, .regular ⟨.polynomial 49,[1, 2, 275],⟨areaIndex (2,5,9),true,(327997/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(327997/1000000)⟩, ⟨areaIndex (0,3,8),true,(5081/40000)⟩, ⟨areaIndex (2,5,7),true,(136427/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(9857/100000)⟩, ⟨areaIndex (3,6,9),true,(12709/40000)⟩, ⟨areaIndex (2,5,9),true,(81997/250000)⟩,
   ⟨areaIndex (0,8,9),true,(88779/250000)⟩, ⟨areaIndex (0,3,9),true,(442907/1000000)⟩, ⟨areaIndex (0,2,9),true,(33003/100000)⟩,
   ⟨areaIndex (2,5,8),true,(34477/250000)⟩, ⟨areaIndex (3,7,9),true,(5269/40000)⟩, ⟨areaIndex (0,8,9),false,(593441/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[205, 298, 312, 327, 8, 307, 3],⟨areaIndex (2,6,9),true,(36009/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[261, 277, 311, 25, 9, 1],⟨areaIndex (2,7,9),true,(98571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[260, 12, 16, 305, 199, 3, 8],⟨areaIndex (0,7,8),true,(169117/1000000)⟩⟩, .regular ⟨.polynomial 2,[323, 314, 2],⟨areaIndex (0,2,9),true,(82509/250000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 314, 277],⟨areaIndex (0,8,9),true,(355117/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 3, 281],⟨areaIndex (2,5,9),true,(163999/500000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 282, 316, 0, 266],⟨areaIndex (2,7,9),true,(24643/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[212, 305, 319, 334, 3, 314, 0],⟨areaIndex (2,6,9),true,(144037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[266, 18, 22, 311, 205, 9, 3],⟨areaIndex (0,7,8),true,(84559/500000)⟩⟩, .regular ⟨.polynomial 2,[329, 320, 1],⟨areaIndex (0,2,9),true,(330037/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 320, 283],⟨areaIndex (0,8,9),true,(177559/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(177559/500000)⟩, ⟨areaIndex (0,2,9),true,(330037/1000000)⟩, ⟨areaIndex (0,7,8),true,(84559/500000)⟩,
   ⟨areaIndex (2,6,9),true,(144037/1000000)⟩, ⟨areaIndex (2,7,9),true,(24643/250000)⟩, ⟨areaIndex (2,5,9),true,(163999/500000)⟩,
   ⟨areaIndex (0,8,9),true,(355117/1000000)⟩, ⟨areaIndex (0,2,9),true,(82509/250000)⟩, ⟨areaIndex (0,7,8),true,(169117/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(98571/1000000)⟩, ⟨areaIndex (2,6,9),true,(36009/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(330037/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(442907/1000000)⟩, ⟨areaIndex (0,5,6),true,(1303/10000)⟩, ⟨areaIndex (0,5,9),true,(201309/500000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(177559/500000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(89123/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(280001/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(12709/40000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage0
