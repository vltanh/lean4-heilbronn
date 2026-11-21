module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHHp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(597411/1000000)), ((74899/500000),(201211/500000)), ((641869/1000000),(440367/500000)), ((51/80),(907/1000)), ((641869/1000000),(440367/500000)), ((195439/250000),(1)), ((171849/1000000),(592529/1000000)), ((63617/500000),(473627/1000000)), ((543517/1000000),(393867/500000)), ((248293/1000000),(17849/31250)), ((70551/200000),(272747/500000)), ((733419/1000000),(437097/500000)), ((10073/12500),(1)), ((127233/1000000),(469217/1000000))]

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
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false,
   Bracket.fact (1,5,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,7) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(28045823447/62500000000)⟩, ⟨areaIndex (2,4,8),false,(527979/1000000)⟩, ⟨areaIndex (2,4,5),false,(440367/500000)⟩,
   ⟨areaIndex (1,8,9),false,(717418659207/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(460244884083/500000000000)⟩, ⟨areaIndex (1,3,9),false,(331479731467/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(91367/125000)⟩, ⟨areaIndex (1,2,3),false,(82869869/125000000)⟩, ⟨areaIndex (0,5,9),false,(620833/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(273394365711/500000000000)⟩, ⟨areaIndex (0,3,9),false,(779767/1000000)⟩, ⟨areaIndex (0,3,5),false,(620833/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(257563622707/500000000000)⟩, ⟨areaIndex (0,2,7),false,(58473068289/125000000000)⟩, ⟨areaIndex (0,2,5),false,(273394365711/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(440367/500000)⟩, ⟨areaIndex (0,2,3),false,(435038279163/500000000000)⟩, ⟨areaIndex (0,1,9),false,(144551948797/250000000000)⟩,
   ⟨areaIndex (0,1,7),false,(5833372597/12500000000)⟩, ⟨areaIndex (0,1,5),false,(124918428763/500000000000)⟩, ⟨areaIndex (0,1,3),false,(360998212279/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(58984024773/500000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59633/500000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(1413484789/1953125000)⟩, ⟨areaIndex (1,3,4),true,(20468627/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(20038928273/200000000000)⟩,
   ⟨areaIndex (0,4,9),true,(203353037173/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(298039036257/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(208932383367/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (28045823447/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (527979/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (717418659207/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (460244884083/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (91367/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (257563622707/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (144551948797/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (58984024773/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (20038928273/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (203353037173/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (298039036257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (208932383367/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,9) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 2 1 3 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 1 6 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 0 2 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 0 2 6 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 5 6 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 1 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 7 0 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 8 0 2 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 8 0 2 3 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 6 7 0 2 3 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,6,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,5,6)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,6,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,5,6,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,6,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,6,7)]), ((-1),[(4,6,7)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,2,5) 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,6,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 5 9 0 1 3 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,7,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 1 6 0 5 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,3,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 67, 43],⟨areaIndex (0,4,7),false,(254367/500000)⟩⟩, .regular ⟨.polynomial 1,[13, 69, 60],⟨areaIndex (2,6,9),false,(41141/125000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 60, 26],⟨areaIndex (0,5,9),true,(143097/500000)⟩⟩, .regular ⟨.polynomial 2,[11, 61, 27],⟨areaIndex (0,5,7),false,(434833/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[74, 47, 71, 51, 19],⟨areaIndex (2,3,7),true,(111063/1000000)⟩⟩, .regular ⟨.polynomial 4,[49, 43, 48, 45, 6],⟨areaIndex (2,5,7),true,(71511/500000)⟩⟩,
   .regular ⟨.polynomial 5,[81, 1, 76, 58, 13],⟨areaIndex (0,3,7),true,(167357/1000000)⟩⟩, .regular ⟨.polynomial 6,[76, 40, 71, 54, 8],⟨areaIndex (0,3,4),true,(143251/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[76, 34, 67, 49, 6],⟨areaIndex (0,5,6),true,(52557/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 33, 67, 40, 5],⟨areaIndex (3,7,9),true,(11933/125000)⟩⟩,
   .regular ⟨.polynomial 9,[81, 34, 68, 59, 18],⟨areaIndex (1,7,9),true,(72877/500000)⟩⟩, .regular ⟨.polynomial 10,[66, 78, 45, 87, 63, 80, 27],⟨areaIndex (1,4,7),true,(34157/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(34157/250000)⟩, ⟨areaIndex (1,7,9),true,(72877/500000)⟩, ⟨areaIndex (3,7,9),true,(11933/125000)⟩,
   ⟨areaIndex (0,5,6),true,(52557/500000)⟩, ⟨areaIndex (0,3,4),true,(143251/1000000)⟩, ⟨areaIndex (0,3,7),true,(167357/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(71511/500000)⟩, ⟨areaIndex (2,3,7),true,(111063/1000000)⟩, ⟨areaIndex (0,5,7),false,(434833/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(143097/500000)⟩, ⟨areaIndex (2,6,9),false,(41141/125000)⟩, ⟨areaIndex (0,4,7),false,(254367/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[60, 77, 34, 88, 1, 80, 25],⟨areaIndex (1,6,9),true,(51467/500000)⟩⟩, .regular ⟨.polynomial 12,[43, 76, 36, 5, 42, 77, 22],⟨areaIndex (3,8,9),true,(2203/15625)⟩⟩,
   .regular ⟨.polynomial 13,[83, 66, 57, 89, 81, 69, 21],⟨areaIndex (0,4,7),true,(56221/250000)⟩⟩, .regular ⟨.polynomial 13,[84, 67, 58, 90, 82, 70, 14],⟨areaIndex (1,2,3),true,(293059/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[84, 67, 75, 0, 81, 69, 36],⟨areaIndex (2,6,9),true,(13703/125000)⟩⟩, .regular ⟨.polynomial 15,[41, 92, 75, 71, 14, 69, 22],⟨areaIndex (0,5,7),true,(100143/500000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 72, 42, 71, 44, 70, 23],⟨areaIndex (5,6,7),true,(30741/200000)⟩⟩, .regular ⟨.polynomial 17,[94, 62, 71, 88, 91, 66, 25],⟨areaIndex (0,3,7),true,(186991/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 0, 84, 15, 86, 54, 35],⟨areaIndex (3,7,8),true,(102433/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 85, 1, 63, 88, 54, 37],⟨areaIndex (4,7,8),true,(101653/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 45, 67, 83, 87, 52, 32],⟨areaIndex (2,5,8),true,(127137/1000000)⟩⟩, .regular ⟨.polynomial 21,[70, 83, 15, 62, 92, 51, 39],⟨areaIndex (4,6,7),true,(102239/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(102239/1000000)⟩, ⟨areaIndex (2,5,8),true,(127137/1000000)⟩, ⟨areaIndex (4,7,8),true,(101653/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102433/1000000)⟩, ⟨areaIndex (0,3,7),true,(186991/1000000)⟩, ⟨areaIndex (5,6,7),true,(30741/200000)⟩,
   ⟨areaIndex (0,5,7),true,(100143/500000)⟩, ⟨areaIndex (2,6,9),true,(13703/125000)⟩, ⟨areaIndex (1,2,3),true,(293059/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(56221/250000)⟩, ⟨areaIndex (3,8,9),true,(2203/15625)⟩, ⟨areaIndex (1,6,9),true,(51467/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[97, 83, 11],⟨areaIndex (0,1,9),true,(144467/500000)⟩⟩, .regular ⟨.polynomial 23,[93, 16, 66],⟨areaIndex (0,2,5),true,(145557/500000)⟩⟩,
   .regular ⟨.polynomial 24,[94, 85, 9],⟨areaIndex (0,2,9),true,(36953/125000)⟩⟩, .regular ⟨.polynomial 25,[7, 85, 17],⟨areaIndex (0,3,9),true,(75091/200000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 86, 52],⟨areaIndex (0,5,9),true,(193143/500000)⟩⟩, .regular ⟨.polynomial 27,[79, 77, 10],⟨areaIndex (1,5,7),true,(67941/200000)⟩⟩,
   .regular ⟨.polynomial 28,[73, 68, 8],⟨areaIndex (2,4,8),true,(287653/1000000)⟩⟩, .regular ⟨.polynomial 29,[25, 68, 55],⟨areaIndex (2,5,9),true,(164511/500000)⟩⟩,
   .regular ⟨.polynomial 30,[62, 11, 57],⟨areaIndex (3,5,7),true,(288433/1000000)⟩⟩, .regular ⟨.polynomial 31,[63, 19, 56],⟨areaIndex (3,5,9),true,(20437/62500)⟩⟩,
   .regular ⟨.polynomial 32,[62, 24, 56],⟨areaIndex (3,6,9),true,(35183/125000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [71, 36] ⟨areaIndex (2,4,9),true,(27001/200000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(27001/200000)⟩, ⟨areaIndex (3,6,9),true,(35183/125000)⟩, ⟨areaIndex (3,5,9),true,(20437/62500)⟩,
   ⟨areaIndex (3,5,7),true,(288433/1000000)⟩, ⟨areaIndex (2,5,9),true,(164511/500000)⟩, ⟨areaIndex (2,4,8),true,(287653/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(67941/200000)⟩, ⟨areaIndex (0,5,9),true,(193143/500000)⟩, ⟨areaIndex (0,3,9),true,(75091/200000)⟩,
   ⟨areaIndex (0,2,9),true,(36953/125000)⟩, ⟨areaIndex (0,2,5),true,(145557/500000)⟩, ⟨areaIndex (0,1,9),true,(144467/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 34 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [5, 36] ⟨areaIndex (4,8,9),true,(6459/40000)⟩, .regular ⟨.polynomial 35,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[56, 86, 98, 111, 11, 94, 75],⟨areaIndex (2,6,9),true,(133379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,5, true⟩,[54, 82, 24, 106, 50, 1, 74],⟨areaIndex (3,5,7),false,(280001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[52, 1, 99, 108, 14, 11],⟨areaIndex (0,5,6),true,(15287/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,3, true⟩,[53, 2, 100, 109, 57, 86],⟨areaIndex (2,3,6),false,(539123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[54, 3, 101, 110, 57, 6],⟨areaIndex (2,4,6),false,(538349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,4,8, false⟩,[55, 4, 102, 111, 107, 12, 6],⟨areaIndex (4,6,8),true,(17563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[53, 71, 105, 108, 116, 32, 14],⟨areaIndex (1,7,8),true,(195383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[54, 72, 106, 109, 25, 79, 12],⟨areaIndex (3,7,8),true,(71113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[55, 73, 107, 110, 18, 78, 12],⟨areaIndex (3,8,9),true,(180839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[55, 71, 105, 29, 66, 64],⟨areaIndex (0,1,7),false,(110601/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(110601/250000)⟩, ⟨areaIndex (3,8,9),true,(180839/1000000)⟩, ⟨areaIndex (3,7,8),true,(71113/500000)⟩,
   ⟨areaIndex (1,7,8),true,(195383/1000000)⟩, ⟨areaIndex (4,6,8),true,(17563/125000)⟩, ⟨areaIndex (2,4,6),false,(538349/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(539123/1000000)⟩, ⟨areaIndex (0,5,6),true,(15287/125000)⟩, ⟨areaIndex (3,5,7),false,(280001/500000)⟩,
   ⟨areaIndex (2,6,9),true,(133379/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,8,9),true,(6459/40000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,0,2, true⟩,[56, 72, 106, 30, 62, 60],⟨areaIndex (0,2,7),false,(454667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[57, 73, 107, 31, 24, 98],⟨areaIndex (1,7,9),true,(73621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[58, 74, 108, 32, 23, 18],⟨areaIndex (2,7,9),true,(93571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[54, 72, 1, 6, 106, 84, 83],⟨areaIndex (3,4,7),true,(102171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[10, 80, 91, 47, 21, 85, 8],⟨areaIndex (4,7,8),true,(34091/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[10, 29, 92, 96, 98, 85, 18],⟨areaIndex (3,7,9),true,(125557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[55, 1, 92, 97, 98, 31],⟨areaIndex (2,5,7),true,(144637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[15, 80, 9, 85, 101, 0],⟨areaIndex (2,5,8),true,(139273/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[116, 32],⟨areaIndex (0,2,4),true,(702089/1000000)⟩⟩, .regular ⟨.polynomial 37,[125, 16, 98],⟨areaIndex (0,2,5),true,(38537/125000)⟩⟩,
   .regular ⟨.polynomial 1,[126, 117, 19],⟨areaIndex (0,2,9),true,(319379/1000000)⟩⟩, .regular ⟨.polynomial 38,[102, 97, 6],⟨areaIndex (2,4,8),true,(80591/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(80591/250000)⟩, ⟨areaIndex (0,2,9),true,(319379/1000000)⟩, ⟨areaIndex (0,2,5),true,(38537/125000)⟩,
   ⟨areaIndex (0,2,4),true,(702089/1000000)⟩, ⟨areaIndex (2,5,8),true,(139273/1000000)⟩, ⟨areaIndex (2,5,7),true,(144637/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(125557/1000000)⟩, ⟨areaIndex (4,7,8),true,(34091/250000)⟩, ⟨areaIndex (3,4,7),true,(102171/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(93571/1000000)⟩, ⟨areaIndex (1,7,9),true,(73621/500000)⟩, ⟨areaIndex (0,2,7),false,(454667/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[5, 9, 84],⟨areaIndex (2,5,9),true,(41401/125000)⟩⟩, .regular ⟨.polynomial 40,[91, 15, 86],⟨areaIndex (3,5,7),true,(164113/500000)⟩⟩,
   .regular ⟨.polynomial 41,[92, 15, 85],⟨areaIndex (3,5,9),true,(366839/1000000)⟩⟩, .regular ⟨.polynomial 42,[91, 9, 85],⟨areaIndex (3,6,9),true,(311557/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 123, 132, 35, 76],⟨areaIndex (0,5,6),true,(62699/500000)⟩⟩, .regular ⟨.polynomial 4,[109, 103, 108, 9, 66],⟨areaIndex (2,5,7),true,(5871/40000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 99, 130, 113, 67],⟨areaIndex (0,3,4),true,(36169/250000)⟩⟩, .regular ⟨.polynomial 44,[113, 92, 1, 97, 27],⟨areaIndex (2,5,8),true,(34907/250000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 92, 126, 7, 76],⟨areaIndex (2,7,9),true,(97457/1000000)⟩⟩, .regular ⟨.polynomial 15,[93, 144, 127, 123, 40, 121, 74],⟨areaIndex (0,5,7),true,(214327/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[145, 94, 122, 41, 142, 7, 74],⟨areaIndex (0,3,7),true,(96217/500000)⟩⟩, .regular ⟨.polynomial 21,[118, 131, 4, 110, 14, 99, 87],⟨areaIndex (4,6,7),true,(12907/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(12907/125000)⟩, ⟨areaIndex (0,3,7),true,(96217/500000)⟩, ⟨areaIndex (0,5,7),true,(214327/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(97457/1000000)⟩, ⟨areaIndex (2,5,8),true,(34907/250000)⟩, ⟨areaIndex (0,3,4),true,(36169/250000)⟩,
   ⟨areaIndex (2,5,7),true,(5871/40000)⟩, ⟨areaIndex (0,5,6),true,(62699/500000)⟩, ⟨areaIndex (3,6,9),true,(311557/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(366839/1000000)⟩, ⟨areaIndex (3,5,7),true,(164113/500000)⟩, ⟨areaIndex (2,5,9),true,(41401/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[140, 7, 113],⟨areaIndex (0,2,5),true,(155699/500000)⟩⟩, .regular ⟨.polynomial 25,[2, 131, 19],⟨areaIndex (0,3,9),true,(410991/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 132, 98],⟨areaIndex (0,5,9),true,(400327/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 6, 99],⟨areaIndex (2,5,9),true,(21077/62500)⟩⟩,
   .regular ⟨.polynomial 47,[114, 7, 97],⟨areaIndex (2,8,9),true,(283457/1000000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 78] ⟨areaIndex (2,4,9),true,(68581/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[30, 126, 138, 151, 19, 134, 9],⟨areaIndex (2,6,9),true,(5661/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[95, 74, 8, 146, 143, 19, 112],⟨areaIndex (4,7,8),true,(8983/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,4,8, false⟩,[31, 119, 140, 148, 144, 20, 0],⟨areaIndex (4,6,8),true,(150291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[93, 2, 140, 149, 8, 6],⟨areaIndex (0,5,6),true,(128493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[94, 3, 141, 150, 97, 4],⟨areaIndex (2,4,6),false,(13449/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[92, 110, 144, 147, 12, 31, 21],⟨areaIndex (3,7,8),true,(155971/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(155971/1000000)⟩, ⟨areaIndex (2,4,6),false,(13449/25000)⟩, ⟨areaIndex (0,5,6),true,(128493/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(150291/1000000)⟩, ⟨areaIndex (4,7,8),true,(8983/62500)⟩, ⟨areaIndex (2,6,9),true,(5661/40000)⟩,
   ⟨areaIndex (2,4,9),true,(68581/500000)⟩, ⟨areaIndex (2,8,9),true,(283457/1000000)⟩, ⟨areaIndex (2,5,9),true,(21077/62500)⟩,
   ⟨areaIndex (0,5,9),true,(400327/1000000)⟩, ⟨areaIndex (0,3,9),true,(410991/1000000)⟩, ⟨areaIndex (0,2,5),true,(155699/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[93, 111, 145, 148, 10, 116, 21],⟨areaIndex (3,8,9),true,(9683/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[93, 109, 143, 15, 26, 9],⟨areaIndex (2,7,9),true,(98359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[44, 114, 125, 81, 26, 119, 5],⟨areaIndex (4,7,8),true,(9023/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[4, 15, 126, 130, 132, 119, 23],⟨areaIndex (3,7,9),true,(130783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[89, 1, 126, 131, 132, 20],⟨areaIndex (2,5,7),true,(73419/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[49, 114, 5, 119, 135, 0],⟨areaIndex (2,5,8),true,(69819/500000)⟩⟩,
   .regular ⟨.polynomial 36,[150, 18],⟨areaIndex (0,2,4),true,(351553/500000)⟩⟩, .regular ⟨.polynomial 37,[159, 9, 132],⟨areaIndex (0,2,5),true,(314493/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[160, 151, 13],⟨areaIndex (0,2,9),true,(13101/40000)⟩⟩, .regular ⟨.polynomial 38,[136, 131, 6],⟨areaIndex (2,4,8),true,(5162/15625)⟩⟩,
   .regular ⟨.polynomial 39,[5, 8, 118],⟨areaIndex (2,5,9),true,(338197/1000000)⟩⟩, .regular ⟨.polynomial 41,[125, 10, 118],⟨areaIndex (3,5,9),true,(18983/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(18983/50000)⟩, ⟨areaIndex (2,5,9),true,(338197/1000000)⟩, ⟨areaIndex (2,4,8),true,(5162/15625)⟩,
   ⟨areaIndex (0,2,9),true,(13101/40000)⟩, ⟨areaIndex (0,2,5),true,(314493/1000000)⟩, ⟨areaIndex (0,2,4),true,(351553/500000)⟩,
   ⟨areaIndex (2,5,8),true,(69819/500000)⟩, ⟨areaIndex (2,5,7),true,(73419/500000)⟩, ⟨areaIndex (3,7,9),true,(130783/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(9023/62500)⟩, ⟨areaIndex (2,7,9),true,(98359/1000000)⟩, ⟨areaIndex (3,8,9),true,(9683/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 42,[124, 8, 118],⟨areaIndex (3,6,9),true,(316783/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 156, 165, 22, 109],⟨areaIndex (0,5,6),true,(32263/250000)⟩⟩,
   .regular ⟨.polynomial 4,[142, 136, 141, 8, 99],⟨areaIndex (2,5,7),true,(146839/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 132, 163, 146, 100],⟨areaIndex (0,3,4),true,(28971/200000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 124, 158, 5, 108],⟨areaIndex (2,7,9),true,(24931/250000)⟩⟩, .regular ⟨.polynomial 15,[125, 176, 159, 155, 26, 153, 106],⟨areaIndex (0,5,7),true,(216297/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[177, 126, 154, 27, 174, 6, 106],⟨areaIndex (0,3,7),true,(197739/1000000)⟩⟩, .regular ⟨.polynomial 21,[150, 163, 3, 142, 12, 131, 119],⟨areaIndex (4,6,7),true,(12923/125000)⟩⟩,
   .regular ⟨.polynomial 23,[172, 6, 145],⟨areaIndex (0,2,5),true,(78763/250000)⟩⟩, .regular ⟨.polynomial 26,[3, 163, 129],⟨areaIndex (0,5,9),true,(402297/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 5, 130],⟨areaIndex (2,5,9),true,(339563/1000000)⟩⟩, .regular ⟨.polynomial 47,[145, 6, 128],⟨areaIndex (2,8,9),true,(71431/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(71431/250000)⟩, ⟨areaIndex (2,5,9),true,(339563/1000000)⟩, ⟨areaIndex (0,5,9),true,(402297/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(78763/250000)⟩, ⟨areaIndex (4,6,7),true,(12923/125000)⟩, ⟨areaIndex (0,3,7),true,(197739/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(216297/1000000)⟩, ⟨areaIndex (2,7,9),true,(24931/250000)⟩, ⟨areaIndex (0,3,4),true,(28971/200000)⟩,
   ⟨areaIndex (2,5,7),true,(146839/1000000)⟩, ⟨areaIndex (0,5,6),true,(32263/250000)⟩, ⟨areaIndex (3,6,9),true,(316783/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 109] ⟨areaIndex (2,4,9),true,(138259/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[61, 157, 169, 182, 16, 165, 8],⟨areaIndex (2,6,9),true,(71857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[126, 105, 7, 177, 174, 16, 143],⟨areaIndex (4,7,8),true,(29389/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[123, 1, 170, 179, 6, 5],⟨areaIndex (0,5,6),true,(32377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[124, 2, 171, 180, 127, 3],⟨areaIndex (2,4,6),false,(268881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[121, 137, 171, 11, 20, 6],⟨areaIndex (2,7,9),true,(12491/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[116, 141, 24, 20, 159, 146, 18],⟨areaIndex (3,8,9),true,(200527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[2, 11, 154, 158, 160, 147, 18],⟨areaIndex (3,7,9),true,(1317/10000)⟩⟩,
   .regular ⟨.polynomial 36,[176, 12],⟨areaIndex (0,2,4),true,(351617/500000)⟩⟩, .regular ⟨.polynomial 37,[185, 5, 158],⟨areaIndex (0,2,5),true,(78877/250000)⟩⟩,
   .regular ⟨.polynomial 1,[186, 177, 8],⟨areaIndex (0,2,9),true,(164857/500000)⟩⟩, .regular ⟨.polynomial 38,[162, 157, 8],⟨areaIndex (2,4,8),true,(66589/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(66589/200000)⟩, ⟨areaIndex (0,2,9),true,(164857/500000)⟩, ⟨areaIndex (0,2,5),true,(78877/250000)⟩,
   ⟨areaIndex (0,2,4),true,(351617/500000)⟩, ⟨areaIndex (3,7,9),true,(1317/10000)⟩, ⟨areaIndex (3,8,9),true,(200527/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12491/125000)⟩, ⟨areaIndex (2,4,6),false,(268881/500000)⟩, ⟨areaIndex (0,5,6),true,(32377/250000)⟩,
   ⟨areaIndex (4,7,8),true,(29389/200000)⟩, ⟨areaIndex (2,6,9),true,(71857/500000)⟩, ⟨areaIndex (2,4,9),true,(138259/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[21, 6, 144],⟨areaIndex (2,5,9),true,(339767/1000000)⟩⟩, .regular ⟨.polynomial 41,[151, 6, 144],⟨areaIndex (3,5,9),true,(386527/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[150, 6, 144],⟨areaIndex (3,6,9),true,(3177/10000)⟩⟩, .regular ⟨.polynomial 43,[5, 182, 191, 17, 135],⟨areaIndex (0,5,6),true,(129591/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 157, 188, 171, 125],⟨areaIndex (0,3,4),true,(144877/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 149, 183, 4, 133],⟨areaIndex (2,7,9),true,(100287/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[150, 201, 184, 180, 20, 178, 131],⟨areaIndex (0,5,7),true,(216573/1000000)⟩⟩, .regular ⟨.polynomial 46,[202, 151, 179, 21, 199, 5, 131],⟨areaIndex (0,3,7),true,(200019/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[175, 188, 3, 167, 11, 156, 144],⟨areaIndex (4,6,7),true,(517/5000)⟩⟩, .regular ⟨.polynomial 23,[197, 5, 170],⟨areaIndex (0,2,5),true,(315591/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 188, 154],⟨areaIndex (0,5,9),true,(402573/1000000)⟩⟩, .regular ⟨.polynomial 29,[32, 5, 155],⟨areaIndex (2,5,9),true,(170063/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(170063/500000)⟩, ⟨areaIndex (0,5,9),true,(402573/1000000)⟩, ⟨areaIndex (0,2,5),true,(315591/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(517/5000)⟩, ⟨areaIndex (0,3,7),true,(200019/1000000)⟩, ⟨areaIndex (0,5,7),true,(216573/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(100287/1000000)⟩, ⟨areaIndex (0,3,4),true,(144877/1000000)⟩, ⟨areaIndex (0,5,6),true,(129591/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(3177/10000)⟩, ⟨areaIndex (3,5,9),true,(386527/1000000)⟩, ⟨areaIndex (2,5,9),true,(339767/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[170, 6, 153],⟨areaIndex (2,8,9),true,(286287/1000000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 134] ⟨areaIndex (2,4,9),true,(138531/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[86, 182, 194, 207, 15, 190, 8],⟨areaIndex (2,6,9),true,(36073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[151, 130, 7, 202, 199, 15, 168],⟨areaIndex (4,7,8),true,(463/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[148, 1, 195, 204, 6, 5],⟨areaIndex (0,5,6),true,(25931/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[149, 2, 196, 205, 152, 3],⟨areaIndex (2,4,6),false,(537713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[146, 162, 196, 11, 19, 6],⟨areaIndex (2,7,9),true,(100341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[141, 166, 49, 19, 184, 171, 17],⟨areaIndex (3,8,9),true,(101981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[2, 11, 179, 183, 185, 172, 17],⟨areaIndex (3,7,9),true,(65931/500000)⟩⟩, .regular ⟨.polynomial 36,[201, 12],⟨areaIndex (0,2,4),true,(2813/4000)⟩⟩,
   .regular ⟨.polynomial 37,[210, 5, 183],⟨areaIndex (0,2,5),true,(63131/200000)⟩⟩, .regular ⟨.polynomial 1,[211, 202, 8],⟨areaIndex (0,2,9),true,(82573/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(82573/250000)⟩, ⟨areaIndex (0,2,5),true,(63131/200000)⟩, ⟨areaIndex (0,2,4),true,(2813/4000)⟩,
   ⟨areaIndex (3,7,9),true,(65931/500000)⟩, ⟨areaIndex (3,8,9),true,(101981/500000)⟩, ⟨areaIndex (2,7,9),true,(100341/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(537713/1000000)⟩, ⟨areaIndex (0,5,6),true,(25931/200000)⟩, ⟨areaIndex (4,7,8),true,(463/3125)⟩,
   ⟨areaIndex (2,6,9),true,(36073/250000)⟩, ⟨areaIndex (2,4,9),true,(138531/1000000)⟩, ⟨areaIndex (2,8,9),true,(286287/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[187, 182, 8],⟨areaIndex (2,4,8),true,(4177/12500)⟩⟩, .regular ⟨.polynomial 39,[46, 6, 169],⟨areaIndex (2,5,9),true,(17009/50000)⟩⟩,
   .regular ⟨.polynomial 41,[176, 6, 169],⟨areaIndex (3,5,9),true,(194981/500000)⟩⟩, .regular ⟨.polynomial 42,[175, 6, 169],⟨areaIndex (3,6,9),true,(158931/500000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 207, 216, 17, 160],⟨areaIndex (0,5,6),true,(129667/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 182, 213, 196, 150],⟨areaIndex (0,3,4),true,(1811/12500)⟩⟩,
   .regular ⟨.polynomial 45,[6, 174, 208, 4, 158],⟨areaIndex (2,7,9),true,(20087/200000)⟩⟩, .regular ⟨.polynomial 15,[175, 226, 209, 205, 20, 203, 156],⟨areaIndex (0,5,7),true,(54153/250000)⟩⟩,
   .regular ⟨.polynomial 46,[227, 176, 204, 21, 224, 5, 156],⟨areaIndex (0,3,7),true,(3142/15625)⟩⟩, .regular ⟨.polynomial 21,[200, 213, 3, 192, 11, 181, 169],⟨areaIndex (4,6,7),true,(51701/500000)⟩⟩,
   .regular ⟨.polynomial 23,[222, 5, 195],⟨areaIndex (0,2,5),true,(315667/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 213, 179],⟨areaIndex (0,5,9),true,(100653/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(100653/250000)⟩, ⟨areaIndex (0,2,5),true,(315667/1000000)⟩, ⟨areaIndex (4,6,7),true,(51701/500000)⟩,
   ⟨areaIndex (0,3,7),true,(3142/15625)⟩, ⟨areaIndex (0,5,7),true,(54153/250000)⟩, ⟨areaIndex (2,7,9),true,(20087/200000)⟩,
   ⟨areaIndex (0,3,4),true,(1811/12500)⟩, ⟨areaIndex (0,5,6),true,(129667/1000000)⟩, ⟨areaIndex (3,6,9),true,(158931/500000)⟩,
   ⟨areaIndex (3,5,9),true,(194981/500000)⟩, ⟨areaIndex (2,5,9),true,(17009/50000)⟩, ⟨areaIndex (2,4,8),true,(4177/12500)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[57, 5, 180],⟨areaIndex (2,5,9),true,(170137/500000)⟩⟩, .regular ⟨.polynomial 47,[195, 6, 178],⟨areaIndex (2,8,9),true,(57287/200000)⟩⟩,
   .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 159] ⟨areaIndex (2,4,9),true,(138603/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[111, 207, 219, 232, 15, 215, 8],⟨areaIndex (2,6,9),true,(28889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[176, 155, 7, 227, 224, 15, 193],⟨areaIndex (4,7,8),true,(29747/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[173, 1, 220, 229, 6, 5],⟨areaIndex (0,5,6),true,(32419/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[174, 2, 221, 230, 177, 3],⟨areaIndex (2,4,6),false,(5377/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[171, 187, 221, 11, 19, 6],⟨areaIndex (2,7,9),true,(100449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[166, 191, 74, 19, 209, 196, 17],⟨areaIndex (3,8,9),true,(20567/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[2, 11, 204, 208, 210, 197, 17],⟨areaIndex (3,7,9),true,(131891/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[234, 4, 207],⟨areaIndex (0,2,5),true,(78919/250000)⟩⟩, .regular ⟨.polynomial 1,[235, 226, 7],⟨areaIndex (0,2,9),true,(66089/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(66089/200000)⟩, ⟨areaIndex (0,2,5),true,(78919/250000)⟩, ⟨areaIndex (3,7,9),true,(131891/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(20567/100000)⟩, ⟨areaIndex (2,7,9),true,(100449/1000000)⟩, ⟨areaIndex (2,4,6),false,(5377/10000)⟩,
   ⟨areaIndex (0,5,6),true,(32419/250000)⟩, ⟨areaIndex (4,7,8),true,(29747/200000)⟩, ⟨areaIndex (2,6,9),true,(28889/200000)⟩,
   ⟨areaIndex (2,4,9),true,(138603/1000000)⟩, ⟨areaIndex (2,8,9),true,(57287/200000)⟩, ⟨areaIndex (2,5,9),true,(170137/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[211, 206, 7],⟨areaIndex (2,4,8),true,(66947/200000)⟩⟩, .regular ⟨.polynomial 39,[70, 5, 193],⟨areaIndex (2,5,9),true,(5317/15625)⟩⟩,
   .regular ⟨.polynomial 41,[200, 5, 193],⟨areaIndex (3,5,9),true,(39167/100000)⟩⟩, .regular ⟨.polynomial 42,[199, 5, 193],⟨areaIndex (3,6,9),true,(317891/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 231, 240, 16, 184],⟨areaIndex (0,5,6),true,(64839/500000)⟩⟩, .regular ⟨.polynomial 45,[5, 197, 231, 3, 181],⟨areaIndex (2,7,9),true,(50237/500000)⟩⟩,
   .regular ⟨.polynomial 15,[198, 249, 232, 228, 18, 226, 179],⟨areaIndex (0,5,7),true,(216617/1000000)⟩⟩, .regular ⟨.polynomial 46,[250, 199, 227, 19, 247, 4, 179],⟨areaIndex (0,3,7),true,(20161/100000)⟩⟩,
   .regular ⟨.polynomial 23,[244, 3, 217],⟨areaIndex (0,2,5),true,(157839/500000)⟩⟩, .regular ⟨.polynomial 26,[2, 235, 201],⟨areaIndex (0,5,9),true,(402617/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[79, 4, 202],⟨areaIndex (2,5,9),true,(340313/1000000)⟩⟩, .regular ⟨.polynomial 47,[217, 5, 200],⟨areaIndex (2,8,9),true,(143237/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(143237/500000)⟩, ⟨areaIndex (2,5,9),true,(340313/1000000)⟩, ⟨areaIndex (0,5,9),true,(402617/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(157839/500000)⟩, ⟨areaIndex (0,3,7),true,(20161/100000)⟩, ⟨areaIndex (0,5,7),true,(216617/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(50237/500000)⟩, ⟨areaIndex (0,5,6),true,(64839/500000)⟩, ⟨areaIndex (3,6,9),true,(317891/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(39167/100000)⟩, ⟨areaIndex (2,5,9),true,(5317/15625)⟩, ⟨areaIndex (2,4,8),true,(66947/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 181] ⟨areaIndex (2,4,9),true,(69311/500000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[133, 229, 241, 254, 13, 237, 7],⟨areaIndex (2,6,9),true,(28897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[198, 177, 6, 249, 246, 13, 215],⟨areaIndex (4,7,8),true,(149013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[195, 1, 242, 251, 6, 5],⟨areaIndex (0,5,6),true,(129679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[196, 2, 243, 252, 199, 3],⟨areaIndex (2,4,6),false,(16803/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[193, 209, 243, 10, 17, 6],⟨areaIndex (2,7,9),true,(50239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[188, 213, 96, 17, 231, 218, 15],⟨areaIndex (3,8,9),true,(206513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[2, 33, 226, 230, 232, 219, 15],⟨areaIndex (3,7,9),true,(131897/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[256, 247, 6],⟨areaIndex (0,2,9),true,(66097/200000)⟩⟩, .regular ⟨.polynomial 38,[232, 227, 6],⟨areaIndex (2,4,8),true,(335013/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[91, 4, 214],⟨areaIndex (2,5,9),true,(340317/1000000)⟩⟩, .regular ⟨.polynomial 41,[221, 4, 214],⟨areaIndex (3,5,9),true,(392513/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(392513/1000000)⟩, ⟨areaIndex (2,5,9),true,(340317/1000000)⟩, ⟨areaIndex (2,4,8),true,(335013/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(66097/200000)⟩, ⟨areaIndex (3,7,9),true,(131897/1000000)⟩, ⟨areaIndex (3,8,9),true,(206513/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(50239/500000)⟩, ⟨areaIndex (2,4,6),false,(16803/31250)⟩, ⟨areaIndex (0,5,6),true,(129679/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(149013/1000000)⟩, ⟨areaIndex (2,6,9),true,(28897/200000)⟩, ⟨areaIndex (2,4,9),true,(69311/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[220, 4, 214],⟨areaIndex (3,6,9),true,(317897/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 217, 251, 2, 201],⟨areaIndex (2,7,9),true,(20097/200000)⟩⟩,
   .regular ⟨.polynomial 15,[218, 269, 252, 248, 16, 246, 199],⟨areaIndex (0,5,7),true,(108309/500000)⟩⟩, .regular ⟨.polynomial 48,[219, 268, 253, 245, 17, 243, 191],⟨areaIndex (1,6,9),true,(12589/100000)⟩⟩,
   .regular ⟨.polynomial 46,[271, 220, 248, 18, 268, 4, 200],⟨areaIndex (0,3,7),true,(100933/500000)⟩⟩, .regular ⟨.polynomial 22,[270, 256, 1],⟨areaIndex (0,1,9),true,(31189/100000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 256, 222],⟨areaIndex (0,5,9),true,(201309/500000)⟩⟩, .regular ⟨.polynomial 29,[100, 5, 223],⟨areaIndex (2,5,9),true,(85081/250000)⟩⟩,
   .regular ⟨.polynomial 47,[238, 6, 221],⟨areaIndex (2,8,9),true,(57297/200000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [0, 202] ⟨areaIndex (2,4,9),true,(138627/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[154, 250, 262, 275, 13, 258, 8],⟨areaIndex (2,6,9),true,(9031/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[219, 198, 6, 270, 267, 13, 236],⟨areaIndex (4,7,8),true,(149149/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(149149/1000000)⟩, ⟨areaIndex (2,6,9),true,(9031/62500)⟩, ⟨areaIndex (2,4,9),true,(138627/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(57297/200000)⟩, ⟨areaIndex (2,5,9),true,(85081/250000)⟩, ⟨areaIndex (0,5,9),true,(201309/500000)⟩,
   ⟨areaIndex (0,1,9),true,(31189/100000)⟩, ⟨areaIndex (0,3,7),true,(100933/500000)⟩, ⟨areaIndex (1,6,9),true,(12589/100000)⟩,
   ⟨areaIndex (0,5,7),true,(108309/500000)⟩, ⟨areaIndex (2,7,9),true,(20097/200000)⟩, ⟨areaIndex (3,6,9),true,(317897/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[216, 1, 263, 272, 219, 2],⟨areaIndex (2,4,6),false,(107539/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[213, 229, 263, 10, 7, 254],⟨areaIndex (1,7,9),true,(150681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[214, 230, 264, 11, 17, 6],⟨areaIndex (2,7,9),true,(50243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[209, 234, 117, 17, 252, 239, 15],⟨areaIndex (3,8,9),true,(12933/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[3, 54, 247, 251, 253, 240, 15],⟨areaIndex (3,7,9),true,(65949/500000)⟩⟩, .regular ⟨.polynomial 1,[277, 268, 6],⟨areaIndex (0,2,9),true,(5164/15625)⟩⟩,
   .regular ⟨.polynomial 49,[262, 4, 1],⟨areaIndex (1,3,9),true,(375579/1000000)⟩⟩, .regular ⟨.polynomial 38,[254, 249, 7],⟨areaIndex (2,4,8),true,(335149/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[113, 5, 236],⟨areaIndex (2,5,9),true,(13613/40000)⟩⟩, .regular ⟨.polynomial 41,[243, 5, 236],⟨areaIndex (3,5,9),true,(12279/31250)⟩⟩,
   .regular ⟨.polynomial 42,[242, 5, 236],⟨areaIndex (3,6,9),true,(158949/500000)⟩⟩, .regular ⟨.polynomial 45,[5, 239, 273, 2, 223],⟨areaIndex (2,7,9),true,(12561/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(12561/125000)⟩, ⟨areaIndex (3,6,9),true,(158949/500000)⟩, ⟨areaIndex (3,5,9),true,(12279/31250)⟩,
   ⟨areaIndex (2,5,9),true,(13613/40000)⟩, ⟨areaIndex (2,4,8),true,(335149/1000000)⟩, ⟨areaIndex (1,3,9),true,(375579/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(5164/15625)⟩, ⟨areaIndex (3,7,9),true,(65949/500000)⟩, ⟨areaIndex (3,8,9),true,(12933/62500)⟩,
   ⟨areaIndex (2,7,9),true,(50243/500000)⟩, ⟨areaIndex (1,7,9),true,(150681/1000000)⟩, ⟨areaIndex (2,4,6),false,(107539/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 46,[291, 240, 268, 17, 288, 2, 220],⟨areaIndex (0,3,7),true,(25249/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[169, 265, 277, 290, 7, 273, 1],⟨areaIndex (2,6,9),true,(144499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[234, 213, 1, 285, 282, 6, 251],⟨areaIndex (4,7,8),true,(29843/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[221, 246, 129, 7, 264, 251, 5],⟨areaIndex (3,8,9),true,(51783/250000)⟩⟩,
   .regular ⟨.polynomial 1,[288, 279, 2],⟨areaIndex (0,2,9),true,(330499/1000000)⟩⟩, .regular ⟨.polynomial 38,[264, 259, 2],⟨areaIndex (2,4,8),true,(67043/200000)⟩⟩,
   .regular ⟨.polynomial 41,[252, 2, 245],⟨areaIndex (3,5,9),true,(98283/250000)⟩⟩, .regular ⟨.polynomial 46,[298, 247, 275, 24, 295, 0, 227],⟨areaIndex (0,3,7),true,(101027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[240, 219, 0, 291, 288, 2, 257],⟨areaIndex (4,7,8),true,(2332/15625)⟩⟩, .regular ⟨.polynomial 38,[268, 263, 0],⟨areaIndex (2,4,8),true,(20953/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(20953/62500)⟩, ⟨areaIndex (4,7,8),true,(2332/15625)⟩, ⟨areaIndex (0,3,7),true,(101027/500000)⟩,
   ⟨areaIndex (3,5,9),true,(98283/250000)⟩, ⟨areaIndex (2,4,8),true,(67043/200000)⟩, ⟨areaIndex (0,2,9),true,(330499/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(51783/250000)⟩, ⟨areaIndex (4,7,8),true,(29843/200000)⟩, ⟨areaIndex (2,6,9),true,(144499/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(25249/125000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(330499/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(129679/1000000)⟩, ⟨areaIndex (0,5,9),true,(201309/500000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(375579/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(20953/62500)⟩,
   ⟨areaIndex (3,5,7),false,(280001/500000)⟩, ⟨areaIndex (3,6,9),true,(158949/500000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhpStage0
