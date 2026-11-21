module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHHm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmStage0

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
   Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,6,8) false, Bracket.fact (0,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (0,6,9) true, Bracket.fact (5,6,9) true, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(117393475227/500000000000)⟩, ⟨areaIndex (3,5,8),false,(46754957/200000000)⟩, ⟨areaIndex (2,8,9),false,(28045823447/62500000000)⟩,
   ⟨areaIndex (2,5,9),false,(659306846573/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(527979/1000000)⟩, ⟨areaIndex (2,4,5),false,(440367/500000)⟩,
   ⟨areaIndex (2,3,8),false,(145784643651/250000000000)⟩, ⟨areaIndex (1,8,9),false,(717418659207/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(460244884083/500000000000)⟩,
   ⟨areaIndex (1,5,7),false,(11304622251/15625000000)⟩, ⟨areaIndex (1,4,5),false,(440367/500000)⟩, ⟨areaIndex (1,3,9),false,(331479731467/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(91367/125000)⟩, ⟨areaIndex (1,2,4),false,(91367/125000)⟩, ⟨areaIndex (1,2,3),false,(82869869/125000000)⟩,
   ⟨areaIndex (0,5,9),false,(620833/1000000)⟩, ⟨areaIndex (0,4,5),false,(273394365711/500000000000)⟩, ⟨areaIndex (0,3,5),false,(620833/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(257563622707/500000000000)⟩, ⟨areaIndex (0,2,3),false,(435038279163/500000000000)⟩, ⟨areaIndex (0,1,9),false,(144551948797/250000000000)⟩,
   ⟨areaIndex (0,1,5),false,(124918428763/500000000000)⟩, ⟨areaIndex (0,1,4),false,(86021356279/125000000000)⟩, ⟨areaIndex (0,1,2),false,(54583650837/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,9),true,(340693153427/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(58984024773/500000000000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(150593725227/500000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59633/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(122738470409/500000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(132329014319/500000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(1413484789/1953125000)⟩,
   ⟨areaIndex (1,3,4),true,(20468627/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(20038928273/200000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(203353037173/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(168331480927/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(298039036257/1000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(641869/1000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(186819296181/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(336375084857/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(208932383367/500000000000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (117393475227/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (46754957/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (28045823447/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (659306846573/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (145784643651/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (11304622251/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (340693153427/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (58984024773/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (150593725227/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (122738470409/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (132329014319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (20038928273/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (203353037173/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (168331480927/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (298039036257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (186819296181/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 2 1 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 3 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 4 3 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 6 1 2 3 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 6 1 2 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 2 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 0 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 5 6 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 5 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 1 3 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 6 0 1 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 5 0 1 4 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 2 4 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,6,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,5,6)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,5,6,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,1,7) 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,1,9) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,5,7) 6

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,4,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,9) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 7 1 2 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 7 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 5 9 0 1 3 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 1 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,1,2,6)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,1,2) 6

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,2,5) 6

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,3,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (3,6,9) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[70, 68, 27],⟨areaIndex (0,5,9),true,(143097/500000)⟩⟩, .regular ⟨.polynomial 1,[85, 78, 83, 79, 24],⟨areaIndex (0,4,6),true,(104171/500000)⟩⟩,
   .regular ⟨.polynomial 2,[85, 76, 83, 77, 24],⟨areaIndex (0,5,7),true,(135861/1000000)⟩⟩, .regular ⟨.polynomial 3,[89, 59, 86, 67, 23],⟨areaIndex (1,2,5),true,(34983/100000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 58, 60, 59, 13],⟨areaIndex (1,6,9),true,(50581/500000)⟩⟩, .regular ⟨.polynomial 5,[91, 46, 81, 69, 23],⟨areaIndex (1,2,8),true,(204917/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[84, 49, 82, 53, 10],⟨areaIndex (0,2,7),true,(82779/500000)⟩⟩, .regular ⟨.polynomial 7,[55, 50, 54, 52, 11],⟨areaIndex (2,5,7),true,(71511/500000)⟩⟩,
   .regular ⟨.polynomial 8,[86, 46, 81, 61, 12],⟨areaIndex (0,3,4),true,(33517/250000)⟩⟩, .regular ⟨.polynomial 9,[3, 35, 66, 50, 16],⟨areaIndex (2,5,8),true,(30507/250000)⟩⟩,
   .regular ⟨.polynomial 10,[89, 37, 78, 66, 25],⟨areaIndex (1,7,9),true,(72877/500000)⟩⟩, .regular ⟨.polynomial 11,[75, 37, 67, 52, 18],⟨areaIndex (2,5,9),true,(70487/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(70487/250000)⟩, ⟨areaIndex (1,7,9),true,(72877/500000)⟩, ⟨areaIndex (2,5,8),true,(30507/250000)⟩,
   ⟨areaIndex (0,3,4),true,(33517/250000)⟩, ⟨areaIndex (2,5,7),true,(71511/500000)⟩, ⟨areaIndex (0,2,7),true,(82779/500000)⟩,
   ⟨areaIndex (1,2,8),true,(204917/1000000)⟩, ⟨areaIndex (1,6,9),true,(50581/500000)⟩, ⟨areaIndex (1,2,5),true,(34983/100000)⟩,
   ⟨areaIndex (0,5,7),true,(135861/1000000)⟩, ⟨areaIndex (0,4,6),true,(104171/500000)⟩, ⟨areaIndex (0,5,9),true,(143097/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[75, 5, 51, 98, 72, 90, 31],⟨areaIndex (1,4,7),true,(129587/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 86, 41, 4, 48, 87, 29],⟨areaIndex (3,7,8),true,(49443/500000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 86, 40, 5, 48, 87, 30],⟨areaIndex (3,8,9),true,(13943/100000)⟩⟩, .regular ⟨.polynomial 15,[81, 86, 67, 97, 77, 92, 27],⟨areaIndex (0,3,6),true,(107939/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 98, 72, 93, 80, 87, 28],⟨areaIndex (0,6,9),true,(68003/500000)⟩⟩, .regular ⟨.polynomial 17,[14, 81, 44, 103, 85, 13, 32],⟨areaIndex (1,2,7),true,(114549/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 103, 86, 80, 17, 78, 29],⟨areaIndex (0,5,7),true,(100143/500000)⟩⟩, .regular ⟨.polynomial 19,[43, 104, 86, 79, 87, 78, 30],⟨areaIndex (0,7,8),true,(67441/500000)⟩⟩,
   .regular ⟨.polynomial 20,[45, 82, 47, 81, 49, 80, 31],⟨areaIndex (5,6,7),true,(30741/200000)⟩⟩, .regular ⟨.polynomial 21,[12, 78, 59, 104, 94, 83, 31],⟨areaIndex (0,3,8),true,(61803/500000)⟩⟩,
   .regular ⟨.polynomial 22,[107, 69, 82, 100, 103, 75, 35],⟨areaIndex (0,3,7),true,(90179/500000)⟩⟩, .regular ⟨.polynomial 23,[106, 67, 79, 100, 22, 88, 43],⟨areaIndex (2,5,6),true,(86307/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(86307/500000)⟩, ⟨areaIndex (0,3,7),true,(90179/500000)⟩, ⟨areaIndex (0,3,8),true,(61803/500000)⟩,
   ⟨areaIndex (5,6,7),true,(30741/200000)⟩, ⟨areaIndex (0,7,8),true,(67441/500000)⟩, ⟨areaIndex (0,5,7),true,(100143/500000)⟩,
   ⟨areaIndex (1,2,7),true,(114549/1000000)⟩, ⟨areaIndex (0,6,9),true,(68003/500000)⟩, ⟨areaIndex (0,3,6),true,(107939/500000)⟩,
   ⟨areaIndex (3,8,9),true,(13943/100000)⟩, ⟨areaIndex (3,7,8),true,(49443/500000)⟩, ⟨areaIndex (1,4,7),true,(129587/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[108, 59, 97, 86, 104, 64, 41],⟨areaIndex (1,4,8),true,(186783/1000000)⟩⟩, .regular ⟨.polynomial 25,[72, 51, 68, 55, 71, 52, 28],⟨areaIndex (4,7,8),true,(10053/100000)⟩⟩,
   .regular ⟨.polynomial 26,[108, 9, 21],⟨areaIndex (0,1,9),true,(41271/125000)⟩⟩, .regular ⟨.polynomial 27,[4, 95, 59],⟨areaIndex (0,3,9),true,(183179/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 96, 55],⟨areaIndex (0,5,9),true,(193143/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 97, 53],⟨areaIndex (0,8,9),true,(160441/500000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 17, 77],⟨areaIndex (1,2,4),true,(21071/62500)⟩⟩, .regular ⟨.polynomial 31,[96, 89, 7],⟨areaIndex (1,2,5),true,(179307/500000)⟩⟩,
   .regular ⟨.polynomial 32,[92, 21, 64],⟨areaIndex (1,3,9),true,(165877/500000)⟩⟩, .regular ⟨.polynomial 33,[91, 88, 12],⟨areaIndex (1,5,7),true,(67941/200000)⟩⟩,
   .regular ⟨.polynomial 34,[81, 77, 8],⟨areaIndex (2,4,8),true,(28653/100000)⟩⟩, .regular ⟨.polynomial 35,[27, 77, 62],⟨areaIndex (2,5,9),true,(164511/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(164511/500000)⟩, ⟨areaIndex (2,4,8),true,(28653/100000)⟩, ⟨areaIndex (1,5,7),true,(67941/200000)⟩,
   ⟨areaIndex (1,3,9),true,(165877/500000)⟩, ⟨areaIndex (1,2,5),true,(179307/500000)⟩, ⟨areaIndex (1,2,4),true,(21071/62500)⟩,
   ⟨areaIndex (0,8,9),true,(160441/500000)⟩, ⟨areaIndex (0,5,9),true,(193143/500000)⟩, ⟨areaIndex (0,3,9),true,(183179/500000)⟩,
   ⟨areaIndex (0,1,9),true,(41271/125000)⟩, ⟨areaIndex (4,7,8),true,(10053/100000)⟩, ⟨areaIndex (1,4,8),true,(186783/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[71, 22, 64],⟨areaIndex (3,5,7),true,(142443/500000)⟩⟩, .regular ⟨.polynomial 37,[72, 22, 63],⟨areaIndex (3,5,9),true,(32543/100000)⟩⟩,
   .regular ⟨.polynomial 38,[78],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[62, 104, 116, 121, 20, 5, 31],⟨areaIndex (5,6,7),true,(98553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[63, 105, 117, 122, 109, 97, 30],⟨areaIndex (5,6,8),true,(16457/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[64, 106, 118, 123, 12, 97, 5],⟨areaIndex (5,6,9),true,(418949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[65, 107, 119, 124, 110, 31, 84],⟨areaIndex (6,7,9),true,(20847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[59, 74, 112, 116, 129, 12, 11],⟨areaIndex (1,2,8),true,(302429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[60, 75, 113, 117, 125, 31, 10],⟨areaIndex (1,7,8),true,(190737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[61, 76, 114, 118, 22, 84, 8],⟨areaIndex (3,7,8),true,(70247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[62, 77, 115, 119, 18, 83, 8],⟨areaIndex (3,8,9),true,(89513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[62, 74, 115, 28, 68, 67],⟨areaIndex (0,1,7),false,(110601/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(110601/250000)⟩, ⟨areaIndex (3,8,9),true,(89513/500000)⟩, ⟨areaIndex (3,7,8),true,(70247/500000)⟩,
   ⟨areaIndex (1,7,8),true,(190737/1000000)⟩, ⟨areaIndex (1,2,8),true,(302429/1000000)⟩, ⟨areaIndex (6,7,9),true,(20847/200000)⟩,
   ⟨areaIndex (5,6,9),true,(418949/1000000)⟩, ⟨areaIndex (5,6,8),true,(16457/125000)⟩, ⟨areaIndex (5,6,7),true,(98553/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(32543/100000)⟩, ⟨areaIndex (3,5,7),true,(142443/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[63, 75, 116, 29, 134, 16, 112],⟨areaIndex (1,2,7),true,(160651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[64, 76, 117, 30, 132, 57],⟨areaIndex (1,5,7),false,(630783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[65, 77, 118, 31, 23, 106],⟨areaIndex (1,7,9),true,(153419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[65, 102, 111, 2, 26, 16, 89],⟨areaIndex (4,7,8),true,(16663/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[65, 99, 39, 3, 19, 101, 89],⟨areaIndex (3,7,9),true,(123377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[64, 0, 2, 113, 133, 31, 23],⟨areaIndex (0,7,8),true,(163043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[4, 14, 109, 112, 110, 3],⟨areaIndex (1,6,9),true,(124939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[5, 15, 110, 113, 119, 19, 97],⟨areaIndex (2,6,9),true,(63899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[63, 80, 5, 11, 119, 94, 93],⟨areaIndex (3,4,7),true,(102171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,6, false⟩,[18, 92, 47, 107, 134, 41, 128],⟨areaIndex (0,6,8),true,(27383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[62, 6, 101, 105, 135, 56, 0],⟨areaIndex (0,6,7),true,(29057/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[63, 7, 102, 106, 107, 49],⟨areaIndex (2,5,7),true,(143737/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(143737/1000000)⟩, ⟨areaIndex (0,6,7),true,(29057/250000)⟩, ⟨areaIndex (0,6,8),true,(27383/250000)⟩,
   ⟨areaIndex (3,4,7),true,(102171/1000000)⟩, ⟨areaIndex (2,6,9),true,(63899/500000)⟩, ⟨areaIndex (1,6,9),true,(124939/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(163043/1000000)⟩, ⟨areaIndex (3,7,9),true,(123377/1000000)⟩, ⟨areaIndex (4,7,8),true,(16663/125000)⟩,
   ⟨areaIndex (1,7,9),true,(153419/1000000)⟩, ⟨areaIndex (1,5,7),false,(630783/1000000)⟩, ⟨areaIndex (1,2,7),true,(160651/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[64, 8, 103, 107, 21, 100, 61],⟨areaIndex (3,5,7),false,(612273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[65, 9, 104, 108, 66, 61],⟨areaIndex (4,5,7),false,(30591/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[64, 86, 104, 105, 38, 21, 20],⟨areaIndex (5,6,7),true,(99843/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[2, 91, 17, 98, 47, 134, 4],⟨areaIndex (0,6,8),true,(14399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[2, 92, 12, 95, 112, 4],⟨areaIndex (2,5,8),true,(6367/50000)⟩⟩, .regular ⟨.polynomial 39,[120, 22],⟨areaIndex (1,5,9),true,(140817/200000)⟩⟩,
   .regular ⟨.polynomial 40,[148, 7, 121],⟨areaIndex (0,1,7),true,(75557/250000)⟩⟩, .regular ⟨.polynomial 41,[149, 50, 12],⟨areaIndex (0,1,9),true,(70789/200000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 136, 92],⟨areaIndex (0,8,9),true,(349043/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 129, 120],⟨areaIndex (1,2,3),true,(346651/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[128, 125, 7],⟨areaIndex (1,5,7),true,(192843/500000)⟩⟩, .regular ⟨.polynomial 45,[118, 114, 19],⟨areaIndex (2,4,8),true,(39913/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(39913/125000)⟩, ⟨areaIndex (1,5,7),true,(192843/500000)⟩, ⟨areaIndex (1,2,3),true,(346651/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(349043/1000000)⟩, ⟨areaIndex (0,1,9),true,(70789/200000)⟩, ⟨areaIndex (0,1,7),true,(75557/250000)⟩,
   ⟨areaIndex (1,5,9),true,(140817/200000)⟩, ⟨areaIndex (2,5,8),true,(6367/50000)⟩, ⟨areaIndex (0,6,8),true,(14399/125000)⟩,
   ⟨areaIndex (5,6,7),true,(99843/500000)⟩, ⟨areaIndex (4,5,7),false,(30591/50000)⟩, ⟨areaIndex (3,5,7),false,(612273/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[12, 114, 99],⟨areaIndex (2,5,9),true,(329737/1000000)⟩⟩, .regular ⟨.polynomial 47,[108, 27, 101],⟨areaIndex (3,5,7),true,(163247/500000)⟩⟩,
   .regular ⟨.polynomial 48,[109, 27, 100],⟨areaIndex (3,5,9),true,(182513/500000)⟩⟩, .regular ⟨.polynomial 4,[133, 24, 9, 130, 25],⟨areaIndex (1,6,9),true,(63213/500000)⟩⟩,
   .regular ⟨.polynomial 7,[124, 119, 123, 11, 80],⟨areaIndex (2,5,7),true,(144673/1000000)⟩⟩, .regular ⟨.polynomial 9,[33, 103, 134, 118, 84],⟨areaIndex (2,5,8),true,(33667/250000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 105, 146, 12, 93],⟨areaIndex (1,7,9),true,(158491/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 150, 131, 161, 141, 156, 91],⟨areaIndex (0,3,6),true,(112243/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 162, 14, 157, 144, 151, 92],⟨areaIndex (0,6,9),true,(14337/100000)⟩⟩, .regular ⟨.polynomial 49,[37, 149, 122, 14, 145, 27, 88],⟨areaIndex (0,2,7),true,(88937/500000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 167, 150, 144, 53, 142, 93],⟨areaIndex (0,5,7),true,(214327/1000000)⟩⟩, .regular ⟨.polynomial 50,[136, 12, 123, 34, 131, 143, 44],⟨areaIndex (1,4,7),true,(34587/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(34587/250000)⟩, ⟨areaIndex (0,5,7),true,(214327/1000000)⟩, ⟨areaIndex (0,2,7),true,(88937/500000)⟩,
   ⟨areaIndex (0,6,9),true,(14337/100000)⟩, ⟨areaIndex (0,3,6),true,(112243/500000)⟩, ⟨areaIndex (1,7,9),true,(158491/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(33667/250000)⟩, ⟨areaIndex (2,5,7),true,(144673/1000000)⟩, ⟨areaIndex (1,6,9),true,(63213/500000)⟩,
   ⟨areaIndex (3,5,9),true,(182513/500000)⟩, ⟨areaIndex (3,5,7),true,(163247/500000)⟩, ⟨areaIndex (2,5,9),true,(329737/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[167, 28, 18, 161, 55, 149, 104],⟨areaIndex (2,5,6),true,(48983/250000)⟩⟩, .regular ⟨.polynomial 51,[170, 112, 145, 56, 18, 10, 93],⟨areaIndex (0,3,7),true,(25137/125000)⟩⟩,
   .regular ⟨.polynomial 26,[168, 5, 10],⟨areaIndex (0,1,9),true,(90699/250000)⟩⟩, .regular ⟨.polynomial 27,[1, 155, 34],⟨areaIndex (0,3,9),true,(417473/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 156, 115],⟨areaIndex (0,5,9),true,(400327/1000000)⟩⟩, .regular ⟨.polynomial 30,[40, 5, 136],⟨areaIndex (1,2,4),true,(391999/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[155, 148, 5],⟨areaIndex (1,2,5),true,(95483/250000)⟩⟩, .regular ⟨.polynomial 32,[151, 12, 38],⟨areaIndex (1,3,9),true,(93717/250000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 134, 119],⟨areaIndex (2,5,9),true,(330673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[116, 158, 170, 175, 10, 22, 16],⟨areaIndex (5,6,7),true,(210837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[117, 159, 171, 176, 162, 15, 136],⟨areaIndex (6,7,9),true,(26737/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[114, 146, 9, 13, 168, 23, 133],⟨areaIndex (4,7,8),true,(18163/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(18163/125000)⟩, ⟨areaIndex (6,7,9),true,(26737/250000)⟩, ⟨areaIndex (5,6,7),true,(210837/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(330673/1000000)⟩, ⟨areaIndex (1,3,9),true,(93717/250000)⟩, ⟨areaIndex (1,2,5),true,(95483/250000)⟩,
   ⟨areaIndex (1,2,4),true,(391999/1000000)⟩, ⟨areaIndex (0,5,9),true,(400327/1000000)⟩, ⟨areaIndex (0,3,9),true,(417473/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(90699/250000)⟩, ⟨areaIndex (0,3,7),true,(25137/125000)⟩, ⟨areaIndex (2,5,6),true,(48983/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[112, 127, 165, 169, 182, 6, 5],⟨areaIndex (1,2,8),true,(157863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[113, 128, 166, 170, 11, 40, 23],⟨areaIndex (3,7,8),true,(3143/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[114, 129, 167, 171, 10, 135, 23],⟨areaIndex (3,8,9),true,(97227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[114, 126, 167, 16, 185, 8, 163],⟨areaIndex (1,2,7),true,(10259/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[115, 127, 168, 17, 13, 34],⟨areaIndex (1,7,9),true,(159817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[114, 148, 17, 1, 9, 150, 138],⟨areaIndex (3,7,9),true,(128863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[113, 0, 1, 162, 182, 80, 33],⟨areaIndex (0,7,8),true,(167517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[53, 9, 158, 161, 37, 2],⟨areaIndex (1,6,9),true,(12737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[54, 10, 159, 162, 168, 11, 146],⟨areaIndex (2,6,9),true,(128041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[111, 7, 148, 156, 182, 25, 41],⟨areaIndex (0,6,7),true,(29377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[110, 10, 149, 153, 154, 28],⟨areaIndex (2,5,7),true,(36491/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[46, 135, 9, 142, 27, 178, 1],⟨areaIndex (0,6,8),true,(58347/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(58347/500000)⟩, ⟨areaIndex (2,5,7),true,(36491/250000)⟩, ⟨areaIndex (0,6,7),true,(29377/250000)⟩,
   ⟨areaIndex (2,6,9),true,(128041/1000000)⟩, ⟨areaIndex (1,6,9),true,(12737/100000)⟩, ⟨areaIndex (0,7,8),true,(167517/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(128863/1000000)⟩, ⟨areaIndex (1,7,9),true,(159817/1000000)⟩, ⟨areaIndex (1,2,7),true,(10259/62500)⟩,
   ⟨areaIndex (3,8,9),true,(97227/500000)⟩, ⟨areaIndex (3,7,8),true,(3143/20000)⟩, ⟨areaIndex (1,2,8),true,(157863/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[163, 13],⟨areaIndex (1,5,9),true,(353399/500000)⟩⟩, .regular ⟨.polynomial 40,[191, 3, 164],⟨areaIndex (0,1,7),true,(75877/250000)⟩⟩,
   .regular ⟨.polynomial 41,[192, 29, 6],⟨areaIndex (0,1,9),true,(18187/50000)⟩⟩, .regular ⟨.polynomial 42,[8, 179, 135],⟨areaIndex (0,8,9),true,(353517/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 172, 163],⟨areaIndex (1,2,3),true,(5471/15625)⟩⟩, .regular ⟨.polynomial 44,[171, 168, 19],⟨areaIndex (1,5,7),true,(396837/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[161, 157, 18],⟨areaIndex (2,4,8),true,(41413/125000)⟩⟩, .regular ⟨.polynomial 46,[8, 157, 142],⟨areaIndex (2,5,9),true,(82991/250000)⟩⟩,
   .regular ⟨.polynomial 47,[151, 18, 144],⟨areaIndex (3,5,7),true,(6863/20000)⟩⟩, .regular ⟨.polynomial 48,[152, 18, 143],⟨areaIndex (3,5,9),true,(190227/500000)⟩⟩,
   .regular ⟨.polynomial 52,[204, 173, 200, 18, 70],⟨areaIndex (1,2,6),true,(18631/200000)⟩⟩, .regular ⟨.polynomial 4,[177, 18, 10, 174, 69],⟨areaIndex (1,6,9),true,(12777/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(12777/100000)⟩, ⟨areaIndex (1,2,6),true,(18631/200000)⟩, ⟨areaIndex (3,5,9),true,(190227/500000)⟩,
   ⟨areaIndex (3,5,7),true,(6863/20000)⟩, ⟨areaIndex (2,5,9),true,(82991/250000)⟩, ⟨areaIndex (2,4,8),true,(41413/125000)⟩,
   ⟨areaIndex (1,5,7),true,(396837/1000000)⟩, ⟨areaIndex (1,2,3),true,(5471/15625)⟩, ⟨areaIndex (0,8,9),true,(353517/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(18187/50000)⟩, ⟨areaIndex (0,1,7),true,(75877/250000)⟩, ⟨areaIndex (1,5,9),true,(353399/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 53,[173, 13, 172, 167, 125],⟨areaIndex (2,3,7),true,(11631/125000)⟩⟩, .regular ⟨.polynomial 9,[24, 147, 178, 162, 128],⟨areaIndex (2,5,8),true,(17049/125000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 149, 190, 13, 137],⟨areaIndex (1,7,9),true,(32073/200000)⟩⟩, .regular ⟨.polynomial 15,[10, 194, 175, 205, 185, 200, 135],⟨areaIndex (0,3,6),true,(22493/100000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 206, 15, 201, 188, 195, 136],⟨areaIndex (0,6,9),true,(71999/500000)⟩⟩, .regular ⟨.polynomial 49,[28, 193, 166, 15, 189, 22, 132],⟨areaIndex (0,2,7),true,(7227/40000)⟩⟩,
   .regular ⟨.polynomial 18,[153, 211, 194, 188, 37, 186, 137],⟨areaIndex (0,5,7),true,(216297/1000000)⟩⟩, .regular ⟨.polynomial 54,[190, 20, 70, 36, 187, 175, 88],⟨areaIndex (1,4,7),true,(28107/200000)⟩⟩,
   .regular ⟨.polynomial 23,[211, 23, 19, 205, 39, 9, 148],⟨areaIndex (2,5,6),true,(198773/1000000)⟩⟩, .regular ⟨.polynomial 51,[214, 156, 189, 40, 19, 11, 137],⟨areaIndex (0,3,7),true,(208109/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[212, 207, 11],⟨areaIndex (0,1,2),true,(55831/200000)⟩⟩, .regular ⟨.polynomial 26,[213, 6, 11],⟨areaIndex (0,1,9),true,(11399/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(11399/31250)⟩, ⟨areaIndex (0,1,2),true,(55831/200000)⟩, ⟨areaIndex (0,3,7),true,(208109/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(198773/1000000)⟩, ⟨areaIndex (1,4,7),true,(28107/200000)⟩, ⟨areaIndex (0,5,7),true,(216297/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7227/40000)⟩, ⟨areaIndex (0,6,9),true,(71999/500000)⟩, ⟨areaIndex (0,3,6),true,(22493/100000)⟩,
   ⟨areaIndex (1,7,9),true,(32073/200000)⟩, ⟨areaIndex (2,5,8),true,(17049/125000)⟩, ⟨areaIndex (2,3,7),true,(11631/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[5, 200, 159],⟨areaIndex (0,5,9),true,(402297/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 5, 180],⟨areaIndex (1,2,4),true,(397679/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 192, 5],⟨areaIndex (1,2,5),true,(12029/31250)⟩⟩, .regular ⟨.polynomial 32,[195, 12, 33],⟨areaIndex (1,3,9),true,(95557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[159, 17, 213, 218, 9, 22, 29],⟨areaIndex (5,6,7),true,(107199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[160, 18, 214, 219, 205, 14, 179],⟨areaIndex (6,7,9),true,(107347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[90, 193, 32, 220, 7, 38],⟨areaIndex (1,2,6),true,(23297/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[158, 18, 9, 13, 212, 24, 177],⟨areaIndex (4,7,8),true,(74999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[156, 171, 209, 213, 9, 6, 5],⟨areaIndex (1,2,8),true,(39663/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[157, 172, 210, 214, 11, 84, 24],⟨areaIndex (3,7,8),true,(20147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[157, 169, 210, 15, 11, 7, 206],⟨areaIndex (1,2,7),true,(20577/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[158, 170, 211, 16, 11, 34],⟨areaIndex (1,7,9),true,(160519/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(160519/1000000)⟩, ⟨areaIndex (1,2,7),true,(20577/125000)⟩, ⟨areaIndex (3,7,8),true,(20147/125000)⟩,
   ⟨areaIndex (1,2,8),true,(39663/125000)⟩, ⟨areaIndex (4,7,8),true,(74999/500000)⟩, ⟨areaIndex (1,2,6),true,(23297/250000)⟩,
   ⟨areaIndex (6,7,9),true,(107347/1000000)⟩, ⟨areaIndex (5,6,7),true,(107199/500000)⟩, ⟨areaIndex (1,3,9),true,(95557/250000)⟩,
   ⟨areaIndex (1,2,5),true,(12029/31250)⟩, ⟨areaIndex (1,2,4),true,(397679/1000000)⟩, ⟨areaIndex (0,5,9),true,(402297/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[157, 191, 16, 1, 8, 193, 181],⟨areaIndex (3,7,9),true,(129799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[156, 0, 1, 205, 225, 123, 33],⟨areaIndex (0,7,8),true,(84117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[96, 9, 201, 204, 37, 2],⟨areaIndex (1,6,9),true,(127873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[97, 10, 202, 205, 211, 31, 189],⟨areaIndex (2,6,9),true,(128231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[154, 6, 191, 27, 225, 24, 40],⟨areaIndex (0,6,7),true,(117821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[154, 180, 27, 34, 198, 186, 31],⟨areaIndex (3,8,9),true,(201131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[154, 10, 193, 197, 198, 28],⟨areaIndex (2,5,7),true,(36567/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[90, 179, 9, 186, 27, 222, 2],⟨areaIndex (0,6,8),true,(116809/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[207, 14],⟨areaIndex (1,5,9),true,(707197/1000000)⟩⟩, .regular ⟨.polynomial 56,[235, 230, 14],⟨areaIndex (0,1,2),true,(69797/250000)⟩⟩,
   .regular ⟨.polynomial 40,[236, 5, 209],⟨areaIndex (0,1,7),true,(303821/1000000)⟩⟩, .regular ⟨.polynomial 41,[237, 30, 8],⟨areaIndex (0,1,9),true,(364871/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(364871/1000000)⟩, ⟨areaIndex (0,1,7),true,(303821/1000000)⟩, ⟨areaIndex (0,1,2),true,(69797/250000)⟩,
   ⟨areaIndex (1,5,9),true,(707197/1000000)⟩, ⟨areaIndex (0,6,8),true,(116809/1000000)⟩, ⟨areaIndex (2,5,7),true,(36567/250000)⟩,
   ⟨areaIndex (3,8,9),true,(201131/1000000)⟩, ⟨areaIndex (0,6,7),true,(117821/1000000)⟩, ⟨areaIndex (2,6,9),true,(128231/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(127873/1000000)⟩, ⟨areaIndex (0,7,8),true,(84117/500000)⟩, ⟨areaIndex (3,7,9),true,(129799/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 42,[10, 224, 180],⟨areaIndex (0,8,9),true,(177117/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 217, 36],⟨areaIndex (1,2,3),true,(43833/125000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 216, 29],⟨areaIndex (1,2,5),true,(384961/1000000)⟩⟩, .regular ⟨.polynomial 44,[217, 214, 22],⟨areaIndex (1,5,7),true,(200199/500000)⟩⟩,
   .regular ⟨.polynomial 45,[207, 203, 20],⟨areaIndex (2,4,8),true,(167999/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 203, 188],⟨areaIndex (2,5,9),true,(83067/250000)⟩⟩,
   .regular ⟨.polynomial 47,[197, 20, 190],⟨areaIndex (3,5,7),true,(43397/125000)⟩⟩, .regular ⟨.polynomial 48,[198, 13, 189],⟨areaIndex (3,5,9),true,(387131/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 219, 246, 21, 116],⟨areaIndex (1,2,6),true,(46647/500000)⟩⟩, .regular ⟨.polynomial 4,[223, 21, 12, 220, 115],⟨areaIndex (1,6,9),true,(31983/250000)⟩⟩,
   .regular ⟨.polynomial 53,[219, 15, 218, 213, 171],⟨areaIndex (2,3,7),true,(93089/1000000)⟩⟩, .regular ⟨.polynomial 9,[26, 193, 224, 208, 174],⟨areaIndex (2,5,8),true,(136597/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(136597/1000000)⟩, ⟨areaIndex (2,3,7),true,(93089/1000000)⟩, ⟨areaIndex (1,6,9),true,(31983/250000)⟩,
   ⟨areaIndex (1,2,6),true,(46647/500000)⟩, ⟨areaIndex (3,5,9),true,(387131/1000000)⟩, ⟨areaIndex (3,5,7),true,(43397/125000)⟩,
   ⟨areaIndex (2,5,9),true,(83067/250000)⟩, ⟨areaIndex (2,4,8),true,(167999/500000)⟩, ⟨areaIndex (1,5,7),true,(200199/500000)⟩,
   ⟨areaIndex (1,2,5),true,(384961/1000000)⟩, ⟨areaIndex (1,2,3),true,(43833/125000)⟩, ⟨areaIndex (0,8,9),true,(177117/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[12, 195, 236, 15, 183],⟨areaIndex (1,7,9),true,(80297/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 240, 221, 251, 231, 246, 181],⟨areaIndex (0,3,6),true,(56249/250000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 252, 17, 247, 234, 241, 182],⟨areaIndex (0,6,9),true,(18011/125000)⟩⟩, .regular ⟨.polynomial 49,[30, 239, 212, 16, 235, 25, 178],⟨areaIndex (0,2,7),true,(36219/200000)⟩⟩,
   .regular ⟨.polynomial 18,[199, 257, 240, 234, 39, 232, 183],⟨areaIndex (0,5,7),true,(216573/1000000)⟩⟩, .regular ⟨.polynomial 54,[236, 22, 116, 14, 233, 221, 134],⟨areaIndex (1,4,7),true,(140931/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[257, 26, 21, 251, 41, 9, 194],⟨areaIndex (2,5,6),true,(99641/500000)⟩⟩, .regular ⟨.polynomial 51,[260, 202, 235, 42, 20, 11, 183],⟨areaIndex (0,3,7),true,(210641/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[258, 253, 11],⟨areaIndex (0,1,2),true,(139647/500000)⟩⟩, .regular ⟨.polynomial 26,[259, 6, 11],⟨areaIndex (0,1,9),true,(18251/50000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 246, 205],⟨areaIndex (0,5,9),true,(402573/1000000)⟩⟩, .regular ⟨.polynomial 30,[36, 5, 226],⟨areaIndex (1,2,4),true,(398547/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(398547/1000000)⟩, ⟨areaIndex (0,5,9),true,(402573/1000000)⟩, ⟨areaIndex (0,1,9),true,(18251/50000)⟩,
   ⟨areaIndex (0,1,2),true,(139647/500000)⟩, ⟨areaIndex (0,3,7),true,(210641/1000000)⟩, ⟨areaIndex (2,5,6),true,(99641/500000)⟩,
   ⟨areaIndex (1,4,7),true,(140931/1000000)⟩, ⟨areaIndex (0,5,7),true,(216573/1000000)⟩, ⟨areaIndex (0,2,7),true,(36219/200000)⟩,
   ⟨areaIndex (0,6,9),true,(18011/125000)⟩, ⟨areaIndex (0,3,6),true,(56249/250000)⟩, ⟨areaIndex (1,7,9),true,(80297/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[15, 238, 5],⟨areaIndex (1,2,5),true,(48197/125000)⟩⟩, .regular ⟨.polynomial 32,[241, 12, 36],⟨areaIndex (1,3,9),true,(383393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[205, 17, 259, 264, 9, 22, 31],⟨areaIndex (5,6,7),true,(53853/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[206, 18, 260, 265, 251, 14, 225],⟨areaIndex (6,7,9),true,(21479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[136, 239, 35, 266, 7, 41],⟨areaIndex (1,2,6),true,(23329/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[204, 18, 9, 13, 258, 24, 223],⟨areaIndex (4,7,8),true,(37957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[202, 217, 255, 259, 9, 6, 5],⟨areaIndex (1,2,8),true,(317653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[203, 218, 256, 260, 11, 130, 24],⟨areaIndex (3,7,8),true,(162291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[203, 215, 256, 15, 11, 7, 252],⟨areaIndex (1,2,7),true,(82367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[204, 216, 257, 16, 11, 36],⟨areaIndex (1,7,9),true,(20077/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[203, 237, 16, 1, 8, 239, 227],⟨areaIndex (3,7,9),true,(129947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[202, 0, 1, 251, 271, 169, 34],⟨areaIndex (0,7,8),true,(42087/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(42087/250000)⟩, ⟨areaIndex (3,7,9),true,(129947/1000000)⟩, ⟨areaIndex (1,7,9),true,(20077/125000)⟩,
   ⟨areaIndex (1,2,7),true,(82367/500000)⟩, ⟨areaIndex (3,7,8),true,(162291/1000000)⟩, ⟨areaIndex (1,2,8),true,(317653/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(37957/250000)⟩, ⟨areaIndex (1,2,6),true,(23329/250000)⟩, ⟨areaIndex (6,7,9),true,(21479/200000)⟩,
   ⟨areaIndex (5,6,7),true,(53853/250000)⟩, ⟨areaIndex (1,3,9),true,(383393/1000000)⟩, ⟨areaIndex (1,2,5),true,(48197/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[142, 9, 247, 250, 39, 2],⟨areaIndex (1,6,9),true,(63973/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[143, 10, 248, 251, 257, 31, 235],⟨areaIndex (2,6,9),true,(32069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[200, 6, 237, 27, 271, 24, 42],⟨areaIndex (0,6,7),true,(117851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[200, 226, 27, 34, 244, 232, 31],⟨areaIndex (3,8,9),true,(20521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[200, 10, 239, 243, 244, 28],⟨areaIndex (2,5,7),true,(2286/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[136, 225, 9, 232, 27, 268, 2],⟨areaIndex (0,6,8),true,(116823/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[253, 14],⟨areaIndex (1,5,9),true,(141449/200000)⟩⟩, .regular ⟨.polynomial 56,[281, 276, 14],⟨areaIndex (0,1,2),true,(69829/250000)⟩⟩,
   .regular ⟨.polynomial 40,[282, 5, 255],⟨areaIndex (0,1,7),true,(303851/1000000)⟩⟩, .regular ⟨.polynomial 41,[283, 30, 8],⟨areaIndex (0,1,9),true,(182517/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 270, 226],⟨areaIndex (0,8,9),true,(88587/250000)⟩⟩, .regular ⟨.polynomial 43,[14, 263, 36],⟨areaIndex (1,2,3),true,(350823/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(350823/1000000)⟩, ⟨areaIndex (0,8,9),true,(88587/250000)⟩, ⟨areaIndex (0,1,9),true,(182517/500000)⟩,
   ⟨areaIndex (0,1,7),true,(303851/1000000)⟩, ⟨areaIndex (0,1,2),true,(69829/250000)⟩, ⟨areaIndex (1,5,9),true,(141449/200000)⟩,
   ⟨areaIndex (0,6,8),true,(116823/1000000)⟩, ⟨areaIndex (2,5,7),true,(2286/15625)⟩, ⟨areaIndex (3,8,9),true,(20521/100000)⟩,
   ⟨areaIndex (0,6,7),true,(117851/1000000)⟩, ⟨areaIndex (2,6,9),true,(32069/250000)⟩, ⟨areaIndex (1,6,9),true,(63973/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 57,[19, 262, 29],⟨areaIndex (1,2,5),true,(192799/500000)⟩⟩, .regular ⟨.polynomial 44,[263, 260, 22],⟨areaIndex (1,5,7),true,(100353/250000)⟩⟩,
   .regular ⟨.polynomial 45,[253, 249, 20],⟨areaIndex (2,4,8),true,(84457/250000)⟩⟩, .regular ⟨.polynomial 46,[10, 249, 234],⟨areaIndex (2,5,9),true,(20769/62500)⟩⟩,
   .regular ⟨.polynomial 47,[243, 20, 236],⟨areaIndex (3,5,7),true,(348291/1000000)⟩⟩, .regular ⟨.polynomial 48,[244, 13, 235],⟨areaIndex (3,5,9),true,(39121/100000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 265, 292, 21, 162],⟨areaIndex (1,2,6),true,(46673/500000)⟩⟩, .regular ⟨.polynomial 4,[269, 21, 12, 266, 161],⟨areaIndex (1,6,9),true,(127953/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[265, 15, 264, 259, 217],⟨areaIndex (2,3,7),true,(46547/500000)⟩⟩, .regular ⟨.polynomial 9,[26, 239, 270, 254, 220],⟨areaIndex (2,5,8),true,(68321/500000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 241, 282, 15, 229],⟨areaIndex (1,7,9),true,(80313/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 286, 267, 297, 277, 292, 227],⟨areaIndex (0,3,6),true,(225017/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(225017/1000000)⟩, ⟨areaIndex (1,7,9),true,(80313/500000)⟩, ⟨areaIndex (2,5,8),true,(68321/500000)⟩,
   ⟨areaIndex (2,3,7),true,(46547/500000)⟩, ⟨areaIndex (1,6,9),true,(127953/1000000)⟩, ⟨areaIndex (1,2,6),true,(46673/500000)⟩,
   ⟨areaIndex (3,5,9),true,(39121/100000)⟩, ⟨areaIndex (3,5,7),true,(348291/1000000)⟩, ⟨areaIndex (2,5,9),true,(20769/62500)⟩,
   ⟨areaIndex (2,4,8),true,(84457/250000)⟩, ⟨areaIndex (1,5,7),true,(100353/250000)⟩, ⟨areaIndex (1,2,5),true,(192799/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 16,[8, 298, 17, 293, 280, 287, 228],⟨areaIndex (0,6,9),true,(72049/500000)⟩⟩, .regular ⟨.polynomial 49,[30, 285, 258, 16, 281, 25, 224],⟨areaIndex (0,2,7),true,(90583/500000)⟩⟩,
   .regular ⟨.polynomial 18,[245, 303, 286, 280, 39, 278, 229],⟨areaIndex (0,5,7),true,(54153/250000)⟩⟩, .regular ⟨.polynomial 54,[282, 22, 162, 14, 279, 267, 180],⟨areaIndex (1,4,7),true,(141009/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[303, 26, 21, 297, 41, 9, 240],⟨areaIndex (2,5,6),true,(99689/500000)⟩⟩, .regular ⟨.polynomial 51,[306, 248, 281, 42, 20, 11, 229],⟨areaIndex (0,3,7),true,(53007/250000)⟩⟩,
   .regular ⟨.polynomial 55,[304, 299, 11],⟨areaIndex (0,1,2),true,(139673/500000)⟩⟩, .regular ⟨.polynomial 26,[305, 6, 11],⟨areaIndex (0,1,9),true,(365051/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 292, 251],⟨areaIndex (0,5,9),true,(100653/250000)⟩⟩, .regular ⟨.polynomial 30,[36, 5, 272],⟨areaIndex (1,2,4),true,(398743/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 284, 5],⟨areaIndex (1,2,5),true,(96431/250000)⟩⟩, .regular ⟨.polynomial 32,[287, 12, 36],⟨areaIndex (1,3,9),true,(383573/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(383573/1000000)⟩, ⟨areaIndex (1,2,5),true,(96431/250000)⟩, ⟨areaIndex (1,2,4),true,(398743/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(100653/250000)⟩, ⟨areaIndex (0,1,9),true,(365051/1000000)⟩, ⟨areaIndex (0,1,2),true,(139673/500000)⟩,
   ⟨areaIndex (0,3,7),true,(53007/250000)⟩, ⟨areaIndex (2,5,6),true,(99689/500000)⟩, ⟨areaIndex (1,4,7),true,(141009/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(54153/250000)⟩, ⟨areaIndex (0,2,7),true,(90583/500000)⟩, ⟨areaIndex (0,6,9),true,(72049/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[251, 17, 305, 310, 9, 22, 31],⟨areaIndex (5,6,7),true,(43133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[252, 18, 306, 311, 297, 14, 271],⟨areaIndex (6,7,9),true,(53701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[182, 285, 35, 312, 7, 41],⟨areaIndex (1,2,6),true,(11669/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[250, 18, 9, 13, 304, 24, 269],⟨areaIndex (4,7,8),true,(152661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[248, 263, 301, 305, 9, 6, 5],⟨areaIndex (1,2,8),true,(158873/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[249, 264, 302, 306, 11, 176, 24],⟨areaIndex (3,7,8),true,(40679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[249, 261, 302, 15, 11, 7, 298],⟨areaIndex (1,2,7),true,(41191/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[250, 262, 303, 16, 11, 36],⟨areaIndex (1,7,9),true,(40157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[249, 283, 16, 1, 8, 285, 273],⟨areaIndex (3,7,9),true,(12997/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[248, 0, 1, 297, 317, 215, 34],⟨areaIndex (0,7,8),true,(168367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[188, 9, 293, 296, 39, 2],⟨areaIndex (1,6,9),true,(25591/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[189, 10, 294, 297, 303, 31, 281],⟨areaIndex (2,6,9),true,(128281/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(128281/1000000)⟩, ⟨areaIndex (1,6,9),true,(25591/200000)⟩, ⟨areaIndex (0,7,8),true,(168367/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12997/100000)⟩, ⟨areaIndex (1,7,9),true,(40157/250000)⟩, ⟨areaIndex (1,2,7),true,(41191/250000)⟩,
   ⟨areaIndex (3,7,8),true,(40679/250000)⟩, ⟨areaIndex (1,2,8),true,(158873/500000)⟩, ⟨areaIndex (4,7,8),true,(152661/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(11669/125000)⟩, ⟨areaIndex (6,7,9),true,(53701/500000)⟩, ⟨areaIndex (5,6,7),true,(43133/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[246, 6, 283, 27, 317, 24, 42],⟨areaIndex (0,6,7),true,(117857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[246, 272, 27, 34, 290, 278, 31],⟨areaIndex (3,8,9),true,(103693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[246, 10, 285, 289, 290, 28],⟨areaIndex (2,5,7),true,(18289/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[182, 271, 9, 278, 27, 314, 2],⟨areaIndex (0,6,8),true,(29207/250000)⟩⟩,
   .regular ⟨.polynomial 39,[299, 14],⟨areaIndex (1,5,9),true,(176813/250000)⟩⟩, .regular ⟨.polynomial 56,[327, 322, 14],⟨areaIndex (0,1,2),true,(34919/125000)⟩⟩,
   .regular ⟨.polynomial 40,[328, 5, 301],⟨areaIndex (0,1,7),true,(303857/1000000)⟩⟩, .regular ⟨.polynomial 41,[329, 30, 8],⟨areaIndex (0,1,9),true,(365053/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 316, 272],⟨areaIndex (0,8,9),true,(354367/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 309, 36],⟨areaIndex (1,2,3),true,(175429/500000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 308, 29],⟨areaIndex (1,2,5),true,(38573/100000)⟩⟩, .regular ⟨.polynomial 44,[309, 306, 22],⟨areaIndex (1,5,7),true,(80333/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(80333/200000)⟩, ⟨areaIndex (1,2,5),true,(38573/100000)⟩, ⟨areaIndex (1,2,3),true,(175429/500000)⟩,
   ⟨areaIndex (0,8,9),true,(354367/1000000)⟩, ⟨areaIndex (0,1,9),true,(365053/1000000)⟩, ⟨areaIndex (0,1,7),true,(303857/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(34919/125000)⟩, ⟨areaIndex (1,5,9),true,(176813/250000)⟩, ⟨areaIndex (0,6,8),true,(29207/250000)⟩,
   ⟨areaIndex (2,5,7),true,(18289/125000)⟩, ⟨areaIndex (3,8,9),true,(103693/500000)⟩, ⟨areaIndex (0,6,7),true,(117857/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[299, 295, 20],⟨areaIndex (2,4,8),true,(338661/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 295, 280],⟨areaIndex (2,5,9),true,(41539/125000)⟩⟩,
   .regular ⟨.polynomial 47,[289, 20, 282],⟨areaIndex (3,5,7),true,(87179/250000)⟩⟩, .regular ⟨.polynomial 48,[290, 13, 281],⟨areaIndex (3,5,9),true,(196693/500000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 311, 338, 21, 208],⟨areaIndex (1,2,6),true,(93359/1000000)⟩⟩, .regular ⟨.polynomial 4,[315, 21, 12, 312, 207],⟨areaIndex (1,6,9),true,(31989/250000)⟩⟩,
   .regular ⟨.polynomial 53,[311, 15, 310, 305, 263],⟨areaIndex (2,3,7),true,(18619/200000)⟩⟩, .regular ⟨.polynomial 9,[26, 285, 316, 300, 266],⟨areaIndex (2,5,8),true,(68327/500000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 287, 328, 15, 275],⟨areaIndex (1,7,9),true,(160629/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 332, 313, 343, 323, 338, 273],⟨areaIndex (0,3,6),true,(225021/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 344, 17, 339, 326, 333, 274],⟨areaIndex (0,6,9),true,(1441/10000)⟩⟩, .regular ⟨.polynomial 49,[30, 331, 304, 16, 327, 25, 270],⟨areaIndex (0,2,7),true,(181183/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(181183/1000000)⟩, ⟨areaIndex (0,6,9),true,(1441/10000)⟩, ⟨areaIndex (0,3,6),true,(225021/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(160629/1000000)⟩, ⟨areaIndex (2,5,8),true,(68327/500000)⟩, ⟨areaIndex (2,3,7),true,(18619/200000)⟩,
   ⟨areaIndex (1,6,9),true,(31989/250000)⟩, ⟨areaIndex (1,2,6),true,(93359/1000000)⟩, ⟨areaIndex (3,5,9),true,(196693/500000)⟩,
   ⟨areaIndex (3,5,7),true,(87179/250000)⟩, ⟨areaIndex (2,5,9),true,(41539/125000)⟩, ⟨areaIndex (2,4,8),true,(338661/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[291, 349, 332, 326, 39, 324, 275],⟨areaIndex (0,5,7),true,(216617/1000000)⟩⟩, .regular ⟨.polynomial 54,[328, 22, 208, 14, 325, 313, 226],⟨areaIndex (1,4,7),true,(70513/500000)⟩⟩,
   .regular ⟨.polynomial 23,[349, 26, 21, 343, 41, 9, 286],⟨areaIndex (2,5,6),true,(39879/200000)⟩⟩, .regular ⟨.polynomial 51,[352, 294, 327, 42, 20, 11, 275],⟨areaIndex (0,3,7),true,(212753/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[350, 345, 11],⟨areaIndex (0,1,2),true,(279359/1000000)⟩⟩, .regular ⟨.polynomial 26,[351, 6, 11],⟨areaIndex (0,1,9),true,(5704/15625)⟩⟩,
   .regular ⟨.polynomial 28,[5, 338, 297],⟨areaIndex (0,5,9),true,(402617/1000000)⟩⟩, .regular ⟨.polynomial 30,[36, 5, 318],⟨areaIndex (1,2,4),true,(39879/100000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 330, 5],⟨areaIndex (1,2,5),true,(192877/500000)⟩⟩, .regular ⟨.polynomial 32,[333, 12, 36],⟨areaIndex (1,3,9),true,(383599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[297, 17, 351, 356, 9, 22, 31],⟨areaIndex (5,6,7),true,(215727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[298, 18, 352, 357, 343, 14, 317],⟨areaIndex (6,7,9),true,(107403/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(107403/1000000)⟩, ⟨areaIndex (5,6,7),true,(215727/1000000)⟩, ⟨areaIndex (1,3,9),true,(383599/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(192877/500000)⟩, ⟨areaIndex (1,2,4),true,(39879/100000)⟩, ⟨areaIndex (0,5,9),true,(402617/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(5704/15625)⟩, ⟨areaIndex (0,1,2),true,(279359/1000000)⟩, ⟨areaIndex (0,3,7),true,(212753/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(39879/200000)⟩, ⟨areaIndex (1,4,7),true,(70513/500000)⟩, ⟨areaIndex (0,5,7),true,(216617/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[228, 331, 35, 358, 7, 41],⟨areaIndex (1,2,6),true,(93361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[296, 18, 9, 13, 350, 24, 315],⟨areaIndex (4,7,8),true,(153069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[294, 309, 347, 351, 9, 6, 5],⟨areaIndex (1,2,8),true,(39721/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[295, 310, 348, 352, 11, 222, 24],⟨areaIndex (3,7,8),true,(5091/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[295, 307, 348, 15, 11, 7, 344],⟨areaIndex (1,2,7),true,(16477/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[296, 308, 349, 16, 11, 36],⟨areaIndex (1,7,9),true,(16063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[295, 329, 16, 1, 8, 331, 319],⟨areaIndex (3,7,9),true,(64987/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[294, 0, 1, 343, 363, 261, 34],⟨areaIndex (0,7,8),true,(16837/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[234, 9, 339, 342, 348, 30, 326],⟨areaIndex (2,6,9),true,(128283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[291, 5, 328, 26, 362, 23, 41],⟨areaIndex (0,6,7),true,(58929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[291, 317, 26, 33, 335, 323, 30],⟨areaIndex (3,8,9),true,(26063/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[291, 9, 330, 334, 335, 27],⟨areaIndex (2,5,7),true,(73157/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(73157/500000)⟩, ⟨areaIndex (3,8,9),true,(26063/125000)⟩, ⟨areaIndex (0,6,7),true,(58929/500000)⟩,
   ⟨areaIndex (2,6,9),true,(128283/1000000)⟩, ⟨areaIndex (0,7,8),true,(16837/100000)⟩, ⟨areaIndex (3,7,9),true,(64987/500000)⟩,
   ⟨areaIndex (1,7,9),true,(16063/100000)⟩, ⟨areaIndex (1,2,7),true,(16477/100000)⟩, ⟨areaIndex (3,7,8),true,(5091/31250)⟩,
   ⟨areaIndex (1,2,8),true,(39721/125000)⟩, ⟨areaIndex (4,7,8),true,(153069/1000000)⟩, ⟨areaIndex (1,2,6),true,(93361/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[343, 12],⟨areaIndex (1,5,9),true,(707253/1000000)⟩⟩, .regular ⟨.polynomial 56,[371, 366, 12],⟨areaIndex (0,1,2),true,(279361/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[372, 4, 345],⟨areaIndex (0,1,7),true,(151929/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 351, 32],⟨areaIndex (1,2,3),true,(70173/200000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 350, 25],⟨areaIndex (1,2,5),true,(96439/250000)⟩⟩, .regular ⟨.polynomial 58,[353, 11, 10],⟨areaIndex (1,3,9),true,(95901/250000)⟩⟩,
   .regular ⟨.polynomial 45,[341, 337, 16],⟨areaIndex (2,4,8),true,(339069/1000000)⟩⟩, .regular ⟨.polynomial 47,[330, 15, 323],⟨areaIndex (3,5,7),true,(21807/62500)⟩⟩,
   .regular ⟨.polynomial 48,[331, 9, 322],⟨areaIndex (3,5,9),true,(49313/125000)⟩⟩, .regular ⟨.polynomial 59,[330, 14, 21],⟨areaIndex (3,6,9),true,(330377/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 353, 380, 17, 250],⟨areaIndex (1,2,6),true,(93363/1000000)⟩⟩, .regular ⟨.polynomial 9,[20, 325, 356, 340, 306],⟨areaIndex (2,5,8),true,(136657/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(136657/1000000)⟩, ⟨areaIndex (1,2,6),true,(93363/1000000)⟩, ⟨areaIndex (3,6,9),true,(330377/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(49313/125000)⟩, ⟨areaIndex (3,5,7),true,(21807/62500)⟩, ⟨areaIndex (2,4,8),true,(339069/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(95901/250000)⟩, ⟨areaIndex (1,2,5),true,(96439/250000)⟩, ⟨areaIndex (1,2,3),true,(70173/200000)⟩,
   ⟨areaIndex (0,1,7),true,(151929/500000)⟩, ⟨areaIndex (0,1,2),true,(279361/1000000)⟩, ⟨areaIndex (1,5,9),true,(707253/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[8, 371, 352, 382, 362, 377, 312],⟨areaIndex (0,3,6),true,(112511/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 369, 342, 10, 365, 17, 308],⟨areaIndex (0,2,7),true,(181187/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[329, 387, 370, 364, 31, 362, 313],⟨areaIndex (0,5,7),true,(108309/500000)⟩⟩, .regular ⟨.polynomial 54,[366, 15, 246, 10, 363, 351, 264],⟨areaIndex (1,4,7),true,(141029/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[387, 19, 15, 381, 33, 5, 324],⟨areaIndex (2,5,6),true,(199399/1000000)⟩⟩, .regular ⟨.polynomial 51,[390, 332, 365, 34, 14, 8, 313],⟨areaIndex (0,3,7),true,(213123/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[388, 383, 7],⟨areaIndex (0,1,2),true,(279363/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 375, 334],⟨areaIndex (0,5,9),true,(201309/500000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 4, 355],⟨areaIndex (1,2,4),true,(398799/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 367, 4],⟨areaIndex (1,2,5),true,(192881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[329, 51, 4, 8, 383, 15, 348],⟨areaIndex (4,7,8),true,(153273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[327, 342, 380, 384, 4, 2, 1],⟨areaIndex (1,2,8),true,(317773/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(317773/1000000)⟩, ⟨areaIndex (4,7,8),true,(153273/1000000)⟩, ⟨areaIndex (1,2,5),true,(192881/500000)⟩,
   ⟨areaIndex (1,2,4),true,(398799/1000000)⟩, ⟨areaIndex (0,5,9),true,(201309/500000)⟩, ⟨areaIndex (0,1,2),true,(279363/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(213123/1000000)⟩, ⟨areaIndex (2,5,6),true,(199399/1000000)⟩, ⟨areaIndex (1,4,7),true,(141029/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(108309/500000)⟩, ⟨areaIndex (0,2,7),true,(181187/1000000)⟩, ⟨areaIndex (0,3,6),true,(112511/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[328, 343, 381, 385, 6, 255, 16],⟨areaIndex (3,7,8),true,(2547/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[319, 0, 356, 54, 390, 12, 69],⟨areaIndex (0,6,7),true,(117859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[319, 345, 14, 19, 363, 351, 17],⟨areaIndex (3,8,9),true,(104537/500000)⟩⟩, .regular ⟨.polynomial 40,[397, 1, 370],⟨areaIndex (0,1,7),true,(303859/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[363, 359, 5],⟨areaIndex (2,4,8),true,(339273/1000000)⟩⟩, .regular ⟨.polynomial 48,[352, 2, 343],⟨areaIndex (3,5,9),true,(197537/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 386, 359, 2, 382, 34, 325],⟨areaIndex (0,2,7),true,(45297/250000)⟩⟩, .regular ⟨.polynomial 51,[404, 346, 379, 11, 3, 1, 327],⟨areaIndex (0,3,7),true,(3333/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[339, 61, 0, 1, 393, 3, 358],⟨areaIndex (4,7,8),true,(153377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[326, 352, 21, 4, 370, 358, 3],⟨areaIndex (3,8,9),true,(209363/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[369, 365, 1],⟨areaIndex (2,4,8),true,(339377/1000000)⟩⟩, .regular ⟨.polynomial 48,[358, 1, 349],⟨areaIndex (3,5,9),true,(395363/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(395363/1000000)⟩, ⟨areaIndex (2,4,8),true,(339377/1000000)⟩, ⟨areaIndex (3,8,9),true,(209363/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(153377/1000000)⟩, ⟨areaIndex (0,3,7),true,(3333/15625)⟩, ⟨areaIndex (0,2,7),true,(45297/250000)⟩,
   ⟨areaIndex (3,5,9),true,(197537/500000)⟩, ⟨areaIndex (2,4,8),true,(339273/1000000)⟩, ⟨areaIndex (0,1,7),true,(303859/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(104537/500000)⟩, ⟨areaIndex (0,6,7),true,(117859/1000000)⟩, ⟨areaIndex (3,7,8),true,(2547/15625)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[409, 351, 384, 16, 8, 0, 332],⟨areaIndex (0,3,7),true,(213407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[344, 66, 0, 6, 398, 2, 363],⟨areaIndex (4,7,8),true,(153429/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[373, 369, 0],⟨areaIndex (2,4,8),true,(339429/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(339429/1000000)⟩, ⟨areaIndex (4,7,8),true,(153429/1000000)⟩, ⟨areaIndex (0,3,7),true,(213407/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(279363/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(303859/1000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(201309/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93363/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(95901/250000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(339429/1000000)⟩, ⟨areaIndex (2,5,6),true,(199399/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),false,(612273/1000000)⟩, ⟨areaIndex (3,6,9),true,(330377/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(107403/1000000)⟩]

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
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmStage0
