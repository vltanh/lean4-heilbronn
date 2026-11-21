module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(149427/250000)), ((74899/500000),(201211/500000)), ((320889/500000),(440367/500000)), ((51/80),(907/1000)), ((320889/500000),(440367/500000)), ((781459/1000000),(1)), ((85907/500000),(74071/125000)), ((63617/500000),(236931/500000)), ((543497/1000000),(393867/500000)), ((248293/1000000),(17849/31250)), ((70551/200000),(273063/500000)), ((733419/1000000),(437097/500000)), ((805793/1000000),(1)), ((127233/1000000),(29327/62500))]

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
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,9) true, Bracket.fact (0,6,7) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(117393475227/500000000000)⟩, ⟨areaIndex (2,8,9),false,(112193590851/250000000000)⟩, ⟨areaIndex (2,5,9),false,(20605149203/31250000000)⟩,
   ⟨areaIndex (2,4,8),false,(527979/1000000)⟩, ⟨areaIndex (2,4,5),false,(440367/500000)⟩, ⟨areaIndex (2,3,5),false,(470157323/500000000)⟩,
   ⟨areaIndex (1,8,9),false,(717418659207/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(28765375473/31250000000)⟩, ⟨areaIndex (1,5,7),false,(11304622251/15625000000)⟩,
   ⟨areaIndex (1,4,9),false,(39380295433/50000000000)⟩, ⟨areaIndex (1,4,5),false,(440367/500000)⟩, ⟨areaIndex (1,3,9),false,(331479731467/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(91367/125000)⟩, ⟨areaIndex (1,2,3),false,(82869869/125000000)⟩, ⟨areaIndex (0,5,9),false,(620833/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(210679959889/250000000000)⟩, ⟨areaIndex (0,4,5),false,(273394365711/500000000000)⟩, ⟨areaIndex (0,3,5),false,(620833/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(108763997541/125000000000)⟩, ⟨areaIndex (0,1,9),false,(72307819019/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(10644850797/31250000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(59633/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(122738470409/500000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(132042402319/500000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(361763365651/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(20468627/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(43887059541/250000000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(99868117247/1000000000000)⟩,
   ⟨areaIndex (0,4,9),true,(101654286971/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(148970409849/500000000000)⟩,
   ⟨areaIndex (0,2,4),true,(320889/500000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(186819296181/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(16817029033/50000000000)⟩, ⟨areaIndex (0,1,3),true,(208932383367/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (112193590851/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (20605149203/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (470157323/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (28765375473/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (39380295433/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (210679959889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (108763997541/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (72307819019/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (10644850797/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (132042402319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (361763365651/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (43887059541/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (99868117247/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (101654286971/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (148970409849/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (320889/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (16817029033/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 4 3 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 7 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 5 6 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 5 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 7 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 1 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 0 1 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 9 2 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 6 7 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,6,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,7,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,5,6,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (5,6,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,9) 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,4,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 7 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 3 5 0 4 8 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 5 9 0 1 3 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (4,5,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (4,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 6 0 5 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 5 1 3 4 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,5,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,3,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,4,6,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[65, 61, 23],⟨areaIndex (0,5,9),true,(71467/250000)⟩⟩, .regular ⟨.polynomial 0,[15, 62, 24],⟨areaIndex (0,5,7),false,(434833/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[51, 47, 49, 48, 10],⟨areaIndex (1,6,9),true,(50581/500000)⟩⟩, .regular ⟨.polynomial 2,[72, 40, 71, 43, 6],⟨areaIndex (0,2,7),true,(6621/40000)⟩⟩,
   .regular ⟨.polynomial 3,[73, 37, 71, 48, 7],⟨areaIndex (0,3,4),true,(33513/250000)⟩⟩, .regular ⟨.polynomial 4,[61, 27, 53, 40, 11],⟨areaIndex (2,5,8),true,(118221/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[76, 29, 67, 53, 20],⟨areaIndex (1,7,9),true,(72877/500000)⟩⟩, .regular ⟨.polynomial 6,[73, 30, 68, 33, 21],⟨areaIndex (4,7,9),true,(111937/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 74, 30, 3, 38, 75, 24],⟨areaIndex (3,8,9),true,(34853/250000)⟩⟩, .regular ⟨.polynomial 8,[32, 85, 70, 62, 8, 60, 20],⟨areaIndex (0,5,7),true,(25027/125000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 86, 70, 61, 71, 60, 21],⟨areaIndex (0,7,8),true,(67401/500000)⟩⟩, .regular ⟨.polynomial 10,[32, 64, 34, 63, 36, 62, 22],⟨areaIndex (5,6,7),true,(1921/12500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(1921/12500)⟩, ⟨areaIndex (0,7,8),true,(67401/500000)⟩, ⟨areaIndex (0,5,7),true,(25027/125000)⟩,
   ⟨areaIndex (3,8,9),true,(34853/250000)⟩, ⟨areaIndex (4,7,9),true,(111937/1000000)⟩, ⟨areaIndex (1,7,9),true,(72877/500000)⟩,
   ⟨areaIndex (2,5,8),true,(118221/1000000)⟩, ⟨areaIndex (0,3,4),true,(33513/250000)⟩, ⟨areaIndex (0,2,7),true,(6621/40000)⟩,
   ⟨areaIndex (1,6,9),true,(50581/500000)⟩, ⟨areaIndex (0,5,7),false,(434833/1000000)⟩, ⟨areaIndex (0,5,9),true,(71467/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[7, 60, 45, 86, 79, 65, 22],⟨areaIndex (0,3,8),true,(61791/500000)⟩⟩, .regular ⟨.polynomial 12,[57, 85, 8, 70, 82, 64, 31],⟨areaIndex (1,4,7),true,(24233/200000)⟩⟩,
   .regular ⟨.polynomial 13,[90, 54, 65, 83, 86, 58, 26],⟨areaIndex (0,3,7),true,(90173/500000)⟩⟩, .regular ⟨.polynomial 14,[90, 46, 82, 68, 86, 49, 32],⟨areaIndex (1,4,8),true,(2918/15625)⟩⟩,
   .regular ⟨.polynomial 15,[56, 38, 53, 42, 55, 39, 18],⟨areaIndex (4,7,8),true,(100513/1000000)⟩⟩, .regular ⟨.polynomial 16,[61, 5, 51, 55, 58, 46, 22],⟨areaIndex (4,6,7),true,(6083/62500)⟩⟩,
   .regular ⟨.polynomial 17,[91, 80, 15],⟨areaIndex (0,1,9),true,(143581/500000)⟩⟩, .regular ⟨.polynomial 18,[4, 80, 47],⟨areaIndex (0,3,9),true,(183173/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 81, 43],⟨areaIndex (0,5,9),true,(48277/125000)⟩⟩, .regular ⟨.polynomial 20,[10, 82, 41],⟨areaIndex (0,8,9),true,(160401/500000)⟩⟩,
   .regular ⟨.polynomial 21,[79, 8, 62],⟨areaIndex (1,2,4),true,(61433/200000)⟩⟩, .regular ⟨.polynomial 22,[74, 16, 51],⟨areaIndex (1,3,9),true,(165877/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(165877/500000)⟩, ⟨areaIndex (1,2,4),true,(61433/200000)⟩, ⟨areaIndex (0,8,9),true,(160401/500000)⟩,
   ⟨areaIndex (0,5,9),true,(48277/125000)⟩, ⟨areaIndex (0,3,9),true,(183173/500000)⟩, ⟨areaIndex (0,1,9),true,(143581/500000)⟩,
   ⟨areaIndex (4,6,7),true,(6083/62500)⟩, ⟨areaIndex (4,7,8),true,(100513/1000000)⟩, ⟨areaIndex (1,4,8),true,(2918/15625)⟩,
   ⟨areaIndex (0,3,7),true,(90173/500000)⟩, ⟨areaIndex (1,4,7),true,(24233/200000)⟩, ⟨areaIndex (0,3,8),true,(61791/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[73, 70, 12],⟨areaIndex (1,5,7),true,(2123/6250)⟩⟩, .regular ⟨.polynomial 24,[65, 62, 8],⟨areaIndex (2,4,8),true,(286513/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[57, 17, 48],⟨areaIndex (3,5,9),true,(81353/250000)⟩⟩, .regular ⟨.polynomial 26,[15, 50, 48],⟨areaIndex (5,6,9),true,(2123/6250)⟩⟩,
   .regular ⟨.polynomial 27,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,4,9, false⟩,[48, 26, 91, 102, 44, 38],⟨areaIndex (4,6,9),false,(5587/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[46, 57, 94, 97, 102, 16, 5],⟨areaIndex (1,7,8),true,(23147/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[47, 58, 95, 98, 11, 63, 4],⟨areaIndex (3,8,9),true,(179021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[46, 55, 93, 22, 109, 91, 87],⟨areaIndex (1,2,7),true,(60431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[47, 56, 94, 23, 107, 40],⟨areaIndex (1,5,7),false,(9856/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[48, 57, 95, 24, 15, 81],⟨areaIndex (1,7,9),true,(4593/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[48, 78, 86, 2, 110, 104, 30],⟨areaIndex (0,4,7),true,(58413/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(58413/250000)⟩, ⟨areaIndex (1,7,9),true,(4593/31250)⟩, ⟨areaIndex (1,5,7),false,(9856/15625)⟩,
   ⟨areaIndex (1,2,7),true,(60431/500000)⟩, ⟨areaIndex (3,8,9),true,(179021/1000000)⟩, ⟨areaIndex (1,7,8),true,(23147/125000)⟩,
   ⟨areaIndex (4,6,9),false,(5587/8000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (5,6,9),true,(2123/6250)⟩,
   ⟨areaIndex (3,5,9),true,(81353/250000)⟩, ⟨areaIndex (2,4,8),true,(286513/1000000)⟩, ⟨areaIndex (1,5,7),true,(2123/6250)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[49, 79, 87, 3, 20, 10, 69],⟨areaIndex (4,7,8),true,(133297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[49, 77, 23, 4, 13, 79, 69],⟨areaIndex (3,7,9),true,(123377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[49, 0, 3, 89, 109, 25, 16],⟨areaIndex (0,7,8),true,(20377/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[5, 27, 85, 88, 86, 4],⟨areaIndex (1,6,9),true,(123989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[46, 60, 5, 9, 94, 73, 72],⟨areaIndex (3,4,7),true,(102171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[44, 4, 78, 81, 82, 35],⟨areaIndex (2,5,7),true,(143067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[45, 5, 79, 82, 46, 42],⟨areaIndex (4,5,7),false,(30591/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[44, 63, 79, 80, 102, 91, 90],⟨areaIndex (1,5,7),true,(345371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 68, 7, 71, 85, 2],⟨areaIndex (2,5,8),true,(63619/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[15, 66, 37, 27, 22, 103, 100],⟨areaIndex (1,2,7),true,(121519/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[119, 108, 6],⟨areaIndex (0,1,9),true,(309989/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 108, 39],⟨areaIndex (0,4,9),true,(438589/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(438589/1000000)⟩, ⟨areaIndex (0,1,9),true,(309989/1000000)⟩, ⟨areaIndex (1,2,7),true,(121519/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63619/500000)⟩, ⟨areaIndex (1,5,7),true,(345371/1000000)⟩, ⟨areaIndex (4,5,7),false,(30591/50000)⟩,
   ⟨areaIndex (2,5,7),true,(143067/1000000)⟩, ⟨areaIndex (3,4,7),true,(102171/1000000)⟩, ⟨areaIndex (1,6,9),true,(123989/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(20377/125000)⟩, ⟨areaIndex (3,7,9),true,(123377/1000000)⟩, ⟨areaIndex (4,7,8),true,(133297/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[9, 109, 68],⟨areaIndex (0,8,9),true,(43627/125000)⟩⟩, .regular ⟨.polynomial 31,[3, 100, 92],⟨areaIndex (1,2,3),true,(307519/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[90, 87, 13],⟨areaIndex (2,4,8),true,(319297/1000000)⟩⟩, .regular ⟨.polynomial 33,[82, 19, 73],⟨areaIndex (3,5,9),true,(365021/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[79, 15, 76],⟨areaIndex (4,5,7),true,(319297/1000000)⟩⟩, .regular ⟨.polynomial 35,[94, 90, 93, 8, 56],⟨areaIndex (2,5,7),true,(28931/200000)⟩⟩,
   .regular ⟨.polynomial 36,[95, 78, 0, 81, 11],⟨areaIndex (2,5,8),true,(3187/25000)⟩⟩, .regular ⟨.polynomial 37,[19, 78, 116, 2, 53],⟨areaIndex (4,7,9),true,(59131/500000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 79, 117, 103, 70],⟨areaIndex (1,7,9),true,(37599/250000)⟩⟩, .regular ⟨.polynomial 8,[80, 133, 118, 110, 36, 108, 68],⟨areaIndex (0,5,7),true,(53573/250000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 111, 81, 110, 30, 109, 69],⟨areaIndex (5,6,7),true,(10137/62500)⟩⟩, .regular ⟨.polynomial 38,[103, 15, 93, 13, 100, 110, 30],⟨areaIndex (1,4,7),true,(64517/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(64517/500000)⟩, ⟨areaIndex (5,6,7),true,(10137/62500)⟩, ⟨areaIndex (0,5,7),true,(53573/250000)⟩,
   ⟨areaIndex (1,7,9),true,(37599/250000)⟩, ⟨areaIndex (4,7,9),true,(59131/500000)⟩, ⟨areaIndex (2,5,8),true,(3187/25000)⟩,
   ⟨areaIndex (2,5,7),true,(28931/200000)⟩, ⟨areaIndex (4,5,7),true,(319297/1000000)⟩, ⟨areaIndex (3,5,9),true,(365021/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(319297/1000000)⟩, ⟨areaIndex (1,2,3),true,(307519/1000000)⟩, ⟨areaIndex (0,8,9),true,(43627/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[127, 8, 11, 94, 12, 91, 77],⟨areaIndex (4,8,9),true,(172661/1000000)⟩⟩, .regular ⟨.polynomial 40,[137, 84, 112, 40, 133, 9, 68],⟨areaIndex (0,3,7),true,(47969/250000)⟩⟩,
   .regular ⟨.polynomial 16,[106, 3, 96, 100, 103, 91, 33],⟨areaIndex (4,6,7),true,(102023/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 124, 25],⟨areaIndex (0,3,9),true,(408253/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[28, 125, 8],⟨areaIndex (0,4,9),true,(222457/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 126, 88],⟨areaIndex (0,5,9),true,(100073/250000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 6, 106],⟨areaIndex (1,2,4),true,(343553/1000000)⟩⟩, .regular ⟨.polynomial 22,[118, 10, 29],⟨areaIndex (1,3,9),true,(366773/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[95, 7, 90],⟨areaIndex (4,5,9),true,(358661/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 92, 90],⟨areaIndex (5,6,9),true,(10881/31250)⟩⟩,
   .support 43 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [19, 71] ⟨areaIndex (4,8,9),true,(89613/500000)⟩, .regular ⟨.polynomial 44,[21],⟨areaIndex (1,2,5),true,(307519/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(307519/1000000)⟩, ⟨areaIndex (4,8,9),true,(89613/500000)⟩, ⟨areaIndex (5,6,9),true,(10881/31250)⟩,
   ⟨areaIndex (4,5,9),true,(358661/1000000)⟩, ⟨areaIndex (1,3,9),true,(366773/1000000)⟩, ⟨areaIndex (1,2,4),true,(343553/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(100073/250000)⟩, ⟨areaIndex (0,4,9),true,(222457/500000)⟩, ⟨areaIndex (0,3,9),true,(408253/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(102023/1000000)⟩, ⟨areaIndex (0,3,7),true,(47969/250000)⟩, ⟨areaIndex (4,8,9),true,(172661/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[90, 115, 10, 68, 139, 21, 105],⟨areaIndex (4,7,8),true,(71451/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[89, 100, 137, 140, 9, 105, 21],⟨areaIndex (3,8,9),true,(38577/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[88, 97, 135, 16, 151, 2, 129],⟨areaIndex (1,2,7),true,(62567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[89, 98, 136, 17, 10, 6],⟨areaIndex (4,7,9),true,(60187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[88, 116, 16, 1, 8, 118, 108],⟨areaIndex (3,7,9),true,(127833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[43, 18, 123, 126, 124, 20],⟨areaIndex (1,6,9),true,(62247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[81, 5, 115, 118, 119, 23],⟨areaIndex (2,5,7),true,(72349/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[36, 103, 6, 106, 120, 0],⟨areaIndex (2,5,8),true,(63743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[50, 101, 4, 17, 13, 138, 135],⟨areaIndex (1,2,7),true,(25273/200000)⟩⟩, .regular ⟨.polynomial 28,[154, 143, 3],⟨areaIndex (0,1,9),true,(155247/500000)⟩⟩,
   .regular ⟨.polynomial 29,[46, 143, 6],⟨areaIndex (0,4,9),true,(223513/500000)⟩⟩, .regular ⟨.polynomial 31,[2, 134, 126],⟨areaIndex (1,2,3),true,(62473/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(62473/200000)⟩, ⟨areaIndex (0,4,9),true,(223513/500000)⟩, ⟨areaIndex (0,1,9),true,(155247/500000)⟩,
   ⟨areaIndex (1,2,7),true,(25273/200000)⟩, ⟨areaIndex (2,5,8),true,(63743/500000)⟩, ⟨areaIndex (2,5,7),true,(72349/500000)⟩,
   ⟨areaIndex (1,6,9),true,(62247/500000)⟩, ⟨areaIndex (3,7,9),true,(127833/1000000)⟩, ⟨areaIndex (4,7,9),true,(60187/500000)⟩,
   ⟨areaIndex (1,2,7),true,(62567/500000)⟩, ⟨areaIndex (3,8,9),true,(38577/200000)⟩, ⟨areaIndex (4,7,8),true,(71451/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 32,[124, 121, 11],⟨areaIndex (2,4,8),true,(164451/500000)⟩⟩, .regular ⟨.polynomial 45,[6, 121, 108],⟨areaIndex (2,5,9),true,(165349/500000)⟩⟩,
   .regular ⟨.polynomial 33,[117, 12, 108],⟨areaIndex (3,5,9),true,(75777/200000)⟩⟩, .regular ⟨.polynomial 46,[114, 16, 109],⟨areaIndex (4,5,9),true,(182613/500000)⟩⟩,
   .regular ⟨.polynomial 35,[129, 125, 128, 8, 91],⟨areaIndex (2,5,7),true,(144699/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 112, 150, 136, 103],⟨areaIndex (1,7,9),true,(150471/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 113, 151, 2, 104],⟨areaIndex (4,7,9),true,(60837/500000)⟩⟩, .regular ⟨.polynomial 8,[114, 167, 152, 144, 25, 142, 102],⟨areaIndex (0,5,7),true,(216267/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[113, 145, 115, 144, 22, 143, 103],⟨areaIndex (5,6,7),true,(81693/500000)⟩⟩, .regular ⟨.polynomial 47,[116, 166, 154, 142, 27, 139, 91],⟨areaIndex (1,6,9),true,(125393/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[148, 5, 53, 22, 145, 135, 65],⟨areaIndex (1,4,7),true,(32981/250000)⟩⟩, .regular ⟨.polynomial 49,[8, 10, 9, 128, 137, 122, 66],⟨areaIndex (4,8,9),true,(180837/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(180837/1000000)⟩, ⟨areaIndex (1,4,7),true,(32981/250000)⟩, ⟨areaIndex (1,6,9),true,(125393/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(81693/500000)⟩, ⟨areaIndex (0,5,7),true,(216267/1000000)⟩, ⟨areaIndex (4,7,9),true,(60837/500000)⟩,
   ⟨areaIndex (1,7,9),true,(150471/1000000)⟩, ⟨areaIndex (2,5,7),true,(144699/1000000)⟩, ⟨areaIndex (4,5,9),true,(182613/500000)⟩,
   ⟨areaIndex (3,5,9),true,(75777/200000)⟩, ⟨areaIndex (2,5,9),true,(165349/500000)⟩, ⟨areaIndex (2,4,8),true,(164451/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[172, 119, 147, 30, 168, 9, 103],⟨areaIndex (0,3,7),true,(79/400)⟩⟩, .regular ⟨.polynomial 16,[141, 4, 131, 135, 138, 126, 68],⟨areaIndex (4,6,7),true,(5109/50000)⟩⟩,
   .regular ⟨.polynomial 17,[171, 160, 4],⟨areaIndex (0,1,9),true,(311393/1000000)⟩⟩, .regular ⟨.polynomial 41,[63, 160, 8],⟨areaIndex (0,4,9),true,(224163/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 161, 123],⟨areaIndex (0,5,9),true,(402267/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 6, 141],⟨areaIndex (1,2,4),true,(351289/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[153, 12, 25],⟨areaIndex (1,3,9),true,(46413/125000)⟩⟩, .regular ⟨.polynomial 50,[14, 139, 126],⟨areaIndex (2,5,9),true,(330699/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[131, 8, 126],⟨areaIndex (4,5,9),true,(366837/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 128, 126],⟨areaIndex (5,6,9),true,(174693/500000)⟩⟩,
   .support 43 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [21, 107] ⟨areaIndex (4,8,9),true,(184617/1000000)⟩, .regular ⟨.polynomial 44,[23],⟨areaIndex (1,2,5),true,(62473/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(62473/200000)⟩, ⟨areaIndex (4,8,9),true,(184617/1000000)⟩, ⟨areaIndex (5,6,9),true,(174693/500000)⟩,
   ⟨areaIndex (4,5,9),true,(366837/1000000)⟩, ⟨areaIndex (2,5,9),true,(330699/1000000)⟩, ⟨areaIndex (1,3,9),true,(46413/125000)⟩,
   ⟨areaIndex (1,2,4),true,(351289/1000000)⟩, ⟨areaIndex (0,5,9),true,(402267/1000000)⟩, ⟨areaIndex (0,4,9),true,(224163/500000)⟩,
   ⟨areaIndex (0,1,9),true,(311393/1000000)⟩, ⟨areaIndex (4,6,7),true,(5109/50000)⟩, ⟨areaIndex (0,3,7),true,(79/400)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[126, 151, 11, 104, 175, 23, 141],⟨areaIndex (4,7,8),true,(29309/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[123, 132, 170, 17, 10, 156],⟨areaIndex (1,7,9),true,(75303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[124, 133, 171, 18, 10, 5],⟨areaIndex (4,7,9),true,(12211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[123, 151, 16, 30, 8, 153, 143],⟨areaIndex (3,7,9),true,(128409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[116, 139, 32, 27, 154, 144, 25],⟨areaIndex (3,8,9),true,(199761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[83, 134, 2, 15, 11, 171, 168],⟨areaIndex (1,2,7),true,(25479/200000)⟩⟩,
   .regular ⟨.polynomial 29,[78, 175, 3],⟨areaIndex (0,4,9),true,(224381/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 166, 158],⟨areaIndex (1,2,3),true,(62679/200000)⟩⟩,
   .regular ⟨.polynomial 51,[167, 6, 4],⟨areaIndex (1,3,9),true,(74403/200000)⟩⟩, .regular ⟨.polynomial 32,[157, 154, 8],⟨areaIndex (2,4,8),true,(66509/200000)⟩⟩,
   .regular ⟨.polynomial 33,[149, 5, 140],⟨areaIndex (3,5,9),true,(385761/1000000)⟩⟩, .regular ⟨.polynomial 46,[146, 12, 141],⟨areaIndex (4,5,9),true,(370617/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(370617/1000000)⟩, ⟨areaIndex (3,5,9),true,(385761/1000000)⟩, ⟨areaIndex (2,4,8),true,(66509/200000)⟩,
   ⟨areaIndex (1,3,9),true,(74403/200000)⟩, ⟨areaIndex (1,2,3),true,(62679/200000)⟩, ⟨areaIndex (0,4,9),true,(224381/500000)⟩,
   ⟨areaIndex (1,2,7),true,(25479/200000)⟩, ⟨areaIndex (3,8,9),true,(199761/1000000)⟩, ⟨areaIndex (3,7,9),true,(128409/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12211/100000)⟩, ⟨areaIndex (1,7,9),true,(75303/500000)⟩, ⟨areaIndex (4,7,8),true,(29309/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[5, 143, 181, 0, 134],⟨areaIndex (4,7,9),true,(122741/1000000)⟩⟩, .regular ⟨.polynomial 8,[144, 197, 182, 174, 20, 172, 132],⟨areaIndex (0,5,7),true,(6767/31250)⟩⟩,
   .regular ⟨.polynomial 10,[143, 175, 145, 174, 16, 173, 133],⟨areaIndex (5,6,7),true,(81777/500000)⟩⟩, .regular ⟨.polynomial 47,[146, 196, 184, 172, 22, 169, 121],⟨areaIndex (1,6,9),true,(25163/200000)⟩⟩,
   .regular ⟨.polynomial 48,[178, 35, 83, 16, 175, 165, 95],⟨areaIndex (1,4,7),true,(13247/100000)⟩⟩, .regular ⟨.polynomial 49,[6, 7, 21, 158, 167, 152, 96],⟨areaIndex (4,8,9),true,(2311/12500)⟩⟩,
   .regular ⟨.polynomial 40,[202, 149, 177, 25, 198, 7, 133],⟨areaIndex (0,3,7),true,(199783/1000000)⟩⟩, .regular ⟨.polynomial 16,[171, 4, 161, 165, 168, 156, 98],⟨areaIndex (4,6,7),true,(51101/500000)⟩⟩,
   .regular ⟨.polynomial 17,[201, 190, 4],⟨areaIndex (0,1,9),true,(62363/200000)⟩⟩, .regular ⟨.polynomial 41,[93, 190, 8],⟨areaIndex (0,4,9),true,(449393/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 191, 153],⟨areaIndex (0,5,9),true,(25159/62500)⟩⟩, .regular ⟨.polynomial 21,[17, 6, 171],⟨areaIndex (1,2,4),true,(70573/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(70573/200000)⟩, ⟨areaIndex (0,5,9),true,(25159/62500)⟩, ⟨areaIndex (0,4,9),true,(449393/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(62363/200000)⟩, ⟨areaIndex (4,6,7),true,(51101/500000)⟩, ⟨areaIndex (0,3,7),true,(199783/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(2311/12500)⟩, ⟨areaIndex (1,4,7),true,(13247/100000)⟩, ⟨areaIndex (1,6,9),true,(25163/200000)⟩,
   ⟨areaIndex (5,6,7),true,(81777/500000)⟩, ⟨areaIndex (0,5,7),true,(6767/31250)⟩, ⟨areaIndex (4,7,9),true,(122741/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[159, 6, 154],⟨areaIndex (4,5,9),true,(1159/3125)⟩⟩, .regular ⟨.polynomial 26,[10, 156, 154],⟨areaIndex (5,6,9),true,(174777/500000)⟩⟩,
   .support 43 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [16, 135] ⟨areaIndex (4,8,9),true,(93331/500000)⟩, .regular ⟨.polynomial 44,[19],⟨areaIndex (1,2,5),true,(62679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[154, 179, 9, 132, 203, 18, 169],⟨areaIndex (4,7,8),true,(37/250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[151, 160, 198, 15, 8, 184],⟨areaIndex (1,7,9),true,(150669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[152, 161, 199, 16, 8, 5],⟨areaIndex (4,7,9),true,(983/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[151, 179, 14, 25, 22, 181, 171],⟨areaIndex (3,7,9),true,(257/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[144, 167, 60, 22, 182, 172, 21],⟨areaIndex (3,8,9),true,(203539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[111, 162, 2, 13, 9, 199, 196],⟨areaIndex (1,2,7),true,(25521/200000)⟩⟩,
   .regular ⟨.polynomial 29,[106, 203, 3],⟨areaIndex (0,4,9),true,(449527/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 194, 186],⟨areaIndex (1,2,3),true,(62721/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(62721/200000)⟩, ⟨areaIndex (0,4,9),true,(449527/1000000)⟩, ⟨areaIndex (1,2,7),true,(25521/200000)⟩,
   ⟨areaIndex (3,8,9),true,(203539/1000000)⟩, ⟨areaIndex (3,7,9),true,(257/2000)⟩, ⟨areaIndex (4,7,9),true,(983/8000)⟩,
   ⟨areaIndex (1,7,9),true,(150669/1000000)⟩, ⟨areaIndex (4,7,8),true,(37/250)⟩, ⟨areaIndex (1,2,5),true,(62679/200000)⟩,
   ⟨areaIndex (4,8,9),true,(93331/500000)⟩, ⟨areaIndex (5,6,9),true,(174777/500000)⟩, ⟨areaIndex (4,5,9),true,(1159/3125)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[195, 6, 4],⟨areaIndex (1,3,9),true,(372169/1000000)⟩⟩, .regular ⟨.polynomial 32,[185, 182, 8],⟨areaIndex (2,4,8),true,(167/500)⟩⟩,
   .regular ⟨.polynomial 33,[177, 5, 168],⟨areaIndex (3,5,9),true,(389539/1000000)⟩⟩, .regular ⟨.polynomial 46,[174, 12, 169],⟨areaIndex (4,5,9),true,(186331/500000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 171, 209, 0, 162],⟨areaIndex (4,7,9),true,(61581/500000)⟩⟩, .regular ⟨.polynomial 8,[172, 225, 210, 202, 18, 200, 160],⟨areaIndex (0,5,7),true,(216583/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[171, 203, 173, 202, 16, 201, 161],⟨areaIndex (5,6,7),true,(163577/1000000)⟩⟩, .regular ⟨.polynomial 47,[174, 224, 212, 200, 20, 197, 149],⟨areaIndex (1,6,9),true,(62937/500000)⟩⟩,
   .regular ⟨.polynomial 48,[206, 63, 111, 16, 203, 193, 123],⟨areaIndex (1,4,7),true,(66293/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 7, 49, 186, 195, 180, 124],⟨areaIndex (4,8,9),true,(18689/100000)⟩⟩,
   .regular ⟨.polynomial 40,[230, 177, 205, 23, 226, 7, 161],⟨areaIndex (0,3,7),true,(200957/1000000)⟩⟩, .regular ⟨.polynomial 16,[199, 4, 189, 193, 196, 184, 126],⟨areaIndex (4,6,7),true,(20441/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(20441/200000)⟩, ⟨areaIndex (0,3,7),true,(200957/1000000)⟩, ⟨areaIndex (4,8,9),true,(18689/100000)⟩,
   ⟨areaIndex (1,4,7),true,(66293/500000)⟩, ⟨areaIndex (1,6,9),true,(62937/500000)⟩, ⟨areaIndex (5,6,7),true,(163577/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(216583/1000000)⟩, ⟨areaIndex (4,7,9),true,(61581/500000)⟩, ⟨areaIndex (4,5,9),true,(186331/500000)⟩,
   ⟨areaIndex (3,5,9),true,(389539/1000000)⟩, ⟨areaIndex (2,4,8),true,(167/500)⟩, ⟨areaIndex (1,3,9),true,(372169/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[229, 218, 4],⟨areaIndex (0,1,9),true,(155937/500000)⟩⟩, .regular ⟨.polynomial 41,[121, 218, 8],⟨areaIndex (0,4,9),true,(224907/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 219, 181],⟨areaIndex (0,5,9),true,(402583/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 6, 199],⟨areaIndex (1,2,4),true,(353191/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[200, 198, 4],⟨areaIndex (2,4,6),true,(57641/200000)⟩⟩, .regular ⟨.polynomial 42,[188, 7, 183],⟨areaIndex (4,5,9),true,(37289/100000)⟩⟩,
   .support 43 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [16, 163] ⟨areaIndex (4,8,9),true,(187479/1000000)⟩, .regular ⟨.polynomial 44,[19],⟨areaIndex (1,2,5),true,(62721/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[182, 207, 9, 160, 231, 18, 197],⟨areaIndex (4,7,8),true,(7433/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[179, 188, 226, 15, 8, 212],⟨areaIndex (1,7,9),true,(75339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[180, 189, 227, 16, 8, 4],⟨areaIndex (4,7,9),true,(3081/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[179, 207, 14, 25, 22, 209, 199],⟨areaIndex (3,7,9),true,(128519/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(128519/1000000)⟩, ⟨areaIndex (4,7,9),true,(3081/25000)⟩, ⟨areaIndex (1,7,9),true,(75339/500000)⟩,
   ⟨areaIndex (4,7,8),true,(7433/50000)⟩, ⟨areaIndex (1,2,5),true,(62721/200000)⟩, ⟨areaIndex (4,8,9),true,(187479/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(37289/100000)⟩, ⟨areaIndex (2,4,6),true,(57641/200000)⟩, ⟨areaIndex (1,2,4),true,(353191/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(402583/1000000)⟩, ⟨areaIndex (0,4,9),true,(224907/500000)⟩, ⟨areaIndex (0,1,9),true,(155937/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[172, 195, 88, 22, 210, 200, 21],⟨areaIndex (3,8,9),true,(12841/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[139, 190, 2, 13, 9, 227, 224],⟨areaIndex (1,2,7),true,(3989/31250)⟩⟩,
   .regular ⟨.polynomial 29,[134, 231, 3],⟨areaIndex (0,4,9),true,(112473/250000)⟩⟩, .regular ⟨.polynomial 31,[1, 222, 214],⟨areaIndex (1,2,3),true,(19603/62500)⟩⟩,
   .regular ⟨.polynomial 51,[223, 6, 4],⟨areaIndex (1,3,9),true,(372197/1000000)⟩⟩, .regular ⟨.polynomial 32,[213, 210, 8],⟨areaIndex (2,4,8),true,(16733/50000)⟩⟩,
   .regular ⟨.polynomial 33,[205, 5, 196],⟨areaIndex (3,5,9),true,(12233/31250)⟩⟩, .regular ⟨.polynomial 46,[202, 12, 197],⟨areaIndex (4,5,9),true,(373479/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 199, 237, 0, 190],⟨areaIndex (4,7,9),true,(123339/1000000)⟩⟩, .regular ⟨.polynomial 8,[200, 253, 238, 230, 18, 228, 188],⟨areaIndex (0,5,7),true,(54147/250000)⟩⟩,
   .regular ⟨.polynomial 47,[201, 251, 239, 227, 19, 224, 176],⟨areaIndex (1,6,9),true,(125883/1000000)⟩⟩, .regular ⟨.polynomial 48,[233, 90, 138, 15, 230, 220, 150],⟨areaIndex (1,4,7),true,(13261/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(13261/100000)⟩, ⟨areaIndex (1,6,9),true,(125883/1000000)⟩, ⟨areaIndex (0,5,7),true,(54147/250000)⟩,
   ⟨areaIndex (4,7,9),true,(123339/1000000)⟩, ⟨areaIndex (4,5,9),true,(373479/1000000)⟩, ⟨areaIndex (3,5,9),true,(12233/31250)⟩,
   ⟨areaIndex (2,4,8),true,(16733/50000)⟩, ⟨areaIndex (1,3,9),true,(372197/1000000)⟩, ⟨areaIndex (1,2,3),true,(19603/62500)⟩,
   ⟨areaIndex (0,4,9),true,(112473/250000)⟩, ⟨areaIndex (1,2,7),true,(3989/31250)⟩, ⟨areaIndex (3,8,9),true,(12841/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[5, 6, 76, 213, 222, 207, 151],⟨areaIndex (4,8,9),true,(187881/1000000)⟩⟩, .regular ⟨.polynomial 40,[257, 204, 232, 22, 253, 6, 188],⟨areaIndex (0,3,7),true,(100771/500000)⟩⟩,
   .regular ⟨.polynomial 17,[255, 244, 3],⟨areaIndex (0,1,9),true,(311883/1000000)⟩⟩, .regular ⟨.polynomial 41,[147, 244, 6],⟨areaIndex (0,4,9),true,(449991/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 245, 207],⟨areaIndex (0,5,9),true,(100647/250000)⟩⟩, .regular ⟨.polynomial 21,[15, 5, 225],⟨areaIndex (1,2,4),true,(176629/500000)⟩⟩,
   .regular ⟨.polynomial 42,[213, 5, 208],⟨areaIndex (4,5,9),true,(373881/1000000)⟩⟩, .regular ⟨.polynomial 44,[15],⟨areaIndex (1,2,5),true,(19603/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[206, 231, 6, 184, 255, 14, 221],⟨areaIndex (4,7,8),true,(5959/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[203, 212, 250, 11, 6, 236],⟨areaIndex (1,7,9),true,(3767/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[204, 213, 251, 12, 6, 3],⟨areaIndex (4,7,9),true,(61707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[203, 231, 11, 21, 18, 233, 223],⟨areaIndex (3,7,9),true,(128523/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(128523/1000000)⟩, ⟨areaIndex (4,7,9),true,(61707/500000)⟩, ⟨areaIndex (1,7,9),true,(3767/25000)⟩,
   ⟨areaIndex (4,7,8),true,(5959/40000)⟩, ⟨areaIndex (1,2,5),true,(19603/62500)⟩, ⟨areaIndex (4,5,9),true,(373881/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(176629/500000)⟩, ⟨areaIndex (0,5,9),true,(100647/250000)⟩, ⟨areaIndex (0,4,9),true,(449991/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(311883/1000000)⟩, ⟨areaIndex (0,3,7),true,(100771/500000)⟩, ⟨areaIndex (4,8,9),true,(187881/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[196, 219, 112, 18, 234, 224, 17],⟨areaIndex (3,8,9),true,(103203/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[163, 214, 2, 37, 7, 251, 248],⟨areaIndex (1,2,7),true,(127657/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[245, 4, 2],⟨areaIndex (1,3,9),true,(372203/1000000)⟩⟩, .regular ⟨.polynomial 32,[235, 232, 6],⟨areaIndex (2,4,8),true,(13399/40000)⟩⟩,
   .regular ⟨.polynomial 33,[227, 3, 218],⟨areaIndex (3,5,9),true,(196203/500000)⟩⟩, .regular ⟨.polynomial 8,[220, 273, 258, 250, 12, 248, 208],⟨areaIndex (0,5,7),true,(216589/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[252, 109, 157, 10, 249, 239, 169],⟨areaIndex (1,4,7),true,(26523/200000)⟩⟩, .regular ⟨.polynomial 40,[275, 222, 250, 14, 271, 2, 206],⟨areaIndex (0,3,7),true,(20183/100000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 261, 223],⟨areaIndex (0,5,9),true,(402589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[219, 244, 1, 197, 268, 5, 234],⟨areaIndex (4,7,8),true,(18641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[214, 242, 3, 8, 7, 244, 234],⟨areaIndex (3,7,9),true,(32131/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[207, 230, 123, 7, 245, 235, 6],⟨areaIndex (3,8,9),true,(103437/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(103437/500000)⟩, ⟨areaIndex (3,7,9),true,(32131/250000)⟩, ⟨areaIndex (4,7,8),true,(18641/125000)⟩,
   ⟨areaIndex (0,5,9),true,(402589/1000000)⟩, ⟨areaIndex (0,3,7),true,(20183/100000)⟩, ⟨areaIndex (1,4,7),true,(26523/200000)⟩,
   ⟨areaIndex (0,5,7),true,(216589/1000000)⟩, ⟨areaIndex (3,5,9),true,(196203/500000)⟩, ⟨areaIndex (2,4,8),true,(13399/40000)⟩,
   ⟨areaIndex (1,3,9),true,(372203/1000000)⟩, ⟨areaIndex (1,2,7),true,(127657/1000000)⟩, ⟨areaIndex (3,8,9),true,(103203/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[255, 14, 1],⟨areaIndex (1,3,9),true,(93051/250000)⟩⟩, .regular ⟨.polynomial 32,[245, 242, 3],⟨areaIndex (2,4,8),true,(41891/125000)⟩⟩,
   .regular ⟨.polynomial 33,[237, 2, 228],⟨areaIndex (3,5,9),true,(196437/500000)⟩⟩, .regular ⟨.polynomial 40,[283, 230, 258, 6, 279, 0, 214],⟨areaIndex (0,3,7),true,(50493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[226, 251, 0, 204, 275, 2, 241],⟨areaIndex (4,7,8),true,(149203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[213, 236, 129, 3, 251, 241, 2],⟨areaIndex (3,8,9),true,(41421/200000)⟩⟩,
   .regular ⟨.polynomial 32,[250, 247, 1],⟨areaIndex (2,4,8),true,(335203/1000000)⟩⟩, .regular ⟨.polynomial 33,[242, 1, 233],⟨areaIndex (3,5,9),true,(78621/200000)⟩⟩,
   .regular ⟨.polynomial 40,[288, 235, 263, 11, 284, 0, 219],⟨areaIndex (0,3,7),true,(101021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[231, 256, 0, 209, 280, 2, 246],⟨areaIndex (4,7,8),true,(3731/25000)⟩⟩,
   .regular ⟨.polynomial 32,[254, 251, 0],⟨areaIndex (2,4,8),true,(8381/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(8381/25000)⟩, ⟨areaIndex (4,7,8),true,(3731/25000)⟩, ⟨areaIndex (0,3,7),true,(101021/500000)⟩,
   ⟨areaIndex (3,5,9),true,(78621/200000)⟩, ⟨areaIndex (2,4,8),true,(335203/1000000)⟩, ⟨areaIndex (3,8,9),true,(41421/200000)⟩,
   ⟨areaIndex (4,7,8),true,(149203/1000000)⟩, ⟨areaIndex (0,3,7),true,(50493/250000)⟩, ⟨areaIndex (3,5,9),true,(196437/500000)⟩,
   ⟨areaIndex (2,4,8),true,(41891/125000)⟩, ⟨areaIndex (1,3,9),true,(93051/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(402589/1000000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93051/250000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(57641/200000)⟩,
   ⟨areaIndex (2,4,8),true,(8381/25000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhStage1
