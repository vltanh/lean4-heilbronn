module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((63381/500000),(106001/200000)), ((28477/250000),(279911/1000000)), ((550527/1000000),(423617/500000)), ((820391/1000000),(907/1000)), ((28477/250000),(279911/1000000)), ((820391/1000000),(940667/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((298899/500000),(840803/1000000)), ((325693/1000000),(35499/62500)), ((351851/1000000),(122273/200000)), ((343311/1000000),(668033/1000000)), ((191623/250000),(1)), ((126807/1000000),(213/1000))]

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
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,7),false,(33641787881/62500000000)⟩, ⟨areaIndex (2,3,5),false,(922132407491/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(845486433/1000000000)⟩, ⟨areaIndex (1,4,5),false,(279911/1000000)⟩, ⟨areaIndex (1,3,5),false,(234208014841/250000000000)⟩,
   ⟨areaIndex (1,3,4),false,(221523/250000)⟩, ⟨areaIndex (1,2,5),false,(344907784221/500000000000)⟩, ⟨areaIndex (1,2,3),false,(332563341/500000000)⟩,
   ⟨areaIndex (0,3,9),false,(780193/1000000)⟩, ⟨areaIndex (0,2,4),false,(387659500937/500000000000)⟩, ⟨areaIndex (0,2,3),false,(84940798183/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(139813915127/1000000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(820391/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(486581/1000000)⟩, ⟨areaIndex (1,4,5),true,(28477/250000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(820391/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(33827/125000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(51086302243/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(72893990511/200000000000)⟩, ⟨areaIndex (0,2,5),true,(79932666711/500000000000)⟩, ⟨areaIndex (0,2,4),true,(63823349381/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,4,7) false false
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (33641787881/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (922132407491/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (845486433/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (279911/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (234208014841/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (221523/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (344907784221/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (332563341/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (780193/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (387659500937/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (84940798183/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (139813915127/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (820391/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (486581/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (28477/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (820391/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (33827/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (51086302243/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (72893990511/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (79932666711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (63823349381/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,7) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 1 3 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 0 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 0 2 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 9 1 2 3 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 8 0 2 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 2 3 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 2 3 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,3,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,5,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((873193/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,3) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 8 2 3 5 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 8 1 3 4 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 7 0 2 4 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 44, 28],⟨areaIndex (0,2,7),false,(14919/31250)⟩⟩, .regular ⟨.polynomial 1,[41, 40, 14],⟨areaIndex (0,5,7),true,(72043/250000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 29, 25],⟨areaIndex (3,4,8),false,(473487/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 29, 51, 39, 11],⟨areaIndex (0,2,9),true,(2751/25000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 28, 51, 32, 7],⟨areaIndex (0,2,7),true,(16507/62500)⟩⟩, .regular ⟨.polynomial 5,[34, 28, 32, 30, 8],⟨areaIndex (2,5,8),true,(17047/125000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 33, 49, 36, 17],⟨areaIndex (3,4,8),true,(195699/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 33, 49, 35, 18],⟨areaIndex (3,7,9),true,(106531/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 28, 49, 43, 12],⟨areaIndex (0,3,5),true,(18967/62500)⟩⟩, .regular ⟨.polynomial 9,[36, 23, 32, 27, 6],⟨areaIndex (2,8,9),true,(109599/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 33, 43, 57, 53, 47, 13],⟨areaIndex (0,1,8),true,(23889/250000)⟩⟩, .regular ⟨.polynomial 11,[9, 34, 24, 58, 50, 36, 12],⟨areaIndex (0,5,8),true,(129081/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(129081/1000000)⟩, ⟨areaIndex (0,1,8),true,(23889/250000)⟩, ⟨areaIndex (2,8,9),true,(109599/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(18967/62500)⟩, ⟨areaIndex (3,7,9),true,(106531/1000000)⟩, ⟨areaIndex (3,4,8),true,(195699/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(17047/125000)⟩, ⟨areaIndex (0,2,7),true,(16507/62500)⟩, ⟨areaIndex (0,2,9),true,(2751/25000)⟩,
   ⟨areaIndex (3,4,8),false,(473487/1000000)⟩, ⟨areaIndex (0,5,7),true,(72043/250000)⟩, ⟨areaIndex (0,2,7),false,(14919/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 29, 3, 35, 58, 5, 14],⟨areaIndex (0,4,8),true,(5381/40000)⟩⟩, .regular ⟨.polynomial 13,[61, 29, 41, 0, 57, 36, 12],⟨areaIndex (3,4,8),true,(53937/250000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 29, 42, 45, 48, 36, 14],⟨areaIndex (1,2,7),true,(139979/1000000)⟩⟩, .regular ⟨.polynomial 15,[63, 28, 43, 3, 59, 9, 14],⟨areaIndex (3,5,8),true,(60009/250000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 28, 42, 55, 12, 35, 25],⟨areaIndex (2,7,8),true,(6683/62500)⟩⟩, .regular ⟨.polynomial 17,[47, 30, 37, 0, 42, 36, 19],⟨areaIndex (4,7,8),true,(23719/250000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 39, 43, 10, 47, 33, 21],⟨areaIndex (5,7,9),true,(23617/200000)⟩⟩, .regular ⟨.polynomial 19,[8, 62, 52],⟨areaIndex (0,1,3),true,(70389/250000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 59, 33],⟨areaIndex (0,5,7),true,(315081/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 55, 49],⟨areaIndex (1,2,3),true,(325979/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 5, 41],⟨areaIndex (2,3,8),true,(4577/15625)⟩⟩, .regular ⟨.polynomial 23,[46, 6, 5],⟨areaIndex (2,4,7),true,(73701/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(73701/250000)⟩, ⟨areaIndex (2,3,8),true,(4577/15625)⟩, ⟨areaIndex (1,2,3),true,(325979/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(315081/1000000)⟩, ⟨areaIndex (0,1,3),true,(70389/250000)⟩, ⟨areaIndex (5,7,9),true,(23617/200000)⟩,
   ⟨areaIndex (4,7,8),true,(23719/250000)⟩, ⟨areaIndex (2,7,8),true,(6683/62500)⟩, ⟨areaIndex (3,5,8),true,(60009/250000)⟩,
   ⟨areaIndex (1,2,7),true,(139979/1000000)⟩, ⟨areaIndex (3,4,8),true,(53937/250000)⟩, ⟨areaIndex (0,4,8),true,(5381/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47, 14, 38],⟨areaIndex (2,4,9),true,(295599/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 8, 38],⟨areaIndex (2,5,7),true,(21019/62500)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (0,3,4),false,(179611/250000)⟩⟩, .regular ⟨.polynomial 27,[47],⟨areaIndex (3,5,9),false,(780193/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(325979/1000000)⟩⟩, .regular ⟨.polynomial 29,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[60],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,4, false⟩,[42, 59, 75, 26, 41, 4],⟨areaIndex (0,4,7),false,(672747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[43, 60, 76, 27, 81, 39, 37],⟨areaIndex (1,5,7),false,(371471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[44, 61, 77, 28, 80, 36],⟨areaIndex (2,4,7),false,(88053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[45, 62, 78, 29, 80, 4],⟨areaIndex (2,5,7),false,(19691/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[46, 63, 79, 30, 26, 64],⟨areaIndex (3,5,7),true,(60539/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(60539/200000)⟩, ⟨areaIndex (2,5,7),false,(19691/40000)⟩, ⟨areaIndex (2,4,7),false,(88053/200000)⟩,
   ⟨areaIndex (1,5,7),false,(371471/500000)⟩, ⟨areaIndex (0,4,7),false,(672747/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(325979/1000000)⟩, ⟨areaIndex (3,5,9),false,(780193/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(179611/250000)⟩, ⟨areaIndex (2,5,7),true,(21019/62500)⟩, ⟨areaIndex (2,4,9),true,(295599/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[47, 64, 80, 31, 77, 61, 56],⟨areaIndex (4,5,7),true,(13547/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[5, 19, 76, 24, 33, 12, 58],⟨areaIndex (2,8,9),true,(12341/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[41, 24, 61, 15, 67, 63],⟨areaIndex (2,5,8),true,(138679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[9, 3, 13, 67, 9],⟨areaIndex (3,5,7),false,(7464/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 24, 1, 17, 91, 20, 89],⟨areaIndex (0,1,8),true,(121829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[7, 23, 24, 64, 87, 82, 20],⟨areaIndex (0,5,8),true,(1929/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[14, 23, 34, 6, 20, 13, 78],⟨areaIndex (1,2,7),true,(80037/500000)⟩⟩, .regular ⟨.polynomial 31,[82, 26],⟨areaIndex (0,2,3),true,(353389/500000)⟩⟩,
   .regular ⟨.polynomial 32,[63, 26],⟨areaIndex (2,3,4),true,(347363/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 88, 78],⟨areaIndex (0,1,3),true,(307829/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 85, 59],⟨areaIndex (0,5,7),true,(2127/6250)⟩⟩, .regular ⟨.polynomial 34,[4, 81, 75],⟨areaIndex (1,2,3),true,(173037/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(173037/500000)⟩, ⟨areaIndex (0,5,7),true,(2127/6250)⟩, ⟨areaIndex (0,1,3),true,(307829/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347363/500000)⟩, ⟨areaIndex (0,2,3),true,(353389/500000)⟩, ⟨areaIndex (1,2,7),true,(80037/500000)⟩,
   ⟨areaIndex (0,5,8),true,(1929/12500)⟩, ⟨areaIndex (0,1,8),true,(121829/1000000)⟩, ⟨areaIndex (3,5,7),false,(7464/15625)⟩,
   ⟨areaIndex (2,5,8),true,(138679/1000000)⟩, ⟨areaIndex (2,8,9),true,(12341/100000)⟩, ⟨areaIndex (4,5,7),true,(13547/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 35,[71, 10, 62],⟨areaIndex (2,4,9),true,(30941/100000)⟩⟩, .regular ⟨.polynomial 36,[10, 32, 62],⟨areaIndex (2,5,7),true,(338607/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[101, 76, 6, 86, 58],⟨areaIndex (0,2,9),true,(111827/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 27, 98, 79, 54],⟨areaIndex (0,2,7),true,(14077/50000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 2, 23, 80, 22],⟨areaIndex (1,2,7),true,(162623/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 14, 24, 30, 23],⟨areaIndex (1,2,8),true,(158193/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[103, 4, 7, 25, 21],⟨areaIndex (0,2,5),true,(191707/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 75, 96, 84, 24],⟨areaIndex (0,3,5),true,(153799/500000)⟩⟩,
   .regular ⟨.polynomial 41,[85, 95, 6, 99, 84, 14, 16],⟨areaIndex (0,2,8),true,(127841/500000)⟩⟩, .regular ⟨.polynomial 11,[10, 80, 70, 104, 96, 82, 23],⟨areaIndex (0,5,8),true,(16883/100000)⟩⟩,
   .regular ⟨.polynomial 42,[78, 4, 90, 35, 93, 81, 64],⟨areaIndex (2,5,8),true,(140363/1000000)⟩⟩, .regular ⟨.polynomial 43,[106, 72, 82, 12, 2, 22, 24],⟨areaIndex (0,4,8),true,(180869/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(180869/1000000)⟩, ⟨areaIndex (2,5,8),true,(140363/1000000)⟩, ⟨areaIndex (0,5,8),true,(16883/100000)⟩,
   ⟨areaIndex (0,2,8),true,(127841/500000)⟩, ⟨areaIndex (0,3,5),true,(153799/500000)⟩, ⟨areaIndex (0,2,5),true,(191707/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(158193/1000000)⟩, ⟨areaIndex (1,2,7),true,(162623/1000000)⟩, ⟨areaIndex (0,2,7),true,(14077/50000)⟩,
   ⟨areaIndex (0,2,9),true,(111827/1000000)⟩, ⟨areaIndex (2,5,7),true,(338607/1000000)⟩, ⟨areaIndex (2,4,9),true,(30941/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[16, 73, 88, 2, 104, 1, 59],⟨areaIndex (3,5,8),true,(252599/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 73, 87, 100, 10, 80, 70],⟨areaIndex (2,7,8),true,(13583/125000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 75, 82, 0, 87, 81, 32],⟨areaIndex (4,7,8),true,(12089/125000)⟩⟩, .regular ⟨.polynomial 20,[5, 102, 76],⟨areaIndex (0,5,7),true,(35483/100000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 98, 92],⟨areaIndex (1,2,3),true,(348623/1000000)⟩⟩, .regular ⟨.polynomial 22,[93, 3, 84],⟨areaIndex (2,3,8),true,(36833/125000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 4, 79],⟨areaIndex (2,5,7),true,(342027/1000000)⟩⟩, .regular ⟨.polynomial 26,[21],⟨areaIndex (0,3,4),false,(692171/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (1,2,5),true,(348623/1000000)⟩⟩, .regular ⟨.polynomial 30,[24],⟨areaIndex (2,4,5),false,(152637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,4, false⟩,[81, 98, 114, 18, 80, 2],⟨areaIndex (0,4,7),false,(82859/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[82, 99, 115, 19, 16, 41],⟨areaIndex (2,5,7),false,(122197/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(122197/250000)⟩, ⟨areaIndex (0,4,7),false,(82859/125000)⟩, ⟨areaIndex (2,4,5),false,(152637/500000)⟩,
   ⟨areaIndex (1,2,5),true,(348623/1000000)⟩, ⟨areaIndex (0,3,4),false,(692171/1000000)⟩, ⟨areaIndex (2,5,7),true,(342027/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(36833/125000)⟩, ⟨areaIndex (1,2,3),true,(348623/1000000)⟩, ⟨areaIndex (0,5,7),true,(35483/100000)⟩,
   ⟨areaIndex (4,7,8),true,(12089/125000)⟩, ⟨areaIndex (2,7,8),true,(13583/125000)⟩, ⟨areaIndex (3,5,8),true,(252599/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[83, 100, 116, 20, 16, 101],⟨areaIndex (3,5,7),true,(303147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[2, 10, 112, 13, 22, 24, 94],⟨areaIndex (2,8,9),true,(31527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[44, 1, 7, 102, 84, 6, 115],⟨areaIndex (0,4,7),false,(654931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[45, 2, 8, 103, 10, 6],⟨areaIndex (1,2,7),true,(167211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[46, 3, 9, 104, 46],⟨areaIndex (3,5,7),false,(471973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[47, 16, 18, 11, 128, 31, 126],⟨areaIndex (0,1,8),true,(25249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[44, 15, 16, 101, 23, 119, 14],⟨areaIndex (0,5,8),true,(16999/100000)⟩⟩, .regular ⟨.polynomial 31,[118, 17],⟨areaIndex (0,2,3),true,(354257/500000)⟩⟩,
   .regular ⟨.polynomial 32,[99, 17],⟨areaIndex (2,3,4),true,(348281/500000)⟩⟩, .regular ⟨.polynomial 33,[3, 124, 114],⟨areaIndex (0,1,3),true,(62449/200000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 121, 95],⟨areaIndex (0,5,7),true,(35599/100000)⟩⟩, .regular ⟨.polynomial 34,[7, 117, 111],⟨areaIndex (1,2,3),true,(353211/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(353211/1000000)⟩, ⟨areaIndex (0,5,7),true,(35599/100000)⟩, ⟨areaIndex (0,1,3),true,(62449/200000)⟩,
   ⟨areaIndex (2,3,4),true,(348281/500000)⟩, ⟨areaIndex (0,2,3),true,(354257/500000)⟩, ⟨areaIndex (0,5,8),true,(16999/100000)⟩,
   ⟨areaIndex (0,1,8),true,(25249/200000)⟩, ⟨areaIndex (3,5,7),false,(471973/1000000)⟩, ⟨areaIndex (1,2,7),true,(167211/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(654931/1000000)⟩, ⟨areaIndex (2,8,9),true,(31527/250000)⟩, ⟨areaIndex (3,5,7),true,(303147/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[107, 10, 98],⟨areaIndex (2,4,9),true,(78027/250000)⟩⟩, .regular ⟨.polynomial 3,[136, 111, 5, 121, 93],⟨areaIndex (0,2,9),true,(11207/100000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 19, 31, 114, 56],⟨areaIndex (0,2,7),true,(57367/200000)⟩⟩, .regular ⟨.polynomial 37,[3, 20, 18, 115, 57],⟨areaIndex (1,2,7),true,(168941/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 29, 19, 22, 58],⟨areaIndex (1,2,8),true,(167921/1000000)⟩⟩, .regular ⟨.polynomial 39,[138, 22, 6, 20, 56],⟨areaIndex (0,2,5),true,(209861/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 110, 131, 119, 20],⟨areaIndex (0,3,5),true,(15693/50000)⟩⟩, .regular ⟨.polynomial 41,[120, 130, 24, 134, 119, 12, 14],⟨areaIndex (0,2,8),true,(16409/62500)⟩⟩,
   .regular ⟨.polynomial 11,[9, 115, 105, 139, 131, 117, 58],⟨areaIndex (0,5,8),true,(8607/50000)⟩⟩, .regular ⟨.polynomial 42,[113, 4, 125, 27, 128, 116, 99],⟨areaIndex (2,5,8),true,(141607/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[141, 107, 117, 11, 2, 57, 22],⟨areaIndex (0,4,8),true,(93331/500000)⟩⟩, .regular ⟨.polynomial 15,[15, 108, 123, 2, 139, 1, 94],⟨areaIndex (3,5,8),true,(254309/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(254309/1000000)⟩, ⟨areaIndex (0,4,8),true,(93331/500000)⟩, ⟨areaIndex (2,5,8),true,(141607/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(8607/50000)⟩, ⟨areaIndex (0,2,8),true,(16409/62500)⟩, ⟨areaIndex (0,3,5),true,(15693/50000)⟩,
   ⟨areaIndex (0,2,5),true,(209861/1000000)⟩, ⟨areaIndex (1,2,8),true,(167921/1000000)⟩, ⟨areaIndex (1,2,7),true,(168941/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(57367/200000)⟩, ⟨areaIndex (0,2,9),true,(11207/100000)⟩, ⟨areaIndex (2,4,9),true,(78027/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[16, 108, 122, 135, 10, 115, 105],⟨areaIndex (2,7,8),true,(1089/10000)⟩⟩, .regular ⟨.polynomial 17,[16, 110, 117, 0, 122, 116, 67],⟨areaIndex (4,7,8),true,(24231/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 137, 111],⟨areaIndex (0,5,7),true,(17907/50000)⟩⟩, .regular ⟨.polynomial 21,[11, 133, 127],⟨areaIndex (1,2,3),true,(354941/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[128, 3, 119],⟨areaIndex (2,3,8),true,(2949/10000)⟩⟩, .regular ⟨.polynomial 25,[7, 4, 114],⟨areaIndex (2,5,7),true,(343507/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20],⟨areaIndex (0,3,4),false,(137551/200000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (1,2,5),true,(354941/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23],⟨areaIndex (2,4,5),false,(151719/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[116, 133, 149, 18, 15, 75],⟨areaIndex (2,5,7),false,(486801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[117, 134, 150, 19, 15, 135],⟨areaIndex (3,5,7),true,(37979/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[32, 9, 146, 12, 21, 22, 128],⟨areaIndex (2,8,9),true,(25387/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(25387/200000)⟩, ⟨areaIndex (3,5,7),true,(37979/125000)⟩, ⟨areaIndex (2,5,7),false,(486801/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(151719/500000)⟩, ⟨areaIndex (1,2,5),true,(354941/1000000)⟩, ⟨areaIndex (0,3,4),false,(137551/200000)⟩,
   ⟨areaIndex (2,5,7),true,(343507/1000000)⟩, ⟨areaIndex (2,3,8),true,(2949/10000)⟩, ⟨areaIndex (1,2,3),true,(354941/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(17907/50000)⟩, ⟨areaIndex (4,7,8),true,(24231/250000)⟩, ⟨areaIndex (2,7,8),true,(1089/10000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[78, 1, 6, 136, 118, 5, 149],⟨areaIndex (0,4,7),false,(653123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[79, 2, 7, 137, 9, 5],⟨areaIndex (1,2,7),true,(8541/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[80, 3, 8, 138, 80],⟨areaIndex (3,5,7),false,(470493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[81, 15, 17, 10, 162, 29, 160],⟨areaIndex (0,1,8),true,(12723/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[78, 14, 15, 135, 22, 153, 13],⟨areaIndex (0,5,8),true,(87367/500000)⟩⟩, .regular ⟨.polynomial 31,[152, 16],⟨areaIndex (0,2,3),true,(567/800)⟩⟩,
   .regular ⟨.polynomial 32,[133, 16],⟨areaIndex (2,3,4),true,(348387/500000)⟩⟩, .regular ⟨.polynomial 33,[3, 158, 148],⟨areaIndex (0,1,3),true,(31323/100000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 155, 129],⟨areaIndex (0,5,7),true,(180367/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 151, 145],⟨areaIndex (1,2,3),true,(17841/50000)⟩⟩,
   .regular ⟨.polynomial 35,[141, 10, 132],⟨areaIndex (2,4,9),true,(62587/200000)⟩⟩, .regular ⟨.polynomial 3,[170, 145, 5, 155, 127],⟨areaIndex (0,2,9),true,(112103/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(112103/1000000)⟩, ⟨areaIndex (2,4,9),true,(62587/200000)⟩, ⟨areaIndex (1,2,3),true,(17841/50000)⟩,
   ⟨areaIndex (0,5,7),true,(180367/500000)⟩, ⟨areaIndex (0,1,3),true,(31323/100000)⟩, ⟨areaIndex (2,3,4),true,(348387/500000)⟩,
   ⟨areaIndex (0,2,3),true,(567/800)⟩, ⟨areaIndex (0,5,8),true,(87367/500000)⟩, ⟨areaIndex (0,1,8),true,(12723/100000)⟩,
   ⟨areaIndex (3,5,7),false,(470493/1000000)⟩, ⟨areaIndex (1,2,7),true,(8541/50000)⟩, ⟨areaIndex (0,4,7),false,(653123/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[6, 18, 30, 148, 90],⟨areaIndex (0,2,7),true,(144971/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 19, 17, 149, 91],⟨areaIndex (1,2,7),true,(42883/250000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 28, 18, 21, 92],⟨areaIndex (1,2,8),true,(171113/1000000)⟩⟩, .regular ⟨.polynomial 39,[172, 21, 6, 19, 90],⟨areaIndex (0,2,5),true,(10767/50000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 144, 165, 153, 19],⟨areaIndex (0,3,5),true,(158719/500000)⟩⟩, .regular ⟨.polynomial 41,[154, 164, 23, 168, 153, 12, 14],⟨areaIndex (0,2,8),true,(1323/5000)⟩⟩,
   .regular ⟨.polynomial 42,[146, 3, 158, 25, 161, 149, 132],⟨areaIndex (2,5,8),true,(141973/1000000)⟩⟩, .regular ⟨.polynomial 43,[174, 140, 150, 10, 1, 90, 21],⟨areaIndex (0,4,8),true,(47197/250000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 141, 156, 15, 172, 1, 127],⟨areaIndex (3,5,8),true,(127537/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 141, 155, 168, 9, 148, 138],⟨areaIndex (2,7,8),true,(27233/250000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 143, 150, 0, 155, 149, 100],⟨areaIndex (4,7,8),true,(96949/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 165, 159],⟨areaIndex (1,2,3),true,(89383/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(89383/250000)⟩, ⟨areaIndex (4,7,8),true,(96949/1000000)⟩, ⟨areaIndex (2,7,8),true,(27233/250000)⟩,
   ⟨areaIndex (3,5,8),true,(127537/500000)⟩, ⟨areaIndex (0,4,8),true,(47197/250000)⟩, ⟨areaIndex (2,5,8),true,(141973/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(1323/5000)⟩, ⟨areaIndex (0,3,5),true,(158719/500000)⟩, ⟨areaIndex (0,2,5),true,(10767/50000)⟩,
   ⟨areaIndex (1,2,8),true,(171113/1000000)⟩, ⟨areaIndex (1,2,7),true,(42883/250000)⟩, ⟨areaIndex (0,2,7),true,(144971/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[160, 2, 151],⟨areaIndex (2,3,8),true,(73733/250000)⟩⟩, .regular ⟨.polynomial 25,[6, 3, 146],⟨areaIndex (2,5,7),true,(68781/200000)⟩⟩,
   .regular ⟨.polynomial 26,[18],⟨areaIndex (0,3,4),false,(68677/100000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (1,2,5),true,(89383/250000)⟩⟩,
   .regular ⟨.polynomial 30,[21],⟨areaIndex (2,4,5),false,(151613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[148, 165, 181, 16, 13, 107],⟨areaIndex (2,5,7),false,(486201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[149, 166, 182, 17, 13, 167],⟨areaIndex (3,5,7),true,(9507/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[30, 8, 178, 11, 19, 20, 160],⟨areaIndex (2,8,9),true,(7947/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[110, 1, 6, 168, 150, 5, 181],⟨areaIndex (0,4,7),false,(652711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[111, 2, 7, 169, 9, 5],⟨areaIndex (1,2,7),true,(2691/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[112, 3, 8, 170, 112],⟨areaIndex (3,5,7),false,(94019/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[113, 14, 16, 10, 194, 27, 192],⟨areaIndex (0,1,8),true,(7967/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(7967/62500)⟩, ⟨areaIndex (3,5,7),false,(94019/200000)⟩, ⟨areaIndex (1,2,7),true,(2691/15625)⟩,
   ⟨areaIndex (0,4,7),false,(652711/1000000)⟩, ⟨areaIndex (2,8,9),true,(7947/62500)⟩, ⟨areaIndex (3,5,7),true,(9507/31250)⟩,
   ⟨areaIndex (2,5,7),false,(486201/1000000)⟩, ⟨areaIndex (2,4,5),false,(151613/500000)⟩, ⟨areaIndex (1,2,5),true,(89383/250000)⟩,
   ⟨areaIndex (0,3,4),false,(68677/100000)⟩, ⟨areaIndex (2,5,7),true,(68781/200000)⟩, ⟨areaIndex (2,3,8),true,(73733/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[110, 13, 14, 167, 20, 185, 27],⟨areaIndex (0,5,8),true,(35299/200000)⟩⟩, .regular ⟨.polynomial 31,[184, 15],⟨areaIndex (0,2,3),true,(354391/500000)⟩⟩,
   .regular ⟨.polynomial 32,[165, 15],⟨areaIndex (2,3,4),true,(696799/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 190, 180],⟨areaIndex (0,1,3),true,(4898/15625)⟩⟩,
   .regular ⟨.polynomial 1,[3, 187, 161],⟨areaIndex (0,5,7),true,(72499/200000)⟩⟩, .regular ⟨.polynomial 34,[7, 183, 177],⟨areaIndex (1,2,3),true,(22389/62500)⟩⟩,
   .regular ⟨.polynomial 35,[173, 10, 164],⟨areaIndex (2,4,9),true,(4893/15625)⟩⟩, .regular ⟨.polynomial 3,[202, 177, 5, 187, 159],⟨areaIndex (0,2,9),true,(112107/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 18, 28, 180, 122],⟨areaIndex (0,2,7),true,(290827/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 19, 17, 181, 123],⟨areaIndex (1,2,7),true,(86243/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 27, 18, 21, 124],⟨areaIndex (1,2,8),true,(43083/250000)⟩⟩, .regular ⟨.polynomial 45,[200, 183, 199, 8, 166],⟨areaIndex (3,4,7),true,(134389/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(134389/500000)⟩, ⟨areaIndex (1,2,8),true,(43083/250000)⟩, ⟨areaIndex (1,2,7),true,(86243/500000)⟩,
   ⟨areaIndex (0,2,7),true,(290827/1000000)⟩, ⟨areaIndex (0,2,9),true,(112107/1000000)⟩, ⟨areaIndex (2,4,9),true,(4893/15625)⟩,
   ⟨areaIndex (1,2,3),true,(22389/62500)⟩, ⟨areaIndex (0,5,7),true,(72499/200000)⟩, ⟨areaIndex (0,1,3),true,(4898/15625)⟩,
   ⟨areaIndex (2,3,4),true,(696799/1000000)⟩, ⟨areaIndex (0,2,3),true,(354391/500000)⟩, ⟨areaIndex (0,5,8),true,(35299/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[205, 22, 7, 20, 123],⟨areaIndex (0,2,5),true,(43499/200000)⟩⟩, .regular ⟨.polynomial 40,[0, 177, 198, 186, 20],⟨areaIndex (0,3,5),true,(318321/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[187, 197, 24, 201, 186, 13, 15],⟨areaIndex (0,2,8),true,(265251/1000000)⟩⟩, .regular ⟨.polynomial 42,[179, 4, 191, 26, 194, 182, 165],⟨areaIndex (2,5,8),true,(28421/200000)⟩⟩,
   .regular ⟨.polynomial 43,[207, 173, 183, 11, 1, 123, 22],⟨areaIndex (0,4,8),true,(189503/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 174, 189, 16, 205, 1, 160],⟨areaIndex (3,5,8),true,(511/2000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 174, 188, 201, 10, 181, 171],⟨areaIndex (2,7,8),true,(13617/125000)⟩⟩, .regular ⟨.polynomial 17,[16, 176, 183, 0, 188, 182, 133],⟨areaIndex (4,7,8),true,(12119/125000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 198, 192],⟨areaIndex (1,2,3),true,(179243/500000)⟩⟩, .regular ⟨.polynomial 22,[193, 2, 184],⟨areaIndex (2,3,8),true,(36867/125000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 3, 179],⟨areaIndex (2,5,7),true,(344041/1000000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(10727/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(10727/15625)⟩, ⟨areaIndex (2,5,7),true,(344041/1000000)⟩, ⟨areaIndex (2,3,8),true,(36867/125000)⟩,
   ⟨areaIndex (1,2,3),true,(179243/500000)⟩, ⟨areaIndex (4,7,8),true,(12119/125000)⟩, ⟨areaIndex (2,7,8),true,(13617/125000)⟩,
   ⟨areaIndex (3,5,8),true,(511/2000)⟩, ⟨areaIndex (0,4,8),true,(189503/1000000)⟩, ⟨areaIndex (2,5,8),true,(28421/200000)⟩,
   ⟨areaIndex (0,2,8),true,(265251/1000000)⟩, ⟨areaIndex (0,3,5),true,(318321/1000000)⟩, ⟨areaIndex (0,2,5),true,(43499/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (1,2,5),true,(179243/500000)⟩⟩, .regular ⟨.polynomial 30,[22],⟨areaIndex (2,4,5),false,(303201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[181, 198, 214, 17, 13, 140],⟨areaIndex (2,5,7),false,(97193/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[182, 199, 215, 18, 13, 200],⟨areaIndex (3,5,7),true,(304321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[31, 8, 211, 11, 20, 21, 193],⟨areaIndex (2,8,9),true,(25441/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[143, 1, 6, 201, 183, 5, 214],⟨areaIndex (0,4,7),false,(326303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[144, 2, 7, 202, 9, 5],⟨areaIndex (1,2,7),true,(172737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[145, 3, 8, 203, 145],⟨areaIndex (3,5,7),false,(469959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[146, 14, 16, 10, 227, 28, 225],⟨areaIndex (0,1,8),true,(63771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[143, 13, 14, 200, 20, 218, 28],⟨areaIndex (0,5,8),true,(88671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 191, 15, 18, 31, 198, 22],⟨areaIndex (3,4,8),true,(5199/20000)⟩⟩, .regular ⟨.polynomial 31,[218, 16],⟨areaIndex (0,2,3),true,(354393/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(354393/500000)⟩, ⟨areaIndex (3,4,8),true,(5199/20000)⟩, ⟨areaIndex (0,5,8),true,(88671/500000)⟩,
   ⟨areaIndex (0,1,8),true,(63771/500000)⟩, ⟨areaIndex (3,5,7),false,(469959/1000000)⟩, ⟨areaIndex (1,2,7),true,(172737/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(326303/500000)⟩, ⟨areaIndex (2,8,9),true,(25441/200000)⟩, ⟨areaIndex (3,5,7),true,(304321/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(97193/200000)⟩, ⟨areaIndex (2,4,5),false,(303201/1000000)⟩, ⟨areaIndex (1,2,5),true,(179243/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[199, 16],⟨areaIndex (2,3,4),true,(348401/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 224, 214],⟨areaIndex (0,1,3),true,(156771/500000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 221, 195],⟨areaIndex (0,5,7),true,(181671/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 217, 211],⟨areaIndex (1,2,3),true,(358737/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[207, 11, 198],⟨areaIndex (2,4,9),true,(62641/200000)⟩⟩, .regular ⟨.polynomial 3,[236, 211, 5, 221, 193],⟨areaIndex (0,2,9),true,(28027/250000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 19, 29, 214, 156],⟨areaIndex (0,2,7),true,(58231/200000)⟩⟩, .regular ⟨.polynomial 37,[3, 20, 18, 215, 157],⟨areaIndex (1,2,7),true,(5401/31250)⟩⟩,
   .regular ⟨.polynomial 38,[4, 28, 19, 22, 158],⟨areaIndex (1,2,8),true,(172777/1000000)⟩⟩, .regular ⟨.polynomial 39,[238, 22, 6, 20, 156],⟨areaIndex (0,2,5),true,(109193/500000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 210, 231, 219, 20],⟨areaIndex (0,3,5),true,(318621/1000000)⟩⟩, .regular ⟨.polynomial 41,[220, 230, 24, 234, 219, 13, 15],⟨areaIndex (0,2,8),true,(265523/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(265523/1000000)⟩, ⟨areaIndex (0,3,5),true,(318621/1000000)⟩, ⟨areaIndex (0,2,5),true,(109193/500000)⟩,
   ⟨areaIndex (1,2,8),true,(172777/1000000)⟩, ⟨areaIndex (1,2,7),true,(5401/31250)⟩, ⟨areaIndex (0,2,7),true,(58231/200000)⟩,
   ⟨areaIndex (0,2,9),true,(28027/250000)⟩, ⟨areaIndex (2,4,9),true,(62641/200000)⟩, ⟨areaIndex (1,2,3),true,(358737/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(181671/500000)⟩, ⟨areaIndex (0,1,3),true,(156771/500000)⟩, ⟨areaIndex (2,3,4),true,(348401/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[212, 3, 224, 26, 227, 215, 198],⟨areaIndex (2,5,8),true,(17769/125000)⟩⟩, .regular ⟨.polynomial 43,[240, 206, 216, 10, 1, 156, 22],⟨areaIndex (0,4,8),true,(94909/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 207, 222, 16, 238, 1, 193],⟨areaIndex (3,5,8),true,(255693/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 207, 221, 234, 9, 214, 204],⟨areaIndex (2,7,8),true,(108937/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 209, 216, 0, 221, 215, 166],⟨areaIndex (4,7,8),true,(96953/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 231, 225],⟨areaIndex (1,2,3),true,(22427/62500)⟩⟩,
   .regular ⟨.polynomial 22,[226, 2, 217],⟨areaIndex (2,3,8),true,(294937/1000000)⟩⟩, .regular ⟨.polynomial 23,[222, 3, 2],⟨areaIndex (2,4,7),true,(29889/100000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 4, 213],⟨areaIndex (2,5,7),true,(344089/1000000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (0,3,4),false,(343229/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(22427/62500)⟩⟩, .regular ⟨.polynomial 30,[22],⟨areaIndex (2,4,5),false,(151599/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(151599/500000)⟩, ⟨areaIndex (1,2,5),true,(22427/62500)⟩, ⟨areaIndex (0,3,4),false,(343229/500000)⟩,
   ⟨areaIndex (2,5,7),true,(344089/1000000)⟩, ⟨areaIndex (2,4,7),true,(29889/100000)⟩, ⟨areaIndex (2,3,8),true,(294937/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(22427/62500)⟩, ⟨areaIndex (4,7,8),true,(96953/1000000)⟩, ⟨areaIndex (2,7,8),true,(108937/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(255693/1000000)⟩, ⟨areaIndex (0,4,8),true,(94909/500000)⟩, ⟨areaIndex (2,5,8),true,(17769/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[215, 232, 248, 17, 14, 174],⟨areaIndex (2,5,7),false,(485867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[216, 233, 249, 18, 14, 234],⟨areaIndex (3,5,7),true,(152177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[32, 9, 245, 12, 20, 21, 227],⟨areaIndex (2,8,9),true,(127219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[210, 28, 230, 8, 177, 227],⟨areaIndex (3,5,8),false,(458397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[178, 2, 7, 236, 218, 6, 249],⟨areaIndex (0,4,7),false,(326287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[179, 3, 8, 237, 11, 6],⟨areaIndex (1,2,7),true,(172923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[180, 4, 9, 238, 180],⟨areaIndex (3,5,7),false,(469911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[181, 16, 18, 12, 262, 29, 260],⟨areaIndex (0,1,8),true,(25513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[178, 15, 16, 235, 22, 253, 29],⟨areaIndex (0,5,8),true,(177717/1000000)⟩⟩, .regular ⟨.polynomial 31,[252, 17],⟨areaIndex (0,2,3),true,(708787/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[233, 17],⟨areaIndex (2,3,4),true,(696803/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 258, 248],⟨areaIndex (0,1,3),true,(62713/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(62713/200000)⟩, ⟨areaIndex (2,3,4),true,(696803/1000000)⟩, ⟨areaIndex (0,2,3),true,(708787/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(177717/1000000)⟩, ⟨areaIndex (0,1,8),true,(25513/200000)⟩, ⟨areaIndex (3,5,7),false,(469911/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(172923/1000000)⟩, ⟨areaIndex (0,4,7),false,(326287/500000)⟩, ⟨areaIndex (3,5,8),false,(458397/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(127219/1000000)⟩, ⟨areaIndex (3,5,7),true,(152177/500000)⟩, ⟨areaIndex (2,5,7),false,(485867/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 1,[3, 255, 229],⟨areaIndex (0,5,7),true,(363717/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 251, 245],⟨areaIndex (1,2,3),true,(358923/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[241, 11, 232],⟨areaIndex (2,4,9),true,(313219/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 18, 29, 247, 189],⟨areaIndex (0,2,7),true,(58257/200000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 19, 17, 248, 190],⟨areaIndex (1,2,7),true,(172957/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 28, 18, 22, 191],⟨areaIndex (1,2,8),true,(172937/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[271, 21, 5, 19, 189],⟨areaIndex (0,2,5),true,(218743/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 243, 264, 252, 19],⟨areaIndex (0,3,5),true,(318733/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[253, 263, 23, 267, 252, 11, 13],⟨areaIndex (0,2,8),true,(265633/1000000)⟩⟩, .regular ⟨.polynomial 42,[245, 3, 257, 26, 260, 248, 231],⟨areaIndex (2,5,8),true,(142169/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[273, 239, 249, 9, 1, 189, 21],⟨areaIndex (0,4,8),true,(2968/15625)⟩⟩, .regular ⟨.polynomial 15,[13, 240, 255, 14, 271, 1, 226],⟨areaIndex (3,5,8),true,(255777/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(255777/1000000)⟩, ⟨areaIndex (0,4,8),true,(2968/15625)⟩, ⟨areaIndex (2,5,8),true,(142169/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(265633/1000000)⟩, ⟨areaIndex (0,3,5),true,(318733/1000000)⟩, ⟨areaIndex (0,2,5),true,(218743/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(172937/1000000)⟩, ⟨areaIndex (1,2,7),true,(172957/1000000)⟩, ⟨areaIndex (0,2,7),true,(58257/200000)⟩,
   ⟨areaIndex (2,4,9),true,(313219/1000000)⟩, ⟨areaIndex (1,2,3),true,(358923/1000000)⟩, ⟨areaIndex (0,5,7),true,(363717/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[7, 262, 256],⟨areaIndex (1,2,3),true,(358957/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 33, 242],⟨areaIndex (2,5,7),true,(172053/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14],⟨areaIndex (0,3,4),false,(137287/200000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (1,2,5),true,(358957/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17],⟨areaIndex (2,4,5),false,(303197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[244, 261, 277, 13, 10, 203],⟨areaIndex (2,5,7),false,(121457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[245, 262, 278, 14, 10, 263],⟨areaIndex (3,5,7),true,(152183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[26, 38, 274, 8, 49, 16, 256],⟨areaIndex (2,8,9),true,(63611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[206, 1, 6, 264, 22, 13],⟨areaIndex (0,2,7),true,(58267/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[207, 2, 7, 265, 247, 6, 278],⟨areaIndex (0,4,7),false,(163141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[208, 3, 8, 266, 9, 6],⟨areaIndex (1,2,7),true,(17299/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[209, 4, 9, 267, 209],⟨areaIndex (3,5,7),false,(234947/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(234947/500000)⟩, ⟨areaIndex (1,2,7),true,(17299/100000)⟩, ⟨areaIndex (0,4,7),false,(163141/250000)⟩,
   ⟨areaIndex (0,2,7),true,(58267/200000)⟩, ⟨areaIndex (2,8,9),true,(63611/500000)⟩, ⟨areaIndex (3,5,7),true,(152183/500000)⟩,
   ⟨areaIndex (2,5,7),false,(121457/250000)⟩, ⟨areaIndex (2,4,5),false,(303197/1000000)⟩, ⟨areaIndex (1,2,5),true,(358957/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(137287/200000)⟩, ⟨areaIndex (2,5,7),true,(172053/500000)⟩, ⟨areaIndex (1,2,3),true,(358957/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[210, 12, 14, 41, 291, 24, 289],⟨areaIndex (0,1,8),true,(31893/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[207, 44, 45, 264, 18, 282, 24],⟨areaIndex (0,5,8),true,(1423/8000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 285, 275],⟨areaIndex (0,1,3),true,(78393/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 282, 256],⟨areaIndex (0,5,7),true,(2911/8000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 278, 272],⟨areaIndex (1,2,3),true,(35899/100000)⟩⟩, .regular ⟨.polynomial 35,[268, 9, 259],⟨areaIndex (2,4,9),true,(156611/500000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 16, 14, 274, 216],⟨areaIndex (1,2,7),true,(86501/500000)⟩⟩, .regular ⟨.polynomial 38,[2, 21, 15, 48, 217],⟨areaIndex (1,2,8),true,(34599/200000)⟩⟩,
   .regular ⟨.polynomial 39,[297, 18, 4, 16, 215],⟨areaIndex (0,2,5),true,(109441/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 269, 290, 278, 16],⟨areaIndex (0,3,5),true,(318777/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[279, 289, 20, 293, 278, 8, 10],⟨areaIndex (0,2,8),true,(132839/500000)⟩⟩, .regular ⟨.polynomial 42,[271, 3, 283, 52, 286, 274, 257],⟨areaIndex (2,5,8),true,(5687/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5687/40000)⟩, ⟨areaIndex (0,2,8),true,(132839/500000)⟩, ⟨areaIndex (0,3,5),true,(318777/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(109441/500000)⟩, ⟨areaIndex (1,2,8),true,(34599/200000)⟩, ⟨areaIndex (1,2,7),true,(86501/500000)⟩,
   ⟨areaIndex (2,4,9),true,(156611/500000)⟩, ⟨areaIndex (1,2,3),true,(35899/100000)⟩, ⟨areaIndex (0,5,7),true,(2911/8000)⟩,
   ⟨areaIndex (0,1,3),true,(78393/250000)⟩, ⟨areaIndex (0,5,8),true,(1423/8000)⟩, ⟨areaIndex (0,1,8),true,(31893/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[299, 265, 275, 8, 1, 215, 18],⟨areaIndex (0,4,8),true,(23751/125000)⟩⟩, .regular ⟨.polynomial 15,[39, 266, 281, 11, 297, 1, 252],⟨areaIndex (3,5,8),true,(255811/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 288, 282],⟨areaIndex (1,2,3),true,(179501/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 59, 268],⟨areaIndex (2,5,7),true,(21507/62500)⟩⟩,
   .regular ⟨.polynomial 26,[13],⟨areaIndex (0,3,4),false,(171607/250000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (1,2,5),true,(179501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[269, 286, 302, 21, 9, 228],⟨areaIndex (2,5,7),false,(485813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[270, 287, 303, 22, 9, 288],⟨areaIndex (3,5,7),true,(304371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[22, 63, 299, 7, 74, 14, 281],⟨areaIndex (2,8,9),true,(127223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[231, 1, 5, 289, 47, 12],⟨areaIndex (0,2,7),true,(145677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[232, 2, 6, 290, 272, 5, 303],⟨areaIndex (0,4,7),false,(652561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[233, 3, 7, 291, 8, 5],⟨areaIndex (1,2,7),true,(86507/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(86507/500000)⟩, ⟨areaIndex (0,4,7),false,(652561/1000000)⟩, ⟨areaIndex (0,2,7),true,(145677/500000)⟩,
   ⟨areaIndex (2,8,9),true,(127223/1000000)⟩, ⟨areaIndex (3,5,7),true,(304371/1000000)⟩, ⟨areaIndex (2,5,7),false,(485813/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(179501/500000)⟩, ⟨areaIndex (0,3,4),false,(171607/250000)⟩, ⟨areaIndex (2,5,7),true,(21507/62500)⟩,
   ⟨areaIndex (1,2,3),true,(179501/500000)⟩, ⟨areaIndex (3,5,8),true,(255811/1000000)⟩, ⟨areaIndex (0,4,8),true,(23751/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[234, 4, 8, 292, 234],⟨areaIndex (3,5,7),false,(7342/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[235, 11, 13, 66, 316, 22, 314],⟨areaIndex (0,1,8),true,(5103/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[232, 69, 70, 289, 17, 307, 22],⟨areaIndex (0,5,8),true,(177939/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 310, 300],⟨areaIndex (0,1,3),true,(12543/40000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 307, 281],⟨areaIndex (0,5,7),true,(363939/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 303, 297],⟨areaIndex (1,2,3),true,(179507/500000)⟩⟩,
   .regular ⟨.polynomial 35,[293, 9, 284],⟨areaIndex (2,4,9),true,(313223/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 15, 13, 299, 241],⟨areaIndex (1,2,7),true,(86509/500000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 20, 14, 73, 242],⟨areaIndex (1,2,8),true,(21627/125000)⟩⟩, .regular ⟨.polynomial 39,[322, 17, 4, 15, 240],⟨areaIndex (0,2,5),true,(27367/125000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 294, 315, 303, 41],⟨areaIndex (0,3,5),true,(159397/500000)⟩⟩, .regular ⟨.polynomial 41,[304, 314, 19, 318, 303, 8, 10],⟨areaIndex (0,2,8),true,(53139/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(53139/200000)⟩, ⟨areaIndex (0,3,5),true,(159397/500000)⟩, ⟨areaIndex (0,2,5),true,(27367/125000)⟩,
   ⟨areaIndex (1,2,8),true,(21627/125000)⟩, ⟨areaIndex (1,2,7),true,(86509/500000)⟩, ⟨areaIndex (2,4,9),true,(313223/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(179507/500000)⟩, ⟨areaIndex (0,5,7),true,(363939/1000000)⟩, ⟨areaIndex (0,1,3),true,(12543/40000)⟩,
   ⟨areaIndex (0,5,8),true,(177939/1000000)⟩, ⟨areaIndex (0,1,8),true,(5103/40000)⟩, ⟨areaIndex (3,5,7),false,(7342/15625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[296, 3, 308, 77, 311, 299, 282],⟨areaIndex (2,5,8),true,(142177/1000000)⟩⟩, .regular ⟨.polynomial 43,[324, 290, 300, 8, 1, 240, 18],⟨areaIndex (0,4,8),true,(19003/100000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 312, 306],⟨areaIndex (1,2,3),true,(179509/500000)⟩⟩, .regular ⟨.polynomial 25,[2, 83, 292],⟨areaIndex (2,5,7),true,(172057/500000)⟩⟩,
   .regular ⟨.polynomial 26,[12],⟨areaIndex (0,3,4),false,(27457/40000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (1,2,5),true,(179509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[293, 310, 326, 20, 7, 311],⟨areaIndex (3,5,7),true,(304373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[20, 86, 322, 5, 97, 12, 304],⟨areaIndex (2,8,9),true,(15903/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[254, 1, 4, 312, 5, 2],⟨areaIndex (1,2,7),true,(86511/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[251, 88, 89, 308, 11, 326, 16],⟨areaIndex (0,5,8),true,(35593/200000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 325, 299],⟨areaIndex (0,5,7),true,(72793/200000)⟩⟩, .regular ⟨.polynomial 34,[2, 321, 315],⟨areaIndex (1,2,3),true,(179511/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(179511/500000)⟩, ⟨areaIndex (0,5,7),true,(72793/200000)⟩, ⟨areaIndex (0,5,8),true,(35593/200000)⟩,
   ⟨areaIndex (1,2,7),true,(86511/500000)⟩, ⟨areaIndex (2,8,9),true,(15903/125000)⟩, ⟨areaIndex (3,5,7),true,(304373/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(179509/500000)⟩, ⟨areaIndex (0,3,4),false,(27457/40000)⟩, ⟨areaIndex (2,5,7),true,(172057/500000)⟩,
   ⟨areaIndex (1,2,3),true,(179509/500000)⟩, ⟨areaIndex (0,4,8),true,(19003/100000)⟩, ⟨areaIndex (2,5,8),true,(142177/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 35,[311, 4, 302],⟨areaIndex (2,4,9),true,(39153/125000)⟩⟩, .regular ⟨.polynomial 38,[1, 12, 7, 90, 259],⟨areaIndex (1,2,8),true,(173023/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 260, 76, 310, 75],⟨areaIndex (0,3,5),false,(199723/250000)⟩⟩, .regular ⟨.polynomial 42,[311, 1, 323, 92, 326, 314, 297],⟨areaIndex (2,5,8),true,(71089/500000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 96, 305],⟨areaIndex (2,5,7),true,(68823/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[263, 10, 0, 321, 263],⟨areaIndex (3,5,7),false,(93977/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(93977/200000)⟩, ⟨areaIndex (2,5,7),true,(68823/200000)⟩, ⟨areaIndex (2,5,8),true,(71089/500000)⟩,
   ⟨areaIndex (0,3,5),false,(199723/250000)⟩, ⟨areaIndex (1,2,8),true,(173023/1000000)⟩, ⟨areaIndex (2,4,9),true,(39153/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(199723/250000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(72793/200000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(696803/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(29889/100000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(39153/125000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(93977/200000)⟩,
   ⟨areaIndex (3,5,8),false,(458397/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmStage1
