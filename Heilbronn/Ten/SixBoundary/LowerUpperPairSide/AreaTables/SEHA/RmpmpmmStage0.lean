module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((60083/500000),(397021/500000)), ((21133/200000),(645551/1000000)), ((4883/20000),(434453/500000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,9),false,(157292265657/200000000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(21139/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(37522456427/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (157292265657/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (37522456427/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 3 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 1 3 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 3 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 9 1 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 7 2 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,4,7) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,4,9) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 3 1 4 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 4 0 3 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 7 0 1 3 4

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,3,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 3 2 4 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 3 0 7 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 8 2 3 4 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,3,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,4,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 0 3 2 4 5 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,2,3) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,3,4) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 7 9 1 2 3 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 37, 21],⟨areaIndex (1,4,7),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 22],⟨areaIndex (2,4,7),false,(683539/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 32, 22],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 3,[61, 35, 57, 44, 12],⟨areaIndex (1,2,4),true,(46501/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 32, 44, 36, 5],⟨areaIndex (1,2,3),true,(93063/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 42, 55, 44, 15],⟨areaIndex (3,4,7),true,(110489/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 43, 56, 44, 16],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 21, 32, 1, 5],⟨areaIndex (3,4,8),true,(6841/62500)⟩⟩,
   .regular ⟨.polynomial 8,[35, 44, 23, 3, 33, 46, 14],⟨areaIndex (2,5,8),true,(114821/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 43, 21, 48, 28, 44, 8],⟨areaIndex (3,5,8),true,(59753/500000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 36, 47, 64, 60, 6, 14],⟨areaIndex (0,1,7),true,(29883/250000)⟩⟩, .regular ⟨.polynomial 11,[49, 36, 1, 7, 47, 38, 15],⟨areaIndex (1,5,8),true,(3023/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(3023/25000)⟩, ⟨areaIndex (0,1,7),true,(29883/250000)⟩, ⟨areaIndex (3,5,8),true,(59753/500000)⟩,
   ⟨areaIndex (2,5,8),true,(114821/1000000)⟩, ⟨areaIndex (3,4,8),true,(6841/62500)⟩, ⟨areaIndex (3,5,7),true,(110489/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(110489/1000000)⟩, ⟨areaIndex (1,2,3),true,(93063/1000000)⟩, ⟨areaIndex (1,2,4),true,(46501/500000)⟩,
   ⟨areaIndex (2,5,7),false,(194851/250000)⟩, ⟨areaIndex (2,4,7),false,(683539/1000000)⟩, ⟨areaIndex (1,4,7),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 37, 24, 44, 31, 39, 10],⟨areaIndex (3,5,8),true,(30959/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 53, 47, 41, 49, 37, 19],⟨areaIndex (2,8,9),true,(54047/500000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 26, 39, 7, 43, 30, 11],⟨areaIndex (3,4,8),true,(32321/250000)⟩⟩, .regular ⟨.polynomial 15,[4, 65, 52],⟨areaIndex (0,1,3),true,(76383/250000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 62, 1],⟨areaIndex (0,3,4),true,(78821/250000)⟩⟩, .regular ⟨.polynomial 17,[66, 61, 4],⟨areaIndex (0,3,5),true,(77459/250000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 4, 31],⟨areaIndex (2,4,9),true,(147047/500000)⟩⟩, .regular ⟨.polynomial 19,[10, 42, 31],⟨areaIndex (2,5,7),true,(300821/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,1,3),false,(171179/250000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,3,4),false,(173617/250000)⟩⟩,
   .regular ⟨.polynomial 21,[61],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 22,[18],⟨areaIndex (1,2,5),true,(93063/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(93063/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(173617/250000)⟩,
   ⟨areaIndex (0,1,3),false,(171179/250000)⟩, ⟨areaIndex (2,5,7),true,(300821/1000000)⟩, ⟨areaIndex (2,4,9),true,(147047/500000)⟩,
   ⟨areaIndex (0,3,5),true,(77459/250000)⟩, ⟨areaIndex (0,3,4),true,(78821/250000)⟩, ⟨areaIndex (0,1,3),true,(76383/250000)⟩,
   ⟨areaIndex (3,4,8),true,(32321/250000)⟩, ⟨areaIndex (2,8,9),true,(54047/500000)⟩, ⟨areaIndex (3,5,8),true,(30959/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 63, 76, 15, 81, 31],⟨areaIndex (1,5,7),false,(177141/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[6, 64, 77, 16, 81, 23, 31],⟨areaIndex (2,4,7),false,(595219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 65, 78, 17, 81, 4, 3],⟨areaIndex (2,5,7),false,(317673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 66, 79, 18, 12, 68],⟨areaIndex (3,4,7),true,(137083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 67, 80, 19, 12, 68],⟨areaIndex (3,5,7),true,(136343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[39, 18, 75, 80, 89, 26, 7],⟨areaIndex (1,2,8),true,(93013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[38, 17, 66, 68, 72, 60, 13],⟨areaIndex (2,8,9),true,(19467/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 45, 66, 21, 72, 55, 3],⟨areaIndex (3,4,8),true,(35881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[38, 0, 59, 63, 29, 40],⟨areaIndex (1,3,8),false,(594941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[39, 1, 60, 64, 31, 74],⟨areaIndex (1,4,8),true,(93413/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(93413/1000000)⟩, ⟨areaIndex (1,3,8),false,(594941/1000000)⟩, ⟨areaIndex (3,4,8),true,(35881/200000)⟩,
   ⟨areaIndex (2,8,9),true,(19467/125000)⟩, ⟨areaIndex (1,2,8),true,(93013/1000000)⟩, ⟨areaIndex (3,5,7),true,(136343/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(137083/1000000)⟩, ⟨areaIndex (2,5,7),false,(317673/500000)⟩, ⟨areaIndex (2,4,7),false,(595219/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(177141/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[40, 2, 61, 65, 12, 74, 71],⟨areaIndex (1,5,8),true,(40347/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[41, 3, 62, 66, 39, 37],⟨areaIndex (3,8,9),false,(578577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 7, 18, 68, 96, 22, 93],⟨areaIndex (0,1,7),true,(163489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 53, 62, 64, 92, 86, 84],⟨areaIndex (0,5,8),true,(122061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 52, 63, 31, 72, 62, 10],⟨areaIndex (3,4,8),true,(188939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 53, 64, 32, 72, 10],⟨areaIndex (3,5,8),true,(5049/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 53, 60, 61, 37, 10, 82],⟨areaIndex (1,2,7),true,(23253/250000)⟩⟩, .regular ⟨.polynomial 24,[4, 93, 80],⟨areaIndex (0,1,3),true,(349489/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[93, 90, 3],⟨areaIndex (0,3,4),true,(374939/1000000)⟩⟩, .regular ⟨.polynomial 26,[94, 5, 3],⟨areaIndex (0,3,5),true,(170643/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 89, 58],⟨areaIndex (0,5,7),true,(308061/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 80, 61],⟨areaIndex (1,4,7),true,(279413/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(279413/1000000)⟩, ⟨areaIndex (0,5,7),true,(308061/1000000)⟩, ⟨areaIndex (0,3,5),true,(170643/500000)⟩,
   ⟨areaIndex (0,3,4),true,(374939/1000000)⟩, ⟨areaIndex (0,1,3),true,(349489/1000000)⟩, ⟨areaIndex (1,2,7),true,(23253/250000)⟩,
   ⟨areaIndex (3,5,8),true,(5049/40000)⟩, ⟨areaIndex (3,4,8),true,(188939/1000000)⟩, ⟨areaIndex (0,5,8),true,(122061/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(163489/1000000)⟩, ⟨areaIndex (3,8,9),false,(578577/1000000)⟩, ⟨areaIndex (1,5,8),true,(40347/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[73, 15, 61],⟨areaIndex (2,4,9),true,(42717/125000)⟩⟩, .regular ⟨.polynomial 30,[107, 88, 105, 44, 28],⟨areaIndex (1,2,4),true,(54313/500000)⟩⟩,
   .regular ⟨.polynomial 31,[108, 88, 105, 45, 29],⟨areaIndex (1,2,5),true,(106901/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 79, 91, 83, 52],⟨areaIndex (1,2,3),true,(94911/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 89, 102, 90, 31],⟨areaIndex (3,5,7),true,(28123/200000)⟩⟩, .regular ⟨.polynomial 32,[107, 75, 100, 85, 31],⟨areaIndex (2,4,5),true,(118061/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 13, 93, 79, 58],⟨areaIndex (1,4,8),true,(24457/250000)⟩⟩, .regular ⟨.polynomial 34,[7, 104, 69, 11, 0, 105, 33],⟨areaIndex (1,7,8),true,(2433/25000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 92, 71, 4, 81, 94, 62],⟨areaIndex (2,5,8),true,(118871/1000000)⟩⟩, .regular ⟨.polynomial 35,[106, 8, 74, 111, 105, 82, 61],⟨areaIndex (0,8,9),true,(63293/500000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 83, 70, 90, 77, 4, 30],⟨areaIndex (3,5,8),true,(2977/20000)⟩⟩, .regular ⟨.polynomial 36,[15, 85, 14, 16, 115, 89, 65],⟨areaIndex (0,2,7),true,(79509/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(79509/500000)⟩, ⟨areaIndex (3,5,8),true,(2977/20000)⟩, ⟨areaIndex (0,8,9),true,(63293/500000)⟩,
   ⟨areaIndex (2,5,8),true,(118871/1000000)⟩, ⟨areaIndex (1,7,8),true,(2433/25000)⟩, ⟨areaIndex (1,4,8),true,(24457/250000)⟩,
   ⟨areaIndex (2,4,5),true,(118061/1000000)⟩, ⟨areaIndex (3,5,7),true,(28123/200000)⟩, ⟨areaIndex (1,2,3),true,(94911/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(106901/1000000)⟩, ⟨areaIndex (1,2,4),true,(54313/500000)⟩, ⟨areaIndex (2,4,9),true,(42717/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[8, 75, 98, 85, 9, 19, 35],⟨areaIndex (1,4,8),true,(2579/25000)⟩⟩, .regular ⟨.polynomial 38,[1, 111, 91],⟨areaIndex (0,2,3),true,(172509/500000)⟩⟩,
   .regular ⟨.polynomial 17,[111, 22, 3],⟨areaIndex (0,3,5),true,(363911/1000000)⟩⟩, .regular ⟨.polynomial 39,[100, 7, 82],⟨areaIndex (1,3,8),true,(7083/25000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 8, 78],⟨areaIndex (1,4,7),true,(7337/25000)⟩⟩, .regular ⟨.polynomial 19,[8, 88, 77],⟨areaIndex (2,5,7),true,(304871/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (0,1,3),false,(625061/1000000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (0,3,4),false,(650511/1000000)⟩⟩,
   .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [21, 39] ⟨areaIndex (0,2,5),true,(1824/15625)⟩, .support 42 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [86, 34] ⟨areaIndex (1,3,9),true,(116743/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[3, 107, 120, 31, 47, 2],⟨areaIndex (0,4,7),false,(502467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 108, 121, 32, 126, 76],⟨areaIndex (1,5,7),false,(85211/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(85211/125000)⟩, ⟨areaIndex (0,4,7),false,(502467/1000000)⟩, ⟨areaIndex (1,3,9),true,(116743/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(1824/15625)⟩, ⟨areaIndex (0,3,4),false,(650511/1000000)⟩, ⟨areaIndex (0,1,3),false,(625061/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(304871/1000000)⟩, ⟨areaIndex (1,4,7),true,(7337/25000)⟩, ⟨areaIndex (1,3,8),true,(7083/25000)⟩,
   ⟨areaIndex (0,3,5),true,(363911/1000000)⟩, ⟨areaIndex (0,2,3),true,(172509/500000)⟩, ⟨areaIndex (1,4,8),true,(2579/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[5, 109, 122, 33, 126, 22, 76],⟨areaIndex (2,4,7),false,(283357/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 110, 123, 34, 4, 22, 48],⟨areaIndex (2,5,7),false,(60383/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 111, 124, 35, 29, 113],⟨areaIndex (3,4,7),true,(79521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 112, 125, 36, 12, 113],⟨areaIndex (3,5,7),true,(157401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[83, 94, 118, 126, 134, 24, 116],⟨areaIndex (1,2,7),true,(3729/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[6, 91, 120, 123, 135, 27, 0],⟨areaIndex (1,2,8),true,(95933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[84, 37, 17, 14, 118, 106, 29],⟨areaIndex (2,8,9),true,(859/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 91, 23, 42, 118, 101, 4],⟨areaIndex (3,4,8),true,(190627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[84, 0, 105, 109, 28, 86],⟨areaIndex (1,3,8),false,(581793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[85, 1, 106, 110, 83, 81],⟨areaIndex (3,8,9),false,(72/125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[57, 6, 16, 112, 140, 38, 137],⟨areaIndex (0,1,7),true,(179213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[10, 97, 106, 108, 14, 130, 36],⟨areaIndex (0,5,8),true,(132187/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(132187/1000000)⟩, ⟨areaIndex (0,1,7),true,(179213/1000000)⟩, ⟨areaIndex (3,8,9),false,(72/125)⟩,
   ⟨areaIndex (1,3,8),false,(581793/1000000)⟩, ⟨areaIndex (3,4,8),true,(190627/1000000)⟩, ⟨areaIndex (2,8,9),true,(859/5000)⟩,
   ⟨areaIndex (1,2,8),true,(95933/1000000)⟩, ⟨areaIndex (1,2,7),true,(3729/40000)⟩, ⟨areaIndex (3,5,7),true,(157401/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(79521/500000)⟩, ⟨areaIndex (2,5,7),false,(60383/100000)⟩, ⟨areaIndex (2,4,7),false,(283357/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 96, 107, 27, 116, 106, 9],⟨areaIndex (3,4,8),true,(39713/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 96, 103, 104, 33, 7, 125],⟨areaIndex (1,2,7),true,(46891/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 136, 123],⟨areaIndex (0,1,3),true,(365213/1000000)⟩⟩, .regular ⟨.polynomial 25,[136, 133, 2],⟨areaIndex (0,3,4),true,(76913/200000)⟩⟩,
   .regular ⟨.polynomial 26,[137, 4, 29],⟨areaIndex (0,3,5),true,(374037/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 132, 101],⟨areaIndex (0,5,7),true,(318187/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[115, 11, 103],⟨areaIndex (2,4,9),true,(1789/5000)⟩⟩, .regular ⟨.polynomial 30,[149, 130, 147, 39, 24],⟨areaIndex (1,2,4),true,(59653/500000)⟩⟩,
   .regular ⟨.polynomial 31,[150, 130, 147, 40, 25],⟨areaIndex (1,2,5),true,(58689/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 121, 133, 125, 94],⟨areaIndex (1,2,3),true,(48087/500000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 131, 144, 132, 27],⟨areaIndex (3,5,7),true,(39727/250000)⟩⟩, .regular ⟨.polynomial 43,[151, 117, 142, 134, 27],⟨areaIndex (1,4,5),true,(14291/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(14291/125000)⟩, ⟨areaIndex (3,5,7),true,(39727/250000)⟩, ⟨areaIndex (1,2,3),true,(48087/500000)⟩,
   ⟨areaIndex (1,2,5),true,(58689/500000)⟩, ⟨areaIndex (1,2,4),true,(59653/500000)⟩, ⟨areaIndex (2,4,9),true,(1789/5000)⟩,
   ⟨areaIndex (0,5,7),true,(318187/1000000)⟩, ⟨areaIndex (0,3,5),true,(374037/1000000)⟩, ⟨areaIndex (0,3,4),true,(76913/200000)⟩,
   ⟨areaIndex (0,1,3),true,(365213/1000000)⟩, ⟨areaIndex (1,2,7),true,(46891/500000)⟩, ⟨areaIndex (3,4,8),true,(39713/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[150, 118, 143, 128, 28],⟨areaIndex (2,4,5),true,(126039/1000000)⟩⟩, .regular ⟨.polynomial 34,[32, 146, 111, 10, 36, 147, 29],⟨areaIndex (1,7,8),true,(108917/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[124, 147, 112, 36, 123, 148, 30],⟨areaIndex (2,7,8),true,(25627/250000)⟩⟩, .regular ⟨.polynomial 45,[142, 29, 110, 12, 41, 136, 18],⟨areaIndex (0,7,9),true,(3891/40000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 36, 115, 6, 125, 138, 106],⟨areaIndex (2,5,8),true,(122101/1000000)⟩⟩, .regular ⟨.polynomial 35,[150, 10, 118, 155, 149, 126, 105],⟨areaIndex (0,8,9),true,(25661/200000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 127, 114, 134, 121, 5, 29],⟨areaIndex (3,5,8),true,(160649/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 129, 15, 17, 159, 133, 109],⟨areaIndex (0,2,7),true,(20657/125000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 119, 15, 129, 35, 19, 79],⟨areaIndex (0,4,8),true,(19857/200000)⟩⟩, .regular ⟨.polynomial 37,[11, 120, 143, 130, 12, 20, 80],⟨areaIndex (1,4,8),true,(53359/500000)⟩⟩,
   .regular ⟨.polynomial 47,[138, 118, 128, 7, 9, 125, 81],⟨areaIndex (4,7,8),true,(47297/500000)⟩⟩, .regular ⟨.polynomial 38,[3, 157, 137],⟨areaIndex (0,2,3),true,(43907/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(43907/125000)⟩, ⟨areaIndex (4,7,8),true,(47297/500000)⟩, ⟨areaIndex (1,4,8),true,(53359/500000)⟩,
   ⟨areaIndex (0,4,8),true,(19857/200000)⟩, ⟨areaIndex (0,2,7),true,(20657/125000)⟩, ⟨areaIndex (3,5,8),true,(160649/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(25661/200000)⟩, ⟨areaIndex (2,5,8),true,(122101/1000000)⟩, ⟨areaIndex (0,7,9),true,(3891/40000)⟩,
   ⟨areaIndex (2,7,8),true,(25627/250000)⟩, ⟨areaIndex (1,7,8),true,(108917/1000000)⟩, ⟨areaIndex (2,4,5),true,(126039/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[157, 3, 23],⟨areaIndex (0,3,4),true,(7817/20000)⟩⟩, .regular ⟨.polynomial 17,[158, 25, 6],⟨areaIndex (0,3,5),true,(96459/250000)⟩⟩,
   .regular ⟨.polynomial 48,[160, 10, 128],⟨areaIndex (0,3,9),true,(11331/40000)⟩⟩, .regular ⟨.polynomial 39,[148, 13, 130],⟨areaIndex (1,3,8),true,(294917/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 14, 5],⟨areaIndex (1,4,7),true,(310229/1000000)⟩⟩, .regular ⟨.polynomial 49,[143, 14, 132],⟨areaIndex (2,3,8),true,(72127/250000)⟩⟩,
   .regular ⟨.polynomial 50,[139, 15, 7],⟨areaIndex (2,4,7),true,(145051/500000)⟩⟩, .regular ⟨.polynomial 19,[14, 16, 127],⟨areaIndex (2,5,7),true,(317609/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(12183/20000)⟩⟩, .regular ⟨.polynomial 20,[30],⟨areaIndex (0,3,4),false,(634787/1000000)⟩⟩,
   .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [28, 44] ⟨areaIndex (0,2,5),true,(1043/8000)⟩, .support 42 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [136, 38] ⟨areaIndex (1,3,9),true,(120329/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(120329/1000000)⟩, ⟨areaIndex (0,2,5),true,(1043/8000)⟩, ⟨areaIndex (0,3,4),false,(634787/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(12183/20000)⟩, ⟨areaIndex (2,5,7),true,(317609/1000000)⟩, ⟨areaIndex (2,4,7),true,(145051/500000)⟩,
   ⟨areaIndex (2,3,8),true,(72127/250000)⟩, ⟨areaIndex (1,4,7),true,(310229/1000000)⟩, ⟨areaIndex (1,3,8),true,(294917/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(11331/40000)⟩, ⟨areaIndex (0,3,5),true,(96459/250000)⟩, ⟨areaIndex (0,3,4),true,(7817/20000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[3, 157, 170, 37, 97, 2],⟨areaIndex (0,4,7),false,(487677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[4, 158, 171, 38, 175, 29, 125],⟨areaIndex (2,4,7),false,(557173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 159, 172, 39, 3, 29, 97],⟨areaIndex (2,5,7),false,(592229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 160, 173, 40, 14, 162],⟨areaIndex (3,4,7),true,(53/320)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 161, 174, 41, 14, 162],⟨areaIndex (3,5,7),true,(8243/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 18, 168, 20, 183, 33, 39],⟨areaIndex (1,2,8),true,(3927/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[132, 41, 20, 14, 166, 154, 35],⟨areaIndex (2,8,9),true,(180323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[131, 42, 152, 13, 33, 133],⟨areaIndex (1,3,8),false,(286237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[132, 43, 153, 14, 130, 128],⟨areaIndex (3,8,9),false,(574177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[104, 4, 13, 159, 187, 42, 184],⟨areaIndex (0,1,7),true,(94161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[8, 23, 31, 155, 11, 177, 40],⟨areaIndex (0,5,8),true,(34233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 143, 32, 30, 163, 153, 7],⟨areaIndex (3,4,8),true,(4047/20000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(4047/20000)⟩, ⟨areaIndex (0,5,8),true,(34233/250000)⟩, ⟨areaIndex (0,1,7),true,(94161/500000)⟩,
   ⟨areaIndex (3,8,9),false,(574177/1000000)⟩, ⟨areaIndex (1,3,8),false,(286237/500000)⟩, ⟨areaIndex (2,8,9),true,(180323/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(3927/40000)⟩, ⟨areaIndex (3,5,7),true,(8243/50000)⟩, ⟨areaIndex (3,4,7),true,(53/320)⟩,
   ⟨areaIndex (2,5,7),false,(592229/1000000)⟩, ⟨areaIndex (2,4,7),false,(557173/1000000)⟩, ⟨areaIndex (0,4,7),false,(487677/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 143, 150, 151, 38, 6, 172],⟨areaIndex (1,2,7),true,(5897/62500)⟩⟩, .regular ⟨.polynomial 51,[152, 26],⟨areaIndex (1,3,4),true,(173611/250000)⟩⟩,
   .regular ⟨.polynomial 52,[153, 27],⟨areaIndex (2,3,4),true,(173611/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 185, 172],⟨areaIndex (0,1,3),true,(187161/500000)⟩⟩,
   .regular ⟨.polynomial 25,[185, 31, 4],⟨areaIndex (0,3,4),true,(78927/200000)⟩⟩, .regular ⟨.polynomial 26,[186, 6, 34],⟨areaIndex (0,3,5),true,(390581/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 181, 150],⟨areaIndex (0,5,7),true,(80733/250000)⟩⟩, .regular ⟨.polynomial 29,[164, 12, 152],⟨areaIndex (2,4,9),true,(366323/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[198, 6, 196, 46, 23],⟨areaIndex (1,2,4),true,(122709/1000000)⟩⟩, .regular ⟨.polynomial 31,[199, 179, 196, 47, 24],⟨areaIndex (1,2,5),true,(120637/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 46, 197, 8, 147],⟨areaIndex (0,1,4),true,(27111/250000)⟩⟩, .regular ⟨.polynomial 4,[2, 171, 183, 8, 144],⟨areaIndex (1,2,3),true,(96629/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(96629/1000000)⟩, ⟨areaIndex (0,1,4),true,(27111/250000)⟩, ⟨areaIndex (1,2,5),true,(120637/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(122709/1000000)⟩, ⟨areaIndex (2,4,9),true,(366323/1000000)⟩, ⟨areaIndex (0,5,7),true,(80733/250000)⟩,
   ⟨areaIndex (0,3,5),true,(390581/1000000)⟩, ⟨areaIndex (0,3,4),true,(78927/200000)⟩, ⟨areaIndex (0,1,3),true,(187161/500000)⟩,
   ⟨areaIndex (2,3,4),true,(173611/250000)⟩, ⟨areaIndex (1,3,4),true,(173611/250000)⟩, ⟨areaIndex (1,2,7),true,(5897/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[6, 181, 194, 182, 27],⟨areaIndex (3,5,7),true,(10349/62500)⟩⟩, .regular ⟨.polynomial 43,[2, 167, 192, 11, 27],⟨areaIndex (1,4,5),true,(117627/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[200, 168, 193, 11, 28],⟨areaIndex (2,4,5),true,(64613/500000)⟩⟩, .regular ⟨.polynomial 34,[34, 196, 40, 11, 41, 197, 29],⟨areaIndex (1,7,8),true,(23373/200000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 197, 163, 40, 173, 10, 30],⟨areaIndex (2,5,8),true,(25523/200000)⟩⟩, .regular ⟨.polynomial 44,[34, 198, 42, 41, 174, 199, 31],⟨areaIndex (2,7,8),true,(108469/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[193, 30, 161, 14, 48, 187, 22],⟨areaIndex (0,7,9),true,(253/2500)⟩⟩, .regular ⟨.polynomial 35,[200, 11, 168, 205, 40, 176, 155],⟨areaIndex (0,8,9),true,(129673/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 177, 164, 17, 171, 5, 30],⟨areaIndex (3,5,8),true,(516/3125)⟩⟩, .regular ⟨.polynomial 36,[17, 38, 16, 20, 10, 183, 159],⟨areaIndex (0,2,7),true,(87169/500000)⟩⟩,
   .regular ⟨.polynomial 46,[46, 169, 16, 179, 35, 22, 129],⟨areaIndex (0,4,8),true,(105151/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 170, 193, 180, 13, 23, 130],⟨areaIndex (1,4,8),true,(107981/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(107981/1000000)⟩, ⟨areaIndex (0,4,8),true,(105151/1000000)⟩, ⟨areaIndex (0,2,7),true,(87169/500000)⟩,
   ⟨areaIndex (3,5,8),true,(516/3125)⟩, ⟨areaIndex (0,8,9),true,(129673/1000000)⟩, ⟨areaIndex (0,7,9),true,(253/2500)⟩,
   ⟨areaIndex (2,7,8),true,(108469/1000000)⟩, ⟨areaIndex (2,5,8),true,(25523/200000)⟩, ⟨areaIndex (1,7,8),true,(23373/200000)⟩,
   ⟨areaIndex (2,4,5),true,(64613/500000)⟩, ⟨areaIndex (1,4,5),true,(117627/1000000)⟩, ⟨areaIndex (3,5,7),true,(10349/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[21, 168, 178, 6, 9, 175, 131],⟨areaIndex (4,7,8),true,(95577/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 207, 187],⟨areaIndex (0,2,3),true,(180169/500000)⟩⟩,
   .regular ⟨.polynomial 16,[207, 3, 26],⟨areaIndex (0,3,4),true,(400501/1000000)⟩⟩, .regular ⟨.polynomial 17,[208, 28, 6],⟨areaIndex (0,3,5),true,(98763/250000)⟩⟩,
   .regular ⟨.polynomial 48,[210, 9, 178],⟨areaIndex (0,3,9),true,(359/1250)⟩⟩, .regular ⟨.polynomial 39,[198, 13, 180],⟨areaIndex (1,3,8),true,(60573/200000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 14, 5],⟨areaIndex (1,4,7),true,(320423/1000000)⟩⟩, .regular ⟨.polynomial 49,[193, 13, 182],⟨areaIndex (2,3,8),true,(294469/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[189, 14, 7],⟨areaIndex (2,4,7),true,(148523/500000)⟩⟩, .regular ⟨.polynomial 19,[16, 15, 177],⟨areaIndex (2,5,7),true,(82271/250000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(599499/1000000)⟩⟩, .regular ⟨.polynomial 20,[31],⟨areaIndex (0,3,4),false,(312839/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(312839/500000)⟩, ⟨areaIndex (0,1,3),false,(599499/1000000)⟩, ⟨areaIndex (2,5,7),true,(82271/250000)⟩,
   ⟨areaIndex (2,4,7),true,(148523/500000)⟩, ⟨areaIndex (2,3,8),true,(294469/1000000)⟩, ⟨areaIndex (1,4,7),true,(320423/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(60573/200000)⟩, ⟨areaIndex (0,3,9),true,(359/1250)⟩, ⟨areaIndex (0,3,5),true,(98763/250000)⟩,
   ⟨areaIndex (0,3,4),true,(400501/1000000)⟩, ⟨areaIndex (0,2,3),true,(180169/500000)⟩, ⟨areaIndex (4,7,8),true,(95577/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[34],⟨areaIndex (0,1,4),false,(76389/250000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (1,3,4),false,(222889/250000)⟩⟩,
   .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [31, 47] ⟨areaIndex (0,2,5),true,(67991/500000)⟩, .support 42 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [188, 43] ⟨areaIndex (1,3,9),true,(12287/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 209, 222, 42, 3, 4],⟨areaIndex (0,4,7),false,(478957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[6, 210, 223, 43, 227, 32, 177],⟨areaIndex (2,4,7),false,(551617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[7, 211, 224, 44, 3, 32, 149],⟨areaIndex (2,5,7),false,(292893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 212, 225, 45, 16, 41],⟨areaIndex (3,4,7),true,(84929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 213, 226, 46, 16, 214],⟨areaIndex (3,5,7),true,(10559/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 20, 220, 22, 235, 36, 44],⟨areaIndex (1,2,8),true,(19813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[8, 46, 22, 16, 218, 206, 38],⟨areaIndex (2,8,9),true,(23231/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[183, 47, 204, 15, 35, 9],⟨areaIndex (1,3,8),false,(283121/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(283121/500000)⟩, ⟨areaIndex (2,8,9),true,(23231/125000)⟩, ⟨areaIndex (1,2,8),true,(19813/200000)⟩,
   ⟨areaIndex (3,5,7),true,(10559/62500)⟩, ⟨areaIndex (3,4,7),true,(84929/500000)⟩, ⟨areaIndex (2,5,7),false,(292893/500000)⟩,
   ⟨areaIndex (2,4,7),false,(551617/1000000)⟩, ⟨areaIndex (0,4,7),false,(478957/1000000)⟩, ⟨areaIndex (1,3,9),true,(12287/100000)⟩,
   ⟨areaIndex (0,2,5),true,(67991/500000)⟩, ⟨areaIndex (1,3,4),false,(222889/250000)⟩, ⟨areaIndex (0,1,4),false,(76389/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[184, 48, 205, 16, 182, 180],⟨areaIndex (3,8,9),false,(143327/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[156, 4, 15, 211, 239, 45, 236],⟨areaIndex (0,1,7),true,(195071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[8, 25, 32, 207, 11, 229, 43],⟨areaIndex (0,5,8),true,(34803/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 195, 33, 34, 48, 205, 7],⟨areaIndex (3,4,8),true,(205229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 195, 202, 203, 40, 6, 224],⟨areaIndex (1,2,7),true,(23643/250000)⟩⟩, .regular ⟨.polynomial 51,[204, 28],⟨areaIndex (1,3,4),true,(695427/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[205, 29],⟨areaIndex (2,3,4),true,(695427/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 237, 224],⟨areaIndex (0,1,3),true,(381071/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[237, 33, 4],⟨areaIndex (0,3,4),true,(20169/50000)⟩⟩, .regular ⟨.polynomial 26,[238, 6, 36],⟨areaIndex (0,3,5),true,(99333/250000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 233, 202],⟨areaIndex (0,5,7),true,(81303/250000)⟩⟩, .regular ⟨.polynomial 29,[216, 12, 204],⟨areaIndex (2,4,9),true,(46481/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(46481/125000)⟩, ⟨areaIndex (0,5,7),true,(81303/250000)⟩, ⟨areaIndex (0,3,5),true,(99333/250000)⟩,
   ⟨areaIndex (0,3,4),true,(20169/50000)⟩, ⟨areaIndex (0,1,3),true,(381071/1000000)⟩, ⟨areaIndex (2,3,4),true,(695427/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(695427/1000000)⟩, ⟨areaIndex (1,2,7),true,(23643/250000)⟩, ⟨areaIndex (3,4,8),true,(205229/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(34803/250000)⟩, ⟨areaIndex (0,1,7),true,(195071/1000000)⟩, ⟨areaIndex (3,8,9),false,(143327/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[250, 6, 49, 48, 25],⟨areaIndex (1,2,4),true,(1567/12500)⟩⟩, .regular ⟨.polynomial 31,[251, 231, 248, 49, 26],⟨areaIndex (1,2,5),true,(122649/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 48, 249, 8, 199],⟨areaIndex (0,1,4),true,(22117/200000)⟩⟩, .regular ⟨.polynomial 4,[2, 223, 235, 8, 196],⟨areaIndex (1,2,3),true,(97059/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 233, 246, 234, 29],⟨areaIndex (3,5,7),true,(169297/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 219, 244, 11, 29],⟨areaIndex (1,4,5),true,(29951/250000)⟩⟩,
   .regular ⟨.polynomial 32,[252, 220, 245, 11, 30],⟨areaIndex (2,4,5),true,(131253/1000000)⟩⟩, .regular ⟨.polynomial 34,[36, 248, 42, 11, 43, 249, 31],⟨areaIndex (1,7,8),true,(3809/31250)⟩⟩,
   .regular ⟨.polynomial 54,[1, 249, 215, 42, 225, 10, 32],⟨areaIndex (2,5,8),true,(4129/31250)⟩⟩, .regular ⟨.polynomial 44,[36, 250, 44, 43, 226, 251, 33],⟨areaIndex (2,7,8),true,(5651/50000)⟩⟩,
   .regular ⟨.polynomial 45,[245, 30, 213, 14, 50, 239, 22],⟨areaIndex (0,7,9),true,(20813/200000)⟩⟩, .regular ⟨.polynomial 35,[252, 11, 220, 257, 42, 228, 207],⟨areaIndex (0,8,9),true,(32671/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(32671/250000)⟩, ⟨areaIndex (0,7,9),true,(20813/200000)⟩, ⟨areaIndex (2,7,8),true,(5651/50000)⟩,
   ⟨areaIndex (2,5,8),true,(4129/31250)⟩, ⟨areaIndex (1,7,8),true,(3809/31250)⟩, ⟨areaIndex (2,4,5),true,(131253/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(29951/250000)⟩, ⟨areaIndex (3,5,7),true,(169297/1000000)⟩, ⟨areaIndex (1,2,3),true,(97059/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(22117/200000)⟩, ⟨areaIndex (1,2,5),true,(122649/1000000)⟩, ⟨areaIndex (1,2,4),true,(1567/12500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[7, 229, 216, 17, 223, 5, 30],⟨areaIndex (3,5,8),true,(41979/250000)⟩⟩, .regular ⟨.polynomial 36,[17, 40, 16, 20, 10, 235, 35],⟨areaIndex (0,2,7),true,(22661/125000)⟩⟩,
   .regular ⟨.polynomial 46,[48, 221, 16, 231, 35, 22, 181],⟨areaIndex (0,4,8),true,(108457/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 222, 245, 232, 13, 23, 182],⟨areaIndex (1,4,8),true,(108863/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 220, 230, 6, 9, 227, 183],⟨areaIndex (4,7,8),true,(3011/31250)⟩⟩, .regular ⟨.polynomial 38,[3, 259, 239],⟨areaIndex (0,2,3),true,(45911/125000)⟩⟩,
   .regular ⟨.polynomial 16,[259, 3, 26],⟨areaIndex (0,3,4),true,(203343/500000)⟩⟩, .regular ⟨.polynomial 17,[260, 28, 6],⟨areaIndex (0,3,5),true,(6252/15625)⟩⟩,
   .regular ⟨.polynomial 48,[262, 9, 230],⟨areaIndex (0,3,9),true,(58013/200000)⟩⟩, .regular ⟨.polynomial 39,[250, 13, 232],⟨areaIndex (1,3,8),true,(19243/62500)⟩⟩,
   .regular ⟨.polynomial 40,[6, 14, 5],⟨areaIndex (1,4,7),true,(327103/1000000)⟩⟩, .regular ⟨.polynomial 49,[245, 13, 234],⟨areaIndex (2,3,8),true,(14951/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(14951/50000)⟩, ⟨areaIndex (1,4,7),true,(327103/1000000)⟩, ⟨areaIndex (1,3,8),true,(19243/62500)⟩,
   ⟨areaIndex (0,3,9),true,(58013/200000)⟩, ⟨areaIndex (0,3,5),true,(6252/15625)⟩, ⟨areaIndex (0,3,4),true,(203343/500000)⟩,
   ⟨areaIndex (0,2,3),true,(45911/125000)⟩, ⟨areaIndex (4,7,8),true,(3011/31250)⟩, ⟨areaIndex (1,4,8),true,(108863/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(108457/1000000)⟩, ⟨areaIndex (0,2,7),true,(22661/125000)⟩, ⟨areaIndex (3,5,8),true,(41979/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[241, 14, 7],⟨areaIndex (2,4,7),true,(75593/250000)⟩⟩, .regular ⟨.polynomial 19,[16, 15, 229],⟨areaIndex (2,5,7),true,(84537/250000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(296657/500000)⟩⟩, .regular ⟨.polynomial 20,[31],⟨areaIndex (0,3,4),false,(618929/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[34],⟨areaIndex (0,1,4),false,(304573/1000000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (1,3,4),false,(177883/200000)⟩⟩,
   .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [31, 47] ⟨areaIndex (0,2,5),true,(13899/100000)⟩, .support 42 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [240, 43] ⟨areaIndex (1,3,9),true,(12457/100000)⟩,
   .regular ⟨.polynomial 55,[25],⟨areaIndex (2,3,4),false,(868747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 262, 275, 43, 4, 5],⟨areaIndex (0,4,7),false,(1477/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[7, 263, 276, 44, 280, 33, 1],⟨areaIndex (2,4,7),false,(34209/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 264, 277, 45, 4, 33, 202],⟨areaIndex (2,5,7),false,(581651/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(581651/1000000)⟩, ⟨areaIndex (2,4,7),false,(34209/62500)⟩, ⟨areaIndex (0,4,7),false,(1477/3125)⟩,
   ⟨areaIndex (2,3,4),false,(868747/1000000)⟩, ⟨areaIndex (1,3,9),true,(12457/100000)⟩, ⟨areaIndex (0,2,5),true,(13899/100000)⟩,
   ⟨areaIndex (1,3,4),false,(177883/200000)⟩, ⟨areaIndex (0,1,4),false,(304573/1000000)⟩, ⟨areaIndex (0,3,4),false,(618929/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(296657/500000)⟩, ⟨areaIndex (2,5,7),true,(84537/250000)⟩, ⟨areaIndex (2,4,7),true,(75593/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 265, 278, 46, 17, 42],⟨areaIndex (3,4,7),true,(10797/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 266, 279, 47, 17, 267],⟨areaIndex (3,5,7),true,(343/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 21, 273, 23, 288, 37, 45],⟨areaIndex (1,2,8),true,(6233/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 47, 23, 17, 271, 259, 39],⟨areaIndex (2,8,9),true,(23691/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 48, 257, 16, 36, 10],⟨areaIndex (1,3,8),false,(561163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[8, 49, 258, 17, 235, 233],⟨areaIndex (3,8,9),false,(71567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[209, 4, 16, 264, 292, 46, 289],⟨areaIndex (0,1,7),true,(100199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[8, 26, 33, 260, 12, 282, 44],⟨areaIndex (0,5,8),true,(140551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 248, 34, 35, 49, 258, 7],⟨areaIndex (3,4,8),true,(103719/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 248, 255, 256, 41, 6, 277],⟨areaIndex (1,2,7),true,(2961/31250)⟩⟩,
   .regular ⟨.polynomial 51,[257, 29],⟨areaIndex (1,3,4),true,(348101/500000)⟩⟩, .regular ⟨.polynomial 52,[258, 30],⟨areaIndex (2,3,4),true,(348101/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(348101/500000)⟩, ⟨areaIndex (1,3,4),true,(348101/500000)⟩, ⟨areaIndex (1,2,7),true,(2961/31250)⟩,
   ⟨areaIndex (3,4,8),true,(103719/500000)⟩, ⟨areaIndex (0,5,8),true,(140551/1000000)⟩, ⟨areaIndex (0,1,7),true,(100199/500000)⟩,
   ⟨areaIndex (3,8,9),false,(71567/125000)⟩, ⟨areaIndex (1,3,8),false,(561163/1000000)⟩, ⟨areaIndex (2,8,9),true,(23691/125000)⟩,
   ⟨areaIndex (1,2,8),true,(6233/62500)⟩, ⟨areaIndex (3,5,7),true,(343/2000)⟩, ⟨areaIndex (3,4,7),true,(10797/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[5, 290, 277],⟨areaIndex (0,1,3),true,(193199/500000)⟩⟩, .regular ⟨.polynomial 25,[290, 34, 4],⟨areaIndex (0,3,4),true,(81779/200000)⟩⟩,
   .regular ⟨.polynomial 26,[291, 6, 37],⟨areaIndex (0,3,5),true,(401467/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 286, 255],⟨areaIndex (0,5,7),true,(326551/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[269, 12, 257],⟨areaIndex (2,4,9),true,(46941/125000)⟩⟩, .regular ⟨.polynomial 30,[303, 6, 50, 49, 26],⟨areaIndex (1,2,4),true,(127217/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[304, 284, 301, 50, 27],⟨areaIndex (1,2,5),true,(24799/200000)⟩⟩, .regular ⟨.polynomial 53,[6, 49, 302, 8, 252],⟨areaIndex (0,1,4),true,(112141/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 276, 288, 8, 249],⟨areaIndex (1,2,3),true,(9737/100000)⟩⟩, .regular ⟨.polynomial 6,[6, 286, 299, 287, 30],⟨areaIndex (3,5,7),true,(17171/100000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 272, 297, 11, 30],⟨areaIndex (1,4,5),true,(121461/1000000)⟩⟩, .regular ⟨.polynomial 32,[305, 273, 298, 11, 31],⟨areaIndex (2,4,5),true,(132801/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(132801/1000000)⟩, ⟨areaIndex (1,4,5),true,(121461/1000000)⟩, ⟨areaIndex (3,5,7),true,(17171/100000)⟩,
   ⟨areaIndex (1,2,3),true,(9737/100000)⟩, ⟨areaIndex (0,1,4),true,(112141/1000000)⟩, ⟨areaIndex (1,2,5),true,(24799/200000)⟩,
   ⟨areaIndex (1,2,4),true,(127217/1000000)⟩, ⟨areaIndex (2,4,9),true,(46941/125000)⟩, ⟨areaIndex (0,5,7),true,(326551/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(401467/1000000)⟩, ⟨areaIndex (0,3,4),true,(81779/200000)⟩, ⟨areaIndex (0,1,3),true,(193199/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[37, 301, 43, 11, 44, 302, 32],⟨areaIndex (1,7,8),true,(6283/50000)⟩⟩, .regular ⟨.polynomial 54,[1, 302, 268, 43, 278, 10, 33],⟨areaIndex (2,5,8),true,(135467/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 303, 45, 44, 279, 304, 34],⟨areaIndex (2,7,8),true,(58293/500000)⟩⟩, .regular ⟨.polynomial 45,[298, 31, 266, 14, 51, 292, 22],⟨areaIndex (0,7,9),true,(106339/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[305, 11, 273, 310, 43, 281, 31],⟨areaIndex (0,8,9),true,(8219/62500)⟩⟩, .regular ⟨.polynomial 12,[7, 282, 269, 17, 276, 5, 30],⟨areaIndex (3,5,8),true,(10627/62500)⟩⟩,
   .regular ⟨.polynomial 36,[17, 41, 16, 20, 10, 288, 36],⟨areaIndex (0,2,7),true,(186649/1000000)⟩⟩, .regular ⟨.polynomial 46,[49, 274, 16, 284, 36, 22, 234],⟨areaIndex (0,4,8),true,(110613/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 275, 298, 285, 13, 23, 235],⟨areaIndex (1,4,8),true,(54751/500000)⟩⟩, .regular ⟨.polynomial 47,[21, 273, 283, 6, 9, 280, 236],⟨areaIndex (4,7,8),true,(24239/250000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 312, 292],⟨areaIndex (0,2,3),true,(372649/1000000)⟩⟩, .regular ⟨.polynomial 16,[312, 3, 26],⟨areaIndex (0,3,4),true,(411051/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(411051/1000000)⟩, ⟨areaIndex (0,2,3),true,(372649/1000000)⟩, ⟨areaIndex (4,7,8),true,(24239/250000)⟩,
   ⟨areaIndex (1,4,8),true,(54751/500000)⟩, ⟨areaIndex (0,4,8),true,(110613/1000000)⟩, ⟨areaIndex (0,2,7),true,(186649/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(10627/62500)⟩, ⟨areaIndex (0,8,9),true,(8219/62500)⟩, ⟨areaIndex (0,7,9),true,(106339/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(58293/500000)⟩, ⟨areaIndex (2,5,8),true,(135467/1000000)⟩, ⟨areaIndex (1,7,8),true,(6283/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 17,[313, 28, 6],⟨areaIndex (0,3,5),true,(403583/1000000)⟩⟩, .regular ⟨.polynomial 48,[315, 9, 283],⟨areaIndex (0,3,9),true,(292339/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[303, 13, 285],⟨areaIndex (1,3,8),true,(15583/50000)⟩⟩, .regular ⟨.polynomial 40,[6, 14, 5],⟨areaIndex (1,4,7),true,(166059/500000)⟩⟩,
   .regular ⟨.polynomial 49,[298, 13, 287],⟨areaIndex (2,3,8),true,(151293/500000)⟩⟩, .regular ⟨.polynomial 50,[294, 14, 7],⟨areaIndex (2,4,7),true,(153271/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 15, 282],⟨areaIndex (2,5,7),true,(345053/1000000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(588949/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (0,3,4),false,(306801/500000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (0,1,4),false,(151899/500000)⟩⟩,
   .regular ⟨.polynomial 21,[26],⟨areaIndex (1,3,4),false,(887859/1000000)⟩⟩, .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [31, 47] ⟨areaIndex (0,2,5),true,(70441/500000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(70441/500000)⟩, ⟨areaIndex (1,3,4),false,(887859/1000000)⟩, ⟨areaIndex (0,1,4),false,(151899/500000)⟩,
   ⟨areaIndex (0,3,4),false,(306801/500000)⟩, ⟨areaIndex (0,1,3),false,(588949/1000000)⟩, ⟨areaIndex (2,5,7),true,(345053/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(153271/500000)⟩, ⟨areaIndex (2,3,8),true,(151293/500000)⟩, ⟨areaIndex (1,4,7),true,(166059/500000)⟩,
   ⟨areaIndex (1,3,8),true,(15583/50000)⟩, ⟨areaIndex (0,3,9),true,(292339/1000000)⟩, ⟨areaIndex (0,3,5),true,(403583/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 42 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [293, 43] ⟨areaIndex (1,3,9),true,(25191/200000)⟩, .regular ⟨.polynomial 55,[25],⟨areaIndex (2,3,4),false,(867199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 315, 328, 43, 4, 5],⟨areaIndex (0,4,7),false,(467789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[7, 316, 329, 44, 333, 33, 1],⟨areaIndex (2,4,7),false,(543609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 317, 330, 45, 4, 33, 255],⟨areaIndex (2,5,7),false,(72341/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 318, 331, 46, 17, 42],⟨areaIndex (3,4,7),true,(43711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 319, 332, 47, 17, 320],⟨areaIndex (3,5,7),true,(173317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 21, 326, 23, 341, 37, 45],⟨areaIndex (1,2,8),true,(12527/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 47, 23, 17, 324, 312, 39],⟨areaIndex (2,8,9),true,(96087/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 48, 310, 16, 36, 10],⟨areaIndex (1,3,8),false,(556973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[8, 49, 311, 17, 288, 286],⟨areaIndex (3,8,9),false,(571811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[262, 4, 16, 317, 345, 46, 342],⟨areaIndex (0,1,7),true,(102309/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(102309/500000)⟩, ⟨areaIndex (3,8,9),false,(571811/1000000)⟩, ⟨areaIndex (1,3,8),false,(556973/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(96087/500000)⟩, ⟨areaIndex (1,2,8),true,(12527/125000)⟩, ⟨areaIndex (3,5,7),true,(173317/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(43711/250000)⟩, ⟨areaIndex (2,5,7),false,(72341/125000)⟩, ⟨areaIndex (2,4,7),false,(543609/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(467789/1000000)⟩, ⟨areaIndex (2,3,4),false,(867199/1000000)⟩, ⟨areaIndex (1,3,9),true,(25191/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[8, 26, 33, 313, 12, 335, 44],⟨areaIndex (0,5,8),true,(28299/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 301, 34, 35, 49, 311, 7],⟨areaIndex (3,4,8),true,(20909/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 301, 308, 309, 41, 6, 330],⟨areaIndex (1,2,7),true,(23721/250000)⟩⟩, .regular ⟨.polynomial 51,[310, 29],⟨areaIndex (1,3,4),true,(348403/500000)⟩⟩,
   .regular ⟨.polynomial 52,[311, 30],⟨areaIndex (2,3,4),true,(348403/500000)⟩⟩, .regular ⟨.polynomial 24,[5, 343, 330],⟨areaIndex (0,1,3),true,(195309/500000)⟩⟩,
   .regular ⟨.polynomial 25,[343, 34, 4],⟨areaIndex (0,3,4),true,(412703/1000000)⟩⟩, .regular ⟨.polynomial 26,[344, 6, 37],⟨areaIndex (0,3,5),true,(404527/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 339, 308],⟨areaIndex (0,5,7),true,(65499/200000)⟩⟩, .regular ⟨.polynomial 29,[322, 12, 310],⟨areaIndex (2,4,9),true,(189087/500000)⟩⟩,
   .regular ⟨.polynomial 30,[356, 6, 50, 49, 26],⟨areaIndex (1,2,4),true,(128571/1000000)⟩⟩, .regular ⟨.polynomial 31,[357, 337, 354, 50, 27],⟨areaIndex (1,2,5),true,(124963/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(124963/1000000)⟩, ⟨areaIndex (1,2,4),true,(128571/1000000)⟩, ⟨areaIndex (2,4,9),true,(189087/500000)⟩,
   ⟨areaIndex (0,5,7),true,(65499/200000)⟩, ⟨areaIndex (0,3,5),true,(404527/1000000)⟩, ⟨areaIndex (0,3,4),true,(412703/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(195309/500000)⟩, ⟨areaIndex (2,3,4),true,(348403/500000)⟩, ⟨areaIndex (1,3,4),true,(348403/500000)⟩,
   ⟨areaIndex (1,2,7),true,(23721/250000)⟩, ⟨areaIndex (3,4,8),true,(20909/100000)⟩, ⟨areaIndex (0,5,8),true,(28299/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[6, 49, 355, 8, 305],⟨areaIndex (0,1,4),true,(56681/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 329, 341, 8, 302],⟨areaIndex (1,2,3),true,(97601/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 339, 352, 340, 30],⟨areaIndex (3,5,7),true,(86733/500000)⟩⟩, .regular ⟨.polynomial 43,[2, 325, 350, 11, 30],⟨areaIndex (1,4,5),true,(15349/125000)⟩⟩,
   .regular ⟨.polynomial 32,[358, 326, 351, 11, 31],⟨areaIndex (2,4,5),true,(67023/500000)⟩⟩, .regular ⟨.polynomial 34,[37, 354, 43, 11, 44, 355, 32],⟨areaIndex (1,7,8),true,(25731/200000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 355, 321, 43, 331, 10, 33],⟨areaIndex (2,5,8),true,(34527/250000)⟩⟩, .regular ⟨.polynomial 44,[37, 356, 45, 44, 332, 357, 34],⟨areaIndex (2,7,8),true,(59719/500000)⟩⟩,
   .regular ⟨.polynomial 45,[351, 31, 319, 14, 51, 345, 22],⟨areaIndex (0,7,9),true,(108211/1000000)⟩⟩, .regular ⟨.polynomial 35,[358, 11, 326, 363, 43, 334, 31],⟨areaIndex (0,8,9),true,(66133/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 335, 322, 17, 329, 5, 30],⟨areaIndex (3,5,8),true,(171817/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 41, 16, 20, 10, 341, 36],⟨areaIndex (0,2,7),true,(190843/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(190843/1000000)⟩, ⟨areaIndex (3,5,8),true,(171817/1000000)⟩, ⟨areaIndex (0,8,9),true,(66133/500000)⟩,
   ⟨areaIndex (0,7,9),true,(108211/1000000)⟩, ⟨areaIndex (2,7,8),true,(59719/500000)⟩, ⟨areaIndex (2,5,8),true,(34527/250000)⟩,
   ⟨areaIndex (1,7,8),true,(25731/200000)⟩, ⟨areaIndex (2,4,5),true,(67023/500000)⟩, ⟨areaIndex (1,4,5),true,(15349/125000)⟩,
   ⟨areaIndex (3,5,7),true,(86733/500000)⟩, ⟨areaIndex (1,2,3),true,(97601/1000000)⟩, ⟨areaIndex (0,1,4),true,(56681/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 46,[49, 327, 16, 337, 36, 22, 287],⟨areaIndex (0,4,8),true,(22433/200000)⟩⟩, .regular ⟨.polynomial 37,[11, 328, 351, 338, 13, 23, 288],⟨areaIndex (1,4,8),true,(4399/40000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 326, 336, 6, 9, 333, 289],⟨areaIndex (4,7,8),true,(48719/500000)⟩⟩, .regular ⟨.polynomial 38,[3, 365, 345],⟨areaIndex (0,2,3),true,(376843/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[365, 3, 26],⟨areaIndex (0,3,4),true,(82851/200000)⟩⟩, .regular ⟨.polynomial 17,[366, 28, 6],⟨areaIndex (0,3,5),true,(50789/125000)⟩⟩,
   .regular ⟨.polynomial 48,[368, 9, 336],⟨areaIndex (0,3,9),true,(294211/1000000)⟩⟩, .regular ⟨.polynomial 39,[356, 13, 338],⟨areaIndex (1,3,8),true,(62931/200000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 14, 5],⟨areaIndex (1,4,7),true,(84017/250000)⟩⟩, .regular ⟨.polynomial 49,[351, 13, 340],⟨areaIndex (2,3,8),true,(152719/500000)⟩⟩,
   .regular ⟨.polynomial 50,[347, 14, 7],⟨areaIndex (2,4,7),true,(77469/250000)⟩⟩, .regular ⟨.polynomial 19,[16, 15, 335],⟨areaIndex (2,5,7),true,(175273/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(175273/500000)⟩, ⟨areaIndex (2,4,7),true,(77469/250000)⟩, ⟨areaIndex (2,3,8),true,(152719/500000)⟩,
   ⟨areaIndex (1,4,7),true,(84017/250000)⟩, ⟨areaIndex (1,3,8),true,(62931/200000)⟩, ⟨areaIndex (0,3,9),true,(294211/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(50789/125000)⟩, ⟨areaIndex (0,3,4),true,(82851/200000)⟩, ⟨areaIndex (0,2,3),true,(376843/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48719/500000)⟩, ⟨areaIndex (1,4,8),true,(4399/40000)⟩, ⟨areaIndex (0,4,8),true,(22433/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(117149/200000)⟩⟩, .regular ⟨.polynomial 20,[31],⟨areaIndex (0,3,4),false,(304691/500000)⟩⟩,
   .regular ⟨.polynomial 21,[34],⟨areaIndex (0,1,4),false,(151597/500000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (1,3,4),false,(443319/500000)⟩⟩,
   .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [31, 47] ⟨areaIndex (0,2,5),true,(5689/40000)⟩, .support 42 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [346, 43] ⟨areaIndex (1,3,9),true,(63549/500000)⟩,
   .regular ⟨.polynomial 55,[25],⟨areaIndex (2,3,4),false,(432977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 368, 381, 43, 4, 5],⟨areaIndex (0,4,7),false,(92803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[7, 369, 382, 44, 386, 33, 1],⟨areaIndex (2,4,7),false,(21631/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 370, 383, 45, 4, 33, 308],⟨areaIndex (2,5,7),false,(288283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 371, 384, 46, 17, 42],⟨areaIndex (3,4,7),true,(35281/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 372, 385, 47, 17, 373],⟨areaIndex (3,5,7),true,(87349/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(87349/500000)⟩, ⟨areaIndex (3,4,7),true,(35281/200000)⟩, ⟨areaIndex (2,5,7),false,(288283/500000)⟩,
   ⟨areaIndex (2,4,7),false,(21631/40000)⟩, ⟨areaIndex (0,4,7),false,(92803/200000)⟩, ⟨areaIndex (2,3,4),false,(432977/500000)⟩,
   ⟨areaIndex (1,3,9),true,(63549/500000)⟩, ⟨areaIndex (0,2,5),true,(5689/40000)⟩, ⟨areaIndex (1,3,4),false,(443319/500000)⟩,
   ⟨areaIndex (0,1,4),false,(151597/500000)⟩, ⟨areaIndex (0,3,4),false,(304691/500000)⟩, ⟨areaIndex (0,1,3),false,(117149/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 21, 379, 23, 394, 37, 45],⟨areaIndex (1,2,8),true,(12573/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 47, 23, 17, 377, 365, 39],⟨areaIndex (2,8,9),true,(48551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 48, 363, 16, 36, 10],⟨areaIndex (1,3,8),false,(276883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[8, 49, 364, 17, 341, 339],⟨areaIndex (3,8,9),false,(285627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[315, 4, 16, 370, 398, 46, 395],⟨areaIndex (0,1,7),true,(104013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[8, 26, 33, 366, 12, 388, 44],⟨areaIndex (0,5,8),true,(35549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 354, 34, 35, 49, 364, 7],⟨areaIndex (3,4,8),true,(52593/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 354, 361, 362, 41, 6, 383],⟨areaIndex (1,2,7),true,(94983/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[363, 29],⟨areaIndex (1,3,4),true,(87161/125000)⟩⟩, .regular ⟨.polynomial 52,[364, 30],⟨areaIndex (2,3,4),true,(87161/125000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 396, 383],⟨areaIndex (0,1,3),true,(197013/500000)⟩⟩, .regular ⟨.polynomial 25,[396, 34, 4],⟨areaIndex (0,3,4),true,(415537/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(415537/1000000)⟩, ⟨areaIndex (0,1,3),true,(197013/500000)⟩, ⟨areaIndex (2,3,4),true,(87161/125000)⟩,
   ⟨areaIndex (1,3,4),true,(87161/125000)⟩, ⟨areaIndex (1,2,7),true,(94983/1000000)⟩, ⟨areaIndex (3,4,8),true,(52593/250000)⟩,
   ⟨areaIndex (0,5,8),true,(35549/250000)⟩, ⟨areaIndex (0,1,7),true,(104013/500000)⟩, ⟨areaIndex (3,8,9),false,(285627/500000)⟩,
   ⟨areaIndex (1,3,8),false,(276883/500000)⟩, ⟨areaIndex (2,8,9),true,(48551/250000)⟩, ⟨areaIndex (1,2,8),true,(12573/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[397, 6, 37],⟨areaIndex (0,3,5),true,(407013/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 392, 361],⟨areaIndex (0,5,7),true,(82049/250000)⟩⟩,
   .regular ⟨.polynomial 29,[375, 12, 363],⟨areaIndex (2,4,9),true,(95051/250000)⟩⟩, .regular ⟨.polynomial 30,[409, 6, 50, 49, 26],⟨areaIndex (1,2,4),true,(129599/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[410, 390, 407, 50, 27],⟨areaIndex (1,2,5),true,(31421/250000)⟩⟩, .regular ⟨.polynomial 53,[6, 49, 408, 8, 358],⟨areaIndex (0,1,4),true,(22871/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 382, 394, 8, 355],⟨areaIndex (1,2,3),true,(4889/50000)⟩⟩, .regular ⟨.polynomial 6,[6, 392, 405, 393, 30],⟨areaIndex (3,5,7),true,(17481/100000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 378, 403, 11, 30],⟨areaIndex (1,4,5),true,(123867/1000000)⟩⟩, .regular ⟨.polynomial 32,[411, 379, 404, 11, 31],⟨areaIndex (2,4,5),true,(135047/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 407, 43, 11, 44, 408, 32],⟨areaIndex (1,7,8),true,(5243/40000)⟩⟩, .regular ⟨.polynomial 54,[1, 408, 374, 43, 384, 10, 33],⟨areaIndex (2,5,8),true,(140237/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(140237/1000000)⟩, ⟨areaIndex (1,7,8),true,(5243/40000)⟩, ⟨areaIndex (2,4,5),true,(135047/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(123867/1000000)⟩, ⟨areaIndex (3,5,7),true,(17481/100000)⟩, ⟨areaIndex (1,2,3),true,(4889/50000)⟩,
   ⟨areaIndex (0,1,4),true,(22871/200000)⟩, ⟨areaIndex (1,2,5),true,(31421/250000)⟩, ⟨areaIndex (1,2,4),true,(129599/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(95051/250000)⟩, ⟨areaIndex (0,5,7),true,(82049/250000)⟩, ⟨areaIndex (0,3,5),true,(407013/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[37, 409, 45, 44, 385, 410, 34],⟨areaIndex (2,7,8),true,(6087/50000)⟩⟩, .regular ⟨.polynomial 45,[404, 31, 372, 14, 51, 398, 22],⟨areaIndex (0,7,9),true,(10973/100000)⟩⟩,
   .regular ⟨.polynomial 35,[411, 11, 379, 416, 43, 387, 31],⟨areaIndex (0,8,9),true,(1063/8000)⟩⟩, .regular ⟨.polynomial 12,[7, 388, 375, 17, 382, 5, 30],⟨areaIndex (3,5,8),true,(43301/250000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 41, 16, 20, 10, 394, 36],⟨areaIndex (0,2,7),true,(9711/50000)⟩⟩, .regular ⟨.polynomial 46,[49, 380, 16, 390, 36, 22, 340],⟨areaIndex (0,4,8),true,(113361/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 381, 404, 391, 13, 23, 341],⟨areaIndex (1,4,8),true,(110337/1000000)⟩⟩, .regular ⟨.polynomial 47,[21, 379, 389, 6, 9, 386, 342],⟨areaIndex (4,7,8),true,(48913/500000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 418, 398],⟨areaIndex (0,2,3),true,(19011/50000)⟩⟩, .regular ⟨.polynomial 16,[418, 3, 26],⟨areaIndex (0,3,4),true,(416733/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[419, 28, 6],⟨areaIndex (0,3,5),true,(1021/2500)⟩⟩, .regular ⟨.polynomial 48,[421, 9, 389],⟨areaIndex (0,3,9),true,(29573/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(29573/100000)⟩, ⟨areaIndex (0,3,5),true,(1021/2500)⟩, ⟨areaIndex (0,3,4),true,(416733/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(19011/50000)⟩, ⟨areaIndex (4,7,8),true,(48913/500000)⟩, ⟨areaIndex (1,4,8),true,(110337/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(113361/1000000)⟩, ⟨areaIndex (0,2,7),true,(9711/50000)⟩, ⟨areaIndex (3,5,8),true,(43301/250000)⟩,
   ⟨areaIndex (0,8,9),true,(1063/8000)⟩, ⟨areaIndex (0,7,9),true,(10973/100000)⟩, ⟨areaIndex (2,7,8),true,(6087/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[409, 13, 391],⟨areaIndex (1,3,8),true,(12683/40000)⟩⟩, .regular ⟨.polynomial 40,[6, 14, 5],⟨areaIndex (1,4,7),true,(169619/500000)⟩⟩,
   .regular ⟨.polynomial 49,[404, 13, 393],⟨areaIndex (2,3,8),true,(15387/50000)⟩⟩, .regular ⟨.polynomial 50,[400, 14, 7],⟨areaIndex (2,4,7),true,(156283/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 15, 388],⟨areaIndex (2,5,7),true,(354977/1000000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(583267/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (0,3,4),false,(302987/500000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (0,1,4),false,(37839/125000)⟩⟩,
   .regular ⟨.polynomial 21,[26],⟨areaIndex (1,3,4),false,(177129/200000)⟩⟩, .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [31, 47] ⟨areaIndex (0,2,5),true,(143223/1000000)⟩,
   .support 42 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [399, 43] ⟨areaIndex (1,3,9),true,(31993/250000)⟩, .regular ⟨.polynomial 55,[25],⟨areaIndex (2,3,4),false,(864953/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(864953/1000000)⟩, ⟨areaIndex (1,3,9),true,(31993/250000)⟩, ⟨areaIndex (0,2,5),true,(143223/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(177129/200000)⟩, ⟨areaIndex (0,1,4),false,(37839/125000)⟩, ⟨areaIndex (0,3,4),false,(302987/500000)⟩,
   ⟨areaIndex (0,1,3),false,(583267/1000000)⟩, ⟨areaIndex (2,5,7),true,(354977/1000000)⟩, ⟨areaIndex (2,4,7),true,(156283/500000)⟩,
   ⟨areaIndex (2,3,8),true,(15387/50000)⟩, ⟨areaIndex (1,4,7),true,(169619/500000)⟩, ⟨areaIndex (1,3,8),true,(12683/40000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 421, 434, 43, 4, 5],⟨areaIndex (0,4,7),false,(461/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[7, 422, 435, 44, 439, 33, 1],⟨areaIndex (2,4,7),false,(538547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 423, 436, 45, 4, 33, 361],⟨areaIndex (2,5,7),false,(71861/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 424, 437, 46, 17, 42],⟨areaIndex (3,4,7),true,(88813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 425, 438, 47, 17, 426],⟨areaIndex (3,5,7),true,(87887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 21, 432, 23, 447, 37, 45],⟨areaIndex (1,2,8),true,(10087/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 47, 23, 17, 430, 418, 39],⟨areaIndex (2,8,9),true,(195823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 48, 416, 16, 36, 10],⟨areaIndex (1,3,8),false,(275617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[8, 49, 417, 17, 394, 392],⟨areaIndex (3,8,9),false,(8919/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[368, 4, 16, 423, 451, 46, 448],⟨areaIndex (0,1,7),true,(105407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[8, 26, 33, 419, 12, 441, 44],⟨areaIndex (0,5,8),true,(71369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 407, 34, 35, 49, 417, 7],⟨areaIndex (3,4,8),true,(211399/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(211399/1000000)⟩, ⟨areaIndex (0,5,8),true,(71369/500000)⟩, ⟨areaIndex (0,1,7),true,(105407/500000)⟩,
   ⟨areaIndex (3,8,9),false,(8919/15625)⟩, ⟨areaIndex (1,3,8),false,(275617/500000)⟩, ⟨areaIndex (2,8,9),true,(195823/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(10087/100000)⟩, ⟨areaIndex (3,5,7),true,(87887/500000)⟩, ⟨areaIndex (3,4,7),true,(88813/500000)⟩,
   ⟨areaIndex (2,5,7),false,(71861/125000)⟩, ⟨areaIndex (2,4,7),false,(538547/1000000)⟩, ⟨areaIndex (0,4,7),false,(461/1000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 407, 414, 415, 41, 6, 436],⟨areaIndex (1,2,7),true,(4753/50000)⟩⟩, .regular ⟨.polynomial 51,[416, 29],⟨areaIndex (1,3,4),true,(174419/250000)⟩⟩,
   .regular ⟨.polynomial 52,[417, 30],⟨areaIndex (2,3,4),true,(174419/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 449, 436],⟨areaIndex (0,1,3),true,(198407/500000)⟩⟩,
   .regular ⟨.polynomial 25,[449, 34, 4],⟨areaIndex (0,3,4),true,(2611/6250)⟩⟩, .regular ⟨.polynomial 26,[450, 6, 37],⟨areaIndex (0,3,5),true,(204471/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 445, 414],⟨areaIndex (0,5,7),true,(164369/500000)⟩⟩, .regular ⟨.polynomial 29,[428, 12, 416],⟨areaIndex (2,4,9),true,(381823/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[462, 6, 50, 49, 26],⟨areaIndex (1,2,4),true,(32603/250000)⟩⟩, .regular ⟨.polynomial 31,[463, 443, 460, 50, 27],⟨areaIndex (1,2,5),true,(63123/500000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 49, 461, 8, 411],⟨areaIndex (0,1,4),true,(3599/31250)⟩⟩, .regular ⟨.polynomial 4,[2, 435, 447, 8, 408],⟨areaIndex (1,2,3),true,(48961/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(48961/500000)⟩, ⟨areaIndex (0,1,4),true,(3599/31250)⟩, ⟨areaIndex (1,2,5),true,(63123/500000)⟩,
   ⟨areaIndex (1,2,4),true,(32603/250000)⟩, ⟨areaIndex (2,4,9),true,(381823/1000000)⟩, ⟨areaIndex (0,5,7),true,(164369/500000)⟩,
   ⟨areaIndex (0,3,5),true,(204471/500000)⟩, ⟨areaIndex (0,3,4),true,(2611/6250)⟩, ⟨areaIndex (0,1,3),true,(198407/500000)⟩,
   ⟨areaIndex (2,3,4),true,(174419/250000)⟩, ⟨areaIndex (1,3,4),true,(174419/250000)⟩, ⟨areaIndex (1,2,7),true,(4753/50000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 6,[6, 445, 458, 446, 30],⟨areaIndex (3,5,7),true,(8793/50000)⟩⟩, .regular ⟨.polynomial 43,[2, 431, 456, 11, 30],⟨areaIndex (1,4,5),true,(31187/250000)⟩⟩,
   .regular ⟨.polynomial 32,[464, 432, 457, 11, 31],⟨areaIndex (2,4,5),true,(67933/500000)⟩⟩, .regular ⟨.polynomial 34,[37, 460, 43, 11, 44, 461, 32],⟨areaIndex (1,7,8),true,(133057/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 461, 427, 43, 437, 10, 33],⟨areaIndex (2,5,8),true,(28393/200000)⟩⟩, .regular ⟨.polynomial 44,[37, 462, 45, 44, 438, 463, 34],⟨areaIndex (2,7,8),true,(15453/125000)⟩⟩,
   .regular ⟨.polynomial 45,[457, 31, 425, 14, 51, 451, 22],⟨areaIndex (0,7,9),true,(22191/200000)⟩⟩, .regular ⟨.polynomial 35,[464, 11, 432, 469, 43, 440, 31],⟨areaIndex (0,8,9),true,(133367/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 441, 428, 17, 435, 5, 30],⟨areaIndex (3,5,8),true,(17431/100000)⟩⟩, .regular ⟨.polynomial 36,[17, 41, 16, 20, 10, 447, 36],⟨areaIndex (0,2,7),true,(98489/500000)⟩⟩,
   .regular ⟨.polynomial 46,[49, 433, 16, 443, 36, 22, 393],⟨areaIndex (0,4,8),true,(114299/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 434, 457, 444, 13, 23, 394],⟨areaIndex (1,4,8),true,(177/1600)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(177/1600)⟩, ⟨areaIndex (0,4,8),true,(114299/1000000)⟩, ⟨areaIndex (0,2,7),true,(98489/500000)⟩,
   ⟨areaIndex (3,5,8),true,(17431/100000)⟩, ⟨areaIndex (0,8,9),true,(133367/1000000)⟩, ⟨areaIndex (0,7,9),true,(22191/200000)⟩,
   ⟨areaIndex (2,7,8),true,(15453/125000)⟩, ⟨areaIndex (2,5,8),true,(28393/200000)⟩, ⟨areaIndex (1,7,8),true,(133057/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(67933/500000)⟩, ⟨areaIndex (1,4,5),true,(31187/250000)⟩, ⟨areaIndex (3,5,7),true,(8793/50000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 47,[21, 432, 442, 6, 9, 439, 395],⟨areaIndex (4,7,8),true,(98143/1000000)⟩⟩, .regular ⟨.polynomial 16,[470, 2, 25],⟨areaIndex (0,3,4),true,(209349/500000)⟩⟩,
   .regular ⟨.polynomial 17,[471, 27, 5],⟨areaIndex (0,3,5),true,(6407/15625)⟩⟩, .regular ⟨.polynomial 48,[473, 8, 441],⟨areaIndex (0,3,9),true,(59391/200000)⟩⟩,
   .regular ⟨.polynomial 39,[461, 12, 443],⟨areaIndex (1,3,8),true,(319057/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 13, 4],⟨areaIndex (1,4,7),true,(13673/40000)⟩⟩,
   .regular ⟨.polynomial 49,[456, 12, 445],⟨areaIndex (2,3,8),true,(38703/125000)⟩⟩, .regular ⟨.polynomial 50,[452, 13, 6],⟨areaIndex (2,4,7),true,(314767/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 14, 440],⟨areaIndex (2,5,7),true,(358589/1000000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (0,1,3),false,(290651/500000)⟩⟩,
   .regular ⟨.polynomial 20,[30],⟨areaIndex (0,3,4),false,(301593/500000)⟩⟩, .regular ⟨.polynomial 21,[33],⟨areaIndex (0,1,4),false,(75581/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(75581/250000)⟩, ⟨areaIndex (0,3,4),false,(301593/500000)⟩, ⟨areaIndex (0,1,3),false,(290651/500000)⟩,
   ⟨areaIndex (2,5,7),true,(358589/1000000)⟩, ⟨areaIndex (2,4,7),true,(314767/1000000)⟩, ⟨areaIndex (2,3,8),true,(38703/125000)⟩,
   ⟨areaIndex (1,4,7),true,(13673/40000)⟩, ⟨areaIndex (1,3,8),true,(319057/1000000)⟩, ⟨areaIndex (0,3,9),true,(59391/200000)⟩,
   ⟨areaIndex (0,3,5),true,(6407/15625)⟩, ⟨areaIndex (0,3,4),true,(209349/500000)⟩, ⟨areaIndex (4,7,8),true,(98143/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 21,[25],⟨areaIndex (1,3,4),false,(27651/31250)⟩⟩, .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [30, 46] ⟨areaIndex (0,2,5),true,(143999/1000000)⟩,
   .support 42 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [451, 42] ⟨areaIndex (1,3,9),true,(128663/1000000)⟩, .regular ⟨.polynomial 55,[24],⟨areaIndex (2,3,4),false,(432067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 473, 486, 42, 4, 5],⟨areaIndex (0,4,7),false,(57319/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[7, 474, 487, 43, 491, 32, 1],⟨areaIndex (2,4,7),false,(536757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 475, 488, 44, 4, 32, 413],⟨areaIndex (2,5,7),false,(573551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 476, 489, 45, 17, 41],⟨areaIndex (3,4,7),true,(178603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 477, 490, 46, 17, 478],⟨areaIndex (3,5,7),true,(176631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 20, 484, 22, 499, 36, 44],⟨areaIndex (1,2,8),true,(101101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[9, 2, 16, 479, 34, 43],⟨areaIndex (2,3,7),true,(46547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 3, 17, 480, 483, 471, 39],⟨areaIndex (2,7,9),true,(30839/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30839/250000)⟩, ⟨areaIndex (2,3,7),true,(46547/500000)⟩, ⟨areaIndex (1,2,8),true,(101101/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(176631/1000000)⟩, ⟨areaIndex (3,4,7),true,(178603/1000000)⟩, ⟨areaIndex (2,5,7),false,(573551/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(536757/1000000)⟩, ⟨areaIndex (0,4,7),false,(57319/125000)⟩, ⟨areaIndex (2,3,4),false,(432067/500000)⟩,
   ⟨areaIndex (1,3,9),true,(128663/1000000)⟩, ⟨areaIndex (0,2,5),true,(143999/1000000)⟩, ⟨areaIndex (1,3,4),false,(27651/31250)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 48, 24, 19, 484, 472, 40],⟨areaIndex (2,8,9),true,(39429/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 49, 470, 18, 37, 12],⟨areaIndex (1,3,8),false,(549187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[10, 50, 471, 19, 40, 484, 36],⟨areaIndex (1,5,8),true,(93189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[11, 51, 472, 20, 449, 447],⟨areaIndex (3,8,9),false,(285231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[423, 7, 19, 5, 506, 48, 503],⟨areaIndex (0,1,7),true,(42623/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 28, 35, 474, 15, 496, 46],⟨areaIndex (0,5,8),true,(143169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 462, 36, 37, 51, 472, 10],⟨areaIndex (3,4,8),true,(42447/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 462, 469, 470, 43, 9, 491],⟨areaIndex (1,2,7),true,(95123/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[471, 31],⟨areaIndex (1,3,4),true,(697993/1000000)⟩⟩, .regular ⟨.polynomial 52,[472, 32],⟨areaIndex (2,3,4),true,(697993/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 504, 491],⟨areaIndex (0,1,3),true,(79823/200000)⟩⟩, .regular ⟨.polynomial 56,[37, 505, 12],⟨areaIndex (0,2,3),true,(11971/31250)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(11971/31250)⟩, ⟨areaIndex (0,1,3),true,(79823/200000)⟩, ⟨areaIndex (2,3,4),true,(697993/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(697993/1000000)⟩, ⟨areaIndex (1,2,7),true,(95123/1000000)⟩, ⟨areaIndex (3,4,8),true,(42447/200000)⟩,
   ⟨areaIndex (0,5,8),true,(143169/1000000)⟩, ⟨areaIndex (0,1,7),true,(42623/200000)⟩, ⟨areaIndex (3,8,9),false,(285231/500000)⟩,
   ⟨areaIndex (1,5,8),true,(93189/500000)⟩, ⟨areaIndex (1,3,8),false,(549187/1000000)⟩, ⟨areaIndex (2,8,9),true,(39429/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 25,[505, 37, 5],⟨areaIndex (0,3,4),true,(209767/500000)⟩⟩, .regular ⟨.polynomial 26,[506, 7, 40],⟨areaIndex (0,3,5),true,(410479/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 501, 470],⟨areaIndex (0,5,7),true,(329169/1000000)⟩⟩, .regular ⟨.polynomial 57,[23, 484, 8],⟨areaIndex (2,3,8),false,(558899/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[485, 15, 473],⟨areaIndex (2,4,9),true,(76629/200000)⟩⟩, .regular ⟨.polynomial 30,[519, 8, 54, 53, 31],⟨areaIndex (1,2,4),true,(131069/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[520, 500, 517, 54, 32],⟨areaIndex (1,2,5),true,(15837/125000)⟩⟩, .regular ⟨.polynomial 53,[8, 53, 518, 10, 468],⟨areaIndex (0,1,4),true,(362/3125)⟩⟩,
   .regular ⟨.polynomial 4,[2, 492, 504, 10, 465],⟨areaIndex (1,2,3),true,(98037/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 502, 515, 12, 35],⟨areaIndex (3,4,7),true,(44697/250000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 503, 516, 504, 36],⟨areaIndex (3,5,7),true,(1767/10000)⟩⟩, .regular ⟨.polynomial 58,[36, 442, 11, 489, 13],⟨areaIndex (0,3,5),false,(183191/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(183191/250000)⟩, ⟨areaIndex (3,5,7),true,(1767/10000)⟩, ⟨areaIndex (3,4,7),true,(44697/250000)⟩,
   ⟨areaIndex (1,2,3),true,(98037/1000000)⟩, ⟨areaIndex (0,1,4),true,(362/3125)⟩, ⟨areaIndex (1,2,5),true,(15837/125000)⟩,
   ⟨areaIndex (1,2,4),true,(131069/1000000)⟩, ⟨areaIndex (2,4,9),true,(76629/200000)⟩, ⟨areaIndex (2,3,8),false,(558899/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(329169/1000000)⟩, ⟨areaIndex (0,3,5),true,(410479/1000000)⟩, ⟨areaIndex (0,3,4),true,(209767/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 59,[3, 2, 505, 14, 35],⟨areaIndex (2,3,7),true,(93171/1000000)⟩⟩, .regular ⟨.polynomial 32,[523, 491, 516, 15, 38],⟨areaIndex (2,4,5),true,(136543/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[44, 519, 49, 15, 50, 520, 39],⟨areaIndex (1,7,8),true,(67349/500000)⟩⟩, .regular ⟨.polynomial 54,[1, 520, 486, 15, 496, 13, 40],⟨areaIndex (2,5,8),true,(143403/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[44, 521, 51, 16, 497, 522, 41],⟨areaIndex (2,7,8),true,(62599/500000)⟩⟩, .regular ⟨.polynomial 45,[516, 38, 484, 18, 57, 510, 27],⟨areaIndex (0,7,9),true,(111959/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[523, 13, 491, 528, 50, 499, 38],⟨areaIndex (0,8,9),true,(133767/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 500, 487, 21, 494, 5, 37],⟨areaIndex (3,5,8),true,(175209/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 491, 18, 501, 42, 25, 451],⟨areaIndex (0,4,8),true,(57531/500000)⟩⟩, .regular ⟨.polynomial 47,[23, 489, 499, 4, 7, 496, 452],⟨areaIndex (4,7,8),true,(98407/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 489, 53, 34, 36, 496, 18],⟨areaIndex (1,7,9),true,(25889/250000)⟩⟩, .regular ⟨.polynomial 16,[528, 2, 28],⟨areaIndex (0,3,4),true,(420297/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(420297/1000000)⟩, ⟨areaIndex (1,7,9),true,(25889/250000)⟩, ⟨areaIndex (4,7,8),true,(98407/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(57531/500000)⟩, ⟨areaIndex (3,5,8),true,(175209/1000000)⟩, ⟨areaIndex (0,8,9),true,(133767/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(111959/1000000)⟩, ⟨areaIndex (2,7,8),true,(62599/500000)⟩, ⟨areaIndex (2,5,8),true,(143403/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(67349/500000)⟩, ⟨areaIndex (2,4,5),true,(136543/1000000)⟩, ⟨areaIndex (2,3,7),true,(93171/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 17,[529, 30, 4],⟨areaIndex (0,3,5),true,(205689/500000)⟩⟩, .regular ⟨.polynomial 39,[518, 10, 500],⟨areaIndex (1,3,8),true,(160349/500000)⟩⟩,
   .regular ⟨.polynomial 61,[35, 11, 494],⟨areaIndex (1,5,7),true,(103519/250000)⟩⟩, .regular ⟨.polynomial 49,[14, 10, 502],⟨areaIndex (2,3,8),true,(311369/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[509, 11, 6],⟨areaIndex (2,4,7),true,(63321/200000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,1,3),false,(579703/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (0,3,4),false,(120177/200000)⟩⟩, .regular ⟨.polynomial 21,[34],⟨areaIndex (0,1,4),false,(302007/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[24],⟨areaIndex (1,3,4),false,(2763/3125)⟩⟩, .support 41 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [30, 50] ⟨areaIndex (0,2,5),true,(72309/500000)⟩,
   .regular ⟨.polynomial 55,[20],⟨areaIndex (2,3,4),false,(863457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 528, 541, 42, 3, 4],⟨areaIndex (0,4,7),false,(456539/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(456539/1000000)⟩, ⟨areaIndex (2,3,4),false,(863457/1000000)⟩, ⟨areaIndex (0,2,5),true,(72309/500000)⟩,
   ⟨areaIndex (1,3,4),false,(2763/3125)⟩, ⟨areaIndex (0,1,4),false,(302007/1000000)⟩, ⟨areaIndex (0,3,4),false,(120177/200000)⟩,
   ⟨areaIndex (0,1,3),false,(579703/1000000)⟩, ⟨areaIndex (2,4,7),true,(63321/200000)⟩, ⟨areaIndex (2,3,8),true,(311369/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(103519/250000)⟩, ⟨areaIndex (1,3,8),true,(160349/500000)⟩, ⟨areaIndex (0,3,5),true,(205689/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 529, 542, 43, 28, 3],⟨areaIndex (1,4,7),false,(58189/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[7, 530, 543, 44, 547, 31, 2],⟨areaIndex (2,4,7),false,(535289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 531, 544, 45, 4, 31, 469],⟨areaIndex (2,5,7),false,(28623/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 532, 545, 46, 15, 42],⟨areaIndex (3,4,7),true,(179403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 18, 539, 19, 554, 34, 44],⟨areaIndex (1,2,8),true,(101289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[5, 19, 540, 20, 33, 4],⟨areaIndex (1,4,8),false,(978/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[7, 47, 523, 14, 500, 498],⟨areaIndex (3,8,9),false,(142543/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[5, 21, 26, 524, 9, 546, 40],⟨areaIndex (0,5,8),true,(897/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 512, 27, 28, 46, 522, 4],⟨areaIndex (3,4,8),true,(212929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 512, 519, 520, 36, 4, 541],⟨areaIndex (1,2,7),true,(95173/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(95173/1000000)⟩, ⟨areaIndex (3,4,8),true,(212929/1000000)⟩, ⟨areaIndex (0,5,8),true,(897/6250)⟩,
   ⟨areaIndex (3,8,9),false,(142543/250000)⟩, ⟨areaIndex (1,4,8),false,(978/3125)⟩, ⟨areaIndex (1,2,8),true,(101289/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(179403/1000000)⟩, ⟨areaIndex (2,5,7),false,(28623/50000)⟩, ⟨areaIndex (2,4,7),false,(535289/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(58189/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(79823/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(205689/500000)⟩,
   ⟨areaIndex (0,3,5),false,(183191/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(329169/1000000)⟩, ⟨areaIndex (0,5,8),true,(897/6250)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(111959/1000000)⟩, ⟨areaIndex (0,8,9),true,(133767/1000000)⟩, ⟨areaIndex (1,2,7),true,(95173/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(697993/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(160349/500000)⟩, ⟨areaIndex (1,4,7),false,(58189/100000)⟩, ⟨areaIndex (1,4,8),false,(978/3125)⟩,
   ⟨areaIndex (1,5,7),true,(103519/250000)⟩, ⟨areaIndex (1,7,9),true,(25889/250000)⟩, ⟨areaIndex (2,3,4),true,(697993/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(63321/200000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,7),true,(179403/1000000)⟩, ⟨areaIndex (3,4,8),true,(212929/1000000)⟩, ⟨areaIndex (3,5,8),true,(175209/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmmStage0
