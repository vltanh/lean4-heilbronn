module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(122059557801/1000000000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (122059557801/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 1 2 3 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 2 4 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 4 7 1 3 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 9 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,1,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,1,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,5,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,5,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 3 4 5 7 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 7 2 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 9 1 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 1 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .fan (3,8,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .six 1 3 0 4 7 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,5,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29, 17],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[44, 28, 41, 31, 7],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 40, 54, 41, 11],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 19, 42, 30, 5],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 22, 28, 24, 7],⟨areaIndex (4,5,9),true,(49733/500000)⟩⟩, .regular ⟨.polynomial 5,[35, 15, 27, 2, 4],⟨areaIndex (3,5,8),true,(95993/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 66, 29, 65, 35, 63, 8],⟨areaIndex (0,1,7),true,(100233/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 37, 28, 27, 31, 4, 7],⟨areaIndex (2,4,7),true,(4101/40000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 19, 40, 27, 4, 21, 8],⟨areaIndex (1,4,7),true,(10393/100000)⟩⟩, .regular ⟨.polynomial 9,[53, 4, 48, 33, 52, 27, 11],⟨areaIndex (1,4,9),true,(103313/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 31, 36, 24, 40, 21, 13],⟨areaIndex (5,7,9),true,(28503/250000)⟩⟩, .regular ⟨.polynomial 11,[4, 63, 49],⟨areaIndex (0,1,3),true,(286233/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(286233/1000000)⟩, ⟨areaIndex (5,7,9),true,(28503/250000)⟩, ⟨areaIndex (1,4,9),true,(103313/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(10393/100000)⟩, ⟨areaIndex (2,4,7),true,(4101/40000)⟩, ⟨areaIndex (0,1,7),true,(100233/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95993/1000000)⟩, ⟨areaIndex (4,5,9),true,(49733/500000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63, 58, 6],⟨areaIndex (0,3,5),true,(281993/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 4, 32],⟨areaIndex (1,3,4),true,(28993/100000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 6, 33],⟨areaIndex (2,3,4),true,(11541/40000)⟩⟩, .regular ⟨.polynomial 15,[69],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,1,4),false,(71007/100000)⟩⟩, .regular ⟨.polynomial 16,[75],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 17,[38],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 18,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(28459/40000)⟩⟩, .regular ⟨.polynomial 19,[47],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 60, 74, 15, 77, 65, 2],⟨areaIndex (2,5,7),false,(25961/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 61, 75, 16, 10, 62],⟨areaIndex (3,5,7),true,(12589/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(12589/100000)⟩, ⟨areaIndex (2,5,7),false,(25961/40000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(28459/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,4),false,(71007/100000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (2,3,4),true,(11541/40000)⟩, ⟨areaIndex (1,3,4),true,(28993/100000)⟩, ⟨areaIndex (0,3,5),true,(281993/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 59, 73, 80, 8, 6],⟨areaIndex (1,3,8),false,(626569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[30, 1, 59, 63, 65, 52, 23],⟨areaIndex (2,7,9),true,(9417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[31, 20, 59, 63, 66, 53, 24],⟨areaIndex (2,8,9),true,(96511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[2, 42, 58, 65, 63, 47, 39],⟨areaIndex (4,5,7),true,(120607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[32, 40, 61, 63, 70, 20, 51],⟨areaIndex (2,7,8),true,(56813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 48, 21, 58, 70, 66, 64],⟨areaIndex (1,7,8),true,(14931/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 6, 53, 59, 90, 18, 87],⟨areaIndex (0,1,7),true,(152439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 43, 53, 56, 91, 89, 88],⟨areaIndex (0,1,8),true,(1833/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 42, 3, 54, 17, 52, 51],⟨areaIndex (3,4,8),true,(121017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 43, 4, 55, 63, 9],⟨areaIndex (3,5,8),true,(117483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[35, 45, 48, 53, 62, 59, 7],⟨areaIndex (2,7,8),true,(23679/200000)⟩⟩, .regular ⟨.polynomial 20,[4, 87, 73],⟨areaIndex (0,1,3),true,(338439/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(338439/1000000)⟩, ⟨areaIndex (2,7,8),true,(23679/200000)⟩, ⟨areaIndex (3,5,8),true,(117483/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(121017/1000000)⟩, ⟨areaIndex (0,1,8),true,(1833/15625)⟩, ⟨areaIndex (0,1,7),true,(152439/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(14931/125000)⟩, ⟨areaIndex (2,7,8),true,(56813/500000)⟩, ⟨areaIndex (4,5,7),true,(120607/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(96511/1000000)⟩, ⟨areaIndex (2,7,9),true,(9417/100000)⟩, ⟨areaIndex (1,3,8),false,(626569/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[4, 85, 71],⟨areaIndex (0,1,4),true,(18957/62500)⟩⟩, .regular ⟨.polynomial 22,[88, 86, 4],⟨areaIndex (0,3,4),true,(307017/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[89, 84, 4],⟨areaIndex (0,3,5),true,(303483/1000000)⟩⟩, .regular ⟨.polynomial 24,[77, 9, 54],⟨areaIndex (1,3,8),true,(38181/125000)⟩⟩,
   .regular ⟨.polynomial 25,[73, 10, 50],⟨areaIndex (1,5,7),true,(38181/125000)⟩⟩, .regular ⟨.polynomial 26,[70, 6, 56],⟨areaIndex (2,3,8),true,(60879/200000)⟩⟩,
   .regular ⟨.polynomial 27,[64, 7, 52],⟨areaIndex (2,5,7),true,(60879/200000)⟩⟩, .regular ⟨.polynomial 28,[19, 57, 32],⟨areaIndex (3,5,9),true,(166451/500000)⟩⟩,
   .regular ⟨.polynomial 29,[104, 83, 101, 88, 28],⟨areaIndex (1,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 72, 85, 75, 51],⟨areaIndex (2,5,9),true,(106603/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 84, 98, 85, 30],⟨areaIndex (3,5,7),true,(64331/500000)⟩⟩, .regular ⟨.polynomial 3,[91, 3, 86, 74, 27],⟨areaIndex (1,3,9),true,(52647/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(52647/500000)⟩, ⟨areaIndex (3,5,7),true,(64331/500000)⟩, ⟨areaIndex (2,5,9),true,(106603/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(101513/1000000)⟩, ⟨areaIndex (3,5,9),true,(166451/500000)⟩, ⟨areaIndex (2,5,7),true,(60879/200000)⟩,
   ⟨areaIndex (2,3,8),true,(60879/200000)⟩, ⟨areaIndex (1,5,7),true,(38181/125000)⟩, ⟨areaIndex (1,3,8),true,(38181/125000)⟩,
   ⟨areaIndex (0,3,5),true,(303483/1000000)⟩, ⟨areaIndex (0,3,4),true,(307017/1000000)⟩, ⟨areaIndex (0,1,4),true,(18957/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[84, 66, 38, 68, 30],⟨areaIndex (4,5,9),true,(15161/125000)⟩⟩, .regular ⟨.polynomial 5,[79, 59, 71, 2, 26],⟨areaIndex (3,5,8),true,(2947/25000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 2, 61, 89, 1, 88, 32],⟨areaIndex (5,7,9),true,(4911/40000)⟩⟩, .regular ⟨.polynomial 32,[81, 62, 5, 70, 78, 23, 32],⟨areaIndex (2,4,7),true,(2721/25000)⟩⟩,
   .regular ⟨.polynomial 33,[96, 1, 91, 26, 7, 66, 32],⟨areaIndex (1,7,9),true,(23763/250000)⟩⟩, .regular ⟨.polynomial 34,[73, 0, 89, 67, 92, 64, 35],⟨areaIndex (5,7,9),true,(27553/200000)⟩⟩,
   .regular ⟨.polynomial 12,[105, 100, 4],⟨areaIndex (0,3,5),true,(7597/25000)⟩⟩, .regular ⟨.polynomial 14,[84, 3, 74],⟨areaIndex (2,3,4),true,(7371/25000)⟩⟩,
   .regular ⟨.polynomial 15,[18],⟨areaIndex (0,1,3),false,(692983/1000000)⟩⟩, .regular ⟨.polynomial 15,[21],⟨areaIndex (0,3,4),false,(661561/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[21],⟨areaIndex (1,3,4),false,(43543/62500)⟩⟩, .support 35 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [106, 36] ⟨areaIndex (0,2,5),true,(101993/1000000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(101993/1000000)⟩, ⟨areaIndex (1,3,4),false,(43543/62500)⟩, ⟨areaIndex (0,3,4),false,(661561/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(692983/1000000)⟩, ⟨areaIndex (2,3,4),true,(7371/25000)⟩, ⟨areaIndex (0,3,5),true,(7597/25000)⟩,
   ⟨areaIndex (5,7,9),true,(27553/200000)⟩, ⟨areaIndex (1,7,9),true,(23763/250000)⟩, ⟨areaIndex (2,4,7),true,(2721/25000)⟩,
   ⟨areaIndex (5,7,9),true,(4911/40000)⟩, ⟨areaIndex (3,5,8),true,(2947/25000)⟩, ⟨areaIndex (4,5,9),true,(15161/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(17629/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 99, 113, 30, 69, 68],⟨areaIndex (0,5,7),false,(89197/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 100, 114, 31, 2, 17, 42],⟨areaIndex (2,5,7),false,(318123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 101, 115, 32, 8, 102],⟨areaIndex (3,5,7),true,(133917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[6, 31, 113, 115, 7, 5],⟨areaIndex (1,3,8),false,(598073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 75, 110, 111, 125, 20, 107],⟨areaIndex (1,2,8),true,(94109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[71, 2, 25, 104, 106, 93, 20],⟨areaIndex (2,7,9),true,(94277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[72, 17, 100, 27, 107, 94, 21],⟨areaIndex (2,8,9),true,(24299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[3, 83, 38, 106, 104, 88, 80],⟨areaIndex (4,5,7),true,(60961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[47, 88, 17, 98, 3, 29, 104],⟨areaIndex (1,7,8),true,(125213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 6, 27, 99, 130, 34, 127],⟨areaIndex (0,1,7),true,(17537/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 83, 93, 96, 131, 34, 128],⟨areaIndex (0,1,8),true,(3773/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(3773/31250)⟩, ⟨areaIndex (0,1,7),true,(17537/100000)⟩, ⟨areaIndex (1,7,8),true,(125213/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(60961/500000)⟩, ⟨areaIndex (2,8,9),true,(24299/250000)⟩, ⟨areaIndex (2,7,9),true,(94277/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94109/1000000)⟩, ⟨areaIndex (1,3,8),false,(598073/1000000)⟩, ⟨areaIndex (3,5,7),true,(133917/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(318123/500000)⟩, ⟨areaIndex (0,5,7),false,(89197/125000)⟩, ⟨areaIndex (2,4,5),false,(17629/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 82, 37, 94, 16, 92, 91],⟨areaIndex (3,4,8),true,(61251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 83, 38, 95, 103, 9],⟨areaIndex (3,5,8),true,(15127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[75, 85, 88, 93, 32, 99, 6],⟨areaIndex (2,7,8),true,(12189/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[56, 21, 89, 11, 119, 30, 115],⟨areaIndex (1,2,7),true,(18801/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 128, 114],⟨areaIndex (0,1,3),true,(36137/100000)⟩⟩, .regular ⟨.polynomial 21,[5, 126, 112],⟨areaIndex (0,1,4),true,(19171/62500)⟩⟩,
   .regular ⟨.polynomial 22,[129, 127, 5],⟨areaIndex (0,3,4),true,(154251/500000)⟩⟩, .regular ⟨.polynomial 23,[130, 125, 5],⟨areaIndex (0,3,5),true,(38377/125000)⟩⟩,
   .regular ⟨.polynomial 24,[118, 10, 95],⟨areaIndex (1,3,8),true,(311213/1000000)⟩⟩, .regular ⟨.polynomial 25,[114, 11, 91],⟨areaIndex (1,5,7),true,(311213/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[111, 7, 97],⟨areaIndex (2,3,8),true,(30789/100000)⟩⟩, .regular ⟨.polynomial 27,[105, 8, 93],⟨areaIndex (2,5,7),true,(30789/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(30789/100000)⟩, ⟨areaIndex (2,3,8),true,(30789/100000)⟩, ⟨areaIndex (1,5,7),true,(311213/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(311213/1000000)⟩, ⟨areaIndex (0,3,5),true,(38377/125000)⟩, ⟨areaIndex (0,3,4),true,(154251/500000)⟩,
   ⟨areaIndex (0,1,4),true,(19171/62500)⟩, ⟨areaIndex (0,1,3),true,(36137/100000)⟩, ⟨areaIndex (1,2,7),true,(18801/200000)⟩,
   ⟨areaIndex (2,7,8),true,(12189/100000)⟩, ⟨areaIndex (3,5,8),true,(15127/125000)⟩, ⟨areaIndex (3,4,8),true,(61251/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[144, 123, 141, 128, 27],⟨areaIndex (1,2,5),true,(105617/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 112, 125, 115, 91],⟨areaIndex (2,5,9),true,(107153/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 124, 138, 125, 29],⟨areaIndex (3,5,7),true,(67169/500000)⟩⟩, .regular ⟨.polynomial 5,[117, 97, 109, 0, 24],⟨areaIndex (3,5,8),true,(60539/500000)⟩⟩,
   .regular ⟨.polynomial 32,[118, 99, 2, 107, 115, 19, 69],⟨areaIndex (2,4,7),true,(109061/1000000)⟩⟩, .regular ⟨.polynomial 33,[133, 35, 128, 22, 4, 103, 69],⟨areaIndex (1,7,9),true,(24273/250000)⟩⟩,
   .regular ⟨.polynomial 34,[110, 0, 126, 104, 129, 101, 31],⟨areaIndex (5,7,9),true,(28569/200000)⟩⟩, .regular ⟨.polynomial 12,[142, 137, 3],⟨areaIndex (0,3,5),true,(153539/500000)⟩⟩,
   .regular ⟨.polynomial 14,[121, 3, 111],⟨areaIndex (2,3,4),true,(295061/1000000)⟩⟩, .regular ⟨.polynomial 15,[14],⟨areaIndex (0,1,3),false,(345749/500000)⟩⟩,
   .regular ⟨.polynomial 15,[17],⟨areaIndex (0,3,4),false,(63863/100000)⟩⟩, .regular ⟨.polynomial 16,[17],⟨areaIndex (1,3,4),false,(43329/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(43329/62500)⟩, ⟨areaIndex (0,3,4),false,(63863/100000)⟩, ⟨areaIndex (0,1,3),false,(345749/500000)⟩,
   ⟨areaIndex (2,3,4),true,(295061/1000000)⟩, ⟨areaIndex (0,3,5),true,(153539/500000)⟩, ⟨areaIndex (5,7,9),true,(28569/200000)⟩,
   ⟨areaIndex (1,7,9),true,(24273/250000)⟩, ⟨areaIndex (2,4,7),true,(109061/1000000)⟩, ⟨areaIndex (3,5,8),true,(60539/500000)⟩,
   ⟨areaIndex (3,5,7),true,(67169/500000)⟩, ⟨areaIndex (2,5,9),true,(107153/1000000)⟩, ⟨areaIndex (1,2,5),true,(105617/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 35 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [143, 33] ⟨areaIndex (0,2,5),true,(52739/500000)⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(704939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 136, 150, 27, 106, 105],⟨areaIndex (0,5,7),false,(713219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 137, 151, 28, 2, 14, 79],⟨areaIndex (2,5,7),false,(158661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 138, 152, 29, 8, 139],⟨areaIndex (3,5,7),true,(26927/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[6, 28, 150, 152, 7, 5],⟨areaIndex (1,3,8),false,(59197/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 112, 147, 148, 162, 17, 26],⟨areaIndex (1,2,8),true,(11847/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[108, 2, 21, 141, 143, 130, 17],⟨areaIndex (2,7,9),true,(94329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[109, 16, 137, 23, 144, 131, 18],⟨areaIndex (2,8,9),true,(12181/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[3, 120, 35, 143, 141, 125, 117],⟨areaIndex (4,5,7),true,(122221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[84, 125, 17, 135, 3, 25, 141],⟨areaIndex (1,7,8),true,(31559/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[87, 6, 23, 136, 167, 30, 164],⟨areaIndex (0,1,7),true,(1841/10000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1841/10000)⟩, ⟨areaIndex (1,7,8),true,(31559/250000)⟩, ⟨areaIndex (4,5,7),true,(122221/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(12181/125000)⟩, ⟨areaIndex (2,7,9),true,(94329/1000000)⟩, ⟨areaIndex (1,2,8),true,(11847/125000)⟩,
   ⟨areaIndex (1,3,8),false,(59197/100000)⟩, ⟨areaIndex (3,5,7),true,(26927/200000)⟩, ⟨areaIndex (2,5,7),false,(158661/250000)⟩,
   ⟨areaIndex (0,5,7),false,(713219/1000000)⟩, ⟨areaIndex (2,4,5),false,(704939/1000000)⟩, ⟨areaIndex (0,2,5),true,(52739/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 120, 130, 133, 168, 30, 165],⟨areaIndex (0,1,8),true,(121197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 119, 34, 131, 16, 129, 128],⟨areaIndex (3,4,8),true,(122609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 120, 35, 132, 140, 9],⟨areaIndex (3,5,8),true,(121427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[112, 122, 125, 130, 28, 136, 6],⟨areaIndex (2,7,8),true,(15299/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[93, 21, 126, 11, 156, 27, 152],⟨areaIndex (1,2,7),true,(9449/100000)⟩⟩, .regular ⟨.polynomial 20,[5, 165, 151],⟨areaIndex (0,1,3),true,(3701/10000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 163, 149],⟨areaIndex (0,1,4),true,(307197/1000000)⟩⟩, .regular ⟨.polynomial 22,[166, 164, 5],⟨areaIndex (0,3,4),true,(308609/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[167, 162, 5],⟨areaIndex (0,3,5),true,(307427/1000000)⟩⟩, .regular ⟨.polynomial 24,[155, 10, 132],⟨areaIndex (1,3,8),true,(78059/250000)⟩⟩,
   .regular ⟨.polynomial 25,[151, 11, 128],⟨areaIndex (1,5,7),true,(78059/250000)⟩⟩, .regular ⟨.polynomial 26,[148, 7, 134],⟨areaIndex (2,3,8),true,(38549/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(38549/125000)⟩, ⟨areaIndex (1,5,7),true,(78059/250000)⟩, ⟨areaIndex (1,3,8),true,(78059/250000)⟩,
   ⟨areaIndex (0,3,5),true,(307427/1000000)⟩, ⟨areaIndex (0,3,4),true,(308609/1000000)⟩, ⟨areaIndex (0,1,4),true,(307197/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(3701/10000)⟩, ⟨areaIndex (1,2,7),true,(9449/100000)⟩, ⟨areaIndex (2,7,8),true,(15299/125000)⟩,
   ⟨areaIndex (3,5,8),true,(121427/1000000)⟩, ⟨areaIndex (3,4,8),true,(122609/1000000)⟩, ⟨areaIndex (0,1,8),true,(121197/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[142, 8, 130],⟨areaIndex (2,5,7),true,(38549/125000)⟩⟩, .regular ⟨.polynomial 29,[181, 160, 178, 165, 27],⟨areaIndex (1,2,5),true,(26461/250000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 149, 162, 152, 128],⟨areaIndex (2,5,9),true,(107183/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 161, 175, 162, 29],⟨areaIndex (3,5,7),true,(67341/500000)⟩⟩,
   .regular ⟨.polynomial 5,[154, 134, 146, 0, 24],⟨areaIndex (3,5,8),true,(60717/500000)⟩⟩, .regular ⟨.polynomial 32,[155, 136, 2, 144, 152, 19, 106],⟨areaIndex (2,4,7),true,(109099/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[170, 35, 165, 22, 4, 140, 106],⟨areaIndex (1,7,9),true,(24419/250000)⟩⟩, .regular ⟨.polynomial 34,[147, 0, 163, 141, 166, 138, 31],⟨areaIndex (5,7,9),true,(143629/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[179, 174, 3],⟨areaIndex (0,3,5),true,(153717/500000)⟩⟩, .regular ⟨.polynomial 14,[158, 3, 148],⟨areaIndex (2,3,4),true,(295099/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14],⟨areaIndex (0,1,3),false,(691391/1000000)⟩⟩, .regular ⟨.polynomial 15,[17],⟨areaIndex (0,3,4),false,(6299/10000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(6299/10000)⟩, ⟨areaIndex (0,1,3),false,(691391/1000000)⟩, ⟨areaIndex (2,3,4),true,(295099/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(153717/500000)⟩, ⟨areaIndex (5,7,9),true,(143629/1000000)⟩, ⟨areaIndex (1,7,9),true,(24419/250000)⟩,
   ⟨areaIndex (2,4,7),true,(109099/1000000)⟩, ⟨areaIndex (3,5,8),true,(60717/500000)⟩, ⟨areaIndex (3,5,7),true,(67341/500000)⟩,
   ⟨areaIndex (2,5,9),true,(107183/1000000)⟩, ⟨areaIndex (1,2,5),true,(26461/250000)⟩, ⟨areaIndex (2,5,7),true,(38549/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[17],⟨areaIndex (1,3,4),false,(692803/1000000)⟩⟩, .support 35 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [180, 33] ⟨areaIndex (0,2,5),true,(21183/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[3, 172, 186, 26, 142, 141],⟨areaIndex (0,5,7),false,(713193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[4, 173, 187, 27, 1, 13, 115],⟨areaIndex (2,5,7),false,(634513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 174, 188, 28, 7, 175],⟨areaIndex (3,5,7),true,(8419/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 27, 186, 188, 6, 4],⟨areaIndex (1,3,8),false,(295121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 148, 183, 184, 198, 16, 25],⟨areaIndex (1,2,8),true,(94869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[144, 2, 20, 177, 179, 166, 16],⟨areaIndex (2,7,9),true,(23583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[145, 15, 173, 22, 180, 167, 17],⟨areaIndex (2,8,9),true,(1523/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[3, 156, 34, 179, 177, 161, 153],⟨areaIndex (4,5,7),true,(61153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[120, 161, 16, 171, 3, 24, 177],⟨areaIndex (1,7,8),true,(25283/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[123, 6, 22, 172, 203, 29, 200],⟨areaIndex (0,1,7),true,(187217/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(187217/1000000)⟩, ⟨areaIndex (1,7,8),true,(25283/200000)⟩, ⟨areaIndex (4,5,7),true,(61153/500000)⟩,
   ⟨areaIndex (2,8,9),true,(1523/15625)⟩, ⟨areaIndex (2,7,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,8),true,(94869/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(295121/500000)⟩, ⟨areaIndex (3,5,7),true,(8419/62500)⟩, ⟨areaIndex (2,5,7),false,(634513/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(713193/1000000)⟩, ⟨areaIndex (0,2,5),true,(21183/200000)⟩, ⟨areaIndex (1,3,4),false,(692803/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[124, 19, 166, 24, 204, 30, 201],⟨areaIndex (0,1,8),true,(30353/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 155, 33, 167, 15, 165, 164],⟨areaIndex (3,4,8),true,(122621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 156, 34, 168, 176, 9],⟨areaIndex (3,5,8),true,(60731/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[148, 158, 161, 166, 27, 172, 6],⟨areaIndex (2,7,8),true,(122463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[129, 20, 162, 11, 192, 26, 188],⟨areaIndex (1,2,7),true,(94517/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 201, 187],⟨areaIndex (0,1,3),true,(373217/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 199, 185],⟨areaIndex (0,1,4),true,(76853/250000)⟩⟩, .regular ⟨.polynomial 22,[202, 200, 5],⟨areaIndex (0,3,4),true,(308621/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[203, 198, 5],⟨areaIndex (0,3,5),true,(153731/500000)⟩⟩, .regular ⟨.polynomial 24,[191, 10, 168],⟨areaIndex (1,3,8),true,(62483/200000)⟩⟩,
   .regular ⟨.polynomial 26,[183, 6, 169],⟨areaIndex (2,3,8),true,(308463/1000000)⟩⟩, .regular ⟨.polynomial 27,[177, 7, 165],⟨areaIndex (2,5,7),true,(308463/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(308463/1000000)⟩, ⟨areaIndex (2,3,8),true,(308463/1000000)⟩, ⟨areaIndex (1,3,8),true,(62483/200000)⟩,
   ⟨areaIndex (0,3,5),true,(153731/500000)⟩, ⟨areaIndex (0,3,4),true,(308621/1000000)⟩, ⟨areaIndex (0,1,4),true,(76853/250000)⟩,
   ⟨areaIndex (0,1,3),true,(373217/1000000)⟩, ⟨areaIndex (1,2,7),true,(94517/1000000)⟩, ⟨areaIndex (2,7,8),true,(122463/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(60731/500000)⟩, ⟨areaIndex (3,4,8),true,(122621/1000000)⟩, ⟨areaIndex (0,1,8),true,(30353/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[216, 195, 213, 200, 25],⟨areaIndex (1,2,5),true,(5293/50000)⟩⟩, .regular ⟨.polynomial 1,[0, 184, 197, 187, 163],⟨areaIndex (2,5,9),true,(21437/200000)⟩⟩,
   .regular ⟨.polynomial 32,[188, 169, 0, 177, 185, 16, 139],⟨areaIndex (2,4,7),true,(10911/100000)⟩⟩, .regular ⟨.polynomial 33,[203, 31, 198, 19, 2, 173, 139],⟨areaIndex (1,7,9),true,(611/6250)⟩⟩,
   .regular ⟨.polynomial 34,[180, 0, 196, 174, 199, 171, 27],⟨areaIndex (5,7,9),true,(28747/200000)⟩⟩, .regular ⟨.polynomial 14,[190, 2, 180],⟨areaIndex (2,3,4),true,(29511/100000)⟩⟩,
   .regular ⟨.polynomial 15,[10],⟨areaIndex (0,1,3),false,(691379/1000000)⟩⟩, .regular ⟨.polynomial 15,[13],⟨areaIndex (0,3,4),false,(626783/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13],⟨areaIndex (1,3,4),false,(173147/250000)⟩⟩, .support 35 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [212, 29] ⟨areaIndex (0,2,5),true,(105951/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[3, 204, 218, 22, 174, 173],⟨areaIndex (0,5,7),false,(71319/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[4, 205, 219, 23, 1, 10, 147],⟨areaIndex (2,5,7),false,(634501/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(634501/1000000)⟩, ⟨areaIndex (0,5,7),false,(71319/100000)⟩, ⟨areaIndex (0,2,5),true,(105951/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(173147/250000)⟩, ⟨areaIndex (0,3,4),false,(626783/1000000)⟩, ⟨areaIndex (0,1,3),false,(691379/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(29511/100000)⟩, ⟨areaIndex (5,7,9),true,(28747/200000)⟩, ⟨areaIndex (1,7,9),true,(611/6250)⟩,
   ⟨areaIndex (2,4,7),true,(10911/100000)⟩, ⟨areaIndex (2,5,9),true,(21437/200000)⟩, ⟨areaIndex (1,2,5),true,(5293/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 206, 220, 24, 15, 207],⟨areaIndex (3,5,7),true,(13471/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 23, 218, 220, 6, 4],⟨areaIndex (1,3,8),false,(147397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 180, 215, 216, 230, 13, 21],⟨areaIndex (1,2,8),true,(47437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[176, 24, 204, 17, 211, 198, 13],⟨areaIndex (2,8,9),true,(3899/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[2, 187, 29, 210, 208, 192, 184],⟨areaIndex (4,5,7),true,(122339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[151, 192, 14, 202, 2, 19, 208],⟨areaIndex (1,7,8),true,(63223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[154, 5, 18, 203, 234, 24, 231],⟨areaIndex (0,1,7),true,(188299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[155, 28, 197, 20, 235, 25, 232],⟨areaIndex (0,1,8),true,(30433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 186, 28, 198, 14, 196, 195],⟨areaIndex (3,4,8),true,(122623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 187, 29, 199, 207, 8],⟨areaIndex (3,5,8),true,(24293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[179, 189, 192, 197, 23, 203, 6],⟨areaIndex (2,7,8),true,(15309/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[160, 18, 193, 10, 223, 22, 219],⟨areaIndex (1,2,7),true,(94519/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94519/1000000)⟩, ⟨areaIndex (2,7,8),true,(15309/125000)⟩, ⟨areaIndex (3,5,8),true,(24293/200000)⟩,
   ⟨areaIndex (3,4,8),true,(122623/1000000)⟩, ⟨areaIndex (0,1,8),true,(30433/250000)⟩, ⟨areaIndex (0,1,7),true,(188299/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(63223/500000)⟩, ⟨areaIndex (4,5,7),true,(122339/1000000)⟩, ⟨areaIndex (2,8,9),true,(3899/40000)⟩,
   ⟨areaIndex (1,2,8),true,(47437/500000)⟩, ⟨areaIndex (1,3,8),false,(147397/250000)⟩, ⟨areaIndex (3,5,7),true,(13471/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[5, 232, 218],⟨areaIndex (0,1,3),true,(374299/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 230, 216],⟨areaIndex (0,1,4),true,(76933/250000)⟩⟩,
   .regular ⟨.polynomial 22,[233, 231, 5],⟨areaIndex (0,3,4),true,(308623/1000000)⟩⟩, .regular ⟨.polynomial 23,[234, 229, 5],⟨areaIndex (0,3,5),true,(61493/200000)⟩⟩,
   .regular ⟨.polynomial 24,[222, 10, 199],⟨areaIndex (1,3,8),true,(156223/500000)⟩⟩, .regular ⟨.polynomial 26,[214, 6, 200],⟨areaIndex (2,3,8),true,(38559/125000)⟩⟩,
   .regular ⟨.polynomial 27,[208, 7, 196],⟨areaIndex (2,5,7),true,(38559/125000)⟩⟩, .regular ⟨.polynomial 29,[247, 226, 244, 231, 24],⟨areaIndex (1,2,5),true,(52931/500000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 215, 228, 218, 194],⟨areaIndex (2,5,9),true,(53593/500000)⟩⟩, .regular ⟨.polynomial 32,[219, 200, 0, 208, 216, 16, 170],⟨areaIndex (2,4,7),true,(54557/500000)⟩⟩,
   .regular ⟨.polynomial 33,[234, 29, 229, 50, 2, 204, 170],⟨areaIndex (1,7,9),true,(97771/1000000)⟩⟩, .regular ⟨.polynomial 34,[211, 0, 227, 205, 230, 202, 26],⟨areaIndex (5,7,9),true,(71891/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(71891/500000)⟩, ⟨areaIndex (1,7,9),true,(97771/1000000)⟩, ⟨areaIndex (2,4,7),true,(54557/500000)⟩,
   ⟨areaIndex (2,5,9),true,(53593/500000)⟩, ⟨areaIndex (1,2,5),true,(52931/500000)⟩, ⟨areaIndex (2,5,7),true,(38559/125000)⟩,
   ⟨areaIndex (2,3,8),true,(38559/125000)⟩, ⟨areaIndex (1,3,8),true,(156223/500000)⟩, ⟨areaIndex (0,3,5),true,(61493/200000)⟩,
   ⟨areaIndex (0,3,4),true,(308623/1000000)⟩, ⟨areaIndex (0,1,4),true,(76933/250000)⟩, ⟨areaIndex (0,1,3),true,(374299/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[221, 2, 211],⟨areaIndex (2,3,4),true,(147557/500000)⟩⟩, .regular ⟨.polynomial 15,[10],⟨areaIndex (0,1,3),false,(691377/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12],⟨areaIndex (1,3,4),false,(173067/250000)⟩⟩, .support 35 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [242, 27] ⟨areaIndex (0,2,5),true,(52977/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[2, 234, 248, 21, 204, 203],⟨areaIndex (0,5,7),false,(713189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[3, 235, 249, 22, 1, 9, 177],⟨areaIndex (2,5,7),false,(1269/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[4, 236, 250, 23, 14, 237],⟨areaIndex (3,5,7),true,(134711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[2, 209, 244, 245, 259, 11, 19],⟨areaIndex (1,2,8),true,(759/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[205, 22, 233, 15, 240, 227, 11],⟨areaIndex (2,8,9),true,(24369/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[179, 220, 11, 230, 1, 16, 236],⟨areaIndex (1,7,8),true,(31613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[182, 3, 15, 231, 262, 21, 259],⟨areaIndex (0,1,7),true,(18867/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[183, 25, 225, 17, 263, 22, 260],⟨areaIndex (0,1,8),true,(121843/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(121843/1000000)⟩, ⟨areaIndex (0,1,7),true,(18867/100000)⟩, ⟨areaIndex (1,7,8),true,(31613/250000)⟩,
   ⟨areaIndex (2,8,9),true,(24369/250000)⟩, ⟨areaIndex (1,2,8),true,(759/8000)⟩, ⟨areaIndex (3,5,7),true,(134711/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(1269/2000)⟩, ⟨areaIndex (0,5,7),false,(713189/1000000)⟩, ⟨areaIndex (0,2,5),true,(52977/500000)⟩,
   ⟨areaIndex (1,3,4),false,(173067/250000)⟩, ⟨areaIndex (0,1,3),false,(691377/1000000)⟩, ⟨areaIndex (2,3,4),true,(147557/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 214, 25, 226, 11, 224, 223],⟨areaIndex (3,4,8),true,(1916/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[206, 216, 219, 224, 19, 230, 4],⟨areaIndex (2,7,8),true,(61237/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 258, 244],⟨areaIndex (0,1,3),true,(37467/100000)⟩⟩, .regular ⟨.polynomial 21,[3, 256, 242],⟨areaIndex (0,1,4),true,(307843/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[259, 257, 3],⟨areaIndex (0,3,4),true,(19289/62500)⟩⟩, .regular ⟨.polynomial 26,[238, 3, 224],⟨areaIndex (2,3,8),true,(154237/500000)⟩⟩,
   .regular ⟨.polynomial 27,[232, 4, 220],⟨areaIndex (2,5,7),true,(154237/500000)⟩⟩, .regular ⟨.polynomial 33,[255, 19, 250, 71, 23, 225, 191],⟨areaIndex (1,7,9),true,(6111/62500)⟩⟩,
   .regular ⟨.polynomial 34,[232, 0, 248, 226, 251, 223, 17],⟨areaIndex (5,7,9),true,(143849/1000000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (0,1,3),false,(43211/62500)⟩⟩,
   .regular ⟨.polynomial 15,[7],⟨areaIndex (0,3,4),false,(62533/100000)⟩⟩, .regular ⟨.polynomial 16,[7],⟨areaIndex (1,3,4),false,(692157/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(692157/1000000)⟩, ⟨areaIndex (0,3,4),false,(62533/100000)⟩, ⟨areaIndex (0,1,3),false,(43211/62500)⟩,
   ⟨areaIndex (5,7,9),true,(143849/1000000)⟩, ⟨areaIndex (1,7,9),true,(6111/62500)⟩, ⟨areaIndex (2,5,7),true,(154237/500000)⟩,
   ⟨areaIndex (2,3,8),true,(154237/500000)⟩, ⟨areaIndex (0,3,4),true,(19289/62500)⟩, ⟨areaIndex (0,1,4),true,(307843/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(37467/100000)⟩, ⟨areaIndex (2,7,8),true,(61237/500000)⟩, ⟨areaIndex (3,4,8),true,(1916/15625)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[2, 254, 268, 13, 20, 28, 196],⟨areaIndex (2,5,7),false,(634499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[2, 12, 266, 268, 3, 1],⟨areaIndex (1,3,8),false,(294533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[0, 233, 16, 256, 254, 238, 230],⟨areaIndex (4,5,7),true,(24473/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[199, 20, 8, 248, 279, 12, 276],⟨areaIndex (0,1,7),true,(47199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[200, 42, 242, 10, 280, 13, 277],⟨areaIndex (0,1,8),true,(121881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 231, 15, 243, 251, 22],⟨areaIndex (3,5,8),true,(60733/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 274, 260],⟨areaIndex (0,1,3),true,(93699/250000)⟩⟩, .regular ⟨.polynomial 21,[2, 272, 258],⟨areaIndex (0,1,4),true,(307881/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[254, 235, 35, 243, 251, 5, 205],⟨areaIndex (2,4,7),true,(109117/1000000)⟩⟩, .regular ⟨.polynomial 33,[269, 12, 264, 85, 37, 239, 205],⟨areaIndex (1,7,9),true,(97783/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[246, 0, 262, 240, 265, 237, 10],⟨areaIndex (5,7,9),true,(143873/1000000)⟩⟩, .regular ⟨.polynomial 14,[256, 2, 246],⟨areaIndex (2,3,4),true,(295117/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(295117/1000000)⟩, ⟨areaIndex (5,7,9),true,(143873/1000000)⟩, ⟨areaIndex (1,7,9),true,(97783/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(109117/1000000)⟩, ⟨areaIndex (0,1,4),true,(307881/1000000)⟩, ⟨areaIndex (0,1,3),true,(93699/250000)⟩,
   ⟨areaIndex (3,5,8),true,(60733/500000)⟩, ⟨areaIndex (0,1,8),true,(121881/1000000)⟩, ⟨areaIndex (0,1,7),true,(47199/250000)⟩,
   ⟨areaIndex (4,5,7),true,(24473/200000)⟩, ⟨areaIndex (1,3,8),false,(294533/500000)⟩, ⟨areaIndex (2,5,7),false,(634499/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[5],⟨areaIndex (0,3,4),false,(156301/250000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (1,3,4),false,(692119/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,4,5),false,(704883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[2, 26, 280, 282, 17, 1],⟨areaIndex (1,3,8),false,(29451/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[212, 33, 21, 261, 292, 9, 289],⟨areaIndex (0,1,7),true,(188839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[213, 11, 255, 23, 293, 10, 290],⟨areaIndex (0,1,8),true,(60947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[3, 246, 256, 259, 94, 245, 7],⟨areaIndex (7,8,9),true,(99887/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 287, 273],⟨areaIndex (0,1,3),true,(374839/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 285, 271],⟨areaIndex (0,1,4),true,(153947/500000)⟩⟩, .regular ⟨.polynomial 36,[252, 251, 2],⟨areaIndex (3,8,9),true,(285887/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[282, 11, 277, 98, 50, 252, 218],⟨areaIndex (1,7,9),true,(19557/200000)⟩⟩, .regular ⟨.polynomial 34,[259, 0, 275, 253, 278, 250, 9],⟨areaIndex (5,7,9),true,(143881/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(143881/1000000)⟩, ⟨areaIndex (1,7,9),true,(19557/200000)⟩, ⟨areaIndex (3,8,9),true,(285887/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(153947/500000)⟩, ⟨areaIndex (0,1,3),true,(374839/1000000)⟩, ⟨areaIndex (7,8,9),true,(99887/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(60947/500000)⟩, ⟨areaIndex (0,1,7),true,(188839/1000000)⟩, ⟨areaIndex (1,3,8),false,(29451/50000)⟩,
   ⟨areaIndex (2,4,5),false,(704883/1000000)⟩, ⟨areaIndex (1,3,4),false,(692119/1000000)⟩, ⟨areaIndex (0,3,4),false,(156301/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 16,[3],⟨areaIndex (1,3,4),false,(346053/500000)⟩⟩, .support 37 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [3, 9] ⟨areaIndex (1,3,9),true,(121279/1000000)⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[222, 43, 31, 271, 302, 6, 299],⟨areaIndex (0,1,7),true,(94427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 255, 265, 268, 103, 254, 3],⟨areaIndex (7,8,9),true,(6243/62500)⟩⟩,
   .regular ⟨.polynomial 20,[1, 296, 282],⟨areaIndex (0,1,3),true,(187427/500000)⟩⟩, .regular ⟨.polynomial 36,[260, 259, 1],⟨areaIndex (3,8,9),true,(4467/15625)⟩⟩,
   .regular ⟨.polynomial 38,[296, 4, 257, 1, 294, 284, 5],⟨areaIndex (0,7,9),true,(136749/1000000)⟩⟩, .regular ⟨.polynomial 33,[291, 7, 286, 107, 59, 261, 227],⟨areaIndex (1,7,9),true,(48893/500000)⟩⟩,
   .regular ⟨.polynomial 34,[268, 0, 284, 262, 287, 259, 7],⟨areaIndex (5,7,9),true,(35971/250000)⟩⟩, .regular ⟨.polynomial 39,[301, 2, 263],⟨areaIndex (0,3,9),true,(322749/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[51, 264, 1],⟨areaIndex (3,5,9),true,(74319/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(74319/200000)⟩, ⟨areaIndex (0,3,9),true,(322749/1000000)⟩, ⟨areaIndex (5,7,9),true,(35971/250000)⟩,
   ⟨areaIndex (1,7,9),true,(48893/500000)⟩, ⟨areaIndex (0,7,9),true,(136749/1000000)⟩, ⟨areaIndex (3,8,9),true,(4467/15625)⟩,
   ⟨areaIndex (0,1,3),true,(187427/500000)⟩, ⟨areaIndex (7,8,9),true,(6243/62500)⟩, ⟨areaIndex (0,1,7),true,(94427/500000)⟩,
   ⟨areaIndex (1,3,9),true,(121279/1000000)⟩, ⟨areaIndex (1,3,4),false,(346053/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(322749/1000000)⟩, ⟨areaIndex (0,7,9),true,(136749/1000000)⟩, ⟨areaIndex (1,2,7),true,(94519/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(60733/500000)⟩,
   ⟨areaIndex (3,5,9),true,(74319/200000)⟩, ⟨areaIndex (3,8,9),true,(4467/15625)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmStage0
