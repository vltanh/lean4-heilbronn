module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(37522456427/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (37522456427/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 0 2 3 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 0 2 3 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,7,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 8 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 5 0 2 3 4

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 3 0 7 8 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 8 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 8 0 2 3 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 8 2 3 4 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,2,3,4)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,3,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,5,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 8 1 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 13],⟨areaIndex (3,7,8),false,(269689/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 40, 24],⟨areaIndex (0,2,7),false,(254793/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 21],⟨areaIndex (3,4,7),false,(497539/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 25, 21],⟨areaIndex (3,4,8),false,(497539/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 25, 46, 36, 8],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[47, 24, 46, 28, 6],⟨areaIndex (0,2,7),true,(121371/500000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 22, 46, 31, 6],⟨areaIndex (0,3,4),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 30, 46, 32, 15],⟨areaIndex (3,4,7),true,(233739/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 31, 47, 32, 16],⟨areaIndex (3,5,7),true,(57361/250000)⟩⟩, .regular ⟨.polynomial 9,[48, 30, 46, 32, 17],⟨areaIndex (3,7,9),true,(102643/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 20, 43, 0, 9],⟨areaIndex (0,7,9),true,(65803/500000)⟩⟩, .regular ⟨.polynomial 11,[41, 30, 38, 34, 8],⟨areaIndex (1,2,7),true,(104301/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(104301/1000000)⟩, ⟨areaIndex (0,7,9),true,(65803/500000)⟩, ⟨areaIndex (3,7,9),true,(102643/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(57361/250000)⟩, ⟨areaIndex (3,4,7),true,(233739/1000000)⟩, ⟨areaIndex (0,3,4),true,(133709/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(121371/500000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (3,4,8),false,(497539/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(497539/1000000)⟩, ⟨areaIndex (0,2,7),false,(254793/500000)⟩, ⟨areaIndex (3,7,8),false,(269689/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 24, 30, 26, 8],⟨areaIndex (2,8,9),true,(104301/1000000)⟩⟩, .regular ⟨.polynomial 13,[38, 46, 32, 51, 36, 48, 10],⟨areaIndex (0,2,8),true,(24907/125000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 27, 37, 49, 53, 32, 12],⟨areaIndex (3,4,8),true,(97273/500000)⟩⟩, .regular ⟨.polynomial 15,[57, 25, 36, 48, 10, 30, 21],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 10, 39],⟨areaIndex (0,3,7),false,(136461/250000)⟩⟩, .regular ⟨.polynomial 17,[5, 47, 40],⟨areaIndex (1,2,3),true,(290301/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 41, 9],⟨areaIndex (2,5,7),false,(8037/12500)⟩⟩, .regular ⟨.polynomial 19,[42, 3, 34],⟨areaIndex (2,3,8),true,(72861/250000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 4, 33],⟨areaIndex (2,4,7),true,(72861/250000)⟩⟩, .regular ⟨.polynomial 21,[39, 8, 33],⟨areaIndex (2,4,9),true,(290301/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[37, 12, 32],⟨areaIndex (3,8,9),true,(288643/1000000)⟩⟩, .regular ⟨.polynomial 23,[69],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (3,8,9),true,(288643/1000000)⟩, ⟨areaIndex (2,4,9),true,(290301/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(72861/250000)⟩, ⟨areaIndex (2,3,8),true,(72861/250000)⟩, ⟨areaIndex (2,5,7),false,(8037/12500)⟩,
   ⟨areaIndex (1,2,3),true,(290301/1000000)⟩, ⟨areaIndex (0,3,7),false,(136461/250000)⟩, ⟨areaIndex (2,7,8),true,(26361/250000)⟩,
   ⟨areaIndex (3,4,8),true,(97273/500000)⟩, ⟨areaIndex (0,2,8),true,(24907/125000)⟩, ⟨areaIndex (2,8,9),true,(104301/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [58, 5] ⟨areaIndex (0,2,5),true,(103647/1000000)⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(290301/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 26,[51],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 27,[53],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[38, 58, 67, 72, 65, 57, 45],⟨areaIndex (4,5,8),true,(94441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[38, 53, 69, 24, 74, 33, 32],⟨areaIndex (1,5,7),false,(101011/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[39, 54, 70, 25, 72, 32],⟨areaIndex (2,4,7),false,(482831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[40, 55, 71, 26, 7, 5],⟨areaIndex (2,5,7),false,(513343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[16, 48, 66, 71, 70, 22],⟨areaIndex (0,8,9),true,(28133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[17, 49, 67, 72, 81, 16, 22],⟨areaIndex (1,2,8),true,(128541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, false⟩,[41, 25, 24, 74, 11, 40],⟨areaIndex (0,4,7),false,(18469/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(18469/25000)⟩, ⟨areaIndex (1,2,8),true,(128541/1000000)⟩, ⟨areaIndex (0,8,9),true,(28133/200000)⟩,
   ⟨areaIndex (2,5,7),false,(513343/1000000)⟩, ⟨areaIndex (2,4,7),false,(482831/1000000)⟩, ⟨areaIndex (1,5,7),false,(101011/125000)⟩,
   ⟨areaIndex (4,5,8),true,(94441/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(290301/1000000)⟩, ⟨areaIndex (0,2,5),true,(103647/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[42, 13, 2, 74, 42],⟨areaIndex (3,8,9),false,(8648/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[1, 50, 70, 72, 32, 15, 54],⟨areaIndex (2,8,9),true,(59703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[39, 30, 17, 61, 46, 31],⟨areaIndex (0,3,7),false,(95503/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[40, 31, 18, 62, 40],⟨areaIndex (3,4,7),false,(97019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[41, 25, 58, 20, 87, 86, 85],⟨areaIndex (0,1,8),true,(29287/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[42, 26, 59, 21, 15, 72, 69],⟨areaIndex (1,5,8),true,(90343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[43, 27, 60, 22, 66, 62],⟨areaIndex (2,5,8),true,(109651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 56, 27, 61, 18, 79, 77],⟨areaIndex (0,5,8),true,(32719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 55, 28, 1, 69, 60, 36],⟨areaIndex (3,4,8),true,(115971/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[8, 55, 35, 60, 82, 11],⟨areaIndex (0,7,9),true,(142699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 56, 36, 61, 28, 11, 78],⟨areaIndex (1,2,7),true,(132743/1000000)⟩⟩, .regular ⟨.polynomial 28,[80, 31],⟨areaIndex (0,2,3),true,(352647/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(352647/500000)⟩, ⟨areaIndex (1,2,7),true,(132743/1000000)⟩, ⟨areaIndex (0,7,9),true,(142699/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(115971/500000)⟩, ⟨areaIndex (0,5,8),true,(32719/250000)⟩, ⟨areaIndex (2,5,8),true,(109651/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(90343/500000)⟩, ⟨areaIndex (0,1,8),true,(29287/250000)⟩, ⟨areaIndex (3,4,7),false,(97019/200000)⟩,
   ⟨areaIndex (0,3,7),false,(95503/200000)⟩, ⟨areaIndex (2,8,9),true,(59703/500000)⟩, ⟨areaIndex (3,8,9),false,(8648/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[7, 86, 77],⟨areaIndex (0,1,3),true,(75787/250000)⟩⟩, .regular ⟨.polynomial 30,[5, 82, 60],⟨areaIndex (0,5,7),true,(79219/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 80, 73],⟨areaIndex (1,2,3),true,(318743/1000000)⟩⟩, .regular ⟨.polynomial 3,[52, 69, 6],⟨areaIndex (2,3,8),false,(544597/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[70, 14, 64],⟨areaIndex (2,4,9),true,(152703/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 37, 64],⟨areaIndex (2,5,7),true,(61619/200000)⟩⟩,
   .regular ⟨.polynomial 34,[92, 8, 91, 87, 15],⟨areaIndex (0,8,9),true,(81477/500000)⟩⟩, .regular ⟨.polynomial 4,[102, 76, 7, 87, 59],⟨areaIndex (0,2,9),true,(4279/40000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 35, 97, 79, 57],⟨areaIndex (0,2,7),true,(256459/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 3, 31, 80, 30],⟨areaIndex (1,2,7),true,(69019/500000)⟩⟩,
   .regular ⟨.polynomial 36,[99, 74, 94, 83, 29],⟨areaIndex (0,3,4),true,(13397/50000)⟩⟩, .regular ⟨.polynomial 36,[100, 75, 95, 84, 35],⟨areaIndex (2,4,5),true,(28429/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(28429/250000)⟩, ⟨areaIndex (0,3,4),true,(13397/50000)⟩, ⟨areaIndex (1,2,7),true,(69019/500000)⟩,
   ⟨areaIndex (0,2,7),true,(256459/1000000)⟩, ⟨areaIndex (0,2,9),true,(4279/40000)⟩, ⟨areaIndex (0,8,9),true,(81477/500000)⟩,
   ⟨areaIndex (2,5,7),true,(61619/200000)⟩, ⟨areaIndex (2,4,9),true,(152703/500000)⟩, ⟨areaIndex (2,3,8),false,(544597/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(318743/1000000)⟩, ⟨areaIndex (0,5,7),true,(79219/250000)⟩, ⟨areaIndex (0,1,3),true,(75787/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[104, 6, 10, 34, 29],⟨areaIndex (0,2,5),true,(149293/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 77, 97, 85, 32],⟨areaIndex (0,3,5),true,(128147/500000)⟩⟩,
   .regular ⟨.polynomial 39,[87, 18, 78, 48, 2, 100, 35],⟨areaIndex (0,4,8),true,(132231/1000000)⟩⟩, .regular ⟨.polynomial 13,[88, 96, 42, 101, 86, 0, 23],⟨areaIndex (0,2,8),true,(8571/40000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 92, 89, 108, 5, 38, 66],⟨areaIndex (0,2,4),true,(13689/62500)⟩⟩, .regular ⟨.polynomial 41,[98, 86, 75, 17, 10, 88, 13],⟨areaIndex (0,7,9),true,(3283/20000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 36, 4, 84, 5, 21, 39],⟨areaIndex (0,4,8),true,(27579/200000)⟩⟩, .regular ⟨.polynomial 43,[19, 78, 90, 23, 106, 24, 65],⟨areaIndex (3,5,8),true,(53159/250000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 78, 89, 101, 12, 83, 74],⟨areaIndex (2,7,8),true,(106957/1000000)⟩⟩, .regular ⟨.polynomial 44,[94, 80, 85, 0, 9, 84, 42],⟨areaIndex (4,7,8),true,(46893/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 100, 93],⟨areaIndex (1,2,3),true,(162019/500000)⟩⟩, .regular ⟨.polynomial 45,[100, 29, 3],⟨areaIndex (1,3,5),true,(243161/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(243161/500000)⟩, ⟨areaIndex (1,2,3),true,(162019/500000)⟩, ⟨areaIndex (4,7,8),true,(46893/500000)⟩,
   ⟨areaIndex (2,7,8),true,(106957/1000000)⟩, ⟨areaIndex (3,5,8),true,(53159/250000)⟩, ⟨areaIndex (0,4,8),true,(27579/200000)⟩,
   ⟨areaIndex (0,7,9),true,(3283/20000)⟩, ⟨areaIndex (0,2,4),true,(13689/62500)⟩, ⟨areaIndex (0,2,8),true,(8571/40000)⟩,
   ⟨areaIndex (0,4,8),true,(132231/1000000)⟩, ⟨areaIndex (0,3,5),true,(128147/500000)⟩, ⟨areaIndex (0,2,5),true,(149293/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[95, 3, 87],⟨areaIndex (2,3,8),true,(292957/1000000)⟩⟩, .regular ⟨.polynomial 20,[91, 4, 3],⟨areaIndex (2,4,7),true,(293743/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[31, 5, 85],⟨areaIndex (2,5,7),true,(38701/125000)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (0,3,4),false,(174213/250000)⟩⟩,
   .support 24 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [26, 43] ⟨areaIndex (0,2,5),true,(157867/1000000)⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(162019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[86, 101, 117, 21, 13, 79],⟨areaIndex (2,4,7),false,(479517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[87, 102, 118, 22, 2, 52],⟨areaIndex (2,5,7),false,(507623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[88, 103, 119, 23, 21, 105],⟨areaIndex (3,4,7),true,(247899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[89, 104, 120, 24, 19, 105],⟨areaIndex (3,5,7),true,(24667/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[43, 97, 115, 120, 119, 16],⟨areaIndex (0,8,9),true,(167131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[44, 98, 116, 121, 130, 12, 25],⟨areaIndex (1,2,8),true,(9173/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(9173/62500)⟩, ⟨areaIndex (0,8,9),true,(167131/1000000)⟩, ⟨areaIndex (3,5,7),true,(24667/100000)⟩,
   ⟨areaIndex (3,4,7),true,(247899/1000000)⟩, ⟨areaIndex (2,5,7),false,(507623/1000000)⟩, ⟨areaIndex (2,4,7),false,(479517/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(162019/500000)⟩, ⟨areaIndex (0,2,5),true,(157867/1000000)⟩, ⟨areaIndex (0,3,4),false,(174213/250000)⟩,
   ⟨areaIndex (2,5,7),true,(38701/125000)⟩, ⟨areaIndex (2,4,7),true,(293743/1000000)⟩, ⟨areaIndex (2,3,8),true,(292957/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,4, false⟩,[90, 74, 18, 123, 8, 89],⟨areaIndex (0,4,7),false,(145429/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[91, 62, 2, 123, 91],⟨areaIndex (3,8,9),false,(263503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[1, 16, 119, 19, 30, 33, 103],⟨areaIndex (2,8,9),true,(7623/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[88, 6, 13, 110, 95, 28],⟨areaIndex (0,3,7),false,(115207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[89, 7, 14, 111, 89],⟨areaIndex (3,4,7),false,(120699/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[90, 44, 107, 16, 136, 40, 134],⟨areaIndex (0,1,8),true,(119753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[91, 45, 108, 17, 12, 18, 118],⟨areaIndex (1,5,8),true,(40929/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[92, 46, 109, 18, 115, 31],⟨areaIndex (2,5,8),true,(112537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[65, 10, 17, 115, 99, 16, 128],⟨areaIndex (0,4,7),false,(11228/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[14, 23, 24, 111, 16, 129, 43],⟨areaIndex (0,5,8),true,(74553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 105, 25, 2, 119, 110, 13],⟨areaIndex (3,4,8),true,(237447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 105, 85, 110, 24, 11, 127],⟨areaIndex (1,2,7),true,(144243/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(144243/1000000)⟩, ⟨areaIndex (3,4,8),true,(237447/1000000)⟩, ⟨areaIndex (0,5,8),true,(74553/500000)⟩,
   ⟨areaIndex (0,4,7),false,(11228/15625)⟩, ⟨areaIndex (2,5,8),true,(112537/1000000)⟩, ⟨areaIndex (1,5,8),true,(40929/200000)⟩,
   ⟨areaIndex (0,1,8),true,(119753/1000000)⟩, ⟨areaIndex (3,4,7),false,(120699/250000)⟩, ⟨areaIndex (0,3,7),false,(115207/250000)⟩,
   ⟨areaIndex (2,8,9),true,(7623/62500)⟩, ⟨areaIndex (3,8,9),false,(263503/500000)⟩, ⟨areaIndex (0,4,7),false,(145429/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[129, 27],⟨areaIndex (0,2,3),true,(706807/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 135, 126],⟨areaIndex (0,1,3),true,(305753/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 131, 109],⟨areaIndex (0,5,7),true,(167553/500000)⟩⟩, .regular ⟨.polynomial 31,[3, 129, 122],⟨areaIndex (1,2,3),true,(330243/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[101, 118, 5],⟨areaIndex (2,3,8),false,(134773/250000)⟩⟩, .regular ⟨.polynomial 32,[119, 14, 113],⟨areaIndex (2,4,9),true,(4812/15625)⟩⟩,
   .regular ⟨.polynomial 33,[10, 33, 113],⟨areaIndex (2,5,7),true,(156247/500000)⟩⟩, .regular ⟨.polynomial 34,[141, 37, 140, 136, 15],⟨areaIndex (0,8,9),true,(173183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[151, 125, 7, 136, 108],⟨areaIndex (0,2,9),true,(53589/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 31, 40, 128, 106],⟨areaIndex (0,2,7),true,(52439/200000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 3, 28, 129, 79],⟨areaIndex (1,2,7),true,(73503/500000)⟩⟩, .regular ⟨.polynomial 36,[42, 123, 143, 132, 78],⟨areaIndex (0,3,4),true,(277487/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(277487/1000000)⟩, ⟨areaIndex (1,2,7),true,(73503/500000)⟩, ⟨areaIndex (0,2,7),true,(52439/200000)⟩,
   ⟨areaIndex (0,2,9),true,(53589/500000)⟩, ⟨areaIndex (0,8,9),true,(173183/1000000)⟩, ⟨areaIndex (2,5,7),true,(156247/500000)⟩,
   ⟨areaIndex (2,4,9),true,(4812/15625)⟩, ⟨areaIndex (2,3,8),false,(134773/250000)⟩, ⟨areaIndex (1,2,3),true,(330243/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(167553/500000)⟩, ⟨areaIndex (0,1,3),true,(305753/1000000)⟩, ⟨areaIndex (0,2,3),true,(706807/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[43, 124, 144, 133, 32],⟨areaIndex (2,4,5),true,(121849/1000000)⟩⟩, .regular ⟨.polynomial 37,[153, 6, 10, 31, 78],⟨areaIndex (0,2,5),true,(170339/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 126, 146, 134, 81],⟨areaIndex (0,3,5),true,(262691/1000000)⟩⟩, .regular ⟨.polynomial 39,[136, 17, 127, 47, 2, 149, 84],⟨areaIndex (0,4,8),true,(74277/500000)⟩⟩,
   .regular ⟨.polynomial 13,[137, 145, 38, 150, 135, 0, 23],⟨areaIndex (0,2,8),true,(109441/500000)⟩⟩, .regular ⟨.polynomial 40,[16, 141, 138, 157, 5, 35, 115],⟨areaIndex (0,2,4),true,(231439/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[147, 135, 124, 17, 10, 137, 13],⟨areaIndex (0,7,9),true,(41963/250000)⟩⟩, .regular ⟨.polynomial 43,[18, 126, 138, 21, 154, 23, 113],⟨areaIndex (3,5,8),true,(217819/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 126, 137, 149, 11, 131, 122],⟨areaIndex (2,7,8),true,(2679/25000)⟩⟩, .regular ⟨.polynomial 44,[142, 128, 133, 0, 8, 132, 90],⟨areaIndex (4,7,8),true,(94641/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 148, 141],⟨areaIndex (1,2,3),true,(166503/500000)⟩⟩, .regular ⟨.polynomial 45,[148, 28, 3],⟨areaIndex (1,3,5),true,(64433/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(64433/125000)⟩, ⟨areaIndex (1,2,3),true,(166503/500000)⟩, ⟨areaIndex (4,7,8),true,(94641/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(2679/25000)⟩, ⟨areaIndex (3,5,8),true,(217819/1000000)⟩, ⟨areaIndex (0,7,9),true,(41963/250000)⟩,
   ⟨areaIndex (0,2,4),true,(231439/1000000)⟩, ⟨areaIndex (0,2,8),true,(109441/500000)⟩, ⟨areaIndex (0,4,8),true,(74277/500000)⟩,
   ⟨areaIndex (0,3,5),true,(262691/1000000)⟩, ⟨areaIndex (0,2,5),true,(170339/1000000)⟩, ⟨areaIndex (2,4,5),true,(121849/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[143, 3, 135],⟨areaIndex (2,3,8),true,(7329/25000)⟩⟩, .regular ⟨.polynomial 20,[139, 4, 3],⟨areaIndex (2,4,7),true,(294801/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 5, 133],⟨areaIndex (2,5,7),true,(312697/1000000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (0,3,4),false,(694247/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(166503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[133, 148, 164, 19, 11, 126],⟨areaIndex (2,4,7),false,(7472/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[134, 149, 165, 20, 16, 99],⟨areaIndex (2,5,7),false,(506307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[135, 150, 166, 21, 19, 152],⟨areaIndex (3,4,7),true,(124453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[136, 151, 167, 22, 17, 152],⟨areaIndex (3,5,7),true,(49469/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[36, 11, 162, 17, 24, 27, 146],⟨areaIndex (2,8,9),true,(1917/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[131, 2, 8, 153, 138, 22],⟨areaIndex (0,3,7),false,(229367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[132, 3, 9, 154, 132],⟨areaIndex (3,4,7),false,(240869/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(240869/500000)⟩, ⟨areaIndex (0,3,7),false,(229367/500000)⟩, ⟨areaIndex (2,8,9),true,(1917/15625)⟩,
   ⟨areaIndex (3,5,7),true,(49469/200000)⟩, ⟨areaIndex (3,4,7),true,(124453/500000)⟩, ⟨areaIndex (2,5,7),false,(506307/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(7472/15625)⟩, ⟨areaIndex (1,2,5),true,(166503/500000)⟩, ⟨areaIndex (0,3,4),false,(694247/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(312697/1000000)⟩, ⟨areaIndex (2,4,7),true,(294801/1000000)⟩, ⟨areaIndex (2,3,8),true,(7329/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[133, 37, 150, 11, 7, 12, 160],⟨areaIndex (1,5,8),true,(211593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[134, 38, 151, 12, 157, 24],⟨areaIndex (2,5,8),true,(57653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[107, 5, 11, 157, 141, 10, 170],⟨areaIndex (0,4,7),false,(143413/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[108, 6, 12, 158, 16, 10],⟨areaIndex (1,2,7),true,(18619/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[109, 20, 2, 15, 183, 38, 180],⟨areaIndex (0,1,8),true,(120047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 19, 20, 155, 27, 173, 38],⟨areaIndex (0,5,8),true,(155389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 149, 21, 4, 163, 154, 10],⟨areaIndex (3,4,8),true,(238899/1000000)⟩⟩, .regular ⟨.polynomial 28,[172, 22],⟨areaIndex (0,2,3),true,(70701/100000)⟩⟩,
   .regular ⟨.polynomial 0,[155, 22],⟨areaIndex (2,3,4),true,(694491/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 179, 170],⟨areaIndex (0,1,3),true,(306047/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 175, 153],⟨areaIndex (0,5,7),true,(341389/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 173, 166],⟨areaIndex (1,2,3),true,(41869/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(41869/125000)⟩, ⟨areaIndex (0,5,7),true,(341389/1000000)⟩, ⟨areaIndex (0,1,3),true,(306047/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(694491/1000000)⟩, ⟨areaIndex (0,2,3),true,(70701/100000)⟩, ⟨areaIndex (3,4,8),true,(238899/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(155389/1000000)⟩, ⟨areaIndex (0,1,8),true,(120047/1000000)⟩, ⟨areaIndex (1,2,7),true,(18619/125000)⟩,
   ⟨areaIndex (0,4,7),false,(143413/200000)⟩, ⟨areaIndex (2,5,8),true,(57653/500000)⟩, ⟨areaIndex (1,5,8),true,(211593/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 3,[145, 162, 5],⟨areaIndex (2,3,8),false,(13441/25000)⟩⟩, .regular ⟨.polynomial 32,[163, 15, 157],⟨areaIndex (2,4,9),true,(19293/62500)⟩⟩,
   .regular ⟨.polynomial 33,[12, 29, 157],⟨areaIndex (2,5,7),true,(157733/500000)⟩⟩, .regular ⟨.polynomial 34,[185, 32, 184, 180, 16],⟨areaIndex (0,8,9),true,(43681/250000)⟩⟩,
   .regular ⟨.polynomial 4,[195, 169, 8, 180, 152],⟨areaIndex (0,2,9),true,(21441/200000)⟩⟩, .regular ⟨.polynomial 5,[9, 27, 35, 172, 150],⟨areaIndex (0,2,7),true,(264451/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 3, 25, 173, 123],⟨areaIndex (1,2,7),true,(30129/200000)⟩⟩, .regular ⟨.polynomial 36,[37, 167, 187, 10, 122],⟨areaIndex (0,3,4),true,(28141/100000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 168, 188, 11, 28],⟨areaIndex (2,4,5),true,(24807/200000)⟩⟩, .regular ⟨.polynomial 37,[197, 6, 10, 28, 122],⟨areaIndex (0,2,5),true,(176989/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 170, 190, 178, 125],⟨areaIndex (0,3,5),true,(33089/125000)⟩⟩, .regular ⟨.polynomial 39,[14, 17, 171, 42, 2, 193, 128],⟨areaIndex (0,4,8),true,(77071/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(77071/500000)⟩, ⟨areaIndex (0,3,5),true,(33089/125000)⟩, ⟨areaIndex (0,2,5),true,(176989/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(24807/200000)⟩, ⟨areaIndex (0,3,4),true,(28141/100000)⟩, ⟨areaIndex (1,2,7),true,(30129/200000)⟩,
   ⟨areaIndex (0,2,7),true,(264451/1000000)⟩, ⟨areaIndex (0,2,9),true,(21441/200000)⟩, ⟨areaIndex (0,8,9),true,(43681/250000)⟩,
   ⟨areaIndex (2,5,7),true,(157733/500000)⟩, ⟨areaIndex (2,4,9),true,(19293/62500)⟩, ⟨areaIndex (2,3,8),false,(13441/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[15, 189, 34, 194, 179, 0, 24],⟨areaIndex (0,2,8),true,(220741/1000000)⟩⟩, .regular ⟨.polynomial 40,[17, 185, 16, 201, 5, 32, 159],⟨areaIndex (0,2,4),true,(235339/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[191, 179, 168, 18, 10, 181, 13],⟨areaIndex (0,7,9),true,(168607/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 170, 182, 21, 198, 25, 157],⟨areaIndex (3,5,8),true,(220519/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 170, 181, 193, 11, 175, 166],⟨areaIndex (2,7,8),true,(107187/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 172, 177, 0, 8, 176, 134],⟨areaIndex (4,7,8),true,(47459/500000)⟩⟩,
   .regular ⟨.polynomial 47,[170, 38, 21],⟨areaIndex (0,2,4),false,(440671/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 193, 186],⟨areaIndex (1,2,3),true,(67329/200000)⟩⟩,
   .regular ⟨.polynomial 45,[193, 31, 4],⟨areaIndex (1,3,5),true,(65639/125000)⟩⟩, .regular ⟨.polynomial 19,[188, 4, 180],⟨areaIndex (2,3,8),true,(293187/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[184, 5, 4],⟨areaIndex (2,4,7),true,(59021/200000)⟩⟩, .regular ⟨.polynomial 46,[33, 6, 178],⟨areaIndex (2,5,7),true,(315493/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(315493/1000000)⟩, ⟨areaIndex (2,4,7),true,(59021/200000)⟩, ⟨areaIndex (2,3,8),true,(293187/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(65639/125000)⟩, ⟨areaIndex (1,2,3),true,(67329/200000)⟩, ⟨areaIndex (0,2,4),false,(440671/500000)⟩,
   ⟨areaIndex (4,7,8),true,(47459/500000)⟩, ⟨areaIndex (2,7,8),true,(107187/1000000)⟩, ⟨areaIndex (3,5,8),true,(220519/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(168607/1000000)⟩, ⟨areaIndex (0,2,4),true,(235339/1000000)⟩, ⟨areaIndex (0,2,8),true,(220741/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[26],⟨areaIndex (0,3,4),false,(693953/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(67329/200000)⟩⟩,
   .regular ⟨.polynomial 27,[29],⟨areaIndex (2,4,5),false,(305509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[179, 194, 210, 21, 13, 172],⟨areaIndex (2,4,7),false,(119449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[180, 195, 211, 22, 18, 145],⟨areaIndex (2,5,7),false,(252803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[181, 196, 212, 23, 21, 32],⟨areaIndex (3,4,7),true,(9979/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[182, 197, 213, 24, 19, 198],⟨areaIndex (3,5,7),true,(123779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[40, 13, 208, 19, 26, 29, 192],⟨areaIndex (2,8,9),true,(61427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[177, 2, 9, 199, 177],⟨areaIndex (3,4,7),false,(240717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[178, 38, 195, 11, 7, 12, 205],⟨areaIndex (1,5,8),true,(53501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[179, 39, 196, 12, 202, 25],⟨areaIndex (2,5,8),true,(116047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[152, 4, 11, 202, 187, 24],⟨areaIndex (0,3,7),false,(457397/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(457397/1000000)⟩, ⟨areaIndex (2,5,8),true,(116047/1000000)⟩, ⟨areaIndex (1,5,8),true,(53501/250000)⟩,
   ⟨areaIndex (3,4,7),false,(240717/500000)⟩, ⟨areaIndex (2,8,9),true,(61427/500000)⟩, ⟨areaIndex (3,5,7),true,(123779/500000)⟩,
   ⟨areaIndex (3,4,7),true,(9979/40000)⟩, ⟨areaIndex (2,5,7),false,(252803/500000)⟩, ⟨areaIndex (2,4,7),false,(119449/250000)⟩,
   ⟨areaIndex (2,4,5),false,(305509/1000000)⟩, ⟨areaIndex (1,2,5),true,(67329/200000)⟩, ⟨areaIndex (0,3,4),false,(693953/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[153, 5, 12, 203, 17, 11, 216],⟨areaIndex (0,4,7),false,(22383/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[154, 6, 13, 204, 17, 11],⟨areaIndex (1,2,7),true,(151617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[155, 22, 3, 16, 229, 40, 226],⟨areaIndex (0,1,8),true,(60129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 21, 22, 201, 29, 219, 40],⟨areaIndex (0,5,8),true,(9877/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 195, 23, 5, 43, 200, 10],⟨areaIndex (3,4,8),true,(239551/1000000)⟩⟩, .regular ⟨.polynomial 28,[218, 24],⟨areaIndex (0,2,3),true,(707037/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[201, 24],⟨areaIndex (2,3,4),true,(43423/62500)⟩⟩, .regular ⟨.polynomial 29,[4, 225, 216],⟨areaIndex (0,1,3),true,(153129/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 221, 199],⟨areaIndex (0,5,7),true,(10751/31250)⟩⟩, .regular ⟨.polynomial 31,[7, 219, 212],⟨areaIndex (1,2,3),true,(337617/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[191, 208, 5],⟨areaIndex (2,3,8),false,(134247/250000)⟩⟩, .regular ⟨.polynomial 32,[209, 15, 203],⟨areaIndex (2,4,9),true,(154427/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(154427/500000)⟩, ⟨areaIndex (2,3,8),false,(134247/250000)⟩, ⟨areaIndex (1,2,3),true,(337617/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(10751/31250)⟩, ⟨areaIndex (0,1,3),true,(153129/500000)⟩, ⟨areaIndex (2,3,4),true,(43423/62500)⟩,
   ⟨areaIndex (0,2,3),true,(707037/1000000)⟩, ⟨areaIndex (3,4,8),true,(239551/1000000)⟩, ⟨areaIndex (0,5,8),true,(9877/62500)⟩,
   ⟨areaIndex (0,1,8),true,(60129/500000)⟩, ⟨areaIndex (1,2,7),true,(151617/1000000)⟩, ⟨areaIndex (0,4,7),false,(22383/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[13, 31, 203],⟨areaIndex (2,5,7),true,(158117/500000)⟩⟩, .regular ⟨.polynomial 34,[231, 34, 230, 226, 13],⟨areaIndex (0,8,9),true,(175389/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[241, 215, 8, 226, 198],⟨areaIndex (0,2,9),true,(107209/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 28, 37, 218, 196],⟨areaIndex (0,2,7),true,(2121/8000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 3, 26, 219, 169],⟨areaIndex (1,2,7),true,(152231/1000000)⟩⟩, .regular ⟨.polynomial 36,[39, 213, 233, 10, 26],⟨areaIndex (0,3,4),true,(283133/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[40, 214, 234, 11, 29],⟨areaIndex (2,4,5),true,(15581/125000)⟩⟩, .regular ⟨.polynomial 37,[243, 6, 10, 29, 168],⟨areaIndex (0,2,5),true,(44929/250000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 216, 236, 224, 29],⟨areaIndex (0,3,5),true,(265967/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 17, 217, 44, 2, 239, 174],⟨areaIndex (0,4,8),true,(39117/250000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 235, 35, 240, 225, 0, 25],⟨areaIndex (0,2,8),true,(110721/500000)⟩⟩, .regular ⟨.polynomial 40,[17, 231, 16, 247, 5, 33, 205],⟨areaIndex (0,2,4),true,(59247/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(59247/250000)⟩, ⟨areaIndex (0,2,8),true,(110721/500000)⟩, ⟨areaIndex (0,4,8),true,(39117/250000)⟩,
   ⟨areaIndex (0,3,5),true,(265967/1000000)⟩, ⟨areaIndex (0,2,5),true,(44929/250000)⟩, ⟨areaIndex (2,4,5),true,(15581/125000)⟩,
   ⟨areaIndex (0,3,4),true,(283133/1000000)⟩, ⟨areaIndex (1,2,7),true,(152231/1000000)⟩, ⟨areaIndex (0,2,7),true,(2121/8000)⟩,
   ⟨areaIndex (0,2,9),true,(107209/1000000)⟩, ⟨areaIndex (0,8,9),true,(175389/1000000)⟩, ⟨areaIndex (2,5,7),true,(158117/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[237, 225, 214, 18, 10, 227, 13],⟨areaIndex (0,7,9),true,(42233/250000)⟩⟩, .regular ⟨.polynomial 43,[19, 216, 228, 21, 244, 26, 203],⟨areaIndex (3,5,8),true,(55353/250000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 216, 227, 239, 11, 221, 212],⟨areaIndex (2,7,8),true,(10719/100000)⟩⟩, .regular ⟨.polynomial 44,[20, 218, 223, 0, 8, 222, 180],⟨areaIndex (4,7,8),true,(9501/100000)⟩⟩,
   .regular ⟨.polynomial 47,[216, 39, 21],⟨areaIndex (0,2,4),false,(880771/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 239, 232],⟨areaIndex (1,2,3),true,(338231/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[239, 32, 4],⟨areaIndex (1,3,5),true,(16513/31250)⟩⟩, .regular ⟨.polynomial 19,[234, 4, 226],⟨areaIndex (2,3,8),true,(29319/100000)⟩⟩,
   .regular ⟨.polynomial 20,[230, 5, 4],⟨areaIndex (2,4,7),true,(369/1250)⟩⟩, .regular ⟨.polynomial 46,[34, 6, 224],⟨areaIndex (2,5,7),true,(316237/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26],⟨areaIndex (0,3,4),false,(346871/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(338231/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(338231/1000000)⟩, ⟨areaIndex (0,3,4),false,(346871/500000)⟩, ⟨areaIndex (2,5,7),true,(316237/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(369/1250)⟩, ⟨areaIndex (2,3,8),true,(29319/100000)⟩, ⟨areaIndex (1,3,5),true,(16513/31250)⟩,
   ⟨areaIndex (1,2,3),true,(338231/1000000)⟩, ⟨areaIndex (0,2,4),false,(880771/1000000)⟩, ⟨areaIndex (4,7,8),true,(9501/100000)⟩,
   ⟨areaIndex (2,7,8),true,(10719/100000)⟩, ⟨areaIndex (3,5,8),true,(55353/250000)⟩, ⟨areaIndex (0,7,9),true,(42233/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[29],⟨areaIndex (2,4,5),false,(19077/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[225, 240, 256, 21, 13, 218],⟨areaIndex (2,4,7),false,(238811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[226, 241, 257, 22, 18, 191],⟨areaIndex (2,5,7),false,(252659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[227, 242, 258, 23, 21, 32],⟨areaIndex (3,4,7),true,(49949/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[228, 243, 259, 24, 19, 244],⟨areaIndex (3,5,7),true,(247691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[40, 13, 254, 19, 26, 29, 238],⟨areaIndex (2,8,9),true,(122911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[223, 2, 9, 245, 223],⟨areaIndex (3,4,7),false,(481339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[224, 38, 241, 11, 7, 12, 251],⟨areaIndex (1,5,8),true,(26871/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[225, 39, 242, 12, 248, 25],⟨areaIndex (2,5,8),true,(58127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[198, 4, 11, 248, 233, 24],⟨areaIndex (0,3,7),false,(91309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[199, 5, 12, 249, 17, 11, 262],⟨areaIndex (0,4,7),false,(143143/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[200, 6, 13, 250, 17, 11],⟨areaIndex (1,2,7),true,(152609/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(152609/1000000)⟩, ⟨areaIndex (0,4,7),false,(143143/200000)⟩, ⟨areaIndex (0,3,7),false,(91309/200000)⟩,
   ⟨areaIndex (2,5,8),true,(58127/500000)⟩, ⟨areaIndex (1,5,8),true,(26871/125000)⟩, ⟨areaIndex (3,4,7),false,(481339/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(122911/1000000)⟩, ⟨areaIndex (3,5,7),true,(247691/1000000)⟩, ⟨areaIndex (3,4,7),true,(49949/200000)⟩,
   ⟨areaIndex (2,5,7),false,(252659/500000)⟩, ⟨areaIndex (2,4,7),false,(238811/500000)⟩, ⟨areaIndex (2,4,5),false,(19077/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[201, 22, 3, 16, 275, 40, 272],⟨areaIndex (0,1,8),true,(60167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[11, 21, 22, 247, 29, 265, 40],⟨areaIndex (0,5,8),true,(159129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 241, 23, 5, 43, 246, 10],⟨areaIndex (3,4,8),true,(239811/1000000)⟩⟩, .regular ⟨.polynomial 28,[264, 24],⟨areaIndex (0,2,3),true,(4419/6250)⟩⟩,
   .regular ⟨.polynomial 0,[247, 24],⟨areaIndex (2,3,4),true,(34743/50000)⟩⟩, .regular ⟨.polynomial 29,[4, 271, 262],⟨areaIndex (0,1,3),true,(153167/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 267, 245],⟨areaIndex (0,5,7),true,(345129/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 265, 258],⟨areaIndex (1,2,3),true,(338609/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[237, 254, 5],⟨areaIndex (2,3,8),false,(67091/125000)⟩⟩, .regular ⟨.polynomial 32,[255, 15, 249],⟨areaIndex (2,4,9),true,(308911/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 31, 249],⟨areaIndex (2,5,7),true,(79111/250000)⟩⟩, .regular ⟨.polynomial 34,[277, 34, 276, 272, 13],⟨areaIndex (0,8,9),true,(87891/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(87891/500000)⟩, ⟨areaIndex (2,5,7),true,(79111/250000)⟩, ⟨areaIndex (2,4,9),true,(308911/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(67091/125000)⟩, ⟨areaIndex (1,2,3),true,(338609/1000000)⟩, ⟨areaIndex (0,5,7),true,(345129/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153167/500000)⟩, ⟨areaIndex (2,3,4),true,(34743/50000)⟩, ⟨areaIndex (0,2,3),true,(4419/6250)⟩,
   ⟨areaIndex (3,4,8),true,(239811/1000000)⟩, ⟨areaIndex (0,5,8),true,(159129/1000000)⟩, ⟨areaIndex (0,1,8),true,(60167/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 5,[8, 27, 36, 263, 241],⟨areaIndex (0,2,7),true,(265379/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 2, 25, 264, 214],⟨areaIndex (1,2,7),true,(76409/500000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 258, 278, 9, 25],⟨areaIndex (0,3,4),true,(283921/1000000)⟩⟩, .regular ⟨.polynomial 36,[39, 259, 279, 10, 28],⟨areaIndex (2,4,5),true,(124919/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[288, 5, 9, 28, 213],⟨areaIndex (0,2,5),true,(90437/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 261, 281, 269, 28],⟨areaIndex (0,3,5),true,(133281/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 16, 262, 43, 2, 284, 219],⟨areaIndex (0,4,8),true,(9839/62500)⟩⟩, .regular ⟨.polynomial 13,[14, 280, 34, 285, 270, 0, 24],⟨areaIndex (0,2,8),true,(110853/500000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 276, 15, 292, 5, 32, 250],⟨areaIndex (0,2,4),true,(5943/25000)⟩⟩, .regular ⟨.polynomial 41,[282, 270, 259, 17, 9, 272, 12],⟨areaIndex (0,7,9),true,(84541/500000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 261, 273, 20, 289, 25, 248],⟨areaIndex (3,5,8),true,(110863/500000)⟩⟩, .regular ⟨.polynomial 15,[19, 261, 272, 284, 56, 266, 257],⟨areaIndex (2,7,8),true,(107191/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(107191/1000000)⟩, ⟨areaIndex (3,5,8),true,(110863/500000)⟩, ⟨areaIndex (0,7,9),true,(84541/500000)⟩,
   ⟨areaIndex (0,2,4),true,(5943/25000)⟩, ⟨areaIndex (0,2,8),true,(110853/500000)⟩, ⟨areaIndex (0,4,8),true,(9839/62500)⟩,
   ⟨areaIndex (0,3,5),true,(133281/500000)⟩, ⟨areaIndex (0,2,5),true,(90437/500000)⟩, ⟨areaIndex (2,4,5),true,(124919/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(283921/1000000)⟩, ⟨areaIndex (1,2,7),true,(76409/500000)⟩, ⟨areaIndex (0,2,7),true,(265379/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[19, 263, 268, 0, 8, 267, 225],⟨areaIndex (4,7,8),true,(95047/1000000)⟩⟩, .regular ⟨.polynomial 47,[261, 38, 20],⟨areaIndex (0,2,4),false,(220117/250000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 284, 277],⟨areaIndex (1,2,3),true,(169409/500000)⟩⟩, .regular ⟨.polynomial 45,[284, 31, 4],⟨areaIndex (1,3,5),true,(264847/500000)⟩⟩,
   .regular ⟨.polynomial 19,[279, 4, 271],⟨areaIndex (2,3,8),true,(293191/1000000)⟩⟩, .regular ⟨.polynomial 20,[275, 5, 4],⟨areaIndex (2,4,7),true,(147619/500000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 6, 269],⟨areaIndex (2,5,7),true,(63289/200000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (0,3,4),false,(346833/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(169409/500000)⟩⟩, .regular ⟨.polynomial 27,[28],⟨areaIndex (2,4,5),false,(15257/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[270, 285, 301, 21, 13, 263],⟨areaIndex (2,4,7),false,(95509/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[271, 286, 302, 22, 18, 236],⟨areaIndex (2,5,7),false,(126299/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(126299/250000)⟩, ⟨areaIndex (2,4,7),false,(95509/200000)⟩, ⟨areaIndex (2,4,5),false,(15257/50000)⟩,
   ⟨areaIndex (1,2,5),true,(169409/500000)⟩, ⟨areaIndex (0,3,4),false,(346833/500000)⟩, ⟨areaIndex (2,5,7),true,(63289/200000)⟩,
   ⟨areaIndex (2,4,7),true,(147619/500000)⟩, ⟨areaIndex (2,3,8),true,(293191/1000000)⟩, ⟨areaIndex (1,3,5),true,(264847/500000)⟩,
   ⟨areaIndex (1,2,3),true,(169409/500000)⟩, ⟨areaIndex (0,2,4),false,(220117/250000)⟩, ⟨areaIndex (4,7,8),true,(95047/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[272, 287, 303, 23, 21, 31],⟨areaIndex (3,4,7),true,(249857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[273, 288, 304, 24, 19, 289],⟨areaIndex (3,5,7),true,(247753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[39, 13, 299, 19, 71, 28, 283],⟨areaIndex (2,8,9),true,(61471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[268, 2, 9, 290, 35, 18],⟨areaIndex (0,2,7),true,(265489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[269, 3, 10, 291, 269],⟨areaIndex (3,4,7),false,(481301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[270, 38, 287, 12, 8, 13, 297],⟨areaIndex (1,5,8),true,(26917/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[271, 39, 288, 13, 294, 26],⟨areaIndex (2,5,8),true,(23269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[272, 40, 289, 14, 272],⟨areaIndex (3,4,8),false,(120837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[273, 41, 290, 15, 245, 288],⟨areaIndex (3,5,8),false,(236407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[246, 7, 14, 296, 281, 27],⟨areaIndex (0,3,7),false,(228141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[247, 8, 15, 297, 20, 14, 310],⟨areaIndex (0,4,7),false,(715479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[248, 9, 16, 298, 20, 14],⟨areaIndex (1,2,7),true,(152951/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(152951/1000000)⟩, ⟨areaIndex (0,4,7),false,(715479/1000000)⟩, ⟨areaIndex (0,3,7),false,(228141/500000)⟩,
   ⟨areaIndex (3,5,8),false,(236407/500000)⟩, ⟨areaIndex (3,4,8),false,(120837/250000)⟩, ⟨areaIndex (2,5,8),true,(23269/200000)⟩,
   ⟨areaIndex (1,5,8),true,(26917/125000)⟩, ⟨areaIndex (3,4,7),false,(481301/1000000)⟩, ⟨areaIndex (0,2,7),true,(265489/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(61471/500000)⟩, ⟨areaIndex (3,5,7),true,(247753/1000000)⟩, ⟨areaIndex (3,4,7),true,(249857/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[249, 25, 5, 19, 323, 42, 320],⟨areaIndex (0,1,8),true,(24073/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[14, 24, 25, 295, 32, 313, 42],⟨areaIndex (0,5,8),true,(15959/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 289, 26, 7, 45, 294, 13],⟨areaIndex (3,4,8),true,(119959/500000)⟩⟩, .regular ⟨.polynomial 28,[312, 27],⟨areaIndex (0,2,3),true,(707041/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[295, 27],⟨areaIndex (2,3,4),true,(694897/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 319, 310],⟨areaIndex (0,1,3),true,(61273/200000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 315, 293],⟨areaIndex (0,5,7),true,(34559/100000)⟩⟩, .regular ⟨.polynomial 31,[7, 313, 306],⟨areaIndex (1,2,3),true,(338951/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[285, 302, 5],⟨areaIndex (2,3,8),false,(536621/1000000)⟩⟩, .regular ⟨.polynomial 32,[303, 18, 297],⟨areaIndex (2,4,9),true,(154471/500000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 34, 297],⟨areaIndex (2,5,7),true,(39567/125000)⟩⟩, .regular ⟨.polynomial 34,[325, 37, 324, 320, 13],⟨areaIndex (0,8,9),true,(87957/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(87957/500000)⟩, ⟨areaIndex (2,5,7),true,(39567/125000)⟩, ⟨areaIndex (2,4,9),true,(154471/500000)⟩,
   ⟨areaIndex (2,3,8),false,(536621/1000000)⟩, ⟨areaIndex (1,2,3),true,(338951/1000000)⟩, ⟨areaIndex (0,5,7),true,(34559/100000)⟩,
   ⟨areaIndex (0,1,3),true,(61273/200000)⟩, ⟨areaIndex (2,3,4),true,(694897/1000000)⟩, ⟨areaIndex (0,2,3),true,(707041/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(119959/500000)⟩, ⟨areaIndex (0,5,8),true,(15959/100000)⟩, ⟨areaIndex (0,1,8),true,(24073/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[335, 309, 8, 320, 292],⟨areaIndex (0,2,9),true,(10721/100000)⟩⟩, .regular ⟨.polynomial 35,[5, 2, 28, 312, 262],⟨areaIndex (1,2,7),true,(19129/125000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 306, 326, 9, 28],⟨areaIndex (0,3,4),true,(284241/1000000)⟩⟩, .regular ⟨.polynomial 36,[42, 307, 327, 10, 31],⟨areaIndex (2,4,5),true,(31259/250000)⟩⟩,
   .regular ⟨.polynomial 37,[336, 5, 9, 31, 261],⟨areaIndex (0,2,5),true,(181329/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 309, 329, 317, 31],⟨areaIndex (0,3,5),true,(266781/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 16, 310, 46, 2, 332, 267],⟨areaIndex (0,4,8),true,(157823/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 328, 37, 333, 318, 0, 26],⟨areaIndex (0,2,8),true,(44363/200000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 324, 15, 340, 5, 35, 298],⟨areaIndex (0,2,4),true,(238001/1000000)⟩⟩, .regular ⟨.polynomial 41,[330, 318, 307, 17, 9, 320, 12],⟨areaIndex (0,7,9),true,(169139/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 309, 321, 20, 337, 27, 296],⟨areaIndex (3,5,8),true,(11093/50000)⟩⟩, .regular ⟨.polynomial 44,[18, 310, 315, 47, 7, 314, 272],⟨areaIndex (4,7,8),true,(95063/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(95063/1000000)⟩, ⟨areaIndex (3,5,8),true,(11093/50000)⟩, ⟨areaIndex (0,7,9),true,(169139/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(238001/1000000)⟩, ⟨areaIndex (0,2,8),true,(44363/200000)⟩, ⟨areaIndex (0,4,8),true,(157823/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(266781/1000000)⟩, ⟨areaIndex (0,2,5),true,(181329/1000000)⟩, ⟨areaIndex (2,4,5),true,(31259/250000)⟩,
   ⟨areaIndex (0,3,4),true,(284241/1000000)⟩, ⟨areaIndex (1,2,7),true,(19129/125000)⟩, ⟨areaIndex (0,2,9),true,(10721/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[308, 40, 19],⟨areaIndex (0,2,4),false,(176071/200000)⟩⟩, .regular ⟨.polynomial 17,[11, 331, 324],⟨areaIndex (1,2,3),true,(42379/125000)⟩⟩,
   .regular ⟨.polynomial 45,[331, 32, 3],⟨areaIndex (1,3,5),true,(132549/250000)⟩⟩, .regular ⟨.polynomial 20,[321, 51, 3],⟨areaIndex (2,4,7),true,(147627/500000)⟩⟩,
   .regular ⟨.polynomial 23,[22],⟨areaIndex (0,3,4),false,(138727/200000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(42379/125000)⟩⟩,
   .regular ⟨.polynomial 27,[25],⟨areaIndex (2,4,5),false,(305103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[315, 330, 346, 39, 10, 308],⟨areaIndex (2,4,7),false,(95503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[316, 331, 347, 40, 15, 281],⟨areaIndex (2,5,7),false,(126287/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[317, 332, 348, 41, 18, 28],⟨areaIndex (3,4,7),true,(124951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[318, 333, 349, 42, 16, 334],⟨areaIndex (3,5,7),true,(7743/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[36, 11, 344, 16, 22, 25, 328],⟨areaIndex (2,8,9),true,(30739/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(30739/250000)⟩, ⟨areaIndex (3,5,7),true,(7743/31250)⟩, ⟨areaIndex (3,4,7),true,(124951/500000)⟩,
   ⟨areaIndex (2,5,7),false,(126287/250000)⟩, ⟨areaIndex (2,4,7),false,(95503/200000)⟩, ⟨areaIndex (2,4,5),false,(305103/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(42379/125000)⟩, ⟨areaIndex (0,3,4),false,(138727/200000)⟩, ⟨areaIndex (2,4,7),true,(147627/500000)⟩,
   ⟨areaIndex (1,3,5),true,(132549/250000)⟩, ⟨areaIndex (1,2,3),true,(42379/125000)⟩, ⟨areaIndex (0,2,4),false,(176071/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[313, 2, 8, 335, 32, 15],⟨areaIndex (0,2,7),true,(66383/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[314, 3, 9, 336, 314],⟨areaIndex (3,4,7),false,(96257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[315, 35, 332, 57, 8, 11, 342],⟨areaIndex (1,5,8),true,(215477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[316, 36, 333, 58, 339, 23],⟨areaIndex (2,5,8),true,(23277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[289, 5, 29, 339, 324, 22],⟨areaIndex (0,3,7),false,(456171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[290, 6, 30, 340, 16, 12, 353],⟨areaIndex (0,4,7),false,(178847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[291, 7, 31, 341, 16, 12],⟨areaIndex (1,2,7),true,(76541/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[292, 20, 3, 62, 366, 37, 363],⟨areaIndex (0,1,8),true,(60189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[12, 20, 68, 338, 27, 356, 37],⟨areaIndex (0,5,8),true,(79889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 332, 69, 5, 40, 337, 11],⟨areaIndex (3,4,8),true,(239961/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[337, 22],⟨areaIndex (2,3,4),true,(694913/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 361, 352],⟨areaIndex (0,1,3),true,(153189/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(153189/500000)⟩, ⟨areaIndex (2,3,4),true,(694913/1000000)⟩, ⟨areaIndex (3,4,8),true,(239961/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(79889/500000)⟩, ⟨areaIndex (0,1,8),true,(60189/500000)⟩, ⟨areaIndex (1,2,7),true,(76541/500000)⟩,
   ⟨areaIndex (0,4,7),false,(178847/250000)⟩, ⟨areaIndex (0,3,7),false,(456171/1000000)⟩, ⟨areaIndex (2,5,8),true,(23277/200000)⟩,
   ⟨areaIndex (1,5,8),true,(215477/1000000)⟩, ⟨areaIndex (3,4,7),false,(96257/200000)⟩, ⟨areaIndex (0,2,7),true,(66383/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[3, 357, 335],⟨areaIndex (0,5,7),true,(172889/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 355, 348],⟨areaIndex (1,2,3),true,(169541/500000)⟩⟩,
   .regular ⟨.polynomial 3,[327, 344, 4],⟨areaIndex (2,3,8),false,(268289/500000)⟩⟩, .regular ⟨.polynomial 32,[345, 15, 339],⟨areaIndex (2,4,9),true,(77239/250000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 76, 339],⟨areaIndex (2,5,7),true,(9893/31250)⟩⟩, .regular ⟨.polynomial 34,[367, 31, 366, 362, 12],⟨areaIndex (0,8,9),true,(5499/31250)⟩⟩,
   .regular ⟨.polynomial 35,[4, 1, 24, 353, 303],⟨areaIndex (1,2,7),true,(76557/500000)⟩⟩, .regular ⟨.polynomial 36,[34, 347, 367, 8, 24],⟨areaIndex (0,3,4),true,(142183/500000)⟩⟩,
   .regular ⟨.polynomial 36,[35, 348, 368, 9, 27],⟨areaIndex (2,4,5),true,(125081/1000000)⟩⟩, .regular ⟨.polynomial 37,[377, 4, 8, 27, 302],⟨areaIndex (0,2,5),true,(2836/15625)⟩⟩,
   .regular ⟨.polynomial 38,[0, 350, 370, 358, 27],⟨areaIndex (0,3,5),true,(133433/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 14, 351, 39, 2, 373, 308],⟨areaIndex (0,4,8),true,(31597/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(31597/200000)⟩, ⟨areaIndex (0,3,5),true,(133433/500000)⟩, ⟨areaIndex (0,2,5),true,(2836/15625)⟩,
   ⟨areaIndex (2,4,5),true,(125081/1000000)⟩, ⟨areaIndex (0,3,4),true,(142183/500000)⟩, ⟨areaIndex (1,2,7),true,(76557/500000)⟩,
   ⟨areaIndex (0,8,9),true,(5499/31250)⟩, ⟨areaIndex (2,5,7),true,(9893/31250)⟩, ⟨areaIndex (2,4,9),true,(77239/250000)⟩,
   ⟨areaIndex (2,3,8),false,(268289/500000)⟩, ⟨areaIndex (1,2,3),true,(169541/500000)⟩, ⟨areaIndex (0,5,7),true,(172889/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 13,[13, 369, 32, 374, 359, 0, 22],⟨areaIndex (0,2,8),true,(11093/50000)⟩⟩, .regular ⟨.polynomial 40,[57, 365, 14, 381, 5, 31, 339],⟨areaIndex (0,2,4),true,(238107/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[371, 359, 348, 58, 8, 361, 11],⟨areaIndex (0,7,9),true,(84581/500000)⟩⟩, .regular ⟨.polynomial 43,[59, 350, 362, 18, 378, 23, 337],⟨areaIndex (3,5,8),true,(55479/250000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 351, 356, 88, 7, 355, 313],⟨areaIndex (4,7,8),true,(95069/1000000)⟩⟩, .regular ⟨.polynomial 47,[349, 36, 18],⟨areaIndex (0,2,4),false,(220077/250000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 372, 365],⟨areaIndex (1,2,3),true,(169557/500000)⟩⟩, .regular ⟨.polynomial 45,[372, 28, 3],⟨areaIndex (1,3,5),true,(530393/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[362, 92, 3],⟨areaIndex (2,4,7),true,(14763/50000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (0,3,4),false,(346811/500000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(169557/500000)⟩⟩, .regular ⟨.polynomial 27,[24],⟨areaIndex (2,4,5),false,(305087/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(305087/1000000)⟩, ⟨areaIndex (1,2,5),true,(169557/500000)⟩, ⟨areaIndex (0,3,4),false,(346811/500000)⟩,
   ⟨areaIndex (2,4,7),true,(14763/50000)⟩, ⟨areaIndex (1,3,5),true,(530393/1000000)⟩, ⟨areaIndex (1,2,3),true,(169557/500000)⟩,
   ⟨areaIndex (0,2,4),false,(220077/250000)⟩, ⟨areaIndex (4,7,8),true,(95069/1000000)⟩, ⟨areaIndex (3,5,8),true,(55479/250000)⟩,
   ⟨areaIndex (0,7,9),true,(84581/500000)⟩, ⟨areaIndex (0,2,4),true,(238107/1000000)⟩, ⟨areaIndex (0,2,8),true,(11093/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[356, 371, 387, 35, 10, 349],⟨areaIndex (2,4,7),false,(7461/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[357, 372, 388, 36, 15, 322],⟨areaIndex (2,5,7),false,(505129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[358, 373, 389, 37, 18, 27],⟨areaIndex (3,4,7),true,(249921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[359, 374, 390, 38, 16, 375],⟨areaIndex (3,5,7),true,(49557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[34, 11, 385, 16, 63, 24, 369],⟨areaIndex (2,8,9),true,(61481/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[354, 2, 8, 376, 73, 15],⟨areaIndex (0,2,7),true,(66387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[355, 3, 9, 377, 355],⟨areaIndex (3,4,7),false,(481279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[356, 33, 373, 98, 8, 11, 383],⟨areaIndex (1,5,8),true,(53883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[357, 34, 374, 99, 380, 23],⟨areaIndex (2,5,8),true,(291/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[330, 5, 28, 380, 365, 22],⟨areaIndex (0,3,7),false,(456123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[331, 6, 29, 381, 16, 12, 394],⟨areaIndex (0,4,7),false,(715349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[332, 7, 30, 382, 16, 12],⟨areaIndex (1,2,7),true,(76567/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(76567/500000)⟩, ⟨areaIndex (0,4,7),false,(715349/1000000)⟩, ⟨areaIndex (0,3,7),false,(456123/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(291/2500)⟩, ⟨areaIndex (1,5,8),true,(53883/250000)⟩, ⟨areaIndex (3,4,7),false,(481279/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(66387/250000)⟩, ⟨areaIndex (2,8,9),true,(61481/500000)⟩, ⟨areaIndex (3,5,7),true,(49557/200000)⟩,
   ⟨areaIndex (3,4,7),true,(249921/1000000)⟩, ⟨areaIndex (2,5,7),false,(505129/1000000)⟩, ⟨areaIndex (2,4,7),false,(7461/15625)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[333, 20, 3, 103, 407, 36, 404],⟨areaIndex (0,1,8),true,(120383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[12, 20, 109, 379, 27, 397, 36],⟨areaIndex (0,5,8),true,(39963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 373, 110, 5, 39, 378, 11],⟨areaIndex (3,4,8),true,(239979/1000000)⟩⟩, .regular ⟨.polynomial 0,[378, 22],⟨areaIndex (2,3,4),true,(694919/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 402, 393],⟨areaIndex (0,1,3),true,(306383/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 398, 376],⟨areaIndex (0,5,7),true,(86463/250000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 396, 389],⟨areaIndex (1,2,3),true,(169567/500000)⟩⟩, .regular ⟨.polynomial 3,[368, 385, 4],⟨areaIndex (2,3,8),false,(6707/12500)⟩⟩,
   .regular ⟨.polynomial 32,[386, 15, 380],⟨areaIndex (2,4,9),true,(154481/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 117, 380],⟨areaIndex (2,5,7),true,(316591/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[408, 31, 407, 403, 12],⟨areaIndex (0,8,9),true,(21999/125000)⟩⟩, .regular ⟨.polynomial 35,[4, 1, 24, 394, 344],⟨areaIndex (1,2,7),true,(153147/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(153147/1000000)⟩, ⟨areaIndex (0,8,9),true,(21999/125000)⟩, ⟨areaIndex (2,5,7),true,(316591/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(154481/500000)⟩, ⟨areaIndex (2,3,8),false,(6707/12500)⟩, ⟨areaIndex (1,2,3),true,(169567/500000)⟩,
   ⟨areaIndex (0,5,7),true,(86463/250000)⟩, ⟨areaIndex (0,1,3),true,(306383/1000000)⟩, ⟨areaIndex (2,3,4),true,(694919/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(239979/1000000)⟩, ⟨areaIndex (0,5,8),true,(39963/250000)⟩, ⟨areaIndex (0,1,8),true,(120383/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[34, 388, 408, 8, 24],⟨areaIndex (0,3,4),true,(56883/200000)⟩⟩, .regular ⟨.polynomial 36,[35, 389, 409, 9, 27],⟨areaIndex (2,4,5),true,(62549/500000)⟩⟩,
   .regular ⟨.polynomial 37,[418, 4, 8, 27, 343],⟨areaIndex (0,2,5),true,(45393/250000)⟩⟩, .regular ⟨.polynomial 38,[0, 391, 411, 399, 27],⟨areaIndex (0,3,5),true,(266901/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 14, 392, 39, 2, 414, 349],⟨areaIndex (0,4,8),true,(158049/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 410, 32, 415, 400, 0, 22],⟨areaIndex (0,2,8),true,(221877/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[98, 406, 14, 422, 5, 31, 380],⟨areaIndex (0,2,4),true,(59537/250000)⟩⟩, .regular ⟨.polynomial 41,[412, 400, 389, 99, 8, 402, 11],⟨areaIndex (0,7,9),true,(42293/250000)⟩⟩,
   .regular ⟨.polynomial 43,[100, 391, 403, 18, 419, 23, 378],⟨areaIndex (3,5,8),true,(110969/500000)⟩⟩, .regular ⟨.polynomial 44,[17, 392, 397, 129, 7, 396, 354],⟨areaIndex (4,7,8),true,(2971/31250)⟩⟩,
   .regular ⟨.polynomial 17,[10, 412, 405],⟨areaIndex (1,2,3),true,(339147/1000000)⟩⟩, .regular ⟨.polynomial 45,[412, 27, 2],⟨areaIndex (1,3,5),true,(53047/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(53047/100000)⟩, ⟨areaIndex (1,2,3),true,(339147/1000000)⟩, ⟨areaIndex (4,7,8),true,(2971/31250)⟩,
   ⟨areaIndex (3,5,8),true,(110969/500000)⟩, ⟨areaIndex (0,7,9),true,(42293/250000)⟩, ⟨areaIndex (0,2,4),true,(59537/250000)⟩,
   ⟨areaIndex (0,2,8),true,(221877/1000000)⟩, ⟨areaIndex (0,4,8),true,(158049/1000000)⟩, ⟨areaIndex (0,3,5),true,(266901/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(45393/250000)⟩, ⟨areaIndex (2,4,5),true,(62549/500000)⟩, ⟨areaIndex (0,3,4),true,(56883/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[402, 132, 2],⟨areaIndex (2,4,7),true,(295263/1000000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (0,3,4),false,(693617/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(339147/1000000)⟩⟩, .regular ⟨.polynomial 27,[23],⟨areaIndex (2,4,5),false,(305081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[396, 411, 427, 34, 9, 389],⟨areaIndex (2,4,7),false,(191/400)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[397, 412, 428, 35, 14, 362],⟨areaIndex (2,5,7),false,(252561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[398, 413, 429, 36, 17, 26],⟨areaIndex (3,4,7),true,(31241/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[399, 414, 430, 37, 15, 415],⟨areaIndex (3,5,7),true,(247789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[400, 135, 430, 14, 428, 18, 408],⟨areaIndex (4,5,8),true,(48193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[34, 11, 426, 16, 104, 24, 410],⟨areaIndex (2,8,9),true,(24593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[395, 3, 9, 417, 114, 15],⟨areaIndex (0,2,7),true,(53111/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[396, 32, 413, 138, 8, 11, 423],⟨areaIndex (1,5,8),true,(43111/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(43111/200000)⟩, ⟨areaIndex (0,2,7),true,(53111/200000)⟩, ⟨areaIndex (2,8,9),true,(24593/200000)⟩,
   ⟨areaIndex (4,5,8),true,(48193/500000)⟩, ⟨areaIndex (3,5,7),true,(247789/1000000)⟩, ⟨areaIndex (3,4,7),true,(31241/125000)⟩,
   ⟨areaIndex (2,5,7),false,(252561/500000)⟩, ⟨areaIndex (2,4,7),false,(191/400)⟩, ⟨areaIndex (2,4,5),false,(305081/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(339147/1000000)⟩, ⟨areaIndex (0,3,4),false,(693617/1000000)⟩, ⟨areaIndex (2,4,7),true,(295263/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[397, 33, 414, 139, 420, 22],⟨areaIndex (2,5,8),true,(58203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[370, 5, 27, 420, 405, 21],⟨areaIndex (0,3,7),false,(91221/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[371, 6, 28, 421, 15, 11],⟨areaIndex (1,2,7),true,(76577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[10, 17, 147, 417, 24, 435, 33],⟨areaIndex (0,5,8),true,(159881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 411, 148, 3, 36, 416, 9],⟨areaIndex (3,4,8),true,(47997/200000)⟩⟩, .regular ⟨.polynomial 0,[416, 19],⟨areaIndex (2,3,4),true,(347461/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 435, 413],⟨areaIndex (0,5,7),true,(345881/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 433, 426],⟨areaIndex (1,2,3),true,(169577/500000)⟩⟩,
   .regular ⟨.polynomial 48,[433, 8, 23],⟨areaIndex (1,3,5),true,(530493/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 431, 416],⟨areaIndex (1,5,7),true,(80311/200000)⟩⟩,
   .regular ⟨.polynomial 3,[407, 424, 5],⟨areaIndex (2,3,8),false,(268277/500000)⟩⟩, .regular ⟨.polynomial 32,[425, 13, 419],⟨areaIndex (2,4,9),true,(61793/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(61793/200000)⟩, ⟨areaIndex (2,3,8),false,(268277/500000)⟩, ⟨areaIndex (1,5,7),true,(80311/200000)⟩,
   ⟨areaIndex (1,3,5),true,(530493/1000000)⟩, ⟨areaIndex (1,2,3),true,(169577/500000)⟩, ⟨areaIndex (0,5,7),true,(345881/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347461/500000)⟩, ⟨areaIndex (3,4,8),true,(47997/200000)⟩, ⟨areaIndex (0,5,8),true,(159881/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(76577/500000)⟩, ⟨areaIndex (0,3,7),false,(91221/200000)⟩, ⟨areaIndex (2,5,8),true,(58203/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 33,[11, 156, 419],⟨areaIndex (2,5,7),true,(316597/1000000)⟩⟩, .regular ⟨.polynomial 34,[447, 29, 446, 442, 11],⟨areaIndex (0,8,9),true,(176001/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 1, 23, 433, 383],⟨areaIndex (1,2,7),true,(153159/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 384, 131, 427, 9],⟨areaIndex (0,3,5),false,(32427/40000)⟩⟩,
   .regular ⟨.polynomial 36,[33, 428, 448, 10, 24],⟨areaIndex (0,3,4),true,(142217/500000)⟩⟩, .regular ⟨.polynomial 36,[34, 429, 449, 11, 27],⟨areaIndex (2,4,5),true,(25021/200000)⟩⟩,
   .regular ⟨.polynomial 37,[458, 5, 11, 27, 383],⟨areaIndex (0,2,5),true,(181599/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 431, 451, 439, 27],⟨areaIndex (0,3,5),true,(53383/200000)⟩⟩,
   .regular ⟨.polynomial 40,[136, 444, 14, 460, 3, 29, 418],⟨areaIndex (0,2,4),true,(59541/250000)⟩⟩, .regular ⟨.polynomial 41,[450, 438, 427, 137, 7, 440, 10],⟨areaIndex (0,7,9),true,(6767/40000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 25, 13, 436, 31, 17, 391],⟨areaIndex (1,4,8),true,(180171/1000000)⟩⟩, .regular ⟨.polynomial 43,[139, 430, 442, 19, 458, 22, 417],⟨areaIndex (3,5,8),true,(110973/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(110973/500000)⟩, ⟨areaIndex (1,4,8),true,(180171/1000000)⟩, ⟨areaIndex (0,7,9),true,(6767/40000)⟩,
   ⟨areaIndex (0,2,4),true,(59541/250000)⟩, ⟨areaIndex (0,3,5),true,(53383/200000)⟩, ⟨areaIndex (0,2,5),true,(181599/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(25021/200000)⟩, ⟨areaIndex (0,3,4),true,(142217/500000)⟩, ⟨areaIndex (0,3,5),false,(32427/40000)⟩,
   ⟨areaIndex (1,2,7),true,(153159/1000000)⟩, ⟨areaIndex (0,8,9),true,(176001/1000000)⟩, ⟨areaIndex (2,5,7),true,(316597/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 44,[18, 431, 436, 168, 6, 435, 393],⟨areaIndex (4,7,8),true,(95073/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 451, 444],⟨areaIndex (1,2,3),true,(339159/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[451, 3, 21],⟨areaIndex (1,3,4),true,(128289/250000)⟩⟩, .regular ⟨.polynomial 45,[452, 27, 3],⟨areaIndex (1,3,5),true,(530501/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[442, 172, 3],⟨areaIndex (2,4,7),true,(9227/31250)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(339159/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24],⟨areaIndex (2,4,5),false,(152539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[435, 450, 466, 32, 10, 428],⟨areaIndex (2,4,7),false,(238749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[436, 451, 467, 33, 13, 401],⟨areaIndex (2,5,7),false,(505119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[437, 452, 468, 34, 16, 27],⟨areaIndex (3,4,7),true,(249931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[438, 453, 469, 35, 14, 454],⟨areaIndex (3,5,7),true,(247791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[432, 1, 6, 454, 404, 447],⟨areaIndex (3,5,7),false,(492063/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(492063/1000000)⟩, ⟨areaIndex (3,5,7),true,(247791/1000000)⟩, ⟨areaIndex (3,4,7),true,(249931/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(505119/1000000)⟩, ⟨areaIndex (2,4,7),false,(238749/500000)⟩, ⟨areaIndex (2,4,5),false,(152539/500000)⟩,
   ⟨areaIndex (1,2,5),true,(339159/1000000)⟩, ⟨areaIndex (2,4,7),true,(9227/31250)⟩, ⟨areaIndex (1,3,5),true,(530501/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(128289/250000)⟩, ⟨areaIndex (1,2,3),true,(339159/1000000)⟩, ⟨areaIndex (4,7,8),true,(95073/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[433, 31, 450, 175, 6, 8, 460],⟨areaIndex (1,5,8),true,(215563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[434, 32, 451, 176, 457, 19],⟨areaIndex (2,5,8),true,(14551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[407, 3, 25, 457, 12, 8],⟨areaIndex (1,2,7),true,(76581/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[7, 14, 183, 453, 20, 471, 32],⟨areaIndex (0,5,8),true,(159893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 447, 184, 2, 34, 452, 6],⟨areaIndex (3,4,8),true,(59997/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(59997/250000)⟩, ⟨areaIndex (0,5,8),true,(159893/1000000)⟩, ⟨areaIndex (1,2,7),true,(76581/500000)⟩,
   ⟨areaIndex (2,5,8),true,(14551/125000)⟩, ⟨areaIndex (1,5,8),true,(215563/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(707041/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(142217/500000)⟩, ⟨areaIndex (0,3,5),false,(32427/40000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(345881/1000000)⟩, ⟨areaIndex (0,5,8),true,(159893/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(6767/40000)⟩, ⟨areaIndex (0,8,9),true,(176001/1000000)⟩, ⟨areaIndex (1,2,5),true,(339159/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(76581/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(128289/250000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(80311/200000)⟩, ⟨areaIndex (1,5,8),true,(215563/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347461/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(152539/500000)⟩,
   ⟨areaIndex (2,4,7),true,(9227/31250)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(61793/200000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,7),true,(249931/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(59997/250000)⟩, ⟨areaIndex (3,4,8),false,(120837/250000)⟩, ⟨areaIndex (3,5,7),true,(247791/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(492063/1000000)⟩, ⟨areaIndex (3,5,8),true,(110973/500000)⟩, ⟨areaIndex (3,5,8),false,(236407/500000)⟩,
   ⟨areaIndex (3,7,9),true,(102643/1000000)⟩, ⟨areaIndex (3,8,9),true,(288643/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmmStage0
