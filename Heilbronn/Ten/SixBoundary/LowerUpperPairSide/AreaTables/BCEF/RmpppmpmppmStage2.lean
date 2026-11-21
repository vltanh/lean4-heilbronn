module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(285409/500000)), ((21139/200000),(261951/500000)), ((46337/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((4617/10000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((24753/100000),(181481/250000)), ((212863/1000000),(160913/250000)), ((254017/1000000),(907/1000)), ((45259/100000),(883379/1000000)), ((159939/200000),(1)), ((119863/1000000),(298347/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(15001050529/20000000000)⟩, ⟨areaIndex (2,3,5),false,(95690659/100000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(115741033527/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (15001050529/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95690659/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (115741033527/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 1 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 9 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 1 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 1 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,9) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 7 1 2 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 1 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .fan (2,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 7 2 3 5 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 4 1 5 7 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .affine (1,2,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .fan (0,3,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,2,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 12],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 46, 11],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 37, 20],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 36, 54, 42, 9],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 38, 43, 42, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 23, 40, 36, 8],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 19, 52, 39, 13],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 7,[56, 17, 51, 34, 7],⟨areaIndex (0,4,8),true,(120643/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 18, 41, 35, 8],⟨areaIndex (1,4,8),true,(120643/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 35, 53, 48, 11],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 21, 53, 43, 17],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 31, 44, 41, 11],⟨areaIndex (1,3,9),true,(97581/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(97581/1000000)⟩, ⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(120643/1000000)⟩, ⟨areaIndex (0,4,8),true,(120643/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩,
   ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[24, 8, 44, 56, 3, 55, 10],⟨areaIndex (1,4,7),true,(121987/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 36, 31, 54, 48, 38, 10],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 53, 5, 44, 49, 40, 18],⟨areaIndex (2,8,9),true,(109257/1000000)⟩⟩, .regular ⟨.polynomial 15,[57, 33, 42, 52, 55, 37, 16],⟨areaIndex (1,4,8),true,(121679/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 24, 60, 48, 12, 28, 18],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 24, 27],⟨areaIndex (0,8,9),false,(333247/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 20, 28],⟨areaIndex (1,8,9),false,(339813/500000)⟩⟩, .regular ⟨.polynomial 19,[13, 46, 40],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 5, 30],⟨areaIndex (2,4,9),true,(295257/1000000)⟩⟩, .regular ⟨.polynomial 21,[50],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 22,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[54],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),true,(295257/1000000)⟩, ⟨areaIndex (2,3,4),true,(391051/1000000)⟩, ⟨areaIndex (1,8,9),false,(339813/500000)⟩,
   ⟨areaIndex (0,8,9),false,(333247/500000)⟩, ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (1,4,8),true,(121679/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(109257/1000000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (1,4,7),true,(121987/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩, .regular ⟨.polynomial 23,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 34, 69, 9, 79, 66, 65],⟨areaIndex (1,2,7),true,(118953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[31, 48, 11, 62, 66, 57, 6],⟨areaIndex (2,8,9),true,(78049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[9, 36, 17, 60, 79, 20, 72],⟨areaIndex (0,4,7),true,(188479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[10, 37, 18, 61, 22, 43, 42],⟨areaIndex (4,5,7),true,(24069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 49, 55, 16, 83, 82, 80],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[8, 49, 55, 25, 26, 34],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 2, 57, 60, 12, 63],⟨areaIndex (2,3,7),true,(165711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 3, 58, 61, 7, 9],⟨areaIndex (3,4,7),false,(136877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 44, 6, 61, 24, 41],⟨areaIndex (0,8,9),false,(319959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[13, 45, 7, 62, 41, 40],⟨areaIndex (1,2,8),false,(635441/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(635441/1000000)⟩, ⟨areaIndex (0,8,9),false,(319959/500000)⟩, ⟨areaIndex (3,4,7),false,(136877/250000)⟩,
   ⟨areaIndex (2,3,7),true,(165711/1000000)⟩, ⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (0,1,7),true,(112071/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(24069/200000)⟩, ⟨areaIndex (0,4,7),true,(188479/1000000)⟩, ⟨areaIndex (2,8,9),true,(78049/500000)⟩,
   ⟨areaIndex (1,2,7),true,(118953/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(608949/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[14, 46, 8, 63, 75, 38],⟨areaIndex (1,8,9),false,(651601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 49, 53, 58, 75, 24],⟨areaIndex (1,4,8),true,(138603/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 85, 74],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩, .regular ⟨.polynomial 25,[87, 10, 67],⟨areaIndex (0,2,4),true,(374479/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 27, 68],⟨areaIndex (1,2,4),true,(16697/50000)⟩⟩, .regular ⟨.polynomial 27,[14, 73, 64],⟨areaIndex (1,2,8),true,(304953/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[70, 67, 12],⟨areaIndex (2,4,5),true,(61269/200000)⟩⟩, .regular ⟨.polynomial 29,[70, 15, 53],⟨areaIndex (2,4,9),true,(171049/500000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 32, 83, 82, 46],⟨areaIndex (1,2,3),true,(108607/1000000)⟩⟩, .regular ⟨.polynomial 30,[83, 77, 81, 7, 13],⟨areaIndex (1,4,7),true,(134973/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 64, 81, 77, 49],⟨areaIndex (2,3,8),true,(51437/250000)⟩⟩, .regular ⟨.polynomial 7,[7, 57, 91, 74, 25],⟨areaIndex (0,4,8),true,(6891/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(6891/50000)⟩, ⟨areaIndex (2,3,8),true,(51437/250000)⟩, ⟨areaIndex (1,4,7),true,(134973/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108607/1000000)⟩, ⟨areaIndex (2,4,9),true,(171049/500000)⟩, ⟨areaIndex (2,4,5),true,(61269/200000)⟩,
   ⟨areaIndex (1,2,8),true,(304953/1000000)⟩, ⟨areaIndex (1,2,4),true,(16697/50000)⟩, ⟨areaIndex (0,2,4),true,(374479/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (1,4,8),true,(138603/1000000)⟩, ⟨areaIndex (1,8,9),false,(651601/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[86, 60, 2, 69, 14],⟨areaIndex (1,4,8),true,(140809/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 5, 93, 88, 51],⟨areaIndex (0,2,9),true,(27209/250000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 93, 6, 19, 89, 21, 52],⟨areaIndex (0,2,7),true,(97197/1000000)⟩⟩, .regular ⟨.polynomial 33,[88, 78, 69, 10, 86, 8, 25],⟨areaIndex (1,5,8),true,(50227/200000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 79, 73],⟨areaIndex (2,3,4),true,(97937/250000)⟩⟩, .regular ⟨.polynomial 21,[10],⟨areaIndex (2,4,9),false,(138731/200000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 22] ⟨areaIndex (1,2,3),true,(133939/1000000)⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (2,4,5),false,(152063/250000)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(138731/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[22, 65, 100, 40, 110, 15, 96],⟨areaIndex (1,2,7),true,(123803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[22, 81, 90, 0, 51, 15, 72],⟨areaIndex (4,5,7),true,(126249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[63, 80, 10, 94, 98, 89, 15],⟨areaIndex (2,8,9),true,(21339/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(21339/125000)⟩, ⟨areaIndex (4,5,7),true,(126249/1000000)⟩, ⟨areaIndex (1,2,7),true,(123803/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(138731/200000)⟩, ⟨areaIndex (2,4,5),false,(152063/250000)⟩, ⟨areaIndex (1,2,3),true,(133939/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(138731/200000)⟩, ⟨areaIndex (2,3,4),true,(97937/250000)⟩, ⟨areaIndex (1,5,8),true,(50227/200000)⟩,
   ⟨areaIndex (0,2,7),true,(97197/1000000)⟩, ⟨areaIndex (0,2,9),true,(27209/250000)⟩, ⟨areaIndex (1,4,8),true,(140809/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[63, 78, 8, 95, 5, 91],⟨areaIndex (2,3,8),true,(3252/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[29, 77, 93, 97, 99, 12],⟨areaIndex (1,4,7),true,(135331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[25, 70, 51, 94, 113, 14, 106],⟨areaIndex (0,4,7),true,(97387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[40, 82, 88, 30, 116, 24, 113],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[41, 82, 88, 3, 9, 67],⟨areaIndex (1,3,8),false,(285163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 90, 93, 8, 41],⟨areaIndex (3,4,7),false,(264163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 76, 6, 93, 16, 73],⟨areaIndex (0,8,9),false,(629541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[13, 77, 7, 94, 73, 72],⟨areaIndex (1,2,8),false,(39369/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[14, 78, 8, 95, 107, 70],⟨areaIndex (1,8,9),false,(321017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[15, 79, 9, 96, 12, 99],⟨areaIndex (2,3,8),false,(495187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 82, 86, 91, 108, 8],⟨areaIndex (1,4,8),true,(29197/200000)⟩⟩, .regular ⟨.polynomial 24,[7, 118, 107],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (1,4,8),true,(29197/200000)⟩, ⟨areaIndex (2,3,8),false,(495187/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(321017/500000)⟩, ⟨areaIndex (1,2,8),false,(39369/62500)⟩, ⟨areaIndex (0,8,9),false,(629541/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(264163/500000)⟩, ⟨areaIndex (1,3,8),false,(285163/500000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(97387/500000)⟩, ⟨areaIndex (1,4,7),true,(135331/1000000)⟩, ⟨areaIndex (2,3,8),true,(3252/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[21, 9, 100],⟨areaIndex (0,2,4),true,(384971/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 11, 101],⟨areaIndex (1,2,4),true,(176067/500000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 106, 97],⟨areaIndex (1,2,8),true,(309803/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 102, 96],⟨areaIndex (2,3,4),true,(24633/62500)⟩⟩,
   .regular ⟨.polynomial 28,[104, 101, 17],⟨areaIndex (2,4,5),true,(312249/1000000)⟩⟩, .regular ⟨.polynomial 29,[104, 17, 87],⟨areaIndex (2,4,9),true,(44589/125000)⟩⟩,
   .regular ⟨.polynomial 30,[116, 110, 114, 7, 13],⟨areaIndex (1,4,7),true,(136971/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 104, 110, 107, 23],⟨areaIndex (2,3,7),true,(166371/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 90, 124, 107, 26],⟨areaIndex (0,4,8),true,(7233/50000)⟩⟩, .regular ⟨.polynomial 31,[119, 93, 2, 102, 15],⟨areaIndex (1,4,8),true,(146273/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[78, 4, 126, 121, 84],⟨areaIndex (0,2,9),true,(110403/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 126, 5, 19, 122, 20, 85],⟨areaIndex (0,2,7),true,(20471/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20471/200000)⟩, ⟨areaIndex (0,2,9),true,(110403/1000000)⟩, ⟨areaIndex (1,4,8),true,(146273/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(7233/50000)⟩, ⟨areaIndex (2,3,7),true,(166371/1000000)⟩, ⟨areaIndex (1,4,7),true,(136971/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(44589/125000)⟩, ⟨areaIndex (2,4,5),true,(312249/1000000)⟩, ⟨areaIndex (2,3,4),true,(24633/62500)⟩,
   ⟨areaIndex (1,2,8),true,(309803/1000000)⟩, ⟨areaIndex (1,2,4),true,(176067/500000)⟩, ⟨areaIndex (0,2,4),true,(384971/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[96, 80, 116, 128, 2, 127, 17],⟨areaIndex (1,4,7),true,(13829/100000)⟩⟩, .regular ⟨.polynomial 37,[116, 117, 103, 27, 109, 121, 15],⟨areaIndex (1,5,7),true,(51497/250000)⟩⟩,
   .regular ⟨.polynomial 33,[123, 113, 104, 12, 121, 9, 29],⟨areaIndex (1,5,8),true,(265849/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 114, 119, 10, 0, 115, 93],⟨areaIndex (5,7,8),true,(93983/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[113, 111, 0],⟨areaIndex (2,5,8),true,(279983/1000000)⟩⟩, .regular ⟨.polynomial 40,[107, 105, 1],⟨areaIndex (3,5,7),true,(279983/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13],⟨areaIndex (2,4,9),false,(687751/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [16, 26] ⟨areaIndex (1,2,3),true,(68543/500000)⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (2,4,5),false,(37867/62500)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (2,3,4),false,(687751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 102, 137, 77, 147, 19, 133],⟨areaIndex (1,2,7),true,(125027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[27, 118, 127, 0, 88, 18, 109],⟨areaIndex (4,5,7),true,(127413/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(127413/1000000)⟩, ⟨areaIndex (1,2,7),true,(125027/1000000)⟩, ⟨areaIndex (2,3,4),false,(687751/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(37867/62500)⟩, ⟨areaIndex (1,2,3),true,(68543/500000)⟩, ⟨areaIndex (2,4,9),false,(687751/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(279983/1000000)⟩, ⟨areaIndex (2,5,8),true,(279983/1000000)⟩, ⟨areaIndex (5,7,8),true,(93983/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(265849/1000000)⟩, ⟨areaIndex (1,5,7),true,(51497/250000)⟩, ⟨areaIndex (1,4,7),true,(13829/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[100, 117, 14, 131, 135, 126, 18],⟨areaIndex (2,8,9),true,(175271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[100, 115, 10, 132, 5, 128],⟨areaIndex (2,3,8),true,(208423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[29, 106, 87, 130, 149, 17, 142],⟨areaIndex (0,4,7),true,(98603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[76, 9, 124, 19, 152, 27, 149],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[77, 118, 11, 2, 8, 103],⟨areaIndex (1,3,8),false,(56893/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 5, 126, 129, 7, 77],⟨areaIndex (3,4,7),false,(104717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[11, 112, 5, 129, 19, 109],⟨areaIndex (0,8,9),false,(313589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[12, 113, 6, 130, 109, 108],⟨areaIndex (1,2,8),false,(628651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[13, 114, 7, 131, 143, 106],⟨areaIndex (1,8,9),false,(159967/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[14, 115, 8, 132, 11, 135],⟨areaIndex (2,3,8),false,(61147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 118, 122, 127, 144, 21],⟨areaIndex (1,4,8),true,(18479/125000)⟩⟩, .regular ⟨.polynomial 24,[7, 154, 143],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (1,4,8),true,(18479/125000)⟩, ⟨areaIndex (2,3,8),false,(61147/125000)⟩,
   ⟨areaIndex (1,8,9),false,(159967/250000)⟩, ⟨areaIndex (1,2,8),false,(628651/1000000)⟩, ⟨areaIndex (0,8,9),false,(313589/500000)⟩,
   ⟨areaIndex (3,4,7),false,(104717/200000)⟩, ⟨areaIndex (1,3,8),false,(56893/100000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(98603/500000)⟩, ⟨areaIndex (2,3,8),true,(208423/1000000)⟩, ⟨areaIndex (2,8,9),true,(175271/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[24, 9, 136],⟨areaIndex (0,2,4),true,(392561/1000000)⟩⟩, .regular ⟨.polynomial 26,[14, 24, 137],⟨areaIndex (1,2,4),true,(356317/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 142, 133],⟨areaIndex (1,2,8),true,(311027/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 138, 132],⟨areaIndex (2,3,4),true,(394423/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[140, 137, 16],⟨areaIndex (2,4,5),true,(313413/1000000)⟩⟩, .regular ⟨.polynomial 29,[140, 16, 123],⟨areaIndex (2,4,9),true,(361271/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 139, 145, 142, 21],⟨areaIndex (2,3,7),true,(16707/100000)⟩⟩, .regular ⟨.polynomial 7,[6, 125, 159, 142, 24],⟨areaIndex (0,4,8),true,(9183/62500)⟩⟩,
   .regular ⟨.polynomial 9,[112, 2, 160, 155, 118],⟨areaIndex (0,2,9),true,(27723/250000)⟩⟩, .regular ⟨.polynomial 32,[7, 160, 3, 17, 156, 18, 119],⟨areaIndex (0,2,7),true,(20741/200000)⟩⟩,
   .regular ⟨.polynomial 12,[130, 114, 150, 162, 11, 161, 15],⟨areaIndex (1,4,7),true,(139043/1000000)⟩⟩, .regular ⟨.polynomial 37,[150, 151, 137, 24, 30, 155, 13],⟨areaIndex (1,5,7),true,(104469/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(104469/500000)⟩, ⟨areaIndex (1,4,7),true,(139043/1000000)⟩, ⟨areaIndex (0,2,7),true,(20741/200000)⟩,
   ⟨areaIndex (0,2,9),true,(27723/250000)⟩, ⟨areaIndex (0,4,8),true,(9183/62500)⟩, ⟨areaIndex (2,3,7),true,(16707/100000)⟩,
   ⟨areaIndex (2,4,9),true,(361271/1000000)⟩, ⟨areaIndex (2,4,5),true,(313413/1000000)⟩, ⟨areaIndex (2,3,4),true,(394423/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(311027/1000000)⟩, ⟨areaIndex (1,2,4),true,(356317/1000000)⟩, ⟨areaIndex (0,2,4),true,(392561/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[157, 147, 138, 10, 155, 7, 26],⟨areaIndex (1,5,8),true,(269169/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 148, 153, 8, 0, 149, 127],⟨areaIndex (5,7,8),true,(47437/500000)⟩⟩,
   .regular ⟨.polynomial 39,[147, 145, 0],⟨areaIndex (2,5,8),true,(140437/500000)⟩⟩, .regular ⟨.polynomial 40,[141, 139, 1],⟨areaIndex (3,5,7),true,(140437/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (2,4,9),false,(686587/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 24] ⟨areaIndex (1,2,3),true,(34513/250000)⟩,
   .regular ⟨.polynomial 23,[14],⟨areaIndex (2,4,5),false,(605577/1000000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,3,4),false,(686587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[25, 136, 171, 111, 181, 17, 167],⟨areaIndex (1,2,7),true,(125329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[25, 152, 161, 0, 122, 16, 143],⟨areaIndex (4,5,7),true,(127653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[134, 151, 23, 165, 169, 160, 16],⟨areaIndex (2,8,9),true,(176693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[134, 149, 10, 166, 5, 162],⟨areaIndex (2,3,8),true,(104257/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(104257/500000)⟩, ⟨areaIndex (2,8,9),true,(176693/1000000)⟩, ⟨areaIndex (4,5,7),true,(127653/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(125329/1000000)⟩, ⟨areaIndex (2,3,4),false,(686587/1000000)⟩, ⟨areaIndex (2,4,5),false,(605577/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(34513/250000)⟩, ⟨areaIndex (2,4,9),false,(686587/1000000)⟩, ⟨areaIndex (3,5,7),true,(140437/500000)⟩,
   ⟨areaIndex (2,5,8),true,(140437/500000)⟩, ⟨areaIndex (5,7,8),true,(47437/500000)⟩, ⟨areaIndex (1,5,8),true,(269169/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[27, 140, 121, 164, 183, 16, 176],⟨areaIndex (0,4,7),true,(49471/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[110, 9, 158, 18, 186, 25, 183],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[111, 152, 11, 2, 8, 137],⟨areaIndex (1,3,8),false,(283929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 5, 160, 163, 7, 111],⟨areaIndex (3,4,7),false,(522699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[11, 146, 5, 163, 19, 143],⟨areaIndex (0,8,9),false,(626683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[12, 147, 6, 164, 143, 142],⟨areaIndex (1,2,8),false,(314201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[13, 148, 7, 165, 177, 140],⟨areaIndex (1,8,9),false,(639437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[14, 149, 8, 166, 11, 169],⟨areaIndex (2,3,8),false,(48799/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 152, 156, 161, 178, 21],⟨areaIndex (1,4,8),true,(148217/1000000)⟩⟩, .regular ⟨.polynomial 41,[173, 19],⟨areaIndex (1,3,5),true,(173681/250000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 189, 178],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩, .regular ⟨.polynomial 25,[25, 10, 171],⟨areaIndex (0,2,4),true,(394589/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(394589/1000000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (1,3,5),true,(173681/250000)⟩,
   ⟨areaIndex (1,4,8),true,(148217/1000000)⟩, ⟨areaIndex (2,3,8),false,(48799/100000)⟩, ⟨areaIndex (1,8,9),false,(639437/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(314201/500000)⟩, ⟨areaIndex (0,8,9),false,(626683/1000000)⟩, ⟨areaIndex (3,4,7),false,(522699/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(283929/500000)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩, ⟨areaIndex (0,4,7),true,(49471/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[15, 25, 172],⟨areaIndex (1,2,4),true,(89343/250000)⟩⟩, .regular ⟨.polynomial 27,[16, 177, 168],⟨areaIndex (1,2,8),true,(311329/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 173, 167],⟨areaIndex (2,3,4),true,(197257/500000)⟩⟩, .regular ⟨.polynomial 28,[175, 172, 17],⟨areaIndex (2,4,5),true,(313653/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[175, 17, 158],⟨areaIndex (2,4,9),true,(362693/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 174, 180, 177, 22],⟨areaIndex (2,3,7),true,(33433/200000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 160, 194, 177, 25],⟨areaIndex (0,4,8),true,(36863/250000)⟩⟩, .regular ⟨.polynomial 9,[147, 2, 195, 190, 153],⟨areaIndex (0,2,9),true,(27761/250000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 195, 3, 18, 191, 19, 154],⟨areaIndex (0,2,7),true,(26019/250000)⟩⟩, .regular ⟨.polynomial 12,[165, 149, 185, 197, 12, 196, 16],⟨areaIndex (1,4,7),true,(13921/100000)⟩⟩,
   .regular ⟨.polynomial 37,[185, 186, 172, 25, 31, 190, 14],⟨areaIndex (1,5,7),true,(104837/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 182, 173, 10, 190, 7, 27],⟨areaIndex (1,5,8),true,(67491/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(67491/250000)⟩, ⟨areaIndex (1,5,7),true,(104837/500000)⟩, ⟨areaIndex (1,4,7),true,(13921/100000)⟩,
   ⟨areaIndex (0,2,7),true,(26019/250000)⟩, ⟨areaIndex (0,2,9),true,(27761/250000)⟩, ⟨areaIndex (0,4,8),true,(36863/250000)⟩,
   ⟨areaIndex (2,3,7),true,(33433/200000)⟩, ⟨areaIndex (2,4,9),true,(362693/1000000)⟩, ⟨areaIndex (2,4,5),true,(313653/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(197257/500000)⟩, ⟨areaIndex (1,2,8),true,(311329/1000000)⟩, ⟨areaIndex (1,2,4),true,(89343/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[1, 183, 188, 8, 0, 184, 162],⟨areaIndex (5,7,8),true,(47543/500000)⟩⟩, .regular ⟨.polynomial 42,[28, 3, 185],⟨areaIndex (1,2,4),true,(357539/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[183, 181, 1],⟨areaIndex (2,5,8),true,(140543/500000)⟩⟩, .regular ⟨.polynomial 40,[177, 175, 2],⟨areaIndex (3,5,7),true,(140543/500000)⟩⟩,
   .regular ⟨.polynomial 21,[12],⟨areaIndex (2,4,9),false,(686347/1000000)⟩⟩, .support 43 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [3, 34] ⟨areaIndex (1,2,5),true,(145889/1000000)⟩,
   .support 34 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [16, 27] ⟨areaIndex (1,2,3),true,(138513/1000000)⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (2,4,5),false,(302743/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (2,3,4),false,(686347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[28, 173, 208, 148, 218, 19, 204],⟨areaIndex (1,2,7),true,(627/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[28, 189, 198, 0, 159, 18, 180],⟨areaIndex (4,5,7),true,(127703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[171, 188, 26, 202, 206, 197, 18],⟨areaIndex (2,8,9),true,(177137/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(177137/1000000)⟩, ⟨areaIndex (4,5,7),true,(127703/1000000)⟩, ⟨areaIndex (1,2,7),true,(627/5000)⟩,
   ⟨areaIndex (2,3,4),false,(686347/1000000)⟩, ⟨areaIndex (2,4,5),false,(302743/500000)⟩, ⟨areaIndex (1,2,3),true,(138513/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(145889/1000000)⟩, ⟨areaIndex (2,4,9),false,(686347/1000000)⟩, ⟨areaIndex (3,5,7),true,(140543/500000)⟩,
   ⟨areaIndex (2,5,8),true,(140543/500000)⟩, ⟨areaIndex (1,2,4),true,(357539/1000000)⟩, ⟨areaIndex (5,7,8),true,(47543/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[171, 186, 12, 203, 5, 199],⟨areaIndex (2,3,8),true,(208557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[172, 187, 13, 204, 7, 146],⟨areaIndex (2,5,8),false,(110509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[31, 178, 159, 202, 221, 19, 214],⟨areaIndex (0,4,7),true,(198031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[148, 11, 196, 21, 224, 28, 221],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[149, 190, 13, 3, 9, 175],⟨areaIndex (1,3,8),false,(567579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 6, 198, 201, 8, 149],⟨areaIndex (3,4,7),false,(130627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 184, 6, 201, 22, 181],⟨areaIndex (0,8,9),false,(313287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 185, 7, 202, 181, 180],⟨areaIndex (1,2,8),false,(12567/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[15, 186, 8, 203, 215, 178],⟨areaIndex (1,8,9),false,(639347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[16, 187, 9, 204, 12, 207],⟨areaIndex (2,3,8),false,(243873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 21, 201, 203, 208, 195, 193],⟨areaIndex (3,7,9),true,(62153/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 191, 195, 200, 217, 25],⟨areaIndex (1,4,8),true,(148301/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(148301/1000000)⟩, ⟨areaIndex (3,7,9),true,(62153/500000)⟩, ⟨areaIndex (2,3,8),false,(243873/500000)⟩,
   ⟨areaIndex (1,8,9),false,(639347/1000000)⟩, ⟨areaIndex (1,2,8),false,(12567/20000)⟩, ⟨areaIndex (0,8,9),false,(313287/500000)⟩,
   ⟨areaIndex (3,4,7),false,(130627/250000)⟩, ⟨areaIndex (1,3,8),false,(567579/1000000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩,
   ⟨areaIndex (0,4,7),true,(198031/1000000)⟩, ⟨areaIndex (2,5,8),false,(110509/200000)⟩, ⟨areaIndex (2,3,8),true,(208557/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[212, 23],⟨areaIndex (1,3,5),true,(86867/125000)⟩⟩, .regular ⟨.polynomial 24,[9, 228, 217],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 11, 210],⟨areaIndex (0,2,4),true,(395107/1000000)⟩⟩, .regular ⟨.polynomial 44,[230, 226, 4],⟨areaIndex (0,3,9),true,(155153/500000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 30, 212],⟨areaIndex (1,2,4),true,(35761/100000)⟩⟩, .regular ⟨.polynomial 27,[19, 217, 208],⟨areaIndex (1,2,8),true,(1557/5000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 213, 207],⟨areaIndex (2,3,4),true,(394557/1000000)⟩⟩, .regular ⟨.polynomial 28,[215, 212, 20],⟨areaIndex (2,4,5),true,(313703/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[215, 20, 198],⟨areaIndex (2,4,9),true,(363137/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 199, 233, 216, 28],⟨areaIndex (0,4,8),true,(147573/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[186, 1, 234, 229, 192],⟨areaIndex (0,2,9),true,(27773/250000)⟩⟩, .regular ⟨.polynomial 32,[6, 234, 2, 19, 230, 20, 193],⟨areaIndex (0,2,7),true,(104173/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(104173/1000000)⟩, ⟨areaIndex (0,2,9),true,(27773/250000)⟩, ⟨areaIndex (0,4,8),true,(147573/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(363137/1000000)⟩, ⟨areaIndex (2,4,5),true,(313703/1000000)⟩, ⟨areaIndex (2,3,4),true,(394557/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(1557/5000)⟩, ⟨areaIndex (1,2,4),true,(35761/100000)⟩, ⟨areaIndex (0,3,9),true,(155153/500000)⟩,
   ⟨areaIndex (0,2,4),true,(395107/1000000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (1,3,5),true,(86867/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[204, 188, 224, 236, 12, 235, 17],⟨areaIndex (1,4,7),true,(69623/500000)⟩⟩, .regular ⟨.polynomial 37,[224, 225, 211, 27, 34, 229, 15],⟨areaIndex (1,5,7),true,(26229/125000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 221, 212, 9, 229, 6, 29],⟨areaIndex (1,5,8),true,(13507/50000)⟩⟩, .regular ⟨.polynomial 38,[1, 222, 227, 7, 0, 223, 201],⟨areaIndex (5,7,8),true,(23783/250000)⟩⟩,
   .regular ⟨.polynomial 39,[221, 219, 0],⟨areaIndex (2,5,8),true,(70283/250000)⟩⟩, .regular ⟨.polynomial 21,[9],⟨areaIndex (2,4,9),false,(686297/1000000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 25] ⟨areaIndex (1,2,3),true,(138629/1000000)⟩, .regular ⟨.polynomial 23,[12],⟨areaIndex (2,4,5),false,(605443/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12],⟨areaIndex (2,3,4),false,(686297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[26, 209, 244, 184, 254, 15, 240],⟨areaIndex (1,2,7),true,(15677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[26, 225, 234, 0, 195, 14, 216],⟨areaIndex (4,5,7),true,(127713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[207, 224, 23, 238, 242, 233, 14],⟨areaIndex (2,8,9),true,(7091/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(7091/40000)⟩, ⟨areaIndex (4,5,7),true,(127713/1000000)⟩, ⟨areaIndex (1,2,7),true,(15677/125000)⟩,
   ⟨areaIndex (2,3,4),false,(686297/1000000)⟩, ⟨areaIndex (2,4,5),false,(605443/1000000)⟩, ⟨areaIndex (1,2,3),true,(138629/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(686297/1000000)⟩, ⟨areaIndex (2,5,8),true,(70283/250000)⟩, ⟨areaIndex (5,7,8),true,(23783/250000)⟩,
   ⟨areaIndex (1,5,8),true,(13507/50000)⟩, ⟨areaIndex (1,5,7),true,(26229/125000)⟩, ⟨areaIndex (1,4,7),true,(69623/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[207, 222, 9, 239, 5, 235],⟨areaIndex (2,3,8),true,(26071/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[28, 213, 194, 237, 256, 15, 249],⟨areaIndex (0,4,7),true,(198063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[183, 224, 9, 1, 7, 209],⟨areaIndex (1,3,8),false,(567517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 4, 232, 235, 6, 183],⟨areaIndex (3,4,7),false,(261231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[10, 218, 4, 235, 17, 215],⟨areaIndex (0,8,9),false,(626549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[11, 219, 5, 236, 215, 214],⟨areaIndex (1,2,8),false,(628339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[12, 220, 6, 237, 249, 212],⟨areaIndex (1,8,9),false,(639329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[13, 221, 7, 238, 10, 241],⟨areaIndex (2,3,8),false,(97539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 224, 228, 233, 250, 19],⟨areaIndex (1,4,8),true,(927/6250)⟩⟩, .regular ⟨.polynomial 41,[245, 17],⟨areaIndex (1,3,5),true,(347491/500000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 8, 242],⟨areaIndex (0,2,4),true,(98809/250000)⟩⟩, .regular ⟨.polynomial 26,[13, 22, 243],⟨areaIndex (1,2,4),true,(178831/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(178831/500000)⟩, ⟨areaIndex (0,2,4),true,(98809/250000)⟩, ⟨areaIndex (1,3,5),true,(347491/500000)⟩,
   ⟨areaIndex (1,4,8),true,(927/6250)⟩, ⟨areaIndex (2,3,8),false,(97539/200000)⟩, ⟨areaIndex (1,8,9),false,(639329/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(628339/1000000)⟩, ⟨areaIndex (0,8,9),false,(626549/1000000)⟩, ⟨areaIndex (3,4,7),false,(261231/500000)⟩,
   ⟨areaIndex (1,3,8),false,(567517/1000000)⟩, ⟨areaIndex (0,4,7),true,(198063/1000000)⟩, ⟨areaIndex (2,3,8),true,(26071/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[14, 248, 239],⟨areaIndex (1,2,8),true,(38927/125000)⟩⟩, .regular ⟨.polynomial 35,[12, 244, 238],⟨areaIndex (2,3,4),true,(49321/125000)⟩⟩,
   .regular ⟨.polynomial 28,[246, 243, 15],⟨areaIndex (2,4,5),true,(313713/1000000)⟩⟩, .regular ⟨.polynomial 29,[246, 15, 229],⟨areaIndex (2,4,9),true,(14531/40000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 230, 264, 247, 22],⟨areaIndex (0,4,8),true,(73801/500000)⟩⟩, .regular ⟨.polynomial 9,[217, 1, 265, 260, 223],⟨areaIndex (0,2,9),true,(55553/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 265, 2, 50, 261, 16, 224],⟨areaIndex (0,2,7),true,(521/5000)⟩⟩, .regular ⟨.polynomial 12,[235, 219, 255, 267, 10, 266, 14],⟨areaIndex (1,4,7),true,(27851/200000)⟩⟩,
   .regular ⟨.polynomial 37,[255, 256, 242, 22, 27, 260, 12],⟨areaIndex (1,5,7),true,(104933/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 252, 243, 9, 260, 6, 24],⟨areaIndex (1,5,8),true,(270177/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 253, 258, 7, 0, 254, 232],⟨areaIndex (5,7,8),true,(47571/500000)⟩⟩, .regular ⟨.polynomial 39,[252, 250, 0],⟨areaIndex (2,5,8),true,(140571/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(140571/500000)⟩, ⟨areaIndex (5,7,8),true,(47571/500000)⟩, ⟨areaIndex (1,5,8),true,(270177/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(104933/500000)⟩, ⟨areaIndex (1,4,7),true,(27851/200000)⟩, ⟨areaIndex (0,2,7),true,(521/5000)⟩,
   ⟨areaIndex (0,2,9),true,(55553/500000)⟩, ⟨areaIndex (0,4,8),true,(73801/500000)⟩, ⟨areaIndex (2,4,9),true,(14531/40000)⟩,
   ⟨areaIndex (2,4,5),true,(313713/1000000)⟩, ⟨areaIndex (2,3,4),true,(49321/125000)⟩, ⟨areaIndex (1,2,8),true,(38927/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[9],⟨areaIndex (2,4,9),false,(686287/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 22] ⟨areaIndex (1,2,3),true,(27731/200000)⟩,
   .regular ⟨.polynomial 23,[12],⟨areaIndex (2,4,5),false,(75679/125000)⟩⟩, .regular ⟨.polynomial 23,[12],⟨areaIndex (2,3,4),false,(686287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[23, 240, 275, 215, 285, 15, 271],⟨areaIndex (1,2,7),true,(125419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[23, 256, 265, 0, 226, 14, 247],⟨areaIndex (4,5,7),true,(25543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[238, 255, 21, 269, 273, 264, 14],⟨areaIndex (2,8,9),true,(88659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[238, 253, 9, 270, 5, 266],⟨areaIndex (2,3,8),true,(208571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[25, 244, 225, 268, 287, 15, 280],⟨areaIndex (0,4,7),true,(198071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[214, 255, 9, 1, 290, 55, 287],⟨areaIndex (0,1,8),true,(157241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 4, 263, 266, 6, 214],⟨areaIndex (3,4,7),false,(130613/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[10, 249, 4, 266, 17, 246],⟨areaIndex (0,8,9),false,(626543/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(626543/1000000)⟩, ⟨areaIndex (3,4,7),false,(130613/250000)⟩, ⟨areaIndex (0,1,8),true,(157241/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(198071/1000000)⟩, ⟨areaIndex (2,3,8),true,(208571/1000000)⟩, ⟨areaIndex (2,8,9),true,(88659/500000)⟩,
   ⟨areaIndex (4,5,7),true,(25543/200000)⟩, ⟨areaIndex (1,2,7),true,(125419/1000000)⟩, ⟨areaIndex (2,3,4),false,(686287/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(75679/125000)⟩, ⟨areaIndex (1,2,3),true,(27731/200000)⟩, ⟨areaIndex (2,4,9),false,(686287/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[11, 250, 5, 267, 279, 242],⟨areaIndex (1,8,9),false,(25573/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 253, 257, 262, 279, 17],⟨areaIndex (1,4,8),true,(5933/40000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 5, 270],⟨areaIndex (0,2,4),true,(395271/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 19, 271],⟨areaIndex (1,2,4),true,(178837/500000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 276, 267],⟨areaIndex (1,2,8),true,(311419/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 272, 266],⟨areaIndex (2,3,4),true,(394571/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[274, 271, 12],⟨areaIndex (2,4,5),true,(62743/200000)⟩⟩, .regular ⟨.polynomial 29,[274, 12, 257],⟨areaIndex (2,4,9),true,(181659/500000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 258, 292, 275, 19],⟨areaIndex (0,4,8),true,(147609/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 292, 1, 77, 288, 12, 251],⟨areaIndex (0,2,7),true,(104207/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[262, 246, 282, 294, 8, 293, 10],⟨areaIndex (1,4,7),true,(139257/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 14, 279],⟨areaIndex (0,2,4),true,(197639/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(197639/500000)⟩, ⟨areaIndex (1,4,7),true,(139257/1000000)⟩, ⟨areaIndex (0,2,7),true,(104207/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(147609/1000000)⟩, ⟨areaIndex (2,4,9),true,(181659/500000)⟩, ⟨areaIndex (2,4,5),true,(62743/200000)⟩,
   ⟨areaIndex (2,3,4),true,(394571/1000000)⟩, ⟨areaIndex (1,2,8),true,(311419/1000000)⟩, ⟨areaIndex (1,2,4),true,(178837/500000)⟩,
   ⟨areaIndex (0,2,4),true,(395271/1000000)⟩, ⟨areaIndex (1,4,8),true,(5933/40000)⟩, ⟨areaIndex (1,8,9),false,(25573/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(137257/200000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(605429/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (2,3,4),false,(137257/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[15, 263, 298, 238, 308, 10, 294],⟨areaIndex (1,2,7),true,(6271/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[260, 277, 14, 291, 295, 286, 8],⟨areaIndex (2,8,9),true,(44333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[16, 265, 246, 289, 308, 8, 301],⟨areaIndex (0,4,7),true,(24759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[4, 24, 283, 286, 3, 234],⟨areaIndex (3,4,7),false,(10449/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[6, 269, 2, 286, 7, 303],⟨areaIndex (0,4,8),true,(14761/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[7, 270, 3, 287, 299, 262],⟨areaIndex (1,8,9),false,(159831/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[2, 273, 277, 282, 2],⟨areaIndex (3,4,8),false,(6729/20000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 11, 290],⟨areaIndex (1,2,4),true,(357677/1000000)⟩⟩, .regular ⟨.polynomial 29,[290, 6, 273],⟨areaIndex (2,4,9),true,(90833/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(90833/250000)⟩, ⟨areaIndex (1,2,4),true,(357677/1000000)⟩, ⟨areaIndex (3,4,8),false,(6729/20000)⟩,
   ⟨areaIndex (1,8,9),false,(159831/250000)⟩, ⟨areaIndex (0,4,8),true,(14761/100000)⟩, ⟨areaIndex (3,4,7),false,(10449/20000)⟩,
   ⟨areaIndex (0,4,7),true,(24759/125000)⟩, ⟨areaIndex (2,8,9),true,(44333/250000)⟩, ⟨areaIndex (1,2,7),true,(6271/50000)⟩,
   ⟨areaIndex (2,3,4),false,(137257/200000)⟩, ⟨areaIndex (2,4,5),false,(605429/1000000)⟩, ⟨areaIndex (2,4,9),false,(137257/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[1, 307, 0, 92, 303, 6, 266],⟨areaIndex (0,2,7),true,(104209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[269, 286, 23, 300, 304, 295, 1],⟨areaIndex (2,8,9),true,(22167/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[5, 274, 255, 298, 317, 6, 310],⟨areaIndex (0,4,7),true,(198073/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 0, 295],⟨areaIndex (0,2,4),true,(197641/500000)⟩⟩,
   .regular ⟨.polynomial 29,[295, 2, 278],⟨areaIndex (2,4,9),true,(45417/125000)⟩⟩, .regular ⟨.polynomial 7,[1, 279, 313, 296, 16],⟨areaIndex (0,4,8),true,(147611/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 313, 1, 98, 309, 3, 272],⟨areaIndex (0,2,7),true,(10421/100000)⟩⟩, .regular ⟨.polynomial 45,[0, 4, 299],⟨areaIndex (0,2,4),true,(395283/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(395283/1000000)⟩, ⟨areaIndex (0,2,7),true,(10421/100000)⟩, ⟨areaIndex (0,4,8),true,(147611/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(45417/125000)⟩, ⟨areaIndex (0,2,4),true,(197641/500000)⟩, ⟨areaIndex (0,4,7),true,(198073/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(22167/125000)⟩, ⟨areaIndex (0,2,7),true,(104209/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(457/4000)⟩, ⟨areaIndex (0,1,8),true,(157241/1000000)⟩, ⟨areaIndex (0,2,4),true,(395283/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(155153/500000)⟩, ⟨areaIndex (0,4,8),true,(147611/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(280287/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(6729/20000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmppmStage2
