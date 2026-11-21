module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(788867/1000000)), ((119811/1000000),(200087/250000)), ((55857/250000),(907/1000)), ((508943/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(84520427471/100000000000)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,4),false,(16716544867/20000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (84520427471/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (16716544867/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 1 7 2 3 4 5

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 3 5 1 4 8 9

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 3 5 2 4 8 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (1,3,4,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (1,4,8,9)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (2,3,4,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,4,8,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation11 : Relation := .fan (0,1,8) 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (0,2,3) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (0,2,9) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (1,3,4) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (1,4,9) 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .fan (1,5,8) 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (2,3,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,4,5) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,9) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (2,5,8) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,5,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (3,4,7) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (4,7,9) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 7 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 3 5 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 5 1 3 4 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 1 4 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 9 1 3 5 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 9 2 3 5 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   clause9_holds S hs,
   clause10_holds S hs,
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[37, 16, 36, 18, 1],⟨areaIndex (1,3,8),true,(1729/15625)⟩⟩, .regular ⟨.polynomial 1,[30, 17, 29, 19, 2],⟨areaIndex (2,3,8),true,(1729/15625)⟩⟩,
   .regular ⟨.polynomial 2,[31, 33, 21, 42, 30, 36, 4],⟨areaIndex (1,3,7),true,(10271/100000)⟩⟩, .regular ⟨.polynomial 3,[36, 18, 11, 39, 35, 19, 4],⟨areaIndex (1,8,9),true,(15683/125000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 19, 12, 32, 27, 20, 5],⟨areaIndex (2,8,9),true,(15683/125000)⟩⟩, .regular ⟨.polynomial 5,[4, 38, 23],⟨areaIndex (1,3,4),true,(18541/62500)⟩⟩,
   .regular ⟨.polynomial 6,[39, 2, 14],⟨areaIndex (1,4,9),true,(38933/125000)⟩⟩, .regular ⟨.polynomial 7,[5, 31, 25],⟨areaIndex (2,3,4),true,(18541/62500)⟩⟩,
   .regular ⟨.polynomial 8,[32, 3, 16],⟨areaIndex (2,4,9),true,(38933/125000)⟩⟩, .regular ⟨.polynomial 9,[28],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 10,[2],⟨areaIndex (2,4,5),false,(43959/62500)⟩⟩, .regular ⟨.polynomial 10,[37],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(43959/62500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),true,(38933/125000)⟩, ⟨areaIndex (2,3,4),true,(18541/62500)⟩, ⟨areaIndex (1,4,9),true,(38933/125000)⟩,
   ⟨areaIndex (1,3,4),true,(18541/62500)⟩, ⟨areaIndex (2,8,9),true,(15683/125000)⟩, ⟨areaIndex (1,8,9),true,(15683/125000)⟩,
   ⟨areaIndex (1,3,7),true,(10271/100000)⟩, ⟨areaIndex (2,3,8),true,(1729/15625)⟩, ⟨areaIndex (1,3,8),true,(1729/15625)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[17, 46, 59, 68, 64, 51, 36],⟨areaIndex (2,7,8),true,(22739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[18, 47, 60, 69, 64, 51, 4],⟨areaIndex (2,7,9),true,(138003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[18, 0, 57, 67, 63, 12, 27],⟨areaIndex (3,7,8),true,(47683/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[19, 1, 58, 68, 63, 41, 26],⟨areaIndex (4,5,7),true,(2857/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[20, 2, 59, 69, 61, 37, 22],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[20, 1, 48, 51, 59, 9, 45],⟨areaIndex (2,3,7),true,(74267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 36, 42, 16, 58, 15, 52],⟨areaIndex (1,7,8),true,(23563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[7, 37, 43, 17, 9, 8],⟨areaIndex (2,5,8),false,(625291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 3, 7, 42, 78, 77, 75],⟨areaIndex (0,1,7),true,(120663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[22, 33, 37, 39, 15, 57],⟨areaIndex (1,3,8),true,(113467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[23, 34, 38, 40, 57, 15, 52],⟨areaIndex (1,8,9),true,(157403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[24, 35, 39, 41, 15, 51],⟨areaIndex (2,3,8),true,(113467/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(113467/1000000)⟩, ⟨areaIndex (1,8,9),true,(157403/1000000)⟩, ⟨areaIndex (1,3,8),true,(113467/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(120663/1000000)⟩, ⟨areaIndex (2,5,8),false,(625291/1000000)⟩, ⟨areaIndex (1,7,8),true,(23563/250000)⟩,
   ⟨areaIndex (2,3,7),true,(74267/500000)⟩, ⟨areaIndex (5,7,8),true,(4717/40000)⟩, ⟨areaIndex (4,5,7),true,(2857/20000)⟩,
   ⟨areaIndex (3,7,8),true,(47683/500000)⟩, ⟨areaIndex (2,7,9),true,(138003/1000000)⟩, ⟨areaIndex (2,7,8),true,(22739/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[25, 36, 40, 42, 14, 13],⟨areaIndex (2,5,8),false,(75423/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[26, 37, 41, 43, 52, 16, 45],⟨areaIndex (2,8,9),true,(157403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[27, 38, 42, 44, 40, 35, 33],⟨areaIndex (7,8,9),true,(15327/125000)⟩⟩, .regular ⟨.polynomial 11,[6, 71, 8],⟨areaIndex (0,1,8),true,(61583/200000)⟩⟩,
   .regular ⟨.polynomial 12,[81, 78, 10],⟨areaIndex (0,2,3),true,(167267/500000)⟩⟩, .regular ⟨.polynomial 13,[82, 72, 15],⟨areaIndex (0,2,9),true,(324003/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 63, 48],⟨areaIndex (1,3,4),true,(299467/1000000)⟩⟩, .regular ⟨.polynomial 15,[64, 8, 39],⟨areaIndex (1,4,9),true,(343403/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 13, 15],⟨areaIndex (1,5,8),true,(305177/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 57, 51],⟨areaIndex (2,3,4),true,(299467/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 56, 18],⟨areaIndex (2,4,5),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 19,[59, 9, 43],⟨areaIndex (2,4,9),true,(343403/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(343403/1000000)⟩, ⟨areaIndex (2,4,5),true,(6577/20000)⟩, ⟨areaIndex (2,3,4),true,(299467/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(305177/1000000)⟩, ⟨areaIndex (1,4,9),true,(343403/1000000)⟩, ⟨areaIndex (1,3,4),true,(299467/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(324003/1000000)⟩, ⟨areaIndex (0,2,3),true,(167267/500000)⟩, ⟨areaIndex (0,1,8),true,(61583/200000)⟩,
   ⟨areaIndex (7,8,9),true,(15327/125000)⟩, ⟨areaIndex (2,8,9),true,(157403/1000000)⟩, ⟨areaIndex (2,5,8),false,(75423/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[58, 23, 19],⟨areaIndex (2,5,8),true,(16231/50000)⟩⟩, .regular ⟨.polynomial 21,[59, 23, 44],⟨areaIndex (2,5,9),true,(324003/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[56, 23, 48],⟨areaIndex (3,4,7),true,(140683/500000)⟩⟩, .regular ⟨.polynomial 23,[49, 47, 12],⟨areaIndex (4,7,9),true,(38577/125000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 86, 59, 93, 5, 90, 30],⟨areaIndex (0,4,7),true,(14629/125000)⟩⟩, .regular ⟨.polynomial 25,[57, 5, 54, 6, 56, 65, 29],⟨areaIndex (5,8,9),true,(24677/250000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 64, 3, 83, 76, 70, 31],⟨areaIndex (1,3,7),true,(131799/1000000)⟩⟩, .regular ⟨.polynomial 27,[77, 5, 3, 84, 11, 65, 32],⟨areaIndex (1,7,9),true,(64527/500000)⟩⟩,
   .regular ⟨.polynomial 28,[80, 52, 60, 12, 11, 61, 44],⟨areaIndex (1,3,8),true,(29283/250000)⟩⟩, .regular ⟨.polynomial 29,[73, 53, 61, 9, 8, 62, 45],⟨areaIndex (2,3,8),true,(119271/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 79, 64],⟨areaIndex (1,3,4),true,(75783/250000)⟩⟩, .regular ⟨.polynomial 30,[78, 3, 54],⟨areaIndex (1,5,9),true,(157527/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(157527/500000)⟩, ⟨areaIndex (1,3,4),true,(75783/250000)⟩, ⟨areaIndex (2,3,8),true,(119271/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(29283/250000)⟩, ⟨areaIndex (1,7,9),true,(64527/500000)⟩, ⟨areaIndex (1,3,7),true,(131799/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(24677/250000)⟩, ⟨areaIndex (0,4,7),true,(14629/125000)⟩, ⟨areaIndex (4,7,9),true,(38577/125000)⟩,
   ⟨areaIndex (3,4,7),true,(140683/500000)⟩, ⟨areaIndex (2,5,9),true,(324003/1000000)⟩, ⟨areaIndex (2,5,8),true,(16231/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[2, 72, 66],⟨areaIndex (2,3,4),true,(305271/1000000)⟩⟩, .regular ⟨.polynomial 31,[61, 57, 7],⟨areaIndex (4,5,9),true,(71177/250000)⟩⟩,
   .regular ⟨.polynomial 10,[1],⟨areaIndex (2,4,5),false,(694729/1000000)⟩⟩, .regular ⟨.polynomial 10,[16],⟨areaIndex (2,3,4),false,(13423/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[57, 86, 11, 31, 23, 94, 3],⟨areaIndex (2,3,7),true,(75259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[58, 87, 12, 32, 23, 91, 17],⟨areaIndex (2,7,9),true,(38713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[58, 0, 97, 107, 103, 8, 67],⟨areaIndex (3,7,8),true,(2413/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[59, 1, 98, 108, 103, 20, 5],⟨areaIndex (4,5,7),true,(30059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[60, 2, 99, 109, 101, 19, 14],⟨areaIndex (5,7,8),true,(124803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[60, 1, 88, 91, 96, 81, 20],⟨areaIndex (2,7,8),true,(58713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 76, 82, 12, 98, 15, 92],⟨areaIndex (1,7,8),true,(12297/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 77, 83, 13, 7],⟨areaIndex (2,3,8),false,(9703/20000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(9703/20000)⟩, ⟨areaIndex (1,7,8),true,(12297/125000)⟩, ⟨areaIndex (2,7,8),true,(58713/500000)⟩,
   ⟨areaIndex (5,7,8),true,(124803/1000000)⟩, ⟨areaIndex (4,5,7),true,(30059/200000)⟩, ⟨areaIndex (3,7,8),true,(2413/25000)⟩,
   ⟨areaIndex (2,7,9),true,(38713/250000)⟩, ⟨areaIndex (2,3,7),true,(75259/500000)⟩, ⟨areaIndex (2,3,4),false,(13423/20000)⟩,
   ⟨areaIndex (2,4,5),false,(694729/1000000)⟩, ⟨areaIndex (4,5,9),true,(71177/250000)⟩, ⟨areaIndex (2,3,4),true,(305271/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[35, 3, 2, 82, 118, 117, 32],⟨areaIndex (0,1,7),true,(1009/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[62, 73, 77, 79, 111, 20, 107],⟨areaIndex (0,7,8),true,(48413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[63, 74, 78, 80, 97, 30, 14],⟨areaIndex (1,8,9),true,(168229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[64, 75, 79, 81, 53, 12],⟨areaIndex (2,5,8),false,(150503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[65, 76, 80, 82, 91, 28, 26],⟨areaIndex (2,8,9),true,(84827/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[66, 77, 81, 83, 79, 25, 72],⟨areaIndex (7,8,9),true,(31833/250000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 4, 7],⟨areaIndex (0,1,8),true,(321327/1000000)⟩⟩, .regular ⟨.polynomial 12,[120, 117, 14],⟨areaIndex (0,2,3),true,(168259/500000)⟩⟩,
   .regular ⟨.polynomial 13,[121, 111, 14],⟨areaIndex (0,2,9),true,(85213/250000)⟩⟩, .regular ⟨.polynomial 15,[102, 6, 77],⟨areaIndex (1,4,9),true,(354229/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[101, 11, 13],⟨areaIndex (1,5,8),true,(316179/1000000)⟩⟩, .regular ⟨.polynomial 18,[96, 93, 15],⟨areaIndex (2,4,5),true,(67259/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(67259/200000)⟩, ⟨areaIndex (1,5,8),true,(316179/1000000)⟩, ⟨areaIndex (1,4,9),true,(354229/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(85213/250000)⟩, ⟨areaIndex (0,2,3),true,(168259/500000)⟩, ⟨areaIndex (0,1,8),true,(321327/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(31833/250000)⟩, ⟨areaIndex (2,8,9),true,(84827/500000)⟩, ⟨areaIndex (2,5,8),false,(150503/250000)⟩,
   ⟨areaIndex (1,8,9),true,(168229/1000000)⟩, ⟨areaIndex (0,7,8),true,(48413/500000)⟩, ⟨areaIndex (0,1,7),true,(1009/8000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[96, 7, 80],⟨areaIndex (2,4,9),true,(177827/500000)⟩⟩, .regular ⟨.polynomial 20,[95, 15, 16],⟨areaIndex (2,5,8),true,(335229/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[96, 20, 81],⟨areaIndex (2,5,9),true,(85213/250000)⟩⟩, .regular ⟨.polynomial 22,[93, 20, 85],⟨areaIndex (3,4,7),true,(7063/25000)⟩⟩,
   .regular ⟨.polynomial 23,[86, 84, 10],⟨areaIndex (4,7,9),true,(78333/250000)⟩⟩, .regular ⟨.polynomial 32,[105, 90, 104, 93, 17],⟨areaIndex (3,5,9),true,(2439/25000)⟩⟩,
   .regular ⟨.polynomial 33,[132, 97, 126, 106, 27],⟨areaIndex (0,3,5),true,(23257/250000)⟩⟩, .regular ⟨.polynomial 24,[30, 125, 98, 132, 7, 129, 69],⟨areaIndex (0,4,7),true,(118741/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[96, 7, 93, 8, 2, 104, 28],⟨areaIndex (5,8,9),true,(547/5000)⟩⟩, .regular ⟨.polynomial 26,[34, 103, 5, 122, 115, 109, 30],⟨areaIndex (1,3,7),true,(67039/500000)⟩⟩,
   .regular ⟨.polynomial 27,[116, 7, 5, 123, 12, 104, 31],⟨areaIndex (1,7,9),true,(134991/1000000)⟩⟩, .regular ⟨.polynomial 28,[119, 91, 99, 13, 12, 100, 83],⟨areaIndex (1,3,8),true,(119533/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(119533/1000000)⟩, ⟨areaIndex (1,7,9),true,(134991/1000000)⟩, ⟨areaIndex (1,3,7),true,(67039/500000)⟩,
   ⟨areaIndex (5,8,9),true,(547/5000)⟩, ⟨areaIndex (0,4,7),true,(118741/1000000)⟩, ⟨areaIndex (0,3,5),true,(23257/250000)⟩,
   ⟨areaIndex (3,5,9),true,(2439/25000)⟩, ⟨areaIndex (4,7,9),true,(78333/250000)⟩, ⟨areaIndex (3,4,7),true,(7063/25000)⟩,
   ⟨areaIndex (2,5,9),true,(85213/250000)⟩, ⟨areaIndex (2,5,8),true,(335229/1000000)⟩, ⟨areaIndex (2,4,9),true,(177827/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[112, 92, 100, 11, 10, 101, 84],⟨areaIndex (2,3,8),true,(60893/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 118, 103],⟨areaIndex (1,3,4),true,(305533/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[117, 3, 93],⟨areaIndex (1,5,9),true,(320991/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 111, 105],⟨areaIndex (2,3,4),true,(153893/500000)⟩⟩,
   .regular ⟨.polynomial 31,[100, 96, 7],⟨areaIndex (4,5,9),true,(1477/5000)⟩⟩, .support 34 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 37] ⟨areaIndex (2,4,7),true,(97169/1000000)⟩,
   .regular ⟨.polynomial 10,[2],⟨areaIndex (2,4,5),false,(346107/500000)⟩⟩, .regular ⟨.polynomial 10,[19],⟨areaIndex (2,3,4),false,(132741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[97, 126, 12, 31, 24, 134, 4],⟨areaIndex (2,3,7),true,(76253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[98, 127, 13, 32, 24, 131, 20],⟨areaIndex (2,7,9),true,(160211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[98, 0, 137, 147, 15, 122, 16],⟨areaIndex (3,5,7),true,(136907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[99, 1, 138, 148, 144, 10, 108],⟨areaIndex (3,7,8),true,(96857/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(96857/1000000)⟩, ⟨areaIndex (3,5,7),true,(136907/1000000)⟩, ⟨areaIndex (2,7,9),true,(160211/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(76253/500000)⟩, ⟨areaIndex (2,3,4),false,(132741/200000)⟩, ⟨areaIndex (2,4,5),false,(346107/500000)⟩,
   ⟨areaIndex (2,4,7),true,(97169/1000000)⟩, ⟨areaIndex (4,5,9),true,(1477/5000)⟩, ⟨areaIndex (2,3,4),true,(153893/500000)⟩,
   ⟨areaIndex (1,5,9),true,(320991/1000000)⟩, ⟨areaIndex (1,3,4),true,(305533/1000000)⟩, ⟨areaIndex (2,3,8),true,(60893/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[100, 2, 139, 149, 144, 24, 7],⟨areaIndex (4,5,7),true,(6109/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[101, 3, 140, 150, 142, 23, 16],⟨areaIndex (5,7,8),true,(127657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[101, 1, 129, 132, 137, 122, 24],⟨areaIndex (2,7,8),true,(23709/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 117, 123, 14, 139, 17, 133],⟨areaIndex (1,7,8),true,(19751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 118, 124, 15, 8],⟨areaIndex (2,3,8),false,(95541/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[91, 6, 123, 8, 9, 102],⟨areaIndex (3,4,7),false,(561249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[38, 4, 3, 124, 160, 159, 35],⟨areaIndex (0,1,7),true,(8017/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[39, 5, 4, 125, 130, 25, 116],⟨areaIndex (3,7,9),true,(93897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[105, 116, 120, 122, 154, 24, 150],⟨areaIndex (0,7,8),true,(48549/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[106, 117, 121, 123, 140, 35, 18],⟨areaIndex (1,8,9),true,(170899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[107, 118, 122, 124, 96, 15],⟨areaIndex (2,5,8),false,(601611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[108, 119, 123, 125, 134, 34, 32],⟨areaIndex (2,8,9),true,(10893/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(10893/62500)⟩, ⟨areaIndex (2,5,8),false,(601611/1000000)⟩, ⟨areaIndex (1,8,9),true,(170899/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(48549/500000)⟩, ⟨areaIndex (3,7,9),true,(93897/1000000)⟩, ⟨areaIndex (0,1,7),true,(8017/62500)⟩,
   ⟨areaIndex (3,4,7),false,(561249/1000000)⟩, ⟨areaIndex (2,3,8),false,(95541/200000)⟩, ⟨areaIndex (1,7,8),true,(19751/200000)⟩,
   ⟨areaIndex (2,7,8),true,(23709/200000)⟩, ⟨areaIndex (5,7,8),true,(127657/1000000)⟩, ⟨areaIndex (4,5,7),true,(6109/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[109, 120, 124, 126, 4, 31, 115],⟨areaIndex (7,8,9),true,(64113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 119, 13, 127, 30, 157, 155],⟨areaIndex (0,5,8),true,(23251/250000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 5, 10],⟨areaIndex (0,1,8),true,(2593/8000)⟩⟩, .regular ⟨.polynomial 12,[164, 161, 18],⟨areaIndex (0,2,3),true,(169253/500000)⟩⟩,
   .regular ⟨.polynomial 13,[165, 155, 18],⟨areaIndex (0,2,9),true,(346211/1000000)⟩⟩, .regular ⟨.polynomial 15,[146, 7, 121],⟨areaIndex (1,4,9),true,(356899/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[145, 14, 16],⟨areaIndex (1,5,8),true,(79853/250000)⟩⟩, .regular ⟨.polynomial 18,[25, 137, 18],⟨areaIndex (2,4,5),true,(171447/500000)⟩⟩,
   .regular ⟨.polynomial 19,[140, 8, 124],⟨areaIndex (2,4,9),true,(11259/31250)⟩⟩, .regular ⟨.polynomial 20,[139, 18, 19],⟨areaIndex (2,5,8),true,(169601/500000)⟩⟩,
   .regular ⟨.polynomial 21,[140, 24, 125],⟨areaIndex (2,5,9),true,(346211/1000000)⟩⟩, .regular ⟨.polynomial 22,[137, 23, 129],⟨areaIndex (3,4,7),true,(282857/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(282857/1000000)⟩, ⟨areaIndex (2,5,9),true,(346211/1000000)⟩, ⟨areaIndex (2,5,8),true,(169601/500000)⟩,
   ⟨areaIndex (2,4,9),true,(11259/31250)⟩, ⟨areaIndex (2,4,5),true,(171447/500000)⟩, ⟨areaIndex (1,5,8),true,(79853/250000)⟩,
   ⟨areaIndex (1,4,9),true,(356899/1000000)⟩, ⟨areaIndex (0,2,9),true,(346211/1000000)⟩, ⟨areaIndex (0,2,3),true,(169253/500000)⟩,
   ⟨areaIndex (0,1,8),true,(2593/8000)⟩, ⟨areaIndex (0,5,8),true,(23251/250000)⟩, ⟨areaIndex (7,8,9),true,(64113/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[130, 128, 11],⟨areaIndex (4,7,9),true,(157113/500000)⟩⟩, .regular ⟨.polynomial 32,[149, 134, 148, 137, 20],⟨areaIndex (3,5,9),true,(99081/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[176, 141, 170, 150, 31],⟨areaIndex (0,3,5),true,(46683/500000)⟩⟩, .regular ⟨.polynomial 24,[35, 169, 142, 176, 7, 173, 113],⟨areaIndex (0,4,7),true,(119917/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[140, 7, 137, 8, 2, 148, 32],⟨areaIndex (5,8,9),true,(22483/200000)⟩⟩, .regular ⟨.polynomial 26,[39, 147, 5, 166, 159, 153, 34],⟨areaIndex (1,3,7),true,(134933/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[160, 7, 5, 167, 12, 148, 35],⟨areaIndex (1,7,9),true,(3417/25000)⟩⟩, .regular ⟨.polynomial 28,[163, 135, 143, 13, 12, 144, 127],⟨areaIndex (1,3,8),true,(120183/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[156, 136, 144, 11, 10, 145, 128],⟨areaIndex (2,3,8),true,(122733/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 162, 147],⟨areaIndex (1,3,4),true,(306183/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[161, 3, 137],⟨areaIndex (1,5,9),true,(8067/25000)⟩⟩, .regular ⟨.polynomial 7,[2, 155, 149],⟨areaIndex (2,3,4),true,(308733/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(308733/1000000)⟩, ⟨areaIndex (1,5,9),true,(8067/25000)⟩, ⟨areaIndex (1,3,4),true,(306183/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(122733/1000000)⟩, ⟨areaIndex (1,3,8),true,(120183/1000000)⟩, ⟨areaIndex (1,7,9),true,(3417/25000)⟩,
   ⟨areaIndex (1,3,7),true,(134933/1000000)⟩, ⟨areaIndex (5,8,9),true,(22483/200000)⟩, ⟨areaIndex (0,4,7),true,(119917/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(46683/500000)⟩, ⟨areaIndex (3,5,9),true,(99081/1000000)⟩, ⟨areaIndex (4,7,9),true,(157113/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[144, 140, 7],⟨areaIndex (4,5,9),true,(59683/200000)⟩⟩, .support 34 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 41] ⟨areaIndex (2,4,7),true,(6209/62500)⟩,
   .regular ⟨.polynomial 10,[2],⟨areaIndex (2,4,5),false,(691267/1000000)⟩⟩, .regular ⟨.polynomial 10,[19],⟨areaIndex (2,3,4),false,(328553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[141, 170, 12, 33, 24, 178, 4],⟨areaIndex (2,3,7),true,(9589/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[142, 171, 13, 34, 24, 175, 20],⟨areaIndex (2,7,9),true,(162193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[142, 0, 181, 191, 15, 166, 16],⟨areaIndex (3,5,7),true,(137359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[143, 1, 182, 192, 188, 10, 152],⟨areaIndex (3,7,8),true,(12123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[144, 2, 183, 193, 188, 24, 7],⟨areaIndex (4,5,7),true,(77007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[145, 3, 184, 194, 31, 23, 16],⟨areaIndex (5,7,8),true,(128597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[145, 1, 173, 176, 181, 166, 24],⟨areaIndex (2,7,8),true,(118963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 161, 167, 14, 183, 17, 177],⟨areaIndex (1,7,8),true,(49467/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(49467/500000)⟩, ⟨areaIndex (2,7,8),true,(118963/1000000)⟩, ⟨areaIndex (5,7,8),true,(128597/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(77007/500000)⟩, ⟨areaIndex (3,7,8),true,(12123/125000)⟩, ⟨areaIndex (3,5,7),true,(137359/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(162193/1000000)⟩, ⟨areaIndex (2,3,7),true,(9589/62500)⟩, ⟨areaIndex (2,3,4),false,(328553/500000)⟩,
   ⟨areaIndex (2,4,5),false,(691267/1000000)⟩, ⟨areaIndex (2,4,7),true,(6209/62500)⟩, ⟨areaIndex (4,5,9),true,(59683/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 162, 168, 15, 8],⟨areaIndex (2,3,8),false,(235553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[135, 6, 167, 8, 9, 146],⟨areaIndex (3,4,7),false,(139201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 4, 3, 168, 204, 203, 35],⟨areaIndex (0,1,7),true,(16091/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[40, 5, 4, 169, 174, 25, 160],⟨areaIndex (3,7,9),true,(47101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[149, 160, 164, 166, 198, 24, 194],⟨areaIndex (0,7,8),true,(48643/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[150, 161, 165, 167, 184, 35, 18],⟨areaIndex (1,8,9),true,(171593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[151, 162, 166, 168, 140, 15],⟨areaIndex (2,5,8),false,(601461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[152, 163, 167, 169, 178, 34, 32],⟨areaIndex (2,8,9),true,(175879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[153, 164, 168, 170, 4, 31, 159],⟨areaIndex (7,8,9),true,(128417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 163, 13, 171, 30, 201, 199],⟨areaIndex (0,5,8),true,(93061/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 5, 10],⟨areaIndex (0,1,8),true,(81237/250000)⟩⟩, .regular ⟨.polynomial 12,[208, 205, 18],⟨areaIndex (0,2,3),true,(10607/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(10607/31250)⟩, ⟨areaIndex (0,1,8),true,(81237/250000)⟩, ⟨areaIndex (0,5,8),true,(93061/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(128417/1000000)⟩, ⟨areaIndex (2,8,9),true,(175879/1000000)⟩, ⟨areaIndex (2,5,8),false,(601461/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(171593/1000000)⟩, ⟨areaIndex (0,7,8),true,(48643/500000)⟩, ⟨areaIndex (3,7,9),true,(47101/500000)⟩,
   ⟨areaIndex (0,1,7),true,(16091/125000)⟩, ⟨areaIndex (3,4,7),false,(139201/250000)⟩, ⟨areaIndex (2,3,8),false,(235553/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[209, 199, 18],⟨areaIndex (0,2,9),true,(348193/1000000)⟩⟩, .regular ⟨.polynomial 15,[190, 7, 165],⟨areaIndex (1,4,9),true,(357593/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[189, 14, 16],⟨areaIndex (1,5,8),true,(320531/1000000)⟩⟩, .regular ⟨.polynomial 18,[25, 181, 18],⟨areaIndex (2,4,5),true,(173179/500000)⟩⟩,
   .regular ⟨.polynomial 19,[184, 8, 168],⟨areaIndex (2,4,9),true,(361879/1000000)⟩⟩, .regular ⟨.polynomial 20,[183, 18, 19],⟨areaIndex (2,5,8),true,(4257/12500)⟩⟩,
   .regular ⟨.polynomial 21,[184, 24, 169],⟨areaIndex (2,5,9),true,(348193/1000000)⟩⟩, .regular ⟨.polynomial 22,[181, 23, 173],⟨areaIndex (3,4,7),true,(35373/125000)⟩⟩,
   .regular ⟨.polynomial 23,[174, 172, 11],⟨areaIndex (4,7,9),true,(314417/1000000)⟩⟩, .regular ⟨.polynomial 32,[193, 178, 192, 181, 20],⟨areaIndex (3,5,9),true,(100469/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[220, 185, 214, 194, 31],⟨areaIndex (0,3,5),true,(46747/500000)⟩⟩, .regular ⟨.polynomial 24,[35, 213, 186, 220, 7, 217, 157],⟨areaIndex (0,4,7),true,(60243/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(60243/500000)⟩, ⟨areaIndex (0,3,5),true,(46747/500000)⟩, ⟨areaIndex (3,5,9),true,(100469/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(314417/1000000)⟩, ⟨areaIndex (3,4,7),true,(35373/125000)⟩, ⟨areaIndex (2,5,9),true,(348193/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(4257/12500)⟩, ⟨areaIndex (2,4,9),true,(361879/1000000)⟩, ⟨areaIndex (2,4,5),true,(173179/500000)⟩,
   ⟨areaIndex (1,5,8),true,(320531/1000000)⟩, ⟨areaIndex (1,4,9),true,(357593/1000000)⟩, ⟨areaIndex (0,2,9),true,(348193/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[184, 7, 181, 8, 2, 192, 32],⟨areaIndex (5,8,9),true,(22891/200000)⟩⟩, .regular ⟨.polynomial 26,[39, 191, 5, 210, 203, 197, 34],⟨areaIndex (1,3,7),true,(135223/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[204, 7, 5, 211, 12, 192, 35],⟨areaIndex (1,7,9),true,(137253/1000000)⟩⟩, .regular ⟨.polynomial 28,[207, 179, 187, 13, 12, 188, 171],⟨areaIndex (1,3,8),true,(120383/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[200, 180, 188, 11, 10, 189, 172],⟨areaIndex (2,3,8),true,(61529/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 206, 191],⟨areaIndex (1,3,4),true,(306383/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[205, 3, 181],⟨areaIndex (1,5,9),true,(323253/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 199, 193],⟨areaIndex (2,3,4),true,(154529/500000)⟩⟩,
   .regular ⟨.polynomial 31,[188, 184, 7],⟨areaIndex (4,5,9),true,(60091/200000)⟩⟩, .support 34 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [13, 41] ⟨areaIndex (2,4,7),true,(50607/500000)⟩,
   .regular ⟨.polynomial 10,[2],⟨areaIndex (2,4,5),false,(345471/500000)⟩⟩, .regular ⟨.polynomial 10,[19],⟨areaIndex (2,3,4),false,(326821/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(326821/500000)⟩, ⟨areaIndex (2,4,5),false,(345471/500000)⟩, ⟨areaIndex (2,4,7),true,(50607/500000)⟩,
   ⟨areaIndex (4,5,9),true,(60091/200000)⟩, ⟨areaIndex (2,3,4),true,(154529/500000)⟩, ⟨areaIndex (1,5,9),true,(323253/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(306383/1000000)⟩, ⟨areaIndex (2,3,8),true,(61529/500000)⟩, ⟨areaIndex (1,3,8),true,(120383/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(137253/1000000)⟩, ⟨areaIndex (1,3,7),true,(135223/1000000)⟩, ⟨areaIndex (5,8,9),true,(22891/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[185, 214, 12, 33, 24, 222, 4],⟨areaIndex (2,3,7),true,(76847/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[186, 215, 13, 34, 24, 219, 20],⟨areaIndex (2,7,9),true,(32561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[186, 0, 225, 235, 15, 210, 16],⟨areaIndex (3,5,7),true,(68819/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[187, 1, 226, 236, 232, 10, 196],⟨areaIndex (3,7,8),true,(97027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[188, 2, 227, 237, 232, 24, 7],⟨areaIndex (4,5,7),true,(154751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[189, 3, 228, 238, 31, 23, 16],⟨areaIndex (5,7,8),true,(64547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[189, 1, 217, 220, 225, 210, 24],⟨areaIndex (2,7,8),true,(119107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 205, 211, 14, 227, 17, 221],⟨areaIndex (1,7,8),true,(99007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 206, 212, 15, 8],⟨areaIndex (2,3,8),false,(233821/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[179, 6, 211, 8, 9, 190],⟨areaIndex (3,4,7),false,(277249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 4, 3, 212, 248, 247, 35],⟨areaIndex (0,1,7),true,(4027/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[192, 203, 207, 209, 241, 23, 237],⟨areaIndex (0,7,8),true,(3043/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(3043/31250)⟩, ⟨areaIndex (0,1,7),true,(4027/31250)⟩, ⟨areaIndex (3,4,7),false,(277249/500000)⟩,
   ⟨areaIndex (2,3,8),false,(233821/500000)⟩, ⟨areaIndex (1,7,8),true,(99007/1000000)⟩, ⟨areaIndex (2,7,8),true,(119107/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(64547/500000)⟩, ⟨areaIndex (4,5,7),true,(154751/1000000)⟩, ⟨areaIndex (3,7,8),true,(97027/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(68819/500000)⟩, ⟨areaIndex (2,7,9),true,(32561/200000)⟩, ⟨areaIndex (2,3,7),true,(76847/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[193, 204, 208, 210, 227, 34, 17],⟨areaIndex (1,8,9),true,(85897/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[194, 205, 209, 211, 183, 14],⟨areaIndex (2,5,8),false,(601409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[195, 206, 210, 212, 221, 33, 31],⟨areaIndex (2,8,9),true,(2757/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 205, 11, 213, 28, 243, 241],⟨areaIndex (0,5,8),true,(46541/500000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 4, 8],⟨areaIndex (0,1,8),true,(325247/1000000)⟩⟩, .regular ⟨.polynomial 12,[250, 247, 16],⟨areaIndex (0,2,3),true,(169847/500000)⟩⟩,
   .regular ⟨.polynomial 13,[251, 241, 16],⟨areaIndex (0,2,9),true,(69761/200000)⟩⟩, .regular ⟨.polynomial 15,[232, 6, 207],⟨areaIndex (1,4,9),true,(178897/500000)⟩⟩,
   .regular ⟨.polynomial 16,[231, 12, 14],⟨areaIndex (1,5,8),true,(321101/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 223, 16],⟨areaIndex (2,4,5),true,(69793/200000)⟩⟩,
   .regular ⟨.polynomial 19,[226, 7, 210],⟨areaIndex (2,4,9),true,(22653/62500)⟩⟩, .regular ⟨.polynomial 20,[225, 16, 17],⟨areaIndex (2,5,8),true,(341201/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(341201/1000000)⟩, ⟨areaIndex (2,4,9),true,(22653/62500)⟩, ⟨areaIndex (2,4,5),true,(69793/200000)⟩,
   ⟨areaIndex (1,5,8),true,(321101/1000000)⟩, ⟨areaIndex (1,4,9),true,(178897/500000)⟩, ⟨areaIndex (0,2,9),true,(69761/200000)⟩,
   ⟨areaIndex (0,2,3),true,(169847/500000)⟩, ⟨areaIndex (0,1,8),true,(325247/1000000)⟩, ⟨areaIndex (0,5,8),true,(46541/500000)⟩,
   ⟨areaIndex (2,8,9),true,(2757/15625)⟩, ⟨areaIndex (2,5,8),false,(601409/1000000)⟩, ⟨areaIndex (1,8,9),true,(85897/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[226, 22, 211],⟨areaIndex (2,5,9),true,(69761/200000)⟩⟩, .regular ⟨.polynomial 22,[223, 21, 215],⟨areaIndex (3,4,7),true,(283027/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[234, 219, 233, 222, 17],⟨areaIndex (3,5,9),true,(101213/1000000)⟩⟩, .regular ⟨.polynomial 33,[261, 226, 255, 235, 28],⟨areaIndex (0,3,5),true,(46769/500000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 254, 227, 261, 6, 258, 198],⟨areaIndex (0,4,7),true,(3777/31250)⟩⟩, .regular ⟨.polynomial 25,[225, 6, 222, 7, 2, 233, 29],⟨areaIndex (5,8,9),true,(5781/50000)⟩⟩,
   .regular ⟨.polynomial 26,[36, 232, 4, 251, 244, 238, 31],⟨areaIndex (1,3,7),true,(135319/1000000)⟩⟩, .regular ⟨.polynomial 28,[247, 219, 227, 11, 10, 228, 211],⟨areaIndex (1,3,8),true,(120467/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[240, 220, 228, 9, 8, 229, 212],⟨areaIndex (2,3,8),true,(123191/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 246, 231],⟨areaIndex (1,3,4),true,(306467/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 238, 232],⟨areaIndex (2,3,4),true,(309191/1000000)⟩⟩, .regular ⟨.polynomial 31,[227, 223, 5],⟨areaIndex (4,5,9),true,(15081/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(15081/50000)⟩, ⟨areaIndex (2,3,4),true,(309191/1000000)⟩, ⟨areaIndex (1,3,4),true,(306467/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(123191/1000000)⟩, ⟨areaIndex (1,3,8),true,(120467/1000000)⟩, ⟨areaIndex (1,3,7),true,(135319/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(5781/50000)⟩, ⟨areaIndex (0,4,7),true,(3777/31250)⟩, ⟨areaIndex (0,3,5),true,(46769/500000)⟩,
   ⟨areaIndex (3,5,9),true,(101213/1000000)⟩, ⟨areaIndex (3,4,7),true,(283027/1000000)⟩, ⟨areaIndex (2,5,9),true,(69761/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 34 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [10, 36] ⟨areaIndex (2,4,7),true,(102187/1000000)⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (2,4,5),false,(690809/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16],⟨areaIndex (2,3,4),false,(130207/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[224, 253, 10, 28, 21, 261, 4],⟨areaIndex (2,3,7),true,(7689/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[225, 254, 11, 29, 21, 258, 17],⟨areaIndex (2,7,9),true,(40751/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[225, 0, 264, 274, 13, 249, 14],⟨areaIndex (3,5,7),true,(13777/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[226, 1, 265, 275, 271, 9, 235],⟨areaIndex (3,7,8),true,(19409/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[227, 2, 266, 276, 271, 21, 7],⟨areaIndex (4,5,7),true,(155257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[228, 3, 267, 277, 28, 20, 14],⟨areaIndex (5,7,8),true,(129351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[228, 1, 256, 259, 264, 249, 21],⟨areaIndex (2,7,8),true,(59587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 244, 250, 13, 266, 15, 260],⟨areaIndex (1,7,8),true,(19809/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 245, 251, 14, 8],⟨areaIndex (2,3,8),false,(93007/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(93007/200000)⟩, ⟨areaIndex (1,7,8),true,(19809/200000)⟩, ⟨areaIndex (2,7,8),true,(59587/500000)⟩,
   ⟨areaIndex (5,7,8),true,(129351/1000000)⟩, ⟨areaIndex (4,5,7),true,(155257/1000000)⟩, ⟨areaIndex (3,7,8),true,(19409/200000)⟩,
   ⟨areaIndex (3,5,7),true,(13777/100000)⟩, ⟨areaIndex (2,7,9),true,(40751/250000)⟩, ⟨areaIndex (2,3,7),true,(7689/50000)⟩,
   ⟨areaIndex (2,3,4),false,(130207/200000)⟩, ⟨areaIndex (2,4,5),false,(690809/1000000)⟩, ⟨areaIndex (2,4,7),true,(102187/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[218, 6, 250, 8, 9, 229],⟨areaIndex (3,4,7),false,(22111/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[35, 4, 3, 251, 287, 286, 32],⟨areaIndex (0,1,7),true,(128913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[231, 242, 246, 248, 280, 21, 276],⟨areaIndex (0,7,8),true,(24359/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[232, 243, 247, 249, 221, 13],⟨areaIndex (2,5,8),false,(150347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[233, 244, 248, 250, 259, 29, 27],⟨areaIndex (2,8,9),true,(44159/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 243, 10, 251, 25, 281, 279],⟨areaIndex (0,5,8),true,(9309/100000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 3, 7],⟨areaIndex (0,1,8),true,(162697/500000)⟩⟩, .regular ⟨.polynomial 12,[288, 285, 15],⟨areaIndex (0,2,3),true,(16989/50000)⟩⟩,
   .regular ⟨.polynomial 13,[289, 279, 15],⟨areaIndex (0,2,9),true,(87251/250000)⟩⟩, .regular ⟨.polynomial 18,[20, 259, 13],⟨areaIndex (2,4,5),true,(87611/250000)⟩⟩,
   .regular ⟨.polynomial 19,[262, 5, 246],⟨areaIndex (2,4,9),true,(90659/250000)⟩⟩, .regular ⟨.polynomial 20,[261, 13, 14],⟨areaIndex (2,5,8),true,(13661/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(13661/40000)⟩, ⟨areaIndex (2,4,9),true,(90659/250000)⟩, ⟨areaIndex (2,4,5),true,(87611/250000)⟩,
   ⟨areaIndex (0,2,9),true,(87251/250000)⟩, ⟨areaIndex (0,2,3),true,(16989/50000)⟩, ⟨areaIndex (0,1,8),true,(162697/500000)⟩,
   ⟨areaIndex (0,5,8),true,(9309/100000)⟩, ⟨areaIndex (2,8,9),true,(44159/250000)⟩, ⟨areaIndex (2,5,8),false,(150347/250000)⟩,
   ⟨areaIndex (0,7,8),true,(24359/250000)⟩, ⟨areaIndex (0,1,7),true,(128913/1000000)⟩, ⟨areaIndex (3,4,7),false,(22111/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[262, 19, 247],⟨areaIndex (2,5,9),true,(87251/250000)⟩⟩, .regular ⟨.polynomial 22,[259, 18, 251],⟨areaIndex (3,4,7),true,(56609/200000)⟩⟩,
   .regular ⟨.polynomial 32,[270, 255, 269, 258, 14],⟨areaIndex (3,5,9),true,(5089/50000)⟩⟩, .regular ⟨.polynomial 33,[297, 262, 291, 271, 25],⟨areaIndex (0,3,5),true,(23389/250000)⟩⟩,
   .regular ⟨.polynomial 24,[29, 290, 263, 297, 6, 294, 234],⟨areaIndex (0,4,7),true,(7567/62500)⟩⟩, .regular ⟨.polynomial 25,[261, 6, 258, 7, 2, 269, 26],⟨areaIndex (5,8,9),true,(58201/500000)⟩⟩,
   .regular ⟨.polynomial 26,[32, 268, 4, 287, 280, 274, 28],⟨areaIndex (1,3,7),true,(135359/1000000)⟩⟩, .regular ⟨.polynomial 29,[275, 255, 263, 8, 7, 264, 247],⟨areaIndex (2,3,8),true,(123247/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 272, 266],⟨areaIndex (2,3,4),true,(309247/1000000)⟩⟩, .regular ⟨.polynomial 31,[261, 257, 3],⟨areaIndex (4,5,9),true,(151201/500000)⟩⟩,
   .support 34 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [8, 31] ⟨areaIndex (2,4,7),true,(20583/200000)⟩, .regular ⟨.polynomial 10,[2],⟨areaIndex (2,4,5),false,(690753/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(690753/1000000)⟩, ⟨areaIndex (2,4,7),true,(20583/200000)⟩, ⟨areaIndex (4,5,9),true,(151201/500000)⟩,
   ⟨areaIndex (2,3,4),true,(309247/1000000)⟩, ⟨areaIndex (2,3,8),true,(123247/1000000)⟩, ⟨areaIndex (1,3,7),true,(135359/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(58201/500000)⟩, ⟨areaIndex (0,4,7),true,(7567/62500)⟩, ⟨areaIndex (0,3,5),true,(23389/250000)⟩,
   ⟨areaIndex (3,5,9),true,(5089/50000)⟩, ⟨areaIndex (3,4,7),true,(56609/200000)⟩, ⟨areaIndex (2,5,9),true,(87251/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[14],⟨areaIndex (2,3,4),false,(162389/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[258, 287, 8, 23, 17, 295, 4],⟨areaIndex (2,3,7),true,(153811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[259, 288, 9, 24, 17, 292, 15],⟨areaIndex (2,7,9),true,(163071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[259, 0, 298, 308, 11, 283, 12],⟨areaIndex (3,5,7),true,(137859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[260, 1, 299, 309, 305, 8, 269],⟨areaIndex (3,7,8),true,(97053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[261, 2, 300, 310, 305, 19, 7],⟨areaIndex (4,5,7),true,(3889/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[262, 3, 301, 311, 24, 18, 12],⟨areaIndex (5,7,8),true,(25901/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[262, 1, 290, 293, 298, 283, 19],⟨areaIndex (2,7,8),true,(14901/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 278, 284, 12, 300, 13, 294],⟨areaIndex (1,7,8),true,(12383/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 279, 285, 13, 8],⟨areaIndex (2,3,8),false,(115889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[252, 6, 284, 8, 9, 263],⟨areaIndex (3,4,7),false,(551799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[31, 4, 3, 285, 321, 320, 28],⟨areaIndex (0,1,7),true,(128937/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128937/1000000)⟩, ⟨areaIndex (3,4,7),false,(551799/1000000)⟩, ⟨areaIndex (2,3,8),false,(115889/250000)⟩,
   ⟨areaIndex (1,7,8),true,(12383/125000)⟩, ⟨areaIndex (2,7,8),true,(14901/125000)⟩, ⟨areaIndex (5,7,8),true,(25901/200000)⟩,
   ⟨areaIndex (4,5,7),true,(3889/25000)⟩, ⟨areaIndex (3,7,8),true,(97053/1000000)⟩, ⟨areaIndex (3,5,7),true,(137859/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(163071/1000000)⟩, ⟨areaIndex (2,3,7),true,(153811/1000000)⟩, ⟨areaIndex (2,3,4),false,(162389/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[265, 276, 280, 282, 314, 19, 310],⟨areaIndex (0,7,8),true,(97469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[266, 277, 281, 283, 255, 13],⟨areaIndex (2,5,8),false,(601379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[267, 278, 282, 284, 293, 27, 25],⟨areaIndex (2,8,9),true,(88349/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 277, 10, 285, 23, 315, 313],⟨areaIndex (0,5,8),true,(93093/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 3, 7],⟨areaIndex (0,1,8),true,(32547/100000)⟩⟩, .regular ⟨.polynomial 13,[322, 312, 14],⟨areaIndex (0,2,9),true,(349071/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 292, 12],⟨areaIndex (2,4,5),true,(14059/40000)⟩⟩, .regular ⟨.polynomial 19,[295, 4, 279],⟨areaIndex (2,4,9),true,(181349/500000)⟩⟩,
   .regular ⟨.polynomial 20,[294, 12, 13],⟨areaIndex (2,5,8),true,(341713/1000000)⟩⟩, .regular ⟨.polynomial 21,[295, 18, 280],⟨areaIndex (2,5,9),true,(349071/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[292, 17, 284],⟨areaIndex (3,4,7),true,(283053/1000000)⟩⟩, .regular ⟨.polynomial 32,[303, 288, 302, 291, 13],⟨areaIndex (3,5,9),true,(20421/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(20421/200000)⟩, ⟨areaIndex (3,4,7),true,(283053/1000000)⟩, ⟨areaIndex (2,5,9),true,(349071/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(341713/1000000)⟩, ⟨areaIndex (2,4,9),true,(181349/500000)⟩, ⟨areaIndex (2,4,5),true,(14059/40000)⟩,
   ⟨areaIndex (0,2,9),true,(349071/1000000)⟩, ⟨areaIndex (0,1,8),true,(32547/100000)⟩, ⟨areaIndex (0,5,8),true,(93093/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(88349/500000)⟩, ⟨areaIndex (2,5,8),false,(601379/1000000)⟩, ⟨areaIndex (0,7,8),true,(97469/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[27, 322, 295, 329, 5, 326, 266],⟨areaIndex (0,4,7),true,(30303/250000)⟩⟩, .regular ⟨.polynomial 25,[293, 5, 290, 6, 1, 301, 24],⟨areaIndex (5,8,9),true,(11687/100000)⟩⟩,
   .regular ⟨.polynomial 29,[306, 286, 294, 6, 5, 295, 278],⟨areaIndex (2,3,8),true,(4931/40000)⟩⟩, .regular ⟨.polynomial 7,[0, 303, 297],⟨areaIndex (2,3,4),true,(12371/40000)⟩⟩,
   .regular ⟨.polynomial 31,[292, 288, 2],⟨areaIndex (4,5,9),true,(30287/100000)⟩⟩, .support 34 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [6, 28] ⟨areaIndex (2,4,7),true,(103327/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[287, 316, 5, 18, 12, 320, 10],⟨areaIndex (2,7,9),true,(20387/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[287, 0, 326, 336, 331, 12, 2],⟨areaIndex (4,5,7),true,(1947/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[288, 1, 327, 337, 16, 11, 6],⟨areaIndex (5,7,8),true,(25919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[288, 1, 316, 319, 324, 309, 12],⟨areaIndex (2,7,8),true,(29807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[20, 1, 0, 308, 344, 343, 17],⟨areaIndex (0,1,7),true,(2579/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[288, 299, 303, 305, 314, 15, 13],⟨areaIndex (2,8,9),true,(88359/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(88359/500000)⟩, ⟨areaIndex (0,1,7),true,(2579/20000)⟩, ⟨areaIndex (2,7,8),true,(29807/250000)⟩,
   ⟨areaIndex (5,7,8),true,(25919/200000)⟩, ⟨areaIndex (4,5,7),true,(1947/12500)⟩, ⟨areaIndex (2,7,9),true,(20387/125000)⟩,
   ⟨areaIndex (2,4,7),true,(103327/1000000)⟩, ⟨areaIndex (4,5,9),true,(30287/100000)⟩, ⟨areaIndex (2,3,4),true,(12371/40000)⟩,
   ⟨areaIndex (2,3,8),true,(4931/40000)⟩, ⟨areaIndex (5,8,9),true,(11687/100000)⟩, ⟨areaIndex (0,4,7),true,(30303/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[341, 331, 5],⟨areaIndex (0,2,9),true,(43637/125000)⟩⟩, .regular ⟨.polynomial 18,[7, 311, 5],⟨areaIndex (2,4,5),true,(352087/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[314, 2, 298],⟨areaIndex (2,4,9),true,(181359/500000)⟩⟩, .regular ⟨.polynomial 20,[313, 5, 6],⟨areaIndex (2,5,8),true,(341823/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 338, 311, 345, 2, 342, 282],⟨areaIndex (0,4,7),true,(60647/500000)⟩⟩, .regular ⟨.polynomial 29,[321, 301, 309, 2, 1, 310, 293],⟨areaIndex (2,3,8),true,(123289/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4],⟨areaIndex (2,3,4),false,(647913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[300, 329, 2, 8, 6, 333, 4],⟨areaIndex (2,7,9),true,(81553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[300, 0, 339, 349, 345, 2, 309],⟨areaIndex (3,7,8),true,(48529/500000)⟩⟩, .regular ⟨.polynomial 22,[315, 0, 307],⟨areaIndex (3,4,7),true,(141529/500000)⟩⟩,
   .support 34 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [0, 3] ⟨areaIndex (2,4,7),true,(12973/125000)⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(12973/125000)⟩, ⟨areaIndex (3,4,7),true,(141529/500000)⟩, ⟨areaIndex (3,7,8),true,(48529/500000)⟩,
   ⟨areaIndex (2,7,9),true,(81553/500000)⟩, ⟨areaIndex (2,3,4),false,(647913/1000000)⟩, ⟨areaIndex (2,3,8),true,(123289/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(60647/500000)⟩, ⟨areaIndex (2,5,8),true,(341823/1000000)⟩, ⟨areaIndex (2,4,9),true,(181359/500000)⟩,
   ⟨areaIndex (2,4,5),true,(352087/1000000)⟩, ⟨areaIndex (0,2,9),true,(43637/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(12973/125000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpppStage0
