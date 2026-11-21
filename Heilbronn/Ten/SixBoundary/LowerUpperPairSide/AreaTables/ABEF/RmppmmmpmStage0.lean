module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,4),false,(16716544867/20000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (16716544867/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .six 1 7 2 3 4 5

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .affine (2,3,4,8)

def clause2 : Clause := [(relation2.index facts true).getD []]

def terms3 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause3 : Clause := [(terms3.index facts).getD []]

theorem clause3_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause3).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms4 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation5 : Relation := .fan (0,1,8) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (0,2,3) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .fan (0,3,9) 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .fan (1,4,5) 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (2,3,4) 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (2,4,5) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,5,8) 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 7 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   clause3_holds S hs,
   clause4_holds S hs,
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 10, 19, 12, 1],⟨areaIndex (2,3,8),true,(1729/15625)⟩⟩, .regular ⟨.polynomial 1,[21, 24, 15, 30, 20, 25, 3],⟨areaIndex (1,3,7),true,(10271/100000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 18, 14],⟨areaIndex (2,3,4),true,(18541/62500)⟩⟩, .regular ⟨.polynomial 3,[17],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 4,[1],⟨areaIndex (2,4,5),false,(43959/62500)⟩⟩, .regular ⟨.polynomial 4,[23],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[12, 4, 44, 48, 42, 31, 20],⟨areaIndex (4,5,7),true,(33073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[13, 5, 45, 49, 40, 29, 17],⟨areaIndex (5,7,8),true,(56323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[13, 32, 43, 50, 47, 36, 24],⟨areaIndex (2,7,8),true,(22739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[14, 33, 44, 51, 46, 35, 20],⟨areaIndex (3,7,9),true,(134391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[13, 3, 33, 34, 40, 7, 29],⟨areaIndex (2,3,7),true,(74267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[5, 23, 27, 10, 7, 6],⟨areaIndex (2,5,8),false,(625291/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(625291/1000000)⟩, ⟨areaIndex (2,3,7),true,(74267/500000)⟩, ⟨areaIndex (3,7,9),true,(134391/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(22739/200000)⟩, ⟨areaIndex (5,7,8),true,(56323/500000)⟩, ⟨areaIndex (4,5,7),true,(33073/250000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(43959/62500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,4),true,(18541/62500)⟩, ⟨areaIndex (1,3,7),true,(10271/100000)⟩, ⟨areaIndex (2,3,8),true,(1729/15625)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 4, 3, 27, 56, 55, 53],⟨areaIndex (0,1,7),true,(120663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[14, 21, 23, 25, 10, 32],⟨areaIndex (2,3,8),true,(113467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[15, 22, 24, 26, 10, 9],⟨areaIndex (2,5,8),false,(75423/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[15, 22, 24, 27, 13, 39, 36],⟨areaIndex (1,7,8),true,(94301/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 48, 0],⟨areaIndex (0,1,8),true,(76991/250000)⟩⟩, .regular ⟨.polynomial 6,[57, 55, 6],⟨areaIndex (0,2,3),true,(167267/500000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 49, 8],⟨areaIndex (0,3,9),true,(320391/1000000)⟩⟩, .regular ⟨.polynomial 8,[43, 42, 12],⟨areaIndex (1,4,5),true,(79573/250000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 36, 32],⟨areaIndex (2,3,4),true,(299467/1000000)⟩⟩, .regular ⟨.polynomial 10,[38, 36, 14],⟨areaIndex (2,4,5),true,(79573/250000)⟩⟩,
   .regular ⟨.polynomial 11,[37, 13, 14],⟨areaIndex (2,5,8),true,(319341/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 33, 42, 35, 24],⟨areaIndex (2,3,8),true,(22783/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(22783/200000)⟩, ⟨areaIndex (2,5,8),true,(319341/1000000)⟩, ⟨areaIndex (2,4,5),true,(79573/250000)⟩,
   ⟨areaIndex (2,3,4),true,(299467/1000000)⟩, ⟨areaIndex (1,4,5),true,(79573/250000)⟩, ⟨areaIndex (0,3,9),true,(320391/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(167267/500000)⟩, ⟨areaIndex (0,1,8),true,(76991/250000)⟩, ⟨areaIndex (1,7,8),true,(94301/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(75423/125000)⟩, ⟨areaIndex (2,3,8),true,(113467/1000000)⟩, ⟨areaIndex (0,1,7),true,(120663/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 12,[3, 58, 38, 64, 2, 62, 20],⟨areaIndex (0,4,7),true,(11567/100000)⟩⟩, .regular ⟨.polynomial 1,[4, 48, 39, 54, 44, 49, 20],⟨areaIndex (1,3,7),true,(65743/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 42, 38],⟨areaIndex (2,3,4),true,(59983/200000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (2,4,5),false,(140017/200000)⟩⟩,
   .regular ⟨.polynomial 4,[6],⟨areaIndex (2,3,4),false,(170427/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[35, 3, 67, 16, 65, 9, 43],⟨areaIndex (4,5,7),true,(71143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[35, 54, 5, 17, 12, 60, 3],⟨areaIndex (2,3,7),true,(29949/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[36, 55, 6, 18, 12, 57, 42],⟨areaIndex (3,7,9),true,(2268/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 1, 70, 72, 65, 9, 42],⟨areaIndex (5,7,8),true,(23281/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[36, 3, 56, 57, 61, 49, 10],⟨areaIndex (2,7,8),true,(116869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 46, 50, 10, 63, 8, 58],⟨areaIndex (1,7,8),true,(393/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[20, 2, 1, 50, 79, 78, 18],⟨areaIndex (0,1,7),true,(31533/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(31533/250000)⟩, ⟨areaIndex (1,7,8),true,(393/4000)⟩, ⟨areaIndex (2,7,8),true,(116869/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(23281/200000)⟩, ⟨areaIndex (3,7,9),true,(2268/15625)⟩, ⟨areaIndex (2,3,7),true,(29949/200000)⟩,
   ⟨areaIndex (4,5,7),true,(71143/500000)⟩, ⟨areaIndex (2,3,4),false,(170427/250000)⟩, ⟨areaIndex (2,4,5),false,(140017/200000)⟩,
   ⟨areaIndex (2,3,4),true,(59983/200000)⟩, ⟨areaIndex (1,3,7),true,(65743/500000)⟩, ⟨areaIndex (0,4,7),true,(11567/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[37, 44, 46, 48, 74, 11, 70],⟨areaIndex (0,7,8),true,(96609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[38, 45, 47, 49, 10, 56],⟨areaIndex (2,3,8),true,(56993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[39, 46, 48, 50, 34, 10],⟨areaIndex (2,5,8),false,(120573/200000)⟩⟩, .regular ⟨.polynomial 5,[3, 2, 4],⟨areaIndex (0,1,8),true,(320991/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[80, 78, 9],⟨areaIndex (0,2,3),true,(67149/200000)⟩⟩, .regular ⟨.polynomial 7,[79, 72, 9],⟨areaIndex (0,3,9),true,(20697/62500)⟩⟩,
   .regular ⟨.polynomial 8,[66, 65, 12],⟨areaIndex (1,4,5),true,(164143/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 59, 55],⟨areaIndex (2,3,4),true,(149993/500000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 59, 14],⟨areaIndex (2,4,5),true,(164143/500000)⟩⟩, .regular ⟨.polynomial 11,[60, 11, 12],⟨areaIndex (2,5,8),true,(163137/500000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 56, 65, 58, 47],⟨areaIndex (2,3,8),true,(56999/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 81, 61, 87, 2, 85, 43],⟨areaIndex (0,4,7),true,(58513/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(58513/500000)⟩, ⟨areaIndex (2,3,8),true,(56999/500000)⟩, ⟨areaIndex (2,5,8),true,(163137/500000)⟩,
   ⟨areaIndex (2,4,5),true,(164143/500000)⟩, ⟨areaIndex (2,3,4),true,(149993/500000)⟩, ⟨areaIndex (1,4,5),true,(164143/500000)⟩,
   ⟨areaIndex (0,3,9),true,(20697/62500)⟩, ⟨areaIndex (0,2,3),true,(67149/200000)⟩, ⟨areaIndex (0,1,8),true,(320991/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(120573/200000)⟩, ⟨areaIndex (2,3,8),true,(56993/500000)⟩, ⟨areaIndex (0,7,8),true,(96609/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[4, 71, 62, 77, 67, 72, 20],⟨areaIndex (1,3,7),true,(132167/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 65, 61],⟨areaIndex (2,3,4),true,(149999/500000)⟩⟩,
   .support 13 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [63, 21] ⟨areaIndex (2,4,7),true,(93079/1000000)⟩, .regular ⟨.polynomial 4,[1],⟨areaIndex (2,4,5),false,(350001/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7],⟨areaIndex (2,3,4),false,(335857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[59, 4, 91, 17, 89, 10, 67],⟨areaIndex (4,5,7),true,(144497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[59, 78, 6, 18, 13, 84, 4],⟨areaIndex (2,3,7),true,(75623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[60, 79, 7, 19, 13, 81, 66],⟨areaIndex (3,7,9),true,(147567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[60, 1, 94, 96, 89, 10, 66],⟨areaIndex (5,7,8),true,(58561/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[60, 3, 80, 81, 85, 73, 11],⟨areaIndex (2,7,8),true,(147/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 70, 74, 11, 87, 9, 82],⟨areaIndex (1,7,8),true,(49211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[20, 2, 1, 74, 103, 102, 19],⟨areaIndex (0,1,7),true,(12817/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12817/100000)⟩, ⟨areaIndex (1,7,8),true,(49211/500000)⟩, ⟨areaIndex (2,7,8),true,(147/1250)⟩,
   ⟨areaIndex (5,7,8),true,(58561/500000)⟩, ⟨areaIndex (3,7,9),true,(147567/1000000)⟩, ⟨areaIndex (2,3,7),true,(75623/500000)⟩,
   ⟨areaIndex (4,5,7),true,(144497/1000000)⟩, ⟨areaIndex (2,3,4),false,(335857/500000)⟩, ⟨areaIndex (2,4,5),false,(350001/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93079/1000000)⟩, ⟨areaIndex (2,3,4),true,(149999/500000)⟩, ⟨areaIndex (1,3,7),true,(132167/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[61, 68, 70, 72, 98, 12, 94],⟨areaIndex (0,7,8),true,(3873/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[62, 69, 71, 73, 11, 80],⟨areaIndex (2,3,8),true,(57/500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[63, 70, 72, 74, 58, 10],⟨areaIndex (2,5,8),false,(602851/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 2, 4],⟨areaIndex (0,1,8),true,(323417/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[104, 102, 9],⟨areaIndex (0,2,3),true,(168623/500000)⟩⟩, .regular ⟨.polynomial 7,[103, 96, 9],⟨areaIndex (0,3,9),true,(333567/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[90, 89, 12],⟨areaIndex (1,4,5),true,(330497/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 83, 79],⟨areaIndex (2,3,4),true,(3/10)⟩⟩,
   .regular ⟨.polynomial 10,[17, 83, 14],⟨areaIndex (2,4,5),true,(20661/62500)⟩⟩, .regular ⟨.polynomial 11,[84, 11, 12],⟨areaIndex (2,5,8),true,(163861/500000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 104, 84, 110, 1, 108, 66],⟨areaIndex (0,4,7),true,(117323/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 94, 85, 100, 90, 95, 19],⟨areaIndex (1,3,7),true,(16523/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(16523/125000)⟩, ⟨areaIndex (0,4,7),true,(117323/1000000)⟩, ⟨areaIndex (2,5,8),true,(163861/500000)⟩,
   ⟨areaIndex (2,4,5),true,(20661/62500)⟩, ⟨areaIndex (2,3,4),true,(3/10)⟩, ⟨areaIndex (1,4,5),true,(330497/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(333567/1000000)⟩, ⟨areaIndex (0,2,3),true,(168623/500000)⟩, ⟨areaIndex (0,1,8),true,(323417/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(602851/1000000)⟩, ⟨areaIndex (2,3,8),true,(57/500)⟩, ⟨areaIndex (0,7,8),true,(3873/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 13 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [85, 19] ⟨areaIndex (2,4,7),true,(19161/200000)⟩, .regular ⟨.polynomial 4,[5],⟨areaIndex (2,4,5),false,(7/10)⟩⟩,
   .regular ⟨.polynomial 4,[5],⟨areaIndex (2,3,4),false,(41839/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[81, 3, 113, 15, 111, 8, 89],⟨areaIndex (4,5,7),true,(145161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[81, 100, 5, 16, 11, 106, 8],⟨areaIndex (2,3,7),true,(75959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[82, 101, 6, 17, 11, 103, 88],⟨areaIndex (3,7,9),true,(148289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[82, 1, 116, 118, 111, 8, 88],⟨areaIndex (5,7,8),true,(117271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[82, 3, 102, 103, 107, 95, 9],⟨areaIndex (2,7,8),true,(117753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 92, 96, 18, 109, 8, 104],⟨areaIndex (1,7,8),true,(98443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[18, 2, 1, 96, 125, 124, 17],⟨areaIndex (0,1,7),true,(25709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[83, 90, 92, 94, 120, 11, 116],⟨areaIndex (0,7,8),true,(12109/125000)⟩⟩, .regular ⟨.polynomial 5,[1, 0, 2],⟨areaIndex (0,1,8),true,(16193/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(16193/50000)⟩, ⟨areaIndex (0,7,8),true,(12109/125000)⟩, ⟨areaIndex (0,1,7),true,(25709/200000)⟩,
   ⟨areaIndex (1,7,8),true,(98443/1000000)⟩, ⟨areaIndex (2,7,8),true,(117753/1000000)⟩, ⟨areaIndex (5,7,8),true,(117271/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(148289/1000000)⟩, ⟨areaIndex (2,3,7),true,(75959/500000)⟩, ⟨areaIndex (4,5,7),true,(145161/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(41839/62500)⟩, ⟨areaIndex (2,4,5),false,(7/10)⟩, ⟨areaIndex (2,4,7),true,(19161/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[124, 122, 7],⟨areaIndex (0,2,3),true,(168959/500000)⟩⟩, .regular ⟨.polynomial 7,[123, 116, 7],⟨areaIndex (0,3,9),true,(334289/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[110, 109, 10],⟨areaIndex (1,4,5),true,(331161/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 102, 11],⟨areaIndex (2,4,5),true,(166983/500000)⟩⟩,
   .regular ⟨.polynomial 11,[103, 8, 9],⟨areaIndex (2,5,8),true,(41003/125000)⟩⟩, .regular ⟨.polynomial 12,[21, 123, 103, 129, 1, 127, 85],⟨areaIndex (0,4,7),true,(117761/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[22, 113, 104, 119, 109, 114, 16],⟨areaIndex (1,3,7),true,(26437/200000)⟩⟩, .support 13 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [104, 16] ⟨areaIndex (2,4,7),true,(96429/1000000)⟩,
   .regular ⟨.polynomial 4,[4],⟨areaIndex (2,3,4),false,(333017/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[99, 2, 131, 11, 129, 6, 107],⟨areaIndex (4,5,7),true,(14531/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[99, 118, 4, 12, 9, 124, 26],⟨areaIndex (2,3,7),true,(76043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[100, 119, 5, 13, 9, 121, 106],⟨areaIndex (3,7,9),true,(148453/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(148453/1000000)⟩, ⟨areaIndex (2,3,7),true,(76043/500000)⟩, ⟨areaIndex (4,5,7),true,(14531/100000)⟩,
   ⟨areaIndex (2,3,4),false,(333017/500000)⟩, ⟨areaIndex (2,4,7),true,(96429/1000000)⟩, ⟨areaIndex (1,3,7),true,(26437/200000)⟩,
   ⟨areaIndex (0,4,7),true,(117761/1000000)⟩, ⟨areaIndex (2,5,8),true,(41003/125000)⟩, ⟨areaIndex (2,4,5),true,(166983/500000)⟩,
   ⟨areaIndex (1,4,5),true,(331161/1000000)⟩, ⟨areaIndex (0,3,9),true,(334289/1000000)⟩, ⟨areaIndex (0,2,3),true,(168959/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[100, 1, 134, 136, 129, 7, 106],⟨areaIndex (5,7,8),true,(117303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[100, 3, 120, 121, 125, 113, 8],⟨areaIndex (2,7,8),true,(23557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 110, 114, 36, 127, 7, 122],⟨areaIndex (1,7,8),true,(98471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[36, 2, 1, 114, 143, 142, 15],⟨areaIndex (0,1,7),true,(64307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[101, 108, 110, 112, 138, 10, 134],⟨areaIndex (0,7,8),true,(48471/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 0, 2],⟨areaIndex (0,1,8),true,(324027/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[142, 140, 7],⟨areaIndex (0,2,3),true,(169043/500000)⟩⟩, .regular ⟨.polynomial 7,[141, 134, 7],⟨areaIndex (0,3,9),true,(334453/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[128, 127, 10],⟨areaIndex (1,4,5),true,(33131/100000)⟩⟩, .regular ⟨.polynomial 10,[13, 120, 11],⟨areaIndex (2,4,5),true,(334739/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[121, 8, 9],⟨areaIndex (2,5,8),true,(41011/125000)⟩⟩, .regular ⟨.polynomial 12,[39, 141, 121, 147, 1, 145, 103],⟨areaIndex (0,4,7),true,(5893/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(5893/50000)⟩, ⟨areaIndex (2,5,8),true,(41011/125000)⟩, ⟨areaIndex (2,4,5),true,(334739/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(33131/100000)⟩, ⟨areaIndex (0,3,9),true,(334453/1000000)⟩, ⟨areaIndex (0,2,3),true,(169043/500000)⟩,
   ⟨areaIndex (0,1,8),true,(324027/1000000)⟩, ⟨areaIndex (0,7,8),true,(48471/500000)⟩, ⟨areaIndex (0,1,7),true,(64307/500000)⟩,
   ⟨areaIndex (1,7,8),true,(98471/1000000)⟩, ⟨areaIndex (2,7,8),true,(23557/200000)⟩, ⟨areaIndex (5,7,8),true,(117303/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 13 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [121, 15] ⟨areaIndex (2,4,7),true,(48677/500000)⟩, .regular ⟨.polynomial 4,[3],⟨areaIndex (2,3,4),false,(665261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[116, 19, 148, 10, 146, 5, 124],⟨areaIndex (4,5,7),true,(7267/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[116, 135, 3, 11, 8, 141, 43],⟨areaIndex (2,3,7),true,(76061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[117, 136, 4, 12, 8, 138, 123],⟨areaIndex (3,7,9),true,(74243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[117, 1, 151, 153, 146, 6, 123],⟨areaIndex (5,7,8),true,(117309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[117, 3, 137, 138, 142, 130, 7],⟨areaIndex (2,7,8),true,(117791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 127, 131, 53, 144, 24, 139],⟨areaIndex (1,7,8),true,(98477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[53, 2, 1, 131, 160, 159, 14],⟨areaIndex (0,1,7),true,(128639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[118, 125, 127, 129, 155, 9, 151],⟨areaIndex (0,7,8),true,(48479/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 0, 2],⟨areaIndex (0,1,8),true,(162037/500000)⟩⟩, .regular ⟨.polynomial 6,[159, 157, 7],⟨areaIndex (0,2,3),true,(169061/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(169061/500000)⟩, ⟨areaIndex (0,1,8),true,(162037/500000)⟩, ⟨areaIndex (0,7,8),true,(48479/500000)⟩,
   ⟨areaIndex (0,1,7),true,(128639/1000000)⟩, ⟨areaIndex (1,7,8),true,(98477/1000000)⟩, ⟨areaIndex (2,7,8),true,(117791/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(117309/1000000)⟩, ⟨areaIndex (3,7,9),true,(74243/500000)⟩, ⟨areaIndex (2,3,7),true,(76061/500000)⟩,
   ⟨areaIndex (4,5,7),true,(7267/50000)⟩, ⟨areaIndex (2,3,4),false,(665261/1000000)⟩, ⟨areaIndex (2,4,7),true,(48677/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 7,[158, 151, 7],⟨areaIndex (0,3,9),true,(167243/500000)⟩⟩, .regular ⟨.polynomial 8,[145, 144, 10],⟨areaIndex (1,4,5),true,(16567/50000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 137, 11],⟨areaIndex (2,4,5),true,(167847/500000)⟩⟩, .regular ⟨.polynomial 11,[138, 8, 9],⟨areaIndex (2,5,8),true,(3281/10000)⟩⟩,
   .regular ⟨.polynomial 12,[56, 158, 138, 164, 1, 162, 120],⟨areaIndex (0,4,7),true,(3687/31250)⟩⟩, .support 13 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [138, 15] ⟨areaIndex (2,4,7),true,(19513/200000)⟩,
   .regular ⟨.polynomial 4,[3],⟨areaIndex (2,3,4),false,(332153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[133, 36, 165, 10, 163, 5, 141],⟨areaIndex (4,5,7),true,(145349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[133, 152, 3, 11, 8, 158, 60],⟨areaIndex (2,3,7),true,(38033/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[134, 153, 4, 12, 8, 155, 140],⟨areaIndex (3,7,9),true,(29699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[134, 1, 168, 170, 163, 6, 140],⟨areaIndex (5,7,8),true,(11731/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[134, 3, 154, 155, 159, 147, 7],⟨areaIndex (2,7,8),true,(117793/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(117793/1000000)⟩, ⟨areaIndex (5,7,8),true,(11731/100000)⟩, ⟨areaIndex (3,7,9),true,(29699/200000)⟩,
   ⟨areaIndex (2,3,7),true,(38033/250000)⟩, ⟨areaIndex (4,5,7),true,(145349/1000000)⟩, ⟨areaIndex (2,3,4),false,(332153/500000)⟩,
   ⟨areaIndex (2,4,7),true,(19513/200000)⟩, ⟨areaIndex (0,4,7),true,(3687/31250)⟩, ⟨areaIndex (2,5,8),true,(3281/10000)⟩,
   ⟨areaIndex (2,4,5),true,(167847/500000)⟩, ⟨areaIndex (1,4,5),true,(16567/50000)⟩, ⟨areaIndex (0,3,9),true,(167243/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 144, 148, 70, 161, 41, 156],⟨areaIndex (1,7,8),true,(19697/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[70, 2, 1, 148, 177, 176, 14],⟨areaIndex (0,1,7),true,(128647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[135, 142, 144, 146, 172, 9, 168],⟨areaIndex (0,7,8),true,(48489/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 0, 2],⟨areaIndex (0,1,8),true,(32411/100000)⟩⟩,
   .regular ⟨.polynomial 6,[176, 174, 7],⟨areaIndex (0,2,3),true,(84533/250000)⟩⟩, .regular ⟨.polynomial 7,[175, 168, 7],⟨areaIndex (0,3,9),true,(66899/200000)⟩⟩,
   .regular ⟨.polynomial 8,[162, 161, 10],⟨areaIndex (1,4,5),true,(331349/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 154, 11],⟨areaIndex (2,4,5),true,(167957/500000)⟩⟩,
   .regular ⟨.polynomial 11,[155, 8, 9],⟨areaIndex (2,5,8),true,(328103/1000000)⟩⟩, .regular ⟨.polynomial 12,[73, 175, 155, 181, 1, 179, 137],⟨areaIndex (0,4,7),true,(29503/250000)⟩⟩,
   .support 13 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [155, 15] ⟨areaIndex (2,4,7),true,(3913/40000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[149, 52, 181, 9, 179, 4, 157],⟨areaIndex (4,5,7),true,(18169/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(18169/125000)⟩, ⟨areaIndex (2,4,7),true,(3913/40000)⟩, ⟨areaIndex (0,4,7),true,(29503/250000)⟩,
   ⟨areaIndex (2,5,8),true,(328103/1000000)⟩, ⟨areaIndex (2,4,5),true,(167957/500000)⟩, ⟨areaIndex (1,4,5),true,(331349/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(66899/200000)⟩, ⟨areaIndex (0,2,3),true,(84533/250000)⟩, ⟨areaIndex (0,1,8),true,(32411/100000)⟩,
   ⟨areaIndex (0,7,8),true,(48489/500000)⟩, ⟨areaIndex (0,1,7),true,(128647/1000000)⟩, ⟨areaIndex (1,7,8),true,(19697/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[149, 168, 2, 10, 7, 174, 76],⟨areaIndex (2,3,7),true,(30427/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[150, 169, 3, 11, 7, 171, 156],⟨areaIndex (3,7,9),true,(74249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[150, 1, 184, 186, 179, 5, 156],⟨areaIndex (5,7,8),true,(117311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[84, 0, 15, 162, 191, 190, 11],⟨areaIndex (0,1,7),true,(32163/250000)⟩⟩,
   .regular ⟨.polynomial 7,[186, 179, 2],⟨areaIndex (0,3,9),true,(167249/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 164, 5],⟨areaIndex (2,4,5),true,(336177/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[82, 184, 164, 190, 0, 188, 146],⟨areaIndex (0,4,7),true,(59023/500000)⟩⟩, .regular ⟨.polynomial 4,[1],⟨areaIndex (2,3,4),false,(663823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[157, 176, 1, 4, 3, 178, 163],⟨areaIndex (3,7,9),true,(297/2000)⟩⟩, .regular ⟨.polynomial 7,[191, 184, 0],⟨areaIndex (0,3,9),true,(669/2000)⟩⟩,
   .support 13 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [167, 2] ⟨areaIndex (2,4,7),true,(97957/1000000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(97957/1000000)⟩, ⟨areaIndex (0,3,9),true,(669/2000)⟩, ⟨areaIndex (3,7,9),true,(297/2000)⟩,
   ⟨areaIndex (2,3,4),false,(663823/1000000)⟩, ⟨areaIndex (0,4,7),true,(59023/500000)⟩, ⟨areaIndex (2,4,5),true,(336177/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(167249/500000)⟩, ⟨areaIndex (0,1,7),true,(32163/250000)⟩, ⟨areaIndex (5,7,8),true,(117311/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(74249/500000)⟩, ⟨areaIndex (2,3,7),true,(30427/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(669/2000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(97957/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmpmStage0
