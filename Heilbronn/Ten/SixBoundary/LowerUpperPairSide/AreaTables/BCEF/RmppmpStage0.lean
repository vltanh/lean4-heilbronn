module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 5 2 3 4 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 7 1 3 4 5

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 7 1 3 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 1 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,3,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (2,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (3,4,7) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 7 2 3 4 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 18],⟨areaIndex (4,7,8),false,(294491/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 13],⟨areaIndex (3,7,8),false,(66471/250000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 22, 11],⟨areaIndex (1,4,8),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 3,[31, 12, 23, 20, 6],⟨areaIndex (2,3,8),true,(56543/250000)⟩⟩,
   .regular ⟨.polynomial 4,[18, 11, 16, 14, 3],⟨areaIndex (2,3,7),true,(117477/1000000)⟩⟩, .regular ⟨.polynomial 5,[14, 37, 18, 36, 1, 34, 6],⟨areaIndex (0,5,8),true,(124199/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 32, 25, 1, 28, 20, 9],⟨areaIndex (2,5,7),true,(23929/250000)⟩⟩, .regular ⟨.polynomial 7,[30, 19, 16, 33, 27, 21, 4],⟨areaIndex (2,3,7),true,(37959/200000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 16, 21, 30, 33, 19, 8],⟨areaIndex (1,4,8),true,(7417/31250)⟩⟩, .regular ⟨.polynomial 9,[39, 3, 17],⟨areaIndex (0,3,5),true,(310199/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 1, 19],⟨areaIndex (1,3,8),false,(563997/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 7, 20],⟨areaIndex (2,4,8),false,(273281/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(273281/500000)⟩, ⟨areaIndex (1,3,8),false,(563997/1000000)⟩, ⟨areaIndex (0,3,5),true,(310199/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(7417/31250)⟩, ⟨areaIndex (2,3,7),true,(37959/200000)⟩, ⟨areaIndex (2,5,7),true,(23929/250000)⟩,
   ⟨areaIndex (0,5,8),true,(124199/1000000)⟩, ⟨areaIndex (2,3,7),true,(117477/1000000)⟩, ⟨areaIndex (2,3,8),true,(56543/250000)⟩,
   ⟨areaIndex (1,4,8),false,(522341/1000000)⟩, ⟨areaIndex (3,7,8),false,(66471/250000)⟩, ⟨areaIndex (4,7,8),false,(294491/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 24, 17],⟨areaIndex (2,5,8),true,(70429/250000)⟩⟩, .support 13 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [38, 1] ⟨areaIndex (1,2,4),true,(129937/1000000)⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [39, 3] ⟨areaIndex (1,2,3),true,(62591/500000)⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(62591/500000)⟩⟩,
   .regular ⟨.polynomial 16,[27],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 16,[33],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[21, 27, 9, 38, 3, 35],⟨areaIndex (2,3,8),true,(114759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[22, 28, 10, 39, 5, 20],⟨areaIndex (2,4,8),false,(492121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[21, 29, 33, 1, 52, 10, 49],⟨areaIndex (0,5,8),true,(40749/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[22, 30, 34, 2, 6, 24],⟨areaIndex (1,3,8),false,(248301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[5, 30, 9, 3, 39, 33],⟨areaIndex (3,4,8),true,(94693/1000000)⟩⟩, .regular ⟨.polynomial 17,[53, 2, 31],⟨areaIndex (0,3,5),true,(87249/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(87249/250000)⟩, ⟨areaIndex (3,4,8),true,(94693/1000000)⟩, ⟨areaIndex (1,3,8),false,(248301/500000)⟩,
   ⟨areaIndex (0,5,8),true,(40749/250000)⟩, ⟨areaIndex (2,4,8),false,(492121/1000000)⟩, ⟨areaIndex (2,3,8),true,(114759/500000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(62591/500000)⟩,
   ⟨areaIndex (1,2,3),true,(62591/500000)⟩, ⟨areaIndex (1,2,4),true,(129937/1000000)⟩, ⟨areaIndex (2,5,8),true,(70429/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 2,[27, 44, 1],⟨areaIndex (1,4,8),false,(65081/125000)⟩⟩, .regular ⟨.polynomial 3,[10, 2, 45, 42, 28],⟨areaIndex (2,3,8),true,(45951/200000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 34, 0, 37, 9],⟨areaIndex (3,4,8),true,(94717/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 43, 3, 11, 29],⟨areaIndex (0,2,5),true,(13663/125000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 40, 46, 20, 26],⟨areaIndex (1,2,7),true,(19783/200000)⟩⟩, .regular ⟨.polynomial 6,[40, 0, 48, 21, 51, 43, 32],⟨areaIndex (2,5,7),true,(839/8000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 42, 3, 1, 50, 44, 5],⟨areaIndex (2,3,7),true,(38359/200000)⟩⟩, .regular ⟨.polynomial 8,[17, 39, 44, 53, 56, 42, 14],⟨areaIndex (1,4,8),true,(25541/100000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 50, 44],⟨areaIndex (1,2,8),true,(56983/200000)⟩⟩, .regular ⟨.polynomial 12,[3, 45, 38],⟨areaIndex (2,5,8),true,(2327/8000)⟩⟩,
   .support 13 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 14] ⟨areaIndex (1,2,4),true,(73927/500000)⟩, .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 13] ⟨areaIndex (1,2,3),true,(73303/500000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(73303/500000)⟩, ⟨areaIndex (1,2,4),true,(73927/500000)⟩, ⟨areaIndex (2,5,8),true,(2327/8000)⟩,
   ⟨areaIndex (1,2,8),true,(56983/200000)⟩, ⟨areaIndex (1,4,8),true,(25541/100000)⟩, ⟨areaIndex (2,3,7),true,(38359/200000)⟩,
   ⟨areaIndex (2,5,7),true,(839/8000)⟩, ⟨areaIndex (1,2,7),true,(19783/200000)⟩, ⟨areaIndex (0,2,5),true,(13663/125000)⟩,
   ⟨areaIndex (3,4,8),true,(94717/1000000)⟩, ⟨areaIndex (2,3,8),true,(45951/200000)⟩, ⟨areaIndex (1,4,8),false,(65081/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(73303/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[40, 10, 5, 57, 1, 54],⟨areaIndex (2,3,8),true,(232027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[41, 11, 6, 58, 3, 39],⟨areaIndex (2,4,8),false,(61039/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[40, 12, 52, 1, 11, 15, 68],⟨areaIndex (0,5,8),true,(177283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[41, 13, 53, 2, 4, 43],⟨areaIndex (1,3,8),false,(123059/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[24, 49, 7, 3, 58, 52],⟨areaIndex (3,4,8),true,(1899/20000)⟩⟩,
   .regular ⟨.polynomial 17,[72, 2, 50],⟨areaIndex (0,3,5),true,(363283/1000000)⟩⟩, .regular ⟨.polynomial 2,[46, 63, 1],⟨areaIndex (1,4,8),false,(520391/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 2, 64, 61, 47],⟨areaIndex (2,3,8),true,(116033/500000)⟩⟩, .regular ⟨.polynomial 18,[62, 53, 0, 56, 28],⟨areaIndex (3,4,8),true,(47477/500000)⟩⟩,
   .regular ⟨.polynomial 19,[79, 62, 3, 9, 48],⟨areaIndex (0,2,5),true,(11897/100000)⟩⟩, .regular ⟨.polynomial 20,[68, 59, 65, 16, 45],⟨areaIndex (1,2,7),true,(49807/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(49807/500000)⟩, ⟨areaIndex (0,2,5),true,(11897/100000)⟩, ⟨areaIndex (3,4,8),true,(47477/500000)⟩,
   ⟨areaIndex (2,3,8),true,(116033/500000)⟩, ⟨areaIndex (1,4,8),false,(520391/1000000)⟩, ⟨areaIndex (0,3,5),true,(363283/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1899/20000)⟩, ⟨areaIndex (1,3,8),false,(123059/250000)⟩, ⟨areaIndex (0,5,8),true,(177283/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(61039/125000)⟩, ⟨areaIndex (2,3,8),true,(232027/1000000)⟩, ⟨areaIndex (1,2,5),true,(73303/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 6,[59, 0, 67, 17, 70, 62, 51],⟨areaIndex (2,5,7),true,(3287/31250)⟩⟩, .regular ⟨.polynomial 7,[72, 61, 3, 1, 69, 63, 5],⟨areaIndex (2,3,7),true,(96031/500000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 58, 63, 72, 17, 61, 33],⟨areaIndex (1,4,8),true,(257853/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 69, 63],⟨areaIndex (1,2,8),true,(142807/500000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 64, 57],⟨areaIndex (2,5,8),true,(18199/62500)⟩⟩, .support 13 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 14] ⟨areaIndex (1,2,4),true,(933/6250)⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 13] ⟨areaIndex (1,2,3),true,(29637/200000)⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(29637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[59, 10, 5, 76, 1, 73],⟨areaIndex (2,3,8),true,(116117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[60, 11, 6, 77, 3, 58],⟨areaIndex (2,4,8),false,(121973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[59, 12, 71, 1, 11, 15, 87],⟨areaIndex (0,5,8),true,(22869/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[60, 13, 72, 2, 4, 62],⟨areaIndex (1,3,8),false,(245889/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(245889/500000)⟩, ⟨areaIndex (0,5,8),true,(22869/125000)⟩, ⟨areaIndex (2,4,8),false,(121973/250000)⟩,
   ⟨areaIndex (2,3,8),true,(116117/500000)⟩, ⟨areaIndex (1,2,5),true,(29637/200000)⟩, ⟨areaIndex (1,2,3),true,(29637/200000)⟩,
   ⟨areaIndex (1,2,4),true,(933/6250)⟩, ⟨areaIndex (2,5,8),true,(18199/62500)⟩, ⟨areaIndex (1,2,8),true,(142807/500000)⟩,
   ⟨areaIndex (1,4,8),true,(257853/1000000)⟩, ⟨areaIndex (2,3,7),true,(96031/500000)⟩, ⟨areaIndex (2,5,7),true,(3287/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[43, 68, 7, 3, 77, 71],⟨areaIndex (3,4,8),true,(23743/250000)⟩⟩, .regular ⟨.polynomial 17,[91, 2, 69],⟨areaIndex (0,3,5),true,(46119/125000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 82, 1],⟨areaIndex (1,4,8),false,(520369/1000000)⟩⟩, .regular ⟨.polynomial 19,[96, 79, 1, 7, 65],⟨areaIndex (0,2,5),true,(60199/500000)⟩⟩,
   .regular ⟨.polynomial 20,[85, 76, 82, 14, 62],⟨areaIndex (1,2,7),true,(24927/250000)⟩⟩, .regular ⟨.polynomial 6,[76, 0, 84, 15, 87, 79, 68],⟨areaIndex (2,5,7),true,(4209/40000)⟩⟩,
   .regular ⟨.polynomial 7,[89, 78, 5, 1, 86, 80, 3],⟨areaIndex (2,3,7),true,(192091/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 75, 80, 89, 15, 78, 50],⟨areaIndex (1,4,8),true,(258071/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 86, 80],⟨areaIndex (1,2,8),true,(71427/250000)⟩⟩, .regular ⟨.polynomial 12,[3, 81, 74],⟨areaIndex (2,5,8),true,(11649/40000)⟩⟩,
   .support 13 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 12] ⟨areaIndex (1,2,4),true,(149447/1000000)⟩, .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 11] ⟨areaIndex (1,2,3),true,(74181/500000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(74181/500000)⟩, ⟨areaIndex (1,2,4),true,(149447/1000000)⟩, ⟨areaIndex (2,5,8),true,(11649/40000)⟩,
   ⟨areaIndex (1,2,8),true,(71427/250000)⟩, ⟨areaIndex (1,4,8),true,(258071/1000000)⟩, ⟨areaIndex (2,3,7),true,(192091/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(4209/40000)⟩, ⟨areaIndex (1,2,7),true,(24927/250000)⟩, ⟨areaIndex (0,2,5),true,(60199/500000)⟩,
   ⟨areaIndex (1,4,8),false,(520369/1000000)⟩, ⟨areaIndex (0,3,5),true,(46119/125000)⟩, ⟨areaIndex (3,4,8),true,(23743/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(74181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[76, 12, 5, 93, 1, 90],⟨areaIndex (2,3,8),true,(3629/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[77, 13, 6, 94, 3, 75],⟨areaIndex (2,4,8),false,(243927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[76, 14, 88, 1, 11, 13, 104],⟨areaIndex (0,5,8),true,(23117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[77, 15, 89, 2, 4, 79],⟨areaIndex (1,3,8),false,(61467/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[60, 85, 7, 3, 94, 88],⟨areaIndex (3,4,8),true,(47487/500000)⟩⟩,
   .regular ⟨.polynomial 17,[108, 2, 86],⟨areaIndex (0,3,5),true,(46367/125000)⟩⟩, .regular ⟨.polynomial 2,[82, 99, 1],⟨areaIndex (1,4,8),false,(520367/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[81, 93, 2],⟨areaIndex (2,3,8),false,(6147/12500)⟩⟩, .regular ⟨.polynomial 23,[3, 88, 87],⟨areaIndex (3,4,7),true,(140487/500000)⟩⟩,
   .regular ⟨.polynomial 19,[115, 98, 3, 9, 84],⟨areaIndex (0,2,5),true,(120761/1000000)⟩⟩, .regular ⟨.polynomial 20,[104, 95, 101, 16, 81],⟨areaIndex (1,2,7),true,(49859/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(49859/500000)⟩, ⟨areaIndex (0,2,5),true,(120761/1000000)⟩, ⟨areaIndex (3,4,7),true,(140487/500000)⟩,
   ⟨areaIndex (2,3,8),false,(6147/12500)⟩, ⟨areaIndex (1,4,8),false,(520367/1000000)⟩, ⟨areaIndex (0,3,5),true,(46367/125000)⟩,
   ⟨areaIndex (3,4,8),true,(47487/500000)⟩, ⟨areaIndex (1,3,8),false,(61467/125000)⟩, ⟨areaIndex (0,5,8),true,(23117/125000)⟩,
   ⟨areaIndex (2,4,8),false,(243927/500000)⟩, ⟨areaIndex (2,3,8),true,(3629/15625)⟩, ⟨areaIndex (1,2,5),true,(74181/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[101, 102, 6, 0, 97, 105, 3],⟨areaIndex (1,4,7),true,(203269/1000000)⟩⟩, .regular ⟨.polynomial 7,[108, 97, 7, 1, 105, 99, 5],⟨areaIndex (2,3,7),true,(96047/500000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 94, 99, 108, 17, 97, 69],⟨areaIndex (1,4,8),true,(129049/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 105, 99],⟨areaIndex (1,2,8),true,(142859/500000)⟩⟩,
   .regular ⟨.polynomial 25,[91, 109, 6],⟨areaIndex (1,4,7),false,(520367/1000000)⟩⟩, .support 13 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [1, 14] ⟨areaIndex (1,2,4),true,(149463/1000000)⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 13] ⟨areaIndex (1,2,3),true,(74189/500000)⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(74189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[95, 14, 5, 112, 1, 109],⟨areaIndex (2,3,8),true,(116129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[94, 15, 106, 0, 10, 14, 122],⟨areaIndex (0,5,8),true,(37123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[95, 16, 107, 1, 3, 97],⟨areaIndex (1,3,8),false,(122933/250000)⟩⟩, .regular ⟨.polynomial 17,[125, 1, 103],⟨areaIndex (0,3,5),true,(74323/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(74323/200000)⟩, ⟨areaIndex (1,3,8),false,(122933/250000)⟩, ⟨areaIndex (0,5,8),true,(37123/200000)⟩,
   ⟨areaIndex (2,3,8),true,(116129/500000)⟩, ⟨areaIndex (1,2,5),true,(74189/500000)⟩, ⟨areaIndex (1,2,3),true,(74189/500000)⟩,
   ⟨areaIndex (1,2,4),true,(149463/1000000)⟩, ⟨areaIndex (1,4,7),false,(520367/1000000)⟩, ⟨areaIndex (1,2,8),true,(142859/500000)⟩,
   ⟨areaIndex (1,4,8),true,(129049/500000)⟩, ⟨areaIndex (2,3,7),true,(96047/500000)⟩, ⟨areaIndex (1,4,7),true,(203269/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[129, 112, 0, 4, 98],⟨areaIndex (0,2,5),true,(120869/1000000)⟩⟩, .regular ⟨.polynomial 20,[118, 109, 115, 11, 95],⟨areaIndex (1,2,7),true,(99719/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 106, 111, 120, 10, 109, 81],⟨areaIndex (1,4,8),true,(258101/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 117, 111],⟨areaIndex (1,2,8),true,(285719/1000000)⟩⟩,
   .support 14 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 5] ⟨areaIndex (1,2,3),true,(7419/50000)⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (1,2,5),true,(7419/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[103, 24, 115, 9, 5, 6, 131],⟨areaIndex (0,5,8),true,(92923/500000)⟩⟩, .regular ⟨.polynomial 17,[133, 0, 111],⟨areaIndex (0,3,5),true,(185923/500000)⟩⟩,
   .regular ⟨.polynomial 19,[137, 120, 0, 2, 106],⟨areaIndex (0,2,5),true,(15113/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[106, 27, 118, 12, 0, 1, 134],⟨areaIndex (0,5,8),true,(46481/250000)⟩⟩,
   .regular ⟨.polynomial 17,[136, 0, 114],⟨areaIndex (0,3,5),true,(92981/250000)⟩⟩, .regular ⟨.polynomial 19,[140, 123, 0, 5, 109],⟨areaIndex (0,2,5),true,(30229/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(30229/250000)⟩, ⟨areaIndex (0,3,5),true,(92981/250000)⟩, ⟨areaIndex (0,5,8),true,(46481/250000)⟩,
   ⟨areaIndex (0,2,5),true,(15113/125000)⟩, ⟨areaIndex (0,3,5),true,(185923/500000)⟩, ⟨areaIndex (0,5,8),true,(92923/500000)⟩,
   ⟨areaIndex (1,2,5),true,(7419/50000)⟩, ⟨areaIndex (1,2,3),true,(7419/50000)⟩, ⟨areaIndex (1,2,8),true,(285719/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(258101/1000000)⟩, ⟨areaIndex (1,2,7),true,(99719/1000000)⟩, ⟨areaIndex (0,2,5),true,(120869/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[109, 30, 121, 15, 0, 1, 137],⟨areaIndex (0,5,8),true,(185951/1000000)⟩⟩, .regular ⟨.polynomial 17,[139, 0, 117],⟨areaIndex (0,3,5),true,(371951/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[143, 126, 0, 8, 112],⟨areaIndex (0,2,5),true,(3023/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[112, 33, 124, 18, 0, 1, 140],⟨areaIndex (0,5,8),true,(4649/25000)⟩⟩,
   .regular ⟨.polynomial 17,[142, 0, 120],⟨areaIndex (0,3,5),true,(9299/25000)⟩⟩, .regular ⟨.polynomial 19,[146, 129, 0, 11, 115],⟨areaIndex (0,2,5),true,(120921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[115, 36, 127, 21, 0, 1, 143],⟨areaIndex (0,5,8),true,(185963/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(185963/1000000)⟩, ⟨areaIndex (0,2,5),true,(120921/1000000)⟩, ⟨areaIndex (0,3,5),true,(9299/25000)⟩,
   ⟨areaIndex (0,5,8),true,(4649/25000)⟩, ⟨areaIndex (0,2,5),true,(3023/25000)⟩, ⟨areaIndex (0,3,5),true,(371951/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(185951/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(9299/25000)⟩, ⟨areaIndex (0,5,8),true,(185963/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,7),true,(99719/1000000)⟩, ⟨areaIndex (1,2,8),true,(285719/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(203269/1000000)⟩, ⟨areaIndex (1,4,7),false,(520367/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(258101/1000000)⟩, ⟨areaIndex (1,4,8),false,(520367/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(96047/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,8),true,(47487/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpStage0
