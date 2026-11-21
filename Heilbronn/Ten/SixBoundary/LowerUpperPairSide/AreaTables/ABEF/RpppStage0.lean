module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(28746513/125000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (28746513/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,1,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 2 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,3,4)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,4,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,7,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨0,2,3,4,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 5 0 4 7 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 8 0 2 3 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 2 3 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,4,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .fan (0,4,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,3,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 32, 27],⟨areaIndex (2,4,7),false,(695867/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 31, 28],⟨areaIndex (3,4,7),false,(6629/10000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 28, 16],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 3,[34, 27, 33, 29, 0],⟨areaIndex (0,4,7),true,(11041/100000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 21, 38, 27, 7],⟨areaIndex (0,2,9),true,(94293/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 21, 38, 24, 6],⟨areaIndex (0,2,7),true,(10261/100000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 19, 37, 23, 10],⟨areaIndex (2,3,4),true,(73327/500000)⟩⟩, .regular ⟨.polynomial 7,[35, 26, 3, 27, 14],⟨areaIndex (4,5,7),true,(116311/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 19, 4, 22, 6],⟨areaIndex (0,4,8),true,(28213/250000)⟩⟩, .regular ⟨.polynomial 9,[29, 20, 27, 1, 8],⟨areaIndex (4,5,8),true,(21659/200000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 23, 35, 31, 15],⟨areaIndex (2,4,9),true,(9313/100000)⟩⟩, .regular ⟨.polynomial 11,[18, 2, 29],⟨areaIndex (0,2,8),false,(135203/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(135203/200000)⟩, ⟨areaIndex (2,4,9),true,(9313/100000)⟩, ⟨areaIndex (4,5,8),true,(21659/200000)⟩,
   ⟨areaIndex (0,4,8),true,(28213/250000)⟩, ⟨areaIndex (4,5,7),true,(116311/1000000)⟩, ⟨areaIndex (2,3,4),true,(73327/500000)⟩,
   ⟨areaIndex (0,2,7),true,(10261/100000)⟩, ⟨areaIndex (0,2,9),true,(94293/1000000)⟩, ⟨areaIndex (0,4,7),true,(11041/100000)⟩,
   ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (3,4,7),false,(6629/10000)⟩, ⟨areaIndex (2,4,7),false,(695867/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 36, 27],⟨areaIndex (0,2,8),true,(28861/100000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (2,4,5),false,(426673/500000)⟩⟩,
   .regular ⟨.polynomial 13,[34],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[22, 33, 6, 2, 50, 21],⟨areaIndex (0,3,8),false,(124263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,3, true⟩,[4, 31, 40, 10, 51, 0],⟨areaIndex (0,3,7),false,(52341/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[5, 32, 41, 11, 45, 37, 7],⟨areaIndex (4,5,7),true,(178001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[2, 30, 42, 48, 49, 9],⟨areaIndex (0,4,7),true,(120771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[5, 1, 35, 38, 5],⟨areaIndex (2,4,7),false,(116469/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[6, 2, 36, 39, 6],⟨areaIndex (2,5,7),false,(79269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 3, 37, 40, 6, 21],⟨areaIndex (3,4,7),false,(92481/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,2,5, false⟩,[2, 33, 37, 40, 8, 1],⟨areaIndex (2,5,8),false,(128817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 32, 38, 39, 61, 60, 59],⟨areaIndex (0,1,7),true,(7491/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(7491/62500)⟩, ⟨areaIndex (2,5,8),false,(128817/200000)⟩, ⟨areaIndex (3,4,7),false,(92481/200000)⟩,
   ⟨areaIndex (2,5,7),false,(79269/200000)⟩, ⟨areaIndex (2,4,7),false,(116469/200000)⟩, ⟨areaIndex (0,4,7),true,(120771/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(178001/1000000)⟩, ⟨areaIndex (0,3,7),false,(52341/125000)⟩, ⟨areaIndex (0,3,8),false,(124263/200000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(426673/500000)⟩, ⟨areaIndex (0,2,8),true,(28861/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,3, true⟩,[2, 35, 36, 38, 30, 7],⟨areaIndex (0,3,8),false,(11833/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[3, 36, 37, 39, 56, 6],⟨areaIndex (0,4,8),true,(40967/250000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 50, 48],⟨areaIndex (0,1,8),true,(4779/15625)⟩⟩, .regular ⟨.polynomial 15,[62, 8, 61, 57, 33],⟨areaIndex (0,2,7),true,(108747/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[59, 52, 58, 2, 3],⟨areaIndex (0,4,7),true,(67423/500000)⟩⟩, .regular ⟨.polynomial 4,[67, 18, 63, 52, 32],⟨areaIndex (0,2,9),true,(23577/250000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 43, 61, 51, 15],⟨areaIndex (0,3,9),true,(56163/200000)⟩⟩, .regular ⟨.polynomial 17,[38, 9, 2, 24, 62],⟨areaIndex (2,4,7),false,(139771/250000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 50, 6, 25, 39],⟨areaIndex (3,4,8),true,(100439/1000000)⟩⟩, .regular ⟨.polynomial 6,[67, 46, 64, 22, 37],⟨areaIndex (2,3,4),true,(146757/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 19, 65, 23, 68],⟨areaIndex (3,4,9),false,(58993/200000)⟩⟩, .regular ⟨.polynomial 8,[66, 46, 6, 2, 13],⟨areaIndex (0,4,8),true,(42217/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(42217/250000)⟩, ⟨areaIndex (3,4,9),false,(58993/200000)⟩, ⟨areaIndex (2,3,4),true,(146757/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(100439/1000000)⟩, ⟨areaIndex (2,4,7),false,(139771/250000)⟩, ⟨areaIndex (0,3,9),true,(56163/200000)⟩,
   ⟨areaIndex (0,2,9),true,(23577/250000)⟩, ⟨areaIndex (0,4,7),true,(67423/500000)⟩, ⟨areaIndex (0,2,7),true,(108747/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4779/15625)⟩, ⟨areaIndex (0,4,8),true,(40967/250000)⟩, ⟨areaIndex (0,3,8),false,(11833/20000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 9,[56, 47, 54, 18, 4],⟨areaIndex (4,5,8),true,(145051/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 50, 62, 58, 42],⟨areaIndex (2,4,9),true,(23283/250000)⟩⟩,
   .regular ⟨.polynomial 19,[51, 10, 0, 68, 59, 9, 23],⟨areaIndex (0,7,9),true,(102337/1000000)⟩⟩, .regular ⟨.polynomial 20,[46, 70, 24],⟨areaIndex (0,2,3),false,(493867/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[47, 4, 58],⟨areaIndex (0,2,8),false,(619999/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 65, 56],⟨areaIndex (0,2,8),true,(294747/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[73, 46, 7],⟨areaIndex (0,3,9),false,(240577/500000)⟩⟩, .regular ⟨.polynomial 21,[74, 12, 47],⟨areaIndex (3,4,9),true,(47313/500000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 5, 52],⟨areaIndex (0,8,9),true,(288337/1000000)⟩⟩, .regular ⟨.polynomial 13,[11],⟨areaIndex (2,4,5),false,(853243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[53, 64, 10, 4, 81, 52],⟨areaIndex (0,3,8),false,(110557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[54, 65, 11, 5, 80, 1],⟨areaIndex (2,5,8),false,(147517/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(147517/250000)⟩, ⟨areaIndex (0,3,8),false,(110557/200000)⟩, ⟨areaIndex (2,4,5),false,(853243/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(288337/1000000)⟩, ⟨areaIndex (3,4,9),true,(47313/500000)⟩, ⟨areaIndex (0,3,9),false,(240577/500000)⟩,
   ⟨areaIndex (0,2,8),true,(294747/1000000)⟩, ⟨areaIndex (0,2,8),false,(619999/1000000)⟩, ⟨areaIndex (0,2,3),false,(493867/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(102337/1000000)⟩, ⟨areaIndex (2,4,9),true,(23283/250000)⟩, ⟨areaIndex (4,5,8),true,(145051/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[55, 66, 12, 6, 79, 14],⟨areaIndex (3,4,8),true,(10129/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 64, 73, 21, 77, 69, 12],⟨areaIndex (4,5,7),true,(192279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[3, 62, 74, 80, 81, 14],⟨areaIndex (0,4,7),true,(9073/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[55, 61, 6, 15, 57, 20],⟨areaIndex (0,3,8),false,(271233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 2, 68, 71, 37, 52],⟨areaIndex (3,4,7),false,(457737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 62, 68, 69, 91, 90, 26],⟨areaIndex (0,1,7),true,(31637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 65, 66, 5, 85, 3],⟨areaIndex (0,4,8),true,(277/1600)⟩⟩, .regular ⟨.polynomial 14,[1, 79, 77],⟨areaIndex (0,1,8),true,(78137/250000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 5, 90, 86, 62],⟨areaIndex (0,2,7),true,(115357/1000000)⟩⟩, .regular ⟨.polynomial 23,[91, 26, 27, 88, 61],⟨areaIndex (0,2,3),true,(73943/250000)⟩⟩,
   .regular ⟨.polynomial 3,[89, 82, 88, 3, 6],⟨areaIndex (0,4,7),true,(148659/1000000)⟩⟩, .regular ⟨.polynomial 24,[93, 80, 29, 25, 19],⟨areaIndex (2,4,9),true,(158711/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(158711/1000000)⟩, ⟨areaIndex (0,4,7),true,(148659/1000000)⟩, ⟨areaIndex (0,2,3),true,(73943/250000)⟩,
   ⟨areaIndex (0,2,7),true,(115357/1000000)⟩, ⟨areaIndex (0,1,8),true,(78137/250000)⟩, ⟨areaIndex (0,4,8),true,(277/1600)⟩,
   ⟨areaIndex (0,1,7),true,(31637/250000)⟩, ⟨areaIndex (3,4,7),false,(457737/1000000)⟩, ⟨areaIndex (0,3,8),false,(271233/500000)⟩,
   ⟨areaIndex (0,4,7),true,(9073/62500)⟩, ⟨areaIndex (4,5,7),true,(192279/1000000)⟩, ⟨areaIndex (3,4,8),true,(10129/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[2, 16, 91, 81, 45],⟨areaIndex (0,3,9),true,(18899/62500)⟩⟩, .regular ⟨.polynomial 16,[3, 17, 92, 82, 18],⟨areaIndex (2,3,4),true,(192307/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[69, 9, 3, 0, 93],⟨areaIndex (2,4,7),false,(270227/500000)⟩⟩, .regular ⟨.polynomial 18,[94, 81, 8, 1, 70],⟨areaIndex (3,4,8),true,(5547/50000)⟩⟩,
   .regular ⟨.polynomial 6,[98, 20, 95, 4, 68],⟨areaIndex (2,3,4),true,(199747/1000000)⟩⟩, .regular ⟨.polynomial 6,[69, 50, 96, 5, 99],⟨areaIndex (3,4,9),false,(28673/125000)⟩⟩,
   .regular ⟨.polynomial 8,[97, 77, 7, 2, 13],⟨areaIndex (0,4,8),true,(22129/125000)⟩⟩, .regular ⟨.polynomial 9,[87, 78, 85, 17, 4],⟨areaIndex (4,5,8),true,(38127/250000)⟩⟩,
   .regular ⟨.polynomial 25,[79, 101, 92, 88, 1, 84, 20],⟨areaIndex (0,4,7),true,(7597/50000)⟩⟩, .regular ⟨.polynomial 26,[90, 2, 8, 87, 39, 5, 29],⟨areaIndex (4,8,9),true,(111463/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 85, 10, 82, 91, 81, 55],⟨areaIndex (7,8,9),true,(105259/1000000)⟩⟩, .regular ⟨.polynomial 11,[78, 4, 89],⟨areaIndex (0,2,8),false,(122367/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(122367/200000)⟩, ⟨areaIndex (7,8,9),true,(105259/1000000)⟩, ⟨areaIndex (4,8,9),true,(111463/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(7597/50000)⟩, ⟨areaIndex (4,5,8),true,(38127/250000)⟩, ⟨areaIndex (0,4,8),true,(22129/125000)⟩,
   ⟨areaIndex (3,4,9),false,(28673/125000)⟩, ⟨areaIndex (2,3,4),true,(199747/1000000)⟩, ⟨areaIndex (3,4,8),true,(5547/50000)⟩,
   ⟨areaIndex (2,4,7),false,(270227/500000)⟩, ⟨areaIndex (2,3,4),true,(192307/1000000)⟩, ⟨areaIndex (0,3,9),true,(18899/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[15, 96, 87],⟨areaIndex (0,2,8),true,(301357/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 77, 7],⟨areaIndex (0,3,4),false,(807189/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[105, 13, 8],⟨areaIndex (0,4,9),true,(767/1000)⟩⟩, .regular ⟨.polynomial 21,[106, 79, 9],⟨areaIndex (0,3,9),false,(415573/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[107, 15, 80],⟨areaIndex (3,4,9),true,(23239/200000)⟩⟩, .regular ⟨.polynomial 28,[10, 81, 7],⟨areaIndex (0,8,9),false,(295847/500000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 90, 89],⟨areaIndex (3,4,7),true,(14847/50000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [23, 1] ⟨areaIndex (0,1,9),true,(131773/1000000)⟩,
   .regular ⟨.polynomial 13,[15],⟨areaIndex (2,4,5),false,(800253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[88, 99, 14, 8, 114, 0],⟨areaIndex (2,5,8),false,(109081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[89, 100, 15, 9, 113, 17],⟨areaIndex (3,4,8),true,(56643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[90, 101, 16, 10, 8, 23],⟨areaIndex (4,8,9),true,(112747/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(112747/1000000)⟩, ⟨areaIndex (3,4,8),true,(56643/500000)⟩, ⟨areaIndex (2,5,8),false,(109081/200000)⟩,
   ⟨areaIndex (2,4,5),false,(800253/1000000)⟩, ⟨areaIndex (0,1,9),true,(131773/1000000)⟩, ⟨areaIndex (3,4,7),true,(14847/50000)⟩,
   ⟨areaIndex (0,8,9),false,(295847/500000)⟩, ⟨areaIndex (3,4,9),true,(23239/200000)⟩, ⟨areaIndex (0,3,9),false,(415573/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(767/1000)⟩, ⟨areaIndex (0,3,4),false,(807189/1000000)⟩, ⟨areaIndex (0,2,8),true,(301357/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[12, 99, 108, 27, 112, 104, 16],⟨areaIndex (4,5,7),true,(48893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[11, 6, 16, 115, 24, 10],⟨areaIndex (0,7,9),true,(18161/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[12, 3, 19, 115, 25, 11],⟨areaIndex (0,8,9),true,(331427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[91, 3, 0, 20, 13, 26],⟨areaIndex (0,3,8),false,(769/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[92, 4, 1, 21, 92],⟨areaIndex (0,8,9),false,(59041/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[0, 18, 3, 113, 22, 14],⟨areaIndex (0,4,7),true,(8219/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 106, 109, 75, 90],⟨areaIndex (3,4,7),false,(448229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 100, 106, 107, 129, 128, 35],⟨areaIndex (0,1,7),true,(32609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 103, 104, 9, 123, 2],⟨areaIndex (0,4,8),true,(92769/500000)⟩⟩, .regular ⟨.polynomial 14,[1, 117, 115],⟨areaIndex (0,1,8),true,(79109/250000)⟩⟩,
   .regular ⟨.polynomial 31,[98, 1, 10],⟨areaIndex (0,8,9),false,(36369/62500)⟩⟩, .regular ⟨.polynomial 23,[129, 34, 65, 126, 99],⟨areaIndex (0,2,3),true,(156389/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(156389/500000)⟩, ⟨areaIndex (0,8,9),false,(36369/62500)⟩, ⟨areaIndex (0,1,8),true,(79109/250000)⟩,
   ⟨areaIndex (0,4,8),true,(92769/500000)⟩, ⟨areaIndex (0,1,7),true,(32609/250000)⟩, ⟨areaIndex (3,4,7),false,(448229/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(8219/50000)⟩, ⟨areaIndex (0,8,9),false,(59041/100000)⟩, ⟨areaIndex (0,3,8),false,(769/1600)⟩,
   ⟨areaIndex (0,8,9),true,(331427/1000000)⟩, ⟨areaIndex (0,7,9),true,(18161/125000)⟩, ⟨areaIndex (4,5,7),true,(48893/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[127, 120, 126, 3, 8],⟨areaIndex (0,4,7),true,(42547/250000)⟩⟩, .regular ⟨.polynomial 32,[127, 22, 36, 0, 23],⟨areaIndex (0,7,9),true,(38031/250000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 0, 23, 122, 3],⟨areaIndex (0,4,7),true,(85543/500000)⟩⟩, .regular ⟨.polynomial 4,[137, 39, 133, 122, 102],⟨areaIndex (0,2,9),true,(51083/500000)⟩⟩,
   .regular ⟨.polynomial 24,[134, 121, 0, 35, 60],⟨areaIndex (2,4,9),true,(21501/125000)⟩⟩, .regular ⟨.polynomial 16,[5, 24, 132, 122, 86],⟨areaIndex (0,3,9),true,(32969/100000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 25, 133, 123, 26],⟨areaIndex (2,3,4),true,(242761/1000000)⟩⟩, .regular ⟨.polynomial 16,[27, 88, 134, 124, 7],⟨areaIndex (3,4,9),false,(200217/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[135, 122, 11, 1, 111],⟨areaIndex (3,4,8),true,(62131/500000)⟩⟩, .regular ⟨.polynomial 8,[136, 116, 6, 0, 14],⟨areaIndex (0,4,8),true,(191423/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 5, 31, 129, 108],⟨areaIndex (0,2,9),true,(105101/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 30, 32, 128, 31],⟨areaIndex (2,4,9),true,(201031/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(201031/1000000)⟩, ⟨areaIndex (0,2,9),true,(105101/1000000)⟩, ⟨areaIndex (0,4,8),true,(191423/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(62131/500000)⟩, ⟨areaIndex (3,4,9),false,(200217/1000000)⟩, ⟨areaIndex (2,3,4),true,(242761/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(32969/100000)⟩, ⟨areaIndex (2,4,9),true,(21501/125000)⟩, ⟨areaIndex (0,2,9),true,(51083/500000)⟩,
   ⟨areaIndex (0,4,7),true,(85543/500000)⟩, ⟨areaIndex (0,7,9),true,(38031/250000)⟩, ⟨areaIndex (0,4,7),true,(42547/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[129, 2, 6, 126, 1, 3, 68],⟨areaIndex (4,8,9),true,(4983/40000)⟩⟩, .regular ⟨.polynomial 20,[13, 140, 94],⟨areaIndex (0,2,4),true,(350389/500000)⟩⟩,
   .regular ⟨.polynomial 21,[141, 8, 6],⟨areaIndex (0,4,9),true,(823473/1000000)⟩⟩, .regular ⟨.polynomial 21,[142, 115, 7],⟨areaIndex (0,3,9),false,(193203/500000)⟩⟩,
   .regular ⟨.polynomial 21,[143, 10, 116],⟨areaIndex (3,4,9),true,(143501/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 117, 4],⟨areaIndex (0,8,9),false,(564191/1000000)⟩⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 0] ⟨areaIndex (0,1,9),true,(141919/1000000)⟩, .regular ⟨.polynomial 16,[3, 100, 146, 136, 2],⟨areaIndex (0,2,3),false,(187101/500000)⟩⟩,
   .regular ⟨.polynomial 6,[120, 101, 6, 3, 147],⟨areaIndex (2,4,9),false,(243193/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 9, 6, 140, 119],⟨areaIndex (0,2,9),true,(117531/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 5, 7, 139, 1],⟨areaIndex (0,3,9),true,(384257/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 2, 1, 6, 8],⟨areaIndex (2,3,9),false,(18727/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(18727/200000)⟩, ⟨areaIndex (0,3,9),true,(384257/1000000)⟩, ⟨areaIndex (0,2,9),true,(117531/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(243193/1000000)⟩, ⟨areaIndex (0,2,3),false,(187101/500000)⟩, ⟨areaIndex (0,1,9),true,(141919/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(564191/1000000)⟩, ⟨areaIndex (3,4,9),true,(143501/1000000)⟩, ⟨areaIndex (0,3,9),false,(193203/500000)⟩,
   ⟨areaIndex (0,4,9),true,(823473/1000000)⟩, ⟨areaIndex (0,2,4),true,(350389/500000)⟩, ⟨areaIndex (4,8,9),true,(4983/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[2, 1, 0],⟨areaIndex (0,2,3),true,(408153/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(408153/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (0,2,3)) (low := (408153/1000000))
    (high := (187101/500000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RpppStage0
