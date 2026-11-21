module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpStage0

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 1 2 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 2 1 3 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 8 0 2 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 5 0 2 3 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 1 2 3

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 7 2 3 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 4 3 5 7 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 5 1 3 7 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,1,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,2,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 0 3 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 7 0 1 3 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 3 1 2 5 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 32, 19],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 27, 19],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 28, 18],⟨areaIndex (0,2,8),false,(713361/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 30, 37, 32, 6],⟨areaIndex (0,1,7),true,(50307/500000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 21, 0, 22, 2],⟨areaIndex (1,3,7),true,(106409/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 20, 36, 25, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 1, 33, 0, 10],⟨areaIndex (2,3,7),true,(11729/100000)⟩⟩, .regular ⟨.polynomial 7,[41, 13, 33, 2, 6],⟨areaIndex (1,3,8),true,(21437/200000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 14, 34, 1, 7],⟨areaIndex (2,3,8),true,(54321/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 44, 20, 43, 2, 42, 9],⟨areaIndex (0,1,7),true,(10503/100000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 45, 27, 41, 2, 39, 7],⟨areaIndex (1,3,7),true,(116573/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 28, 38, 32, 40, 3, 9],⟨areaIndex (2,3,7),true,(144651/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(144651/1000000)⟩, ⟨areaIndex (1,3,7),true,(116573/1000000)⟩, ⟨areaIndex (0,1,7),true,(10503/100000)⟩,
   ⟨areaIndex (2,3,8),true,(54321/500000)⟩, ⟨areaIndex (1,3,8),true,(21437/200000)⟩, ⟨areaIndex (2,3,7),true,(11729/100000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (1,3,7),true,(106409/1000000)⟩, ⟨areaIndex (0,1,7),true,(50307/500000)⟩,
   ⟨areaIndex (0,2,8),false,(713361/1000000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 37, 39, 26, 41, 22, 15],⟨areaIndex (4,5,7),true,(55563/500000)⟩⟩, .regular ⟨.polynomial 13,[48, 19, 7, 36, 44, 30, 17],⟨areaIndex (2,7,8),true,(18853/200000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 40, 6],⟨areaIndex (0,1,8),false,(340147/500000)⟩⟩, .regular ⟨.polynomial 15,[5, 38, 32],⟨areaIndex (0,1,8),true,(29103/100000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 28, 25],⟨areaIndex (2,3,4),true,(147321/500000)⟩⟩, .regular ⟨.polynomial 17,[30, 28, 4],⟨areaIndex (2,4,5),true,(148563/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 19,[29],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(352679/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(351437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[26, 14, 48, 6, 52, 3, 2],⟨areaIndex (2,5,8),false,(27133/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 40, 46, 13, 54, 17, 14],⟨areaIndex (2,3,7),true,(186409/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(186409/1000000)⟩, ⟨areaIndex (2,5,8),false,(27133/40000)⟩, ⟨areaIndex (2,3,4),false,(351437/500000)⟩,
   ⟨areaIndex (2,4,5),false,(352679/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (2,4,5),true,(148563/500000)⟩, ⟨areaIndex (2,3,4),true,(147321/500000)⟩, ⟨areaIndex (0,1,8),true,(29103/100000)⟩,
   ⟨areaIndex (0,1,8),false,(340147/500000)⟩, ⟨areaIndex (2,7,8),true,(18853/200000)⟩, ⟨areaIndex (4,5,7),true,(55563/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,3, false⟩,[27, 0, 51, 53, 27],⟨areaIndex (0,3,7),false,(38747/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[28, 1, 52, 54, 50, 7, 35],⟨areaIndex (4,5,7),true,(39081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[1, 32, 49, 52, 60, 15],⟨areaIndex (1,3,8),true,(24319/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[2, 33, 50, 53, 58, 3],⟨areaIndex (2,3,8),true,(132071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 36, 39, 4, 63, 62, 61],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[9, 37, 40, 5, 32, 57],⟨areaIndex (0,3,7),false,(75399/125000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 36],⟨areaIndex (0,2,3),true,(138823/200000)⟩⟩, .regular ⟨.polynomial 22,[17, 37],⟨areaIndex (2,3,5),true,(138823/200000)⟩⟩,
   .regular ⟨.polynomial 1,[36, 58, 5],⟨areaIndex (0,1,8),false,(166471/250000)⟩⟩, .regular ⟨.polynomial 23,[4, 56, 50],⟨areaIndex (0,1,8),true,(21289/62500)⟩⟩,
   .regular ⟨.polynomial 24,[6, 46, 43],⟨areaIndex (2,3,4),true,(318071/1000000)⟩⟩, .regular ⟨.polynomial 25,[48, 46, 9],⟨areaIndex (2,4,5),true,(85581/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(85581/250000)⟩, ⟨areaIndex (2,3,4),true,(318071/1000000)⟩, ⟨areaIndex (0,1,8),true,(21289/62500)⟩,
   ⟨areaIndex (0,1,8),false,(166471/250000)⟩, ⟨areaIndex (2,3,5),true,(138823/200000)⟩, ⟨areaIndex (0,2,3),true,(138823/200000)⟩,
   ⟨areaIndex (0,3,7),false,(75399/125000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (2,3,8),true,(132071/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(24319/200000)⟩, ⟨areaIndex (4,5,7),true,(39081/250000)⟩, ⟨areaIndex (0,3,7),false,(38747/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[70, 53, 7, 9, 3],⟨areaIndex (1,3,7),true,(62581/500000)⟩⟩, .regular ⟨.polynomial 5,[72, 52, 6, 57, 39],⟨areaIndex (1,2,3),true,(105477/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[72, 44, 64, 1, 8],⟨areaIndex (1,3,8),true,(63149/500000)⟩⟩, .regular ⟨.polynomial 8,[8, 45, 65, 15, 9],⟨areaIndex (2,3,8),true,(67879/500000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 50, 65, 8, 19],⟨areaIndex (0,3,5),true,(103779/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 65, 51, 70, 5, 68, 21],⟨areaIndex (0,4,7),true,(2949/20000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 54, 48, 6, 49, 55, 20],⟨areaIndex (5,7,8),true,(47257/500000)⟩⟩, .regular ⟨.polynomial 29,[49, 24, 60, 11, 4, 54, 20],⟨areaIndex (1,3,7),true,(126939/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[79, 50, 6, 67, 13, 61, 48],⟨areaIndex (2,7,8),true,(94279/1000000)⟩⟩, .regular ⟨.polynomial 30,[49, 16, 1],⟨areaIndex (0,3,7),false,(149729/250000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 72, 7],⟨areaIndex (0,1,8),false,(661181/1000000)⟩⟩, .regular ⟨.polynomial 31,[76, 5, 60],⟨areaIndex (0,2,4),true,(6669/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(6669/20000)⟩, ⟨areaIndex (0,1,8),false,(661181/1000000)⟩, ⟨areaIndex (0,3,7),false,(149729/250000)⟩,
   ⟨areaIndex (2,7,8),true,(94279/1000000)⟩, ⟨areaIndex (1,3,7),true,(126939/1000000)⟩, ⟨areaIndex (5,7,8),true,(47257/500000)⟩,
   ⟨areaIndex (0,4,7),true,(2949/20000)⟩, ⟨areaIndex (0,3,5),true,(103779/1000000)⟩, ⟨areaIndex (2,3,8),true,(67879/500000)⟩,
   ⟨areaIndex (1,3,8),true,(63149/500000)⟩, ⟨areaIndex (1,2,3),true,(105477/1000000)⟩, ⟨areaIndex (1,3,7),true,(62581/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 16,[8, 60, 57],⟨areaIndex (2,3,4),true,(160879/500000)⟩⟩, .regular ⟨.polynomial 32,[56, 55, 6],⟨areaIndex (3,5,7),true,(140257/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12],⟨areaIndex (1,2,5),true,(105477/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(339121/500000)⟩⟩,
   .regular ⟨.polynomial 20,[16],⟨areaIndex (2,3,4),false,(164419/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[57, 14, 79, 19, 83, 2, 33],⟨areaIndex (2,5,8),false,(82077/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,3, false⟩,[7, 71, 77, 25, 88, 15],⟨areaIndex (1,3,7),true,(7947/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 72, 78, 26, 24, 17, 15],⟨areaIndex (2,3,7),true,(97677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[59, 0, 83, 85, 81, 20, 66],⟨areaIndex (4,5,7),true,(34069/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[11, 63, 80, 83, 91, 2],⟨areaIndex (1,3,8),true,(31877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[12, 64, 81, 84, 27, 2],⟨areaIndex (2,3,8),true,(138117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[39, 9, 70, 3, 62, 18],⟨areaIndex (0,3,7),false,(147771/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(147771/250000)⟩, ⟨areaIndex (2,3,8),true,(138117/1000000)⟩, ⟨areaIndex (1,3,8),true,(31877/250000)⟩,
   ⟨areaIndex (4,5,7),true,(34069/200000)⟩, ⟨areaIndex (2,3,7),true,(97677/500000)⟩, ⟨areaIndex (1,3,7),true,(7947/62500)⟩,
   ⟨areaIndex (2,5,8),false,(82077/125000)⟩, ⟨areaIndex (2,3,4),false,(164419/250000)⟩, ⟨areaIndex (2,4,5),false,(339121/500000)⟩,
   ⟨areaIndex (1,2,5),true,(105477/1000000)⟩, ⟨areaIndex (3,5,7),true,(140257/500000)⟩, ⟨areaIndex (2,3,4),true,(160879/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[15, 66],⟨areaIndex (0,2,3),true,(694129/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 67],⟨areaIndex (2,3,5),true,(694129/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[66, 88, 4],⟨areaIndex (0,1,8),false,(659971/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 75, 72],⟨areaIndex (2,3,4),true,(324117/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[77, 75, 7],⟨areaIndex (2,4,5),true,(71269/200000)⟩⟩, .regular ⟨.polynomial 4,[99, 82, 36, 7, 2],⟨areaIndex (1,3,7),true,(31917/250000)⟩⟩,
   .regular ⟨.polynomial 5,[101, 81, 5, 86, 68],⟨areaIndex (1,2,3),true,(105479/1000000)⟩⟩, .regular ⟨.polynomial 7,[101, 73, 93, 1, 7],⟨areaIndex (1,3,8),true,(129279/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 74, 94, 12, 8],⟨areaIndex (2,3,8),true,(139949/1000000)⟩⟩, .regular ⟨.polynomial 26,[99, 79, 94, 7, 17],⟨areaIndex (0,3,5),true,(10793/100000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 94, 80, 99, 5, 97, 50],⟨areaIndex (0,4,7),true,(152383/1000000)⟩⟩, .regular ⟨.polynomial 33,[98, 83, 77, 23, 97, 84, 18],⟨areaIndex (0,7,8),true,(19951/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19951/200000)⟩, ⟨areaIndex (0,4,7),true,(152383/1000000)⟩, ⟨areaIndex (0,3,5),true,(10793/100000)⟩,
   ⟨areaIndex (2,3,8),true,(139949/1000000)⟩, ⟨areaIndex (1,3,8),true,(129279/1000000)⟩, ⟨areaIndex (1,2,3),true,(105479/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(31917/250000)⟩, ⟨areaIndex (2,4,5),true,(71269/200000)⟩, ⟨areaIndex (2,3,4),true,(324117/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(659971/1000000)⟩, ⟨areaIndex (2,3,5),true,(694129/1000000)⟩, ⟨areaIndex (0,2,3),true,(694129/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[22, 84, 78, 7, 79, 85, 19],⟨areaIndex (5,7,8),true,(103207/1000000)⟩⟩, .regular ⟨.polynomial 29,[79, 22, 90, 11, 5, 84, 19],⟨areaIndex (1,3,7),true,(65781/500000)⟩⟩,
   .regular ⟨.polynomial 34,[108, 85, 4, 96, 107, 18, 75],⟨areaIndex (0,2,7),true,(93667/1000000)⟩⟩, .regular ⟨.polynomial 13,[110, 81, 8, 3, 14, 92, 79],⟨areaIndex (2,7,8),true,(9509/100000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 102, 8],⟨areaIndex (0,1,8),false,(3291/5000)⟩⟩, .regular ⟨.polynomial 15,[48, 5, 94],⟨areaIndex (0,1,8),true,(347379/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 91],⟨areaIndex (0,2,4),true,(6781/20000)⟩⟩, .regular ⟨.polynomial 35,[105, 7, 85],⟨areaIndex (0,3,7),true,(57151/200000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 92, 89],⟨areaIndex (2,3,4),true,(325949/1000000)⟩⟩, .regular ⟨.polynomial 32,[88, 87, 8],⟨areaIndex (3,5,7),true,(289207/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(105479/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(674051/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(674051/1000000)⟩, ⟨areaIndex (1,2,5),true,(105479/1000000)⟩, ⟨areaIndex (3,5,7),true,(289207/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(325949/1000000)⟩, ⟨areaIndex (0,3,7),true,(57151/200000)⟩, ⟨areaIndex (0,2,4),true,(6781/20000)⟩,
   ⟨areaIndex (0,1,8),true,(347379/1000000)⟩, ⟨areaIndex (0,1,8),false,(3291/5000)⟩, ⟨areaIndex (2,7,8),true,(9509/100000)⟩,
   ⟨areaIndex (0,2,7),true,(93667/1000000)⟩, ⟨areaIndex (1,3,7),true,(65781/500000)⟩, ⟨areaIndex (5,7,8),true,(103207/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[19],⟨areaIndex (2,3,4),false,(128731/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[89, 17, 111, 7, 115, 2, 65],⟨areaIndex (2,5,8),false,(65323/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 103, 14, 57, 25, 19, 17],⟨areaIndex (2,3,7),true,(196749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[90, 0, 7, 12, 112, 22, 97],⟨areaIndex (4,5,7),true,(5521/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[28, 94, 16, 114, 27, 1],⟨areaIndex (2,3,8),true,(140169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[69, 7, 100, 2, 92, 19],⟨areaIndex (0,3,7),false,(3679/6250)⟩⟩,
   .regular ⟨.polynomial 21,[14, 96],⟨areaIndex (0,2,3),true,(34747/50000)⟩⟩, .regular ⟨.polynomial 22,[15, 97],⟨areaIndex (2,3,5),true,(34747/50000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 104, 101],⟨areaIndex (2,3,4),true,(326169/1000000)⟩⟩, .regular ⟨.polynomial 25,[106, 104, 5],⟨areaIndex (2,4,5),true,(22667/62500)⟩⟩,
   .regular ⟨.polynomial 5,[129, 109, 3, 114, 96],⟨areaIndex (1,2,3),true,(26397/250000)⟩⟩, .regular ⟨.polynomial 7,[129, 101, 121, 21, 5],⟨areaIndex (1,3,8),true,(130431/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(130431/1000000)⟩, ⟨areaIndex (1,2,3),true,(26397/250000)⟩, ⟨areaIndex (2,4,5),true,(22667/62500)⟩,
   ⟨areaIndex (2,3,4),true,(326169/1000000)⟩, ⟨areaIndex (2,3,5),true,(34747/50000)⟩, ⟨areaIndex (0,2,3),true,(34747/50000)⟩,
   ⟨areaIndex (0,3,7),false,(3679/6250)⟩, ⟨areaIndex (2,3,8),true,(140169/1000000)⟩, ⟨areaIndex (4,5,7),true,(5521/31250)⟩,
   ⟨areaIndex (2,3,7),true,(196749/1000000)⟩, ⟨areaIndex (2,5,8),false,(65323/100000)⟩, ⟨areaIndex (2,3,4),false,(128731/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[5, 102, 122, 9, 6],⟨areaIndex (2,3,8),true,(140879/1000000)⟩⟩, .regular ⟨.polynomial 26,[127, 107, 122, 5, 13],⟨areaIndex (0,3,5),true,(108713/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 122, 108, 23, 4, 18, 78],⟨areaIndex (0,4,7),true,(157309/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 111, 105, 20, 125, 112, 14],⟨areaIndex (0,7,8),true,(103713/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 112, 106, 6, 107, 113, 15],⟨areaIndex (5,7,8),true,(861/8000)⟩⟩, .regular ⟨.polynomial 29,[107, 18, 118, 9, 5, 112, 15],⟨areaIndex (1,3,7),true,(33131/250000)⟩⟩,
   .regular ⟨.polynomial 34,[136, 113, 4, 124, 135, 15, 103],⟨areaIndex (0,2,7),true,(5867/62500)⟩⟩, .regular ⟨.polynomial 13,[138, 109, 8, 3, 12, 120, 107],⟨areaIndex (2,7,8),true,(95663/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[108, 130, 8],⟨areaIndex (0,1,8),false,(82131/125000)⟩⟩, .regular ⟨.polynomial 15,[76, 5, 122],⟨areaIndex (0,1,8),true,(351337/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 119],⟨areaIndex (0,2,4),true,(344181/1000000)⟩⟩, .regular ⟨.polynomial 35,[133, 7, 113],⟨areaIndex (0,3,7),true,(289713/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(289713/1000000)⟩, ⟨areaIndex (0,2,4),true,(344181/1000000)⟩, ⟨areaIndex (0,1,8),true,(351337/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(82131/125000)⟩, ⟨areaIndex (2,7,8),true,(95663/1000000)⟩, ⟨areaIndex (0,2,7),true,(5867/62500)⟩,
   ⟨areaIndex (1,3,7),true,(33131/250000)⟩, ⟨areaIndex (5,7,8),true,(861/8000)⟩, ⟨areaIndex (0,7,8),true,(103713/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(157309/1000000)⟩, ⟨areaIndex (0,3,5),true,(108713/1000000)⟩, ⟨areaIndex (2,3,8),true,(140879/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[11, 120, 117],⟨areaIndex (2,3,4),true,(326879/1000000)⟩⟩, .regular ⟨.polynomial 32,[116, 115, 8],⟨areaIndex (3,5,7),true,(2349/8000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(26397/250000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(673121/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(39833/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[117, 17, 139, 7, 143, 2, 93],⟨areaIndex (2,5,8),false,(65191/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 131, 14, 85, 23, 19, 17],⟨areaIndex (2,3,7),true,(197311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[118, 0, 7, 12, 140, 21, 125],⟨areaIndex (4,5,7),true,(17987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 122, 16, 142, 25, 1],⟨areaIndex (2,3,8),true,(140967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[97, 7, 128, 2, 120, 19],⟨areaIndex (0,3,7),false,(293923/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 124],⟨areaIndex (0,2,3),true,(695513/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 125],⟨areaIndex (2,3,5),true,(695513/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(695513/1000000)⟩, ⟨areaIndex (0,2,3),true,(695513/1000000)⟩, ⟨areaIndex (0,3,7),false,(293923/500000)⟩,
   ⟨areaIndex (2,3,8),true,(140967/1000000)⟩, ⟨areaIndex (4,5,7),true,(17987/100000)⟩, ⟨areaIndex (2,3,7),true,(197311/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(65191/100000)⟩, ⟨areaIndex (2,3,4),false,(39833/62500)⟩, ⟨areaIndex (2,4,5),false,(673121/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(26397/250000)⟩, ⟨areaIndex (3,5,7),true,(2349/8000)⟩, ⟨areaIndex (2,3,4),true,(326879/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[3, 132, 129],⟨areaIndex (2,3,4),true,(326967/1000000)⟩⟩, .regular ⟨.polynomial 25,[134, 132, 5],⟨areaIndex (2,4,5),true,(36587/100000)⟩⟩,
   .regular ⟨.polynomial 5,[157, 137, 3, 142, 124],⟨areaIndex (1,2,3),true,(21133/200000)⟩⟩, .regular ⟨.polynomial 7,[157, 129, 149, 21, 5],⟨areaIndex (1,3,8),true,(130759/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 130, 150, 9, 6],⟨areaIndex (2,3,8),true,(2207/15625)⟩⟩, .regular ⟨.polynomial 26,[155, 135, 150, 5, 13],⟨areaIndex (0,3,5),true,(54471/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 150, 136, 23, 4, 18, 106],⟨areaIndex (0,4,7),true,(10001/62500)⟩⟩, .regular ⟨.polynomial 33,[19, 139, 133, 20, 153, 140, 14],⟨areaIndex (0,7,8),true,(106069/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 140, 134, 6, 135, 141, 15],⟨areaIndex (5,7,8),true,(21961/200000)⟩⟩, .regular ⟨.polynomial 29,[135, 18, 146, 9, 5, 140, 15],⟨areaIndex (1,3,7),true,(132937/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[164, 141, 4, 152, 163, 15, 131],⟨areaIndex (0,2,7),true,(46973/500000)⟩⟩, .regular ⟨.polynomial 13,[166, 137, 8, 3, 12, 148, 135],⟨areaIndex (2,7,8),true,(19203/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(19203/200000)⟩, ⟨areaIndex (0,2,7),true,(46973/500000)⟩, ⟨areaIndex (1,3,7),true,(132937/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(21961/200000)⟩, ⟨areaIndex (0,7,8),true,(106069/1000000)⟩, ⟨areaIndex (0,4,7),true,(10001/62500)⟩,
   ⟨areaIndex (0,3,5),true,(54471/500000)⟩, ⟨areaIndex (2,3,8),true,(2207/15625)⟩, ⟨areaIndex (1,3,8),true,(130759/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21133/200000)⟩, ⟨areaIndex (2,4,5),true,(36587/100000)⟩, ⟨areaIndex (2,3,4),true,(326967/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[136, 158, 8],⟨areaIndex (0,1,8),false,(8209/12500)⟩⟩, .regular ⟨.polynomial 15,[104, 5, 150],⟨areaIndex (0,1,8),true,(353693/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 147],⟨areaIndex (0,2,4),true,(173481/500000)⟩⟩, .regular ⟨.polynomial 35,[161, 7, 141],⟨areaIndex (0,3,7),true,(292069/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 148, 145],⟨areaIndex (2,3,4),true,(20453/62500)⟩⟩, .regular ⟨.polynomial 32,[144, 143, 8],⟨areaIndex (3,5,7),true,(59161/200000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(21133/200000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(42047/62500)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(63413/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[145, 17, 167, 7, 171, 2, 121],⟨areaIndex (2,5,8),false,(651529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 159, 14, 113, 23, 19, 17],⟨areaIndex (2,3,7),true,(197573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[146, 0, 7, 12, 168, 21, 153],⟨areaIndex (4,5,7),true,(90807/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(90807/500000)⟩, ⟨areaIndex (2,3,7),true,(197573/1000000)⟩, ⟨areaIndex (2,5,8),false,(651529/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(63413/100000)⟩, ⟨areaIndex (2,4,5),false,(42047/62500)⟩, ⟨areaIndex (1,2,5),true,(21133/200000)⟩,
   ⟨areaIndex (3,5,7),true,(59161/200000)⟩, ⟨areaIndex (2,3,4),true,(20453/62500)⟩, ⟨areaIndex (0,3,7),true,(292069/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(173481/500000)⟩, ⟨areaIndex (0,1,8),true,(353693/1000000)⟩, ⟨areaIndex (0,1,8),false,(8209/12500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 150, 16, 170, 25, 1],⟨areaIndex (2,3,8),true,(14129/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[125, 7, 156, 2, 148, 19],⟨areaIndex (0,3,7),false,(117501/200000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 152],⟨areaIndex (0,2,3),true,(139173/200000)⟩⟩, .regular ⟨.polynomial 22,[15, 153],⟨areaIndex (2,3,5),true,(139173/200000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 160, 157],⟨areaIndex (2,3,4),true,(32729/100000)⟩⟩, .regular ⟨.polynomial 25,[162, 160, 5],⟨areaIndex (2,4,5),true,(183807/500000)⟩⟩,
   .regular ⟨.polynomial 5,[185, 165, 3, 170, 152],⟨areaIndex (1,2,3),true,(6607/62500)⟩⟩, .regular ⟨.polynomial 7,[185, 157, 177, 21, 5],⟨areaIndex (1,3,8),true,(130901/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 158, 178, 9, 6],⟨areaIndex (2,3,8),true,(35357/250000)⟩⟩, .regular ⟨.polynomial 26,[183, 163, 178, 5, 13],⟨areaIndex (0,3,5),true,(109051/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 178, 164, 23, 4, 18, 134],⟨areaIndex (0,4,7),true,(161569/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 167, 161, 20, 181, 168, 14],⟨areaIndex (0,7,8),true,(107357/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(107357/1000000)⟩, ⟨areaIndex (0,4,7),true,(161569/1000000)⟩, ⟨areaIndex (0,3,5),true,(109051/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(35357/250000)⟩, ⟨areaIndex (1,3,8),true,(130901/1000000)⟩, ⟨areaIndex (1,2,3),true,(6607/62500)⟩,
   ⟨areaIndex (2,4,5),true,(183807/500000)⟩, ⟨areaIndex (2,3,4),true,(32729/100000)⟩, ⟨areaIndex (2,3,5),true,(139173/200000)⟩,
   ⟨areaIndex (0,2,3),true,(139173/200000)⟩, ⟨areaIndex (0,3,7),false,(117501/200000)⟩, ⟨areaIndex (2,3,8),true,(14129/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[18, 168, 162, 6, 163, 169, 15],⟨areaIndex (5,7,8),true,(55467/500000)⟩⟩, .regular ⟨.polynomial 29,[163, 18, 174, 9, 5, 168, 15],⟨areaIndex (1,3,7),true,(16637/125000)⟩⟩,
   .regular ⟨.polynomial 34,[192, 169, 4, 180, 191, 15, 159],⟨areaIndex (0,2,7),true,(93981/1000000)⟩⟩, .regular ⟨.polynomial 13,[194, 165, 8, 3, 12, 176, 163],⟨areaIndex (2,7,8),true,(24053/250000)⟩⟩,
   .regular ⟨.polynomial 14,[164, 186, 8],⟨areaIndex (0,1,8),false,(328289/500000)⟩⟩, .regular ⟨.polynomial 15,[132, 5, 178],⟨areaIndex (0,1,8),true,(354981/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 175],⟨areaIndex (0,2,4),true,(6971/20000)⟩⟩, .regular ⟨.polynomial 35,[189, 7, 169],⟨areaIndex (0,3,7),true,(293357/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 176, 173],⟨areaIndex (2,3,4),true,(81857/250000)⟩⟩, .regular ⟨.polynomial 32,[172, 171, 8],⟨areaIndex (3,5,7),true,(148467/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(6607/62500)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(168143/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(168143/250000)⟩, ⟨areaIndex (1,2,5),true,(6607/62500)⟩, ⟨areaIndex (3,5,7),true,(148467/500000)⟩,
   ⟨areaIndex (2,3,4),true,(81857/250000)⟩, ⟨areaIndex (0,3,7),true,(293357/1000000)⟩, ⟨areaIndex (0,2,4),true,(6971/20000)⟩,
   ⟨areaIndex (0,1,8),true,(354981/1000000)⟩, ⟨areaIndex (0,1,8),false,(328289/500000)⟩, ⟨areaIndex (2,7,8),true,(24053/250000)⟩,
   ⟨areaIndex (0,2,7),true,(93981/1000000)⟩, ⟨areaIndex (1,3,7),true,(16637/125000)⟩, ⟨areaIndex (5,7,8),true,(55467/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(316193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[173, 17, 195, 7, 199, 2, 149],⟨areaIndex (2,5,8),false,(651363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 187, 14, 141, 23, 19, 17],⟨areaIndex (2,3,7),true,(98857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[174, 0, 7, 12, 196, 21, 181],⟨areaIndex (4,5,7),true,(91287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 178, 16, 198, 25, 1],⟨areaIndex (2,3,8),true,(2829/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[153, 7, 184, 2, 176, 19],⟨areaIndex (0,3,7),false,(146831/250000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 180],⟨areaIndex (0,2,3),true,(348031/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 181],⟨areaIndex (2,3,5),true,(348031/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 188, 185],⟨areaIndex (2,3,4),true,(6549/20000)⟩⟩, .regular ⟨.polynomial 25,[190, 188, 5],⟨areaIndex (2,4,5),true,(184287/500000)⟩⟩,
   .regular ⟨.polynomial 5,[213, 193, 3, 198, 180],⟨areaIndex (1,2,3),true,(52869/500000)⟩⟩, .regular ⟨.polynomial 7,[213, 185, 205, 21, 5],⟨areaIndex (1,3,8),true,(65483/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(65483/500000)⟩, ⟨areaIndex (1,2,3),true,(52869/500000)⟩, ⟨areaIndex (2,4,5),true,(184287/500000)⟩,
   ⟨areaIndex (2,3,4),true,(6549/20000)⟩, ⟨areaIndex (2,3,5),true,(348031/500000)⟩, ⟨areaIndex (0,2,3),true,(348031/500000)⟩,
   ⟨areaIndex (0,3,7),false,(146831/250000)⟩, ⟨areaIndex (2,3,8),true,(2829/20000)⟩, ⟨areaIndex (4,5,7),true,(91287/500000)⟩,
   ⟨areaIndex (2,3,7),true,(98857/500000)⟩, ⟨areaIndex (2,5,8),false,(651363/1000000)⟩, ⟨areaIndex (2,3,4),false,(316193/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 8,[5, 186, 206, 9, 6],⟨areaIndex (2,3,8),true,(5661/40000)⟩⟩, .regular ⟨.polynomial 26,[211, 191, 206, 5, 13],⟨areaIndex (0,3,5),true,(109107/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 206, 192, 23, 4, 18, 162],⟨areaIndex (0,4,7),true,(81211/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 195, 189, 20, 209, 196, 14],⟨areaIndex (0,7,8),true,(27019/250000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 196, 190, 6, 191, 197, 15],⟨areaIndex (5,7,8),true,(111547/1000000)⟩⟩, .regular ⟨.polynomial 29,[191, 18, 202, 9, 5, 196, 15],⟨areaIndex (1,3,7),true,(66587/500000)⟩⟩,
   .regular ⟨.polynomial 34,[220, 197, 4, 208, 219, 15, 187],⟨areaIndex (0,2,7),true,(47/500)⟩⟩, .regular ⟨.polynomial 13,[222, 193, 8, 3, 12, 204, 191],⟨areaIndex (2,7,8),true,(96323/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[192, 214, 8],⟨areaIndex (0,1,8),false,(656513/1000000)⟩⟩, .regular ⟨.polynomial 15,[160, 5, 206],⟨areaIndex (0,1,8),true,(3557/10000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 203],⟨areaIndex (0,2,4),true,(174711/500000)⟩⟩, .regular ⟨.polynomial 35,[217, 7, 197],⟨areaIndex (0,3,7),true,(73519/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(73519/250000)⟩, ⟨areaIndex (0,2,4),true,(174711/500000)⟩, ⟨areaIndex (0,1,8),true,(3557/10000)⟩,
   ⟨areaIndex (0,1,8),false,(656513/1000000)⟩, ⟨areaIndex (2,7,8),true,(96323/1000000)⟩, ⟨areaIndex (0,2,7),true,(47/500)⟩,
   ⟨areaIndex (1,3,7),true,(66587/500000)⟩, ⟨areaIndex (5,7,8),true,(111547/1000000)⟩, ⟨areaIndex (0,7,8),true,(27019/250000)⟩,
   ⟨areaIndex (0,4,7),true,(81211/500000)⟩, ⟨areaIndex (0,3,5),true,(109107/1000000)⟩, ⟨areaIndex (2,3,8),true,(5661/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[11, 204, 201],⟨areaIndex (2,3,4),true,(13101/40000)⟩⟩, .regular ⟨.polynomial 32,[200, 199, 8],⟨areaIndex (3,5,7),true,(297547/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(52869/500000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(26899/40000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(315713/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[201, 17, 223, 7, 227, 2, 177],⟨areaIndex (2,5,8),false,(325643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 215, 14, 169, 23, 19, 17],⟨areaIndex (2,3,7),true,(19779/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[202, 0, 7, 12, 224, 21, 209],⟨areaIndex (4,5,7),true,(45777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 206, 16, 226, 25, 1],⟨areaIndex (2,3,8),true,(141537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[181, 7, 212, 2, 204, 19],⟨areaIndex (0,3,7),false,(146807/250000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 208],⟨areaIndex (0,2,3),true,(696173/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 209],⟨areaIndex (2,3,5),true,(696173/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(696173/1000000)⟩, ⟨areaIndex (0,2,3),true,(696173/1000000)⟩, ⟨areaIndex (0,3,7),false,(146807/250000)⟩,
   ⟨areaIndex (2,3,8),true,(141537/1000000)⟩, ⟨areaIndex (4,5,7),true,(45777/250000)⟩, ⟨areaIndex (2,3,7),true,(19779/100000)⟩,
   ⟨areaIndex (2,5,8),false,(325643/500000)⟩, ⟨areaIndex (2,3,4),false,(315713/500000)⟩, ⟨areaIndex (2,4,5),false,(26899/40000)⟩,
   ⟨areaIndex (1,2,5),true,(52869/500000)⟩, ⟨areaIndex (3,5,7),true,(297547/1000000)⟩, ⟨areaIndex (2,3,4),true,(13101/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[3, 216, 213],⟨areaIndex (2,3,4),true,(327537/1000000)⟩⟩, .regular ⟨.polynomial 25,[218, 216, 5],⟨areaIndex (2,4,5),true,(92277/250000)⟩⟩,
   .regular ⟨.polynomial 5,[241, 221, 3, 226, 208],⟨areaIndex (1,2,3),true,(105753/1000000)⟩⟩, .regular ⟨.polynomial 7,[241, 213, 233, 21, 5],⟨areaIndex (1,3,8),true,(131/1000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 214, 234, 9, 6],⟨areaIndex (2,3,8),true,(141577/1000000)⟩⟩, .regular ⟨.polynomial 26,[239, 219, 234, 5, 13],⟨areaIndex (0,3,5),true,(54569/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 234, 220, 23, 4, 18, 190],⟨areaIndex (0,4,7),true,(81449/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 223, 217, 20, 237, 224, 14],⟨areaIndex (0,7,8),true,(4339/40000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 224, 218, 6, 219, 225, 15],⟨areaIndex (5,7,8),true,(55943/500000)⟩⟩, .regular ⟨.polynomial 29,[219, 18, 230, 9, 5, 224, 15],⟨areaIndex (1,3,7),true,(66607/500000)⟩⟩,
   .regular ⟨.polynomial 34,[248, 225, 4, 236, 247, 15, 215],⟨areaIndex (0,2,7),true,(9401/100000)⟩⟩, .regular ⟨.polynomial 13,[250, 221, 8, 3, 12, 232, 219],⟨areaIndex (2,7,8),true,(1506/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(1506/15625)⟩, ⟨areaIndex (0,2,7),true,(9401/100000)⟩, ⟨areaIndex (1,3,7),true,(66607/500000)⟩,
   ⟨areaIndex (5,7,8),true,(55943/500000)⟩, ⟨areaIndex (0,7,8),true,(4339/40000)⟩, ⟨areaIndex (0,4,7),true,(81449/500000)⟩,
   ⟨areaIndex (0,3,5),true,(54569/500000)⟩, ⟨areaIndex (2,3,8),true,(141577/1000000)⟩, ⟨areaIndex (1,3,8),true,(131/1000)⟩,
   ⟨areaIndex (1,2,3),true,(105753/1000000)⟩, ⟨areaIndex (2,4,5),true,(92277/250000)⟩, ⟨areaIndex (2,3,4),true,(327537/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 14,[220, 242, 8],⟨areaIndex (0,1,8),false,(656479/1000000)⟩⟩, .regular ⟨.polynomial 15,[188, 5, 234],⟨areaIndex (0,1,8),true,(356099/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 231],⟨areaIndex (0,2,4),true,(87477/250000)⟩⟩, .regular ⟨.polynomial 35,[245, 7, 225],⟨areaIndex (0,3,7),true,(11779/40000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 232, 229],⟨areaIndex (2,3,4),true,(327577/1000000)⟩⟩, .regular ⟨.polynomial 32,[228, 227, 8],⟨areaIndex (3,5,7),true,(148943/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(105753/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(672423/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(157723/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[229, 17, 251, 7, 255, 2, 205],⟨areaIndex (2,5,8),false,(325623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 243, 14, 197, 23, 19, 17],⟨areaIndex (2,3,7),true,(24729/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[230, 0, 7, 12, 252, 21, 237],⟨areaIndex (4,5,7),true,(36681/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(36681/200000)⟩, ⟨areaIndex (2,3,7),true,(24729/125000)⟩, ⟨areaIndex (2,5,8),false,(325623/500000)⟩,
   ⟨areaIndex (2,3,4),false,(157723/250000)⟩, ⟨areaIndex (2,4,5),false,(672423/1000000)⟩, ⟨areaIndex (1,2,5),true,(105753/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(148943/500000)⟩, ⟨areaIndex (2,3,4),true,(327577/1000000)⟩, ⟨areaIndex (0,3,7),true,(11779/40000)⟩,
   ⟨areaIndex (0,2,4),true,(87477/250000)⟩, ⟨areaIndex (0,1,8),true,(356099/1000000)⟩, ⟨areaIndex (0,1,8),false,(656479/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 234, 16, 254, 25, 1],⟨areaIndex (2,3,8),true,(8849/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[209, 7, 240, 2, 232, 19],⟨areaIndex (0,3,7),false,(293587/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 236],⟨areaIndex (0,2,3),true,(348117/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 237],⟨areaIndex (2,3,5),true,(348117/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 244, 241],⟨areaIndex (2,3,4),true,(10237/31250)⟩⟩, .regular ⟨.polynomial 25,[246, 244, 5],⟨areaIndex (2,4,5),true,(73881/200000)⟩⟩,
   .regular ⟨.polynomial 5,[269, 249, 3, 254, 236],⟨areaIndex (1,2,3),true,(105761/1000000)⟩⟩, .regular ⟨.polynomial 7,[269, 241, 261, 21, 5],⟨areaIndex (1,3,8),true,(65509/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 242, 262, 9, 6],⟨areaIndex (2,3,8),true,(141607/1000000)⟩⟩, .regular ⟨.polynomial 26,[267, 247, 262, 5, 13],⟨areaIndex (0,3,5),true,(21831/200000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 262, 248, 23, 4, 18, 218],⟨areaIndex (0,4,7),true,(81581/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 251, 245, 20, 265, 252, 14],⟨areaIndex (0,7,8),true,(108697/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(108697/1000000)⟩, ⟨areaIndex (0,4,7),true,(81581/500000)⟩, ⟨areaIndex (0,3,5),true,(21831/200000)⟩,
   ⟨areaIndex (2,3,8),true,(141607/1000000)⟩, ⟨areaIndex (1,3,8),true,(65509/500000)⟩, ⟨areaIndex (1,2,3),true,(105761/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(73881/200000)⟩, ⟨areaIndex (2,3,4),true,(10237/31250)⟩, ⟨areaIndex (2,3,5),true,(348117/500000)⟩,
   ⟨areaIndex (0,2,3),true,(348117/500000)⟩, ⟨areaIndex (0,3,7),false,(293587/500000)⟩, ⟨areaIndex (2,3,8),true,(8849/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[18, 252, 246, 6, 247, 253, 15],⟨areaIndex (5,7,8),true,(56037/500000)⟩⟩, .regular ⟨.polynomial 29,[247, 18, 258, 9, 5, 252, 15],⟨areaIndex (1,3,7),true,(33309/250000)⟩⟩,
   .regular ⟨.polynomial 34,[276, 253, 4, 264, 275, 15, 243],⟨areaIndex (0,2,7),true,(18803/200000)⟩⟩, .regular ⟨.polynomial 13,[278, 249, 8, 3, 12, 260, 247],⟨areaIndex (2,7,8),true,(48209/500000)⟩⟩,
   .regular ⟨.polynomial 14,[248, 270, 8],⟨areaIndex (0,1,8),false,(656461/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 6, 258],⟨areaIndex (0,2,4),true,(350177/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[272, 6, 252],⟨areaIndex (0,3,7),true,(294697/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 259, 256],⟨areaIndex (2,3,4),true,(327607/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[255, 254, 7],⟨areaIndex (3,5,7),true,(149037/500000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,2,5),true,(105761/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(672393/1000000)⟩⟩, .regular ⟨.polynomial 20,[17],⟨areaIndex (2,3,4),false,(126119/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(126119/200000)⟩, ⟨areaIndex (2,4,5),false,(672393/1000000)⟩, ⟨areaIndex (1,2,5),true,(105761/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(149037/500000)⟩, ⟨areaIndex (2,3,4),true,(327607/1000000)⟩, ⟨areaIndex (0,3,7),true,(294697/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(350177/1000000)⟩, ⟨areaIndex (0,1,8),false,(656461/1000000)⟩, ⟨areaIndex (2,7,8),true,(48209/500000)⟩,
   ⟨areaIndex (0,2,7),true,(18803/200000)⟩, ⟨areaIndex (1,3,7),true,(33309/250000)⟩, ⟨areaIndex (5,7,8),true,(56037/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[7, 269, 12, 223, 21, 17, 15],⟨areaIndex (2,3,7),true,(39571/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[256, 0, 6, 10, 278, 19, 263],⟨areaIndex (4,5,7),true,(18357/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[234, 5, 265, 1, 257, 16],⟨areaIndex (0,3,7),false,(117429/200000)⟩⟩, .regular ⟨.polynomial 21,[11, 261],⟨areaIndex (0,2,3),true,(174067/250000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 262],⟨areaIndex (2,3,5),true,(174067/250000)⟩⟩, .regular ⟨.polynomial 25,[270, 268, 3],⟨areaIndex (2,4,5),true,(36957/100000)⟩⟩,
   .regular ⟨.polynomial 5,[293, 273, 2, 278, 260],⟨areaIndex (1,2,3),true,(52883/500000)⟩⟩, .regular ⟨.polynomial 7,[293, 265, 285, 17, 4],⟨areaIndex (1,3,8),true,(32757/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 266, 286, 7, 5],⟨areaIndex (2,3,8),true,(141623/1000000)⟩⟩, .regular ⟨.polynomial 26,[291, 271, 286, 4, 10],⟨areaIndex (0,3,5),true,(21833/200000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 15, 273, 296, 284, 0, 265],⟨areaIndex (1,5,7),true,(117707/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 275, 269, 17, 289, 276, 11],⟨areaIndex (0,7,8),true,(108821/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(108821/1000000)⟩, ⟨areaIndex (1,5,7),true,(117707/1000000)⟩, ⟨areaIndex (0,3,5),true,(21833/200000)⟩,
   ⟨areaIndex (2,3,8),true,(141623/1000000)⟩, ⟨areaIndex (1,3,8),true,(32757/250000)⟩, ⟨areaIndex (1,2,3),true,(52883/500000)⟩,
   ⟨areaIndex (2,4,5),true,(36957/100000)⟩, ⟨areaIndex (2,3,5),true,(174067/250000)⟩, ⟨areaIndex (0,2,3),true,(174067/250000)⟩,
   ⟨areaIndex (0,3,7),false,(117429/200000)⟩, ⟨areaIndex (4,5,7),true,(18357/100000)⟩, ⟨areaIndex (2,3,7),true,(39571/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[15, 276, 270, 6, 271, 277, 12],⟨areaIndex (5,7,8),true,(112179/1000000)⟩⟩, .regular ⟨.polynomial 14,[269, 291, 5],⟨areaIndex (0,1,8),false,(656451/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[237, 2, 283],⟨areaIndex (0,1,8),true,(71289/200000)⟩⟩, .regular ⟨.polynomial 35,[293, 3, 273],⟨areaIndex (0,3,7),true,(294821/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 285, 3],⟨areaIndex (1,5,8),true,(161443/500000)⟩⟩, .regular ⟨.polynomial 32,[276, 275, 4],⟨areaIndex (3,5,7),true,(298179/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (1,2,5),true,(52883/500000)⟩⟩, .regular ⟨.polynomial 19,[14],⟨areaIndex (3,4,5),false,(75933/250000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (2,3,4),false,(63043/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[7, 290, 9, 244, 17, 14, 12],⟨areaIndex (2,3,7),true,(49467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[254, 4, 285, 0, 1, 2],⟨areaIndex (3,4,7),false,(247259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[255, 5, 286, 1, 255],⟨areaIndex (3,5,7),false,(154033/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(154033/250000)⟩, ⟨areaIndex (3,4,7),false,(247259/500000)⟩, ⟨areaIndex (2,3,7),true,(49467/250000)⟩,
   ⟨areaIndex (2,3,4),false,(63043/100000)⟩, ⟨areaIndex (3,4,5),false,(75933/250000)⟩, ⟨areaIndex (1,2,5),true,(52883/500000)⟩,
   ⟨areaIndex (3,5,7),true,(298179/1000000)⟩, ⟨areaIndex (1,5,8),true,(161443/500000)⟩, ⟨areaIndex (0,3,7),true,(294821/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(71289/200000)⟩, ⟨areaIndex (0,1,8),false,(656451/1000000)⟩, ⟨areaIndex (5,7,8),true,(112179/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 281, 282, 285, 14, 301, 300],⟨areaIndex (0,5,8),true,(2401/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 12, 283, 284, 18, 6, 299],⟨areaIndex (1,2,8),true,(97251/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(97251/1000000)⟩, ⟨areaIndex (0,5,8),true,(2401/25000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(71289/200000)⟩,
   ⟨areaIndex (0,2,3),true,(174067/250000)⟩, ⟨areaIndex (0,3,7),true,(294821/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(2401/25000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(97251/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(117707/1000000)⟩, ⟨areaIndex (1,5,8),true,(161443/500000)⟩, ⟨areaIndex (2,3,7),true,(49467/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpStage0
