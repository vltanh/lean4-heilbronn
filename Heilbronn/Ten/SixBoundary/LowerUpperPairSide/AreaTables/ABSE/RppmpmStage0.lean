module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((88717/200000),(907/1000)), ((105659/1000000),(881867/1000000)), ((88717/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(322787/500000)), ((119811/1000000),(9507/12500)), ((90037/500000),(907/1000)), ((4883/40000),(781161/1000000)), ((557493/1000000),(1)), ((119813/1000000),(595043/1000000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(212338999/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,9),false,(204051593643/250000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212338999/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (204051593643/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 1 2 3 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 2 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 5 0 3 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 9 0 1 3 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,1,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,3,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,7,9)

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,1,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,2,9) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,9) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 0 2 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 1 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,1,3) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 5 1 3 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 7 0 1 2 3

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 38, 32],⟨areaIndex (1,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[38, 28, 36, 32, 6],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 18, 39, 26, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[36, 25, 1, 26, 11],⟨areaIndex (3,5,7),true,(132241/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 16, 2, 25, 3],⟨areaIndex (0,3,8),true,(27599/250000)⟩⟩, .regular ⟨.polynomial 5,[28, 17, 26, 1, 4],⟨areaIndex (3,5,8),true,(27661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 47, 20, 46, 23, 45, 7],⟨areaIndex (0,1,7),true,(10647/100000)⟩⟩, .regular ⟨.polynomial 7,[43, 29, 21, 47, 36, 4, 10],⟨areaIndex (0,2,7),true,(25323/250000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 44, 35, 26, 39, 22, 8],⟨areaIndex (0,3,7),true,(137087/1000000)⟩⟩, .regular ⟨.polynomial 9,[31, 43, 0, 33, 2, 25, 17],⟨areaIndex (2,7,9),true,(114133/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 3, 1],⟨areaIndex (1,3,7),false,(318461/500000)⟩⟩, .regular ⟨.polynomial 11,[19, 6, 32],⟨areaIndex (0,1,8),false,(677083/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(677083/1000000)⟩, ⟨areaIndex (1,3,7),false,(318461/500000)⟩, ⟨areaIndex (2,7,9),true,(114133/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(137087/1000000)⟩, ⟨areaIndex (0,2,7),true,(25323/250000)⟩, ⟨areaIndex (0,1,7),true,(10647/100000)⟩,
   ⟨areaIndex (3,5,8),true,(27661/250000)⟩, ⟨areaIndex (0,3,8),true,(27599/250000)⟩, ⟨areaIndex (3,5,7),true,(132241/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(130387/1000000)⟩, ⟨areaIndex (1,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 39, 2],⟨areaIndex (0,2,9),true,(12337/40000)⟩⟩, .support 13 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [24, 2] ⟨areaIndex (1,3,9),true,(52647/500000)⟩,
   .regular ⟨.polynomial 14,[11],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 15,[28],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 16,[35],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[25, 39, 8, 10, 4, 41, 33],⟨areaIndex (2,7,9),true,(80631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[6, 38, 46, 11, 51, 41, 12],⟨areaIndex (3,5,7),true,(44581/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[24, 1, 46, 11, 27, 16, 5],⟨areaIndex (1,3,7),false,(1889/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[0, 32, 40, 41, 60, 11],⟨areaIndex (0,3,8),true,(127863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 2, 35, 38, 62, 61, 60],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.polynomial 0,[30, 0, 13],⟨areaIndex (1,3,7),false,(18399/31250)⟩⟩, .regular ⟨.polynomial 17,[1, 51, 43],⟨areaIndex (0,1,8),true,(21289/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(21289/62500)⟩, ⟨areaIndex (1,3,7),false,(18399/31250)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩,
   ⟨areaIndex (0,3,8),true,(127863/1000000)⟩, ⟨areaIndex (1,3,7),false,(1889/3125)⟩, ⟨areaIndex (3,5,7),true,(44581/250000)⟩,
   ⟨areaIndex (2,7,9),true,(80631/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,3,9),true,(52647/500000)⟩, ⟨areaIndex (0,2,9),true,(12337/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 18,[16, 51, 6],⟨areaIndex (0,2,9),true,(177777/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 51, 35],⟨areaIndex (0,3,9),true,(313863/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[63, 53, 18, 0, 31],⟨areaIndex (0,3,7),true,(138809/1000000)⟩⟩, .regular ⟨.polynomial 4,[67, 39, 0, 48, 4],⟨areaIndex (0,3,8),true,(131547/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[51, 40, 49, 9, 5],⟨areaIndex (3,5,8),true,(137789/1000000)⟩⟩, .regular ⟨.polynomial 20,[65, 42, 59, 47, 12],⟨areaIndex (0,3,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 8, 4, 55, 5, 52, 36],⟨areaIndex (1,7,9),true,(19843/125000)⟩⟩, .regular ⟨.polynomial 8,[42, 67, 58, 49, 5, 45, 31],⟨areaIndex (0,3,7),true,(17613/125000)⟩⟩,
   .regular ⟨.polynomial 22,[55, 60, 2, 52, 71, 44, 40],⟨areaIndex (5,7,8),true,(11731/125000)⟩⟩, .regular ⟨.polynomial 23,[56, 60, 3, 2, 72, 44, 41],⟨areaIndex (5,7,9),true,(60537/500000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 12, 2],⟨areaIndex (1,3,7),false,(584951/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 7, 56],⟨areaIndex (0,1,8),false,(163983/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(163983/250000)⟩, ⟨areaIndex (1,3,7),false,(584951/1000000)⟩, ⟨areaIndex (5,7,9),true,(60537/500000)⟩,
   ⟨areaIndex (5,7,8),true,(11731/125000)⟩, ⟨areaIndex (0,3,7),true,(17613/125000)⟩, ⟨areaIndex (1,7,9),true,(19843/125000)⟩,
   ⟨areaIndex (0,3,5),true,(101513/1000000)⟩, ⟨areaIndex (3,5,8),true,(137789/1000000)⟩, ⟨areaIndex (0,3,8),true,(131547/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(138809/1000000)⟩, ⟨areaIndex (0,3,9),true,(313863/1000000)⟩, ⟨areaIndex (0,2,9),true,(177777/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 13 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [47, 1] ⟨areaIndex (1,3,9),true,(119467/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[45, 59, 5, 15, 12, 61, 53],⟨areaIndex (2,7,9),true,(44049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[2, 58, 66, 16, 8, 61, 9],⟨areaIndex (3,5,7),true,(48517/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[46, 8, 66, 17, 43, 41],⟨areaIndex (3,7,9),false,(78573/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[5, 52, 60, 61, 80, 8],⟨areaIndex (0,3,8),true,(132739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[6, 53, 61, 62, 64, 2],⟨areaIndex (3,5,8),true,(141191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[2, 51, 52, 54, 39, 67, 66],⟨areaIndex (1,2,8),true,(94843/1000000)⟩⟩, .regular ⟨.polynomial 24,[51, 2, 64],⟨areaIndex (0,1,8),false,(32737/50000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 71, 6],⟨areaIndex (0,2,9),true,(46311/125000)⟩⟩, .regular ⟨.polynomial 19,[4, 71, 55],⟨areaIndex (0,3,9),true,(318739/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[60, 8, 12],⟨areaIndex (2,5,9),true,(39027/100000)⟩⟩, .regular ⟨.polynomial 8,[58, 83, 74, 65, 1, 61, 47],⟨areaIndex (0,3,7),true,(70719/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(70719/500000)⟩, ⟨areaIndex (2,5,9),true,(39027/100000)⟩, ⟨areaIndex (0,3,9),true,(318739/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(46311/125000)⟩, ⟨areaIndex (0,1,8),false,(32737/50000)⟩, ⟨areaIndex (1,2,8),true,(94843/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(141191/1000000)⟩, ⟨areaIndex (0,3,8),true,(132739/1000000)⟩, ⟨areaIndex (3,7,9),false,(78573/125000)⟩,
   ⟨areaIndex (3,5,7),true,(48517/250000)⟩, ⟨areaIndex (2,7,9),true,(44049/250000)⟩, ⟨areaIndex (1,3,9),true,(119467/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[70, 1, 59, 33, 11, 62, 32],⟨areaIndex (1,7,9),true,(8237/50000)⟩⟩, .regular ⟨.polynomial 23,[72, 76, 19, 0, 88, 60, 57],⟨areaIndex (5,7,9),true,(24353/200000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 28, 2],⟨areaIndex (1,3,7),false,(584417/1000000)⟩⟩, .support 13 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [62, 0] ⟨areaIndex (1,3,9),true,(119613/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[60, 74, 4, 30, 7, 76, 68],⟨areaIndex (2,7,9),true,(2827/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[9, 73, 81, 31, 23, 76, 11],⟨areaIndex (3,5,7),true,(1219/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[3, 66, 74, 75, 94, 6],⟨areaIndex (0,3,8),true,(26589/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[4, 67, 75, 76, 78, 1],⟨areaIndex (3,5,8),true,(5659/40000)⟩⟩,
   .regular ⟨.polynomial 24,[64, 1, 77],⟨areaIndex (0,1,8),false,(327267/500000)⟩⟩, .regular ⟨.polynomial 18,[49, 84, 4],⟨areaIndex (0,2,9),true,(18761/50000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 84, 68],⟨areaIndex (0,3,9),true,(63789/200000)⟩⟩, .regular ⟨.polynomial 25,[73, 6, 9],⟨areaIndex (2,5,9),true,(395693/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(395693/1000000)⟩, ⟨areaIndex (0,3,9),true,(63789/200000)⟩, ⟨areaIndex (0,2,9),true,(18761/50000)⟩,
   ⟨areaIndex (0,1,8),false,(327267/500000)⟩, ⟨areaIndex (3,5,8),true,(5659/40000)⟩, ⟨areaIndex (0,3,8),true,(26589/200000)⟩,
   ⟨areaIndex (3,5,7),true,(1219/6250)⟩, ⟨areaIndex (2,7,9),true,(2827/15625)⟩, ⟨areaIndex (1,3,9),true,(119613/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(584417/1000000)⟩, ⟨areaIndex (5,7,9),true,(24353/200000)⟩, ⟨areaIndex (1,7,9),true,(8237/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[71, 96, 87, 78, 1, 74, 60],⟨areaIndex (0,3,7),true,(141461/1000000)⟩⟩, .regular ⟨.polynomial 26,[83, 1, 72, 46, 9, 75, 45],⟨areaIndex (1,7,9),true,(166423/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[85, 89, 32, 0, 101, 73, 70],⟨areaIndex (5,7,9),true,(121959/1000000)⟩⟩, .regular ⟨.polynomial 10,[71, 41, 2],⟨areaIndex (1,3,7),false,(292197/500000)⟩⟩,
   .support 13 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [75, 0] ⟨areaIndex (1,3,9),true,(119619/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[73, 87, 4, 43, 7, 89, 81],⟨areaIndex (2,7,9),true,(182427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[9, 86, 94, 44, 36, 89, 10],⟨areaIndex (3,5,7),true,(195137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[3, 79, 87, 88, 107, 6],⟨areaIndex (0,3,8),true,(66477/500000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 95, 2],⟨areaIndex (0,2,9),true,(376719/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 95, 79],⟨areaIndex (0,3,9),true,(159477/500000)⟩⟩,
   .regular ⟨.polynomial 25,[84, 4, 7],⟨areaIndex (2,5,9),true,(198693/500000)⟩⟩, .regular ⟨.polynomial 8,[82, 107, 98, 89, 1, 85, 71],⟨areaIndex (0,3,7),true,(70731/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(70731/500000)⟩, ⟨areaIndex (2,5,9),true,(198693/500000)⟩, ⟨areaIndex (0,3,9),true,(159477/500000)⟩,
   ⟨areaIndex (0,2,9),true,(376719/1000000)⟩, ⟨areaIndex (0,3,8),true,(66477/500000)⟩, ⟨areaIndex (3,5,7),true,(195137/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(182427/1000000)⟩, ⟨areaIndex (1,3,9),true,(119619/1000000)⟩, ⟨areaIndex (1,3,7),false,(292197/500000)⟩,
   ⟨areaIndex (5,7,9),true,(121959/1000000)⟩, ⟨areaIndex (1,7,9),true,(166423/1000000)⟩, ⟨areaIndex (0,3,7),true,(141461/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[94, 1, 83, 57, 7, 86, 56],⟨areaIndex (1,7,9),true,(33389/200000)⟩⟩, .regular ⟨.polynomial 27,[114, 6, 70, 102, 113, 87, 79],⟨areaIndex (1,5,7),true,(1607/15625)⟩⟩,
   .regular ⟨.polynomial 23,[97, 101, 44, 1, 113, 85, 82],⟨areaIndex (5,7,9),true,(6101/50000)⟩⟩, .regular ⟨.polynomial 10,[83, 53, 3],⟨areaIndex (1,3,7),false,(584393/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 96, 43],⟨areaIndex (1,5,8),true,(9053/31250)⟩⟩, .support 13 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [88, 1] ⟨areaIndex (1,3,9),true,(5981/50000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[86, 100, 6, 56, 9, 102, 94],⟨areaIndex (2,7,9),true,(91451/500000)⟩⟩, .regular ⟨.polynomial 18,[71, 106, 0],⟨areaIndex (0,2,9),true,(188597/500000)⟩⟩,
   .regular ⟨.polynomial 25,[94, 1, 5],⟨areaIndex (2,5,9),true,(198961/500000)⟩⟩, .regular ⟨.polynomial 26,[103, 0, 92, 66, 3, 95, 65],⟨areaIndex (1,7,9),true,(16711/100000)⟩⟩,
   .regular ⟨.polynomial 23,[105, 109, 52, 0, 121, 93, 90],⟨areaIndex (5,7,9),true,(122039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[91, 105, 11, 61, 3, 107, 99],⟨areaIndex (2,7,9),true,(183053/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(183053/1000000)⟩, ⟨areaIndex (5,7,9),true,(122039/1000000)⟩, ⟨areaIndex (1,7,9),true,(16711/100000)⟩,
   ⟨areaIndex (2,5,9),true,(198961/500000)⟩, ⟨areaIndex (0,2,9),true,(188597/500000)⟩, ⟨areaIndex (2,7,9),true,(91451/500000)⟩,
   ⟨areaIndex (1,3,9),true,(5981/50000)⟩, ⟨areaIndex (1,5,8),true,(9053/31250)⟩, ⟨areaIndex (1,3,7),false,(584393/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(6101/50000)⟩, ⟨areaIndex (1,5,7),true,(1607/15625)⟩, ⟨areaIndex (1,7,9),true,(33389/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[76, 111, 0],⟨areaIndex (0,2,9),true,(75469/200000)⟩⟩, .regular ⟨.polynomial 25,[99, 1, 2],⟨areaIndex (2,5,9),true,(99523/250000)⟩⟩,
   .regular ⟨.polynomial 26,[108, 0, 97, 71, 8, 100, 70],⟨areaIndex (1,7,9),true,(83581/500000)⟩⟩, .regular ⟨.polynomial 23,[110, 114, 57, 0, 126, 98, 95],⟨areaIndex (5,7,9),true,(24409/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[96, 110, 16, 66, 3, 112, 104],⟨areaIndex (2,7,9),true,(183101/1000000)⟩⟩, .regular ⟨.polynomial 18,[81, 116, 0],⟨areaIndex (0,2,9),true,(377393/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[104, 1, 2],⟨areaIndex (2,5,9),true,(199073/500000)⟩⟩, .regular ⟨.polynomial 26,[113, 0, 102, 76, 13, 105, 75],⟨areaIndex (1,7,9),true,(83589/500000)⟩⟩,
   .regular ⟨.polynomial 23,[115, 119, 62, 0, 131, 103, 100],⟨areaIndex (5,7,9),true,(122047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[101, 115, 21, 71, 3, 117, 109],⟨areaIndex (2,7,9),true,(45779/250000)⟩⟩,
   .regular ⟨.polynomial 18,[86, 121, 0],⟨areaIndex (0,2,9),true,(5897/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[103, 117, 23, 73, 0, 119, 111],⟨areaIndex (2,7,9),true,(183121/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(183121/1000000)⟩, ⟨areaIndex (0,2,9),true,(5897/15625)⟩, ⟨areaIndex (2,7,9),true,(45779/250000)⟩,
   ⟨areaIndex (5,7,9),true,(122047/1000000)⟩, ⟨areaIndex (1,7,9),true,(83589/500000)⟩, ⟨areaIndex (2,5,9),true,(199073/500000)⟩,
   ⟨areaIndex (0,2,9),true,(377393/1000000)⟩, ⟨areaIndex (2,7,9),true,(183101/1000000)⟩, ⟨areaIndex (5,7,9),true,(24409/200000)⟩,
   ⟨areaIndex (1,7,9),true,(83581/500000)⟩, ⟨areaIndex (2,5,9),true,(99523/250000)⟩, ⟨areaIndex (0,2,9),true,(75469/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[110, 0, 3],⟨areaIndex (2,5,9),true,(49771/125000)⟩⟩, .regular ⟨.polynomial 26,[119, 0, 108, 82, 19, 111, 81],⟨areaIndex (1,7,9),true,(33437/200000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 125, 0],⟨areaIndex (0,1,9),true,(414809/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(414809/1000000)⟩, ⟨areaIndex (1,7,9),true,(33437/200000)⟩, ⟨areaIndex (2,5,9),true,(49771/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(21289/62500)⟩,
   ⟨areaIndex (0,1,9),true,(414809/1000000)⟩, ⟨areaIndex (0,3,7),true,(70731/500000)⟩, ⟨areaIndex (0,3,8),true,(66477/500000)⟩,
   ⟨areaIndex (0,3,9),true,(159477/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(94843/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(9053/31250)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmStage0
