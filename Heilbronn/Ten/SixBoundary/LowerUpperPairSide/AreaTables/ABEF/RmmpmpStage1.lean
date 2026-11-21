module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((93/250),(440339/500000)), ((449681/1000000),(907/1000)), ((75939/500000),(440339/500000)), ((545333/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((159843/1000000),(191729/250000)), ((127601/1000000),(597107/1000000)), ((307991/1000000),(907/1000)), ((66717/500000),(807987/1000000)), ((112577/200000),(1)), ((127601/1000000),(119149/157000))]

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
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492937673/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
  [.regular ⟨.polynomial 0,[4, 31, 18],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 26, 18],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 27, 17],⟨areaIndex (0,2,8),false,(142657/200000)⟩⟩, .regular ⟨.polynomial 3,[37, 29, 36, 31, 6],⟨areaIndex (0,1,7),true,(100623/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 20, 0, 21, 2],⟨areaIndex (1,3,7),true,(10641/100000)⟩⟩, .regular ⟨.polynomial 5,[39, 19, 35, 24, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 1, 32, 0, 10],⟨areaIndex (2,3,7),true,(117291/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 12, 32, 2, 6],⟨areaIndex (1,3,8),true,(21437/200000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 13, 33, 1, 7],⟨areaIndex (2,3,8),true,(54321/500000)⟩⟩, .regular ⟨.polynomial 9,[16, 43, 19, 42, 2, 41, 9],⟨areaIndex (0,1,7),true,(10503/100000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 44, 26, 40, 2, 38, 7],⟨areaIndex (1,3,7),true,(58293/500000)⟩⟩, .regular ⟨.polynomial 11,[41, 27, 37, 31, 39, 3, 9],⟨areaIndex (2,3,7),true,(144651/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(144651/1000000)⟩, ⟨areaIndex (1,3,7),true,(58293/500000)⟩, ⟨areaIndex (0,1,7),true,(10503/100000)⟩,
   ⟨areaIndex (2,3,8),true,(54321/500000)⟩, ⟨areaIndex (1,3,8),true,(21437/200000)⟩, ⟨areaIndex (2,3,7),true,(117291/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (1,3,7),true,(10641/100000)⟩, ⟨areaIndex (0,1,7),true,(100623/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(142657/200000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 36, 38, 25, 40, 21, 15],⟨areaIndex (4,5,7),true,(22227/200000)⟩⟩, .regular ⟨.polynomial 13,[47, 18, 7, 35, 43, 29, 17],⟨areaIndex (2,7,8),true,(18853/200000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 39, 6],⟨areaIndex (0,1,8),false,(340147/500000)⟩⟩, .regular ⟨.polynomial 15,[5, 37, 31],⟨areaIndex (0,1,8),true,(29103/100000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 27, 24],⟨areaIndex (2,3,4),true,(147321/500000)⟩⟩, .regular ⟨.polynomial 17,[29, 27, 4],⟨areaIndex (2,4,5),true,(59427/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 19,[28],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(352679/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(140573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[26, 14, 47, 6, 51, 3, 2],⟨areaIndex (2,5,8),false,(27133/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 39, 45, 13, 53, 17, 14],⟨areaIndex (2,3,7),true,(186409/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(186409/1000000)⟩, ⟨areaIndex (2,5,8),false,(27133/40000)⟩, ⟨areaIndex (2,3,4),false,(140573/200000)⟩,
   ⟨areaIndex (2,4,5),false,(352679/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (2,4,5),true,(59427/200000)⟩, ⟨areaIndex (2,3,4),true,(147321/500000)⟩, ⟨areaIndex (0,1,8),true,(29103/100000)⟩,
   ⟨areaIndex (0,1,8),false,(340147/500000)⟩, ⟨areaIndex (2,7,8),true,(18853/200000)⟩, ⟨areaIndex (4,5,7),true,(22227/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,3, false⟩,[27, 0, 50, 52, 27],⟨areaIndex (0,3,7),false,(154969/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[28, 1, 51, 53, 49, 7, 34],⟨areaIndex (4,5,7),true,(39083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[1, 31, 48, 51, 59, 15],⟨areaIndex (1,3,8),true,(30403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[2, 32, 49, 52, 57, 3],⟨areaIndex (2,3,8),true,(132087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 35, 38, 4, 62, 61, 60],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[9, 36, 39, 5, 32, 56],⟨areaIndex (0,3,7),false,(603139/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 35],⟨areaIndex (0,2,3),true,(138823/200000)⟩⟩, .regular ⟨.polynomial 22,[17, 36],⟨areaIndex (2,3,5),true,(138823/200000)⟩⟩,
   .regular ⟨.polynomial 1,[36, 57, 5],⟨areaIndex (0,1,8),false,(665867/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 55, 49],⟨areaIndex (0,1,8),true,(21289/62500)⟩⟩,
   .regular ⟨.polynomial 24,[6, 45, 42],⟨areaIndex (2,3,4),true,(318087/1000000)⟩⟩, .regular ⟨.polynomial 25,[47, 45, 9],⟨areaIndex (2,4,5),true,(85583/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(85583/250000)⟩, ⟨areaIndex (2,3,4),true,(318087/1000000)⟩, ⟨areaIndex (0,1,8),true,(21289/62500)⟩,
   ⟨areaIndex (0,1,8),false,(665867/1000000)⟩, ⟨areaIndex (2,3,5),true,(138823/200000)⟩, ⟨areaIndex (0,2,3),true,(138823/200000)⟩,
   ⟨areaIndex (0,3,7),false,(603139/1000000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (2,3,8),true,(132087/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(30403/250000)⟩, ⟨areaIndex (4,5,7),true,(39083/250000)⟩, ⟨areaIndex (0,3,7),false,(154969/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[69, 52, 7, 9, 3],⟨areaIndex (1,3,7),true,(125169/1000000)⟩⟩, .regular ⟨.polynomial 5,[71, 51, 6, 56, 39],⟨areaIndex (1,2,3),true,(105477/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[71, 43, 63, 1, 8],⟨areaIndex (1,3,8),true,(12631/100000)⟩⟩, .regular ⟨.polynomial 8,[8, 44, 64, 15, 9],⟨areaIndex (2,3,8),true,(13577/100000)⟩⟩,
   .regular ⟨.polynomial 26,[69, 49, 64, 8, 19],⟨areaIndex (0,3,5),true,(103779/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 64, 50, 69, 5, 67, 21],⟨areaIndex (0,4,7),true,(29491/200000)⟩⟩,
   .regular ⟨.polynomial 28,[49, 53, 47, 6, 48, 54, 20],⟨areaIndex (5,7,8),true,(94517/1000000)⟩⟩, .regular ⟨.polynomial 29,[48, 24, 59, 11, 4, 53, 20],⟨areaIndex (1,3,7),true,(126941/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 49, 6, 66, 13, 60, 48],⟨areaIndex (2,7,8),true,(94279/1000000)⟩⟩, .regular ⟨.polynomial 30,[49, 16, 1],⟨areaIndex (0,3,7),false,(299457/500000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 71, 7],⟨areaIndex (0,1,8),false,(661169/1000000)⟩⟩, .regular ⟨.polynomial 31,[75, 5, 59],⟨areaIndex (0,2,4),true,(66691/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(66691/200000)⟩, ⟨areaIndex (0,1,8),false,(661169/1000000)⟩, ⟨areaIndex (0,3,7),false,(299457/500000)⟩,
   ⟨areaIndex (2,7,8),true,(94279/1000000)⟩, ⟨areaIndex (1,3,7),true,(126941/1000000)⟩, ⟨areaIndex (5,7,8),true,(94517/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(29491/200000)⟩, ⟨areaIndex (0,3,5),true,(103779/1000000)⟩, ⟨areaIndex (2,3,8),true,(13577/100000)⟩,
   ⟨areaIndex (1,3,8),true,(12631/100000)⟩, ⟨areaIndex (1,2,3),true,(105477/1000000)⟩, ⟨areaIndex (1,3,7),true,(125169/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 16,[8, 59, 56],⟨areaIndex (2,3,4),true,(32177/100000)⟩⟩, .regular ⟨.polynomial 32,[55, 54, 6],⟨areaIndex (3,5,7),true,(280517/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12],⟨areaIndex (1,2,5),true,(105477/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(67823/100000)⟩⟩,
   .regular ⟨.polynomial 20,[16],⟨areaIndex (2,3,4),false,(164417/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[57, 14, 78, 19, 82, 2, 33],⟨areaIndex (2,5,8),false,(328301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,3, false⟩,[7, 70, 76, 25, 87, 15],⟨areaIndex (1,3,7),true,(127157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 71, 77, 26, 24, 17, 15],⟨areaIndex (2,3,7),true,(195359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[59, 0, 82, 84, 80, 20, 65],⟨areaIndex (4,5,7),true,(85177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[11, 62, 79, 82, 90, 2],⟨areaIndex (1,3,8),true,(12751/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[12, 63, 80, 83, 27, 2],⟨areaIndex (2,3,8),true,(69059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[39, 9, 69, 3, 62, 18],⟨areaIndex (0,3,7),false,(295513/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(295513/500000)⟩, ⟨areaIndex (2,3,8),true,(69059/500000)⟩, ⟨areaIndex (1,3,8),true,(12751/100000)⟩,
   ⟨areaIndex (4,5,7),true,(85177/500000)⟩, ⟨areaIndex (2,3,7),true,(195359/1000000)⟩, ⟨areaIndex (1,3,7),true,(127157/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(328301/500000)⟩, ⟨areaIndex (2,3,4),false,(164417/250000)⟩, ⟨areaIndex (2,4,5),false,(67823/100000)⟩,
   ⟨areaIndex (1,2,5),true,(105477/1000000)⟩, ⟨areaIndex (3,5,7),true,(280517/1000000)⟩, ⟨areaIndex (2,3,4),true,(32177/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[15, 65],⟨areaIndex (0,2,3),true,(694129/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 66],⟨areaIndex (2,3,5),true,(694129/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[66, 87, 4],⟨areaIndex (0,1,8),false,(659969/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 74, 71],⟨areaIndex (2,3,4),true,(162059/500000)⟩⟩,
   .regular ⟨.polynomial 25,[76, 74, 7],⟨areaIndex (2,4,5),true,(178177/500000)⟩⟩, .regular ⟨.polynomial 4,[98, 81, 36, 7, 2],⟨areaIndex (1,3,7),true,(127669/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[100, 80, 5, 85, 68],⟨areaIndex (1,2,3),true,(105479/1000000)⟩⟩, .regular ⟨.polynomial 7,[100, 72, 92, 1, 7],⟨areaIndex (1,3,8),true,(32323/250000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 73, 93, 12, 8],⟨areaIndex (2,3,8),true,(34991/250000)⟩⟩, .regular ⟨.polynomial 26,[98, 78, 93, 7, 17],⟨areaIndex (0,3,5),true,(26983/250000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 93, 79, 98, 5, 96, 50],⟨areaIndex (0,4,7),true,(76193/500000)⟩⟩, .regular ⟨.polynomial 33,[97, 82, 76, 23, 96, 83, 18],⟨areaIndex (0,7,8),true,(99757/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(99757/1000000)⟩, ⟨areaIndex (0,4,7),true,(76193/500000)⟩, ⟨areaIndex (0,3,5),true,(26983/250000)⟩,
   ⟨areaIndex (2,3,8),true,(34991/250000)⟩, ⟨areaIndex (1,3,8),true,(32323/250000)⟩, ⟨areaIndex (1,2,3),true,(105479/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(127669/1000000)⟩, ⟨areaIndex (2,4,5),true,(178177/500000)⟩, ⟨areaIndex (2,3,4),true,(162059/500000)⟩,
   ⟨areaIndex (0,1,8),false,(659969/1000000)⟩, ⟨areaIndex (2,3,5),true,(694129/1000000)⟩, ⟨areaIndex (0,2,3),true,(694129/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[22, 83, 77, 7, 78, 84, 19],⟨areaIndex (5,7,8),true,(10321/100000)⟩⟩, .regular ⟨.polynomial 29,[78, 22, 89, 11, 5, 83, 19],⟨areaIndex (1,3,7),true,(131567/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[107, 84, 4, 95, 106, 18, 75],⟨areaIndex (0,2,7),true,(23519/250000)⟩⟩, .regular ⟨.polynomial 13,[109, 80, 8, 3, 14, 91, 79],⟨areaIndex (2,7,8),true,(9509/100000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 101, 8],⟨areaIndex (0,1,8),false,(658187/1000000)⟩⟩, .regular ⟨.polynomial 15,[48, 5, 93],⟨areaIndex (0,1,8),true,(347381/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 90],⟨areaIndex (0,2,4),true,(169731/500000)⟩⟩, .regular ⟨.polynomial 35,[104, 7, 84],⟨areaIndex (0,3,7),true,(285757/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 91, 88],⟨areaIndex (2,3,4),true,(81491/250000)⟩⟩, .regular ⟨.polynomial 32,[87, 86, 8],⟨areaIndex (3,5,7),true,(28921/100000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(105479/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(168509/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(168509/250000)⟩, ⟨areaIndex (1,2,5),true,(105479/1000000)⟩, ⟨areaIndex (3,5,7),true,(28921/100000)⟩,
   ⟨areaIndex (2,3,4),true,(81491/250000)⟩, ⟨areaIndex (0,3,7),true,(285757/1000000)⟩, ⟨areaIndex (0,2,4),true,(169731/500000)⟩,
   ⟨areaIndex (0,1,8),true,(347381/1000000)⟩, ⟨areaIndex (0,1,8),false,(658187/1000000)⟩, ⟨areaIndex (2,7,8),true,(9509/100000)⟩,
   ⟨areaIndex (0,2,7),true,(23519/250000)⟩, ⟨areaIndex (1,3,7),true,(131567/1000000)⟩, ⟨areaIndex (5,7,8),true,(10321/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[19],⟨areaIndex (2,3,4),false,(321823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[89, 17, 110, 7, 114, 2, 65],⟨areaIndex (2,5,8),false,(130643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 102, 14, 57, 25, 19, 17],⟨areaIndex (2,3,7),true,(98377/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[90, 0, 7, 12, 111, 22, 96],⟨areaIndex (4,5,7),true,(176683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[28, 93, 16, 113, 27, 1],⟨areaIndex (2,3,8),true,(140183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[69, 7, 99, 2, 92, 19],⟨areaIndex (0,3,7),false,(294291/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 95],⟨areaIndex (0,2,3),true,(34747/50000)⟩⟩, .regular ⟨.polynomial 22,[15, 96],⟨areaIndex (2,3,5),true,(34747/50000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 103, 100],⟨areaIndex (2,3,4),true,(326183/1000000)⟩⟩, .regular ⟨.polynomial 25,[105, 103, 5],⟨areaIndex (2,4,5),true,(362683/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[128, 108, 3, 113, 96],⟨areaIndex (1,2,3),true,(26397/250000)⟩⟩, .regular ⟨.polynomial 7,[128, 100, 120, 21, 5],⟨areaIndex (1,3,8),true,(26089/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(26089/200000)⟩, ⟨areaIndex (1,2,3),true,(26397/250000)⟩, ⟨areaIndex (2,4,5),true,(362683/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(326183/1000000)⟩, ⟨areaIndex (2,3,5),true,(34747/50000)⟩, ⟨areaIndex (0,2,3),true,(34747/50000)⟩,
   ⟨areaIndex (0,3,7),false,(294291/500000)⟩, ⟨areaIndex (2,3,8),true,(140183/1000000)⟩, ⟨areaIndex (4,5,7),true,(176683/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98377/500000)⟩, ⟨areaIndex (2,5,8),false,(130643/200000)⟩, ⟨areaIndex (2,3,4),false,(321823/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[5, 101, 121, 9, 6],⟨areaIndex (2,3,8),true,(140893/1000000)⟩⟩, .regular ⟨.polynomial 26,[126, 106, 121, 5, 13],⟨areaIndex (0,3,5),true,(21743/200000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 121, 107, 23, 4, 18, 78],⟨areaIndex (0,4,7),true,(157357/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 110, 104, 20, 124, 111, 14],⟨areaIndex (0,7,8),true,(4151/40000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 111, 105, 6, 106, 112, 15],⟨areaIndex (5,7,8),true,(107629/1000000)⟩⟩, .regular ⟨.polynomial 29,[106, 18, 117, 9, 5, 111, 15],⟨areaIndex (1,3,7),true,(132529/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[135, 112, 4, 123, 134, 15, 103],⟨areaIndex (0,2,7),true,(47141/500000)⟩⟩, .regular ⟨.polynomial 13,[137, 108, 8, 3, 12, 119, 107],⟨areaIndex (2,7,8),true,(9567/100000)⟩⟩,
   .regular ⟨.polynomial 14,[108, 129, 8],⟨areaIndex (0,1,8),false,(328517/500000)⟩⟩, .regular ⟨.polynomial 15,[76, 5, 121],⟨areaIndex (0,1,8),true,(351399/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 118],⟨areaIndex (0,2,4),true,(344639/1000000)⟩⟩, .regular ⟨.polynomial 35,[132, 7, 112],⟨areaIndex (0,3,7),true,(11591/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(11591/40000)⟩, ⟨areaIndex (0,2,4),true,(344639/1000000)⟩, ⟨areaIndex (0,1,8),true,(351399/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(328517/500000)⟩, ⟨areaIndex (2,7,8),true,(9567/100000)⟩, ⟨areaIndex (0,2,7),true,(47141/500000)⟩,
   ⟨areaIndex (1,3,7),true,(132529/1000000)⟩, ⟨areaIndex (5,7,8),true,(107629/1000000)⟩, ⟨areaIndex (0,7,8),true,(4151/40000)⟩,
   ⟨areaIndex (0,4,7),true,(157357/1000000)⟩, ⟨areaIndex (0,3,5),true,(21743/200000)⟩, ⟨areaIndex (2,3,8),true,(140893/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[11, 119, 116],⟨areaIndex (2,3,4),true,(326893/1000000)⟩⟩, .regular ⟨.polynomial 32,[115, 114, 8],⟨areaIndex (3,5,7),true,(293629/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(26397/250000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(673107/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(637317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[117, 17, 138, 7, 142, 2, 93],⟨areaIndex (2,5,8),false,(325947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 130, 14, 85, 23, 19, 17],⟨areaIndex (2,3,7),true,(49329/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[118, 0, 7, 12, 139, 21, 124],⟨areaIndex (4,5,7),true,(179899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 121, 16, 141, 25, 1],⟨areaIndex (2,3,8),true,(70491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[97, 7, 127, 2, 120, 19],⟨areaIndex (0,3,7),false,(146947/250000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 123],⟨areaIndex (0,2,3),true,(4347/6250)⟩⟩, .regular ⟨.polynomial 22,[15, 124],⟨areaIndex (2,3,5),true,(4347/6250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(4347/6250)⟩, ⟨areaIndex (0,2,3),true,(4347/6250)⟩, ⟨areaIndex (0,3,7),false,(146947/250000)⟩,
   ⟨areaIndex (2,3,8),true,(70491/500000)⟩, ⟨areaIndex (4,5,7),true,(179899/1000000)⟩, ⟨areaIndex (2,3,7),true,(49329/250000)⟩,
   ⟨areaIndex (2,5,8),false,(325947/500000)⟩, ⟨areaIndex (2,3,4),false,(637317/1000000)⟩, ⟨areaIndex (2,4,5),false,(673107/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(26397/250000)⟩, ⟨areaIndex (3,5,7),true,(293629/1000000)⟩, ⟨areaIndex (2,3,4),true,(326893/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[3, 131, 128],⟨areaIndex (2,3,4),true,(163491/500000)⟩⟩, .regular ⟨.polynomial 25,[133, 131, 5],⟨areaIndex (2,4,5),true,(365899/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[156, 136, 3, 141, 124],⟨areaIndex (1,2,3),true,(52833/500000)⟩⟩, .regular ⟨.polynomial 7,[156, 128, 148, 21, 5],⟨areaIndex (1,3,8),true,(130773/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 129, 149, 9, 6],⟨areaIndex (2,3,8),true,(8829/62500)⟩⟩, .regular ⟨.polynomial 26,[154, 134, 149, 5, 13],⟨areaIndex (0,3,5),true,(54473/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 149, 135, 23, 4, 18, 106],⟨areaIndex (0,4,7),true,(80047/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 138, 132, 20, 152, 139, 14],⟨areaIndex (0,7,8),true,(106147/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 139, 133, 6, 134, 140, 15],⟨areaIndex (5,7,8),true,(27453/250000)⟩⟩, .regular ⟨.polynomial 29,[134, 18, 145, 9, 5, 139, 15],⟨areaIndex (1,3,7),true,(132943/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[163, 140, 4, 151, 162, 15, 131],⟨areaIndex (0,2,7),true,(94357/1000000)⟩⟩, .regular ⟨.polynomial 13,[165, 136, 8, 3, 12, 147, 135],⟨areaIndex (2,7,8),true,(3841/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(3841/40000)⟩, ⟨areaIndex (0,2,7),true,(94357/1000000)⟩, ⟨areaIndex (1,3,7),true,(132943/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(27453/250000)⟩, ⟨areaIndex (0,7,8),true,(106147/1000000)⟩, ⟨areaIndex (0,4,7),true,(80047/500000)⟩,
   ⟨areaIndex (0,3,5),true,(54473/500000)⟩, ⟨areaIndex (2,3,8),true,(8829/62500)⟩, ⟨areaIndex (1,3,8),true,(130773/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52833/500000)⟩, ⟨areaIndex (2,4,5),true,(365899/1000000)⟩, ⟨areaIndex (2,3,4),true,(163491/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[136, 157, 8],⟨areaIndex (0,1,8),false,(328353/500000)⟩⟩, .regular ⟨.polynomial 15,[104, 5, 149],⟨areaIndex (0,1,8),true,(353771/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 146],⟨areaIndex (0,2,4),true,(347451/1000000)⟩⟩, .regular ⟨.polynomial 35,[160, 7, 140],⟨areaIndex (0,3,7),true,(292147/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 147, 144],⟨areaIndex (2,3,4),true,(10227/31250)⟩⟩, .regular ⟨.polynomial 32,[143, 142, 8],⟨areaIndex (3,5,7),true,(73953/250000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(52833/500000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(21023/31250)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(634101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[145, 17, 166, 7, 170, 2, 121],⟨areaIndex (2,5,8),false,(651513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 158, 14, 113, 23, 19, 17],⟨areaIndex (2,3,7),true,(9879/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[146, 0, 7, 12, 167, 21, 152],⟨areaIndex (4,5,7),true,(36331/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(36331/200000)⟩, ⟨areaIndex (2,3,7),true,(9879/50000)⟩, ⟨areaIndex (2,5,8),false,(651513/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(634101/1000000)⟩, ⟨areaIndex (2,4,5),false,(21023/31250)⟩, ⟨areaIndex (1,2,5),true,(52833/500000)⟩,
   ⟨areaIndex (3,5,7),true,(73953/250000)⟩, ⟨areaIndex (2,3,4),true,(10227/31250)⟩, ⟨areaIndex (0,3,7),true,(292147/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(347451/1000000)⟩, ⟨areaIndex (0,1,8),true,(353771/1000000)⟩, ⟨areaIndex (0,1,8),false,(328353/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 149, 16, 169, 25, 1],⟨areaIndex (2,3,8),true,(70653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[125, 7, 155, 2, 148, 19],⟨areaIndex (0,3,7),false,(146861/250000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 151],⟨areaIndex (0,2,3),true,(5567/8000)⟩⟩, .regular ⟨.polynomial 22,[15, 152],⟨areaIndex (2,3,5),true,(5567/8000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 159, 156],⟨areaIndex (2,3,4),true,(163653/500000)⟩⟩, .regular ⟨.polynomial 25,[161, 159, 5],⟨areaIndex (2,4,5),true,(73531/200000)⟩⟩,
   .regular ⟨.polynomial 5,[184, 164, 3, 169, 152],⟨areaIndex (1,2,3),true,(105713/1000000)⟩⟩, .regular ⟨.polynomial 7,[184, 156, 176, 21, 5],⟨areaIndex (1,3,8),true,(26183/200000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 157, 177, 9, 6],⟨areaIndex (2,3,8),true,(28289/200000)⟩⟩, .regular ⟨.polynomial 26,[182, 162, 177, 5, 13],⟨areaIndex (0,3,5),true,(21811/200000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 177, 163, 23, 4, 18, 134],⟨areaIndex (0,4,7),true,(80829/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 166, 160, 20, 180, 167, 14],⟨areaIndex (0,7,8),true,(21489/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(21489/200000)⟩, ⟨areaIndex (0,4,7),true,(80829/500000)⟩, ⟨areaIndex (0,3,5),true,(21811/200000)⟩,
   ⟨areaIndex (2,3,8),true,(28289/200000)⟩, ⟨areaIndex (1,3,8),true,(26183/200000)⟩, ⟨areaIndex (1,2,3),true,(105713/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(73531/200000)⟩, ⟨areaIndex (2,3,4),true,(163653/500000)⟩, ⟨areaIndex (2,3,5),true,(5567/8000)⟩,
   ⟨areaIndex (0,2,3),true,(5567/8000)⟩, ⟨areaIndex (0,3,7),false,(146861/250000)⟩, ⟨areaIndex (2,3,8),true,(70653/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[18, 167, 161, 6, 162, 168, 15],⟨areaIndex (5,7,8),true,(55473/500000)⟩⟩, .regular ⟨.polynomial 29,[162, 18, 173, 9, 5, 167, 15],⟨areaIndex (1,3,7),true,(133103/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[191, 168, 4, 179, 190, 15, 159],⟨areaIndex (0,2,7),true,(11799/125000)⟩⟩, .regular ⟨.polynomial 13,[193, 164, 8, 3, 12, 175, 163],⟨areaIndex (2,7,8),true,(3007/31250)⟩⟩,
   .regular ⟨.polynomial 14,[164, 185, 8],⟨areaIndex (0,1,8),false,(164141/250000)⟩⟩, .regular ⟨.polynomial 15,[132, 5, 177],⟨areaIndex (0,1,8),true,(355069/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 174],⟨areaIndex (0,2,4),true,(6981/20000)⟩⟩, .regular ⟨.polynomial 35,[188, 7, 168],⟨areaIndex (0,3,7),true,(58689/200000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 175, 172],⟨areaIndex (2,3,4),true,(65489/200000)⟩⟩, .regular ⟨.polynomial 32,[171, 170, 8],⟨areaIndex (3,5,7),true,(148473/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(105713/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(134511/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(134511/200000)⟩, ⟨areaIndex (1,2,5),true,(105713/1000000)⟩, ⟨areaIndex (3,5,7),true,(148473/500000)⟩,
   ⟨areaIndex (2,3,4),true,(65489/200000)⟩, ⟨areaIndex (0,3,7),true,(58689/200000)⟩, ⟨areaIndex (0,2,4),true,(6981/20000)⟩,
   ⟨areaIndex (0,1,8),true,(355069/1000000)⟩, ⟨areaIndex (0,1,8),false,(164141/250000)⟩, ⟨areaIndex (2,7,8),true,(3007/31250)⟩,
   ⟨areaIndex (0,2,7),true,(11799/125000)⟩, ⟨areaIndex (1,3,7),true,(133103/1000000)⟩, ⟨areaIndex (5,7,8),true,(55473/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(126469/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[173, 17, 194, 7, 198, 2, 149],⟨areaIndex (2,5,8),false,(651347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 186, 14, 141, 23, 19, 17],⟨areaIndex (2,3,7),true,(98861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[174, 0, 7, 12, 195, 21, 180],⟨areaIndex (4,5,7),true,(91311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 177, 16, 197, 25, 1],⟨areaIndex (2,3,8),true,(141467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[153, 7, 183, 2, 176, 19],⟨areaIndex (0,3,7),false,(293631/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 179],⟨areaIndex (0,2,3),true,(348037/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 180],⟨areaIndex (2,3,5),true,(348037/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 187, 184],⟨areaIndex (2,3,4),true,(327467/1000000)⟩⟩, .regular ⟨.polynomial 25,[189, 187, 5],⟨areaIndex (2,4,5),true,(184311/500000)⟩⟩,
   .regular ⟨.polynomial 5,[212, 192, 3, 197, 180],⟨areaIndex (1,2,3),true,(5287/50000)⟩⟩, .regular ⟨.polynomial 7,[212, 184, 204, 21, 5],⟨areaIndex (1,3,8),true,(130981/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(130981/1000000)⟩, ⟨areaIndex (1,2,3),true,(5287/50000)⟩, ⟨areaIndex (2,4,5),true,(184311/500000)⟩,
   ⟨areaIndex (2,3,4),true,(327467/1000000)⟩, ⟨areaIndex (2,3,5),true,(348037/500000)⟩, ⟨areaIndex (0,2,3),true,(348037/500000)⟩,
   ⟨areaIndex (0,3,7),false,(293631/500000)⟩, ⟨areaIndex (2,3,8),true,(141467/1000000)⟩, ⟨areaIndex (4,5,7),true,(91311/500000)⟩,
   ⟨areaIndex (2,3,7),true,(98861/500000)⟩, ⟨areaIndex (2,5,8),false,(651347/1000000)⟩, ⟨areaIndex (2,3,4),false,(126469/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 8,[5, 185, 205, 9, 6],⟨areaIndex (2,3,8),true,(141543/1000000)⟩⟩, .regular ⟨.polynomial 26,[210, 190, 205, 5, 13],⟨areaIndex (0,3,5),true,(13639/125000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 205, 191, 23, 4, 18, 162],⟨areaIndex (0,4,7),true,(162517/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 194, 188, 20, 208, 195, 14],⟨areaIndex (0,7,8),true,(10817/100000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 195, 189, 6, 190, 196, 15],⟨areaIndex (5,7,8),true,(111563/1000000)⟩⟩, .regular ⟨.polynomial 29,[190, 18, 201, 9, 5, 195, 15],⟨areaIndex (1,3,7),true,(133181/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[219, 196, 4, 207, 218, 15, 187],⟨areaIndex (0,2,7),true,(94411/1000000)⟩⟩, .regular ⟨.polynomial 13,[221, 192, 8, 3, 12, 203, 191],⟨areaIndex (2,7,8),true,(6021/62500)⟩⟩,
   .regular ⟨.polynomial 14,[192, 213, 8],⟨areaIndex (0,1,8),false,(328249/500000)⟩⟩, .regular ⟨.polynomial 15,[160, 5, 205],⟨areaIndex (0,1,8),true,(177897/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 202],⟨areaIndex (0,2,4),true,(43741/125000)⟩⟩, .regular ⟨.polynomial 35,[216, 7, 196],⟨areaIndex (0,3,7),true,(29417/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(29417/100000)⟩, ⟨areaIndex (0,2,4),true,(43741/125000)⟩, ⟨areaIndex (0,1,8),true,(177897/500000)⟩,
   ⟨areaIndex (0,1,8),false,(328249/500000)⟩, ⟨areaIndex (2,7,8),true,(6021/62500)⟩, ⟨areaIndex (0,2,7),true,(94411/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(133181/1000000)⟩, ⟨areaIndex (5,7,8),true,(111563/1000000)⟩, ⟨areaIndex (0,7,8),true,(10817/100000)⟩,
   ⟨areaIndex (0,4,7),true,(162517/1000000)⟩, ⟨areaIndex (0,3,5),true,(13639/125000)⟩, ⟨areaIndex (2,3,8),true,(141543/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[11, 203, 200],⟨areaIndex (2,3,4),true,(327543/1000000)⟩⟩, .regular ⟨.polynomial 32,[199, 198, 8],⟨areaIndex (3,5,7),true,(297563/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(5287/50000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(672457/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(315689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[201, 17, 222, 7, 226, 2, 177],⟨areaIndex (2,5,8),false,(651269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 214, 14, 169, 23, 19, 17],⟨areaIndex (2,3,7),true,(197799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[202, 0, 7, 12, 223, 21, 208],⟨areaIndex (4,5,7),true,(4579/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 205, 16, 225, 25, 1],⟨areaIndex (2,3,8),true,(28311/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[181, 7, 211, 2, 204, 19],⟨areaIndex (0,3,7),false,(146791/250000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 207],⟨areaIndex (0,2,3),true,(348093/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 208],⟨areaIndex (2,3,5),true,(348093/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(348093/500000)⟩, ⟨areaIndex (0,2,3),true,(348093/500000)⟩, ⟨areaIndex (0,3,7),false,(146791/250000)⟩,
   ⟨areaIndex (2,3,8),true,(28311/200000)⟩, ⟨areaIndex (4,5,7),true,(4579/25000)⟩, ⟨areaIndex (2,3,7),true,(197799/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(651269/1000000)⟩, ⟨areaIndex (2,3,4),false,(315689/500000)⟩, ⟨areaIndex (2,4,5),false,(672457/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5287/50000)⟩, ⟨areaIndex (3,5,7),true,(297563/1000000)⟩, ⟨areaIndex (2,3,4),true,(327543/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[3, 215, 212],⟨areaIndex (2,3,4),true,(65511/200000)⟩⟩, .regular ⟨.polynomial 25,[217, 215, 5],⟨areaIndex (2,4,5),true,(9229/25000)⟩⟩,
   .regular ⟨.polynomial 5,[240, 220, 3, 225, 208],⟨areaIndex (1,2,3),true,(21151/200000)⟩⟩, .regular ⟨.polynomial 7,[240, 212, 232, 21, 5],⟨areaIndex (1,3,8),true,(26203/200000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 213, 233, 9, 6],⟨areaIndex (2,3,8),true,(35399/250000)⟩⟩, .regular ⟨.polynomial 26,[238, 218, 233, 5, 13],⟨areaIndex (0,3,5),true,(109143/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 233, 219, 23, 4, 18, 190],⟨areaIndex (0,4,7),true,(162997/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 222, 216, 20, 236, 223, 14],⟨areaIndex (0,7,8),true,(27143/250000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 223, 217, 6, 218, 224, 15],⟨areaIndex (5,7,8),true,(3497/31250)⟩⟩, .regular ⟨.polynomial 29,[218, 18, 229, 9, 5, 223, 15],⟨areaIndex (1,3,7),true,(66611/500000)⟩⟩,
   .regular ⟨.polynomial 34,[247, 224, 4, 235, 246, 15, 215],⟨areaIndex (0,2,7),true,(94421/1000000)⟩⟩, .regular ⟨.polynomial 13,[249, 220, 8, 3, 12, 231, 219],⟨areaIndex (2,7,8),true,(48199/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(48199/500000)⟩, ⟨areaIndex (0,2,7),true,(94421/1000000)⟩, ⟨areaIndex (1,3,7),true,(66611/500000)⟩,
   ⟨areaIndex (5,7,8),true,(3497/31250)⟩, ⟨areaIndex (0,7,8),true,(27143/250000)⟩, ⟨areaIndex (0,4,7),true,(162997/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(109143/1000000)⟩, ⟨areaIndex (2,3,8),true,(35399/250000)⟩, ⟨areaIndex (1,3,8),true,(26203/200000)⟩,
   ⟨areaIndex (1,2,3),true,(21151/200000)⟩, ⟨areaIndex (2,4,5),true,(9229/25000)⟩, ⟨areaIndex (2,3,4),true,(65511/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 14,[220, 241, 8],⟨areaIndex (0,1,8),false,(41029/62500)⟩⟩, .regular ⟨.polynomial 15,[188, 5, 233],⟨areaIndex (0,1,8),true,(89049/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 7, 230],⟨areaIndex (0,2,4),true,(175209/500000)⟩⟩, .regular ⟨.polynomial 35,[244, 7, 224],⟨areaIndex (0,3,7),true,(73643/250000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 231, 228],⟨areaIndex (2,3,4),true,(81899/250000)⟩⟩, .regular ⟨.polynomial 32,[227, 226, 8],⟨areaIndex (3,5,7),true,(18619/62500)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(21151/200000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(168101/250000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (2,3,4),false,(15771/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[229, 17, 250, 7, 254, 2, 205],⟨areaIndex (2,5,8),false,(651229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 242, 14, 197, 23, 19, 17],⟨areaIndex (2,3,7),true,(98921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[230, 0, 7, 12, 251, 21, 236],⟨areaIndex (4,5,7),true,(183459/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(183459/1000000)⟩, ⟨areaIndex (2,3,7),true,(98921/500000)⟩, ⟨areaIndex (2,5,8),false,(651229/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(15771/25000)⟩, ⟨areaIndex (2,4,5),false,(168101/250000)⟩, ⟨areaIndex (1,2,5),true,(21151/200000)⟩,
   ⟨areaIndex (3,5,7),true,(18619/62500)⟩, ⟨areaIndex (2,3,4),true,(81899/250000)⟩, ⟨areaIndex (0,3,7),true,(73643/250000)⟩,
   ⟨areaIndex (0,2,4),true,(175209/500000)⟩, ⟨areaIndex (0,1,8),true,(89049/250000)⟩, ⟨areaIndex (0,1,8),false,(41029/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[26, 233, 16, 253, 25, 1],⟨areaIndex (2,3,8),true,(141603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[209, 7, 239, 2, 232, 19],⟨areaIndex (0,3,7),false,(58711/100000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 235],⟨areaIndex (0,2,3),true,(87031/125000)⟩⟩, .regular ⟨.polynomial 22,[15, 236],⟨areaIndex (2,3,5),true,(87031/125000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 243, 240],⟨areaIndex (2,3,4),true,(327603/1000000)⟩⟩, .regular ⟨.polynomial 25,[245, 243, 5],⟨areaIndex (2,4,5),true,(369459/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[268, 248, 3, 253, 236],⟨areaIndex (1,2,3),true,(105763/1000000)⟩⟩, .regular ⟨.polynomial 7,[268, 240, 260, 21, 5],⟨areaIndex (1,3,8),true,(65517/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 241, 261, 9, 6],⟨areaIndex (2,3,8),true,(70813/500000)⟩⟩, .regular ⟨.polynomial 26,[266, 246, 261, 5, 13],⟨areaIndex (0,3,5),true,(2729/25000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 261, 247, 23, 4, 18, 218],⟨areaIndex (0,4,7),true,(2551/15625)⟩⟩, .regular ⟨.polynomial 33,[19, 250, 244, 20, 264, 251, 14],⟨areaIndex (0,7,8),true,(27199/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(27199/250000)⟩, ⟨areaIndex (0,4,7),true,(2551/15625)⟩, ⟨areaIndex (0,3,5),true,(2729/25000)⟩,
   ⟨areaIndex (2,3,8),true,(70813/500000)⟩, ⟨areaIndex (1,3,8),true,(65517/500000)⟩, ⟨areaIndex (1,2,3),true,(105763/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(369459/1000000)⟩, ⟨areaIndex (2,3,4),true,(327603/1000000)⟩, ⟨areaIndex (2,3,5),true,(87031/125000)⟩,
   ⟨areaIndex (0,2,3),true,(87031/125000)⟩, ⟨areaIndex (0,3,7),false,(58711/100000)⟩, ⟨areaIndex (2,3,8),true,(141603/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[18, 251, 245, 6, 246, 252, 15],⟨areaIndex (5,7,8),true,(56047/500000)⟩⟩, .regular ⟨.polynomial 29,[246, 18, 257, 9, 5, 251, 15],⟨areaIndex (1,3,7),true,(33311/250000)⟩⟩,
   .regular ⟨.polynomial 34,[275, 252, 4, 263, 274, 15, 243],⟨areaIndex (0,2,7),true,(47213/500000)⟩⟩, .regular ⟨.polynomial 13,[277, 248, 8, 3, 12, 259, 247],⟨areaIndex (2,7,8),true,(6027/62500)⟩⟩,
   .regular ⟨.polynomial 14,[248, 269, 8],⟨areaIndex (0,1,8),false,(131289/200000)⟩⟩, .regular ⟨.polynomial 31,[2, 6, 257],⟨areaIndex (0,2,4),true,(35069/100000)⟩⟩,
   .regular ⟨.polynomial 35,[271, 6, 251],⟨areaIndex (0,3,7),true,(73699/250000)⟩⟩, .regular ⟨.polynomial 16,[10, 258, 255],⟨areaIndex (2,3,4),true,(163813/500000)⟩⟩,
   .regular ⟨.polynomial 32,[254, 253, 7],⟨areaIndex (3,5,7),true,(149047/500000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,2,5),true,(105763/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(336187/500000)⟩⟩, .regular ⟨.polynomial 20,[17],⟨areaIndex (2,3,4),false,(630541/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(630541/1000000)⟩, ⟨areaIndex (2,4,5),false,(336187/500000)⟩, ⟨areaIndex (1,2,5),true,(105763/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(149047/500000)⟩, ⟨areaIndex (2,3,4),true,(163813/500000)⟩, ⟨areaIndex (0,3,7),true,(73699/250000)⟩,
   ⟨areaIndex (0,2,4),true,(35069/100000)⟩, ⟨areaIndex (0,1,8),false,(131289/200000)⟩, ⟨areaIndex (2,7,8),true,(6027/62500)⟩,
   ⟨areaIndex (0,2,7),true,(47213/500000)⟩, ⟨areaIndex (1,3,7),true,(33311/250000)⟩, ⟨areaIndex (5,7,8),true,(56047/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[7, 268, 12, 223, 21, 17, 15],⟨areaIndex (2,3,7),true,(39573/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[256, 0, 6, 10, 277, 19, 262],⟨areaIndex (4,5,7),true,(91813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[234, 5, 264, 1, 257, 16],⟨areaIndex (0,3,7),false,(14677/25000)⟩⟩, .regular ⟨.polynomial 21,[11, 260],⟨areaIndex (0,2,3),true,(348141/500000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 261],⟨areaIndex (2,3,5),true,(348141/500000)⟩⟩, .regular ⟨.polynomial 25,[269, 267, 3],⟨areaIndex (2,4,5),true,(184813/500000)⟩⟩,
   .regular ⟨.polynomial 5,[292, 272, 2, 277, 260],⟨areaIndex (1,2,3),true,(13221/125000)⟩⟩, .regular ⟨.polynomial 7,[292, 264, 284, 17, 4],⟨areaIndex (1,3,8),true,(32761/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 265, 285, 7, 5],⟨areaIndex (2,3,8),true,(70821/500000)⟩⟩, .regular ⟨.polynomial 26,[290, 270, 285, 4, 10],⟨areaIndex (0,3,5),true,(10917/100000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 15, 272, 295, 283, 0, 265],⟨areaIndex (1,5,7),true,(11773/100000)⟩⟩, .regular ⟨.polynomial 33,[16, 274, 268, 17, 288, 275, 11],⟨areaIndex (0,7,8),true,(108921/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(108921/1000000)⟩, ⟨areaIndex (1,5,7),true,(11773/100000)⟩, ⟨areaIndex (0,3,5),true,(10917/100000)⟩,
   ⟨areaIndex (2,3,8),true,(70821/500000)⟩, ⟨areaIndex (1,3,8),true,(32761/250000)⟩, ⟨areaIndex (1,2,3),true,(13221/125000)⟩,
   ⟨areaIndex (2,4,5),true,(184813/500000)⟩, ⟨areaIndex (2,3,5),true,(348141/500000)⟩, ⟨areaIndex (0,2,3),true,(348141/500000)⟩,
   ⟨areaIndex (0,3,7),false,(14677/25000)⟩, ⟨areaIndex (4,5,7),true,(91813/500000)⟩, ⟨areaIndex (2,3,7),true,(39573/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[15, 275, 269, 6, 270, 276, 12],⟨areaIndex (5,7,8),true,(561/5000)⟩⟩, .regular ⟨.polynomial 14,[269, 290, 5],⟨areaIndex (0,1,8),false,(131287/200000)⟩⟩,
   .regular ⟨.polynomial 35,[291, 2, 271],⟨areaIndex (0,3,7),true,(294921/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 283, 2],⟨areaIndex (1,5,8),true,(32293/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[2, 284, 4, 239, 12, 9, 7],⟨areaIndex (2,3,7),true,(98939/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(98939/500000)⟩, ⟨areaIndex (1,5,8),true,(32293/100000)⟩, ⟨areaIndex (0,3,7),true,(294921/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(131287/200000)⟩, ⟨areaIndex (5,7,8),true,(561/5000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(348141/500000)⟩, ⟨areaIndex (0,3,7),true,(294921/1000000)⟩, ⟨areaIndex (1,5,7),true,(11773/100000)⟩,
   ⟨areaIndex (1,5,8),true,(32293/100000)⟩, ⟨areaIndex (2,3,7),true,(98939/500000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpStage1
