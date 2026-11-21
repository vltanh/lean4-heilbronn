module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(677061/1000000)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((304379/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((82713/250000),(813887/1000000)), ((151479/1000000),(164007/250000)), ((134507/500000),(405681/500000)), ((398811/1000000),(440843/500000)), ((650409/1000000),(1)), ((119813/1000000),(157/250))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(330006941619/500000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,1,3),false,(745866336787/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (330006941619/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (745866336787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 8 1 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 1 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 7 2 3 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 1 2 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,3,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,8,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,4,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 3 2 5 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 5 2 4 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 25, 10],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 22, 18],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 23, 17],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 3,[40, 31, 39, 34, 7],⟨areaIndex (1,2,4),true,(100551/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[27, 18, 25, 20, 4],⟨areaIndex (2,4,7),true,(110893/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 16, 31, 28, 8],⟨areaIndex (2,3,7),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 15, 26, 18, 7],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 13, 2, 0, 5],⟨areaIndex (2,4,8),true,(13703/125000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 39, 22, 36, 0, 34, 7],⟨areaIndex (2,4,7),true,(7413/62500)⟩⟩, .regular ⟨.polynomial 9,[37, 23, 20, 39, 35, 1, 9],⟨areaIndex (1,4,7),true,(153501/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 19, 16, 37, 34, 22, 7],⟨areaIndex (1,4,8),true,(56111/500000)⟩⟩, .regular ⟨.polynomial 11,[33, 17, 20, 2, 31, 18, 9],⟨areaIndex (2,5,8),true,(148513/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(148513/1000000)⟩, ⟨areaIndex (1,4,8),true,(56111/500000)⟩, ⟨areaIndex (1,4,7),true,(153501/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(7413/62500)⟩, ⟨areaIndex (2,4,8),true,(13703/125000)⟩, ⟨areaIndex (3,4,8),true,(93731/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101179/1000000)⟩, ⟨areaIndex (2,4,7),true,(110893/1000000)⟩, ⟨areaIndex (1,2,4),true,(100551/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(194851/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (1,3,8),false,(708341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 18, 40, 26, 8, 20, 14],⟨areaIndex (1,7,8),true,(47823/500000)⟩⟩, .regular ⟨.polynomial 13,[25, 27, 31, 21, 35, 19, 15],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 40, 4],⟨areaIndex (3,4,7),false,(4049/6250)⟩⟩, .regular ⟨.polynomial 15,[18, 4, 8],⟨areaIndex (1,3,8),false,(172097/250000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 3, 24],⟨areaIndex (1,3,8),true,(140823/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 31, 25],⟨areaIndex (2,3,8),true,(287179/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 26, 24],⟨areaIndex (3,4,7),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 19,[31],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[23, 1, 10, 46, 55, 54, 52],⟨areaIndex (0,5,7),true,(31231/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[24, 2, 11, 47, 52, 44],⟨areaIndex (2,3,7),true,(20251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 30, 9, 48, 51, 41, 35],⟨areaIndex (2,7,9),true,(7383/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[25, 4, 14, 1, 3, 35],⟨areaIndex (3,5,7),false,(133369/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(133369/200000)⟩, ⟨areaIndex (2,7,9),true,(7383/62500)⟩, ⟨areaIndex (2,3,7),true,(20251/200000)⟩,
   ⟨areaIndex (0,5,7),true,(31231/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(279731/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(287179/1000000)⟩, ⟨areaIndex (1,3,8),true,(140823/500000)⟩, ⟨areaIndex (1,3,8),false,(172097/250000)⟩,
   ⟨areaIndex (3,4,7),false,(4049/6250)⟩, ⟨areaIndex (5,7,8),true,(95469/1000000)⟩, ⟨areaIndex (1,7,8),true,(47823/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[4, 33, 12, 6, 47, 36],⟨areaIndex (3,4,8),true,(50303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[25, 33, 39, 3, 21, 53, 14],⟨areaIndex (1,4,7),true,(37383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[26, 34, 40, 4, 48, 14],⟨areaIndex (2,5,7),true,(30143/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[12, 33, 35, 2, 61, 59, 6],⟨areaIndex (0,5,8),true,(62329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[13, 34, 36, 3, 56, 2],⟨areaIndex (1,4,8),true,(16203/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[14, 35, 37, 4, 52, 20],⟨areaIndex (2,4,8),true,(23609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[15, 36, 38, 5, 52, 48, 3],⟨areaIndex (2,5,8),true,(192433/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 17],⟨areaIndex (1,3,5),true,(139593/200000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 18],⟨areaIndex (2,3,5),true,(695319/1000000)⟩⟩, .regular ⟨.polynomial 22,[66, 5, 42],⟨areaIndex (0,3,5),true,(155329/500000)⟩⟩,
   .regular ⟨.polynomial 23,[37, 60, 8],⟨areaIndex (3,4,7),false,(307213/500000)⟩⟩, .regular ⟨.polynomial 0,[38, 6, 10],⟨areaIndex (1,3,8),false,(664111/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(664111/1000000)⟩, ⟨areaIndex (3,4,7),false,(307213/500000)⟩, ⟨areaIndex (0,3,5),true,(155329/500000)⟩,
   ⟨areaIndex (2,3,5),true,(695319/1000000)⟩, ⟨areaIndex (1,3,5),true,(139593/200000)⟩, ⟨areaIndex (2,5,8),true,(192433/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(23609/200000)⟩, ⟨areaIndex (1,4,8),true,(16203/125000)⟩, ⟨areaIndex (0,5,8),true,(62329/500000)⟩,
   ⟨areaIndex (2,5,7),true,(30143/250000)⟩, ⟨areaIndex (1,4,7),true,(37383/200000)⟩, ⟨areaIndex (3,4,8),true,(50303/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[16, 5, 45],⟨areaIndex (2,3,8),false,(621567/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 51, 45],⟨areaIndex (2,3,8),true,(57451/200000)⟩⟩,
   .regular ⟨.polynomial 26,[52, 15, 43],⟨areaIndex (2,8,9),true,(4752/15625)⟩⟩, .regular ⟨.polynomial 27,[14, 47, 45],⟨areaIndex (3,4,7),true,(143303/500000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 54, 18, 10, 3],⟨areaIndex (2,4,7),true,(123067/1000000)⟩⟩, .regular ⟨.polynomial 5,[72, 1, 67, 64, 44],⟨areaIndex (2,3,7),true,(10197/100000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 51, 4, 54, 22],⟨areaIndex (3,4,8),true,(100613/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 49, 2, 0, 8],⟨areaIndex (2,4,8),true,(31299/250000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 75, 58, 72, 0, 70, 8],⟨areaIndex (2,4,7),true,(8043/62500)⟩⟩, .regular ⟨.polynomial 28,[31, 76, 59, 13, 14, 71, 9],⟨areaIndex (2,5,7),true,(138057/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 55, 52, 14, 33, 58, 22],⟨areaIndex (1,4,8),true,(68373/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 56, 53, 14, 61, 59, 23],⟨areaIndex (2,4,8),true,(7993/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(7993/62500)⟩, ⟨areaIndex (1,4,8),true,(68373/500000)⟩, ⟨areaIndex (2,5,7),true,(138057/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(8043/62500)⟩, ⟨areaIndex (2,4,8),true,(31299/250000)⟩, ⟨areaIndex (3,4,8),true,(100613/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(10197/100000)⟩, ⟨areaIndex (2,4,7),true,(123067/1000000)⟩, ⟨areaIndex (3,4,7),true,(143303/500000)⟩,
   ⟨areaIndex (2,8,9),true,(4752/15625)⟩, ⟨areaIndex (2,3,8),true,(57451/200000)⟩, ⟨areaIndex (2,3,8),false,(621567/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[60, 62, 66, 56, 15, 54, 50],⟨areaIndex (5,7,8),true,(9561/100000)⟩⟩, .regular ⟨.polynomial 15,[52, 2, 6],⟨areaIndex (1,3,8),false,(328491/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 64, 58],⟨areaIndex (2,3,8),true,(28797/100000)⟩⟩, .regular ⟨.polynomial 18,[8, 59, 57],⟨areaIndex (3,4,7),true,(286613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[55, 0, 26, 78, 87, 18, 84],⟨areaIndex (0,5,7),true,(138489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[56, 1, 27, 79, 84, 76],⟨areaIndex (2,3,7),true,(101971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 62, 41, 80, 83, 73, 15],⟨areaIndex (2,7,9),true,(61443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[57, 3, 10, 1, 35, 67],⟨areaIndex (3,5,7),false,(163877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[58, 13, 8, 5, 87, 59],⟨areaIndex (1,3,8),false,(648571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[37, 66, 26, 6, 80, 69],⟨areaIndex (3,4,8),true,(100687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[21, 66, 72, 4, 54, 86, 11],⟨areaIndex (1,4,7),true,(98147/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[24, 65, 67, 1, 25, 91, 6],⟨areaIndex (0,5,8),true,(133399/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(133399/1000000)⟩, ⟨areaIndex (1,4,7),true,(98147/500000)⟩, ⟨areaIndex (3,4,8),true,(100687/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(648571/1000000)⟩, ⟨areaIndex (3,5,7),false,(163877/250000)⟩, ⟨areaIndex (2,7,9),true,(61443/500000)⟩,
   ⟨areaIndex (2,3,7),true,(101971/1000000)⟩, ⟨areaIndex (0,5,7),true,(138489/1000000)⟩, ⟨areaIndex (3,4,7),true,(286613/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(28797/100000)⟩, ⟨areaIndex (1,3,8),false,(328491/500000)⟩, ⟨areaIndex (5,7,8),true,(9561/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[25, 66, 68, 2, 27, 78, 14],⟨areaIndex (2,5,8),true,(200219/1000000)⟩⟩, .regular ⟨.polynomial 20,[48, 12],⟨areaIndex (1,3,5),true,(349053/500000)⟩⟩,
   .regular ⟨.polynomial 21,[76, 13],⟨areaIndex (2,3,5),true,(34773/50000)⟩⟩, .regular ⟨.polynomial 22,[96, 3, 72],⟨areaIndex (0,3,5),true,(319399/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[67, 90, 5],⟨areaIndex (3,4,7),false,(605047/1000000)⟩⟩, .regular ⟨.polynomial 0,[68, 48, 7],⟨areaIndex (1,4,8),false,(64001/125000)⟩⟩,
   .regular ⟨.polynomial 24,[46, 5, 75],⟨areaIndex (2,3,8),false,(613781/1000000)⟩⟩, .regular ⟨.polynomial 26,[81, 12, 72],⟨areaIndex (2,8,9),true,(154443/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 76, 74],⟨areaIndex (3,4,7),true,(286687/1000000)⟩⟩, .regular ⟨.polynomial 5,[100, 0, 95, 92, 72],⟨areaIndex (2,3,7),true,(50989/500000)⟩⟩,
   .regular ⟨.polynomial 7,[93, 76, 25, 12, 5],⟨areaIndex (2,4,8),true,(128087/1000000)⟩⟩, .regular ⟨.polynomial 8,[77, 102, 85, 99, 0, 97, 14],⟨areaIndex (2,4,7),true,(66093/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(66093/500000)⟩, ⟨areaIndex (2,4,8),true,(128087/1000000)⟩, ⟨areaIndex (2,3,7),true,(50989/500000)⟩,
   ⟨areaIndex (3,4,7),true,(286687/1000000)⟩, ⟨areaIndex (2,8,9),true,(154443/500000)⟩, ⟨areaIndex (2,3,8),false,(613781/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(64001/125000)⟩, ⟨areaIndex (3,4,7),false,(605047/1000000)⟩, ⟨areaIndex (0,3,5),true,(319399/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(34773/50000)⟩, ⟨areaIndex (1,3,5),true,(349053/500000)⟩, ⟨areaIndex (2,5,8),true,(200219/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[23, 103, 86, 10, 11, 98, 15],⟨areaIndex (2,5,7),true,(71261/500000)⟩⟩, .regular ⟨.polynomial 10,[14, 82, 79, 11, 60, 85, 17],⟨areaIndex (1,4,8),true,(70231/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 83, 80, 11, 88, 86, 18],⟨areaIndex (2,4,8),true,(16327/125000)⟩⟩, .regular ⟨.polynomial 13,[87, 89, 93, 83, 12, 81, 77],⟨areaIndex (5,7,8),true,(153/1600)⟩⟩,
   .regular ⟨.polynomial 17,[6, 90, 84],⟨areaIndex (2,3,8),true,(143989/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[80, 8, 18, 103, 112, 13, 109],⟨areaIndex (0,5,7),true,(142691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[21, 86, 65, 104, 107, 97, 10],⟨areaIndex (2,7,9),true,(30989/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[81, 10, 7, 9, 59, 91],⟨areaIndex (3,5,7),false,(651851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[82, 22, 5, 3, 111, 83],⟨areaIndex (1,3,8),false,(645681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 89, 95, 11, 77, 109, 7],⟨areaIndex (1,4,7),true,(99063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[17, 88, 90, 24, 18, 114, 4],⟨areaIndex (0,5,8),true,(34017/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[18, 89, 91, 25, 20, 101, 10],⟨areaIndex (2,5,8),true,(4049/20000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(4049/20000)⟩, ⟨areaIndex (0,5,8),true,(34017/250000)⟩, ⟨areaIndex (1,4,7),true,(99063/500000)⟩,
   ⟨areaIndex (1,3,8),false,(645681/1000000)⟩, ⟨areaIndex (3,5,7),false,(651851/1000000)⟩, ⟨areaIndex (2,7,9),true,(30989/250000)⟩,
   ⟨areaIndex (0,5,7),true,(142691/1000000)⟩, ⟨areaIndex (2,3,8),true,(143989/500000)⟩, ⟨areaIndex (5,7,8),true,(153/1600)⟩,
   ⟨areaIndex (2,4,8),true,(16327/125000)⟩, ⟨areaIndex (1,4,8),true,(70231/500000)⟩, ⟨areaIndex (2,5,7),true,(71261/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[71, 8],⟨areaIndex (1,3,5),true,(698121/1000000)⟩⟩, .regular ⟨.polynomial 21,[99, 9],⟨areaIndex (2,3,5),true,(27819/40000)⟩⟩,
   .regular ⟨.polynomial 22,[119, 3, 95],⟨areaIndex (0,3,5),true,(80517/250000)⟩⟩, .regular ⟨.polynomial 23,[90, 113, 5],⟨areaIndex (3,4,7),false,(120643/200000)⟩⟩,
   .regular ⟨.polynomial 24,[68, 4, 97],⟨areaIndex (2,3,8),false,(12231/20000)⟩⟩, .regular ⟨.polynomial 26,[103, 10, 94],⟨areaIndex (2,8,9),true,(77489/250000)⟩⟩,
   .regular ⟨.polynomial 8,[96, 121, 104, 118, 15, 116, 9],⟨areaIndex (2,4,7),true,(66571/500000)⟩⟩, .regular ⟨.polynomial 28,[15, 122, 105, 6, 7, 117, 10],⟨areaIndex (2,5,7),true,(71743/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 101, 98, 7, 79, 104, 12],⟨areaIndex (1,4,8),true,(70757/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 102, 99, 7, 107, 105, 13],⟨areaIndex (2,4,8),true,(131487/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[106, 108, 112, 102, 8, 100, 96],⟨areaIndex (5,7,8),true,(47813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[98, 26, 13, 121, 130, 8, 127],⟨areaIndex (0,5,7),true,(71873/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(71873/500000)⟩, ⟨areaIndex (5,7,8),true,(47813/500000)⟩, ⟨areaIndex (2,4,8),true,(131487/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(70757/500000)⟩, ⟨areaIndex (2,5,7),true,(71743/500000)⟩, ⟨areaIndex (2,4,7),true,(66571/500000)⟩,
   ⟨areaIndex (2,8,9),true,(77489/250000)⟩, ⟨areaIndex (2,3,8),false,(12231/20000)⟩, ⟨areaIndex (3,4,7),false,(120643/200000)⟩,
   ⟨areaIndex (0,3,5),true,(80517/250000)⟩, ⟨areaIndex (2,3,5),true,(27819/40000)⟩, ⟨areaIndex (1,3,5),true,(698121/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 104, 83, 122, 125, 115, 6],⟨areaIndex (2,7,9),true,(124249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[99, 28, 6, 27, 77, 109],⟨areaIndex (3,5,7),false,(325427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[100, 40, 4, 21, 129, 101],⟨areaIndex (1,3,8),false,(322393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[10, 107, 113, 29, 95, 127, 6],⟨areaIndex (1,4,7),true,(99329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[12, 106, 108, 42, 13, 132, 4],⟨areaIndex (0,5,8),true,(68393/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[13, 107, 109, 43, 15, 119, 9],⟨areaIndex (2,5,8),true,(202907/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[89, 7],⟨areaIndex (1,3,5),true,(349061/500000)⟩⟩, .regular ⟨.polynomial 21,[117, 8],⟨areaIndex (2,3,5),true,(173869/250000)⟩⟩,
   .regular ⟨.polynomial 22,[137, 3, 113],⟨areaIndex (0,3,5),true,(161393/500000)⟩⟩, .regular ⟨.polynomial 23,[108, 131, 5],⟨areaIndex (3,4,7),false,(602683/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[86, 4, 115],⟨areaIndex (2,3,8),false,(611093/1000000)⟩⟩, .regular ⟨.polynomial 26,[121, 10, 112],⟨areaIndex (2,8,9),true,(310249/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(310249/1000000)⟩, ⟨areaIndex (2,3,8),false,(611093/1000000)⟩, ⟨areaIndex (3,4,7),false,(602683/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(161393/500000)⟩, ⟨areaIndex (2,3,5),true,(173869/250000)⟩, ⟨areaIndex (1,3,5),true,(349061/500000)⟩,
   ⟨areaIndex (2,5,8),true,(202907/1000000)⟩, ⟨areaIndex (0,5,8),true,(68393/500000)⟩, ⟨areaIndex (1,4,7),true,(99329/500000)⟩,
   ⟨areaIndex (1,3,8),false,(322393/500000)⟩, ⟨areaIndex (3,5,7),false,(325427/500000)⟩, ⟨areaIndex (2,7,9),true,(124249/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[114, 139, 122, 136, 14, 134, 9],⟨areaIndex (2,4,7),true,(33363/250000)⟩⟩, .regular ⟨.polynomial 28,[14, 140, 123, 6, 7, 135, 10],⟨areaIndex (2,5,7),true,(143751/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 119, 116, 7, 97, 122, 12],⟨areaIndex (1,4,8),true,(70903/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 120, 117, 7, 125, 123, 13],⟨areaIndex (2,4,8),true,(131733/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[124, 126, 130, 120, 8, 118, 114],⟨areaIndex (5,7,8),true,(95627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[116, 44, 13, 139, 148, 8, 145],⟨areaIndex (0,5,7),true,(144041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 122, 101, 140, 143, 133, 6],⟨areaIndex (2,7,9),true,(62167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[117, 46, 6, 45, 95, 127],⟨areaIndex (3,5,7),false,(65053/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[118, 58, 4, 39, 147, 119],⟨areaIndex (1,3,8),false,(644533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[10, 125, 131, 47, 113, 145, 6],⟨areaIndex (1,4,7),true,(9939/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[12, 124, 126, 60, 13, 150, 4],⟨areaIndex (0,5,8),true,(27397/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[13, 125, 127, 61, 15, 137, 9],⟨areaIndex (2,5,8),true,(203037/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(203037/1000000)⟩, ⟨areaIndex (0,5,8),true,(27397/200000)⟩, ⟨areaIndex (1,4,7),true,(9939/50000)⟩,
   ⟨areaIndex (1,3,8),false,(644533/1000000)⟩, ⟨areaIndex (3,5,7),false,(65053/100000)⟩, ⟨areaIndex (2,7,9),true,(62167/500000)⟩,
   ⟨areaIndex (0,5,7),true,(144041/1000000)⟩, ⟨areaIndex (5,7,8),true,(95627/1000000)⟩, ⟨areaIndex (2,4,8),true,(131733/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(70903/500000)⟩, ⟨areaIndex (2,5,7),true,(143751/1000000)⟩, ⟨areaIndex (2,4,7),true,(33363/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[107, 7],⟨areaIndex (1,3,5),true,(698123/1000000)⟩⟩, .regular ⟨.polynomial 21,[135, 8],⟨areaIndex (2,3,5),true,(695477/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[155, 3, 131],⟨areaIndex (0,3,5),true,(64597/200000)⟩⟩, .regular ⟨.polynomial 23,[126, 149, 5],⟨areaIndex (3,4,7),false,(602561/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[104, 4, 133],⟨areaIndex (2,3,8),false,(610963/1000000)⟩⟩, .regular ⟨.polynomial 26,[139, 10, 130],⟨areaIndex (2,8,9),true,(155167/500000)⟩⟩,
   .regular ⟨.polynomial 8,[132, 157, 140, 154, 14, 152, 9],⟨areaIndex (2,4,7),true,(6677/50000)⟩⟩, .regular ⟨.polynomial 28,[14, 158, 141, 6, 7, 153, 10],⟨areaIndex (2,5,7),true,(71913/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 137, 134, 7, 115, 140, 12],⟨areaIndex (1,4,8),true,(28379/200000)⟩⟩, .regular ⟨.polynomial 29,[2, 138, 135, 7, 143, 141, 13],⟨areaIndex (2,4,8),true,(131811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[133, 61, 12, 156, 165, 7, 162],⟨areaIndex (0,5,7),true,(144117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 139, 118, 157, 160, 150, 5],⟨areaIndex (2,7,9),true,(124359/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(124359/1000000)⟩, ⟨areaIndex (0,5,7),true,(144117/1000000)⟩, ⟨areaIndex (2,4,8),true,(131811/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(28379/200000)⟩, ⟨areaIndex (2,5,7),true,(71913/500000)⟩, ⟨areaIndex (2,4,7),true,(6677/50000)⟩,
   ⟨areaIndex (2,8,9),true,(155167/500000)⟩, ⟨areaIndex (2,3,8),false,(610963/1000000)⟩, ⟨areaIndex (3,4,7),false,(602561/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(64597/200000)⟩, ⟨areaIndex (2,3,5),true,(695477/1000000)⟩, ⟨areaIndex (1,3,5),true,(698123/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[134, 63, 5, 62, 112, 144],⟨areaIndex (3,5,7),false,(650439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[135, 75, 3, 56, 164, 136],⟨areaIndex (1,3,8),false,(161113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[9, 142, 148, 64, 130, 162, 5],⟨areaIndex (1,4,7),true,(39763/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 141, 143, 77, 12, 167, 4],⟨areaIndex (0,5,8),true,(137037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[12, 142, 144, 78, 14, 154, 8],⟨areaIndex (2,5,8),true,(203069/1000000)⟩⟩, .regular ⟨.polynomial 22,[170, 1, 146],⟨areaIndex (0,3,5),true,(323037/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[141, 164, 3],⟨areaIndex (3,4,7),false,(301263/500000)⟩⟩, .regular ⟨.polynomial 24,[119, 2, 148],⟨areaIndex (2,3,8),false,(610931/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[154, 8, 145],⟨areaIndex (2,8,9),true,(310359/1000000)⟩⟩, .regular ⟨.polynomial 8,[147, 172, 155, 169, 11, 167, 7],⟨areaIndex (2,4,7),true,(2087/15625)⟩⟩,
   .regular ⟨.polynomial 28,[29, 173, 156, 21, 5, 168, 8],⟨areaIndex (2,5,7),true,(143849/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 152, 149, 22, 130, 155, 10],⟨areaIndex (1,4,8),true,(887/6250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(887/6250)⟩, ⟨areaIndex (2,5,7),true,(143849/1000000)⟩, ⟨areaIndex (2,4,7),true,(2087/15625)⟩,
   ⟨areaIndex (2,8,9),true,(310359/1000000)⟩, ⟨areaIndex (2,3,8),false,(610931/1000000)⟩, ⟨areaIndex (3,4,7),false,(301263/500000)⟩,
   ⟨areaIndex (0,3,5),true,(323037/1000000)⟩, ⟨areaIndex (2,5,8),true,(203069/1000000)⟩, ⟨areaIndex (0,5,8),true,(137037/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(39763/200000)⟩, ⟨areaIndex (1,3,8),false,(161113/250000)⟩, ⟨areaIndex (3,5,7),false,(650439/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[2, 153, 150, 22, 158, 156, 11],⟨areaIndex (2,4,8),true,(65917/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[148, 76, 10, 171, 180, 7, 177],⟨areaIndex (0,5,7),true,(144137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 154, 133, 172, 175, 165, 5],⟨areaIndex (2,7,9),true,(62183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[149, 78, 5, 77, 127, 159],⟨areaIndex (3,5,7),false,(650409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[150, 90, 3, 71, 179, 151],⟨areaIndex (1,3,8),false,(644429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[9, 157, 163, 79, 145, 177, 5],⟨areaIndex (1,4,7),true,(7953/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 156, 158, 92, 12, 182, 4],⟨areaIndex (0,5,8),true,(137051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[12, 157, 159, 93, 29, 169, 8],⟨areaIndex (2,5,8),true,(203079/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[185, 1, 161],⟨areaIndex (0,3,5),true,(323051/1000000)⟩⟩, .regular ⟨.polynomial 23,[156, 179, 3],⟨areaIndex (3,4,7),false,(150629/250000)⟩⟩,
   .regular ⟨.polynomial 24,[134, 2, 163],⟨areaIndex (2,3,8),false,(610921/1000000)⟩⟩, .regular ⟨.polynomial 26,[169, 8, 160],⟨areaIndex (2,8,9),true,(155183/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(155183/500000)⟩, ⟨areaIndex (2,3,8),false,(610921/1000000)⟩, ⟨areaIndex (3,4,7),false,(150629/250000)⟩,
   ⟨areaIndex (0,3,5),true,(323051/1000000)⟩, ⟨areaIndex (2,5,8),true,(203079/1000000)⟩, ⟨areaIndex (0,5,8),true,(137051/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(7953/40000)⟩, ⟨areaIndex (1,3,8),false,(644429/1000000)⟩, ⟨areaIndex (3,5,7),false,(650409/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(62183/500000)⟩, ⟨areaIndex (0,5,7),true,(144137/1000000)⟩, ⟨areaIndex (2,4,8),true,(65917/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[162, 187, 170, 184, 11, 182, 7],⟨areaIndex (2,4,7),true,(133577/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 166, 163, 36, 144, 169, 9],⟨areaIndex (1,4,8),true,(141927/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 167, 164, 36, 172, 170, 10],⟨areaIndex (2,4,8),true,(131841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[162, 90, 9, 185, 194, 6, 191],⟨areaIndex (0,5,7),true,(144143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 168, 147, 186, 189, 179, 4],⟨areaIndex (2,7,9),true,(7773/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[163, 92, 4, 91, 141, 173],⟨areaIndex (3,5,7),false,(813/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[164, 104, 3, 85, 193, 165],⟨areaIndex (1,3,8),false,(322211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[8, 171, 177, 93, 159, 191, 5],⟨areaIndex (1,4,7),true,(49707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[10, 170, 172, 106, 11, 196, 4],⟨areaIndex (0,5,8),true,(27411/200000)⟩⟩, .regular ⟨.polynomial 22,[198, 0, 174],⟨areaIndex (0,3,5),true,(64611/200000)⟩⟩,
   .regular ⟨.polynomial 23,[169, 192, 2],⟨areaIndex (3,4,7),false,(602513/1000000)⟩⟩, .regular ⟨.polynomial 26,[181, 6, 172],⟨areaIndex (2,8,9),true,(9699/31250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(9699/31250)⟩, ⟨areaIndex (3,4,7),false,(602513/1000000)⟩, ⟨areaIndex (0,3,5),true,(64611/200000)⟩,
   ⟨areaIndex (0,5,8),true,(27411/200000)⟩, ⟨areaIndex (1,4,7),true,(49707/250000)⟩, ⟨areaIndex (1,3,8),false,(322211/500000)⟩,
   ⟨areaIndex (3,5,7),false,(813/1250)⟩, ⟨areaIndex (2,7,9),true,(7773/62500)⟩, ⟨areaIndex (0,5,7),true,(144143/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(131841/1000000)⟩, ⟨areaIndex (1,4,8),true,(141927/1000000)⟩, ⟨areaIndex (2,4,7),true,(133577/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[174, 199, 182, 196, 9, 194, 5],⟨areaIndex (2,4,7),true,(133579/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 178, 175, 47, 183, 181, 7],⟨areaIndex (2,4,8),true,(131843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[173, 101, 6, 196, 205, 4, 202],⟨areaIndex (0,5,7),true,(28829/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 179, 158, 197, 200, 190, 3],⟨areaIndex (2,7,9),true,(124369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[174, 103, 3, 102, 152, 184],⟨areaIndex (3,5,7),false,(325199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[175, 115, 3, 96, 204, 176],⟨areaIndex (1,3,8),false,(644419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 180, 182, 116, 8, 206, 3],⟨areaIndex (0,5,8),true,(4283/31250)⟩⟩, .regular ⟨.polynomial 22,[208, 0, 184],⟨areaIndex (0,3,5),true,(20191/62500)⟩⟩,
   .regular ⟨.polynomial 26,[190, 4, 181],⟨areaIndex (2,8,9),true,(310369/1000000)⟩⟩, .regular ⟨.polynomial 8,[183, 208, 191, 205, 7, 203, 3],⟨areaIndex (2,4,7),true,(6679/50000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 187, 184, 56, 192, 190, 5],⟨areaIndex (2,4,8),true,(32961/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(32961/250000)⟩, ⟨areaIndex (2,4,7),true,(6679/50000)⟩, ⟨areaIndex (2,8,9),true,(310369/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(20191/62500)⟩, ⟨areaIndex (0,5,8),true,(4283/31250)⟩, ⟨areaIndex (1,3,8),false,(644419/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(325199/500000)⟩, ⟨areaIndex (2,7,9),true,(124369/1000000)⟩, ⟨areaIndex (0,5,7),true,(28829/200000)⟩,
   ⟨areaIndex (2,4,8),true,(131843/1000000)⟩, ⟨areaIndex (2,4,7),true,(133579/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(20191/62500)⟩, ⟨areaIndex (1,3,5),true,(698123/1000000)⟩, ⟨areaIndex (1,4,8),false,(64001/125000)⟩,
   ⟨areaIndex (2,4,8),true,(32961/250000)⟩, ⟨areaIndex (2,8,9),true,(310369/1000000)⟩, ⟨areaIndex (3,4,8),true,(100687/1000000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmStage1
