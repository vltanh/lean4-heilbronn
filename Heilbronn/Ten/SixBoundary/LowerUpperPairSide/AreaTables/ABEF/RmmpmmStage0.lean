module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmmStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123588359/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 9 1 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 8 0 2 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 8 0 2 3 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 8 0 3 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 5 0 2 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 1 2 3

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 1 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,3,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,7,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-105741/100000),[(0,1,3)]), ((105741/100000),[(0,1,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (2,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 7 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 4 3 5 7 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,3,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 4 0 3 7 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,1,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .fan (3,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,3,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,2,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 3 7 0 1 2 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (3,4,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,4,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 3 1 2 4 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,2,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,3,4,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,5,7,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((1),[(1,3,7),(3,7,9)]), ((-1023/1000),[(1,3,7)]), ((-1023/1000),[(1,7,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 30, 21],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 26, 9],⟨areaIndex (0,3,7),false,(601187/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 32, 9],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 32, 40, 35, 7],⟨areaIndex (0,1,9),true,(17941/125000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 29, 0, 35, 6],⟨areaIndex (0,1,7),true,(6643/50000)⟩⟩, .regular ⟨.polynomial 5,[39, 30, 37, 36, 7],⟨areaIndex (0,2,7),true,(14369/125000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 26, 1, 27, 5],⟨areaIndex (1,3,7),true,(110727/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 26, 41, 30, 10],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 1, 39, 0, 13],⟨areaIndex (2,3,7),true,(60347/500000)⟩⟩, .regular ⟨.polynomial 9,[46, 28, 38, 1, 13],⟨areaIndex (1,3,9),true,(19143/125000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 19, 40, 3, 8],⟨areaIndex (1,3,8),true,(62243/500000)⟩⟩, .regular ⟨.polynomial 11,[42, 1, 40, 4, 16],⟨areaIndex (3,7,9),true,(135803/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(135803/1000000)⟩, ⟨areaIndex (1,3,8),true,(62243/500000)⟩, ⟨areaIndex (1,3,9),true,(19143/125000)⟩,
   ⟨areaIndex (2,3,7),true,(60347/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (1,3,7),true,(110727/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(14369/125000)⟩, ⟨areaIndex (0,1,7),true,(6643/50000)⟩, ⟨areaIndex (0,1,9),true,(17941/125000)⟩,
   ⟨areaIndex (0,8,9),false,(601187/1000000)⟩, ⟨areaIndex (0,3,7),false,(601187/1000000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 21, 42, 3, 10],⟨areaIndex (2,3,8),true,(31507/250000)⟩⟩, .regular ⟨.polynomial 13,[43, 1, 42, 22, 11],⟨areaIndex (3,8,9),true,(25673/200000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 33, 43, 37, 15],⟨areaIndex (0,2,9),true,(110637/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 11, 35, 44, 4, 40, 12],⟨areaIndex (1,3,7),true,(148817/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 36, 47, 40, 10, 5, 15],⟨areaIndex (2,3,7),true,(75451/500000)⟩⟩, .regular ⟨.polynomial 17,[36, 52, 46, 41, 2, 6, 21],⟨areaIndex (1,8,9),true,(14491/125000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 0, 43, 7, 47, 38, 17],⟨areaIndex (3,7,9),true,(156179/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 47, 50, 37, 13, 33, 23],⟨areaIndex (4,5,7),true,(57021/500000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 29, 12, 46, 54, 40, 25],⟨areaIndex (2,7,8),true,(18853/200000)⟩⟩, .regular ⟨.polynomial 21,[11, 47, 50, 41, 17, 30, 26],⟨areaIndex (7,8,9),true,(104639/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 52, 11],⟨areaIndex (0,1,8),false,(662993/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 48, 4],⟨areaIndex (0,3,7),false,(67251/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(67251/125000)⟩, ⟨areaIndex (0,1,8),false,(662993/1000000)⟩, ⟨areaIndex (7,8,9),true,(104639/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(18853/200000)⟩, ⟨areaIndex (4,5,7),true,(57021/500000)⟩, ⟨areaIndex (3,7,9),true,(156179/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(14491/125000)⟩, ⟨areaIndex (2,3,7),true,(75451/500000)⟩, ⟨areaIndex (1,3,7),true,(148817/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(110637/1000000)⟩, ⟨areaIndex (3,8,9),true,(25673/200000)⟩, ⟨areaIndex (2,3,8),true,(31507/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50, 49, 2],⟨areaIndex (0,8,9),true,(290639/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 41, 37],⟨areaIndex (2,3,4),true,(78007/250000)⟩⟩,
   .regular ⟨.polynomial 26,[43, 41, 6],⟨areaIndex (2,4,5),true,(150021/500000)⟩⟩, .support 27 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (105741/100000)⟩ [64, 29] ⟨areaIndex (0,1,9),true,(22169/125000)⟩,
   .regular ⟨.polynomial 28,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(171993/250000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,3,4),false,(349979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 51, 57, 26, 65, 23, 18],⟨areaIndex (2,3,7),true,(192139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[9, 52, 58, 27, 61, 22, 18],⟨areaIndex (3,7,9),true,(13199/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[37, 1, 64, 27, 61, 6, 47],⟨areaIndex (4,5,7),true,(39307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[10, 43, 60, 64, 68, 2],⟨areaIndex (2,3,8),true,(153177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[11, 44, 61, 65, 64, 2],⟨areaIndex (3,8,9),true,(15647/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(15647/100000)⟩, ⟨areaIndex (2,3,8),true,(153177/1000000)⟩, ⟨areaIndex (4,5,7),true,(39307/250000)⟩,
   ⟨areaIndex (3,7,9),true,(13199/62500)⟩, ⟨areaIndex (2,3,7),true,(192139/1000000)⟩, ⟨areaIndex (2,3,4),false,(349979/500000)⟩,
   ⟨areaIndex (2,4,5),false,(171993/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,1,9),true,(22169/125000)⟩,
   ⟨areaIndex (2,4,5),true,(150021/500000)⟩, ⟨areaIndex (2,3,4),true,(78007/250000)⟩, ⟨areaIndex (0,8,9),true,(290639/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[38, 3, 61, 67, 38],⟨areaIndex (0,3,7),false,(483003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[39, 4, 62, 68, 42, 27],⟨areaIndex (1,3,7),false,(205057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[40, 2, 13, 68, 40],⟨areaIndex (0,8,9),false,(537717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 50, 54, 7, 77, 76, 75],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.polynomial 30,[19, 49],⟨areaIndex (0,2,3),true,(138823/200000)⟩⟩, .regular ⟨.polynomial 31,[50, 19],⟨areaIndex (0,3,9),true,(704489/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 51],⟨areaIndex (2,3,5),true,(138823/200000)⟩⟩, .regular ⟨.polynomial 33,[8, 59, 55],⟨areaIndex (2,3,4),true,(339177/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[61, 59, 10],⟨areaIndex (2,4,5),true,(85807/250000)⟩⟩, .regular ⟨.polynomial 5,[4, 70, 30, 76, 47],⟨areaIndex (0,2,7),true,(1894/15625)⟩⟩,
   .regular ⟨.polynomial 7,[84, 65, 5, 69, 49],⟨areaIndex (1,2,3),true,(105477/1000000)⟩⟩, .regular ⟨.polynomial 9,[84, 66, 5, 0, 51],⟨areaIndex (1,3,9),true,(77193/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(77193/500000)⟩, ⟨areaIndex (1,2,3),true,(105477/1000000)⟩, ⟨areaIndex (0,2,7),true,(1894/15625)⟩,
   ⟨areaIndex (2,4,5),true,(85807/250000)⟩, ⟨areaIndex (2,3,4),true,(339177/1000000)⟩, ⟨areaIndex (2,3,5),true,(138823/200000)⟩,
   ⟨areaIndex (0,3,9),true,(704489/1000000)⟩, ⟨areaIndex (0,2,3),true,(138823/200000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩,
   ⟨areaIndex (0,8,9),false,(537717/1000000)⟩, ⟨areaIndex (1,3,7),false,(205057/500000)⟩, ⟨areaIndex (0,3,7),false,(483003/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[85, 57, 78, 32, 11],⟨areaIndex (1,3,8),true,(4057/25000)⟩⟩, .regular ⟨.polynomial 12,[8, 58, 79, 17, 12],⟨areaIndex (2,3,8),true,(42661/250000)⟩⟩,
   .regular ⟨.polynomial 13,[80, 17, 8, 59, 13],⟨areaIndex (3,8,9),true,(44077/250000)⟩⟩, .regular ⟨.polynomial 35,[84, 65, 79, 8, 21],⟨areaIndex (0,3,5),true,(53201/500000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 61, 83, 72, 14],⟨areaIndex (0,7,8),true,(98331/1000000)⟩⟩, .regular ⟨.polynomial 14,[25, 72, 11, 76, 54],⟨areaIndex (0,2,9),true,(11649/100000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 81, 68, 8, 9, 85, 25],⟨areaIndex (0,4,7),true,(76393/500000)⟩⟩, .regular ⟨.polynomial 15,[64, 27, 75, 13, 6, 80, 16],⟨areaIndex (1,3,7),true,(22573/125000)⟩⟩,
   .regular ⟨.polynomial 38,[67, 72, 65, 11, 66, 73, 25],⟨areaIndex (5,7,8),true,(23757/250000)⟩⟩, .regular ⟨.polynomial 20,[95, 66, 10, 4, 16, 77, 62],⟨areaIndex (2,7,8),true,(47459/500000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 5, 16, 78, 30, 67, 63],⟨areaIndex (7,8,9),true,(22077/200000)⟩⟩, .regular ⟨.polynomial 22,[64, 89, 10],⟨areaIndex (0,1,8),false,(625199/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(625199/1000000)⟩, ⟨areaIndex (7,8,9),true,(22077/200000)⟩, ⟨areaIndex (2,7,8),true,(47459/500000)⟩,
   ⟨areaIndex (5,7,8),true,(23757/250000)⟩, ⟨areaIndex (1,3,7),true,(22573/125000)⟩, ⟨areaIndex (0,4,7),true,(76393/500000)⟩,
   ⟨areaIndex (0,2,9),true,(11649/100000)⟩, ⟨areaIndex (0,7,8),true,(98331/1000000)⟩, ⟨areaIndex (0,3,5),true,(53201/500000)⟩,
   ⟨areaIndex (3,8,9),true,(44077/250000)⟩, ⟨areaIndex (2,3,8),true,(42661/250000)⟩, ⟨areaIndex (1,3,8),true,(4057/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[64, 18, 60],⟨areaIndex (0,2,9),false,(344613/500000)⟩⟩, .regular ⟨.polynomial 40,[91, 8, 70],⟨areaIndex (0,3,7),true,(284331/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 87, 3],⟨areaIndex (0,8,9),true,(75429/250000)⟩⟩, .regular ⟨.polynomial 25,[13, 79, 75],⟨areaIndex (2,3,4),true,(89161/250000)⟩⟩,
   .regular ⟨.polynomial 41,[74, 73, 7],⟨areaIndex (3,5,7),true,(70257/250000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,4,5),false,(160839/250000)⟩⟩,
   .regular ⟨.polynomial 29,[21],⟨areaIndex (2,3,4),false,(164193/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[7, 87, 14, 27, 26, 20, 17],⟨areaIndex (2,3,7),true,(41831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[8, 88, 15, 28, 26, 20, 17],⟨areaIndex (3,7,9),true,(241637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[73, 1, 7, 23, 97, 24, 83],⟨areaIndex (4,5,7),true,(172109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[33, 79, 17, 100, 107, 14],⟨areaIndex (1,3,8),true,(168397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[34, 80, 18, 101, 30, 3],⟨areaIndex (2,3,8),true,(1087/6250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(1087/6250)⟩, ⟨areaIndex (1,3,8),true,(168397/1000000)⟩, ⟨areaIndex (4,5,7),true,(172109/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(241637/1000000)⟩, ⟨areaIndex (2,3,7),true,(41831/200000)⟩, ⟨areaIndex (2,3,4),false,(164193/250000)⟩,
   ⟨areaIndex (2,4,5),false,(160839/250000)⟩, ⟨areaIndex (3,5,7),true,(70257/250000)⟩, ⟨areaIndex (2,3,4),true,(89161/250000)⟩,
   ⟨areaIndex (0,8,9),true,(75429/250000)⟩, ⟨areaIndex (0,3,7),true,(284331/1000000)⟩, ⟨areaIndex (0,2,9),false,(344613/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[35, 81, 19, 102, 30, 3],⟨areaIndex (3,8,9),true,(45543/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[75, 4, 98, 11, 32, 19],⟨areaIndex (0,2,7),true,(1551/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[76, 5, 99, 12, 76],⟨areaIndex (0,3,7),false,(9051/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[77, 2, 12, 105, 77],⟨areaIndex (0,8,9),false,(102403/200000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 85],⟨areaIndex (0,2,3),true,(43423/62500)⟩⟩, .regular ⟨.polynomial 31,[86, 18],⟨areaIndex (0,3,9),true,(142047/200000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 87],⟨areaIndex (2,3,5),true,(43423/62500)⟩⟩, .regular ⟨.polynomial 42,[5, 24, 96],⟨areaIndex (0,2,4),true,(184933/500000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 96, 92],⟨areaIndex (2,3,4),true,(4499/12500)⟩⟩, .regular ⟨.polynomial 34,[98, 96, 11],⟨areaIndex (2,4,5),true,(358109/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 107, 28, 20, 84],⟨areaIndex (0,2,7),true,(124157/1000000)⟩⟩, .regular ⟨.polynomial 7,[121, 102, 6, 106, 22],⟨areaIndex (1,2,3),true,(13287/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(13287/125000)⟩, ⟨areaIndex (0,2,7),true,(124157/1000000)⟩, ⟨areaIndex (2,4,5),true,(358109/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(4499/12500)⟩, ⟨areaIndex (0,2,4),true,(184933/500000)⟩, ⟨areaIndex (2,3,5),true,(43423/62500)⟩,
   ⟨areaIndex (0,3,9),true,(142047/200000)⟩, ⟨areaIndex (0,2,3),true,(43423/62500)⟩, ⟨areaIndex (0,8,9),false,(102403/200000)⟩,
   ⟨areaIndex (0,3,7),false,(9051/20000)⟩, ⟨areaIndex (0,2,7),true,(1551/12500)⟩, ⟨areaIndex (3,8,9),true,(45543/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[121, 103, 6, 0, 88],⟨areaIndex (1,3,9),true,(155707/1000000)⟩⟩, .regular ⟨.polynomial 43,[33, 14, 115, 107, 90],⟨areaIndex (3,5,8),true,(93653/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[123, 95, 116, 30, 11],⟨areaIndex (1,3,8),true,(11233/62500)⟩⟩, .regular ⟨.polynomial 12,[10, 96, 117, 19, 12],⟨areaIndex (2,3,8),true,(92879/500000)⟩⟩,
   .regular ⟨.polynomial 13,[118, 19, 10, 97, 13],⟨areaIndex (3,8,9),true,(195611/1000000)⟩⟩, .regular ⟨.polynomial 35,[122, 103, 117, 10, 23],⟨areaIndex (0,3,5),true,(911/8000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 109, 12, 113, 91],⟨areaIndex (0,2,9),true,(117249/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 118, 105, 8, 9, 29, 62],⟨areaIndex (0,4,7),true,(161897/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[101, 64, 112, 14, 5, 117, 16],⟨areaIndex (1,3,7),true,(96931/500000)⟩⟩, .regular ⟨.polynomial 44,[31, 109, 102, 13, 123, 110, 26],⟨areaIndex (0,7,8),true,(26451/250000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 110, 103, 12, 8, 111, 27],⟨areaIndex (5,7,8),true,(25941/250000)⟩⟩, .regular ⟨.polynomial 20,[133, 104, 11, 1, 18, 115, 100],⟨areaIndex (2,7,8),true,(4799/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(4799/50000)⟩, ⟨areaIndex (5,7,8),true,(25941/250000)⟩, ⟨areaIndex (0,7,8),true,(26451/250000)⟩,
   ⟨areaIndex (1,3,7),true,(96931/500000)⟩, ⟨areaIndex (0,4,7),true,(161897/1000000)⟩, ⟨areaIndex (0,2,9),true,(117249/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(911/8000)⟩, ⟨areaIndex (3,8,9),true,(195611/1000000)⟩, ⟨areaIndex (2,3,8),true,(92879/500000)⟩,
   ⟨areaIndex (1,3,8),true,(11233/62500)⟩, ⟨areaIndex (3,5,8),true,(93653/1000000)⟩, ⟨areaIndex (1,3,9),true,(155707/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[11, 2, 18, 116, 68, 105, 101],⟨areaIndex (7,8,9),true,(112461/1000000)⟩⟩, .regular ⟨.polynomial 22,[102, 127, 10],⟨areaIndex (0,1,8),false,(607751/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[58, 4, 118],⟨areaIndex (0,1,8),true,(88357/250000)⟩⟩, .regular ⟨.polynomial 39,[103, 21, 99],⟨areaIndex (0,2,9),false,(17087/25000)⟩⟩,
   .regular ⟨.polynomial 40,[130, 6, 109],⟨areaIndex (0,3,7),true,(72951/250000)⟩⟩, .regular ⟨.polynomial 23,[0, 103, 126],⟨areaIndex (3,7,9),false,(402383/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[132, 104, 13],⟨areaIndex (0,8,9),false,(31161/62500)⟩⟩, .regular ⟨.polynomial 24,[9, 128, 6],⟨areaIndex (0,8,9),true,(62253/200000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 120, 116],⟨areaIndex (2,3,4),true,(185879/500000)⟩⟩, .support 47 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [6, 2] ⟨areaIndex (0,1,9),true,(181179/1000000)⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,4,5),false,(314121/500000)⟩⟩, .regular ⟨.polynomial 29,[25],⟨areaIndex (2,3,4),false,(641891/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(641891/1000000)⟩, ⟨areaIndex (2,4,5),false,(314121/500000)⟩, ⟨areaIndex (0,1,9),true,(181179/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(185879/500000)⟩, ⟨areaIndex (0,8,9),true,(62253/200000)⟩, ⟨areaIndex (0,8,9),false,(31161/62500)⟩,
   ⟨areaIndex (3,7,9),false,(402383/1000000)⟩, ⟨areaIndex (0,3,7),true,(72951/250000)⟩, ⟨areaIndex (0,2,9),false,(17087/25000)⟩,
   ⟨areaIndex (0,1,8),true,(88357/250000)⟩, ⟨areaIndex (0,1,8),false,(607751/1000000)⟩, ⟨areaIndex (7,8,9),true,(112461/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[113, 15, 7, 68, 113],⟨areaIndex (0,1,7),false,(394813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[114, 22, 139, 10, 19, 131],⟨areaIndex (3,5,8),true,(24137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[12, 130, 16, 70, 33, 26, 22],⟨areaIndex (2,3,7),true,(108281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[13, 131, 17, 71, 33, 26, 22],⟨areaIndex (3,7,9),true,(50143/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[116, 1, 11, 29, 140, 30, 126],⟨areaIndex (4,5,7),true,(22377/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[38, 122, 19, 143, 118, 4],⟨areaIndex (0,1,8),false,(599733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[39, 123, 20, 144, 151, 21],⟨areaIndex (1,3,8),true,(182457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[40, 124, 21, 145, 38, 4],⟨areaIndex (2,3,8),true,(2341/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[41, 125, 22, 146, 38, 4],⟨areaIndex (3,8,9),true,(197477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[119, 5, 142, 16, 40, 26],⟨areaIndex (0,2,7),true,(15693/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[120, 6, 143, 17, 120],⟨areaIndex (0,3,7),false,(27717/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[121, 2, 15, 149, 121],⟨areaIndex (0,8,9),false,(49671/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(49671/100000)⟩, ⟨areaIndex (0,3,7),false,(27717/62500)⟩, ⟨areaIndex (0,2,7),true,(15693/125000)⟩,
   ⟨areaIndex (3,8,9),true,(197477/1000000)⟩, ⟨areaIndex (2,3,8),true,(2341/12500)⟩, ⟨areaIndex (1,3,8),true,(182457/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(599733/1000000)⟩, ⟨areaIndex (4,5,7),true,(22377/125000)⟩, ⟨areaIndex (3,7,9),true,(50143/200000)⟩,
   ⟨areaIndex (2,3,7),true,(108281/500000)⟩, ⟨areaIndex (3,5,8),true,(24137/250000)⟩, ⟨areaIndex (0,1,7),false,(394813/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[24, 129],⟨areaIndex (0,2,3),true,(69583/100000)⟩⟩, .regular ⟨.polynomial 31,[130, 24],⟨areaIndex (0,3,9),true,(712311/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 131],⟨areaIndex (2,3,5),true,(69583/100000)⟩⟩, .regular ⟨.polynomial 42,[5, 31, 140],⟨areaIndex (0,2,4),true,(380441/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 140, 136],⟨areaIndex (2,3,4),true,(2333/6250)⟩⟩, .regular ⟨.polynomial 34,[142, 140, 12],⟨areaIndex (2,4,5),true,(45627/125000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 135, 31],⟨areaIndex (3,5,7),true,(4583/15625)⟩⟩, .regular ⟨.polynomial 5,[6, 152, 36, 26, 129],⟨areaIndex (0,2,7),true,(12567/100000)⟩⟩,
   .regular ⟨.polynomial 7,[166, 147, 7, 151, 28],⟨areaIndex (1,2,3),true,(53667/500000)⟩⟩, .regular ⟨.polynomial 9,[166, 148, 7, 0, 133],⟨areaIndex (1,3,9),true,(78387/500000)⟩⟩,
   .regular ⟨.polynomial 43,[40, 15, 160, 152, 135],⟨areaIndex (3,5,8),true,(96901/1000000)⟩⟩, .regular ⟨.polynomial 10,[168, 140, 161, 38, 12],⟨areaIndex (1,3,8),true,(11637/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(11637/62500)⟩, ⟨areaIndex (3,5,8),true,(96901/1000000)⟩, ⟨areaIndex (1,3,9),true,(78387/500000)⟩,
   ⟨areaIndex (1,2,3),true,(53667/500000)⟩, ⟨areaIndex (0,2,7),true,(12567/100000)⟩, ⟨areaIndex (3,5,7),true,(4583/15625)⟩,
   ⟨areaIndex (2,4,5),true,(45627/125000)⟩, ⟨areaIndex (2,3,4),true,(2333/6250)⟩, ⟨areaIndex (0,2,4),true,(380441/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(69583/100000)⟩, ⟨areaIndex (0,3,9),true,(712311/1000000)⟩, ⟨areaIndex (0,2,3),true,(69583/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[11, 141, 162, 21, 13],⟨areaIndex (2,3,8),true,(23917/125000)⟩⟩, .regular ⟨.polynomial 13,[163, 21, 11, 142, 14],⟨areaIndex (3,8,9),true,(40391/200000)⟩⟩,
   .regular ⟨.polynomial 35,[167, 148, 162, 11, 27],⟨areaIndex (0,3,5),true,(29193/250000)⟩⟩, .regular ⟨.polynomial 49,[26, 33, 160, 42, 34],⟨areaIndex (1,7,9),false,(482643/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 155, 14, 159, 137],⟨areaIndex (0,2,9),true,(118029/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 164, 151, 9, 11, 36, 108],⟨areaIndex (0,4,7),true,(84297/500000)⟩⟩,
   .regular ⟨.polynomial 15,[147, 32, 158, 16, 6, 163, 18],⟨areaIndex (1,3,7),true,(202151/1000000)⟩⟩, .regular ⟨.polynomial 44,[38, 155, 148, 15, 169, 156, 31],⟨areaIndex (0,7,8),true,(13859/125000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 156, 149, 14, 9, 157, 32],⟨areaIndex (5,7,8),true,(5471/50000)⟩⟩, .regular ⟨.polynomial 20,[179, 150, 12, 1, 20, 161, 146],⟨areaIndex (2,7,8),true,(19367/200000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 2, 20, 162, 36, 151, 147],⟨areaIndex (7,8,9),true,(22823/200000)⟩⟩, .regular ⟨.polynomial 45,[103, 3, 163],⟨areaIndex (0,1,8),true,(11203/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(11203/31250)⟩, ⟨areaIndex (7,8,9),true,(22823/200000)⟩, ⟨areaIndex (2,7,8),true,(19367/200000)⟩,
   ⟨areaIndex (5,7,8),true,(5471/50000)⟩, ⟨areaIndex (0,7,8),true,(13859/125000)⟩, ⟨areaIndex (1,3,7),true,(202151/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(84297/500000)⟩, ⟨areaIndex (0,2,9),true,(118029/1000000)⟩, ⟨areaIndex (1,7,9),false,(482643/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(29193/250000)⟩, ⟨areaIndex (3,8,9),true,(40391/200000)⟩, ⟨areaIndex (2,3,8),true,(23917/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[148, 22, 144],⟨areaIndex (0,2,9),false,(170351/250000)⟩⟩, .regular ⟨.polynomial 40,[175, 5, 154],⟨areaIndex (0,3,7),true,(37109/125000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 148, 171],⟨areaIndex (3,7,9),false,(79463/200000)⟩⟩, .regular ⟨.polynomial 46,[177, 149, 13],⟨areaIndex (0,8,9),false,(61529/125000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 173, 5],⟨areaIndex (0,8,9),true,(317987/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 13, 2],⟨areaIndex (1,3,9),false,(677807/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 166, 162],⟨areaIndex (2,3,4),true,(47167/125000)⟩⟩, .support 47 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [7, 3] ⟨areaIndex (0,1,9),true,(93/500)⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,4,5),false,(77833/125000)⟩⟩, .regular ⟨.polynomial 29,[27],⟨areaIndex (2,3,4),false,(79373/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[159, 15, 8, 114, 159],⟨areaIndex (0,1,7),false,(23841/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[160, 16, 9, 115, 193, 159],⟨areaIndex (0,2,7),false,(358279/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(358279/1000000)⟩, ⟨areaIndex (0,1,7),false,(23841/62500)⟩, ⟨areaIndex (2,3,4),false,(79373/125000)⟩,
   ⟨areaIndex (2,4,5),false,(77833/125000)⟩, ⟨areaIndex (0,1,9),true,(93/500)⟩, ⟨areaIndex (2,3,4),true,(47167/125000)⟩,
   ⟨areaIndex (1,3,9),false,(677807/1000000)⟩, ⟨areaIndex (0,8,9),true,(317987/1000000)⟩, ⟨areaIndex (0,8,9),false,(61529/125000)⟩,
   ⟨areaIndex (3,7,9),false,(79463/200000)⟩, ⟨areaIndex (0,3,7),true,(37109/125000)⟩, ⟨areaIndex (0,2,9),false,(170351/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[161, 24, 186, 12, 21, 178],⟨areaIndex (3,5,8),true,(24499/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[43, 177, 17, 117, 36, 28, 24],⟨areaIndex (2,3,7),true,(220249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[44, 178, 18, 118, 36, 28, 24],⟨areaIndex (3,7,9),true,(254569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[163, 1, 13, 31, 187, 33, 173],⟨areaIndex (4,5,7),true,(18279/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[41, 169, 20, 190, 165, 5],⟨areaIndex (0,1,8),false,(118237/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[42, 170, 21, 191, 198, 22],⟨areaIndex (1,3,8),true,(18793/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[43, 171, 22, 192, 41, 4],⟨areaIndex (2,3,8),true,(192109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[44, 172, 23, 193, 41, 4],⟨areaIndex (3,8,9),true,(202763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[166, 5, 189, 18, 43, 27],⟨areaIndex (0,2,7),true,(126719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[167, 6, 190, 19, 167],⟨areaIndex (0,3,7),false,(219809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[168, 7, 191, 20, 171, 36],⟨areaIndex (1,3,7),false,(192639/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,9, true⟩,[169, 8, 192, 21, 22, 167],⟨areaIndex (2,7,9),false,(50291/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(50291/125000)⟩, ⟨areaIndex (1,3,7),false,(192639/500000)⟩, ⟨areaIndex (0,3,7),false,(219809/500000)⟩,
   ⟨areaIndex (0,2,7),true,(126719/1000000)⟩, ⟨areaIndex (3,8,9),true,(202763/1000000)⟩, ⟨areaIndex (2,3,8),true,(192109/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(18793/100000)⟩, ⟨areaIndex (0,1,8),false,(118237/200000)⟩, ⟨areaIndex (4,5,7),true,(18279/100000)⟩,
   ⟨areaIndex (3,7,9),true,(254569/1000000)⟩, ⟨areaIndex (2,3,7),true,(220249/1000000)⟩, ⟨areaIndex (3,5,8),true,(24499/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[170, 4, 19, 198, 170],⟨areaIndex (0,8,9),false,(15357/31250)⟩⟩, .regular ⟨.polynomial 30,[27, 178],⟨areaIndex (0,2,3),true,(139337/200000)⟩⟩,
   .regular ⟨.polynomial 31,[179, 27],⟨areaIndex (0,3,9),true,(142793/200000)⟩⟩, .regular ⟨.polynomial 32,[29, 180],⟨areaIndex (2,3,5),true,(139337/200000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 34, 189],⟨areaIndex (0,2,4),true,(388313/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 189, 185],⟨areaIndex (2,3,4),true,(378109/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[191, 189, 14],⟨areaIndex (2,4,5),true,(36879/100000)⟩⟩, .regular ⟨.polynomial 48,[18, 184, 34],⟨areaIndex (3,5,7),true,(4694/15625)⟩⟩,
   .regular ⟨.polynomial 5,[6, 201, 39, 30, 178],⟨areaIndex (0,2,7),true,(6341/50000)⟩⟩, .regular ⟨.polynomial 7,[215, 196, 7, 200, 32],⟨areaIndex (1,2,3),true,(53889/500000)⟩⟩,
   .regular ⟨.polynomial 9,[215, 197, 7, 0, 182],⟨areaIndex (1,3,9),true,(39331/250000)⟩⟩, .regular ⟨.polynomial 43,[44, 17, 209, 201, 184],⟨areaIndex (3,5,8),true,(98227/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(98227/1000000)⟩, ⟨areaIndex (1,3,9),true,(39331/250000)⟩, ⟨areaIndex (1,2,3),true,(53889/500000)⟩,
   ⟨areaIndex (0,2,7),true,(6341/50000)⟩, ⟨areaIndex (3,5,7),true,(4694/15625)⟩, ⟨areaIndex (2,4,5),true,(36879/100000)⟩,
   ⟨areaIndex (2,3,4),true,(378109/1000000)⟩, ⟨areaIndex (0,2,4),true,(388313/1000000)⟩, ⟨areaIndex (2,3,5),true,(139337/200000)⟩,
   ⟨areaIndex (0,3,9),true,(142793/200000)⟩, ⟨areaIndex (0,2,3),true,(139337/200000)⟩, ⟨areaIndex (0,8,9),false,(15357/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 10,[217, 189, 210, 41, 14],⟨areaIndex (1,3,8),true,(94789/500000)⟩⟩, .regular ⟨.polynomial 12,[11, 190, 211, 23, 15],⟨areaIndex (2,3,8),true,(96987/500000)⟩⟩,
   .regular ⟨.polynomial 13,[212, 23, 11, 191, 16],⟨areaIndex (3,8,9),true,(20489/100000)⟩⟩, .regular ⟨.polynomial 35,[216, 197, 211, 11, 30],⟨areaIndex (0,3,5),true,(23589/200000)⟩⟩,
   .regular ⟨.polynomial 49,[29, 37, 209, 45, 38],⟨areaIndex (1,7,9),false,(44719/100000)⟩⟩, .regular ⟨.polynomial 14,[33, 204, 14, 208, 35],⟨areaIndex (0,2,9),true,(123481/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 213, 200, 9, 11, 40, 157],⟨areaIndex (0,4,7),true,(86241/500000)⟩⟩, .regular ⟨.polynomial 15,[196, 35, 207, 16, 6, 212, 18],⟨areaIndex (1,3,7),true,(206191/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 204, 197, 15, 218, 205, 34],⟨areaIndex (0,7,8),true,(113973/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 205, 198, 14, 9, 206, 35],⟨areaIndex (5,7,8),true,(56199/500000)⟩⟩,
   .regular ⟨.polynomial 20,[228, 199, 12, 1, 20, 210, 195],⟨areaIndex (2,7,8),true,(97361/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 2, 20, 211, 39, 200, 196],⟨areaIndex (7,8,9),true,(115423/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(115423/1000000)⟩, ⟨areaIndex (2,7,8),true,(97361/1000000)⟩, ⟨areaIndex (5,7,8),true,(56199/500000)⟩,
   ⟨areaIndex (0,7,8),true,(113973/1000000)⟩, ⟨areaIndex (1,3,7),true,(206191/1000000)⟩, ⟨areaIndex (0,4,7),true,(86241/500000)⟩,
   ⟨areaIndex (0,2,9),true,(123481/1000000)⟩, ⟨areaIndex (1,7,9),false,(44719/100000)⟩, ⟨areaIndex (0,3,5),true,(23589/200000)⟩,
   ⟨areaIndex (3,8,9),true,(20489/100000)⟩, ⟨areaIndex (2,3,8),true,(96987/500000)⟩, ⟨areaIndex (1,3,8),true,(94789/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[152, 3, 212],⟨areaIndex (0,1,8),true,(361597/1000000)⟩⟩, .regular ⟨.polynomial 51,[37, 218, 25],⟨areaIndex (0,2,9),false,(667607/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[224, 5, 203],⟨areaIndex (0,3,7),true,(299973/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 197, 220],⟨areaIndex (3,7,9),false,(197107/500000)⟩⟩,
   .regular ⟨.polynomial 46,[226, 198, 13],⟨areaIndex (0,8,9),false,(489297/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 222, 5],⟨areaIndex (0,8,9),true,(80599/250000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 13, 2],⟨areaIndex (1,3,9),false,(635213/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 215, 211],⟨areaIndex (2,3,4),true,(189987/500000)⟩⟩,
   .support 47 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [7, 3] ⟨areaIndex (0,1,9),true,(94323/500000)⟩, .support 52 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [214, 35] ⟨areaIndex (0,3,4),true,(2486/15625)⟩,
   .support 53 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [43, 35] ⟨areaIndex (1,3,9),true,(79347/500000)⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(310013/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(310013/500000)⟩, ⟨areaIndex (1,3,9),true,(79347/500000)⟩, ⟨areaIndex (0,3,4),true,(2486/15625)⟩,
   ⟨areaIndex (0,1,9),true,(94323/500000)⟩, ⟨areaIndex (2,3,4),true,(189987/500000)⟩, ⟨areaIndex (1,3,9),false,(635213/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(80599/250000)⟩, ⟨areaIndex (0,8,9),false,(489297/1000000)⟩, ⟨areaIndex (3,7,9),false,(197107/500000)⟩,
   ⟨areaIndex (0,3,7),true,(299973/1000000)⟩, ⟨areaIndex (0,2,9),false,(667607/1000000)⟩, ⟨areaIndex (0,1,8),true,(361597/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[29],⟨areaIndex (2,3,4),false,(63121/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[210, 17, 10, 165, 210],⟨areaIndex (0,1,7),false,(74863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[211, 18, 11, 166, 244, 210],⟨areaIndex (0,2,7),false,(175329/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[212, 26, 237, 14, 23, 229],⟨areaIndex (3,5,8),true,(49349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[47, 228, 19, 168, 38, 30, 26],⟨areaIndex (2,3,7),true,(55741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[48, 229, 20, 169, 38, 6, 26],⟨areaIndex (3,7,9),true,(129063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[214, 1, 15, 33, 238, 35, 224],⟨areaIndex (4,5,7),true,(184987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[45, 220, 22, 241, 216, 5],⟨areaIndex (0,1,8),false,(293569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[46, 221, 23, 242, 249, 24],⟨areaIndex (1,3,8),true,(5951/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[47, 222, 24, 243, 43, 4],⟨areaIndex (2,3,8),true,(194549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[48, 223, 25, 244, 43, 4],⟨areaIndex (3,8,9),true,(205643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[217, 5, 240, 20, 45, 29],⟨areaIndex (0,2,7),true,(64681/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(64681/500000)⟩, ⟨areaIndex (3,8,9),true,(205643/1000000)⟩, ⟨areaIndex (2,3,8),true,(194549/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(5951/31250)⟩, ⟨areaIndex (0,1,8),false,(293569/500000)⟩, ⟨areaIndex (4,5,7),true,(184987/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(129063/500000)⟩, ⟨areaIndex (2,3,7),true,(55741/250000)⟩, ⟨areaIndex (3,5,8),true,(49349/500000)⟩,
   ⟨areaIndex (0,2,7),false,(175329/500000)⟩, ⟨areaIndex (0,1,7),false,(74863/200000)⟩, ⟨areaIndex (2,3,4),false,(63121/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[218, 6, 241, 21, 218],⟨areaIndex (0,3,7),false,(436061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[219, 7, 242, 22, 222, 14],⟨areaIndex (1,3,7),false,(19023/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[220, 8, 243, 23, 222, 237],⟨areaIndex (2,3,7),false,(8299/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[221, 4, 21, 249, 221],⟨areaIndex (0,8,9),false,(15267/31250)⟩⟩,
   .regular ⟨.polynomial 30,[29, 229],⟨areaIndex (0,2,3),true,(697211/1000000)⟩⟩, .regular ⟨.polynomial 31,[230, 29],⟨areaIndex (0,3,9),true,(715273/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 231],⟨areaIndex (2,3,5),true,(697211/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 36, 240],⟨areaIndex (0,2,4),true,(98711/250000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 240, 236],⟨areaIndex (2,3,4),true,(380549/1000000)⟩⟩, .regular ⟨.polynomial 34,[242, 240, 14],⟨areaIndex (2,4,5),true,(370987/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 235, 36],⟨areaIndex (3,5,7),true,(9503/31250)⟩⟩, .regular ⟨.polynomial 5,[6, 252, 41, 32, 229],⟨areaIndex (0,2,7),true,(8089/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(8089/62500)⟩, ⟨areaIndex (3,5,7),true,(9503/31250)⟩, ⟨areaIndex (2,4,5),true,(370987/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(380549/1000000)⟩, ⟨areaIndex (0,2,4),true,(98711/250000)⟩, ⟨areaIndex (2,3,5),true,(697211/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(715273/1000000)⟩, ⟨areaIndex (0,2,3),true,(697211/1000000)⟩, ⟨areaIndex (0,8,9),false,(15267/31250)⟩,
   ⟨areaIndex (2,3,7),false,(8299/20000)⟩, ⟨areaIndex (1,3,7),false,(19023/50000)⟩, ⟨areaIndex (0,3,7),false,(436061/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 7,[266, 247, 7, 251, 34],⟨areaIndex (1,2,3),true,(110079/1000000)⟩⟩, .regular ⟨.polynomial 9,[266, 248, 7, 0, 233],⟨areaIndex (1,3,9),true,(159311/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[46, 17, 260, 252, 235],⟨areaIndex (3,5,8),true,(24703/250000)⟩⟩, .regular ⟨.polynomial 10,[268, 240, 261, 43, 14],⟨areaIndex (1,3,8),true,(95993/500000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 241, 262, 23, 15],⟨areaIndex (2,3,8),true,(24531/125000)⟩⟩, .regular ⟨.polynomial 54,[31, 242, 263, 246, 16],⟨areaIndex (3,4,8),true,(18687/200000)⟩⟩,
   .regular ⟨.polynomial 13,[264, 24, 12, 243, 17],⟨areaIndex (3,8,9),true,(207599/1000000)⟩⟩, .regular ⟨.polynomial 35,[268, 249, 263, 12, 31],⟨areaIndex (0,3,5),true,(59263/500000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 40, 261, 48, 41],⟨areaIndex (1,7,9),false,(427987/1000000)⟩⟩, .regular ⟨.polynomial 55,[30, 41, 262, 28, 42],⟨areaIndex (2,7,9),false,(195849/500000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 257, 16, 261, 39],⟨areaIndex (0,2,9),true,(6617/50000)⟩⟩, .regular ⟨.polynomial 37,[14, 266, 253, 11, 13, 44, 210],⟨areaIndex (0,4,7),true,(174987/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(174987/1000000)⟩, ⟨areaIndex (0,2,9),true,(6617/50000)⟩, ⟨areaIndex (2,7,9),false,(195849/500000)⟩,
   ⟨areaIndex (1,7,9),false,(427987/1000000)⟩, ⟨areaIndex (0,3,5),true,(59263/500000)⟩, ⟨areaIndex (3,8,9),true,(207599/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(18687/200000)⟩, ⟨areaIndex (2,3,8),true,(24531/125000)⟩, ⟨areaIndex (1,3,8),true,(95993/500000)⟩,
   ⟨areaIndex (3,5,8),true,(24703/250000)⟩, ⟨areaIndex (1,3,9),true,(159311/1000000)⟩, ⟨areaIndex (1,2,3),true,(110079/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 15,[249, 39, 260, 18, 8, 265, 20],⟨areaIndex (1,3,7),true,(104309/500000)⟩⟩, .regular ⟨.polynomial 44,[46, 257, 250, 17, 271, 258, 36],⟨areaIndex (0,7,8),true,(116073/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 258, 251, 16, 11, 259, 37],⟨areaIndex (5,7,8),true,(57011/500000)⟩⟩, .regular ⟨.polynomial 56,[281, 33, 266, 48, 4, 2, 24],⟨areaIndex (0,1,9),true,(191617/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[282, 253, 15, 2, 23, 264, 249],⟨areaIndex (2,7,8),true,(97977/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 3, 23, 265, 1, 254, 250],⟨areaIndex (7,8,9),true,(116791/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[206, 4, 266],⟨areaIndex (0,1,8),true,(363697/1000000)⟩⟩, .regular ⟨.polynomial 51,[40, 272, 9],⟨areaIndex (0,2,9),false,(162339/250000)⟩⟩,
   .regular ⟨.polynomial 40,[278, 6, 257],⟨areaIndex (0,3,7),true,(302073/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 251, 274],⟨areaIndex (3,7,9),false,(196057/500000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 275, 4],⟨areaIndex (0,8,9),true,(40733/125000)⟩⟩, .regular ⟨.polynomial 50,[10, 14, 1],⟨areaIndex (1,3,9),false,(611483/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),false,(611483/1000000)⟩, ⟨areaIndex (0,8,9),true,(40733/125000)⟩, ⟨areaIndex (3,7,9),false,(196057/500000)⟩,
   ⟨areaIndex (0,3,7),true,(302073/1000000)⟩, ⟨areaIndex (0,2,9),false,(162339/250000)⟩, ⟨areaIndex (0,1,8),true,(363697/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(116791/1000000)⟩, ⟨areaIndex (2,7,8),true,(97977/1000000)⟩, ⟨areaIndex (0,1,9),true,(191617/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(57011/500000)⟩, ⟨areaIndex (0,7,8),true,(116073/1000000)⟩, ⟨areaIndex (1,3,7),true,(104309/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[19, 268, 18],⟨areaIndex (2,3,4),true,(382683/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 262, 259],⟨areaIndex (3,4,7),true,(55887/200000)⟩⟩,
   .support 52 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [0, 37] ⟨areaIndex (0,3,4),true,(160323/1000000)⟩, .support 53 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [45, 37] ⟨areaIndex (1,3,9),true,(162127/1000000)⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(617317/1000000)⟩⟩, .regular ⟨.polynomial 29,[31],⟨areaIndex (2,3,4),false,(629013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[263, 17, 9, 218, 263],⟨areaIndex (0,1,7),false,(92447/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[264, 18, 10, 219, 297, 263],⟨areaIndex (0,2,7),false,(86453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[265, 28, 290, 13, 24, 282],⟨areaIndex (3,5,8),true,(99147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[49, 281, 19, 221, 40, 32, 28],⟨areaIndex (2,3,7),true,(22577/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[50, 282, 20, 222, 40, 6, 27],⟨areaIndex (3,7,9),true,(261717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[267, 1, 14, 35, 291, 37, 277],⟨areaIndex (4,5,7),true,(2912/15625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2912/15625)⟩, ⟨areaIndex (3,7,9),true,(261717/1000000)⟩, ⟨areaIndex (2,3,7),true,(22577/100000)⟩,
   ⟨areaIndex (3,5,8),true,(99147/1000000)⟩, ⟨areaIndex (0,2,7),false,(86453/250000)⟩, ⟨areaIndex (0,1,7),false,(92447/250000)⟩,
   ⟨areaIndex (2,3,4),false,(629013/1000000)⟩, ⟨areaIndex (2,4,5),false,(617317/1000000)⟩, ⟨areaIndex (1,3,9),true,(162127/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(160323/1000000)⟩, ⟨areaIndex (3,4,7),true,(55887/200000)⟩, ⟨areaIndex (2,3,4),true,(382683/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[47, 273, 22, 294, 269, 5],⟨areaIndex (0,1,8),false,(29189/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[48, 274, 23, 295, 302, 24],⟨areaIndex (1,3,8),true,(192503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[49, 275, 24, 296, 45, 4],⟨areaIndex (2,3,8),true,(98423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[50, 276, 25, 297, 12, 13],⟨areaIndex (3,4,8),true,(23447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[51, 277, 26, 298, 46, 5],⟨areaIndex (3,8,9),true,(41673/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,1, false⟩,[271, 6, 294, 20, 306, 25],⟨areaIndex (0,1,7),true,(155521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[272, 7, 295, 21, 49, 31],⟨areaIndex (0,2,7),true,(133153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[273, 8, 296, 22, 273],⟨areaIndex (0,3,7),false,(43247/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[274, 9, 297, 23, 277, 16],⟨areaIndex (1,3,7),false,(376371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[275, 10, 298, 24, 277, 292],⟨areaIndex (2,3,7),false,(412303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[276, 5, 23, 304, 276],⟨areaIndex (0,8,9),false,(242911/500000)⟩⟩, .regular ⟨.polynomial 30,[30, 284],⟨areaIndex (0,2,3),true,(697827/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(697827/1000000)⟩, ⟨areaIndex (0,8,9),false,(242911/500000)⟩, ⟨areaIndex (2,3,7),false,(412303/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(376371/1000000)⟩, ⟨areaIndex (0,3,7),false,(43247/100000)⟩, ⟨areaIndex (0,2,7),true,(133153/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(155521/1000000)⟩, ⟨areaIndex (3,8,9),true,(41673/200000)⟩, ⟨areaIndex (3,4,8),true,(23447/250000)⟩,
   ⟨areaIndex (2,3,8),true,(98423/500000)⟩, ⟨areaIndex (1,3,8),true,(192503/1000000)⟩, ⟨areaIndex (0,1,8),false,(29189/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[285, 30],⟨areaIndex (0,3,9),true,(716641/1000000)⟩⟩, .regular ⟨.polynomial 32,[32, 286],⟨areaIndex (2,3,5),true,(697827/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 38, 295],⟨areaIndex (0,2,4),true,(20057/50000)⟩⟩, .regular ⟨.polynomial 33,[12, 295, 11],⟨areaIndex (2,3,4),true,(191817/500000)⟩⟩,
   .regular ⟨.polynomial 34,[297, 295, 16],⟨areaIndex (2,4,5),true,(23273/62500)⟩⟩, .regular ⟨.polynomial 58,[13, 290, 287],⟨areaIndex (3,4,7),true,(69947/250000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 291, 39],⟨areaIndex (3,5,7),true,(306169/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 308, 44, 34, 285],⟨areaIndex (0,2,7),true,(66613/500000)⟩⟩,
   .regular ⟨.polynomial 7,[322, 303, 8, 307, 36],⟨areaIndex (1,2,3),true,(113261/1000000)⟩⟩, .regular ⟨.polynomial 43,[49, 19, 315, 307, 290],⟨areaIndex (3,5,8),true,(99217/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[323, 295, 316, 45, 14],⟨areaIndex (1,3,8),true,(97051/500000)⟩⟩, .regular ⟨.polynomial 12,[11, 296, 317, 25, 15],⟨areaIndex (2,3,8),true,(198613/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(198613/1000000)⟩, ⟨areaIndex (1,3,8),true,(97051/500000)⟩, ⟨areaIndex (3,5,8),true,(99217/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(113261/1000000)⟩, ⟨areaIndex (0,2,7),true,(66613/500000)⟩, ⟨areaIndex (3,5,7),true,(306169/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(69947/250000)⟩, ⟨areaIndex (2,4,5),true,(23273/62500)⟩, ⟨areaIndex (2,3,4),true,(191817/500000)⟩,
   ⟨areaIndex (0,2,4),true,(20057/50000)⟩, ⟨areaIndex (2,3,5),true,(697827/1000000)⟩, ⟨areaIndex (0,3,9),true,(716641/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 54,[33, 297, 318, 6, 16],⟨areaIndex (3,4,8),true,(94643/1000000)⟩⟩, .regular ⟨.polynomial 13,[319, 26, 12, 298, 17],⟨areaIndex (3,8,9),true,(210389/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[323, 304, 318, 12, 33],⟨areaIndex (0,3,5),true,(119139/1000000)⟩⟩, .regular ⟨.polynomial 49,[32, 41, 316, 50, 42],⟨areaIndex (1,7,9),false,(207893/500000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 42, 317, 30, 43],⟨areaIndex (2,7,9),false,(379383/1000000)⟩⟩, .regular ⟨.polynomial 14,[49, 312, 16, 316, 41],⟨areaIndex (0,2,9),true,(17267/125000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 321, 308, 10, 13, 45, 265],⟨areaIndex (0,4,7),true,(44253/250000)⟩⟩, .regular ⟨.polynomial 15,[304, 51, 315, 18, 8, 320, 20],⟨areaIndex (1,3,7),true,(105511/500000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 312, 305, 17, 326, 313, 38],⟨areaIndex (0,7,8),true,(2943/25000)⟩⟩, .regular ⟨.polynomial 38,[14, 313, 306, 16, 11, 314, 39],⟨areaIndex (5,7,8),true,(114991/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[336, 35, 321, 49, 4, 2, 24],⟨areaIndex (0,1,9),true,(197869/1000000)⟩⟩, .regular ⟨.polynomial 20,[337, 308, 14, 2, 23, 319, 304],⟨areaIndex (2,7,8),true,(98673/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(98673/1000000)⟩, ⟨areaIndex (0,1,9),true,(197869/1000000)⟩, ⟨areaIndex (5,7,8),true,(114991/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(2943/25000)⟩, ⟨areaIndex (1,3,7),true,(105511/500000)⟩, ⟨areaIndex (0,4,7),true,(44253/250000)⟩,
   ⟨areaIndex (0,2,9),true,(17267/125000)⟩, ⟨areaIndex (2,7,9),false,(379383/1000000)⟩, ⟨areaIndex (1,7,9),false,(207893/500000)⟩,
   ⟨areaIndex (0,3,5),true,(119139/1000000)⟩, ⟨areaIndex (3,8,9),true,(210389/1000000)⟩, ⟨areaIndex (3,4,8),true,(94643/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[44, 3, 23, 320, 1, 309, 305],⟨areaIndex (7,8,9),true,(11827/100000)⟩⟩, .regular ⟨.polynomial 45,[31, 4, 321],⟨areaIndex (0,1,8),true,(366241/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[42, 327, 9],⟨areaIndex (0,2,9),false,(126439/200000)⟩⟩, .regular ⟨.polynomial 40,[333, 6, 312],⟨areaIndex (0,3,7),true,(7593/25000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 306, 329],⟨areaIndex (3,7,9),false,(390467/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 330, 4],⟨areaIndex (0,8,9),true,(32899/100000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 14, 1],⟨areaIndex (1,3,9),false,(595231/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 323, 18],⟨areaIndex (2,3,4),true,(24141/62500)⟩⟩,
   .regular ⟨.polynomial 57,[19, 317, 314],⟨areaIndex (3,4,7),true,(280643/1000000)⟩⟩, .support 52 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [0, 37] ⟨areaIndex (0,3,4),true,(81001/500000)⟩,
   .support 53 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [47, 37] ⟨areaIndex (1,3,9),true,(41357/250000)⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(38359/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(38359/62500)⟩, ⟨areaIndex (1,3,9),true,(41357/250000)⟩, ⟨areaIndex (0,3,4),true,(81001/500000)⟩,
   ⟨areaIndex (3,4,7),true,(280643/1000000)⟩, ⟨areaIndex (2,3,4),true,(24141/62500)⟩, ⟨areaIndex (1,3,9),false,(595231/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(32899/100000)⟩, ⟨areaIndex (3,7,9),false,(390467/1000000)⟩, ⟨areaIndex (0,3,7),true,(7593/25000)⟩,
   ⟨areaIndex (0,2,9),false,(126439/200000)⟩, ⟨areaIndex (0,1,8),true,(366241/1000000)⟩, ⟨areaIndex (7,8,9),true,(11827/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[31],⟨areaIndex (2,3,4),false,(39227/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[318, 17, 9, 43, 318],⟨areaIndex (0,1,7),false,(365737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[319, 18, 10, 44, 352, 318],⟨areaIndex (0,2,7),false,(683/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[320, 28, 345, 13, 24, 337],⟨areaIndex (3,5,8),true,(99567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[51, 336, 19, 46, 40, 31, 28],⟨areaIndex (2,3,7),true,(57281/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[52, 337, 20, 47, 40, 6, 27],⟨areaIndex (3,7,9),true,(265217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[322, 1, 14, 34, 346, 37, 332],⟨areaIndex (4,5,7),true,(11709/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[47, 328, 22, 349, 324, 5],⟨areaIndex (0,1,8),false,(116089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[48, 329, 23, 350, 357, 24],⟨areaIndex (1,3,8),true,(194619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[49, 330, 24, 351, 45, 4],⟨areaIndex (2,3,8),true,(39867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[50, 331, 25, 352, 12, 13],⟨areaIndex (3,4,8),true,(23797/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[51, 332, 26, 353, 46, 5],⟨areaIndex (3,8,9),true,(105571/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(105571/500000)⟩, ⟨areaIndex (3,4,8),true,(23797/250000)⟩, ⟨areaIndex (2,3,8),true,(39867/200000)⟩,
   ⟨areaIndex (1,3,8),true,(194619/1000000)⟩, ⟨areaIndex (0,1,8),false,(116089/200000)⟩, ⟨areaIndex (4,5,7),true,(11709/62500)⟩,
   ⟨areaIndex (3,7,9),true,(265217/1000000)⟩, ⟨areaIndex (2,3,7),true,(57281/250000)⟩, ⟨areaIndex (3,5,8),true,(99567/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(683/2000)⟩, ⟨areaIndex (0,1,7),false,(365737/1000000)⟩, ⟨areaIndex (2,3,4),false,(39227/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,1, false⟩,[326, 6, 349, 20, 361, 25],⟨areaIndex (0,1,7),true,(79167/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[327, 7, 350, 21, 49, 31],⟨areaIndex (0,2,7),true,(135739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[328, 8, 351, 22, 328],⟨areaIndex (0,3,7),false,(42897/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[329, 9, 352, 23, 332, 16],⟨areaIndex (1,3,7),false,(93229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[330, 10, 353, 24, 332, 347],⟨areaIndex (2,3,7),false,(410227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[331, 5, 23, 359, 331],⟨areaIndex (0,8,9),false,(96609/200000)⟩⟩,
   .regular ⟨.polynomial 30,[30, 339],⟨areaIndex (0,2,3),true,(698523/1000000)⟩⟩, .regular ⟨.polynomial 31,[340, 30],⟨areaIndex (0,3,9),true,(17953/25000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 341],⟨areaIndex (2,3,5),true,(698523/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 38, 350],⟨areaIndex (0,2,4),true,(405751/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 350, 11],⟨areaIndex (2,3,4),true,(387523/1000000)⟩⟩, .regular ⟨.polynomial 34,[352, 350, 16],⟨areaIndex (2,4,5),true,(11667/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(11667/31250)⟩, ⟨areaIndex (2,3,4),true,(387523/1000000)⟩, ⟨areaIndex (0,2,4),true,(405751/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(698523/1000000)⟩, ⟨areaIndex (0,3,9),true,(17953/25000)⟩, ⟨areaIndex (0,2,3),true,(698523/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(96609/200000)⟩, ⟨areaIndex (2,3,7),false,(410227/1000000)⟩, ⟨areaIndex (1,3,7),false,(93229/250000)⟩,
   ⟨areaIndex (0,3,7),false,(42897/100000)⟩, ⟨areaIndex (0,2,7),true,(135739/1000000)⟩, ⟨areaIndex (0,1,7),true,(79167/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 58,[13, 345, 342],⟨areaIndex (3,4,7),true,(70297/250000)⟩⟩, .regular ⟨.polynomial 48,[21, 346, 39],⟨areaIndex (3,5,7),true,(153779/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 363, 44, 34, 340],⟨areaIndex (0,2,7),true,(135821/1000000)⟩⟩, .regular ⟨.polynomial 7,[377, 358, 8, 362, 36],⟨areaIndex (1,2,3),true,(58219/500000)⟩⟩,
   .regular ⟨.polynomial 43,[49, 19, 370, 362, 345],⟨areaIndex (3,5,8),true,(99637/1000000)⟩⟩, .regular ⟨.polynomial 10,[378, 350, 371, 45, 14],⟨areaIndex (1,3,8),true,(196207/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 351, 372, 25, 15],⟨areaIndex (2,3,8),true,(25139/125000)⟩⟩, .regular ⟨.polynomial 54,[33, 352, 373, 6, 16],⟨areaIndex (3,4,8),true,(48041/500000)⟩⟩,
   .regular ⟨.polynomial 13,[374, 26, 12, 353, 17],⟨areaIndex (3,8,9),true,(42637/200000)⟩⟩, .regular ⟨.polynomial 35,[378, 359, 373, 12, 33],⟨areaIndex (0,3,5),true,(59969/500000)⟩⟩,
   .regular ⟨.polynomial 49,[32, 41, 371, 50, 42],⟨areaIndex (1,7,9),false,(202791/500000)⟩⟩, .regular ⟨.polynomial 55,[32, 42, 372, 30, 43],⟨areaIndex (2,7,9),false,(4611/12500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(4611/12500)⟩, ⟨areaIndex (1,7,9),false,(202791/500000)⟩, ⟨areaIndex (0,3,5),true,(59969/500000)⟩,
   ⟨areaIndex (3,8,9),true,(42637/200000)⟩, ⟨areaIndex (3,4,8),true,(48041/500000)⟩, ⟨areaIndex (2,3,8),true,(25139/125000)⟩,
   ⟨areaIndex (1,3,8),true,(196207/1000000)⟩, ⟨areaIndex (3,5,8),true,(99637/1000000)⟩, ⟨areaIndex (1,2,3),true,(58219/500000)⟩,
   ⟨areaIndex (0,2,7),true,(135821/1000000)⟩, ⟨areaIndex (3,5,7),true,(153779/500000)⟩, ⟨areaIndex (3,4,7),true,(70297/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[49, 367, 16, 371, 41],⟨areaIndex (0,2,9),true,(28623/200000)⟩⟩, .regular ⟨.polynomial 37,[14, 376, 363, 10, 13, 45, 320],⟨areaIndex (0,4,7),true,(4467/25000)⟩⟩,
   .regular ⟨.polynomial 15,[359, 51, 370, 18, 8, 375, 20],⟨areaIndex (1,3,7),true,(214129/1000000)⟩⟩, .regular ⟨.polynomial 44,[47, 367, 360, 17, 381, 368, 38],⟨areaIndex (0,7,8),true,(59453/500000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 368, 361, 16, 11, 369, 39],⟨areaIndex (5,7,8),true,(115657/1000000)⟩⟩, .regular ⟨.polynomial 56,[391, 35, 376, 49, 4, 2, 24],⟨areaIndex (0,1,9),true,(101841/500000)⟩⟩,
   .regular ⟨.polynomial 20,[392, 363, 14, 2, 23, 374, 359],⟨areaIndex (2,7,8),true,(1552/15625)⟩⟩, .regular ⟨.polynomial 21,[44, 3, 23, 375, 1, 364, 360],⟨areaIndex (7,8,9),true,(23941/200000)⟩⟩,
   .regular ⟨.polynomial 45,[31, 4, 376],⟨areaIndex (0,1,8),true,(1157/3125)⟩⟩, .regular ⟨.polynomial 51,[42, 382, 9],⟨areaIndex (0,2,9),false,(30869/50000)⟩⟩,
   .regular ⟨.polynomial 40,[388, 6, 367],⟨areaIndex (0,3,7),true,(152453/500000)⟩⟩, .regular ⟨.polynomial 23,[0, 361, 384],⟨areaIndex (3,7,9),false,(389281/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(389281/1000000)⟩, ⟨areaIndex (0,3,7),true,(152453/500000)⟩, ⟨areaIndex (0,2,9),false,(30869/50000)⟩,
   ⟨areaIndex (0,1,8),true,(1157/3125)⟩, ⟨areaIndex (7,8,9),true,(23941/200000)⟩, ⟨areaIndex (2,7,8),true,(1552/15625)⟩,
   ⟨areaIndex (0,1,9),true,(101841/500000)⟩, ⟨areaIndex (5,7,8),true,(115657/1000000)⟩, ⟨areaIndex (0,7,8),true,(59453/500000)⟩,
   ⟨areaIndex (1,3,7),true,(214129/1000000)⟩, ⟨areaIndex (0,4,7),true,(4467/25000)⟩, ⟨areaIndex (0,2,9),true,(28623/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 24,[8, 385, 4],⟨areaIndex (0,8,9),true,(331611/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 14, 1],⟨areaIndex (1,3,9),false,(290367/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 378, 18],⟨areaIndex (2,3,4),true,(195097/500000)⟩⟩, .regular ⟨.polynomial 57,[19, 372, 369],⟨areaIndex (3,4,7),true,(141041/500000)⟩⟩,
   .support 52 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [0, 37] ⟨areaIndex (0,3,4),true,(163797/1000000)⟩, .support 53 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [47, 37] ⟨areaIndex (1,3,9),true,(21067/125000)⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(304903/500000)⟩⟩, .regular ⟨.polynomial 29,[31],⟨areaIndex (2,3,4),false,(19583/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[373, 17, 9, 43, 373],⟨areaIndex (0,1,7),false,(90361/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[374, 18, 10, 44, 407, 373],⟨areaIndex (0,2,7),false,(33699/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[375, 28, 400, 13, 24, 392],⟨areaIndex (3,5,8),true,(10003/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[51, 391, 19, 46, 40, 31, 28],⟨areaIndex (2,3,7),true,(116399/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(116399/500000)⟩, ⟨areaIndex (3,5,8),true,(10003/100000)⟩, ⟨areaIndex (0,2,7),false,(33699/100000)⟩,
   ⟨areaIndex (0,1,7),false,(90361/250000)⟩, ⟨areaIndex (2,3,4),false,(19583/31250)⟩, ⟨areaIndex (2,4,5),false,(304903/500000)⟩,
   ⟨areaIndex (1,3,9),true,(21067/125000)⟩, ⟨areaIndex (0,3,4),true,(163797/1000000)⟩, ⟨areaIndex (3,4,7),true,(141041/500000)⟩,
   ⟨areaIndex (2,3,4),true,(195097/500000)⟩, ⟨areaIndex (1,3,9),false,(290367/500000)⟩, ⟨areaIndex (0,8,9),true,(331611/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[52, 392, 20, 47, 40, 6, 27],⟨areaIndex (3,7,9),true,(26877/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[377, 1, 14, 34, 401, 37, 387],⟨areaIndex (4,5,7),true,(188043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[47, 383, 22, 404, 379, 5],⟨areaIndex (0,1,8),false,(577067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[48, 384, 23, 405, 412, 24],⟨areaIndex (1,3,8),true,(2461/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[49, 385, 24, 406, 45, 4],⟨areaIndex (2,3,8),true,(50477/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[50, 386, 25, 407, 12, 13],⟨areaIndex (3,4,8),true,(19333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[51, 387, 26, 408, 46, 5],⟨areaIndex (3,8,9),true,(53489/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,1, false⟩,[381, 6, 404, 20, 416, 25],⟨areaIndex (0,1,7),true,(40221/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[382, 7, 405, 21, 49, 31],⟨areaIndex (0,2,7),true,(68979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[383, 8, 406, 22, 383],⟨areaIndex (0,3,7),false,(425417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[384, 9, 407, 23, 420, 42, 405],⟨areaIndex (1,2,7),true,(95769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[385, 10, 408, 24, 388, 17],⟨areaIndex (1,3,7),false,(46267/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(46267/125000)⟩, ⟨areaIndex (1,2,7),true,(95769/1000000)⟩, ⟨areaIndex (0,3,7),false,(425417/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(68979/500000)⟩, ⟨areaIndex (0,1,7),true,(40221/250000)⟩, ⟨areaIndex (3,8,9),true,(53489/250000)⟩,
   ⟨areaIndex (3,4,8),true,(19333/200000)⟩, ⟨areaIndex (2,3,8),true,(50477/250000)⟩, ⟨areaIndex (1,3,8),true,(2461/12500)⟩,
   ⟨areaIndex (0,1,8),false,(577067/1000000)⟩, ⟨areaIndex (4,5,7),true,(188043/1000000)⟩, ⟨areaIndex (3,7,9),true,(26877/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[386, 11, 409, 25, 388, 403],⟨areaIndex (2,3,7),false,(102183/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[387, 6, 24, 415, 387],⟨areaIndex (0,8,9),false,(480231/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 395],⟨areaIndex (0,2,3),true,(349589/500000)⟩⟩, .regular ⟨.polynomial 31,[396, 31],⟨areaIndex (0,3,9),true,(143911/200000)⟩⟩,
   .regular ⟨.polynomial 32,[33, 397],⟨areaIndex (2,3,5),true,(349589/500000)⟩⟩, .regular ⟨.polynomial 42,[8, 39, 406],⟨areaIndex (0,2,4),true,(204819/500000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 406, 12],⟨areaIndex (2,3,4),true,(391573/1000000)⟩⟩, .regular ⟨.polynomial 34,[408, 406, 17],⟨areaIndex (2,4,5),true,(374043/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 401, 398],⟨areaIndex (3,4,7),true,(56533/200000)⟩⟩, .regular ⟨.polynomial 48,[22, 402, 40],⟨areaIndex (3,5,7),true,(308687/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 419, 45, 35, 396],⟨areaIndex (0,2,7),true,(34509/250000)⟩⟩, .regular ⟨.polynomial 7,[433, 414, 8, 418, 37],⟨areaIndex (1,2,3),true,(11933/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(11933/100000)⟩, ⟨areaIndex (0,2,7),true,(34509/250000)⟩, ⟨areaIndex (3,5,7),true,(308687/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(56533/200000)⟩, ⟨areaIndex (2,4,5),true,(374043/1000000)⟩, ⟨areaIndex (2,3,4),true,(391573/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(204819/500000)⟩, ⟨areaIndex (2,3,5),true,(349589/500000)⟩, ⟨areaIndex (0,3,9),true,(143911/200000)⟩,
   ⟨areaIndex (0,2,3),true,(349589/500000)⟩, ⟨areaIndex (0,8,9),false,(480231/1000000)⟩, ⟨areaIndex (2,3,7),false,(102183/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 59,[0, 413, 13, 5, 11],⟨areaIndex (1,2,4),true,(1189/10000)⟩⟩, .regular ⟨.polynomial 43,[51, 21, 427, 419, 402],⟨areaIndex (3,5,8),true,(50061/500000)⟩⟩,
   .regular ⟨.polynomial 10,[435, 407, 428, 47, 16],⟨areaIndex (1,3,8),true,(7941/40000)⟩⟩, .regular ⟨.polynomial 12,[12, 408, 429, 27, 17],⟨areaIndex (2,3,8),true,(101869/500000)⟩⟩,
   .regular ⟨.polynomial 54,[35, 409, 430, 7, 18],⟨areaIndex (3,4,8),true,(61/625)⟩⟩, .regular ⟨.polynomial 13,[431, 28, 13, 410, 19],⟨areaIndex (3,8,9),true,(27007/125000)⟩⟩,
   .regular ⟨.polynomial 35,[435, 416, 430, 13, 35],⟨areaIndex (0,3,5),true,(120813/1000000)⟩⟩, .regular ⟨.polynomial 49,[34, 43, 428, 52, 44],⟨areaIndex (1,7,9),false,(396153/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[34, 44, 429, 32, 45],⟨areaIndex (2,7,9),false,(179619/500000)⟩⟩, .regular ⟨.polynomial 14,[51, 424, 17, 428, 43],⟨areaIndex (0,2,9),true,(147849/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 433, 420, 11, 14, 47, 377],⟨areaIndex (0,4,7),true,(36009/200000)⟩⟩, .regular ⟨.polynomial 15,[416, 53, 427, 19, 8, 432, 21],⟨areaIndex (1,3,7),true,(54309/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(54309/250000)⟩, ⟨areaIndex (0,4,7),true,(36009/200000)⟩, ⟨areaIndex (0,2,9),true,(147849/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(179619/500000)⟩, ⟨areaIndex (1,7,9),false,(396153/1000000)⟩, ⟨areaIndex (0,3,5),true,(120813/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(27007/125000)⟩, ⟨areaIndex (3,4,8),true,(61/625)⟩, ⟨areaIndex (2,3,8),true,(101869/500000)⟩,
   ⟨areaIndex (1,3,8),true,(7941/40000)⟩, ⟨areaIndex (3,5,8),true,(50061/500000)⟩, ⟨areaIndex (1,2,4),true,(1189/10000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 44,[49, 424, 417, 18, 438, 425, 40],⟨areaIndex (0,7,8),true,(23969/200000)⟩⟩, .regular ⟨.polynomial 38,[15, 425, 418, 17, 11, 426, 41],⟨areaIndex (5,7,8),true,(5809/50000)⟩⟩,
   .regular ⟨.polynomial 56,[448, 37, 433, 51, 4, 2, 25],⟨areaIndex (0,1,9),true,(20911/100000)⟩⟩, .regular ⟨.polynomial 20,[449, 420, 15, 2, 24, 431, 416],⟨areaIndex (2,7,8),true,(19983/200000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 3, 24, 432, 1, 421, 417],⟨areaIndex (7,8,9),true,(121029/1000000)⟩⟩, .regular ⟨.polynomial 45,[33, 4, 433],⟨areaIndex (0,1,8),true,(373729/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[44, 439, 9],⟨areaIndex (0,2,9),false,(150807/250000)⟩⟩, .regular ⟨.polynomial 40,[445, 6, 424],⟨areaIndex (0,3,7),true,(61169/200000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 418, 441],⟨areaIndex (3,7,9),false,(194171/500000)⟩⟩, .regular ⟨.polynomial 24,[8, 442, 4],⟨areaIndex (0,8,9),true,(166937/500000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 14, 1],⟨areaIndex (1,3,9),false,(567259/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 428, 425],⟨areaIndex (3,4,7),true,(709/2500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(709/2500)⟩, ⟨areaIndex (1,3,9),false,(567259/1000000)⟩, ⟨areaIndex (0,8,9),true,(166937/500000)⟩,
   ⟨areaIndex (3,7,9),false,(194171/500000)⟩, ⟨areaIndex (0,3,7),true,(61169/200000)⟩, ⟨areaIndex (0,2,9),false,(150807/250000)⟩,
   ⟨areaIndex (0,1,8),true,(373729/1000000)⟩, ⟨areaIndex (7,8,9),true,(121029/1000000)⟩, ⟨areaIndex (2,7,8),true,(19983/200000)⟩,
   ⟨areaIndex (0,1,9),true,(20911/100000)⟩, ⟨areaIndex (5,7,8),true,(5809/50000)⟩, ⟨areaIndex (0,7,8),true,(23969/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 41,[22, 429, 10],⟨areaIndex (3,5,7),true,(154651/500000)⟩⟩, .support 52 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [1, 39] ⟨areaIndex (0,3,4),true,(5177/31250)⟩,
   .support 53 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [49, 38] ⟨areaIndex (1,3,9),true,(6861/40000)⟩, .regular ⟨.polynomial 28,[34],⟨areaIndex (3,4,5),false,(150411/500000)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(625957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[430, 17, 9, 45, 430],⟨areaIndex (0,1,7),false,(178699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[431, 18, 10, 46, 20, 449, 445],⟨areaIndex (2,7,9),true,(26633/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[432, 28, 457, 13, 24, 449],⟨areaIndex (3,5,8),true,(100543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[53, 448, 19, 48, 41, 32, 28],⟨areaIndex (2,3,7),true,(23631/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[54, 449, 20, 49, 41, 6, 27],⟨areaIndex (3,7,9),true,(13613/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[434, 1, 14, 35, 458, 38, 444],⟨areaIndex (4,5,7),true,(94287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[49, 440, 22, 461, 436, 5],⟨areaIndex (0,1,8),false,(35853/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(35853/62500)⟩, ⟨areaIndex (4,5,7),true,(94287/500000)⟩, ⟨areaIndex (3,7,9),true,(13613/50000)⟩,
   ⟨areaIndex (2,3,7),true,(23631/100000)⟩, ⟨areaIndex (3,5,8),true,(100543/1000000)⟩, ⟨areaIndex (2,7,9),true,(26633/250000)⟩,
   ⟨areaIndex (0,1,7),false,(178699/500000)⟩, ⟨areaIndex (2,3,4),false,(625957/1000000)⟩, ⟨areaIndex (3,4,5),false,(150411/500000)⟩,
   ⟨areaIndex (1,3,9),true,(6861/40000)⟩, ⟨areaIndex (0,3,4),true,(5177/31250)⟩, ⟨areaIndex (3,5,7),true,(154651/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[50, 441, 23, 462, 469, 24],⟨areaIndex (1,3,8),true,(49801/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[51, 442, 24, 463, 46, 4],⟨areaIndex (2,3,8),true,(102253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[52, 443, 25, 464, 12, 14],⟨areaIndex (3,4,8),true,(98213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[53, 444, 26, 465, 47, 5],⟨areaIndex (3,8,9),true,(216819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,1, false⟩,[438, 6, 461, 20, 473, 25],⟨areaIndex (0,1,7),true,(32647/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[439, 7, 462, 21, 50, 31],⟨areaIndex (0,2,7),true,(70023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[440, 8, 463, 22, 440],⟨areaIndex (0,3,7),false,(421927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[441, 9, 464, 23, 477, 43, 462],⟨areaIndex (1,2,7),true,(9611/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[442, 10, 465, 24, 445, 17],⟨areaIndex (1,3,7),false,(367723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[443, 11, 466, 25, 445, 460],⟨areaIndex (2,3,7),false,(101887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[444, 6, 24, 472, 444],⟨areaIndex (0,8,9),false,(59671/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[414, 22, 458, 14, 18, 19],⟨areaIndex (3,4,7),false,(59633/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(59633/125000)⟩, ⟨areaIndex (0,8,9),false,(59671/125000)⟩, ⟨areaIndex (2,3,7),false,(101887/250000)⟩,
   ⟨areaIndex (1,3,7),false,(367723/1000000)⟩, ⟨areaIndex (1,2,7),true,(9611/100000)⟩, ⟨areaIndex (0,3,7),false,(421927/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(70023/500000)⟩, ⟨areaIndex (0,1,7),true,(32647/200000)⟩, ⟨areaIndex (3,8,9),true,(216819/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(98213/1000000)⟩, ⟨areaIndex (2,3,8),true,(102253/500000)⟩, ⟨areaIndex (1,3,8),true,(49801/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 450, 453, 9, 48, 47, 4],⟨areaIndex (1,2,8),true,(105079/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 454],⟨areaIndex (0,2,3),true,(139953/200000)⟩⟩,
   .regular ⟨.polynomial 31,[455, 33],⟨areaIndex (0,3,9),true,(720879/1000000)⟩⟩, .regular ⟨.polynomial 32,[35, 456],⟨areaIndex (2,3,5),true,(139953/200000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 41, 465],⟨areaIndex (0,2,4),true,(413091/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 465, 14],⟨areaIndex (2,3,4),true,(395719/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[467, 465, 19],⟨areaIndex (2,4,5),true,(187287/500000)⟩⟩, .regular ⟨.polynomial 58,[16, 460, 457],⟨areaIndex (3,4,7),true,(284213/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 461, 42],⟨areaIndex (3,5,7),true,(309723/1000000)⟩⟩, .regular ⟨.polynomial 7,[491, 472, 7, 476, 38],⟨areaIndex (1,2,3),true,(122221/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 471, 14, 4, 12],⟨areaIndex (1,2,4),true,(12121/100000)⟩⟩, .regular ⟨.polynomial 43,[52, 22, 485, 477, 460],⟨areaIndex (3,5,8),true,(25159/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(25159/250000)⟩, ⟨areaIndex (1,2,4),true,(12121/100000)⟩, ⟨areaIndex (1,2,3),true,(122221/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(309723/1000000)⟩, ⟨areaIndex (3,4,7),true,(284213/1000000)⟩, ⟨areaIndex (2,4,5),true,(187287/500000)⟩,
   ⟨areaIndex (2,3,4),true,(395719/1000000)⟩, ⟨areaIndex (0,2,4),true,(413091/1000000)⟩, ⟨areaIndex (2,3,5),true,(139953/200000)⟩,
   ⟨areaIndex (0,3,9),true,(720879/1000000)⟩, ⟨areaIndex (0,2,3),true,(139953/200000)⟩, ⟨areaIndex (1,2,8),true,(105079/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 10,[493, 465, 486, 48, 17],⟨areaIndex (1,3,8),true,(50213/250000)⟩⟩, .regular ⟨.polynomial 12,[11, 466, 487, 28, 18],⟨areaIndex (2,3,8),true,(206327/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[36, 467, 488, 6, 19],⟨areaIndex (3,4,8),true,(2479/25000)⟩⟩, .regular ⟨.polynomial 13,[489, 29, 12, 468, 20],⟨areaIndex (3,8,9),true,(27363/125000)⟩⟩,
   .regular ⟨.polynomial 55,[44, 33, 485, 31, 43],⟨areaIndex (0,2,7),true,(35123/250000)⟩⟩, .regular ⟨.polynomial 14,[50, 480, 14, 484, 42],⟨areaIndex (0,2,9),true,(38117/250000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 492, 478, 499, 17, 40, 466],⟨areaIndex (1,4,8),true,(103653/1000000)⟩⟩, .regular ⟨.polynomial 15,[472, 52, 483, 16, 6, 488, 20],⟨areaIndex (1,3,7),true,(55077/250000)⟩⟩,
   .regular ⟨.polynomial 44,[48, 480, 473, 15, 494, 481, 39],⟨areaIndex (0,7,8),true,(120631/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 481, 474, 14, 9, 482, 40],⟨areaIndex (5,7,8),true,(116619/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[504, 36, 489, 50, 4, 2, 24],⟨areaIndex (0,1,9),true,(214339/1000000)⟩⟩, .regular ⟨.polynomial 20,[505, 476, 13, 2, 21, 487, 472],⟨areaIndex (2,7,8),true,(314/3125)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(314/3125)⟩, ⟨areaIndex (0,1,9),true,(214339/1000000)⟩, ⟨areaIndex (5,7,8),true,(116619/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(120631/1000000)⟩, ⟨areaIndex (1,3,7),true,(55077/250000)⟩, ⟨areaIndex (1,4,8),true,(103653/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(38117/250000)⟩, ⟨areaIndex (0,2,7),true,(35123/250000)⟩, ⟨areaIndex (3,8,9),true,(27363/125000)⟩,
   ⟨areaIndex (3,4,8),true,(2479/25000)⟩, ⟨areaIndex (2,3,8),true,(206327/1000000)⟩, ⟨areaIndex (1,3,8),true,(50213/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 21,[45, 3, 21, 488, 1, 477, 473],⟨areaIndex (7,8,9),true,(122281/1000000)⟩⟩, .regular ⟨.polynomial 45,[32, 4, 489],⟨areaIndex (0,1,8),true,(188433/500000)⟩⟩,
   .regular ⟨.polynomial 61,[9, 5, 2],⟨areaIndex (0,2,8),true,(361603/1000000)⟩⟩, .regular ⟨.polynomial 40,[501, 6, 480],⟨areaIndex (0,3,7),true,(306631/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 474, 497],⟨areaIndex (3,7,9),false,(96889/250000)⟩⟩, .regular ⟨.polynomial 24,[8, 498, 4],⟨areaIndex (0,8,9),true,(41989/125000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 11, 15],⟨areaIndex (1,3,4),true,(80733/200000)⟩⟩, .regular ⟨.polynomial 25,[17, 491, 16],⟨areaIndex (2,3,4),true,(398487/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[491, 8, 10],⟨areaIndex (2,5,8),true,(310099/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 486, 483],⟨areaIndex (3,4,7),true,(7129/25000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 487, 12],⟨areaIndex (3,5,7),true,(62051/200000)⟩⟩, .support 52 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [1, 40] ⟨areaIndex (0,3,4),true,(41887/250000)⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(41887/250000)⟩, ⟨areaIndex (3,5,7),true,(62051/200000)⟩, ⟨areaIndex (3,4,7),true,(7129/25000)⟩,
   ⟨areaIndex (2,5,8),true,(310099/1000000)⟩, ⟨areaIndex (2,3,4),true,(398487/1000000)⟩, ⟨areaIndex (1,3,4),true,(80733/200000)⟩,
   ⟨areaIndex (0,8,9),true,(41989/125000)⟩, ⟨areaIndex (3,7,9),false,(96889/250000)⟩, ⟨areaIndex (0,3,7),true,(306631/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(361603/1000000)⟩, ⟨areaIndex (0,1,8),true,(188433/500000)⟩, ⟨areaIndex (7,8,9),true,(122281/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.support 64 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [16, 7] ⟨areaIndex (1,7,9),true,(27369/200000)⟩, .support 53 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [51, 40] ⟨areaIndex (1,3,9),true,(87197/500000)⟩,
   .regular ⟨.polynomial 28,[34],⟨areaIndex (3,4,5),false,(60047/200000)⟩⟩, .regular ⟨.polynomial 29,[32],⟨areaIndex (2,3,4),false,(312713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[489, 20, 12, 47, 22, 507, 503],⟨areaIndex (2,7,9),true,(107879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[53, 505, 20, 48, 39, 31, 27],⟨areaIndex (2,3,7),true,(47957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[54, 506, 21, 49, 39, 4, 26],⟨areaIndex (3,7,9),true,(55131/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[48, 496, 22, 517, 524, 23],⟨areaIndex (1,3,8),true,(201529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[49, 497, 23, 518, 26, 507, 3],⟨areaIndex (2,8,9),true,(109387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[50, 498, 24, 519, 9, 11],⟨areaIndex (3,4,8),true,(12473/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[51, 499, 25, 520, 43, 3],⟨areaIndex (3,8,9),true,(219653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,1, false⟩,[493, 4, 516, 19, 528, 24],⟨areaIndex (0,1,7),true,(165481/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(165481/1000000)⟩, ⟨areaIndex (3,8,9),true,(219653/1000000)⟩, ⟨areaIndex (3,4,8),true,(12473/125000)⟩,
   ⟨areaIndex (2,8,9),true,(109387/1000000)⟩, ⟨areaIndex (1,3,8),true,(201529/1000000)⟩, ⟨areaIndex (3,7,9),true,(55131/200000)⟩,
   ⟨areaIndex (2,3,7),true,(47957/200000)⟩, ⟨areaIndex (2,7,9),true,(107879/1000000)⟩, ⟨areaIndex (2,3,4),false,(312713/500000)⟩,
   ⟨areaIndex (3,4,5),false,(60047/200000)⟩, ⟨areaIndex (1,3,9),true,(87197/500000)⟩, ⟨areaIndex (1,7,9),true,(27369/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[494, 5, 517, 20, 530, 38, 515],⟨areaIndex (1,2,7),true,(24113/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[495, 6, 518, 21, 497, 512],⟨areaIndex (2,3,7),false,(406557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[465, 15, 509, 8, 10, 11],⟨areaIndex (3,4,7),false,(475327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[0, 501, 504, 5, 41, 40, 2],⟨areaIndex (1,2,8),true,(106337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[1, 502, 505, 6, 1],⟨areaIndex (3,4,8),false,(289327/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(289327/1000000)⟩, ⟨areaIndex (1,2,8),true,(106337/1000000)⟩, ⟨areaIndex (3,4,7),false,(475327/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(406557/1000000)⟩, ⟨areaIndex (1,2,7),true,(24113/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(165481/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(188433/500000)⟩, ⟨areaIndex (0,2,3),true,(139953/200000)⟩, ⟨areaIndex (0,2,8),true,(361603/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(41887/250000)⟩, ⟨areaIndex (0,3,7),true,(306631/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(720879/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(41989/125000)⟩, ⟨areaIndex (1,2,7),true,(24113/250000)⟩, ⟨areaIndex (1,2,8),true,(106337/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(80733/200000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(55077/250000)⟩, ⟨areaIndex (1,3,8),true,(201529/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(27369/200000)⟩, ⟨areaIndex (2,3,4),true,(398487/1000000)⟩, ⟨areaIndex (2,3,4),false,(312713/500000)⟩,
   ⟨areaIndex (2,3,7),false,(406557/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(310099/1000000)⟩, ⟨areaIndex (2,8,9),true,(109387/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(7129/25000)⟩, ⟨areaIndex (3,4,8),true,(12473/125000)⟩,
   ⟨areaIndex (3,4,8),false,(289327/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(55131/200000)⟩,
   ⟨areaIndex (3,7,9),false,(96889/250000)⟩, ⟨areaIndex (3,8,9),true,(219653/1000000)⟩]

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
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmmStage0
