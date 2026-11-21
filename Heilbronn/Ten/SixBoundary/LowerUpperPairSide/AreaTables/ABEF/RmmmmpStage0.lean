module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmmmpStage0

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,2,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,5),false,(519185642973/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519185642973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,3,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 1 3 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 8 0 2 3 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 8 0 3 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 1 3 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 7 0 1 2 3

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 1 2 3

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 1 3 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,3,5)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,1,3,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-105741/100000),[(0,1,3)]), ((105741/100000),[(0,1,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-1),[(0,4,5),(0,5,7)]), ((-1156/625),[(0,4,5)]), ((1156/625),[(4,5,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 7)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (2,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 3 1 2 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 5 0 2 3 4

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 7 0 1 3 4

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 7 9 0 1 2 3

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,2,3,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,2,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,3,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,3,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (3,4,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,5,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,1,3,7,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,4,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,4,7,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation65 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,3,5,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,5,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,3,5) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,2,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation72 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 7 1 3 4 5

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,1,3) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,2,3) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (2,3,5) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 3 2 4 5 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,1,3,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,2,3,7)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,3,4,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (1,3,7,9)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (1,3,4) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 3 7 0 1 2 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (0,3,5,7)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 7 1 2 3 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 3 7 0 1 4 5

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 4 7 1 2 3 5

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (2,3,4) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 1 8 0 2 3 7

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 2 4 0 1 3 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .affine (2,3,4,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (2,3,5,7)

def clause98 : Clause := [(relation98.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 15],⟨areaIndex (7,8,9),false,(187337/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 39, 29],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 36, 16],⟨areaIndex (0,3,7),false,(601187/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 42, 37],⟨areaIndex (3,7,9),false,(415187/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 42, 17],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩, .regular ⟨.polynomial 4,[51, 42, 50, 45, 12],⟨areaIndex (0,1,9),true,(17941/125000)⟩⟩,
   .regular ⟨.polynomial 5,[51, 40, 0, 45, 11],⟨areaIndex (0,1,7),true,(6643/50000)⟩⟩, .regular ⟨.polynomial 6,[52, 34, 51, 37, 10],⟨areaIndex (0,1,4),true,(139237/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 34, 1, 36, 6],⟨areaIndex (1,3,7),true,(110727/1000000)⟩⟩, .regular ⟨.polynomial 8,[55, 32, 51, 40, 15],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 1, 49, 0, 19],⟨areaIndex (2,3,7),true,(60347/500000)⟩⟩, .regular ⟨.polynomial 10,[56, 34, 48, 1, 18],⟨areaIndex (1,3,9),true,(19143/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(19143/125000)⟩, ⟨areaIndex (2,3,7),true,(60347/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (1,3,7),true,(110727/1000000)⟩, ⟨areaIndex (0,1,4),true,(139237/1000000)⟩, ⟨areaIndex (0,1,7),true,(6643/50000)⟩,
   ⟨areaIndex (0,1,9),true,(17941/125000)⟩, ⟨areaIndex (0,8,9),false,(601187/1000000)⟩, ⟨areaIndex (3,7,9),false,(415187/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(601187/1000000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩, ⟨areaIndex (7,8,9),false,(187337/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[57, 27, 50, 3, 9],⟨areaIndex (1,3,8),true,(62243/500000)⟩⟩, .regular ⟨.polynomial 12,[52, 1, 50, 4, 22],⟨areaIndex (3,7,9),true,(135803/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 29, 52, 3, 11],⟨areaIndex (2,3,8),true,(31507/250000)⟩⟩, .regular ⟨.polynomial 14,[53, 1, 52, 30, 12],⟨areaIndex (3,8,9),true,(25673/200000)⟩⟩,
   .regular ⟨.polynomial 15,[55, 27, 50, 34, 12],⟨areaIndex (0,4,7),true,(124989/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 40, 54, 48, 19],⟨areaIndex (0,2,9),true,(110637/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[33, 12, 44, 55, 5, 52, 13],⟨areaIndex (1,3,7),true,(148817/1000000)⟩⟩, .regular ⟨.polynomial 18,[42, 62, 56, 51, 1, 6, 26],⟨areaIndex (1,8,9),true,(14491/125000)⟩⟩,
   .regular ⟨.polynomial 19,[59, 0, 54, 7, 57, 46, 18],⟨areaIndex (3,7,9),true,(156179/1000000)⟩⟩, .regular ⟨.polynomial 20,[50, 42, 37, 54, 2, 43, 22],⟨areaIndex (1,5,7),true,(122143/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[68, 40, 12, 5, 67, 43, 29],⟨areaIndex (1,4,7),true,(115271/1000000)⟩⟩, .regular ⟨.polynomial 22,[69, 38, 13, 58, 65, 49, 32],⟨areaIndex (2,7,8),true,(18853/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(18853/200000)⟩, ⟨areaIndex (1,4,7),true,(115271/1000000)⟩, ⟨areaIndex (1,5,7),true,(122143/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(156179/1000000)⟩, ⟨areaIndex (1,8,9),true,(14491/125000)⟩, ⟨areaIndex (1,3,7),true,(148817/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(110637/1000000)⟩, ⟨areaIndex (0,4,7),true,(124989/1000000)⟩, ⟨areaIndex (3,8,9),true,(25673/200000)⟩,
   ⟨areaIndex (2,3,8),true,(31507/250000)⟩, ⟨areaIndex (3,7,9),true,(135803/1000000)⟩, ⟨areaIndex (1,3,8),true,(62243/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[12, 59, 61, 50, 18, 39, 33],⟨areaIndex (7,8,9),true,(104639/1000000)⟩⟩, .regular ⟨.polynomial 24,[70, 33, 28],⟨areaIndex (0,3,5),false,(2548/3125)⟩⟩,
   .regular ⟨.polynomial 25,[35, 64, 13],⟨areaIndex (0,1,8),false,(662993/1000000)⟩⟩, .regular ⟨.polynomial 26,[20, 62, 53],⟨areaIndex (0,1,8),true,(15943/50000)⟩⟩,
   .regular ⟨.polynomial 27,[33, 62, 7],⟨areaIndex (0,3,7),false,(67251/125000)⟩⟩, .regular ⟨.polynomial 28,[64, 63, 4],⟨areaIndex (0,8,9),true,(290639/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 56, 42],⟨areaIndex (1,4,8),true,(301271/1000000)⟩⟩, .support 30 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (105741/100000)⟩ [76, 36] ⟨areaIndex (0,1,9),true,(22169/125000)⟩,
   .regular ⟨.polynomial 31,[22],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 32,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[58],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 33,[60],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (0,1,9),true,(22169/125000)⟩, ⟨areaIndex (1,4,8),true,(301271/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(290639/1000000)⟩, ⟨areaIndex (0,3,7),false,(67251/125000)⟩, ⟨areaIndex (0,1,8),true,(15943/50000)⟩,
   ⟨areaIndex (0,1,8),false,(662993/1000000)⟩, ⟨areaIndex (0,3,5),false,(2548/3125)⟩, ⟨areaIndex (7,8,9),true,(104639/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[45, 17, 75, 29, 28, 40],⟨areaIndex (1,4,7),false,(87251/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[46, 18, 76, 30, 81, 40],⟨areaIndex (1,5,7),false,(246669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,5, false⟩,[47, 25, 76, 10, 46, 12],⟨areaIndex (0,5,8),false,(334399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[12, 65, 74, 32, 47, 0],⟨areaIndex (0,5,7),false,(276999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[13, 66, 75, 33, 82, 30, 25],⟨areaIndex (2,3,7),true,(192139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[14, 67, 76, 34, 78, 29, 25],⟨areaIndex (3,7,9),true,(13199/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[13, 57, 77, 80, 16, 2],⟨areaIndex (0,5,8),false,(314619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[14, 58, 78, 81, 88, 24],⟨areaIndex (1,3,8),true,(145689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[15, 59, 79, 82, 36, 48, 7],⟨areaIndex (1,4,8),false,(636493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,5, false⟩,[16, 60, 80, 83, 89, 48, 7],⟨areaIndex (1,5,8),false,(358527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[17, 61, 81, 84, 88, 5],⟨areaIndex (2,3,8),true,(153177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[18, 62, 82, 85, 84, 5],⟨areaIndex (3,8,9),true,(15647/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(15647/100000)⟩, ⟨areaIndex (2,3,8),true,(153177/1000000)⟩, ⟨areaIndex (1,5,8),false,(358527/500000)⟩,
   ⟨areaIndex (1,4,8),false,(636493/1000000)⟩, ⟨areaIndex (1,3,8),true,(145689/1000000)⟩, ⟨areaIndex (0,5,8),false,(314619/500000)⟩,
   ⟨areaIndex (3,7,9),true,(13199/62500)⟩, ⟨areaIndex (2,3,7),true,(192139/1000000)⟩, ⟨areaIndex (0,5,7),false,(276999/500000)⟩,
   ⟨areaIndex (0,5,8),false,(334399/500000)⟩, ⟨areaIndex (1,5,7),false,(246669/500000)⟩, ⟨areaIndex (1,4,7),false,(87251/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[53, 6, 82, 87, 53],⟨areaIndex (0,3,7),false,(483003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[54, 7, 83, 88, 95, 39, 80],⟨areaIndex (1,2,7),true,(11809/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[55, 8, 84, 89, 59, 38],⟨areaIndex (1,3,7),false,(205057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[56, 3, 21, 89, 56],⟨areaIndex (0,8,9),false,(537717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[56, 69, 21, 8, 83, 75, 72],⟨areaIndex (2,8,9),true,(123299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[8, 65, 79, 30, 43, 78, 6],⟨areaIndex (2,3,7),true,(6253/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[9, 66, 80, 31, 85, 74, 1],⟨areaIndex (2,7,9),true,(3927/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[9, 65, 81, 33, 63, 12],⟨areaIndex (0,5,7),false,(106671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[57, 74, 77, 2, 102, 101, 48],⟨areaIndex (0,1,7),true,(41979/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[58, 75, 78, 3, 24, 86, 84],⟨areaIndex (1,5,7),true,(168451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[59, 76, 79, 4, 22, 23],⟨areaIndex (4,5,7),false,(235587/1000000)⟩⟩, .support 34 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1156/625)⟩ [0, 3] ⟨areaIndex (0,4,5),false,(6621/20000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(6621/20000)⟩, ⟨areaIndex (4,5,7),false,(235587/1000000)⟩, ⟨areaIndex (1,5,7),true,(168451/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(41979/250000)⟩, ⟨areaIndex (0,5,7),false,(106671/200000)⟩, ⟨areaIndex (2,7,9),true,(3927/31250)⟩,
   ⟨areaIndex (2,3,7),true,(6253/31250)⟩, ⟨areaIndex (2,8,9),true,(123299/1000000)⟩, ⟨areaIndex (0,8,9),false,(537717/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(205057/500000)⟩, ⟨areaIndex (1,2,7),true,(11809/125000)⟩, ⟨areaIndex (0,3,7),false,(483003/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[36, 75],⟨areaIndex (0,2,3),true,(138823/200000)⟩⟩, .regular ⟨.polynomial 0,[76, 36],⟨areaIndex (0,3,9),true,(704489/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 77],⟨areaIndex (2,3,4),true,(138823/200000)⟩⟩, .regular ⟨.polynomial 37,[39, 78],⟨areaIndex (2,3,5),true,(138823/200000)⟩⟩,
   .regular ⟨.polynomial 38,[85, 9, 75],⟨areaIndex (2,4,9),true,(19479/62500)⟩⟩, .regular ⟨.polynomial 8,[111, 88, 4, 96, 71],⟨areaIndex (1,2,3),true,(105477/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 88, 107, 3, 32],⟨areaIndex (0,2,4),true,(152031/1000000)⟩⟩, .regular ⟨.polynomial 10,[112, 90, 5, 1, 74],⟨areaIndex (1,3,9),true,(77193/500000)⟩⟩,
   .regular ⟨.polynomial 11,[113, 83, 106, 49, 19],⟨areaIndex (1,3,8),true,(4057/25000)⟩⟩, .regular ⟨.polynomial 13,[8, 84, 107, 15, 20],⟨areaIndex (2,3,8),true,(10761/62500)⟩⟩,
   .regular ⟨.polynomial 14,[108, 28, 8, 85, 21],⟨areaIndex (3,8,9),true,(44077/250000)⟩⟩, .regular ⟨.polynomial 40,[4, 90, 107, 8, 35],⟨areaIndex (0,3,4),true,(128581/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(128581/500000)⟩, ⟨areaIndex (3,8,9),true,(44077/250000)⟩, ⟨areaIndex (2,3,8),true,(10761/62500)⟩,
   ⟨areaIndex (1,3,8),true,(4057/25000)⟩, ⟨areaIndex (1,3,9),true,(77193/500000)⟩, ⟨areaIndex (0,2,4),true,(152031/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(105477/1000000)⟩, ⟨areaIndex (2,4,9),true,(19479/62500)⟩, ⟨areaIndex (2,3,5),true,(138823/200000)⟩,
   ⟨areaIndex (2,3,4),true,(138823/200000)⟩, ⟨areaIndex (0,3,9),true,(704489/1000000)⟩, ⟨areaIndex (0,2,3),true,(138823/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[113, 91, 108, 8, 36],⟨areaIndex (0,3,5),true,(239221/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 88, 112, 99, 22],⟨areaIndex (0,7,8),true,(20269/200000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 89, 100, 90, 23],⟨areaIndex (5,7,8),true,(50733/500000)⟩⟩, .regular ⟨.polynomial 44,[108, 114, 96, 120, 25, 3, 82],⟨areaIndex (1,4,7),true,(127627/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[91, 44, 102, 14, 7, 110, 24],⟨areaIndex (1,3,7),true,(22573/125000)⟩⟩, .regular ⟨.polynomial 45,[16, 104, 14, 121, 5, 44, 80],⟨areaIndex (0,2,4),true,(3333/20000)⟩⟩,
   .regular ⟨.polynomial 46,[123, 99, 6, 28, 70, 24, 82],⟨areaIndex (0,2,7),true,(32621/250000)⟩⟩, .regular ⟨.polynomial 22,[125, 94, 13, 5, 18, 105, 88],⟨areaIndex (2,7,8),true,(95279/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 6, 18, 106, 48, 95, 89],⟨areaIndex (7,8,9),true,(55457/500000)⟩⟩, .regular ⟨.polynomial 47,[127, 39, 15, 115, 126, 26, 88],⟨areaIndex (1,7,9),true,(64857/500000)⟩⟩,
   .regular ⟨.polynomial 25,[91, 120, 13],⟨areaIndex (0,1,8),false,(625199/1000000)⟩⟩, .regular ⟨.polynomial 26,[26, 9, 109],⟨areaIndex (0,1,8),true,(362261/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(362261/1000000)⟩, ⟨areaIndex (0,1,8),false,(625199/1000000)⟩, ⟨areaIndex (1,7,9),true,(64857/500000)⟩,
   ⟨areaIndex (7,8,9),true,(55457/500000)⟩, ⟨areaIndex (2,7,8),true,(95279/1000000)⟩, ⟨areaIndex (0,2,7),true,(32621/250000)⟩,
   ⟨areaIndex (0,2,4),true,(3333/20000)⟩, ⟨areaIndex (1,3,7),true,(22573/125000)⟩, ⟨areaIndex (1,4,7),true,(127627/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(50733/500000)⟩, ⟨areaIndex (0,7,8),true,(20269/200000)⟩, ⟨areaIndex (0,3,5),true,(239221/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[91, 22, 84],⟨areaIndex (0,2,9),false,(344613/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 11, 5],⟨areaIndex (0,2,8),true,(81777/250000)⟩⟩,
   .regular ⟨.polynomial 50,[124, 12, 101],⟨areaIndex (0,3,7),true,(57469/200000)⟩⟩, .regular ⟨.polynomial 51,[125, 92, 16],⟨areaIndex (0,8,9),false,(517879/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 122, 7],⟨areaIndex (0,8,9),true,(305259/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 7, 100],⟨areaIndex (1,4,9),true,(350341/1000000)⟩⟩,
   .support 53 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [6, 2] ⟨areaIndex (0,1,9),true,(178871/1000000)⟩, .regular ⟨.polynomial 31,[25],⟨areaIndex (1,2,5),true,(105477/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[32],⟨areaIndex (0,1,5),false,(6621/20000)⟩⟩, .regular ⟨.polynomial 32,[29],⟨areaIndex (3,4,5),false,(61177/200000)⟩⟩,
   .regular ⟨.polynomial 33,[31],⟨areaIndex (2,4,5),false,(61177/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[104, 18, 8, 38, 87, 99],⟨areaIndex (1,4,7),false,(48811/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(48811/125000)⟩, ⟨areaIndex (2,4,5),false,(61177/200000)⟩, ⟨areaIndex (3,4,5),false,(61177/200000)⟩,
   ⟨areaIndex (0,1,5),false,(6621/20000)⟩, ⟨areaIndex (1,2,5),true,(105477/1000000)⟩, ⟨areaIndex (0,1,9),true,(178871/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(350341/1000000)⟩, ⟨areaIndex (0,8,9),true,(305259/1000000)⟩, ⟨areaIndex (0,8,9),false,(517879/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(57469/200000)⟩, ⟨areaIndex (0,2,8),true,(81777/250000)⟩, ⟨areaIndex (0,2,9),false,(344613/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[105, 19, 9, 39, 140, 99],⟨areaIndex (1,5,7),false,(222437/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,5, false⟩,[106, 28, 135, 13, 4, 71],⟨areaIndex (0,5,8),false,(613927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[15, 124, 24, 41, 5, 0],⟨areaIndex (0,5,7),false,(1907/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 125, 25, 42, 38, 33, 29],⟨areaIndex (2,3,7),true,(26369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[17, 126, 26, 43, 38, 32, 29],⟨areaIndex (3,7,9),true,(242103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[108, 1, 14, 22, 29, 38],⟨areaIndex (3,4,7),true,(35261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[109, 32, 140, 16, 30, 39],⟨areaIndex (3,4,8),true,(121007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[110, 33, 141, 17, 30, 39],⟨areaIndex (3,5,8),true,(117573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[55, 119, 30, 142, 78, 5],⟨areaIndex (0,5,8),false,(593169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[56, 120, 31, 143, 150, 28],⟨areaIndex (1,3,8),true,(168397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[57, 121, 32, 144, 98, 110, 10],⟨areaIndex (1,4,8),false,(149579/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,5, false⟩,[58, 122, 33, 145, 151, 110, 10],⟨areaIndex (1,5,8),false,(676619/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(676619/1000000)⟩, ⟨areaIndex (1,4,8),false,(149579/250000)⟩, ⟨areaIndex (1,3,8),true,(168397/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(593169/1000000)⟩, ⟨areaIndex (3,5,8),true,(117573/1000000)⟩, ⟨areaIndex (3,4,8),true,(121007/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(35261/125000)⟩, ⟨areaIndex (3,7,9),true,(242103/1000000)⟩, ⟨areaIndex (2,3,7),true,(26369/125000)⟩,
   ⟨areaIndex (0,5,7),false,(1907/4000)⟩, ⟨areaIndex (0,5,8),false,(613927/1000000)⟩, ⟨areaIndex (1,5,7),false,(222437/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[59, 123, 34, 146, 47, 8],⟨areaIndex (2,3,8),true,(87133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[60, 124, 35, 147, 47, 8],⟨areaIndex (3,8,9),true,(182261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[115, 9, 144, 23, 115],⟨areaIndex (0,3,7),false,(113021/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[116, 10, 145, 24, 157, 45, 142],⟨areaIndex (1,2,7),true,(47237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[117, 11, 146, 25, 121, 44],⟨areaIndex (1,3,7),false,(398703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[118, 3, 24, 151, 118],⟨areaIndex (0,8,9),false,(255963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[118, 12, 38, 37, 145, 137, 49],⟨areaIndex (2,7,9),true,(2143/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[8, 127, 141, 39, 49, 52, 6],⟨areaIndex (2,3,7),true,(105823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[8, 41, 142, 58, 23, 11],⟨areaIndex (0,5,7),false,(118083/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[118, 15, 138, 1, 163, 162, 109],⟨areaIndex (0,1,7),true,(16853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[119, 16, 139, 2, 26, 147, 145],⟨areaIndex (1,5,7),true,(168463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[120, 17, 140, 3, 120],⟨areaIndex (3,4,7),false,(282463/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(282463/500000)⟩, ⟨areaIndex (1,5,7),true,(168463/1000000)⟩, ⟨areaIndex (0,1,7),true,(16853/100000)⟩,
   ⟨areaIndex (0,5,7),false,(118083/250000)⟩, ⟨areaIndex (2,3,7),true,(105823/500000)⟩, ⟨areaIndex (2,7,9),true,(2143/15625)⟩,
   ⟨areaIndex (0,8,9),false,(255963/500000)⟩, ⟨areaIndex (1,3,7),false,(398703/1000000)⟩, ⟨areaIndex (1,2,7),true,(47237/500000)⟩,
   ⟨areaIndex (0,3,7),false,(113021/250000)⟩, ⟨areaIndex (3,8,9),true,(182261/1000000)⟩, ⟨areaIndex (2,3,8),true,(87133/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[121, 18, 141, 4, 25, 26],⟨areaIndex (4,5,7),false,(57859/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 133, 136, 18, 53, 31, 39],⟨areaIndex (1,8,9),true,(34019/200000)⟩⟩,
   .support 34 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1156/625)⟩ [1, 5] ⟨areaIndex (0,4,5),false,(310807/1000000)⟩, .regular ⟨.polynomial 35,[43, 138],⟨areaIndex (0,2,3),true,(695129/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[139, 43],⟨areaIndex (0,3,9),true,(177691/250000)⟩⟩, .regular ⟨.polynomial 36,[45, 140],⟨areaIndex (2,3,4),true,(695129/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[46, 141],⟨areaIndex (2,3,5),true,(695129/1000000)⟩⟩, .regular ⟨.polynomial 38,[148, 12, 138],⟨areaIndex (2,4,9),true,(20197/62500)⟩⟩,
   .regular ⟨.polynomial 55,[25, 143, 140],⟨areaIndex (3,4,7),true,(307007/1000000)⟩⟩, .regular ⟨.polynomial 56,[25, 144, 54],⟨areaIndex (3,5,7),true,(312039/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[176, 57, 174, 6, 139],⟨areaIndex (0,2,5),true,(9869/100000)⟩⟩, .regular ⟨.polynomial 8,[177, 154, 7, 162, 46],⟨areaIndex (1,2,3),true,(21269/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(21269/200000)⟩, ⟨areaIndex (0,2,5),true,(9869/100000)⟩, ⟨areaIndex (3,5,7),true,(312039/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(307007/1000000)⟩, ⟨areaIndex (2,4,9),true,(20197/62500)⟩, ⟨areaIndex (2,3,5),true,(695129/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(695129/1000000)⟩, ⟨areaIndex (0,3,9),true,(177691/250000)⟩, ⟨areaIndex (0,2,3),true,(695129/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(310807/1000000)⟩, ⟨areaIndex (1,8,9),true,(34019/200000)⟩, ⟨areaIndex (4,5,7),false,(57859/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 58,[0, 154, 40, 6, 98],⟨areaIndex (1,2,4),true,(46613/500000)⟩⟩, .regular ⟨.polynomial 10,[178, 156, 8, 1, 140],⟨areaIndex (1,3,9),true,(4869/31250)⟩⟩,
   .regular ⟨.polynomial 59,[62, 28, 172, 164, 143],⟨areaIndex (3,4,8),true,(122487/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 150, 173, 19, 24],⟨areaIndex (2,3,8),true,(23317/125000)⟩⟩,
   .regular ⟨.polynomial 14,[174, 35, 11, 151, 25],⟨areaIndex (3,8,9),true,(98009/500000)⟩⟩, .regular ⟨.polynomial 40,[59, 156, 173, 11, 42],⟨areaIndex (0,3,4),true,(262011/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 157, 174, 11, 43],⟨areaIndex (0,3,5),true,(241349/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 154, 52, 165, 26],⟨areaIndex (0,7,8),true,(21267/200000)⟩⟩,
   .regular ⟨.polynomial 60,[64, 155, 166, 11, 27],⟨areaIndex (4,7,8),true,(101381/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 156, 167, 11, 28],⟨areaIndex (5,7,8),true,(1401/12500)⟩⟩,
   .regular ⟨.polynomial 61,[168, 5, 20, 157, 141],⟨areaIndex (1,3,8),true,(727/4000)⟩⟩, .regular ⟨.polynomial 44,[10, 56, 164, 188, 31, 5, 150],⟨areaIndex (1,4,7),true,(129073/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(129073/1000000)⟩, ⟨areaIndex (1,3,8),true,(727/4000)⟩, ⟨areaIndex (5,7,8),true,(1401/12500)⟩,
   ⟨areaIndex (4,7,8),true,(101381/1000000)⟩, ⟨areaIndex (0,7,8),true,(21267/200000)⟩, ⟨areaIndex (0,3,5),true,(241349/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(262011/1000000)⟩, ⟨areaIndex (3,8,9),true,(98009/500000)⟩, ⟨areaIndex (2,3,8),true,(23317/125000)⟩,
   ⟨areaIndex (3,4,8),true,(122487/1000000)⟩, ⟨areaIndex (1,3,9),true,(4869/31250)⟩, ⟨areaIndex (1,2,4),true,(46613/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[159, 53, 170, 19, 1, 178, 30],⟨areaIndex (1,3,7),true,(38927/200000)⟩⟩, .regular ⟨.polynomial 45,[21, 172, 19, 189, 7, 53, 148],⟨areaIndex (0,2,4),true,(83687/500000)⟩⟩,
   .regular ⟨.polynomial 22,[192, 161, 14, 6, 22, 172, 155],⟨areaIndex (2,7,8),true,(12011/125000)⟩⟩, .regular ⟨.polynomial 23,[13, 7, 22, 173, 56, 162, 156],⟨areaIndex (7,8,9),true,(7049/62500)⟩⟩,
   .regular ⟨.polynomial 47,[194, 47, 16, 182, 193, 33, 155],⟨areaIndex (1,7,9),true,(70933/500000)⟩⟩, .regular ⟨.polynomial 24,[194, 56, 152],⟨areaIndex (0,3,5),false,(78403/125000)⟩⟩,
   .regular ⟨.polynomial 25,[159, 188, 7],⟨areaIndex (0,1,8),false,(605729/1000000)⟩⟩, .regular ⟨.polynomial 26,[33, 11, 177],⟨areaIndex (0,1,8),true,(73573/200000)⟩⟩,
   .regular ⟨.polynomial 48,[159, 27, 152],⟨areaIndex (0,2,9),false,(682951/1000000)⟩⟩, .regular ⟨.polynomial 50,[191, 13, 168],⟨areaIndex (0,3,7),true,(58467/200000)⟩⟩,
   .regular ⟨.polynomial 51,[192, 159, 17],⟨areaIndex (0,8,9),false,(498169/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 189, 7],⟨areaIndex (0,8,9),true,(312119/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(312119/1000000)⟩, ⟨areaIndex (0,8,9),false,(498169/1000000)⟩, ⟨areaIndex (0,3,7),true,(58467/200000)⟩,
   ⟨areaIndex (0,2,9),false,(682951/1000000)⟩, ⟨areaIndex (0,1,8),true,(73573/200000)⟩, ⟨areaIndex (0,1,8),false,(605729/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(78403/125000)⟩, ⟨areaIndex (1,7,9),true,(70933/500000)⟩, ⟨areaIndex (7,8,9),true,(7049/62500)⟩,
   ⟨areaIndex (2,7,8),true,(12011/125000)⟩, ⟨areaIndex (0,2,4),true,(83687/500000)⟩, ⟨areaIndex (1,3,7),true,(38927/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 62,[160, 13, 21],⟨areaIndex (1,4,8),false,(73763/125000)⟩⟩, .regular ⟨.polynomial 52,[13, 8, 168],⟨areaIndex (1,4,9),true,(363939/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 173, 17],⟨areaIndex (3,4,7),true,(79217/250000)⟩⟩, .support 53 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [7, 4] ⟨areaIndex (0,1,9),true,(94363/500000)⟩,
   .support 64 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [8, 3] ⟨areaIndex (0,1,4),true,(77833/500000)⟩, .regular ⟨.polynomial 31,[29],⟨areaIndex (1,2,5),true,(21269/200000)⟩⟩,
   .regular ⟨.polynomial 54,[39],⟨areaIndex (0,1,5),false,(310807/1000000)⟩⟩, .regular ⟨.polynomial 33,[37],⟨areaIndex (2,4,5),false,(304871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[173, 19, 10, 46, 3, 168],⟨areaIndex (1,4,7),false,(365293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[174, 22, 203, 13, 27, 195],⟨areaIndex (3,4,8),true,(31847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[175, 23, 204, 14, 27, 195],⟨areaIndex (3,5,8),true,(123123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 193, 27, 49, 43, 35, 31],⟨areaIndex (2,3,7),true,(109527/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(109527/500000)⟩, ⟨areaIndex (3,5,8),true,(123123/1000000)⟩, ⟨areaIndex (3,4,8),true,(31847/250000)⟩,
   ⟨areaIndex (1,4,7),false,(365293/1000000)⟩, ⟨areaIndex (2,4,5),false,(304871/1000000)⟩, ⟨areaIndex (0,1,5),false,(310807/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(21269/200000)⟩, ⟨areaIndex (0,1,4),true,(77833/500000)⟩, ⟨areaIndex (0,1,9),true,(94363/500000)⟩,
   ⟨areaIndex (3,4,7),true,(79217/250000)⟩, ⟨areaIndex (1,4,9),true,(363939/1000000)⟩, ⟨areaIndex (1,4,8),false,(73763/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[17, 194, 28, 50, 43, 34, 31],⟨areaIndex (3,7,9),true,(1261/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[58, 184, 29, 207, 214, 24],⟨areaIndex (1,3,8),true,(45701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[59, 185, 30, 208, 9, 174, 5],⟨areaIndex (1,4,8),false,(142377/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[60, 186, 31, 209, 47, 3],⟨areaIndex (2,3,8),true,(9403/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[61, 187, 32, 210, 47, 3],⟨areaIndex (3,8,9),true,(39619/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[178, 4, 207, 19, 178],⟨areaIndex (0,3,7),false,(441987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[179, 5, 208, 20, 220, 42, 205],⟨areaIndex (1,2,7),true,(5911/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[180, 6, 209, 21, 184, 41],⟨areaIndex (1,3,7),false,(78323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[181, 3, 20, 214, 181],⟨areaIndex (0,8,9),false,(124023/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[181, 18, 33, 32, 208, 200, 49],⟨areaIndex (2,7,9),true,(143087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 37, 204, 34, 46, 52, 6],⟨areaIndex (2,3,7),true,(55253/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[180, 20, 200, 0, 225, 224, 18],⟨areaIndex (0,1,7),true,(173203/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(173203/1000000)⟩, ⟨areaIndex (2,3,7),true,(55253/250000)⟩, ⟨areaIndex (2,7,9),true,(143087/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(124023/250000)⟩, ⟨areaIndex (1,3,7),false,(78323/200000)⟩, ⟨areaIndex (1,2,7),true,(5911/62500)⟩,
   ⟨areaIndex (0,3,7),false,(441987/1000000)⟩, ⟨areaIndex (3,8,9),true,(39619/200000)⟩, ⟨areaIndex (2,3,8),true,(9403/50000)⟩,
   ⟨areaIndex (1,4,8),false,(142377/250000)⟩, ⟨areaIndex (1,3,8),true,(45701/250000)⟩, ⟨areaIndex (3,7,9),true,(1261/5000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[181, 21, 201, 1, 18, 209, 207],⟨areaIndex (1,5,7),true,(168831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[182, 22, 202, 2, 182],⟨areaIndex (3,4,7),false,(13889/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 41, 197, 16, 48, 24, 33],⟨areaIndex (1,8,9),true,(11349/62500)⟩⟩, .regular ⟨.polynomial 35,[36, 198],⟨areaIndex (0,2,3),true,(347969/500000)⟩⟩,
   .regular ⟨.polynomial 0,[199, 36],⟨areaIndex (0,3,9),true,(356317/500000)⟩⟩, .regular ⟨.polynomial 36,[38, 200],⟨areaIndex (2,3,4),true,(347969/500000)⟩⟩,
   .regular ⟨.polynomial 37,[39, 201],⟨areaIndex (2,3,5),true,(347969/500000)⟩⟩, .regular ⟨.polynomial 38,[208, 9, 198],⟨areaIndex (2,4,9),true,(329087/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 203, 47],⟨areaIndex (3,4,7),true,(321769/1000000)⟩⟩, .regular ⟨.polynomial 56,[22, 204, 47],⟨areaIndex (3,5,7),true,(328203/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[236, 51, 234, 6, 199],⟨areaIndex (0,2,5),true,(99/1000)⟩⟩, .regular ⟨.polynomial 8,[237, 214, 7, 222, 38],⟨areaIndex (1,2,3),true,(13429/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(13429/125000)⟩, ⟨areaIndex (0,2,5),true,(99/1000)⟩, ⟨areaIndex (3,5,7),true,(328203/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(321769/1000000)⟩, ⟨areaIndex (2,4,9),true,(329087/1000000)⟩, ⟨areaIndex (2,3,5),true,(347969/500000)⟩,
   ⟨areaIndex (2,3,4),true,(347969/500000)⟩, ⟨areaIndex (0,3,9),true,(356317/500000)⟩, ⟨areaIndex (0,2,3),true,(347969/500000)⟩,
   ⟨areaIndex (1,8,9),true,(11349/62500)⟩, ⟨areaIndex (3,4,7),false,(13889/25000)⟩, ⟨areaIndex (1,5,7),true,(168831/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 58,[0, 214, 30, 6, 158],⟨areaIndex (1,2,4),true,(94113/1000000)⟩⟩, .regular ⟨.polynomial 10,[238, 216, 8, 1, 200],⟨areaIndex (1,3,9),true,(156891/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[56, 24, 232, 224, 203],⟨areaIndex (3,4,8),true,(127701/1000000)⟩⟩, .regular ⟨.polynomial 65,[56, 25, 233, 224, 204],⟨areaIndex (3,5,8),true,(123411/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 211, 234, 17, 22],⟨areaIndex (2,3,8),true,(96469/500000)⟩⟩, .regular ⟨.polynomial 14,[235, 28, 12, 212, 23],⟨areaIndex (3,8,9),true,(101507/500000)⟩⟩,
   .regular ⟨.polynomial 40,[52, 217, 234, 12, 34],⟨areaIndex (0,3,4),true,(5267/20000)⟩⟩, .regular ⟨.polynomial 66,[243, 218, 235, 228, 49],⟨areaIndex (1,4,5),true,(11669/100000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 219, 236, 13, 36],⟨areaIndex (0,3,5),true,(242493/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 220, 237, 14, 51],⟨areaIndex (2,4,5),true,(117867/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[52, 38, 11, 221, 15],⟨areaIndex (0,4,5),false,(13077/50000)⟩⟩, .regular ⟨.polynomial 42,[23, 218, 49, 229, 27],⟨areaIndex (0,7,8),true,(22111/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(22111/200000)⟩, ⟨areaIndex (0,4,5),false,(13077/50000)⟩, ⟨areaIndex (2,4,5),true,(117867/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(242493/1000000)⟩, ⟨areaIndex (1,4,5),true,(11669/100000)⟩, ⟨areaIndex (0,3,4),true,(5267/20000)⟩,
   ⟨areaIndex (3,8,9),true,(101507/500000)⟩, ⟨areaIndex (2,3,8),true,(96469/500000)⟩, ⟨areaIndex (3,5,8),true,(123411/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(127701/1000000)⟩, ⟨areaIndex (1,3,9),true,(156891/1000000)⟩, ⟨areaIndex (1,2,4),true,(94113/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 60,[60, 219, 230, 15, 28],⟨areaIndex (4,7,8),true,(21413/200000)⟩⟩, .regular ⟨.polynomial 43,[24, 220, 231, 15, 29],⟨areaIndex (5,7,8),true,(59017/500000)⟩⟩,
   .regular ⟨.polynomial 61,[232, 8, 23, 221, 205],⟨areaIndex (1,3,8),true,(95463/500000)⟩⟩, .regular ⟨.polynomial 44,[14, 53, 228, 252, 32, 8, 214],⟨areaIndex (1,4,7),true,(130049/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[223, 48, 234, 23, 1, 242, 31],⟨areaIndex (1,3,7),true,(40953/200000)⟩⟩, .regular ⟨.polynomial 45,[25, 9, 23, 253, 10, 47, 212],⟨areaIndex (0,2,4),true,(175663/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[256, 225, 18, 6, 26, 236, 219],⟨areaIndex (2,7,8),true,(4841/50000)⟩⟩, .regular ⟨.polynomial 23,[17, 7, 26, 237, 51, 226, 220],⟨areaIndex (7,8,9),true,(22981/200000)⟩⟩,
   .regular ⟨.polynomial 47,[258, 43, 20, 246, 257, 34, 219],⟨areaIndex (1,7,9),true,(73801/500000)⟩⟩, .regular ⟨.polynomial 24,[258, 50, 216],⟨areaIndex (0,3,5),false,(606981/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[223, 252, 7],⟨areaIndex (0,1,8),false,(596553/1000000)⟩⟩, .regular ⟨.polynomial 26,[35, 11, 241],⟨areaIndex (0,1,8),true,(188379/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(188379/500000)⟩, ⟨areaIndex (0,1,8),false,(596553/1000000)⟩, ⟨areaIndex (0,3,5),false,(606981/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(73801/500000)⟩, ⟨areaIndex (7,8,9),true,(22981/200000)⟩, ⟨areaIndex (2,7,8),true,(4841/50000)⟩,
   ⟨areaIndex (0,2,4),true,(175663/1000000)⟩, ⟨areaIndex (1,3,7),true,(40953/200000)⟩, ⟨areaIndex (1,4,7),true,(130049/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(95463/500000)⟩, ⟨areaIndex (5,7,8),true,(59017/500000)⟩, ⟨areaIndex (4,7,8),true,(21413/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[223, 31, 216],⟨areaIndex (0,2,9),false,(681081/1000000)⟩⟩, .regular ⟨.polynomial 50,[255, 13, 232],⟨areaIndex (0,3,7),true,(59311/200000)⟩⟩,
   .regular ⟨.polynomial 51,[256, 223, 20],⟨areaIndex (0,8,9),false,(491173/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 253, 7],⟨areaIndex (0,8,9),true,(15923/50000)⟩⟩,
   .regular ⟨.polynomial 67,[11, 39, 30],⟨areaIndex (1,3,5),true,(701799/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 8, 232],⟨areaIndex (1,4,9),true,(370651/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[27, 237, 17],⟨areaIndex (3,4,7),true,(163883/500000)⟩⟩, .regular ⟨.polynomial 68,[27, 238, 17],⟨areaIndex (3,5,7),true,(66889/200000)⟩⟩,
   .support 53 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [8, 5] ⟨areaIndex (0,1,9),true,(39173/200000)⟩, .support 64 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 54] ⟨areaIndex (0,1,4),true,(33403/200000)⟩,
   .regular ⟨.polynomial 31,[34],⟨areaIndex (1,2,5),true,(13429/125000)⟩⟩, .regular ⟨.polynomial 54,[24],⟨areaIndex (0,1,5),false,(13077/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,5),false,(13077/50000)⟩, ⟨areaIndex (1,2,5),true,(13429/125000)⟩, ⟨areaIndex (0,1,4),true,(33403/200000)⟩,
   ⟨areaIndex (0,1,9),true,(39173/200000)⟩, ⟨areaIndex (3,5,7),true,(66889/200000)⟩, ⟨areaIndex (3,4,7),true,(163883/500000)⟩,
   ⟨areaIndex (1,4,9),true,(370651/1000000)⟩, ⟨areaIndex (1,3,5),true,(701799/1000000)⟩, ⟨areaIndex (0,8,9),true,(15923/50000)⟩,
   ⟨areaIndex (0,8,9),false,(491173/1000000)⟩, ⟨areaIndex (0,3,7),true,(59311/200000)⟩, ⟨areaIndex (0,2,9),false,(681081/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[42],⟨areaIndex (2,4,5),false,(152031/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[238, 20, 11, 49, 238],⟨areaIndex (0,1,7),false,(379159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[239, 21, 12, 50, 276, 237],⟨areaIndex (0,2,7),false,(355967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[240, 22, 13, 51, 5, 235],⟨areaIndex (1,4,7),false,(346287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[241, 25, 270, 16, 33, 262],⟨areaIndex (3,4,8),true,(130409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[242, 26, 271, 17, 32, 12],⟨areaIndex (3,5,8),true,(12671/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[19, 260, 30, 54, 50, 42, 37],⟨areaIndex (2,3,7),true,(224003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[20, 261, 31, 55, 50, 41, 37],⟨areaIndex (3,7,9),true,(6423/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[62, 251, 32, 274, 245, 6],⟨areaIndex (0,1,8),false,(58973/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[63, 252, 33, 275, 11, 241, 5],⟨areaIndex (1,4,8),false,(5557/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[64, 253, 34, 276, 54, 3],⟨areaIndex (2,3,8),true,(193567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[65, 254, 35, 277, 54, 3],⟨areaIndex (3,8,9),true,(204007/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(204007/1000000)⟩, ⟨areaIndex (2,3,8),true,(193567/1000000)⟩, ⟨areaIndex (1,4,8),false,(5557/10000)⟩,
   ⟨areaIndex (0,1,8),false,(58973/100000)⟩, ⟨areaIndex (3,7,9),true,(6423/25000)⟩, ⟨areaIndex (2,3,7),true,(224003/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(12671/100000)⟩, ⟨areaIndex (3,4,8),true,(130409/1000000)⟩, ⟨areaIndex (1,4,7),false,(346287/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(355967/1000000)⟩, ⟨areaIndex (0,1,7),false,(379159/1000000)⟩, ⟨areaIndex (2,4,5),false,(152031/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[245, 4, 274, 22, 245],⟨areaIndex (0,3,7),false,(437267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[246, 5, 275, 23, 287, 49, 272],⟨areaIndex (1,2,7),true,(18941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[247, 6, 276, 24, 251, 48],⟨areaIndex (1,3,7),false,(96413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,9, true⟩,[248, 7, 277, 25, 26, 243],⟨areaIndex (2,7,9),false,(402439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[249, 4, 24, 282, 249],⟨areaIndex (0,8,9),false,(24509/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[249, 22, 37, 36, 276, 268, 57],⟨areaIndex (2,7,9),true,(147053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[8, 41, 272, 38, 54, 60, 7],⟨areaIndex (2,3,7),true,(1413/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[248, 24, 268, 0, 293, 292, 21],⟨areaIndex (0,1,7),true,(176519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[249, 25, 269, 1, 21, 27, 48],⟨areaIndex (1,5,7),true,(86703/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[250, 26, 270, 2, 250],⟨areaIndex (3,4,7),false,(137623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 45, 265, 17, 56, 28, 37],⟨areaIndex (1,8,9),true,(18709/100000)⟩⟩, .regular ⟨.polynomial 35,[40, 266],⟨areaIndex (0,2,3),true,(69667/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(69667/100000)⟩, ⟨areaIndex (1,8,9),true,(18709/100000)⟩, ⟨areaIndex (3,4,7),false,(137623/250000)⟩,
   ⟨areaIndex (1,5,7),true,(86703/500000)⟩, ⟨areaIndex (0,1,7),true,(176519/1000000)⟩, ⟨areaIndex (2,3,7),true,(1413/6250)⟩,
   ⟨areaIndex (2,7,9),true,(147053/1000000)⟩, ⟨areaIndex (0,8,9),false,(24509/50000)⟩, ⟨areaIndex (2,7,9),false,(402439/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(96413/250000)⟩, ⟨areaIndex (1,2,7),true,(18941/200000)⟩, ⟨areaIndex (0,3,7),false,(437267/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 0,[267, 40],⟨areaIndex (0,3,9),true,(142951/200000)⟩⟩, .regular ⟨.polynomial 36,[42, 268],⟨areaIndex (2,3,4),true,(69667/100000)⟩⟩,
   .regular ⟨.polynomial 37,[43, 269],⟨areaIndex (2,3,5),true,(69667/100000)⟩⟩, .regular ⟨.polynomial 69,[46, 6, 31],⟨areaIndex (1,3,5),true,(89077/125000)⟩⟩,
   .regular ⟨.polynomial 38,[277, 10, 267],⟨areaIndex (2,4,9),true,(333053/1000000)⟩⟩, .regular ⟨.polynomial 55,[24, 272, 52],⟨areaIndex (3,4,7),true,(165237/500000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 273, 52],⟨areaIndex (3,5,7),true,(21109/62500)⟩⟩, .regular ⟨.polynomial 57,[305, 58, 303, 7, 268],⟨areaIndex (0,2,5),true,(49599/500000)⟩⟩,
   .regular ⟨.polynomial 8,[306, 283, 8, 291, 43],⟨areaIndex (1,2,3),true,(107827/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 59, 34, 7, 227],⟨areaIndex (1,2,4),true,(96531/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[307, 285, 9, 1, 269],⟨areaIndex (1,3,9),true,(78729/500000)⟩⟩, .regular ⟨.polynomial 65,[62, 56, 301, 7, 272],⟨areaIndex (3,5,8),true,(31963/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(31963/250000)⟩, ⟨areaIndex (1,3,9),true,(78729/500000)⟩, ⟨areaIndex (1,2,4),true,(96531/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(107827/1000000)⟩, ⟨areaIndex (0,2,5),true,(49599/500000)⟩, ⟨areaIndex (3,5,7),true,(21109/62500)⟩,
   ⟨areaIndex (3,4,7),true,(165237/500000)⟩, ⟨areaIndex (2,4,9),true,(333053/1000000)⟩, ⟨areaIndex (1,3,5),true,(89077/125000)⟩,
   ⟨areaIndex (2,3,5),true,(69667/100000)⟩, ⟨areaIndex (2,3,4),true,(69667/100000)⟩, ⟨areaIndex (0,3,9),true,(142951/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[12, 279, 302, 17, 23],⟨areaIndex (2,3,8),true,(98127/500000)⟩⟩, .regular ⟨.polynomial 14,[303, 29, 12, 280, 24],⟨areaIndex (3,8,9),true,(10333/50000)⟩⟩,
   .regular ⟨.polynomial 40,[56, 285, 302, 12, 37],⟨areaIndex (0,3,4),true,(26681/100000)⟩⟩, .regular ⟨.polynomial 66,[311, 286, 303, 11, 53],⟨areaIndex (1,4,5),true,(61717/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 287, 304, 13, 39],⟨areaIndex (0,3,5),true,(243423/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 288, 305, 14, 55],⟨areaIndex (2,4,5),true,(6097/50000)⟩⟩,
   .regular ⟨.polynomial 41,[56, 41, 10, 289, 15],⟨areaIndex (0,4,5),false,(62919/250000)⟩⟩, .regular ⟨.polynomial 42,[23, 286, 53, 297, 28],⟨areaIndex (0,7,8),true,(114081/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[64, 287, 298, 14, 29],⟨areaIndex (4,7,8),true,(22211/200000)⟩⟩, .regular ⟨.polynomial 43,[24, 288, 299, 14, 30],⟨areaIndex (5,7,8),true,(123263/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[300, 8, 23, 289, 273],⟨areaIndex (1,3,8),true,(195469/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 57, 296, 320, 33, 8, 282],⟨areaIndex (1,4,7),true,(13169/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(13169/100000)⟩, ⟨areaIndex (1,3,8),true,(195469/1000000)⟩, ⟨areaIndex (5,7,8),true,(123263/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(22211/200000)⟩, ⟨areaIndex (0,7,8),true,(114081/1000000)⟩, ⟨areaIndex (0,4,5),false,(62919/250000)⟩,
   ⟨areaIndex (2,4,5),true,(6097/50000)⟩, ⟨areaIndex (0,3,5),true,(243423/1000000)⟩, ⟨areaIndex (1,4,5),true,(61717/500000)⟩,
   ⟨areaIndex (0,3,4),true,(26681/100000)⟩, ⟨areaIndex (3,8,9),true,(10333/50000)⟩, ⟨areaIndex (2,3,8),true,(98127/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[291, 51, 302, 23, 1, 310, 31],⟨areaIndex (1,3,7),true,(104927/500000)⟩⟩, .regular ⟨.polynomial 45,[25, 9, 23, 321, 10, 50, 280],⟨areaIndex (0,2,4),true,(181227/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[324, 293, 17, 6, 26, 304, 287],⟨areaIndex (2,7,8),true,(97379/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 7, 26, 305, 54, 294, 288],⟨areaIndex (7,8,9),true,(23317/200000)⟩⟩,
   .regular ⟨.polynomial 47,[326, 44, 19, 314, 325, 34, 287],⟨areaIndex (1,7,9),true,(18899/125000)⟩⟩, .regular ⟨.polynomial 24,[326, 53, 284],⟨areaIndex (0,3,5),false,(278857/500000)⟩⟩,
   .regular ⟨.polynomial 26,[34, 10, 308],⟨areaIndex (0,1,8),true,(959/2500)⟩⟩, .regular ⟨.polynomial 70,[52, 317, 39],⟨areaIndex (0,2,9),false,(332703/500000)⟩⟩,
   .regular ⟨.polynomial 50,[322, 12, 299],⟨areaIndex (0,3,7),true,(300081/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 290, 319],⟨areaIndex (3,7,9),false,(197053/500000)⟩⟩,
   .regular ⟨.polynomial 51,[324, 291, 20],⟨areaIndex (0,8,9),false,(487527/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 321, 7],⟨areaIndex (0,8,9),true,(161833/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(161833/500000)⟩, ⟨areaIndex (0,8,9),false,(487527/1000000)⟩, ⟨areaIndex (3,7,9),false,(197053/500000)⟩,
   ⟨areaIndex (0,3,7),true,(300081/1000000)⟩, ⟨areaIndex (0,2,9),false,(332703/500000)⟩, ⟨areaIndex (0,1,8),true,(959/2500)⟩,
   ⟨areaIndex (0,3,5),false,(278857/500000)⟩, ⟨areaIndex (1,7,9),true,(18899/125000)⟩, ⟨areaIndex (7,8,9),true,(23317/200000)⟩,
   ⟨areaIndex (2,7,8),true,(97379/1000000)⟩, ⟨areaIndex (0,2,4),true,(181227/1000000)⟩, ⟨areaIndex (1,3,7),true,(104927/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 67,[11, 39, 29],⟨areaIndex (1,3,5),true,(180251/250000)⟩⟩, .regular ⟨.polynomial 52,[13, 8, 300],⟨areaIndex (1,4,9),true,(187941/500000)⟩⟩,
   .regular ⟨.polynomial 63,[57, 305, 17],⟨areaIndex (3,4,7),true,(5226/15625)⟩⟩, .regular ⟨.polynomial 68,[27, 306, 17],⟨areaIndex (3,5,7),true,(68823/200000)⟩⟩,
   .support 53 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 5] ⟨areaIndex (0,1,9),true,(200789/1000000)⟩, .support 64 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [10, 55] ⟨areaIndex (0,1,4),true,(87613/500000)⟩,
   .support 71 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [58, 51] ⟨areaIndex (1,3,9),true,(32013/200000)⟩, .regular ⟨.polynomial 31,[34],⟨areaIndex (1,2,5),true,(107827/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[25],⟨areaIndex (0,1,5),false,(62919/250000)⟩⟩, .regular ⟨.polynomial 33,[43],⟨areaIndex (2,4,5),false,(30333/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[307, 21, 13, 50, 307],⟨areaIndex (0,1,7),false,(23159/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[308, 22, 14, 51, 345, 306],⟨areaIndex (0,2,7),false,(173397/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(173397/500000)⟩, ⟨areaIndex (0,1,7),false,(23159/62500)⟩, ⟨areaIndex (2,4,5),false,(30333/100000)⟩,
   ⟨areaIndex (0,1,5),false,(62919/250000)⟩, ⟨areaIndex (1,2,5),true,(107827/1000000)⟩, ⟨areaIndex (1,3,9),true,(32013/200000)⟩,
   ⟨areaIndex (0,1,4),true,(87613/500000)⟩, ⟨areaIndex (0,1,9),true,(200789/1000000)⟩, ⟨areaIndex (3,5,7),true,(68823/200000)⟩,
   ⟨areaIndex (3,4,7),true,(5226/15625)⟩, ⟨areaIndex (1,4,9),true,(187941/500000)⟩, ⟨areaIndex (1,3,5),true,(180251/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[309, 25, 338, 17, 33, 330],⟨areaIndex (3,4,8),true,(16567/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[310, 26, 339, 18, 32, 12],⟨areaIndex (3,5,8),true,(32549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[65, 328, 30, 54, 8, 64],⟨areaIndex (1,4,7),false,(41617/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[66, 329, 31, 55, 51, 42, 38],⟨areaIndex (2,3,7),true,(45431/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[67, 330, 32, 56, 51, 9, 38],⟨areaIndex (3,7,9),true,(130743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[64, 320, 33, 343, 314, 6],⟨areaIndex (0,1,8),false,(584759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[65, 321, 34, 344, 12, 310, 3],⟨areaIndex (1,4,8),false,(547459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[66, 322, 35, 345, 55, 3],⟨areaIndex (2,3,8),true,(196483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[67, 323, 36, 346, 55, 3],⟨areaIndex (3,8,9),true,(207631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[314, 4, 343, 24, 314],⟨areaIndex (0,3,7),false,(432701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[315, 5, 344, 25, 356, 49, 341],⟨areaIndex (1,2,7),true,(94751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[316, 6, 345, 26, 320, 16],⟨areaIndex (1,3,7),false,(75959/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(75959/200000)⟩, ⟨areaIndex (1,2,7),true,(94751/1000000)⟩, ⟨areaIndex (0,3,7),false,(432701/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(207631/1000000)⟩, ⟨areaIndex (2,3,8),true,(196483/1000000)⟩, ⟨areaIndex (1,4,8),false,(547459/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(584759/1000000)⟩, ⟨areaIndex (3,7,9),true,(130743/500000)⟩, ⟨areaIndex (2,3,7),true,(45431/200000)⟩,
   ⟨areaIndex (1,4,7),false,(41617/125000)⟩, ⟨areaIndex (3,5,8),true,(32549/250000)⟩, ⟨areaIndex (3,4,8),true,(16567/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[317, 3, 24, 350, 317],⟨areaIndex (0,8,9),false,(121639/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[317, 22, 37, 36, 344, 336, 56],⟨areaIndex (2,7,9),true,(149327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 41, 340, 38, 53, 60, 6],⟨areaIndex (2,3,7),true,(229183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[316, 24, 336, 0, 361, 360, 21],⟨areaIndex (0,1,7),true,(178947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[317, 25, 337, 1, 20, 27, 48],⟨areaIndex (1,5,7),true,(177519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[318, 26, 338, 2, 318],⟨areaIndex (3,4,7),false,(547389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 45, 333, 17, 23, 28, 37],⟨areaIndex (1,8,9),true,(95583/500000)⟩⟩, .regular ⟨.polynomial 35,[40, 334],⟨areaIndex (0,2,3),true,(697229/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[335, 40],⟨areaIndex (0,3,9),true,(143287/200000)⟩⟩, .regular ⟨.polynomial 36,[42, 336],⟨areaIndex (2,3,4),true,(697229/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[43, 337],⟨areaIndex (2,3,5),true,(697229/1000000)⟩⟩, .regular ⟨.polynomial 69,[46, 6, 31],⟨areaIndex (1,3,5),true,(22859/31250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(22859/31250)⟩, ⟨areaIndex (2,3,5),true,(697229/1000000)⟩, ⟨areaIndex (2,3,4),true,(697229/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(143287/200000)⟩, ⟨areaIndex (0,2,3),true,(697229/1000000)⟩, ⟨areaIndex (1,8,9),true,(95583/500000)⟩,
   ⟨areaIndex (3,4,7),false,(547389/1000000)⟩, ⟨areaIndex (1,5,7),true,(177519/1000000)⟩, ⟨areaIndex (0,1,7),true,(178947/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(229183/1000000)⟩, ⟨areaIndex (2,7,9),true,(149327/1000000)⟩, ⟨areaIndex (0,8,9),false,(121639/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 38,[345, 10, 335],⟨areaIndex (2,4,9),true,(335327/1000000)⟩⟩, .regular ⟨.polynomial 55,[24, 340, 52],⟨areaIndex (3,4,7),true,(336591/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 341, 52],⟨areaIndex (3,5,7),true,(346459/1000000)⟩⟩, .regular ⟨.polynomial 57,[373, 58, 371, 7, 336],⟨areaIndex (0,2,5),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 8,[374, 351, 8, 359, 44],⟨areaIndex (1,2,3),true,(22089/200000)⟩⟩, .regular ⟨.polynomial 58,[0, 59, 33, 7, 295],⟨areaIndex (1,2,4),true,(97737/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[61, 55, 368, 6, 339],⟨areaIndex (3,5,8),true,(131303/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 346, 369, 16, 21],⟨areaIndex (2,3,8),true,(24889/125000)⟩⟩,
   .regular ⟨.polynomial 14,[370, 27, 11, 347, 22],⟨areaIndex (3,8,9),true,(210183/1000000)⟩⟩, .regular ⟨.polynomial 40,[55, 352, 369, 11, 35],⟨areaIndex (0,3,4),true,(269331/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[378, 353, 370, 10, 52],⟨areaIndex (1,4,5),true,(27497/200000)⟩⟩, .regular ⟨.polynomial 41,[7, 354, 371, 12, 37],⟨areaIndex (0,3,5),true,(24423/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(24423/100000)⟩, ⟨areaIndex (1,4,5),true,(27497/200000)⟩, ⟨areaIndex (0,3,4),true,(269331/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(210183/1000000)⟩, ⟨areaIndex (2,3,8),true,(24889/125000)⟩, ⟨areaIndex (3,5,8),true,(131303/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(97737/1000000)⟩, ⟨areaIndex (1,2,3),true,(22089/200000)⟩, ⟨areaIndex (0,2,5),true,(19871/200000)⟩,
   ⟨areaIndex (3,5,7),true,(346459/1000000)⟩, ⟨areaIndex (3,4,7),true,(336591/1000000)⟩, ⟨areaIndex (2,4,9),true,(335327/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[8, 355, 372, 13, 54],⟨areaIndex (2,4,5),true,(4151/31250)⟩⟩, .regular ⟨.polynomial 41,[55, 39, 9, 356, 14],⟨areaIndex (0,4,5),false,(114691/500000)⟩⟩,
   .regular ⟨.polynomial 42,[22, 353, 53, 364, 26],⟨areaIndex (0,7,8),true,(117299/1000000)⟩⟩, .regular ⟨.polynomial 72,[54, 25, 373, 24, 53],⟨areaIndex (0,2,7),true,(83891/500000)⟩⟩,
   .regular ⟨.polynomial 72,[40, 54, 374, 25, 55],⟨areaIndex (2,7,9),false,(384429/1000000)⟩⟩, .regular ⟨.polynomial 60,[65, 356, 367, 15, 29],⟨areaIndex (4,7,8),true,(114667/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 357, 368, 15, 30],⟨areaIndex (5,7,8),true,(25661/200000)⟩⟩, .regular ⟨.polynomial 61,[369, 10, 24, 358, 342],⟨areaIndex (1,3,8),true,(99621/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 59, 365, 389, 33, 10, 351],⟨areaIndex (1,4,7),true,(531/4000)⟩⟩, .regular ⟨.polynomial 17,[360, 52, 371, 24, 1, 379, 32],⟨areaIndex (1,3,7),true,(1067/5000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 11, 24, 390, 12, 50, 349],⟨areaIndex (0,2,4),true,(23953/125000)⟩⟩, .regular ⟨.polynomial 73,[366, 36, 12, 32, 23, 368, 351],⟨areaIndex (2,5,7),true,(2423/20000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(2423/20000)⟩, ⟨areaIndex (0,2,4),true,(23953/125000)⟩, ⟨areaIndex (1,3,7),true,(1067/5000)⟩,
   ⟨areaIndex (1,4,7),true,(531/4000)⟩, ⟨areaIndex (1,3,8),true,(99621/500000)⟩, ⟨areaIndex (5,7,8),true,(25661/200000)⟩,
   ⟨areaIndex (4,7,8),true,(114667/1000000)⟩, ⟨areaIndex (2,7,9),false,(384429/1000000)⟩, ⟨areaIndex (0,2,7),true,(83891/500000)⟩,
   ⟨areaIndex (0,7,8),true,(117299/1000000)⟩, ⟨areaIndex (0,4,5),false,(114691/500000)⟩, ⟨areaIndex (2,4,5),true,(4151/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[394, 363, 19, 9, 28, 374, 357],⟨areaIndex (2,7,8),true,(98181/1000000)⟩⟩, .regular ⟨.polynomial 23,[54, 10, 28, 375, 56, 364, 358],⟨areaIndex (7,8,9),true,(23641/200000)⟩⟩,
   .regular ⟨.polynomial 47,[396, 45, 21, 384, 395, 36, 357],⟨areaIndex (1,7,9),true,(153689/1000000)⟩⟩, .regular ⟨.polynomial 24,[396, 54, 354],⟨areaIndex (0,3,5),false,(10957/20000)⟩⟩,
   .regular ⟨.polynomial 26,[36, 13, 378],⟨areaIndex (0,1,8),true,(194623/500000)⟩⟩, .regular ⟨.polynomial 70,[53, 387, 12],⟨areaIndex (0,2,9),false,(638223/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[392, 15, 369],⟨areaIndex (0,3,7),true,(303299/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 360, 389],⟨areaIndex (3,7,9),false,(48861/125000)⟩⟩,
   .regular ⟨.polynomial 51,[394, 361, 23],⟨areaIndex (0,8,9),false,(121001/250000)⟩⟩, .regular ⟨.polynomial 28,[18, 391, 7],⟨areaIndex (0,8,9),true,(41063/125000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 41, 31],⟨areaIndex (1,3,5),true,(368689/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 8, 370],⟨areaIndex (1,4,9),true,(379439/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(379439/1000000)⟩, ⟨areaIndex (1,3,5),true,(368689/500000)⟩, ⟨areaIndex (0,8,9),true,(41063/125000)⟩,
   ⟨areaIndex (0,8,9),false,(121001/250000)⟩, ⟨areaIndex (3,7,9),false,(48861/125000)⟩, ⟨areaIndex (0,3,7),true,(303299/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(638223/1000000)⟩, ⟨areaIndex (0,1,8),true,(194623/500000)⟩, ⟨areaIndex (0,3,5),false,(10957/20000)⟩,
   ⟨areaIndex (1,7,9),true,(153689/1000000)⟩, ⟨areaIndex (7,8,9),true,(23641/200000)⟩, ⟨areaIndex (2,7,8),true,(98181/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 63,[59, 375, 18],⟨areaIndex (3,4,7),true,(340203/1000000)⟩⟩, .regular ⟨.polynomial 68,[30, 376, 18],⟨areaIndex (3,5,7),true,(11019/31250)⟩⟩,
   .support 53 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 5] ⟨areaIndex (0,1,9),true,(41017/200000)⟩, .support 64 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [10, 56] ⟨areaIndex (0,1,4),true,(9047/50000)⟩,
   .support 71 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [59, 52] ⟨areaIndex (1,3,9),true,(164407/1000000)⟩, .regular ⟨.polynomial 31,[36],⟨areaIndex (1,2,5),true,(22089/200000)⟩⟩,
   .regular ⟨.polynomial 54,[28],⟨areaIndex (0,1,5),false,(114691/500000)⟩⟩, .regular ⟨.polynomial 33,[45],⟨areaIndex (2,4,5),false,(302771/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[31],⟨areaIndex (2,3,4),false,(27099/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[378, 23, 14, 53, 378],⟨areaIndex (0,1,7),false,(18189/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[379, 24, 15, 54, 416, 377],⟨areaIndex (0,2,7),false,(67909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[380, 25, 16, 55, 407, 36, 390],⟨areaIndex (4,5,7),true,(108323/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(108323/1000000)⟩, ⟨areaIndex (0,2,7),false,(67909/200000)⟩, ⟨areaIndex (0,1,7),false,(18189/50000)⟩,
   ⟨areaIndex (2,3,4),false,(27099/31250)⟩, ⟨areaIndex (2,4,5),false,(302771/1000000)⟩, ⟨areaIndex (0,1,5),false,(114691/500000)⟩,
   ⟨areaIndex (1,2,5),true,(22089/200000)⟩, ⟨areaIndex (1,3,9),true,(164407/1000000)⟩, ⟨areaIndex (0,1,4),true,(9047/50000)⟩,
   ⟨areaIndex (0,1,9),true,(41017/200000)⟩, ⟨areaIndex (3,5,7),true,(11019/31250)⟩, ⟨areaIndex (3,4,7),true,(340203/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[381, 28, 410, 19, 38, 402],⟨areaIndex (3,4,8),true,(134249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[382, 29, 411, 20, 37, 14],⟨areaIndex (3,5,8),true,(133151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[68, 400, 35, 58, 10, 67],⟨areaIndex (1,4,7),false,(160899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[69, 401, 36, 59, 55, 46, 43],⟨areaIndex (2,3,7),true,(2309/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[70, 402, 37, 60, 55, 11, 43],⟨areaIndex (3,7,9),true,(266209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[67, 392, 38, 415, 386, 7],⟨areaIndex (0,1,8),false,(116037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[68, 393, 39, 416, 14, 382, 3],⟨areaIndex (1,4,8),false,(33761/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[69, 394, 40, 417, 59, 3],⟨areaIndex (2,3,8),true,(199481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[70, 395, 41, 418, 59, 3],⟨areaIndex (3,8,9),true,(105599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[386, 4, 415, 26, 386],⟨areaIndex (0,3,7),false,(213989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[387, 5, 416, 27, 428, 53, 413],⟨areaIndex (1,2,7),true,(4753/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[388, 6, 417, 28, 392, 18],⟨areaIndex (1,3,7),false,(93467/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(93467/250000)⟩, ⟨areaIndex (1,2,7),true,(4753/50000)⟩, ⟨areaIndex (0,3,7),false,(213989/500000)⟩,
   ⟨areaIndex (3,8,9),true,(105599/500000)⟩, ⟨areaIndex (2,3,8),true,(199481/1000000)⟩, ⟨areaIndex (1,4,8),false,(33761/62500)⟩,
   ⟨areaIndex (0,1,8),false,(116037/200000)⟩, ⟨areaIndex (3,7,9),true,(266209/1000000)⟩, ⟨areaIndex (2,3,7),true,(2309/10000)⟩,
   ⟨areaIndex (1,4,7),false,(160899/500000)⟩, ⟨areaIndex (3,5,8),true,(133151/1000000)⟩, ⟨areaIndex (3,4,8),true,(134249/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[389, 3, 26, 422, 389],⟨areaIndex (0,8,9),false,(482989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[389, 24, 40, 39, 416, 408, 60],⟨areaIndex (2,7,9),true,(150821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 44, 412, 41, 57, 64, 6],⟨areaIndex (2,3,7),true,(4667/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[18, 26, 408, 0, 433, 432, 23],⟨areaIndex (0,1,7),true,(90559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[19, 27, 409, 1, 22, 29, 53],⟨areaIndex (1,5,7),true,(184957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[20, 28, 410, 2, 20],⟨areaIndex (3,4,7),false,(270409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 48, 405, 17, 25, 30, 39],⟨areaIndex (1,8,9),true,(194781/1000000)⟩⟩, .regular ⟨.polynomial 0,[406, 41],⟨areaIndex (0,3,9),true,(143611/200000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 407],⟨areaIndex (2,3,4),true,(698031/1000000)⟩⟩, .regular ⟨.polynomial 74,[5, 38, 47],⟨areaIndex (0,1,3),true,(697817/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[54, 39, 7],⟨areaIndex (0,2,3),true,(704431/1000000)⟩⟩, .regular ⟨.polynomial 69,[49, 6, 33],⟨areaIndex (1,3,5),true,(150193/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(150193/200000)⟩, ⟨areaIndex (0,2,3),true,(704431/1000000)⟩, ⟨areaIndex (0,1,3),true,(697817/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(698031/1000000)⟩, ⟨areaIndex (0,3,9),true,(143611/200000)⟩, ⟨areaIndex (1,8,9),true,(194781/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(270409/500000)⟩, ⟨areaIndex (1,5,7),true,(184957/1000000)⟩, ⟨areaIndex (0,1,7),true,(90559/500000)⟩,
   ⟨areaIndex (2,3,7),true,(4667/20000)⟩, ⟨areaIndex (2,7,9),true,(150821/1000000)⟩, ⟨areaIndex (0,8,9),false,(482989/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 76,[9, 48, 34],⟨areaIndex (2,3,5),true,(176777/250000)⟩⟩, .regular ⟨.polynomial 38,[418, 11, 408],⟨areaIndex (2,4,9),true,(336821/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[25, 413, 56],⟨areaIndex (3,4,7),true,(85479/250000)⟩⟩, .regular ⟨.polynomial 56,[25, 414, 56],⟨areaIndex (3,5,7),true,(44307/125000)⟩⟩,
   .regular ⟨.polynomial 57,[446, 64, 444, 5, 409],⟨areaIndex (0,2,5),true,(100201/1000000)⟩⟩, .regular ⟨.polynomial 8,[447, 424, 6, 432, 47],⟨areaIndex (1,2,3),true,(116199/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 65, 36, 9, 368],⟨areaIndex (1,2,4),true,(1594/15625)⟩⟩, .regular ⟨.polynomial 10,[9, 426, 11, 1, 410],⟨areaIndex (1,3,9),true,(41233/250000)⟩⟩,
   .regular ⟨.polynomial 65,[68, 60, 442, 8, 413],⟨areaIndex (3,5,8),true,(67293/500000)⟩⟩, .regular ⟨.polynomial 13,[10, 420, 443, 18, 23],⟨areaIndex (2,3,8),true,(10189/50000)⟩⟩,
   .regular ⟨.polynomial 14,[444, 29, 14, 421, 24],⟨areaIndex (3,8,9),true,(213881/1000000)⟩⟩, .regular ⟨.polynomial 40,[60, 426, 443, 14, 39],⟨areaIndex (0,3,4),true,(68317/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(68317/250000)⟩, ⟨areaIndex (3,8,9),true,(213881/1000000)⟩, ⟨areaIndex (2,3,8),true,(10189/50000)⟩,
   ⟨areaIndex (3,5,8),true,(67293/500000)⟩, ⟨areaIndex (1,3,9),true,(41233/250000)⟩, ⟨areaIndex (1,2,4),true,(1594/15625)⟩,
   ⟨areaIndex (1,2,3),true,(116199/1000000)⟩, ⟨areaIndex (0,2,5),true,(100201/1000000)⟩, ⟨areaIndex (3,5,7),true,(44307/125000)⟩,
   ⟨areaIndex (3,4,7),true,(85479/250000)⟩, ⟨areaIndex (2,4,9),true,(336821/1000000)⟩, ⟨areaIndex (2,3,5),true,(176777/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 66,[452, 427, 444, 12, 56],⟨areaIndex (1,4,5),true,(71633/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 428, 445, 12, 41],⟨areaIndex (0,3,5),true,(9919/40000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 429, 446, 13, 58],⟨areaIndex (2,4,5),true,(34261/250000)⟩⟩, .regular ⟨.polynomial 41,[59, 43, 10, 430, 14],⟨areaIndex (0,4,5),false,(221401/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 427, 57, 438, 28],⟨areaIndex (0,7,8),true,(120499/1000000)⟩⟩, .regular ⟨.polynomial 77,[43, 57, 447, 67, 58],⟨areaIndex (1,7,9),false,(403401/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[59, 28, 448, 27, 58],⟨areaIndex (0,2,7),true,(2696/15625)⟩⟩, .regular ⟨.polynomial 72,[44, 59, 449, 28, 60],⟨areaIndex (2,7,9),false,(7321/20000)⟩⟩,
   .regular ⟨.polynomial 60,[71, 431, 442, 17, 32],⟨areaIndex (4,7,8),true,(118073/1000000)⟩⟩, .regular ⟨.polynomial 43,[28, 432, 443, 17, 33],⟨areaIndex (5,7,8),true,(134179/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[444, 11, 27, 433, 417],⟨areaIndex (1,3,8),true,(25359/125000)⟩⟩, .regular ⟨.polynomial 44,[16, 64, 440, 25, 36, 11, 426],⟨areaIndex (1,4,7),true,(67723/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(67723/500000)⟩, ⟨areaIndex (1,3,8),true,(25359/125000)⟩, ⟨areaIndex (5,7,8),true,(134179/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(118073/1000000)⟩, ⟨areaIndex (2,7,9),false,(7321/20000)⟩, ⟨areaIndex (0,2,7),true,(2696/15625)⟩,
   ⟨areaIndex (1,7,9),false,(403401/1000000)⟩, ⟨areaIndex (0,7,8),true,(120499/1000000)⟩, ⟨areaIndex (0,4,5),false,(221401/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(34261/250000)⟩, ⟨areaIndex (0,3,5),true,(9919/40000)⟩, ⟨areaIndex (1,4,5),true,(71633/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 17,[435, 57, 446, 28, 1, 454, 35],⟨areaIndex (1,3,7),true,(108407/500000)⟩⟩, .regular ⟨.polynomial 78,[10, 0, 49, 19, 442, 25, 425],⟨areaIndex (2,5,7),true,(31347/250000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 13, 29, 466, 14, 56, 425],⟨areaIndex (0,2,4),true,(49491/250000)⟩⟩, .regular ⟨.polynomial 22,[469, 438, 21, 10, 28, 449, 432],⟨areaIndex (2,7,8),true,(10013/100000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 11, 32, 450, 61, 439, 433],⟨areaIndex (7,8,9),true,(60039/500000)⟩⟩, .regular ⟨.polynomial 47,[471, 48, 23, 459, 31, 39, 432],⟨areaIndex (1,7,9),true,(78283/500000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 59, 429],⟨areaIndex (0,3,5),false,(521739/1000000)⟩⟩, .regular ⟨.polynomial 79,[39, 72, 6],⟨areaIndex (0,1,3),true,(701231/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[40, 15, 454],⟨areaIndex (0,1,8),true,(394617/1000000)⟩⟩, .regular ⟨.polynomial 80,[14, 74, 42],⟨areaIndex (0,2,3),true,(709193/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[59, 464, 14],⟨areaIndex (0,2,9),false,(122519/200000)⟩⟩, .regular ⟨.polynomial 50,[469, 18, 446],⟨areaIndex (0,3,7),true,(306499/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(306499/1000000)⟩, ⟨areaIndex (0,2,9),false,(122519/200000)⟩, ⟨areaIndex (0,2,3),true,(709193/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(394617/1000000)⟩, ⟨areaIndex (0,1,3),true,(701231/1000000)⟩, ⟨areaIndex (0,3,5),false,(521739/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(78283/500000)⟩, ⟨areaIndex (7,8,9),true,(60039/500000)⟩, ⟨areaIndex (2,7,8),true,(10013/100000)⟩,
   ⟨areaIndex (0,2,4),true,(49491/250000)⟩, ⟨areaIndex (2,5,7),true,(31347/250000)⟩, ⟨areaIndex (1,3,7),true,(108407/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 27,[0, 437, 466],⟨areaIndex (3,7,9),false,(48461/125000)⟩⟩, .regular ⟨.polynomial 51,[471, 438, 26],⟨areaIndex (0,8,9),false,(240153/500000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 468, 9],⟨areaIndex (0,8,9),true,(333577/1000000)⟩⟩, .regular ⟨.polynomial 81,[14, 15, 36],⟨areaIndex (1,3,4),true,(21693/31250)⟩⟩,
   .regular ⟨.polynomial 67,[15, 47, 36],⟨areaIndex (1,3,5),true,(756227/1000000)⟩⟩, .regular ⟨.polynomial 82,[16, 23, 4],⟨areaIndex (1,3,9),false,(22971/40000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 12, 449],⟨areaIndex (1,4,9),true,(96253/250000)⟩⟩, .regular ⟨.polynomial 63,[66, 454, 22],⟨areaIndex (3,4,7),true,(172661/500000)⟩⟩,
   .regular ⟨.polynomial 68,[35, 455, 22],⟨areaIndex (3,5,7),true,(72353/200000)⟩⟩, .support 53 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 7] ⟨areaIndex (0,1,9),true,(209341/1000000)⟩,
   .support 64 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [13, 63] ⟨areaIndex (0,1,4),true,(93123/500000)⟩, .support 71 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [66, 59] ⟨areaIndex (1,3,9),true,(168919/1000000)⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(168919/1000000)⟩, ⟨areaIndex (0,1,4),true,(93123/500000)⟩, ⟨areaIndex (0,1,9),true,(209341/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(72353/200000)⟩, ⟨areaIndex (3,4,7),true,(172661/500000)⟩, ⟨areaIndex (1,4,9),true,(96253/250000)⟩,
   ⟨areaIndex (1,3,9),false,(22971/40000)⟩, ⟨areaIndex (1,3,5),true,(756227/1000000)⟩, ⟨areaIndex (1,3,4),true,(21693/31250)⟩,
   ⟨areaIndex (0,8,9),true,(333577/1000000)⟩, ⟨areaIndex (0,8,9),false,(240153/500000)⟩, ⟨areaIndex (3,7,9),false,(48461/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 31,[42],⟨areaIndex (1,2,5),true,(116199/1000000)⟩⟩, .regular ⟨.polynomial 54,[33],⟨areaIndex (0,1,5),false,(221401/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[53],⟨areaIndex (2,4,5),false,(301969/1000000)⟩⟩, .regular ⟨.polynomial 33,[36],⟨areaIndex (2,3,4),false,(215739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[457, 27, 16, 60, 457],⟨areaIndex (0,1,7),false,(178583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[458, 28, 17, 61, 495, 456],⟨areaIndex (0,2,7),false,(83113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[459, 29, 18, 62, 494, 453],⟨areaIndex (1,5,7),false,(378763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[460, 30, 19, 63, 487, 42, 470],⟨areaIndex (4,5,7),true,(110497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,5, false⟩,[461, 33, 490, 23, 6, 25],⟨areaIndex (0,5,8),false,(184901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[462, 34, 491, 24, 45, 17],⟨areaIndex (3,4,8),true,(27257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[463, 35, 492, 25, 44, 17],⟨areaIndex (3,5,8),true,(34253/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[77, 481, 42, 67, 9, 2],⟨areaIndex (0,5,7),false,(34963/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(34963/125000)⟩, ⟨areaIndex (3,5,8),true,(34253/250000)⟩, ⟨areaIndex (3,4,8),true,(27257/200000)⟩,
   ⟨areaIndex (0,5,8),false,(184901/500000)⟩, ⟨areaIndex (4,5,7),true,(110497/1000000)⟩, ⟨areaIndex (1,5,7),false,(378763/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(83113/250000)⟩, ⟨areaIndex (0,1,7),false,(178583/500000)⟩, ⟨areaIndex (2,3,4),false,(215739/250000)⟩,
   ⟨areaIndex (2,4,5),false,(301969/1000000)⟩, ⟨areaIndex (0,1,5),false,(221401/1000000)⟩, ⟨areaIndex (1,2,5),true,(116199/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[78, 482, 43, 68, 13, 77],⟨areaIndex (1,4,7),false,(155773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[79, 483, 44, 69, 27, 55, 51],⟨areaIndex (2,3,7),true,(3728/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[80, 484, 45, 70, 66, 14, 51],⟨areaIndex (3,7,9),true,(270977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[77, 474, 46, 497, 468, 10],⟨areaIndex (0,1,8),false,(287717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[78, 475, 47, 498, 33, 4],⟨areaIndex (0,5,8),false,(355771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[79, 476, 48, 499, 18, 465, 4],⟨areaIndex (1,4,8),false,(532887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,5, false⟩,[80, 477, 49, 500, 506, 465, 11],⟨areaIndex (1,5,8),false,(31097/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[81, 478, 50, 501, 33, 5],⟨areaIndex (2,3,8),true,(102977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[82, 479, 51, 502, 72, 5],⟨areaIndex (3,8,9),true,(214917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[470, 6, 499, 33, 470],⟨areaIndex (0,3,7),false,(42321/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[471, 7, 500, 34, 512, 64, 497],⟨areaIndex (1,2,7),true,(4787/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[472, 8, 501, 35, 476, 23],⟨areaIndex (1,3,7),false,(45983/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(45983/125000)⟩, ⟨areaIndex (1,2,7),true,(4787/50000)⟩, ⟨areaIndex (0,3,7),false,(42321/100000)⟩,
   ⟨areaIndex (3,8,9),true,(214917/1000000)⟩, ⟨areaIndex (2,3,8),true,(102977/500000)⟩, ⟨areaIndex (1,5,8),false,(31097/50000)⟩,
   ⟨areaIndex (1,4,8),false,(532887/1000000)⟩, ⟨areaIndex (0,5,8),false,(355771/1000000)⟩, ⟨areaIndex (0,1,8),false,(287717/500000)⟩,
   ⟨areaIndex (3,7,9),true,(270977/1000000)⟩, ⟨areaIndex (2,3,7),true,(3728/15625)⟩, ⟨areaIndex (1,4,7),false,(155773/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[473, 9, 502, 36, 475, 491],⟨areaIndex (2,3,7),false,(406723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[474, 4, 34, 507, 474],⟨areaIndex (0,8,9),false,(47927/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[474, 30, 50, 49, 501, 493, 72],⟨areaIndex (2,7,9),true,(152109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[9, 54, 497, 51, 69, 78, 7],⟨areaIndex (2,3,7),true,(120277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[9, 54, 498, 83, 26, 11],⟨areaIndex (0,5,7),false,(273583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 33, 494, 1, 519, 45, 30],⟨areaIndex (0,1,7),true,(184541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[26, 34, 495, 2, 29, 37, 65],⟨areaIndex (1,5,7),true,(192719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[27, 35, 496, 3, 27],⟨areaIndex (3,4,7),false,(264701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[28, 36, 497, 4, 442, 495],⟨areaIndex (3,5,7),false,(265249/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 60, 492, 23, 33, 38, 51],⟨areaIndex (1,8,9),true,(49863/250000)⟩⟩,
   .regular ⟨.polynomial 0,[493, 53],⟨areaIndex (0,3,9),true,(89991/125000)⟩⟩, .regular ⟨.polynomial 36,[55, 494],⟨areaIndex (2,3,4),true,(34999/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(34999/50000)⟩, ⟨areaIndex (0,3,9),true,(89991/125000)⟩, ⟨areaIndex (1,8,9),true,(49863/250000)⟩,
   ⟨areaIndex (3,5,7),false,(265249/500000)⟩, ⟨areaIndex (3,4,7),false,(264701/500000)⟩, ⟨areaIndex (1,5,7),true,(192719/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(184541/1000000)⟩, ⟨areaIndex (0,5,7),false,(273583/1000000)⟩, ⟨areaIndex (2,3,7),true,(120277/500000)⟩,
   ⟨areaIndex (2,7,9),true,(152109/1000000)⟩, ⟨areaIndex (0,8,9),false,(47927/100000)⟩, ⟨areaIndex (2,3,7),false,(406723/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 74,[6, 48, 59],⟨areaIndex (0,1,3),true,(353927/500000)⟩⟩, .regular ⟨.polynomial 75,[66, 49, 9],⟨areaIndex (0,2,3),true,(719597/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[61, 62, 42],⟨areaIndex (1,3,4),true,(348791/500000)⟩⟩, .regular ⟨.polynomial 69,[62, 8, 42],⟨areaIndex (1,3,5),true,(385649/500000)⟩⟩,
   .regular ⟨.polynomial 76,[12, 62, 43],⟨areaIndex (2,3,5),true,(727707/1000000)⟩⟩, .regular ⟨.polynomial 38,[506, 14, 496],⟨areaIndex (2,4,9),true,(338109/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 501, 69],⟨areaIndex (3,4,7),true,(173679/500000)⟩⟩, .regular ⟨.polynomial 56,[32, 502, 69],⟨areaIndex (3,5,7),true,(364191/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[534, 78, 532, 6, 497],⟨areaIndex (0,2,5),true,(102199/1000000)⟩⟩, .regular ⟨.polynomial 8,[535, 512, 7, 520, 58],⟨areaIndex (1,2,3),true,(61681/500000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 79, 45, 10, 456],⟨areaIndex (1,2,4),true,(27079/250000)⟩⟩, .regular ⟨.polynomial 10,[10, 514, 12, 1, 498],⟨areaIndex (1,3,9),true,(85973/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(85973/500000)⟩, ⟨areaIndex (1,2,4),true,(27079/250000)⟩, ⟨areaIndex (1,2,3),true,(61681/500000)⟩,
   ⟨areaIndex (0,2,5),true,(102199/1000000)⟩, ⟨areaIndex (3,5,7),true,(364191/1000000)⟩, ⟨areaIndex (3,4,7),true,(173679/500000)⟩,
   ⟨areaIndex (2,4,9),true,(338109/1000000)⟩, ⟨areaIndex (2,3,5),true,(727707/1000000)⟩, ⟨areaIndex (1,3,5),true,(385649/500000)⟩,
   ⟨areaIndex (1,3,4),true,(348791/500000)⟩, ⟨areaIndex (0,2,3),true,(719597/1000000)⟩, ⟨areaIndex (0,1,3),true,(353927/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 59,[84, 73, 530, 9, 501],⟨areaIndex (3,4,8),true,(27329/200000)⟩⟩, .regular ⟨.polynomial 65,[83, 74, 531, 9, 502],⟨areaIndex (3,5,8),true,(34651/250000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 509, 532, 22, 28],⟨areaIndex (2,3,8),true,(13187/62500)⟩⟩, .regular ⟨.polynomial 14,[533, 36, 16, 510, 29],⟨areaIndex (3,8,9),true,(871/4000)⟩⟩,
   .regular ⟨.polynomial 40,[73, 515, 532, 16, 49],⟨areaIndex (0,3,4),true,(276547/1000000)⟩⟩, .regular ⟨.polynomial 66,[541, 516, 533, 13, 70],⟨areaIndex (1,4,5),true,(154061/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 517, 534, 13, 51],⟨areaIndex (0,3,5),true,(255593/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 518, 535, 14, 72],⟨areaIndex (2,4,5),true,(14793/100000)⟩⟩,
   .regular ⟨.polynomial 41,[73, 53, 11, 519, 15],⟨areaIndex (0,4,5),false,(2543/12500)⟩⟩, .regular ⟨.polynomial 42,[27, 516, 69, 527, 33],⟨areaIndex (0,7,8),true,(6207/50000)⟩⟩,
   .regular ⟨.polynomial 77,[53, 69, 536, 81, 70],⟨areaIndex (1,7,9),false,(38599/100000)⟩⟩, .regular ⟨.polynomial 72,[71, 32, 537, 31, 70],⟨areaIndex (0,2,7),true,(177959/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(177959/1000000)⟩, ⟨areaIndex (1,7,9),false,(38599/100000)⟩, ⟨areaIndex (0,7,8),true,(6207/50000)⟩,
   ⟨areaIndex (0,4,5),false,(2543/12500)⟩, ⟨areaIndex (2,4,5),true,(14793/100000)⟩, ⟨areaIndex (0,3,5),true,(255593/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(154061/1000000)⟩, ⟨areaIndex (0,3,4),true,(276547/1000000)⟩, ⟨areaIndex (3,8,9),true,(871/4000)⟩,
   ⟨areaIndex (2,3,8),true,(13187/62500)⟩, ⟨areaIndex (3,5,8),true,(34651/250000)⟩, ⟨areaIndex (3,4,8),true,(27329/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 72,[54, 71, 538, 32, 72],⟨areaIndex (2,7,9),false,(173763/500000)⟩⟩, .regular ⟨.polynomial 60,[85, 520, 531, 18, 37],⟨areaIndex (4,7,8),true,(61029/500000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 521, 532, 18, 38],⟨areaIndex (5,7,8),true,(17599/125000)⟩⟩, .regular ⟨.polynomial 61,[533, 11, 29, 522, 506],⟨areaIndex (1,3,8),true,(25889/125000)⟩⟩,
   .regular ⟨.polynomial 16,[66, 531, 29, 539, 70],⟨areaIndex (0,2,9),true,(18811/125000)⟩⟩, .regular ⟨.polynomial 44,[18, 77, 530, 28, 42, 12, 516],⟨areaIndex (1,4,7),true,(139549/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[525, 68, 536, 31, 2, 544, 40],⟨areaIndex (1,3,7),true,(220509/1000000)⟩⟩, .regular ⟨.polynomial 78,[11, 0, 59, 21, 532, 27, 515],⟨areaIndex (2,5,7),true,(1649/12500)⟩⟩,
   .regular ⟨.polynomial 45,[30, 14, 32, 556, 15, 67, 515],⟨areaIndex (0,2,4),true,(210159/1000000)⟩⟩, .regular ⟨.polynomial 84,[559, 54, 544, 81, 4, 2, 44],⟨areaIndex (0,1,9),true,(3338/15625)⟩⟩,
   .regular ⟨.polynomial 22,[560, 529, 24, 12, 32, 540, 523],⟨areaIndex (2,7,8),true,(103223/1000000)⟩⟩, .regular ⟨.polynomial 23,[23, 13, 36, 541, 1, 530, 524],⟨areaIndex (7,8,9),true,(122849/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(122849/1000000)⟩, ⟨areaIndex (2,7,8),true,(103223/1000000)⟩, ⟨areaIndex (0,1,9),true,(3338/15625)⟩,
   ⟨areaIndex (0,2,4),true,(210159/1000000)⟩, ⟨areaIndex (2,5,7),true,(1649/12500)⟩, ⟨areaIndex (1,3,7),true,(220509/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(139549/1000000)⟩, ⟨areaIndex (0,2,9),true,(18811/125000)⟩, ⟨areaIndex (1,3,8),true,(25889/125000)⟩,
   ⟨areaIndex (5,7,8),true,(17599/125000)⟩, ⟨areaIndex (4,7,8),true,(61029/500000)⟩, ⟨areaIndex (2,7,9),false,(173763/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 47,[562, 57, 26, 550, 35, 45, 523],⟨areaIndex (1,7,9),true,(10031/62500)⟩⟩, .regular ⟨.polynomial 79,[43, 85, 6],⟨areaIndex (0,1,3),true,(711549/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[44, 16, 544],⟨areaIndex (0,1,8),true,(401681/1000000)⟩⟩, .regular ⟨.polynomial 80,[15, 87, 47],⟨areaIndex (0,2,3),true,(181253/250000)⟩⟩,
   .regular ⟨.polynomial 70,[70, 554, 15],⟨areaIndex (0,2,9),false,(293489/500000)⟩⟩, .regular ⟨.polynomial 85,[89, 48, 44],⟨areaIndex (0,3,5),false,(248791/500000)⟩⟩,
   .regular ⟨.polynomial 50,[560, 20, 537],⟨areaIndex (0,3,7),true,(15507/50000)⟩⟩, .regular ⟨.polynomial 27,[0, 528, 557],⟨areaIndex (3,7,9),false,(384047/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[562, 529, 28],⟨areaIndex (0,8,9),false,(476437/1000000)⟩⟩, .regular ⟨.polynomial 28,[23, 559, 9],⟨areaIndex (0,8,9),true,(339989/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[15, 16, 39],⟨areaIndex (1,3,4),true,(88427/125000)⟩⟩, .regular ⟨.polynomial 67,[16, 52, 39],⟨areaIndex (1,3,5),true,(777419/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(777419/1000000)⟩, ⟨areaIndex (1,3,4),true,(88427/125000)⟩, ⟨areaIndex (0,8,9),true,(339989/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(476437/1000000)⟩, ⟨areaIndex (3,7,9),false,(384047/1000000)⟩, ⟨areaIndex (0,3,7),true,(15507/50000)⟩,
   ⟨areaIndex (0,3,5),false,(248791/500000)⟩, ⟨areaIndex (0,2,9),false,(293489/500000)⟩, ⟨areaIndex (0,2,3),true,(181253/250000)⟩,
   ⟨areaIndex (0,1,8),true,(401681/1000000)⟩, ⟨areaIndex (0,1,3),true,(711549/1000000)⟩, ⟨areaIndex (1,7,9),true,(10031/62500)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 82,[17, 25, 4],⟨areaIndex (1,3,9),false,(68691/125000)⟩⟩, .regular ⟨.polynomial 52,[19, 12, 540],⟨areaIndex (1,4,9),true,(78609/200000)⟩⟩,
   .regular ⟨.polynomial 63,[37, 545, 24],⟨areaIndex (3,4,7),true,(351703/1000000)⟩⟩, .regular ⟨.polynomial 68,[37, 546, 24],⟨areaIndex (3,5,7),true,(93099/250000)⟩⟩,
   .support 53 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [13, 7] ⟨areaIndex (0,1,9),true,(214607/1000000)⟩, .support 64 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [14, 71] ⟨areaIndex (0,1,4),true,(96221/500000)⟩,
   .support 71 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [75, 66] ⟨areaIndex (1,3,9),true,(34707/200000)⟩, .regular ⟨.polynomial 31,[45],⟨areaIndex (1,2,5),true,(61681/500000)⟩⟩,
   .regular ⟨.polynomial 54,[35],⟨areaIndex (0,1,5),false,(2543/12500)⟩⟩, .regular ⟨.polynomial 33,[57],⟨areaIndex (2,4,5),false,(15001/50000)⟩⟩,
   .regular ⟨.polynomial 33,[38],⟨areaIndex (2,3,4),false,(85207/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[548, 28, 16, 65, 548],⟨areaIndex (0,1,7),false,(34983/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(34983/100000)⟩, ⟨areaIndex (2,3,4),false,(85207/100000)⟩, ⟨areaIndex (2,4,5),false,(15001/50000)⟩,
   ⟨areaIndex (0,1,5),false,(2543/12500)⟩, ⟨areaIndex (1,2,5),true,(61681/500000)⟩, ⟨areaIndex (1,3,9),true,(34707/200000)⟩,
   ⟨areaIndex (0,1,4),true,(96221/500000)⟩, ⟨areaIndex (0,1,9),true,(214607/1000000)⟩, ⟨areaIndex (3,5,7),true,(93099/250000)⟩,
   ⟨areaIndex (3,4,7),true,(351703/1000000)⟩, ⟨areaIndex (1,4,9),true,(78609/200000)⟩, ⟨areaIndex (1,3,9),false,(68691/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[549, 29, 17, 66, 586, 547],⟨areaIndex (0,2,7),false,(162287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[550, 30, 18, 67, 585, 544],⟨areaIndex (1,5,7),false,(185061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[551, 31, 19, 68, 578, 44, 561],⟨areaIndex (4,5,7),true,(28627/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,5, false⟩,[552, 35, 581, 24, 6, 21],⟨areaIndex (0,5,8),false,(349469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[553, 36, 582, 25, 47, 17],⟨areaIndex (3,4,8),true,(139771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[554, 37, 583, 26, 46, 17],⟨areaIndex (3,5,8),true,(35559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[86, 572, 44, 72, 9, 2],⟨areaIndex (0,5,7),false,(130743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[87, 573, 45, 73, 13, 85],⟨areaIndex (1,4,7),false,(300701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[88, 574, 46, 74, 28, 58, 53],⟨areaIndex (2,3,7),true,(248701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[89, 575, 47, 75, 70, 14, 53],⟨areaIndex (3,7,9),true,(276021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,3, true⟩,[557, 1, 27, 46, 559, 60],⟨areaIndex (1,3,7),false,(360087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[85, 566, 49, 589, 560, 11],⟨areaIndex (0,1,8),false,(114077/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(114077/200000)⟩, ⟨areaIndex (1,3,7),false,(360087/1000000)⟩, ⟨areaIndex (3,7,9),true,(276021/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(248701/1000000)⟩, ⟨areaIndex (1,4,7),false,(300701/1000000)⟩, ⟨areaIndex (0,5,7),false,(130743/500000)⟩,
   ⟨areaIndex (3,5,8),true,(35559/250000)⟩, ⟨areaIndex (3,4,8),true,(139771/1000000)⟩, ⟨areaIndex (0,5,8),false,(349469/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(28627/250000)⟩, ⟨areaIndex (1,5,7),false,(185061/500000)⟩, ⟨areaIndex (0,2,7),false,(162287/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[86, 567, 50, 590, 30, 5],⟨areaIndex (0,5,8),false,(336357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[87, 568, 51, 591, 19, 557, 5],⟨areaIndex (1,4,8),false,(52507/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,5, false⟩,[88, 569, 52, 592, 598, 557, 12],⟨areaIndex (1,5,8),false,(153973/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[89, 570, 53, 593, 35, 6],⟨areaIndex (2,3,8),true,(53493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[90, 571, 54, 594, 77, 6],⟨areaIndex (3,8,9),true,(109429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[562, 7, 591, 34, 562],⟨areaIndex (0,3,7),false,(209083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[563, 8, 592, 35, 565, 581],⟨areaIndex (2,3,7),false,(402133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[564, 2, 33, 597, 564],⟨areaIndex (0,8,9),false,(475329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[564, 29, 50, 49, 591, 583, 74],⟨areaIndex (2,7,9),true,(76717/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 55, 587, 51, 71, 81, 5],⟨areaIndex (2,3,7),true,(249573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[7, 55, 588, 87, 25, 9],⟨areaIndex (0,5,7),false,(255183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[24, 32, 584, 1, 609, 45, 29],⟨areaIndex (0,1,7),true,(94819/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(94819/500000)⟩, ⟨areaIndex (0,5,7),false,(255183/1000000)⟩, ⟨areaIndex (2,3,7),true,(249573/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(76717/500000)⟩, ⟨areaIndex (0,8,9),false,(475329/1000000)⟩, ⟨areaIndex (2,3,7),false,(402133/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(209083/500000)⟩, ⟨areaIndex (3,8,9),true,(109429/500000)⟩, ⟨areaIndex (2,3,8),true,(53493/250000)⟩,
   ⟨areaIndex (1,5,8),false,(153973/250000)⟩, ⟨areaIndex (1,4,8),false,(52507/100000)⟩, ⟨areaIndex (0,5,8),false,(336357/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[25, 33, 585, 2, 28, 36, 66],⟨areaIndex (1,5,7),true,(203741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[26, 34, 586, 3, 26],⟨areaIndex (3,4,7),false,(509497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[27, 35, 587, 4, 532, 585],⟨areaIndex (3,5,7),false,(515103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 61, 582, 22, 32, 37, 50],⟨areaIndex (1,8,9),true,(206067/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[583, 52],⟨areaIndex (0,3,9),true,(722699/1000000)⟩⟩, .regular ⟨.polynomial 36,[54, 584],⟨areaIndex (2,3,4),true,(703073/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[66, 47, 8],⟨areaIndex (0,2,3),true,(92209/125000)⟩⟩, .regular ⟨.polynomial 69,[60, 6, 39],⟨areaIndex (1,3,5),true,(398323/500000)⟩⟩,
   .regular ⟨.polynomial 76,[10, 60, 40],⟨areaIndex (2,3,5),true,(753889/1000000)⟩⟩, .regular ⟨.polynomial 38,[594, 12, 584],⟨areaIndex (2,4,9),true,(169717/500000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 589, 68],⟨areaIndex (3,4,7),true,(354829/1000000)⟩⟩, .regular ⟨.polynomial 56,[29, 590, 68],⟨areaIndex (3,5,7),true,(94007/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(94007/250000)⟩, ⟨areaIndex (3,4,7),true,(354829/1000000)⟩, ⟨areaIndex (2,4,9),true,(169717/500000)⟩,
   ⟨areaIndex (2,3,5),true,(753889/1000000)⟩, ⟨areaIndex (1,3,5),true,(398323/500000)⟩, ⟨areaIndex (0,2,3),true,(92209/125000)⟩,
   ⟨areaIndex (2,3,4),true,(703073/1000000)⟩, ⟨areaIndex (0,3,9),true,(722699/1000000)⟩, ⟨areaIndex (1,8,9),true,(206067/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(515103/1000000)⟩, ⟨areaIndex (3,4,7),false,(509497/1000000)⟩, ⟨areaIndex (1,5,7),true,(203741/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 57,[622, 77, 620, 5, 585],⟨areaIndex (0,2,5),true,(104913/1000000)⟩⟩, .regular ⟨.polynomial 8,[623, 600, 6, 608, 56],⟨areaIndex (1,2,3),true,(13161/100000)⟩⟩,
   .regular ⟨.polynomial 65,[79, 70, 616, 6, 587],⟨areaIndex (3,5,8),true,(144267/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 594, 617, 17, 21],⟨areaIndex (2,3,8),true,(219563/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[83, 595, 618, 5, 22],⟨areaIndex (3,4,8),true,(140417/1000000)⟩⟩, .regular ⟨.polynomial 14,[619, 31, 12, 596, 23],⟨areaIndex (3,8,9),true,(44423/200000)⟩⟩,
   .regular ⟨.polynomial 40,[69, 601, 618, 12, 44],⟨areaIndex (0,3,4),true,(283083/1000000)⟩⟩, .regular ⟨.polynomial 66,[627, 602, 619, 11, 61],⟨areaIndex (1,4,5),true,(83139/500000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 603, 620, 11, 46],⟨areaIndex (0,3,5),true,(26621/100000)⟩⟩, .regular ⟨.polynomial 41,[8, 604, 621, 12, 63],⟨areaIndex (2,4,5),true,(160513/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[22, 601, 63, 612, 35],⟨areaIndex (0,7,8),true,(64539/500000)⟩⟩, .regular ⟨.polynomial 72,[64, 26, 621, 25, 63],⟨areaIndex (0,2,7),true,(92171/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(92171/500000)⟩, ⟨areaIndex (0,7,8),true,(64539/500000)⟩, ⟨areaIndex (2,4,5),true,(160513/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(26621/100000)⟩, ⟨areaIndex (1,4,5),true,(83139/500000)⟩, ⟨areaIndex (0,3,4),true,(283083/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(44423/200000)⟩, ⟨areaIndex (3,4,8),true,(140417/1000000)⟩, ⟨areaIndex (2,3,8),true,(219563/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(144267/1000000)⟩, ⟨areaIndex (1,2,3),true,(13161/100000)⟩, ⟨areaIndex (0,2,5),true,(104913/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 72,[47, 64, 622, 26, 65],⟨areaIndex (2,7,9),false,(327083/1000000)⟩⟩, .regular ⟨.polynomial 60,[79, 604, 615, 14, 38],⟨areaIndex (4,7,8),true,(127683/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[25, 605, 616, 14, 39],⟨areaIndex (5,7,8),true,(149737/1000000)⟩⟩, .regular ⟨.polynomial 61,[617, 9, 23, 606, 590],⟨areaIndex (1,3,8),true,(212563/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 615, 23, 623, 63],⟨areaIndex (0,2,9),true,(79313/500000)⟩⟩, .regular ⟨.polynomial 87,[15, 627, 616, 29, 624, 70, 52],⟨areaIndex (1,3,9),true,(180911/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[609, 61, 620, 25, 2, 628, 34],⟨areaIndex (1,3,7),true,(14061/62500)⟩⟩, .regular ⟨.polynomial 78,[9, 0, 52, 17, 616, 23, 599],⟨areaIndex (2,5,7),true,(140069/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 12, 26, 640, 13, 60, 599],⟨areaIndex (0,2,4),true,(112589/500000)⟩⟩, .regular ⟨.polynomial 84,[643, 47, 628, 74, 4, 2, 38],⟨areaIndex (0,1,9),true,(224303/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[14, 75, 634, 3, 642, 23, 31],⟨areaIndex (0,1,4),true,(51199/250000)⟩⟩, .regular ⟨.polynomial 89,[21, 56, 27, 620, 63, 24, 565],⟨areaIndex (1,4,7),true,(146561/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(146561/1000000)⟩, ⟨areaIndex (0,1,4),true,(51199/250000)⟩, ⟨areaIndex (0,1,9),true,(224303/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(112589/500000)⟩, ⟨areaIndex (2,5,7),true,(140069/1000000)⟩, ⟨areaIndex (1,3,7),true,(14061/62500)⟩,
   ⟨areaIndex (1,3,9),true,(180911/1000000)⟩, ⟨areaIndex (0,2,9),true,(79313/500000)⟩, ⟨areaIndex (1,3,8),true,(212563/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(149737/1000000)⟩, ⟨areaIndex (4,7,8),true,(127683/1000000)⟩, ⟨areaIndex (2,7,9),false,(327083/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 23,[6, 13, 31, 626, 2, 615, 609],⟨areaIndex (7,8,9),true,(31637/250000)⟩⟩, .regular ⟨.polynomial 79,[37, 78, 6],⟨areaIndex (0,1,3),true,(362377/500000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 15, 628],⟨areaIndex (0,1,8),true,(102929/250000)⟩⟩, .regular ⟨.polynomial 80,[15, 80, 41],⟨areaIndex (0,2,3),true,(148811/200000)⟩⟩,
   .regular ⟨.polynomial 70,[63, 638, 15],⟨areaIndex (0,2,9),false,(558657/1000000)⟩⟩, .regular ⟨.polynomial 85,[82, 42, 38],⟨areaIndex (0,3,5),false,(230073/500000)⟩⟩,
   .regular ⟨.polynomial 50,[644, 19, 621],⟨areaIndex (0,3,7),true,(157539/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 612, 641],⟨areaIndex (3,7,9),false,(379109/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 642, 7],⟨areaIndex (0,8,9),true,(174313/500000)⟩⟩, .regular ⟨.polynomial 81,[14, 9, 34],⟨areaIndex (1,3,4),true,(363183/500000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 45, 34],⟨areaIndex (1,3,5),true,(160949/200000)⟩⟩, .regular ⟨.polynomial 63,[30, 626, 21],⟨areaIndex (3,4,7),true,(3611/10000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(3611/10000)⟩, ⟨areaIndex (1,3,5),true,(160949/200000)⟩, ⟨areaIndex (1,3,4),true,(363183/500000)⟩,
   ⟨areaIndex (0,8,9),true,(174313/500000)⟩, ⟨areaIndex (3,7,9),false,(379109/1000000)⟩, ⟨areaIndex (0,3,7),true,(157539/500000)⟩,
   ⟨areaIndex (0,3,5),false,(230073/500000)⟩, ⟨areaIndex (0,2,9),false,(558657/1000000)⟩, ⟨areaIndex (0,2,3),true,(148811/200000)⟩,
   ⟨areaIndex (0,1,8),true,(102929/250000)⟩, ⟨areaIndex (0,1,3),true,(362377/500000)⟩, ⟨areaIndex (7,8,9),true,(31637/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 68,[33, 627, 21],⟨areaIndex (3,5,7),true,(96751/250000)⟩⟩, .regular ⟨.polynomial 31,[35],⟨areaIndex (1,2,5),true,(13161/100000)⟩⟩,
   .regular ⟨.polynomial 33,[44],⟨areaIndex (2,4,5),false,(296927/1000000)⟩⟩, .regular ⟨.polynomial 33,[29],⟨areaIndex (2,3,4),false,(839487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[625, 21, 9, 52, 625],⟨areaIndex (0,1,7),false,(13617/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[626, 22, 10, 53, 661, 620],⟨areaIndex (1,5,7),false,(179537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[627, 23, 11, 54, 654, 34, 637],⟨areaIndex (4,5,7),true,(59611/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[628, 27, 657, 16, 36, 9],⟨areaIndex (3,4,8),true,(145063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[629, 28, 658, 17, 35, 9],⟨areaIndex (3,5,8),true,(37317/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[69, 647, 34, 57, 22, 67],⟨areaIndex (1,4,7),false,(71811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[70, 648, 35, 58, 18, 44, 42],⟨areaIndex (2,3,7),true,(260709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[71, 649, 36, 59, 54, 29, 41],⟨areaIndex (3,7,9),true,(282947/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(282947/1000000)⟩, ⟨areaIndex (2,3,7),true,(260709/1000000)⟩, ⟨areaIndex (1,4,7),false,(71811/250000)⟩,
   ⟨areaIndex (3,5,8),true,(37317/250000)⟩, ⟨areaIndex (3,4,8),true,(145063/1000000)⟩, ⟨areaIndex (4,5,7),true,(59611/500000)⟩,
   ⟨areaIndex (1,5,7),false,(179537/500000)⟩, ⟨areaIndex (0,1,7),false,(13617/40000)⟩, ⟨areaIndex (2,3,4),false,(839487/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(296927/1000000)⟩, ⟨areaIndex (1,2,5),true,(13161/100000)⟩, ⟨areaIndex (3,5,7),true,(96751/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,1,3, true⟩,[631, 1, 17, 36, 633, 46],⟨areaIndex (1,3,7),false,(345437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, true⟩,[67, 640, 38, 663, 634, 8],⟨areaIndex (0,1,8),false,(564553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[68, 641, 39, 664, 27, 630, 4],⟨areaIndex (1,4,8),false,(128719/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,5, false⟩,[69, 642, 40, 665, 671, 630, 9],⟨areaIndex (1,5,8),false,(15223/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[70, 643, 41, 666, 24, 5],⟨areaIndex (2,3,8),true,(223459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[71, 644, 42, 667, 60, 5],⟨areaIndex (3,8,9),true,(44731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[635, 6, 664, 23, 635],⟨areaIndex (0,3,7),false,(10281/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[636, 7, 665, 24, 677, 53, 662],⟨areaIndex (1,2,7),true,(97561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[637, 2, 23, 670, 637],⟨areaIndex (0,8,9),false,(117633/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[637, 21, 33, 38, 664, 656, 59],⟨areaIndex (2,7,9),true,(154991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 44, 660, 34, 56, 64, 5],⟨areaIndex (2,3,7),true,(16311/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,4, false⟩,[7, 44, 661, 70, 51, 8],⟨areaIndex (1,4,7),false,(284233/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(284233/1000000)⟩, ⟨areaIndex (2,3,7),true,(16311/62500)⟩, ⟨areaIndex (2,7,9),true,(154991/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(117633/250000)⟩, ⟨areaIndex (1,2,7),true,(97561/1000000)⟩, ⟨areaIndex (0,3,7),false,(10281/25000)⟩,
   ⟨areaIndex (3,8,9),true,(44731/200000)⟩, ⟨areaIndex (2,3,8),true,(223459/1000000)⟩, ⟨areaIndex (1,5,8),false,(15223/25000)⟩,
   ⟨areaIndex (1,4,8),false,(128719/250000)⟩, ⟨areaIndex (0,1,8),false,(564553/1000000)⟩, ⟨areaIndex (1,3,7),false,(345437/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[20, 24, 657, 1, 682, 34, 37],⟨areaIndex (0,1,7),true,(197741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[21, 25, 658, 2, 23, 26, 53],⟨areaIndex (1,5,7),true,(108479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[22, 26, 659, 3, 604, 657],⟨areaIndex (3,5,7),false,(247823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[605, 26, 43, 4, 605],⟨areaIndex (2,3,7),false,(379927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 49, 655, 19, 62, 26, 8],⟨areaIndex (1,2,8),true,(28559/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 50, 656, 20, 30, 46],⟨areaIndex (1,3,8),true,(7/32)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[3, 51, 657, 21, 646, 58, 6],⟨areaIndex (1,4,8),false,(255797/500000)⟩⟩, .regular ⟨.polynomial 0,[658, 42],⟨areaIndex (0,3,9),true,(363199/500000)⟩⟩,
   .regular ⟨.polynomial 74,[7, 37, 49],⟨areaIndex (0,1,3),true,(147559/200000)⟩⟩, .regular ⟨.polynomial 75,[57, 38, 10],⟨areaIndex (0,2,3),true,(190099/250000)⟩⟩,
   .regular ⟨.polynomial 69,[51, 8, 33],⟨areaIndex (1,3,5),true,(414469/500000)⟩⟩, .regular ⟨.polynomial 90,[12, 668, 35],⟨areaIndex (2,3,4),true,(178769/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(178769/250000)⟩, ⟨areaIndex (1,3,5),true,(414469/500000)⟩, ⟨areaIndex (0,2,3),true,(190099/250000)⟩,
   ⟨areaIndex (0,1,3),true,(147559/200000)⟩, ⟨areaIndex (0,3,9),true,(363199/500000)⟩, ⟨areaIndex (1,4,8),false,(255797/500000)⟩,
   ⟨areaIndex (1,3,8),true,(7/32)⟩, ⟨areaIndex (1,2,8),true,(28559/250000)⟩, ⟨areaIndex (2,3,7),false,(379927/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(247823/500000)⟩, ⟨areaIndex (1,5,7),true,(108479/500000)⟩, ⟨areaIndex (0,1,7),true,(197741/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 76,[13, 52, 35],⟨areaIndex (2,3,5),true,(788049/1000000)⟩⟩, .regular ⟨.polynomial 55,[29, 664, 59],⟨areaIndex (3,4,7),true,(182873/500000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 665, 59],⟨areaIndex (3,5,7),true,(78401/200000)⟩⟩, .regular ⟨.polynomial 8,[697, 674, 5, 682, 46],⟨areaIndex (1,2,3),true,(28413/200000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 66, 38, 4, 618],⟨areaIndex (1,2,4),true,(64451/500000)⟩⟩, .regular ⟨.polynomial 65,[68, 11, 691, 6, 662],⟨areaIndex (3,5,8),true,(76847/500000)⟩⟩,
   .regular ⟨.polynomial 91,[8, 673, 69, 6, 620],⟨areaIndex (0,3,4),true,(143923/500000)⟩⟩, .regular ⟨.polynomial 13,[9, 670, 693, 20, 24],⟨areaIndex (2,3,8),true,(115489/500000)⟩⟩,
   .regular ⟨.polynomial 86,[1, 671, 694, 6, 25],⟨areaIndex (3,4,8),true,(73903/500000)⟩⟩, .regular ⟨.polynomial 92,[10, 672, 62, 3, 18],⟨areaIndex (1,3,8),true,(225299/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[61, 677, 694, 10, 43],⟨areaIndex (0,3,4),true,(58899/200000)⟩⟩, .regular ⟨.polynomial 93,[703, 10, 74, 45, 662],⟨areaIndex (0,2,5),true,(109399/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(109399/1000000)⟩, ⟨areaIndex (0,3,4),true,(58899/200000)⟩, ⟨areaIndex (1,3,8),true,(225299/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(73903/500000)⟩, ⟨areaIndex (2,3,8),true,(115489/500000)⟩, ⟨areaIndex (0,3,4),true,(143923/500000)⟩,
   ⟨areaIndex (3,5,8),true,(76847/500000)⟩, ⟨areaIndex (1,2,4),true,(64451/500000)⟩, ⟨areaIndex (1,2,3),true,(28413/200000)⟩,
   ⟨areaIndex (3,5,7),true,(78401/200000)⟩, ⟨areaIndex (3,4,7),true,(182873/500000)⟩, ⟨areaIndex (2,3,5),true,(788049/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 66,[704, 679, 696, 13, 54],⟨areaIndex (1,4,5),true,(46583/250000)⟩⟩, .regular ⟨.polynomial 41,[1, 680, 697, 12, 46],⟨areaIndex (0,3,5),true,(4392/15625)⟩⟩,
   .regular ⟨.polynomial 41,[2, 681, 698, 13, 56],⟨areaIndex (2,4,5),true,(181383/1000000)⟩⟩, .regular ⟨.polynomial 42,[26, 678, 56, 689, 38],⟨areaIndex (0,7,8),true,(138063/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[57, 30, 698, 29, 56],⟨areaIndex (0,2,7),true,(192833/1000000)⟩⟩, .regular ⟨.polynomial 94,[33, 15, 70, 686, 25],⟨areaIndex (1,4,7),true,(148989/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 681, 692, 16, 41],⟨areaIndex (4,7,8),true,(138579/1000000)⟩⟩, .regular ⟨.polynomial 43,[29, 682, 693, 16, 42],⟨areaIndex (5,7,8),true,(163947/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[683, 70, 694, 24, 10, 702, 35],⟨areaIndex (1,3,7),true,(116217/500000)⟩⟩, .regular ⟨.polynomial 78,[6, 0, 50, 17, 690, 22, 673],⟨areaIndex (2,5,7),true,(152277/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 9, 22, 714, 11, 56, 673],⟨areaIndex (0,2,4),true,(249397/1000000)⟩⟩, .regular ⟨.polynomial 95,[25, 697, 64, 30, 6, 13, 45],⟨areaIndex (2,3,7),true,(265971/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(265971/1000000)⟩, ⟨areaIndex (0,2,4),true,(249397/1000000)⟩, ⟨areaIndex (2,5,7),true,(152277/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(116217/500000)⟩, ⟨areaIndex (5,7,8),true,(163947/1000000)⟩, ⟨areaIndex (4,7,8),true,(138579/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(148989/1000000)⟩, ⟨areaIndex (0,2,7),true,(192833/1000000)⟩, ⟨areaIndex (0,7,8),true,(138063/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(181383/1000000)⟩, ⟨areaIndex (0,3,5),true,(4392/15625)⟩, ⟨areaIndex (1,4,5),true,(46583/250000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 96,[27, 693, 3, 1, 65, 19, 56],⟨areaIndex (0,1,7),true,(99583/500000)⟩⟩, .regular ⟨.polynomial 88,[12, 66, 709, 4, 717, 23, 34],⟨areaIndex (0,1,4),true,(7209/31250)⟩⟩,
   .regular ⟨.polynomial 89,[22, 55, 27, 695, 60, 24, 640],⟨areaIndex (1,4,7),true,(156741/1000000)⟩⟩, .regular ⟨.polynomial 25,[684, 713, 17],⟨areaIndex (0,1,8),false,(28109/50000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 12, 702],⟨areaIndex (0,1,8),true,(430229/1000000)⟩⟩, .regular ⟨.polynomial 80,[12, 70, 5],⟨areaIndex (0,2,3),true,(386941/500000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 40, 27],⟨areaIndex (1,3,5),true,(841397/1000000)⟩⟩, .regular ⟨.polynomial 97,[7, 700, 29],⟨areaIndex (2,3,4),true,(724717/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[8, 10, 29],⟨areaIndex (2,3,5),true,(810253/1000000)⟩⟩, .regular ⟨.polynomial 63,[24, 696, 14],⟨areaIndex (3,4,7),true,(75877/200000)⟩⟩,
   .regular ⟨.polynomial 68,[28, 697, 14],⟨areaIndex (3,5,7),true,(410641/1000000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (1,2,5),true,(28413/200000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(28413/200000)⟩, ⟨areaIndex (3,5,7),true,(410641/1000000)⟩, ⟨areaIndex (3,4,7),true,(75877/200000)⟩,
   ⟨areaIndex (2,3,5),true,(810253/1000000)⟩, ⟨areaIndex (2,3,4),true,(724717/1000000)⟩, ⟨areaIndex (1,3,5),true,(841397/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(386941/500000)⟩, ⟨areaIndex (0,1,8),true,(430229/1000000)⟩, ⟨areaIndex (0,1,8),false,(28109/50000)⟩,
   ⟨areaIndex (1,4,7),true,(156741/1000000)⟩, ⟨areaIndex (0,1,4),true,(7209/31250)⟩, ⟨areaIndex (0,1,7),true,(99583/500000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 33,[21],⟨areaIndex (2,3,4),false,(818617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[694, 27, 723, 8, 23, 6],⟨areaIndex (3,5,8),true,(160797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[10, 712, 22, 13, 12, 43],⟨areaIndex (1,4,7),false,(263161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[11, 713, 23, 14, 9, 35, 31],⟨areaIndex (2,3,7),true,(69521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[57, 703, 24, 726, 14, 692, 1],⟨areaIndex (1,4,8),false,(497183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[58, 704, 25, 727, 11, 1],⟨areaIndex (2,3,8),true,(237897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[1, 23, 716, 15, 38, 10, 0],⟨areaIndex (2,3,7),true,(17579/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 9, 712, 0, 7, 12, 30],⟨areaIndex (1,5,7),true,(118361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 10, 713, 1, 11, 29],⟨areaIndex (2,5,7),true,(15437/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 11, 714, 2, 659, 712],⟨areaIndex (3,5,7),false,(3683/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[660, 11, 1, 3, 42, 697],⟨areaIndex (1,3,7),false,(309031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, false⟩,[1, 27, 710, 9, 0, 3],⟨areaIndex (1,7,8),false,(2839/31250)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(2839/31250)⟩, ⟨areaIndex (1,3,7),false,(309031/1000000)⟩, ⟨areaIndex (3,5,7),false,(3683/8000)⟩,
   ⟨areaIndex (2,5,7),true,(15437/100000)⟩, ⟨areaIndex (1,5,7),true,(118361/500000)⟩, ⟨areaIndex (2,3,7),true,(17579/62500)⟩,
   ⟨areaIndex (2,3,8),true,(237897/1000000)⟩, ⟨areaIndex (1,4,8),false,(497183/1000000)⟩, ⟨areaIndex (2,3,7),true,(69521/250000)⟩,
   ⟨areaIndex (1,4,7),false,(263161/1000000)⟩, ⟨areaIndex (3,5,8),true,(160797/1000000)⟩, ⟨areaIndex (2,3,4),false,(818617/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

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
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  exact false_of_endpoints (l := 722) (u := 0)
    (index := areaIndex (1,7,8)) (low := (93/1000))
    (high := (2839/31250)) hb58
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmmmpStage0
