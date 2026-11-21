module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RpmStage0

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
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,5),false,(519185642973/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123588359/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 1 2 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 4 0 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 5 0 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 1 3 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 3 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 1 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,3,5)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 7 0 1 3 4

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 8 0 1 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,1,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,3,4,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .fan (1,3,5) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,3,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 3 7 0 1 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 3 2 4 5 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,3,5) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 7 1 3 4 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 7 1 2 3 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .fan (0,1,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,3,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,1,7,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,1,3,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,2,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,3,4,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,7,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,2,3) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 8 2 3 5 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 2 8 0 3 4 5

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 7 8 1 3 4 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,1,3,4)

def clause81 : Clause := [(relation81.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 36, 26],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 27, 14],⟨areaIndex (1,4,8),false,(708341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 19, 16],⟨areaIndex (2,3,7),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 23, 16],⟨areaIndex (2,4,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 38, 44, 40, 3],⟨areaIndex (0,3,7),true,(105389/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 30, 46, 34, 9],⟨areaIndex (0,1,4),true,(139237/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 25, 45, 36, 12],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[49, 22, 44, 36, 11],⟨areaIndex (0,3,4),true,(26073/200000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 35, 3, 37, 17],⟨areaIndex (3,4,7),true,(124377/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 36, 4, 37, 18],⟨areaIndex (3,5,7),true,(112537/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 25, 47, 33, 12],⟨areaIndex (0,3,4),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 23, 6, 31, 8],⟨areaIndex (0,3,8),true,(27189/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(27189/250000)⟩, ⟨areaIndex (0,3,4),true,(133709/1000000)⟩, ⟨areaIndex (3,5,7),true,(112537/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(124377/1000000)⟩, ⟨areaIndex (0,3,4),true,(26073/200000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (0,1,4),true,(139237/1000000)⟩, ⟨areaIndex (0,3,7),true,(105389/1000000)⟩, ⟨areaIndex (2,4,8),false,(170893/250000)⟩,
   ⟨areaIndex (2,3,7),false,(170893/250000)⟩, ⟨areaIndex (1,4,8),false,(708341/1000000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 24, 32, 3, 9],⟨areaIndex (3,4,8),true,(5567/50000)⟩⟩, .regular ⟨.polynomial 13,[35, 25, 33, 3, 10],⟨areaIndex (3,5,8),true,(109729/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 9, 31, 56, 45, 3, 21],⟨areaIndex (1,4,7),true,(12061/125000)⟩⟩, .regular ⟨.polynomial 15,[27, 9, 49, 44, 3, 0, 13],⟨areaIndex (0,3,7),true,(31053/250000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 41, 39, 57, 5, 48, 20],⟨areaIndex (0,2,4),true,(30359/200000)⟩⟩, .regular ⟨.polynomial 17,[59, 34, 44, 0, 1, 50, 20],⟨areaIndex (0,1,7),true,(13621/100000)⟩⟩,
   .regular ⟨.polynomial 18,[30, 1, 52, 41, 6, 35, 14],⟨areaIndex (0,3,7),true,(64933/500000)⟩⟩, .regular ⟨.polynomial 19,[48, 53, 8, 43, 13, 31, 28],⟨areaIndex (4,7,8),true,(102133/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 28, 24],⟨areaIndex (0,3,5),false,(2548/3125)⟩⟩, .regular ⟨.polynomial 21,[30, 9, 47],⟨areaIndex (0,1,8),false,(678723/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 23,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (0,1,8),false,(678723/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(2548/3125)⟩, ⟨areaIndex (4,7,8),true,(102133/1000000)⟩, ⟨areaIndex (0,3,7),true,(64933/500000)⟩,
   ⟨areaIndex (0,1,7),true,(13621/100000)⟩, ⟨areaIndex (0,2,4),true,(30359/200000)⟩, ⟨areaIndex (0,3,7),true,(31053/250000)⟩,
   ⟨areaIndex (1,4,7),true,(12061/125000)⟩, ⟨areaIndex (3,5,8),true,(109729/1000000)⟩, ⟨areaIndex (3,4,8),true,(5567/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[3, 49, 59, 7, 14, 54, 12],⟨areaIndex (3,4,7),true,(97121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[4, 50, 60, 8, 63, 54, 12],⟨areaIndex (3,5,7),true,(178707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[30, 1, 44, 48, 70, 69, 21],⟨areaIndex (0,1,7),true,(172111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[31, 2, 45, 49, 21, 33],⟨areaIndex (1,3,7),false,(1798/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[32, 3, 46, 50, 32],⟨areaIndex (2,3,7),false,(58233/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 42, 46, 50, 69, 11],⟨areaIndex (0,3,8),true,(65787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[1, 43, 47, 51, 54, 5],⟨areaIndex (3,4,8),true,(28371/200000)⟩⟩,
   .regular ⟨.polynomial 25,[44, 12],⟨areaIndex (1,3,4),true,(701983/1000000)⟩⟩, .regular ⟨.polynomial 26,[45, 13],⟨areaIndex (2,3,4),true,(701983/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[43, 6, 61],⟨areaIndex (0,3,7),false,(53671/125000)⟩⟩, .regular ⟨.polynomial 0,[44, 4, 61],⟨areaIndex (0,1,8),false,(131181/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(131181/200000)⟩, ⟨areaIndex (0,3,7),false,(53671/125000)⟩, ⟨areaIndex (2,3,4),true,(701983/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(701983/1000000)⟩, ⟨areaIndex (3,4,8),true,(28371/200000)⟩, ⟨areaIndex (0,3,8),true,(65787/500000)⟩,
   ⟨areaIndex (2,3,7),false,(58233/100000)⟩, ⟨areaIndex (1,3,7),false,(1798/3125)⟩, ⟨areaIndex (0,1,7),true,(172111/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(178707/1000000)⟩, ⟨areaIndex (3,4,7),true,(97121/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[39, 56, 4],⟨areaIndex (2,4,8),false,(634717/1000000)⟩⟩, .regular ⟨.polynomial 4,[79, 71, 9, 6, 1],⟨areaIndex (0,3,7),true,(66463/500000)⟩⟩,
   .regular ⟨.polynomial 5,[80, 63, 79, 5, 42],⟨areaIndex (0,1,4),true,(139987/1000000)⟩⟩, .regular ⟨.polynomial 28,[78, 57, 77, 5, 15],⟨areaIndex (0,2,4),true,(19103/125000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 58, 17, 6, 16],⟨areaIndex (1,2,4),true,(93909/1000000)⟩⟩, .regular ⟨.polynomial 30,[83, 53, 3, 67, 12],⟨areaIndex (0,3,8),true,(66831/500000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 54, 68, 16, 13],⟨areaIndex (3,4,8),true,(144863/1000000)⟩⟩, .regular ⟨.polynomial 32,[71, 55, 69, 16, 14],⟨areaIndex (3,5,8),true,(70531/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 59, 79, 10, 19],⟨areaIndex (0,3,4),true,(129897/500000)⟩⟩, .regular ⟨.polynomial 34,[83, 60, 80, 67, 20],⟨areaIndex (0,3,5),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 34,[25, 21, 84, 61, 68],⟨areaIndex (0,4,5),false,(43381/125000)⟩⟩, .regular ⟨.polynomial 35,[19, 59, 81, 74, 12],⟨areaIndex (1,7,8),true,(97709/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(97709/1000000)⟩, ⟨areaIndex (0,4,5),false,(43381/125000)⟩, ⟨areaIndex (0,3,5),true,(119593/500000)⟩,
   ⟨areaIndex (0,3,4),true,(129897/500000)⟩, ⟨areaIndex (3,5,8),true,(70531/500000)⟩, ⟨areaIndex (3,4,8),true,(144863/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(66831/500000)⟩, ⟨areaIndex (1,2,4),true,(93909/1000000)⟩, ⟨areaIndex (0,2,4),true,(19103/125000)⟩,
   ⟨areaIndex (0,1,4),true,(139987/1000000)⟩, ⟨areaIndex (0,3,7),true,(66463/500000)⟩, ⟨areaIndex (2,4,8),false,(634717/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[7, 10, 65, 90, 79, 3, 55],⟨areaIndex (1,4,7),true,(28127/250000)⟩⟩, .regular ⟨.polynomial 16,[88, 74, 15, 90, 4, 26, 53],⟨areaIndex (0,2,4),true,(167657/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 0, 84, 16, 8, 67, 13],⟨areaIndex (0,3,7),true,(29401/200000)⟩⟩, .regular ⟨.polynomial 36,[93, 68, 6, 82, 12, 72, 56],⟨areaIndex (0,2,7),true,(35713/250000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 86, 7, 4, 13, 64, 61],⟨areaIndex (4,7,8),true,(58881/500000)⟩⟩, .regular ⟨.polynomial 37,[81, 87, 7, 5, 94, 65, 62],⟨areaIndex (5,7,8),true,(109669/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[63, 12, 80],⟨areaIndex (0,1,8),false,(653817/1000000)⟩⟩, .regular ⟨.polynomial 38,[81, 7, 67],⟨areaIndex (1,3,7),true,(283709/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9],⟨areaIndex (0,1,5),false,(43381/125000)⟩⟩, .regular ⟨.polynomial 24,[23],⟨areaIndex (2,4,5),false,(298017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[3, 10, 92, 30, 13, 25, 15],⟨areaIndex (3,4,7),true,(60321/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[4, 11, 93, 31, 13, 87, 15],⟨areaIndex (3,5,7),true,(29297/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(29297/125000)⟩, ⟨areaIndex (3,4,7),true,(60321/250000)⟩, ⟨areaIndex (2,4,5),false,(298017/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(43381/125000)⟩, ⟨areaIndex (1,3,7),true,(283709/1000000)⟩, ⟨areaIndex (0,1,8),false,(653817/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(109669/1000000)⟩, ⟨areaIndex (4,7,8),true,(58881/500000)⟩, ⟨areaIndex (0,2,7),true,(35713/250000)⟩,
   ⟨areaIndex (0,3,7),true,(29401/200000)⟩, ⟨areaIndex (0,2,4),true,(167657/1000000)⟩, ⟨areaIndex (1,4,7),true,(28127/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[65, 1, 11, 4, 69, 15],⟨areaIndex (0,3,7),false,(40799/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[66, 2, 12, 5, 66],⟨areaIndex (1,3,7),false,(540549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,4, false⟩,[67, 3, 13, 6, 21, 65],⟨areaIndex (2,4,7),false,(333783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[1, 75, 15, 89, 22, 66, 0],⟨areaIndex (2,4,8),false,(611627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[67, 5, 81, 85, 107, 106, 25],⟨areaIndex (0,1,7),true,(2693/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[68, 6, 82, 86, 58, 70],⟨areaIndex (1,3,7),false,(65159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[69, 7, 83, 87, 69],⟨areaIndex (2,3,7),false,(66911/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[0, 79, 83, 87, 33, 8],⟨areaIndex (3,4,8),true,(163881/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[80, 15],⟨areaIndex (1,3,4),true,(179403/250000)⟩⟩, .regular ⟨.polynomial 40,[81, 15],⟨areaIndex (1,3,5),true,(709519/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[82, 17],⟨areaIndex (2,3,4),true,(179403/250000)⟩⟩, .regular ⟨.polynomial 41,[83, 17],⟨areaIndex (2,3,5),true,(709519/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(709519/1000000)⟩, ⟨areaIndex (2,3,4),true,(179403/250000)⟩, ⟨areaIndex (1,3,5),true,(709519/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(179403/250000)⟩, ⟨areaIndex (3,4,8),true,(163881/1000000)⟩, ⟨areaIndex (2,3,7),false,(66911/125000)⟩,
   ⟨areaIndex (1,3,7),false,(65159/125000)⟩, ⟨areaIndex (0,1,7),true,(2693/15625)⟩, ⟨areaIndex (2,4,8),false,(611627/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(333783/1000000)⟩, ⟨areaIndex (1,3,7),false,(540549/1000000)⟩, ⟨areaIndex (0,3,7),false,(40799/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[115, 26, 113, 111, 81],⟨areaIndex (0,2,5),true,(98567/1000000)⟩⟩, .regular ⟨.polynomial 5,[115, 98, 114, 4, 77],⟨areaIndex (0,1,4),true,(28291/200000)⟩⟩,
   .regular ⟨.polynomial 29,[67, 92, 51, 3, 50],⟨areaIndex (1,2,4),true,(47863/500000)⟩⟩, .regular ⟨.polynomial 30,[117, 87, 24, 101, 9],⟨areaIndex (0,3,8),true,(150043/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[69, 8, 102, 5, 81],⟨areaIndex (2,3,8),true,(93947/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 89, 103, 18, 11],⟨areaIndex (3,4,8),true,(42769/250000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 90, 104, 18, 12],⟨areaIndex (3,5,8),true,(421/2500)⟩⟩, .regular ⟨.polynomial 33,[29, 94, 114, 8, 21],⟨areaIndex (0,3,4),true,(276259/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 95, 115, 8, 22],⟨areaIndex (0,3,5),true,(252173/1000000)⟩⟩, .regular ⟨.polynomial 34,[60, 23, 8, 96, 9],⟨areaIndex (0,4,5),false,(164777/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 94, 116, 26, 21],⟨areaIndex (1,7,8),true,(103957/1000000)⟩⟩, .regular ⟨.polynomial 44,[31, 95, 117, 104, 22],⟨areaIndex (2,7,8),true,(96159/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(96159/1000000)⟩, ⟨areaIndex (1,7,8),true,(103957/1000000)⟩, ⟨areaIndex (0,4,5),false,(164777/500000)⟩,
   ⟨areaIndex (0,3,5),true,(252173/1000000)⟩, ⟨areaIndex (0,3,4),true,(276259/1000000)⟩, ⟨areaIndex (3,5,8),true,(421/2500)⟩,
   ⟨areaIndex (3,4,8),true,(42769/250000)⟩, ⟨areaIndex (2,3,8),true,(93947/1000000)⟩, ⟨areaIndex (0,3,8),true,(150043/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(47863/500000)⟩, ⟨areaIndex (0,1,4),true,(28291/200000)⟩, ⟨areaIndex (0,2,5),true,(98567/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[9, 33, 101, 126, 115, 4, 91],⟨areaIndex (1,4,7),true,(57989/500000)⟩⟩, .regular ⟨.polynomial 16,[124, 110, 14, 126, 5, 62, 89],⟨areaIndex (0,2,4),true,(170879/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[98, 0, 120, 15, 10, 103, 22],⟨areaIndex (0,3,7),true,(19739/125000)⟩⟩, .regular ⟨.polynomial 36,[129, 104, 7, 118, 13, 108, 92],⟨areaIndex (0,2,7),true,(145023/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 122, 8, 5, 14, 100, 97],⟨areaIndex (4,7,8),true,(30839/250000)⟩⟩, .regular ⟨.polynomial 37,[19, 123, 8, 6, 130, 101, 98],⟨areaIndex (5,7,8),true,(114539/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[132, 33, 94],⟨areaIndex (0,3,5),false,(321611/500000)⟩⟩, .regular ⟨.polynomial 21,[100, 15, 117],⟨areaIndex (0,1,8),false,(159359/250000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 126, 9],⟨areaIndex (0,1,8),true,(369309/1000000)⟩⟩, .regular ⟨.polynomial 46,[98, 119, 15],⟨areaIndex (1,4,8),false,(126053/200000)⟩⟩,
   .regular ⟨.polynomial 38,[120, 11, 106],⟨areaIndex (1,3,7),true,(289957/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 12, 6],⟨areaIndex (1,4,8),true,(343291/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(343291/1000000)⟩, ⟨areaIndex (1,3,7),true,(289957/1000000)⟩, ⟨areaIndex (1,4,8),false,(126053/200000)⟩,
   ⟨areaIndex (0,1,8),true,(369309/1000000)⟩, ⟨areaIndex (0,1,8),false,(159359/250000)⟩, ⟨areaIndex (0,3,5),false,(321611/500000)⟩,
   ⟨areaIndex (5,7,8),true,(114539/1000000)⟩, ⟨areaIndex (4,7,8),true,(30839/250000)⟩, ⟨areaIndex (0,2,7),true,(145023/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(19739/125000)⟩, ⟨areaIndex (0,2,4),true,(170879/1000000)⟩, ⟨areaIndex (1,4,7),true,(57989/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 48,[19, 12, 108],⟨areaIndex (2,3,7),true,(141553/500000)⟩⟩, .support 49 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [4, 3] ⟨areaIndex (0,1,4),true,(141779/1000000)⟩,
   .regular ⟨.polynomial 39,[16],⟨areaIndex (0,1,5),false,(164777/500000)⟩⟩, .regular ⟨.polynomial 24,[28],⟨areaIndex (2,4,5),false,(70597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[8, 17, 134, 35, 20, 31, 22],⟨areaIndex (3,4,7),true,(267967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[9, 18, 135, 36, 20, 31, 22],⟨areaIndex (3,5,7),true,(261009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[107, 1, 17, 7, 111, 22],⟨areaIndex (0,3,7),false,(391269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[108, 2, 18, 8, 108],⟨areaIndex (1,3,7),false,(127599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,4, false⟩,[109, 3, 19, 9, 29, 107],⟨areaIndex (2,4,7),false,(149209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[110, 27, 9, 131, 98, 34],⟨areaIndex (2,3,8),true,(18959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[2, 118, 23, 132, 31, 109, 1],⟨areaIndex (2,4,8),false,(589613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[110, 6, 124, 10, 150, 149, 9],⟨areaIndex (0,1,7),true,(173157/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(173157/1000000)⟩, ⟨areaIndex (2,4,8),false,(589613/1000000)⟩, ⟨areaIndex (2,3,8),true,(18959/200000)⟩,
   ⟨areaIndex (2,4,7),false,(149209/500000)⟩, ⟨areaIndex (1,3,7),false,(127599/250000)⟩, ⟨areaIndex (0,3,7),false,(391269/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(261009/1000000)⟩, ⟨areaIndex (3,4,7),true,(267967/1000000)⟩, ⟨areaIndex (2,4,5),false,(70597/250000)⟩,
   ⟨areaIndex (0,1,5),false,(164777/500000)⟩, ⟨areaIndex (0,1,4),true,(141779/1000000)⟩, ⟨areaIndex (2,3,7),true,(141553/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[111, 7, 125, 11, 101, 113],⟨areaIndex (1,3,7),false,(490593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[112, 8, 126, 12, 86, 39, 134],⟨areaIndex (1,5,7),true,(170129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[113, 9, 127, 13, 113],⟨areaIndex (2,3,7),false,(101721/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[114, 10, 128, 14, 87, 126],⟨areaIndex (3,5,7),false,(121107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[1, 124, 28, 6, 41, 11],⟨areaIndex (3,4,8),true,(181161/1000000)⟩⟩, .regular ⟨.polynomial 25,[125, 24],⟨areaIndex (1,3,4),true,(361603/500000)⟩⟩,
   .regular ⟨.polynomial 26,[126, 25],⟨areaIndex (2,3,4),true,(361603/500000)⟩⟩, .regular ⟨.polynomial 41,[127, 25],⟨areaIndex (2,3,5),true,(714389/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 6, 14],⟨areaIndex (1,3,5),true,(144219/200000)⟩⟩, .regular ⟨.polynomial 51,[11, 33, 129],⟨areaIndex (2,3,7),true,(141977/500000)⟩⟩,
   .regular ⟨.polynomial 42,[161, 37, 159, 157, 127],⟨areaIndex (0,2,5),true,(49969/500000)⟩⟩, .regular ⟨.polynomial 5,[161, 144, 160, 5, 123],⟨areaIndex (0,1,4),true,(7099/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(7099/50000)⟩, ⟨areaIndex (0,2,5),true,(49969/500000)⟩, ⟨areaIndex (2,3,7),true,(141977/500000)⟩,
   ⟨areaIndex (1,3,5),true,(144219/200000)⟩, ⟨areaIndex (2,3,5),true,(714389/1000000)⟩, ⟨areaIndex (2,3,4),true,(361603/500000)⟩,
   ⟨areaIndex (1,3,4),true,(361603/500000)⟩, ⟨areaIndex (3,4,8),true,(181161/1000000)⟩, ⟨areaIndex (3,5,7),false,(121107/250000)⟩,
   ⟨areaIndex (2,3,7),false,(101721/200000)⟩, ⟨areaIndex (1,5,7),true,(170129/1000000)⟩, ⟨areaIndex (1,3,7),false,(490593/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[113, 138, 97, 5, 96],⟨areaIndex (1,2,4),true,(12047/125000)⟩⟩, .regular ⟨.polynomial 30,[163, 133, 34, 147, 12],⟨areaIndex (0,3,8),true,(161493/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[115, 9, 148, 7, 127],⟨areaIndex (2,3,8),true,(48283/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 135, 149, 22, 14],⟨areaIndex (3,4,8),true,(187893/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 136, 150, 22, 15],⟨areaIndex (3,5,8),true,(93087/500000)⟩⟩, .regular ⟨.polynomial 33,[39, 140, 160, 10, 25],⟨areaIndex (0,3,4),true,(73613/250000)⟩⟩,
   .regular ⟨.polynomial 52,[167, 141, 161, 9, 35],⟨areaIndex (1,4,5),true,(23541/200000)⟩⟩, .regular ⟨.polynomial 34,[8, 142, 162, 11, 27],⟨areaIndex (0,3,5),true,(53637/200000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 143, 163, 12, 37],⟨areaIndex (2,4,5),true,(117739/1000000)⟩⟩, .regular ⟨.polynomial 34,[38, 29, 10, 144, 13],⟨areaIndex (0,4,5),false,(241247/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 142, 164, 35, 27],⟨areaIndex (1,7,8),true,(27519/250000)⟩⟩, .regular ⟨.polynomial 44,[43, 143, 165, 13, 28],⟨areaIndex (2,7,8),true,(50981/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(50981/500000)⟩, ⟨areaIndex (1,7,8),true,(27519/250000)⟩, ⟨areaIndex (0,4,5),false,(241247/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(117739/1000000)⟩, ⟨areaIndex (0,3,5),true,(53637/200000)⟩, ⟨areaIndex (1,4,5),true,(23541/200000)⟩,
   ⟨areaIndex (0,3,4),true,(73613/250000)⟩, ⟨areaIndex (3,5,8),true,(93087/500000)⟩, ⟨areaIndex (3,4,8),true,(187893/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(48283/500000)⟩, ⟨areaIndex (0,3,8),true,(161493/1000000)⟩, ⟨areaIndex (1,2,4),true,(12047/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[11, 45, 149, 174, 163, 6, 139],⟨areaIndex (1,4,7),true,(59567/500000)⟩⟩, .regular ⟨.polynomial 16,[172, 6, 18, 174, 7, 110, 137],⟨areaIndex (0,2,4),true,(36357/200000)⟩⟩,
   .regular ⟨.polynomial 18,[146, 0, 168, 19, 12, 151, 27],⟨areaIndex (0,3,7),true,(168217/1000000)⟩⟩, .regular ⟨.polynomial 36,[177, 152, 9, 166, 15, 17, 140],⟨areaIndex (0,2,7),true,(29573/200000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 1, 171, 41, 177, 35, 24],⟨areaIndex (0,1,4),true,(73991/500000)⟩⟩, .regular ⟨.polynomial 19,[23, 171, 11, 6, 0, 149, 146],⟨areaIndex (4,7,8),true,(12883/100000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 172, 10, 7, 179, 150, 147],⟨areaIndex (5,7,8),true,(29879/250000)⟩⟩, .regular ⟨.polynomial 20,[181, 40, 143],⟨areaIndex (0,3,5),false,(9777/15625)⟩⟩,
   .regular ⟨.polynomial 21,[149, 18, 166],⟨areaIndex (0,1,8),false,(312993/500000)⟩⟩, .regular ⟨.polynomial 45,[33, 175, 10],⟨areaIndex (0,1,8),true,(376233/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[147, 168, 18],⟨areaIndex (1,4,8),false,(76681/125000)⟩⟩, .regular ⟨.polynomial 38,[169, 12, 155],⟨areaIndex (1,3,7),true,(74019/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(74019/250000)⟩, ⟨areaIndex (1,4,8),false,(76681/125000)⟩, ⟨areaIndex (0,1,8),true,(376233/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(312993/500000)⟩, ⟨areaIndex (0,3,5),false,(9777/15625)⟩, ⟨areaIndex (5,7,8),true,(29879/250000)⟩,
   ⟨areaIndex (4,7,8),true,(12883/100000)⟩, ⟨areaIndex (0,1,4),true,(73991/500000)⟩, ⟨areaIndex (0,2,7),true,(29573/200000)⟩,
   ⟨areaIndex (0,3,7),true,(168217/1000000)⟩, ⟨areaIndex (0,2,4),true,(36357/200000)⟩, ⟨areaIndex (1,4,7),true,(59567/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[11, 13, 6],⟨areaIndex (1,4,8),true,(8951/25000)⟩⟩, .regular ⟨.polynomial 48,[22, 13, 157],⟨areaIndex (2,3,7),true,(36441/125000)⟩⟩,
   .support 49 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [4, 3] ⟨areaIndex (0,1,4),true,(75311/500000)⟩, .regular ⟨.polynomial 39,[17],⟨areaIndex (0,1,5),false,(241247/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[33],⟨areaIndex (2,4,5),false,(138397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[158, 175, 27, 7, 184, 22, 164],⟨areaIndex (4,5,8),true,(97531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[9, 19, 184, 42, 24, 36, 26],⟨areaIndex (3,4,7),true,(286159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[10, 20, 185, 43, 23, 34, 26],⟨areaIndex (3,5,7),true,(140033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[11, 21, 186, 44, 187, 25, 2],⟨areaIndex (4,5,7),true,(97923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[158, 2, 20, 9, 162, 27],⟨areaIndex (0,3,7),false,(14969/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[159, 3, 21, 10, 159],⟨areaIndex (1,3,7),false,(61131/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,4, false⟩,[160, 4, 22, 11, 34, 158],⟨areaIndex (2,4,7),false,(2181/8000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(2181/8000)⟩, ⟨areaIndex (1,3,7),false,(61131/125000)⟩, ⟨areaIndex (0,3,7),false,(14969/40000)⟩,
   ⟨areaIndex (4,5,7),true,(97923/1000000)⟩, ⟨areaIndex (3,5,7),true,(140033/500000)⟩, ⟨areaIndex (3,4,7),true,(286159/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(97531/1000000)⟩, ⟨areaIndex (2,4,5),false,(138397/500000)⟩, ⟨areaIndex (0,1,5),false,(241247/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(75311/500000)⟩, ⟨areaIndex (2,3,7),true,(36441/125000)⟩, ⟨areaIndex (1,4,8),true,(8951/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[161, 32, 11, 182, 149, 41],⟨areaIndex (2,3,8),true,(1217/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[2, 169, 26, 183, 36, 160, 1],⟨areaIndex (2,4,8),false,(143091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[161, 7, 175, 12, 201, 200, 11],⟨areaIndex (0,1,7),true,(88297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[162, 8, 176, 13, 152, 164],⟨areaIndex (1,3,7),false,(469677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[163, 9, 177, 14, 137, 43, 33],⟨areaIndex (1,5,7),true,(10963/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[164, 10, 178, 15, 164],⟨areaIndex (2,3,7),false,(490413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[165, 11, 179, 16, 138, 177],⟨areaIndex (3,5,7),false,(474743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[1, 175, 31, 6, 48, 12],⟨areaIndex (3,4,8),true,(48489/250000)⟩⟩,
   .regular ⟨.polynomial 25,[176, 26],⟨areaIndex (1,3,4),true,(18217/25000)⟩⟩, .regular ⟨.polynomial 26,[177, 27],⟨areaIndex (2,3,4),true,(18217/25000)⟩⟩,
   .regular ⟨.polynomial 41,[178, 27],⟨areaIndex (2,3,5),true,(359683/500000)⟩⟩, .regular ⟨.polynomial 50,[23, 6, 15],⟨areaIndex (1,3,5),true,(15031/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(15031/20000)⟩, ⟨areaIndex (2,3,5),true,(359683/500000)⟩, ⟨areaIndex (2,3,4),true,(18217/25000)⟩,
   ⟨areaIndex (1,3,4),true,(18217/25000)⟩, ⟨areaIndex (3,4,8),true,(48489/250000)⟩, ⟨areaIndex (3,5,7),false,(474743/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(490413/1000000)⟩, ⟨areaIndex (1,5,7),true,(10963/62500)⟩, ⟨areaIndex (1,3,7),false,(469677/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(88297/500000)⟩, ⟨areaIndex (2,4,8),false,(143091/250000)⟩, ⟨areaIndex (2,3,8),true,(1217/12500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[11, 36, 180],⟨areaIndex (2,3,7),true,(146161/500000)⟩⟩, .regular ⟨.polynomial 42,[212, 41, 210, 208, 178],⟨areaIndex (0,2,5),true,(10163/100000)⟩⟩,
   .regular ⟨.polynomial 5,[212, 43, 211, 5, 174],⟨areaIndex (0,1,4),true,(150937/1000000)⟩⟩, .regular ⟨.polynomial 29,[164, 42, 148, 5, 147],⟨areaIndex (1,2,4),true,(98417/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[214, 184, 37, 198, 12],⟨areaIndex (0,3,8),true,(85363/500000)⟩⟩, .regular ⟨.polynomial 43,[166, 9, 199, 7, 178],⟨areaIndex (2,3,8),true,(24661/250000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 186, 200, 23, 14],⟨areaIndex (3,4,8),true,(100473/500000)⟩⟩, .regular ⟨.polynomial 32,[7, 187, 201, 23, 15],⟨areaIndex (3,5,8),true,(51067/250000)⟩⟩,
   .regular ⟨.polynomial 33,[42, 191, 211, 10, 27],⟨areaIndex (0,3,4),true,(305907/1000000)⟩⟩, .regular ⟨.polynomial 52,[218, 192, 212, 9, 37],⟨areaIndex (1,4,5),true,(62761/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 193, 213, 11, 29],⟨areaIndex (0,3,5),true,(137923/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 194, 214, 12, 39],⟨areaIndex (2,4,5),true,(61011/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(61011/500000)⟩, ⟨areaIndex (0,3,5),true,(137923/500000)⟩, ⟨areaIndex (1,4,5),true,(62761/500000)⟩,
   ⟨areaIndex (0,3,4),true,(305907/1000000)⟩, ⟨areaIndex (3,5,8),true,(51067/250000)⟩, ⟨areaIndex (3,4,8),true,(100473/500000)⟩,
   ⟨areaIndex (2,3,8),true,(24661/250000)⟩, ⟨areaIndex (0,3,8),true,(85363/500000)⟩, ⟨areaIndex (1,2,4),true,(98417/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(150937/1000000)⟩, ⟨areaIndex (0,2,5),true,(10163/100000)⟩, ⟨areaIndex (2,3,7),true,(146161/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[40, 31, 10, 195, 13],⟨areaIndex (0,4,5),false,(113813/500000)⟩⟩, .regular ⟨.polynomial 35,[22, 193, 215, 37, 27],⟨areaIndex (1,7,8),true,(14683/125000)⟩⟩,
   .regular ⟨.polynomial 44,[46, 194, 216, 13, 28],⟨areaIndex (2,7,8),true,(6837/62500)⟩⟩, .regular ⟨.polynomial 14,[11, 48, 200, 225, 214, 6, 190],⟨areaIndex (1,4,7),true,(24361/200000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 40, 31, 177, 201, 16, 189],⟨areaIndex (2,5,7),true,(65047/500000)⟩⟩, .regular ⟨.polynomial 16,[224, 7, 19, 226, 8, 162, 189],⟨areaIndex (0,2,4),true,(94499/500000)⟩⟩,
   .regular ⟨.polynomial 18,[198, 0, 220, 20, 13, 203, 28],⟨areaIndex (0,3,7),true,(11053/62500)⟩⟩, .regular ⟨.polynomial 36,[229, 204, 10, 218, 16, 18, 192],⟨areaIndex (0,2,7),true,(4791/31250)⟩⟩,
   .regular ⟨.polynomial 53,[10, 1, 223, 44, 229, 37, 25],⟨areaIndex (0,1,4),true,(32163/200000)⟩⟩, .regular ⟨.polynomial 19,[24, 223, 12, 7, 0, 201, 198],⟨areaIndex (4,7,8),true,(134763/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[232, 42, 194],⟨areaIndex (0,3,5),false,(537421/1000000)⟩⟩, .regular ⟨.polynomial 21,[200, 18, 217],⟨areaIndex (0,1,8),false,(616753/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(616753/1000000)⟩, ⟨areaIndex (0,3,5),false,(537421/1000000)⟩, ⟨areaIndex (4,7,8),true,(134763/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(32163/200000)⟩, ⟨areaIndex (0,2,7),true,(4791/31250)⟩, ⟨areaIndex (0,3,7),true,(11053/62500)⟩,
   ⟨areaIndex (0,2,4),true,(94499/500000)⟩, ⟨areaIndex (2,5,7),true,(65047/500000)⟩, ⟨areaIndex (1,4,7),true,(24361/200000)⟩,
   ⟨areaIndex (2,7,8),true,(6837/62500)⟩, ⟨areaIndex (1,7,8),true,(14683/125000)⟩, ⟨areaIndex (0,4,5),false,(113813/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[33, 226, 10],⟨areaIndex (0,1,8),true,(193529/500000)⟩⟩, .regular ⟨.polynomial 38,[219, 11, 205],⟨areaIndex (1,3,7),true,(37933/125000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 12, 4],⟨areaIndex (1,4,8),true,(23377/62500)⟩⟩, .regular ⟨.polynomial 48,[21, 12, 207],⟨areaIndex (2,3,7),true,(75259/250000)⟩⟩,
   .regular ⟨.polynomial 39,[15],⟨areaIndex (0,1,5),false,(113813/500000)⟩⟩, .regular ⟨.polynomial 24,[31],⟨areaIndex (2,4,5),false,(6783/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[207, 224, 25, 5, 233, 20, 213],⟨areaIndex (4,5,8),true,(49653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[7, 17, 233, 40, 22, 34, 24],⟨areaIndex (3,4,7),true,(300513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[8, 18, 234, 41, 21, 32, 24],⟨areaIndex (3,5,7),true,(37553/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[9, 19, 235, 42, 236, 23, 2],⟨areaIndex (4,5,7),true,(99709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[207, 2, 18, 8, 211, 25],⟨areaIndex (0,3,7),false,(179001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,4, false⟩,[208, 3, 19, 9, 31, 206],⟨areaIndex (2,4,7),false,(249253/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(249253/1000000)⟩, ⟨areaIndex (0,3,7),false,(179001/500000)⟩, ⟨areaIndex (4,5,7),true,(99709/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(37553/125000)⟩, ⟨areaIndex (3,4,7),true,(300513/1000000)⟩, ⟨areaIndex (4,5,8),true,(49653/500000)⟩,
   ⟨areaIndex (2,4,5),false,(6783/25000)⟩, ⟨areaIndex (0,1,5),false,(113813/500000)⟩, ⟨areaIndex (2,3,7),true,(75259/250000)⟩,
   ⟨areaIndex (1,4,8),true,(23377/62500)⟩, ⟨areaIndex (1,3,7),true,(37933/125000)⟩, ⟨areaIndex (0,1,8),true,(193529/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[209, 29, 9, 230, 197, 38],⟨areaIndex (2,3,8),true,(99469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,2,4, false⟩,[45, 217, 23, 231, 33, 208, 1],⟨areaIndex (2,4,8),false,(277537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[209, 6, 223, 10, 249, 248, 17],⟨areaIndex (0,1,7),true,(180753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[210, 7, 224, 11, 200, 212],⟨areaIndex (1,3,7),false,(453173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[211, 8, 225, 12, 185, 40, 30],⟨areaIndex (1,5,7),true,(36301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[212, 9, 226, 13, 212],⟨areaIndex (2,3,7),false,(476059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[213, 10, 227, 14, 186, 225],⟨areaIndex (3,5,7),false,(463809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[1, 223, 28, 6, 45, 11],⟨areaIndex (3,4,8),true,(10257/50000)⟩⟩,
   .regular ⟨.polynomial 25,[224, 22],⟨areaIndex (1,3,4),true,(734613/1000000)⟩⟩, .regular ⟨.polynomial 26,[225, 23],⟨areaIndex (2,3,4),true,(734613/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 5, 13],⟨areaIndex (1,3,5),true,(785393/1000000)⟩⟩, .regular ⟨.polynomial 55,[19, 30, 14],⟨areaIndex (2,3,5),true,(365777/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(365777/500000)⟩, ⟨areaIndex (1,3,5),true,(785393/1000000)⟩, ⟨areaIndex (2,3,4),true,(734613/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(734613/1000000)⟩, ⟨areaIndex (3,4,8),true,(10257/50000)⟩, ⟨areaIndex (3,5,7),false,(463809/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(476059/1000000)⟩, ⟨areaIndex (1,5,7),true,(36301/200000)⟩, ⟨areaIndex (1,3,7),false,(453173/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(180753/1000000)⟩, ⟨areaIndex (2,4,8),false,(277537/500000)⟩, ⟨areaIndex (2,3,8),true,(99469/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 51,[11, 33, 228],⟨areaIndex (2,3,7),true,(301861/1000000)⟩⟩, .regular ⟨.polynomial 42,[260, 38, 258, 256, 226],⟨areaIndex (0,2,5),true,(102439/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[260, 253, 259, 41, 27],⟨areaIndex (0,1,4),true,(21629/125000)⟩⟩, .regular ⟨.polynomial 30,[261, 231, 32, 245, 11],⟨areaIndex (0,3,8),true,(35743/200000)⟩⟩,
   .regular ⟨.polynomial 43,[213, 8, 246, 6, 225],⟨areaIndex (2,3,8),true,(5029/50000)⟩⟩, .regular ⟨.polynomial 31,[8, 233, 247, 21, 13],⟨areaIndex (3,4,8),true,(53107/250000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 234, 248, 21, 14],⟨areaIndex (3,5,8),true,(22283/100000)⟩⟩, .regular ⟨.polynomial 33,[37, 238, 258, 9, 25],⟨areaIndex (0,3,4),true,(39573/125000)⟩⟩,
   .regular ⟨.polynomial 52,[265, 239, 259, 9, 33],⟨areaIndex (1,4,5),true,(38001/250000)⟩⟩, .regular ⟨.polynomial 34,[7, 240, 260, 9, 27],⟨areaIndex (0,3,5),true,(142933/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 241, 261, 10, 35],⟨areaIndex (2,4,5),true,(144321/1000000)⟩⟩, .regular ⟨.polynomial 34,[36, 29, 9, 242, 11],⟨areaIndex (0,4,5),false,(186297/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(186297/1000000)⟩, ⟨areaIndex (2,4,5),true,(144321/1000000)⟩, ⟨areaIndex (0,3,5),true,(142933/500000)⟩,
   ⟨areaIndex (1,4,5),true,(38001/250000)⟩, ⟨areaIndex (0,3,4),true,(39573/125000)⟩, ⟨areaIndex (3,5,8),true,(22283/100000)⟩,
   ⟨areaIndex (3,4,8),true,(53107/250000)⟩, ⟨areaIndex (2,3,8),true,(5029/50000)⟩, ⟨areaIndex (0,3,8),true,(35743/200000)⟩,
   ⟨areaIndex (0,1,4),true,(21629/125000)⟩, ⟨areaIndex (0,2,5),true,(102439/1000000)⟩, ⟨areaIndex (2,3,7),true,(301861/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[21, 240, 262, 34, 25],⟨areaIndex (1,7,8),true,(125787/1000000)⟩⟩, .regular ⟨.polynomial 44,[41, 241, 263, 12, 26],⟨areaIndex (2,7,8),true,(59121/500000)⟩⟩,
   .regular ⟨.polynomial 16,[269, 5, 16, 271, 6, 207, 234],⟨areaIndex (0,2,4),true,(209253/1000000)⟩⟩, .regular ⟨.polynomial 18,[243, 0, 265, 17, 11, 248, 25],⟨areaIndex (0,3,7),true,(188083/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[274, 249, 8, 263, 13, 15, 237],⟨areaIndex (0,2,7),true,(16349/100000)⟩⟩, .regular ⟨.polynomial 57,[248, 264, 8, 16, 18, 250, 238],⟨areaIndex (2,5,7),true,(71323/500000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 2, 269, 40, 275, 34, 23],⟨areaIndex (0,1,4),true,(36549/200000)⟩⟩, .regular ⟨.polynomial 58,[228, 33, 20, 252, 212, 35, 211],⟨areaIndex (1,4,7),true,(63533/500000)⟩⟩,
   .regular ⟨.polynomial 19,[23, 270, 12, 7, 1, 248, 245],⟨areaIndex (4,7,8),true,(142123/1000000)⟩⟩, .regular ⟨.polynomial 20,[279, 40, 241],⟨areaIndex (0,3,5),false,(2619/5000)⟩⟩,
   .regular ⟨.polynomial 21,[247, 18, 264],⟨areaIndex (0,1,8),false,(152191/250000)⟩⟩, .regular ⟨.polynomial 38,[265, 10, 251],⟨areaIndex (1,3,7),true,(311787/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(311787/1000000)⟩, ⟨areaIndex (0,1,8),false,(152191/250000)⟩, ⟨areaIndex (0,3,5),false,(2619/5000)⟩,
   ⟨areaIndex (4,7,8),true,(142123/1000000)⟩, ⟨areaIndex (1,4,7),true,(63533/500000)⟩, ⟨areaIndex (0,1,4),true,(36549/200000)⟩,
   ⟨areaIndex (2,5,7),true,(71323/500000)⟩, ⟨areaIndex (0,2,7),true,(16349/100000)⟩, ⟨areaIndex (0,3,7),true,(188083/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(209253/1000000)⟩, ⟨areaIndex (2,7,8),true,(59121/500000)⟩, ⟨areaIndex (1,7,8),true,(125787/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[4, 11, 3],⟨areaIndex (1,4,8),true,(12343/31250)⟩⟩, .regular ⟨.polynomial 48,[20, 11, 253],⟨areaIndex (2,3,7),true,(155911/500000)⟩⟩,
   .support 59 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [253, 34] ⟨areaIndex (1,3,9),true,(155407/1000000)⟩, .regular ⟨.polynomial 39,[15],⟨areaIndex (0,1,5),false,(186297/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[30],⟨areaIndex (2,4,5),false,(265387/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(855679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[255, 6, 14, 39, 281, 21, 261],⟨areaIndex (4,5,7),true,(26401/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[8, 18, 281, 40, 23, 34, 25],⟨areaIndex (3,4,7),true,(156861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[9, 19, 282, 41, 22, 33, 25],⟨areaIndex (3,5,7),true,(80449/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[254, 1, 13, 9, 258, 25],⟨areaIndex (0,3,7),false,(16903/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[255, 28, 9, 276, 243, 36],⟨areaIndex (2,3,8),true,(317/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 3, 268, 9, 294, 293, 16],⟨areaIndex (0,1,7),true,(11939/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(11939/62500)⟩, ⟨areaIndex (2,3,8),true,(317/3125)⟩, ⟨areaIndex (0,3,7),false,(16903/50000)⟩,
   ⟨areaIndex (3,5,7),true,(80449/250000)⟩, ⟨areaIndex (3,4,7),true,(156861/500000)⟩, ⟨areaIndex (4,5,7),true,(26401/250000)⟩,
   ⟨areaIndex (2,3,4),false,(855679/1000000)⟩, ⟨areaIndex (2,4,5),false,(265387/1000000)⟩, ⟨areaIndex (0,1,5),false,(186297/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(155407/1000000)⟩, ⟨areaIndex (2,3,7),true,(155911/500000)⟩, ⟨areaIndex (1,4,8),true,(12343/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[6, 4, 269, 10, 245, 257],⟨areaIndex (1,3,7),false,(430577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 270, 11, 230, 38, 28],⟨areaIndex (1,5,7),true,(196321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 6, 271, 12, 230, 269],⟨areaIndex (3,5,7),false,(55501/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[231, 6, 21, 13, 231],⟨areaIndex (2,3,7),false,(221279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[232, 7, 22, 14, 10, 29],⟨areaIndex (2,4,7),false,(208297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,4, false⟩,[1, 269, 27, 6, 11, 0],⟨areaIndex (2,4,8),false,(527477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[2, 270, 28, 7, 44, 10],⟨areaIndex (3,4,8),true,(113141/500000)⟩⟩, .regular ⟨.polynomial 26,[271, 22],⟨areaIndex (2,3,4),true,(741973/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 294, 31],⟨areaIndex (0,1,8),true,(409811/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 25, 13],⟨areaIndex (1,3,4),true,(30103/40000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 8, 13],⟨areaIndex (1,3,5),true,(51869/62500)⟩⟩, .regular ⟨.polynomial 62,[10, 289, 275],⟨areaIndex (1,7,8),false,(244577/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(244577/1000000)⟩, ⟨areaIndex (1,3,5),true,(51869/62500)⟩, ⟨areaIndex (1,3,4),true,(30103/40000)⟩,
   ⟨areaIndex (0,1,8),true,(409811/1000000)⟩, ⟨areaIndex (2,3,4),true,(741973/1000000)⟩, ⟨areaIndex (3,4,8),true,(113141/500000)⟩,
   ⟨areaIndex (2,4,8),false,(527477/1000000)⟩, ⟨areaIndex (2,4,7),false,(208297/1000000)⟩, ⟨areaIndex (2,3,7),false,(221279/500000)⟩,
   ⟨areaIndex (3,5,7),false,(55501/125000)⟩, ⟨areaIndex (1,5,7),true,(196321/1000000)⟩, ⟨areaIndex (1,3,7),false,(430577/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 55,[22, 30, 15],⟨areaIndex (2,3,5),true,(97033/125000)⟩⟩, .regular ⟨.polynomial 51,[14, 35, 277],⟨areaIndex (2,3,7),true,(156341/500000)⟩⟩,
   .regular ⟨.polynomial 42,[309, 40, 307, 305, 275],⟨areaIndex (0,2,5),true,(103497/1000000)⟩⟩, .regular ⟨.polynomial 43,[260, 8, 293, 7, 272],⟨areaIndex (2,3,8),true,(103839/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 280, 294, 20, 15],⟨areaIndex (3,4,8),true,(57577/250000)⟩⟩, .regular ⟨.polynomial 32,[6, 281, 295, 20, 16],⟨areaIndex (3,5,8),true,(124377/500000)⟩⟩,
   .regular ⟨.polynomial 63,[296, 281, 27, 282, 17],⟨areaIndex (3,8,9),true,(93827/1000000)⟩⟩, .regular ⟨.polynomial 33,[40, 286, 306, 11, 26],⟨areaIndex (0,3,4),true,(333339/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[313, 287, 307, 9, 34],⟨areaIndex (1,4,5),true,(8193/50000)⟩⟩, .regular ⟨.polynomial 34,[6, 288, 308, 8, 28],⟨areaIndex (0,3,5),true,(38537/125000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 289, 309, 9, 36],⟨areaIndex (2,4,5),true,(781/5000)⟩⟩, .regular ⟨.polynomial 35,[23, 287, 309, 35, 25],⟨areaIndex (1,7,8),true,(69161/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(69161/500000)⟩, ⟨areaIndex (2,4,5),true,(781/5000)⟩, ⟨areaIndex (0,3,5),true,(38537/125000)⟩,
   ⟨areaIndex (1,4,5),true,(8193/50000)⟩, ⟨areaIndex (0,3,4),true,(333339/1000000)⟩, ⟨areaIndex (3,8,9),true,(93827/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(124377/500000)⟩, ⟨areaIndex (3,4,8),true,(57577/250000)⟩, ⟨areaIndex (2,3,8),true,(103839/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(103497/1000000)⟩, ⟨areaIndex (2,3,7),true,(156341/500000)⟩, ⟨areaIndex (2,3,5),true,(97033/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[43, 288, 310, 10, 26],⟨areaIndex (2,7,8),true,(65497/500000)⟩⟩, .regular ⟨.polynomial 64,[16, 289, 311, 303, 13],⟨areaIndex (0,3,8),true,(191193/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[317, 5, 18, 319, 6, 255, 282],⟨areaIndex (0,2,4),true,(220039/1000000)⟩⟩, .regular ⟨.polynomial 18,[291, 0, 313, 19, 1, 296, 21],⟨areaIndex (0,3,7),true,(101661/500000)⟩⟩,
   .regular ⟨.polynomial 36,[322, 297, 8, 311, 45, 14, 285],⟨areaIndex (0,2,7),true,(170721/1000000)⟩⟩, .regular ⟨.polynomial 57,[296, 312, 8, 15, 18, 298, 286],⟨areaIndex (2,5,7),true,(153259/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 2, 317, 42, 323, 34, 27],⟨areaIndex (0,1,4),true,(206051/1000000)⟩⟩, .regular ⟨.polynomial 58,[276, 36, 20, 300, 260, 35, 259],⟨areaIndex (1,4,7),true,(33463/250000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 318, 12, 8, 1, 296, 293],⟨areaIndex (4,7,8),true,(153621/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 319, 11, 9, 326, 297, 294],⟨areaIndex (5,7,8),true,(72957/500000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 12, 290],⟨areaIndex (0,1,3),false,(34727/40000)⟩⟩, .regular ⟨.polynomial 20,[329, 43, 291],⟨areaIndex (0,3,5),false,(482471/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(482471/1000000)⟩, ⟨areaIndex (0,1,3),false,(34727/40000)⟩, ⟨areaIndex (5,7,8),true,(72957/500000)⟩,
   ⟨areaIndex (4,7,8),true,(153621/1000000)⟩, ⟨areaIndex (1,4,7),true,(33463/250000)⟩, ⟨areaIndex (0,1,4),true,(206051/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(153259/1000000)⟩, ⟨areaIndex (0,2,7),true,(170721/1000000)⟩, ⟨areaIndex (0,3,7),true,(101661/500000)⟩,
   ⟨areaIndex (0,2,4),true,(220039/1000000)⟩, ⟨areaIndex (0,3,8),true,(191193/1000000)⟩, ⟨areaIndex (2,7,8),true,(65497/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 65,[36, 8, 48],⟨areaIndex (0,1,3),true,(706133/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 11, 315],⟨areaIndex (0,1,8),false,(291991/500000)⟩⟩,
   .regular ⟨.polynomial 66,[9, 324, 13],⟨areaIndex (0,2,8),true,(78943/200000)⟩⟩, .regular ⟨.polynomial 67,[51, 7, 43],⟨areaIndex (1,3,4),true,(759361/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[318, 16, 304],⟨areaIndex (1,3,7),true,(162161/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 17, 8],⟨areaIndex (1,4,8),true,(85159/200000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 17, 306],⟨areaIndex (2,3,7),true,(327833/1000000)⟩⟩, .regular ⟨.polynomial 68,[307, 24, 305],⟨areaIndex (3,7,9),true,(279827/1000000)⟩⟩,
   .support 59 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [0, 43] ⟨areaIndex (1,3,9),true,(2532/15625)⟩, .regular ⟨.polynomial 24,[37],⟨areaIndex (2,4,5),false,(258027/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[23],⟨areaIndex (2,3,4),false,(4219/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[12, 6, 19, 47, 334, 26, 314],⟨areaIndex (4,5,7),true,(21919/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(21919/200000)⟩, ⟨areaIndex (2,3,4),false,(4219/5000)⟩, ⟨areaIndex (2,4,5),false,(258027/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(2532/15625)⟩, ⟨areaIndex (3,7,9),true,(279827/1000000)⟩, ⟨areaIndex (2,3,7),true,(327833/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(85159/200000)⟩, ⟨areaIndex (1,3,7),true,(162161/500000)⟩, ⟨areaIndex (1,3,4),true,(759361/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(78943/200000)⟩, ⟨areaIndex (0,1,8),false,(291991/500000)⟩, ⟨areaIndex (0,1,3),true,(706133/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[10, 24, 334, 48, 28, 8, 31],⟨areaIndex (3,4,7),true,(84741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[11, 25, 335, 49, 27, 38, 31],⟨areaIndex (3,5,7),true,(177703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[307, 1, 18, 9, 343, 28, 337],⟨areaIndex (0,5,7),true,(62611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[308, 2, 19, 10, 308],⟨areaIndex (1,3,7),false,(16861/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[309, 35, 10, 330, 297, 44],⟨areaIndex (2,3,8),true,(104313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,9, true⟩,[1, 317, 29, 331, 8, 9],⟨areaIndex (3,8,9),true,(97489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 5, 323, 11, 349, 17, 23],⟨areaIndex (0,1,7),true,(204499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 6, 324, 12, 284, 44, 34],⟨areaIndex (1,5,7),true,(41599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[9, 7, 325, 13, 9],⟨areaIndex (3,4,7),false,(422967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 8, 326, 14, 285, 324],⟨areaIndex (3,5,7),false,(83703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,9, false⟩,[11, 9, 327, 15, 311, 310],⟨areaIndex (3,7,9),false,(537311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[287, 9, 29, 16, 304, 315],⟨areaIndex (1,3,7),false,(393539/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(393539/1000000)⟩, ⟨areaIndex (3,7,9),false,(537311/1000000)⟩, ⟨areaIndex (3,5,7),false,(83703/200000)⟩,
   ⟨areaIndex (3,4,7),false,(422967/1000000)⟩, ⟨areaIndex (1,5,7),true,(41599/200000)⟩, ⟨areaIndex (0,1,7),true,(204499/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(97489/1000000)⟩, ⟨areaIndex (2,3,8),true,(104313/1000000)⟩, ⟨areaIndex (1,3,7),false,(16861/40000)⟩,
   ⟨areaIndex (0,5,7),true,(62611/500000)⟩, ⟨areaIndex (3,5,7),true,(177703/500000)⟩, ⟨areaIndex (3,4,7),true,(84741/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[288, 10, 30, 17, 288],⟨areaIndex (2,3,7),false,(79667/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[289, 11, 31, 18, 289],⟨areaIndex (2,5,7),false,(223761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[1, 326, 37, 9, 353, 34],⟨areaIndex (0,3,8),true,(215273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,5, false⟩,[2, 327, 38, 10, 291, 1],⟨areaIndex (2,5,8),false,(3227/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[3, 328, 39, 11, 56, 15],⟨areaIndex (3,4,8),true,(52399/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,7, true⟩,[4, 329, 40, 12, 334, 8],⟨areaIndex (4,7,8),false,(9587/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[5, 330, 41, 13, 36, 8],⟨areaIndex (5,7,8),false,(7017/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[8, 329, 13, 331, 312, 350, 349],⟨areaIndex (1,2,8),true,(23789/250000)⟩⟩,
   .regular ⟨.polynomial 69,[29, 5, 15],⟨areaIndex (0,2,3),true,(714301/1000000)⟩⟩, .regular ⟨.polynomial 61,[28, 37, 20],⟨areaIndex (1,3,4),true,(398569/500000)⟩⟩,
   .regular ⟨.polynomial 50,[29, 14, 20],⟨areaIndex (1,3,5),true,(887723/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 349, 335],⟨areaIndex (1,7,8),false,(207539/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(207539/1000000)⟩, ⟨areaIndex (1,3,5),true,(887723/1000000)⟩, ⟨areaIndex (1,3,4),true,(398569/500000)⟩,
   ⟨areaIndex (0,2,3),true,(714301/1000000)⟩, ⟨areaIndex (1,2,8),true,(23789/250000)⟩, ⟨areaIndex (5,7,8),false,(7017/40000)⟩,
   ⟨areaIndex (4,7,8),false,(9587/50000)⟩, ⟨areaIndex (3,4,8),true,(52399/200000)⟩, ⟨areaIndex (2,5,8),false,(3227/6250)⟩,
   ⟨areaIndex (0,3,8),true,(215273/1000000)⟩, ⟨areaIndex (2,5,7),false,(223761/1000000)⟩, ⟨areaIndex (2,3,7),false,(79667/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 2,[29, 341, 23],⟨areaIndex (2,3,4),true,(759797/1000000)⟩⟩, .regular ⟨.polynomial 55,[30, 43, 23],⟨areaIndex (2,3,5),true,(418249/500000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 49, 338],⟨areaIndex (2,3,7),true,(328307/1000000)⟩⟩, .regular ⟨.polynomial 70,[370, 4, 368, 320, 40],⟨areaIndex (1,2,5),true,(106391/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[371, 347, 7, 358, 334],⟨areaIndex (1,2,3),true,(54091/500000)⟩⟩, .regular ⟨.polynomial 9,[42, 19, 55, 36, 6],⟨areaIndex (0,3,7),false,(148333/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 13, 356, 5, 335],⟨areaIndex (2,3,8),true,(1107/10000)⟩⟩, .regular ⟨.polynomial 13,[5, 343, 0, 29, 18],⟨areaIndex (3,5,8),true,(73517/250000)⟩⟩,
   .regular ⟨.polynomial 33,[53, 347, 367, 7, 34],⟨areaIndex (0,3,4),true,(353159/1000000)⟩⟩, .regular ⟨.polynomial 71,[374, 7, 59, 5, 337],⟨areaIndex (0,2,5),true,(111691/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[375, 349, 369, 11, 46],⟨areaIndex (1,4,5),true,(189041/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 350, 370, 9, 37],⟨areaIndex (0,3,5),true,(341753/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(341753/1000000)⟩, ⟨areaIndex (1,4,5),true,(189041/1000000)⟩, ⟨areaIndex (0,2,5),true,(111691/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(353159/1000000)⟩, ⟨areaIndex (3,5,8),true,(73517/250000)⟩, ⟨areaIndex (2,3,8),true,(1107/10000)⟩,
   ⟨areaIndex (0,3,7),false,(148333/500000)⟩, ⟨areaIndex (1,2,3),true,(54091/500000)⟩, ⟨areaIndex (1,2,5),true,(106391/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(328307/1000000)⟩, ⟨areaIndex (2,3,5),true,(418249/500000)⟩, ⟨areaIndex (2,3,4),true,(759797/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 72,[0, 50, 33, 4, 26],⟨areaIndex (0,5,8),true,(207137/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 349, 371, 44, 13],⟨areaIndex (0,3,7),true,(236969/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 350, 372, 45, 8],⟨areaIndex (1,7,8),true,(10361/62500)⟩⟩, .regular ⟨.polynomial 73,[1, 57, 36, 12, 29],⟨areaIndex (0,2,7),true,(11563/62500)⟩⟩,
   .regular ⟨.polynomial 44,[0, 352, 374, 13, 10],⟨areaIndex (2,7,8),true,(32183/200000)⟩⟩, .regular ⟨.polynomial 74,[38, 353, 375, 39, 11],⟨areaIndex (5,7,8),true,(150669/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[359, 0, 1, 42, 24],⟨areaIndex (2,5,7),true,(33011/200000)⟩⟩, .regular ⟨.polynomial 76,[6, 355, 377, 11, 24],⟨areaIndex (0,3,8),true,(265709/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[24, 356, 370, 3, 20],⟨areaIndex (2,3,8),true,(114747/1000000)⟩⟩, .regular ⟨.polynomial 78,[19, 379, 2, 1, 18, 8, 35],⟨areaIndex (0,2,8),true,(226581/500000)⟩⟩,
   .regular ⟨.polynomial 16,[25, 11, 21, 387, 13, 18, 350],⟨areaIndex (0,2,4),true,(3071/12500)⟩⟩, .regular ⟨.polynomial 18,[359, 0, 381, 22, 3, 364, 17],⟨areaIndex (2,4,8),true,(12453/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(12453/31250)⟩, ⟨areaIndex (0,2,4),true,(3071/12500)⟩, ⟨areaIndex (0,2,8),true,(226581/500000)⟩,
   ⟨areaIndex (2,3,8),true,(114747/1000000)⟩, ⟨areaIndex (0,3,8),true,(265709/1000000)⟩, ⟨areaIndex (2,5,7),true,(33011/200000)⟩,
   ⟨areaIndex (5,7,8),true,(150669/1000000)⟩, ⟨areaIndex (2,7,8),true,(32183/200000)⟩, ⟨areaIndex (0,2,7),true,(11563/62500)⟩,
   ⟨areaIndex (1,7,8),true,(10361/62500)⟩, ⟨areaIndex (0,3,7),true,(236969/1000000)⟩, ⟨areaIndex (0,5,8),true,(207137/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 79,[363, 2, 383, 3, 12, 0, 32],⟨areaIndex (0,3,4),true,(366057/1000000)⟩⟩, .regular ⟨.polynomial 19,[62, 31, 27, 383, 0, 10, 361],⟨areaIndex (0,1,4),false,(170143/500000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 384, 14, 11, 391, 362, 31],⟨areaIndex (0,1,3),true,(210719/250000)⟩⟩, .regular ⟨.polynomial 37,[28, 385, 15, 12, 392, 363, 64],⟨areaIndex (5,7,8),true,(170313/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[65, 33, 16, 13, 393, 364, 386],⟨areaIndex (1,3,5),false,(935443/1000000)⟩⟩, .regular ⟨.polynomial 80,[0, 35, 368, 14, 18, 365, 1],⟨areaIndex (1,3,4),false,(429691/500000)⟩⟩,
   .regular ⟨.polynomial 81,[4, 5, 0],⟨areaIndex (0,1,3),false,(833611/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(833611/1000000)⟩, ⟨areaIndex (1,3,4),false,(429691/500000)⟩, ⟨areaIndex (1,3,5),false,(935443/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(170313/1000000)⟩, ⟨areaIndex (0,1,3),true,(210719/250000)⟩, ⟨areaIndex (0,1,4),false,(170143/500000)⟩,
   ⟨areaIndex (0,3,4),true,(366057/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (0,1,3)) (low := (210719/250000))
    (high := (833611/1000000)) hb30
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RpmStage0
