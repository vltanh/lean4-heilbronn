module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmmmmStage0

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
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(828340151/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(88717/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (828340151/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (88717/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 2 1 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 2 3 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 2 0 3 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 5 0 2 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 2 3 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 3 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,3,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,3,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (5,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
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

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (1,2,3) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (4,5,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 3 2 5 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 7 1 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 9 0 3 7 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 8 2 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 7 9 0 2 3 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,3,7,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,8,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 3 4 5 7 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 7 2 3 5 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 3 0 4 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 5 0 3 7 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 3 8 2 4 7 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 5 9 0 2 3 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 5 9 1 2 3 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 9 1 3 7 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 7 8 0 1 4 5

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 7 9 0 1 4 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 7 9 0 2 4 5

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,5,7,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (3,7,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (2,3,5) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 18],⟨areaIndex (5,7,8),false,(228491/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 46, 17],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 29, 25],⟨areaIndex (3,4,7),false,(124393/250000)⟩⟩, .regular ⟨.polynomial 3,[56, 47, 55, 50, 14],⟨areaIndex (0,1,9),true,(50307/500000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 44, 48, 45, 2],⟨areaIndex (0,3,7),true,(7609/62500)⟩⟩, .regular ⟨.polynomial 5,[58, 33, 53, 43, 16],⟨areaIndex (1,2,5),true,(50307/500000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 31, 55, 43, 15],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[59, 33, 56, 41, 16],⟨areaIndex (0,3,8),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 28, 54, 37, 10],⟨areaIndex (0,3,4),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 9,[55, 26, 4, 28, 19],⟨areaIndex (3,5,7),true,(140293/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 30, 46, 39, 12],⟨areaIndex (1,3,4),true,(86439/250000)⟩⟩, .regular ⟨.polynomial 11,[0, 37, 45, 40, 20],⟨areaIndex (3,4,8),true,(139333/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(139333/1000000)⟩, ⟨areaIndex (1,3,4),true,(86439/250000)⟩, ⟨areaIndex (3,5,7),true,(140293/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(133709/1000000)⟩, ⟨areaIndex (0,3,8),true,(130387/1000000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (1,2,5),true,(50307/500000)⟩, ⟨areaIndex (0,3,7),true,(7609/62500)⟩, ⟨areaIndex (0,1,9),true,(50307/500000)⟩,
   ⟨areaIndex (3,4,7),false,(124393/250000)⟩, ⟨areaIndex (0,8,9),false,(601187/1000000)⟩, ⟨areaIndex (5,7,8),false,(228491/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 38, 46, 40, 21],⟨areaIndex (3,5,8),true,(76221/500000)⟩⟩, .regular ⟨.polynomial 13,[40, 27, 36, 30, 10],⟨areaIndex (2,7,9),true,(52147/500000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 33, 56, 47, 24],⟨areaIndex (1,5,9),true,(24333/200000)⟩⟩, .regular ⟨.polynomial 15,[59, 28, 57, 32, 15],⟨areaIndex (0,7,9),true,(109241/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 35, 1, 41, 21],⟨areaIndex (2,5,9),true,(107749/1000000)⟩⟩, .regular ⟨.polynomial 17,[53, 10, 36, 70, 50, 65, 28],⟨areaIndex (1,5,9),true,(152631/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 11, 31, 67, 35, 66, 18],⟨areaIndex (0,2,7),true,(127103/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 56, 35, 72, 58, 57, 29],⟨areaIndex (1,2,8),true,(31319/250000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 52, 49, 71, 11, 14, 26],⟨areaIndex (0,2,4),true,(19103/125000)⟩⟩, .regular ⟨.polynomial 21,[50, 62, 12, 43, 0, 39, 32],⟨areaIndex (4,7,8),true,(101393/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 34, 41, 63, 64, 40, 32],⟨areaIndex (5,7,8),true,(20793/200000)⟩⟩, .regular ⟨.polynomial 23,[34, 15, 49],⟨areaIndex (0,2,8),false,(337987/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(337987/500000)⟩, ⟨areaIndex (5,7,8),true,(20793/200000)⟩, ⟨areaIndex (4,7,8),true,(101393/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(19103/125000)⟩, ⟨areaIndex (1,2,8),true,(31319/250000)⟩, ⟨areaIndex (0,2,7),true,(127103/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(152631/1000000)⟩, ⟨areaIndex (2,5,9),true,(107749/1000000)⟩, ⟨areaIndex (0,7,9),true,(109241/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(24333/200000)⟩, ⟨areaIndex (2,7,9),true,(52147/500000)⟩, ⟨areaIndex (3,5,8),true,(76221/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[34, 8, 41],⟨areaIndex (0,3,7),false,(199473/500000)⟩⟩, .regular ⟨.polynomial 25,[17, 35, 41],⟨areaIndex (0,8,9),false,(2819/5000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 10, 38],⟨areaIndex (0,8,9),true,(295241/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 61, 53],⟨areaIndex (1,2,3),true,(77819/250000)⟩⟩,
   .regular ⟨.polynomial 28,[51, 14, 42],⟨areaIndex (2,4,9),true,(145147/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 42, 41],⟨areaIndex (5,8,9),true,(57993/200000)⟩⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [80, 4] ⟨areaIndex (0,1,9),true,(31309/250000)⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(77819/250000)⟩⟩,
   .regular ⟨.polynomial 32,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[62],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[10, 56, 75, 15, 25, 63, 22],⟨areaIndex (3,4,7),true,(4237/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[45, 51, 8, 27, 88, 7, 72],⟨areaIndex (1,2,8),true,(87433/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(87433/500000)⟩, ⟨areaIndex (3,4,7),true,(4237/20000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(77819/250000)⟩, ⟨areaIndex (0,1,9),true,(31309/250000)⟩,
   ⟨areaIndex (5,8,9),true,(57993/200000)⟩, ⟨areaIndex (2,4,9),true,(145147/500000)⟩, ⟨areaIndex (1,2,3),true,(77819/250000)⟩,
   ⟨areaIndex (0,8,9),true,(295241/1000000)⟩, ⟨areaIndex (0,8,9),false,(2819/5000)⟩, ⟨areaIndex (0,3,7),false,(199473/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[46, 52, 9, 28, 79, 56, 51],⟨areaIndex (4,5,8),true,(3869/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[11, 49, 21, 78, 29, 81],⟨areaIndex (0,3,7),true,(6987/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[12, 50, 22, 79, 84, 25, 57],⟨areaIndex (3,5,7),true,(203653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[13, 51, 23, 80, 82, 2, 54],⟨areaIndex (4,5,7),true,(2593/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,2, true⟩,[49, 66, 74, 4, 93, 51],⟨areaIndex (0,2,8),false,(32293/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[50, 67, 75, 5, 10, 34, 51],⟨areaIndex (0,8,9),false,(545297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,1,4, false⟩,[51, 68, 76, 6, 50, 49],⟨areaIndex (1,4,8),false,(94833/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,5,9, true⟩,[52, 69, 77, 7, 25, 26, 43],⟨areaIndex (5,8,9),false,(142861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[1, 22, 74, 75, 81, 15, 65],⟨areaIndex (2,7,9),true,(23437/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[48, 10, 68, 72, 13, 81, 77],⟨areaIndex (1,5,7),true,(191893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[46, 59, 63, 7, 95, 94, 39],⟨areaIndex (0,2,7),true,(163539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[47, 60, 64, 8, 14, 72],⟨areaIndex (2,3,7),false,(34957/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(34957/62500)⟩, ⟨areaIndex (0,2,7),true,(163539/1000000)⟩, ⟨areaIndex (1,5,7),true,(191893/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(23437/200000)⟩, ⟨areaIndex (5,8,9),false,(142861/250000)⟩, ⟨areaIndex (1,4,8),false,(94833/125000)⟩,
   ⟨areaIndex (0,8,9),false,(545297/1000000)⟩, ⟨areaIndex (0,2,8),false,(32293/50000)⟩, ⟨areaIndex (4,5,7),true,(2593/20000)⟩,
   ⟨areaIndex (3,5,7),true,(203653/1000000)⟩, ⟨areaIndex (0,3,7),true,(6987/50000)⟩, ⟨areaIndex (4,5,8),true,(3869/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[48, 61, 65, 9, 48],⟨areaIndex (3,7,9),false,(66461/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[49, 19, 65, 36, 21, 17, 86],⟨areaIndex (1,2,8),true,(38783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[1, 62, 66, 68, 12, 94],⟨areaIndex (0,3,8),true,(145833/1000000)⟩⟩, .regular ⟨.polynomial 34,[69, 29],⟨areaIndex (2,3,4),true,(701243/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[70, 29],⟨areaIndex (2,3,5),true,(140763/200000)⟩⟩, .regular ⟨.polynomial 0,[71, 30],⟨areaIndex (3,5,9),true,(140763/200000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 88, 80],⟨areaIndex (1,2,3),true,(75983/200000)⟩⟩, .regular ⟨.polynomial 37,[90, 9, 16],⟨areaIndex (1,3,5),true,(244273/500000)⟩⟩,
   .regular ⟨.polynomial 38,[79, 11, 70],⟨areaIndex (2,4,9),true,(60637/200000)⟩⟩, .regular ⟨.polynomial 39,[17, 71, 70],⟨areaIndex (4,5,9),true,(6313/20000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 42, 102, 99, 16],⟨areaIndex (0,3,7),true,(18447/125000)⟩⟩, .regular ⟨.polynomial 40,[4, 83, 27, 7, 26],⟨areaIndex (1,2,4),true,(284919/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(284919/1000000)⟩, ⟨areaIndex (0,3,7),true,(18447/125000)⟩, ⟨areaIndex (4,5,9),true,(6313/20000)⟩,
   ⟨areaIndex (2,4,9),true,(60637/200000)⟩, ⟨areaIndex (1,3,5),true,(244273/500000)⟩, ⟨areaIndex (1,2,3),true,(75983/200000)⟩,
   ⟨areaIndex (3,5,9),true,(140763/200000)⟩, ⟨areaIndex (2,3,5),true,(140763/200000)⟩, ⟨areaIndex (2,3,4),true,(701243/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(145833/1000000)⟩, ⟨areaIndex (1,2,8),true,(38783/200000)⟩, ⟨areaIndex (3,7,9),false,(66461/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[28, 85, 97, 7, 69],⟨areaIndex (2,5,9),true,(34007/250000)⟩⟩, .regular ⟨.polynomial 42,[2, 77, 105, 79, 12],⟨areaIndex (0,3,8),true,(147203/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 80, 88, 27, 14],⟨areaIndex (3,4,8),true,(6073/40000)⟩⟩, .regular ⟨.polynomial 44,[42, 83, 106, 11, 29],⟨areaIndex (0,3,4),true,(259569/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[71, 30, 4, 84, 12],⟨areaIndex (1,4,5),false,(88119/250000)⟩⟩, .regular ⟨.polynomial 46,[5, 7, 97, 8, 69],⟨areaIndex (2,4,5),true,(68189/500000)⟩⟩,
   .regular ⟨.polynomial 46,[70, 32, 98, 9, 8],⟨areaIndex (1,2,4),false,(765513/1000000)⟩⟩, .regular ⟨.polynomial 47,[118, 1, 110, 35, 2],⟨areaIndex (0,2,5),true,(3691/31250)⟩⟩,
   .regular ⟨.polynomial 48,[0, 88, 111, 15, 34],⟨areaIndex (0,3,5),true,(249801/1000000)⟩⟩, .regular ⟨.polynomial 49,[1, 11, 112, 8, 35],⟨areaIndex (0,5,9),true,(81589/500000)⟩⟩,
   .regular ⟨.polynomial 50,[38, 12, 102, 9, 36],⟨areaIndex (1,5,9),true,(368061/1000000)⟩⟩, .regular ⟨.polynomial 51,[24, 89, 112, 98, 46],⟨areaIndex (2,7,8),true,(51581/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(51581/500000)⟩, ⟨areaIndex (1,5,9),true,(368061/1000000)⟩, ⟨areaIndex (0,5,9),true,(81589/500000)⟩,
   ⟨areaIndex (0,3,5),true,(249801/1000000)⟩, ⟨areaIndex (0,2,5),true,(3691/31250)⟩, ⟨areaIndex (1,2,4),false,(765513/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(68189/500000)⟩, ⟨areaIndex (1,4,5),false,(88119/250000)⟩, ⟨areaIndex (0,3,4),true,(259569/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6073/40000)⟩, ⟨areaIndex (0,3,8),true,(147203/1000000)⟩, ⟨areaIndex (2,5,9),true,(34007/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[41, 97, 116, 109, 77],⟨areaIndex (0,2,9),true,(5411/50000)⟩⟩, .regular ⟨.polynomial 53,[110, 15, 2, 16, 77],⟨areaIndex (2,5,9),true,(157597/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[87, 123, 29, 5, 0, 15, 84],⟨areaIndex (2,5,7),true,(74361/500000)⟩⟩, .regular ⟨.polynomial 20,[124, 107, 23, 126, 11, 43, 81],⟨areaIndex (0,2,4),true,(221517/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 36, 20, 99, 44, 41, 43],⟨areaIndex (1,4,7),true,(35421/200000)⟩⟩, .regular ⟨.polynomial 56,[95, 7, 118, 23, 15, 90, 33],⟨areaIndex (0,3,7),true,(33011/200000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 90, 24, 119, 8, 96, 88],⟨areaIndex (5,7,8),true,(6597/50000)⟩⟩, .regular ⟨.polynomial 57,[27, 0, 99, 7, 13, 97, 46],⟨areaIndex (4,7,8),true,(12657/100000)⟩⟩,
   .regular ⟨.polynomial 58,[129, 93, 11, 35, 12, 97, 47],⟨areaIndex (0,7,9),true,(69883/500000)⟩⟩, .regular ⟨.polynomial 26,[122, 0, 93],⟨areaIndex (0,8,9),true,(162883/500000)⟩⟩,
   .regular ⟨.polynomial 59,[108, 10, 100],⟨areaIndex (2,3,7),true,(144581/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 96, 95],⟨areaIndex (5,8,9),true,(15897/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(15897/50000)⟩, ⟨areaIndex (2,3,7),true,(144581/500000)⟩, ⟨areaIndex (0,8,9),true,(162883/500000)⟩,
   ⟨areaIndex (0,7,9),true,(69883/500000)⟩, ⟨areaIndex (4,7,8),true,(12657/100000)⟩, ⟨areaIndex (5,7,8),true,(6597/50000)⟩,
   ⟨areaIndex (0,3,7),true,(33011/200000)⟩, ⟨areaIndex (1,4,7),true,(35421/200000)⟩, ⟨areaIndex (0,2,4),true,(221517/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(74361/500000)⟩, ⟨areaIndex (2,5,9),true,(157597/1000000)⟩, ⟨areaIndex (0,2,9),true,(5411/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 31,[29],⟨areaIndex (1,2,5),true,(75983/200000)⟩⟩, .regular ⟨.polynomial 32,[32],⟨areaIndex (3,4,5),false,(59237/200000)⟩⟩,
   .regular ⟨.polynomial 33,[34],⟨areaIndex (2,4,5),false,(298757/1000000)⟩⟩, .regular ⟨.polynomial 33,[21],⟨areaIndex (2,3,4),false,(431811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[47, 16, 129, 41, 24, 36, 25],⟨areaIndex (3,4,7),true,(248147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[99, 105, 7, 27, 142, 34, 126],⟨areaIndex (1,2,8),true,(42347/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[100, 106, 8, 28, 21, 36],⟨areaIndex (3,5,8),true,(40281/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[101, 107, 9, 29, 134, 111, 33],⟨areaIndex (4,5,8),true,(26927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[50, 104, 11, 133, 23, 1, 38],⟨areaIndex (3,5,7),true,(268803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[51, 105, 12, 134, 136, 1, 35],⟨areaIndex (4,5,7),true,(35411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,1,4, false⟩,[103, 120, 128, 4, 27, 101],⟨areaIndex (1,4,8),false,(757231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[104, 121, 129, 5, 10, 62],⟨areaIndex (2,5,8),false,(613003/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(613003/1000000)⟩, ⟨areaIndex (1,4,8),false,(757231/1000000)⟩, ⟨areaIndex (4,5,7),true,(35411/250000)⟩,
   ⟨areaIndex (3,5,7),true,(268803/1000000)⟩, ⟨areaIndex (4,5,8),true,(26927/200000)⟩, ⟨areaIndex (3,5,8),true,(40281/250000)⟩,
   ⟨areaIndex (1,2,8),true,(42347/200000)⟩, ⟨areaIndex (3,4,7),true,(248147/1000000)⟩, ⟨areaIndex (2,3,4),false,(431811/500000)⟩,
   ⟨areaIndex (2,4,5),false,(298757/1000000)⟩, ⟨areaIndex (3,4,5),false,(59237/200000)⟩, ⟨areaIndex (1,2,5),true,(75983/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[1, 16, 126, 19, 133, 39, 117],⟨areaIndex (2,7,9),true,(59407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 8, 120, 14, 10, 11],⟨areaIndex (4,5,7),false,(198449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[65, 5, 23, 15, 65],⟨areaIndex (2,3,7),false,(19579/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[0, 117, 27, 125, 46, 6],⟨areaIndex (3,5,8),true,(46199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[100, 113, 117, 7, 149, 32, 27],⟨areaIndex (0,2,7),true,(88659/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,3, false⟩,[101, 114, 118, 8, 32, 111],⟨areaIndex (0,3,7),false,(349531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[102, 115, 119, 9, 47, 17, 139],⟨areaIndex (1,2,7),true,(4437/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[103, 116, 120, 10, 70, 128],⟨areaIndex (2,3,7),false,(480661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[104, 117, 121, 11, 104],⟨areaIndex (3,7,9),false,(233269/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[105, 21, 121, 5, 50, 20, 142],⟨areaIndex (1,2,8),true,(117669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[106, 22, 122, 6, 20, 107],⟨areaIndex (3,4,8),false,(4787/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[2, 119, 123, 125, 29, 151],⟨areaIndex (0,3,8),true,(42811/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(42811/250000)⟩, ⟨areaIndex (3,4,8),false,(4787/12500)⟩, ⟨areaIndex (1,2,8),true,(117669/500000)⟩,
   ⟨areaIndex (3,7,9),false,(233269/500000)⟩, ⟨areaIndex (2,3,7),false,(480661/1000000)⟩, ⟨areaIndex (1,2,7),true,(4437/20000)⟩,
   ⟨areaIndex (0,3,7),false,(349531/1000000)⟩, ⟨areaIndex (0,2,7),true,(88659/500000)⟩, ⟨areaIndex (3,5,8),true,(46199/250000)⟩,
   ⟨areaIndex (2,3,7),false,(19579/40000)⟩, ⟨areaIndex (4,5,7),false,(198449/1000000)⟩, ⟨areaIndex (2,7,9),true,(59407/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,3,5, false⟩,[3, 120, 124, 126, 15, 54],⟨areaIndex (3,5,8),true,(96941/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,4,5, false⟩,[4, 121, 125, 127, 129, 15, 51],⟨areaIndex (4,5,8),true,(147079/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[128, 30],⟨areaIndex (2,3,4),true,(36321/50000)⟩⟩, .regular ⟨.polynomial 35,[129, 32],⟨areaIndex (2,3,5),true,(73179/100000)⟩⟩,
   .regular ⟨.polynomial 0,[130, 33],⟨areaIndex (3,5,9),true,(73179/100000)⟩⟩, .regular ⟨.polynomial 1,[123, 5, 129],⟨areaIndex (0,8,9),false,(522943/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 155, 126],⟨areaIndex (0,7,9),false,(336943/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 149, 141],⟨areaIndex (1,2,3),true,(210669/500000)⟩⟩,
   .regular ⟨.polynomial 38,[139, 19, 130],⟨areaIndex (2,4,9),true,(152407/500000)⟩⟩, .regular ⟨.polynomial 39,[23, 131, 130],⟨areaIndex (4,5,9),true,(81911/250000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 37, 162, 159, 4],⟨areaIndex (0,3,7),true,(42297/250000)⟩⟩, .regular ⟨.polynomial 40,[3, 53, 34, 8, 86],⟨areaIndex (1,2,4),true,(91907/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(91907/250000)⟩, ⟨areaIndex (0,3,7),true,(42297/250000)⟩, ⟨areaIndex (4,5,9),true,(81911/250000)⟩,
   ⟨areaIndex (2,4,9),true,(152407/500000)⟩, ⟨areaIndex (1,2,3),true,(210669/500000)⟩, ⟨areaIndex (0,7,9),false,(336943/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(522943/1000000)⟩, ⟨areaIndex (3,5,9),true,(73179/100000)⟩, ⟨areaIndex (2,3,5),true,(73179/100000)⟩,
   ⟨areaIndex (2,3,4),true,(36321/50000)⟩, ⟨areaIndex (4,5,8),true,(147079/1000000)⟩, ⟨areaIndex (3,5,8),true,(96941/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 61,[35, 3, 157, 54, 53],⟨areaIndex (2,5,9),true,(167843/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 137, 165, 139, 16],⟨areaIndex (0,3,8),true,(43017/250000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 140, 148, 33, 18],⟨areaIndex (3,4,8),true,(94281/500000)⟩⟩, .regular ⟨.polynomial 62,[149, 10, 148, 14, 90],⟨areaIndex (3,8,9),true,(47457/500000)⟩⟩,
   .regular ⟨.polynomial 63,[31, 0, 11, 142, 19],⟨areaIndex (3,5,8),true,(200561/1000000)⟩⟩, .regular ⟨.polynomial 44,[49, 145, 168, 14, 38],⟨areaIndex (0,3,4),true,(295083/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 8, 158, 9, 130],⟨areaIndex (2,4,5),true,(42673/250000)⟩⟩, .regular ⟨.polynomial 64,[178, 15, 58, 42, 133],⟨areaIndex (0,2,5),true,(5143/31250)⟩⟩,
   .regular ⟨.polynomial 48,[0, 148, 171, 16, 41],⟨areaIndex (0,3,5),true,(279029/1000000)⟩⟩, .regular ⟨.polynomial 49,[1, 11, 172, 8, 42],⟨areaIndex (0,5,9),true,(7273/31250)⟩⟩,
   .regular ⟨.polynomial 65,[45, 36, 162, 55, 43],⟨areaIndex (1,5,7),true,(232719/1000000)⟩⟩, .regular ⟨.polynomial 50,[46, 13, 163, 10, 44],⟨areaIndex (1,5,9),true,(59501/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(59501/125000)⟩, ⟨areaIndex (1,5,7),true,(232719/1000000)⟩, ⟨areaIndex (0,5,9),true,(7273/31250)⟩,
   ⟨areaIndex (0,3,5),true,(279029/1000000)⟩, ⟨areaIndex (0,2,5),true,(5143/31250)⟩, ⟨areaIndex (2,4,5),true,(42673/250000)⟩,
   ⟨areaIndex (0,3,4),true,(295083/1000000)⟩, ⟨areaIndex (3,5,8),true,(200561/1000000)⟩, ⟨areaIndex (3,8,9),true,(47457/500000)⟩,
   ⟨areaIndex (3,4,8),true,(94281/500000)⟩, ⟨areaIndex (0,3,8),true,(43017/250000)⟩, ⟨areaIndex (2,5,9),true,(167843/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[31, 150, 173, 49, 30],⟨areaIndex (2,7,8),true,(31029/250000)⟩⟩, .regular ⟨.polynomial 66,[53, 146, 147, 54, 35],⟨areaIndex (7,8,9),true,(60573/500000)⟩⟩,
   .regular ⟨.polynomial 53,[171, 16, 2, 17, 138],⟨areaIndex (2,5,9),true,(98153/500000)⟩⟩, .regular ⟨.polynomial 54,[148, 184, 38, 6, 0, 16, 145],⟨areaIndex (2,5,7),true,(166297/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[38, 146, 149, 10, 150, 7, 18],⟨areaIndex (0,3,7),false,(313829/1000000)⟩⟩, .regular ⟨.polynomial 20,[186, 169, 26, 188, 11, 52, 143],⟨areaIndex (0,2,4),true,(255501/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[25, 35, 3, 173, 163, 7, 105],⟨areaIndex (1,7,9),true,(27873/125000)⟩⟩, .regular ⟨.polynomial 69,[182, 164, 21, 188, 9, 28, 106],⟨areaIndex (0,4,9),true,(89327/200000)⟩⟩,
   .regular ⟨.polynomial 70,[158, 12, 181, 28, 18, 4, 44],⟨areaIndex (0,3,7),true,(45667/250000)⟩⟩, .regular ⟨.polynomial 71,[164, 17, 155, 167, 24, 159, 34],⟨areaIndex (2,7,9),true,(14957/125000)⟩⟩,
   .regular ⟨.polynomial 72,[191, 155, 59, 12, 1, 7, 142],⟨areaIndex (0,2,7),true,(50613/250000)⟩⟩, .regular ⟨.polynomial 56,[161, 13, 184, 30, 21, 156, 6],⟨areaIndex (5,8,9),true,(336817/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(336817/1000000)⟩, ⟨areaIndex (0,2,7),true,(50613/250000)⟩, ⟨areaIndex (2,7,9),true,(14957/125000)⟩,
   ⟨areaIndex (0,3,7),true,(45667/250000)⟩, ⟨areaIndex (0,4,9),true,(89327/200000)⟩, ⟨areaIndex (1,7,9),true,(27873/125000)⟩,
   ⟨areaIndex (0,2,4),true,(255501/1000000)⟩, ⟨areaIndex (0,3,7),false,(313829/1000000)⟩, ⟨areaIndex (2,5,7),true,(166297/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(98153/500000)⟩, ⟨areaIndex (7,8,9),true,(60573/500000)⟩, ⟨areaIndex (2,7,8),true,(31029/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 73,[28, 0, 170, 12, 178, 9, 144],⟨areaIndex (1,2,8),true,(49361/200000)⟩⟩, .regular ⟨.polynomial 74,[180, 1, 163, 13, 179, 158, 145],⟨areaIndex (1,7,8),true,(101699/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[178, 187, 189, 0, 197, 66, 145],⟨areaIndex (0,1,4),true,(67957/500000)⟩⟩, .regular ⟨.polynomial 22,[18, 13, 34, 188, 17, 165, 157],⟨areaIndex (5,7,8),true,(156893/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[37, 0, 168, 15, 21, 166, 115],⟨areaIndex (4,7,8),true,(38971/250000)⟩⟩, .regular ⟨.polynomial 76,[2, 162, 192, 10, 200, 163, 34],⟨areaIndex (1,4,5),true,(15591/125000)⟩⟩,
   .regular ⟨.polynomial 77,[12, 163, 193, 8, 22, 164, 63],⟨areaIndex (0,7,9),true,(168013/1000000)⟩⟩, .regular ⟨.polynomial 23,[162, 29, 177],⟨areaIndex (0,2,8),false,(634293/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[30, 162, 28],⟨areaIndex (0,8,9),false,(104041/200000)⟩⟩, .regular ⟨.polynomial 27,[8, 187, 179],⟨areaIndex (1,2,3),true,(86561/200000)⟩⟩,
   .regular ⟨.polynomial 59,[180, 21, 172],⟨areaIndex (2,3,7),true,(77529/250000)⟩⟩, .regular ⟨.polynomial 28,[178, 13, 169],⟨areaIndex (2,4,9),true,(38207/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(38207/125000)⟩, ⟨areaIndex (2,3,7),true,(77529/250000)⟩, ⟨areaIndex (1,2,3),true,(86561/200000)⟩,
   ⟨areaIndex (0,8,9),false,(104041/200000)⟩, ⟨areaIndex (0,2,8),false,(634293/1000000)⟩, ⟨areaIndex (0,7,9),true,(168013/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(15591/125000)⟩, ⟨areaIndex (4,7,8),true,(38971/250000)⟩, ⟨areaIndex (5,7,8),true,(156893/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(67957/500000)⟩, ⟨areaIndex (1,7,8),true,(101699/1000000)⟩, ⟨areaIndex (1,2,8),true,(49361/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 78,[20, 23, 8],⟨areaIndex (2,5,8),true,(223653/500000)⟩⟩, .regular ⟨.polynomial 79,[175, 33, 23],⟨areaIndex (3,7,9),true,(15453/50000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 171, 24],⟨areaIndex (5,8,9),true,(371039/1000000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(86561/200000)⟩⟩,
   .regular ⟨.polynomial 32,[48],⟨areaIndex (3,4,5),false,(26821/100000)⟩⟩, .regular ⟨.polynomial 33,[50],⟨areaIndex (2,4,5),false,(13679/50000)⟩⟩,
   .regular ⟨.polynomial 33,[35],⟨areaIndex (2,3,4),false,(207327/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[11, 30, 204, 20, 37, 52, 40],⟨areaIndex (3,4,7),true,(144133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[11, 30, 13, 205, 35, 39, 51],⟨areaIndex (3,5,7),true,(62761/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[12, 31, 14, 206, 208, 55, 47],⟨areaIndex (4,5,7),true,(76207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[3, 2, 189, 11, 191, 10],⟨areaIndex (2,7,9),true,(124727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 3, 190, 12, 5, 6],⟨areaIndex (4,5,7),false,(85337/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(85337/500000)⟩, ⟨areaIndex (2,7,9),true,(124727/1000000)⟩, ⟨areaIndex (4,5,7),true,(76207/500000)⟩,
   ⟨areaIndex (3,5,7),true,(62761/200000)⟩, ⟨areaIndex (3,4,7),true,(144133/500000)⟩, ⟨areaIndex (2,3,4),false,(207327/250000)⟩,
   ⟨areaIndex (2,4,5),false,(13679/50000)⟩, ⟨areaIndex (3,4,5),false,(26821/100000)⟩, ⟨areaIndex (1,2,5),true,(86561/200000)⟩,
   ⟨areaIndex (5,8,9),true,(371039/1000000)⟩, ⟨areaIndex (3,7,9),true,(15453/50000)⟩, ⟨areaIndex (2,5,8),true,(223653/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[135, 3, 32, 13, 135],⟨areaIndex (2,3,7),false,(213449/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[136, 4, 33, 14, 34, 169],⟨areaIndex (5,7,9),false,(190611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[137, 45, 13, 196, 195, 57],⟨areaIndex (3,8,9),true,(95599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[2, 189, 38, 197, 59, 6],⟨areaIndex (3,5,8),true,(227783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,5,9, true⟩,[3, 190, 39, 198, 37, 172, 2],⟨areaIndex (5,8,9),false,(466191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[173, 186, 15, 8, 173],⟨areaIndex (3,7,9),false,(13173/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[174, 15, 3, 2, 20, 14, 211],⟨areaIndex (1,2,8),true,(142213/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,4,5, false⟩,[1, 41, 4, 193, 195, 9, 57],⟨areaIndex (4,5,8),true,(158241/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[194, 27],⟨areaIndex (2,3,4),true,(377867/500000)⟩⟩, .regular ⟨.polynomial 36,[2, 211, 203],⟨areaIndex (1,2,3),true,(235213/500000)⟩⟩,
   .regular ⟨.polynomial 80,[23, 42, 13],⟨areaIndex (2,3,5),true,(395109/500000)⟩⟩, .regular ⟨.polynomial 38,[202, 12, 193],⟨areaIndex (2,4,9),true,(310727/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(310727/1000000)⟩, ⟨areaIndex (2,3,5),true,(395109/500000)⟩, ⟨areaIndex (1,2,3),true,(235213/500000)⟩,
   ⟨areaIndex (2,3,4),true,(377867/500000)⟩, ⟨areaIndex (4,5,8),true,(158241/1000000)⟩, ⟨areaIndex (1,2,8),true,(142213/500000)⟩,
   ⟨areaIndex (3,7,9),false,(13173/31250)⟩, ⟨areaIndex (5,8,9),false,(466191/1000000)⟩, ⟨areaIndex (3,5,8),true,(227783/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(95599/1000000)⟩, ⟨areaIndex (5,7,9),false,(190611/1000000)⟩, ⟨areaIndex (2,3,7),false,(213449/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[14, 194, 193],⟨areaIndex (4,5,9),true,(169207/500000)⟩⟩, .regular ⟨.polynomial 40,[3, 54, 21, 4, 148],⟨areaIndex (1,2,4),true,(224577/500000)⟩⟩,
   .regular ⟨.polynomial 81,[35, 2, 42, 0, 186],⟨areaIndex (0,2,4),true,(271529/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 203, 226, 6, 21],⟨areaIndex (0,3,4),true,(87301/250000)⟩⟩,
   .regular ⟨.polynomial 45,[191, 22, 2, 204, 7],⟨areaIndex (1,4,5),false,(53697/200000)⟩⟩, .regular ⟨.polynomial 46,[3, 4, 35, 5, 189],⟨areaIndex (2,4,5),true,(53323/250000)⟩⟩,
   .regular ⟨.polynomial 47,[237, 0, 229, 26, 1],⟨areaIndex (0,2,5),true,(1119/5000)⟩⟩, .regular ⟨.polynomial 48,[0, 207, 230, 8, 25],⟨areaIndex (0,3,5),true,(172351/500000)⟩⟩,
   .regular ⟨.polynomial 82,[1, 22, 231, 52, 26],⟨areaIndex (0,5,7),true,(181211/1000000)⟩⟩, .regular ⟨.polynomial 83,[21, 16, 13, 202, 8],⟨areaIndex (5,7,8),false,(19163/100000)⟩⟩,
   .regular ⟨.polynomial 84,[1, 208, 231, 25, 0],⟨areaIndex (0,3,7),true,(60059/250000)⟩⟩, .regular ⟨.polynomial 67,[204, 7, 205, 3, 10, 0, 201],⟨areaIndex (4,5,7),true,(185257/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(185257/1000000)⟩, ⟨areaIndex (0,3,7),true,(60059/250000)⟩, ⟨areaIndex (5,7,8),false,(19163/100000)⟩,
   ⟨areaIndex (0,5,7),true,(181211/1000000)⟩, ⟨areaIndex (0,3,5),true,(172351/500000)⟩, ⟨areaIndex (0,2,5),true,(1119/5000)⟩,
   ⟨areaIndex (2,4,5),true,(53323/250000)⟩, ⟨areaIndex (1,4,5),false,(53697/200000)⟩, ⟨areaIndex (0,3,4),true,(87301/250000)⟩,
   ⟨areaIndex (0,2,4),true,(271529/1000000)⟩, ⟨areaIndex (1,2,4),true,(224577/500000)⟩, ⟨areaIndex (4,5,9),true,(169207/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 24)
    (index := areaIndex (4,5,7)) (low := (185257/1000000))
    (high := (85337/500000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmmmmStage0
