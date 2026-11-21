module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmpmpStage0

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
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(786484347663/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,5,9),false,(957212648337/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(88717/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(29530330753/200000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (786484347663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (957212648337/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (29530330753/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,2,3,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 0 2 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 0 4 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 2 4 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 4 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 5 2 3 4 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 1 2 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 0 2 3 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 8 9 2 3 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,3,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,3,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,4,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (4,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((-1),[(0,2,8),(2,4,8)]), ((-1023/1000),[(0,2,8)]), ((1023/1000),[(0,2,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((-1),[(0,3,7),(3,4,7)]), ((1023/1000),[(0,3,7)]), ((-1023/1000),[(0,4,7)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 0) (c := 5) (d := 4) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,1,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,1,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,2,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,4,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,2,3) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,5,8) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,1,3,4,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 3 2 7 8 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 1 5 0 2 3 4

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 4 0 1 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 4 0 3 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 4 1 7 8 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 4 3 7 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 3 8 2 4 7 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 4 8 0 2 3 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 7 8 0 2 3 4

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 7 8 0 2 3 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,1,7,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,3,8,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,3,8,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (2,4,7,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,5,7,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (3,4,8,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (3,7,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def terms77 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms78 : SignedPoly := [((1),[(4,5,9),(4,7,9)]), ((-1023/1000),[(4,5,9)]), ((1023/1000),[(4,5,7)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms79 : SignedPoly := [((1),[(4,7,9),(4,5,9)]), ((-1023/1000),[(4,7,9)]), ((1023/1000),[(5,7,9)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms80 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation81 : Relation := .fan (0,2,9) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,3,5) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (1,3,9) 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (1,4,9) 7

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .fan (1,5,8) 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (2,4,9) 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (2,5,9) 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 1 5 0 2 4 9

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 1 8 2 4 5 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 2 4 0 3 7 9

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 2 4 1 3 7 9

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 2 7 0 1 4 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 3 8 2 5 7 9

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 4 7 1 2 3 5

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (0,2,3,7)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (0,3,4,7)

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .affine (0,4,7,9)

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (1,2,4,9)

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (1,4,7,9)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (3,4,7,9)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .fan (1,3,4) 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 2 5 1 3 7 9

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 8 9 1 3 4 7

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (1,4,7,8)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (1,4,8,9)

def clause112 : Clause := [(relation112.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   clause77_holds S hs,
   clause78_holds S hs,
   clause79_holds S hs,
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 12],⟨areaIndex (2,7,8),false,(37327/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 28, 24],⟨areaIndex (3,4,7),false,(124393/250000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 28, 24],⟨areaIndex (3,4,8),false,(124393/250000)⟩⟩, .regular ⟨.polynomial 3,[3, 26, 18],⟨areaIndex (2,7,9),false,(82897/200000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 33, 53, 44, 15],⟨areaIndex (1,2,4),true,(1837/15625)⟩⟩, .regular ⟨.polynomial 5,[58, 33, 53, 45, 16],⟨areaIndex (1,2,5),true,(50307/500000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 29, 55, 33, 9],⟨areaIndex (0,2,7),true,(30399/250000)⟩⟩, .regular ⟨.polynomial 7,[34, 28, 32, 30, 10],⟨areaIndex (2,7,9),true,(116307/500000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 29, 33, 30, 11],⟨areaIndex (2,8,9),true,(104061/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 28, 55, 38, 11],⟨areaIndex (0,3,4),true,(133709/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 29, 47, 39, 12],⟨areaIndex (1,3,4),true,(86439/250000)⟩⟩, .regular ⟨.polynomial 11,[6, 26, 42, 34, 11],⟨areaIndex (1,4,7),true,(12377/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(12377/100000)⟩, ⟨areaIndex (1,3,4),true,(86439/250000)⟩, ⟨areaIndex (0,3,4),true,(133709/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(104061/1000000)⟩, ⟨areaIndex (2,7,9),true,(116307/500000)⟩, ⟨areaIndex (0,2,7),true,(30399/250000)⟩,
   ⟨areaIndex (1,2,5),true,(50307/500000)⟩, ⟨areaIndex (1,2,4),true,(1837/15625)⟩, ⟨areaIndex (2,7,9),false,(82897/200000)⟩,
   ⟨areaIndex (3,4,8),false,(124393/250000)⟩, ⟨areaIndex (3,4,7),false,(124393/250000)⟩, ⟨areaIndex (2,7,8),false,(37327/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 27, 35, 30, 12],⟨areaIndex (3,4,7),true,(64297/250000)⟩⟩, .regular ⟨.polynomial 13,[6, 43, 56, 52, 12],⟨areaIndex (0,1,7),true,(26733/250000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 31, 57, 41, 13],⟨areaIndex (0,3,7),true,(3119/15625)⟩⟩, .regular ⟨.polynomial 15,[54, 27, 45, 7, 14],⟨areaIndex (1,7,9),true,(162253/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 33, 59, 42, 15],⟨areaIndex (0,3,8),true,(185367/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 39, 49, 43, 14],⟨areaIndex (1,2,8),true,(52147/500000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 31, 38, 35, 17],⟨areaIndex (3,5,8),true,(185367/1000000)⟩⟩, .regular ⟨.polynomial 19,[45, 31, 10, 36, 18],⟨areaIndex (3,8,9),true,(19639/200000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 55, 63, 60, 67, 56, 19],⟨areaIndex (0,1,3),true,(338641/1000000)⟩⟩, .regular ⟨.polynomial 21,[35, 0, 62, 10, 65, 56, 27],⟨areaIndex (0,4,8),true,(3977/31250)⟩⟩,
   .regular ⟨.polynomial 22,[45, 56, 37, 62, 43, 58, 18],⟨areaIndex (1,3,4),true,(203059/500000)⟩⟩, .regular ⟨.polynomial 23,[35, 0, 37, 59, 38, 58, 29],⟨areaIndex (4,7,8),true,(102789/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(102789/1000000)⟩, ⟨areaIndex (1,3,4),true,(203059/500000)⟩, ⟨areaIndex (0,4,8),true,(3977/31250)⟩,
   ⟨areaIndex (0,1,3),true,(338641/1000000)⟩, ⟨areaIndex (3,8,9),true,(19639/200000)⟩, ⟨areaIndex (3,5,8),true,(185367/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(52147/500000)⟩, ⟨areaIndex (0,3,8),true,(185367/1000000)⟩, ⟨areaIndex (1,7,9),true,(162253/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(3119/15625)⟩, ⟨areaIndex (0,1,7),true,(26733/250000)⟩, ⟨areaIndex (3,4,7),true,(64297/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[11, 18, 47, 61, 51, 57, 27],⟨areaIndex (1,5,7),true,(111099/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 37, 46, 55, 63, 1, 30],⟨areaIndex (2,7,8),true,(95081/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 68, 72, 18, 74, 42, 37],⟨areaIndex (5,7,9),true,(31167/250000)⟩⟩, .regular ⟨.polynomial 27,[56, 39, 50, 7, 54, 41, 25],⟨areaIndex (2,8,9),true,(100107/500000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 71, 58],⟨areaIndex (0,1,8),true,(73233/250000)⟩⟩, .regular ⟨.polynomial 29,[40, 12, 55],⟨areaIndex (0,2,8),false,(310497/500000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 73, 4],⟨areaIndex (0,2,8),true,(309677/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 72, 45],⟨areaIndex (0,4,9),true,(19579/62500)⟩⟩,
   .regular ⟨.polynomial 32,[14, 67, 58],⟨areaIndex (1,2,3),true,(145147/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 17, 6],⟨areaIndex (1,5,9),true,(19901/50000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 35, 55],⟨areaIndex (3,4,9),false,(26797/40000)⟩⟩, .regular ⟨.polynomial 35,[61, 9, 52],⟨areaIndex (2,3,7),true,(281081/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(281081/1000000)⟩, ⟨areaIndex (3,4,9),false,(26797/40000)⟩, ⟨areaIndex (1,5,9),true,(19901/50000)⟩,
   ⟨areaIndex (1,2,3),true,(145147/500000)⟩, ⟨areaIndex (0,4,9),true,(19579/62500)⟩, ⟨areaIndex (0,2,8),true,(309677/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(310497/500000)⟩, ⟨areaIndex (0,1,8),true,(73233/250000)⟩, ⟨areaIndex (2,8,9),true,(100107/500000)⟩,
   ⟨areaIndex (5,7,9),true,(31167/250000)⟩, ⟨areaIndex (2,7,8),true,(95081/1000000)⟩, ⟨areaIndex (1,5,7),true,(111099/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[36, 8, 50],⟨areaIndex (2,4,8),false,(493271/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 51, 49],⟨areaIndex (4,7,9),true,(288789/1000000)⟩⟩,
   .support 38 ⟨areaIndex (0,2,8), areaIndex (2,4,8), areaIndex (0,2,4), (1023/1000)⟩ [7, 1] ⟨areaIndex (0,2,4),true,(40089/250000)⟩, .support 39 ⟨areaIndex (0,3,7), areaIndex (3,4,7), areaIndex (0,4,7), (1023/1000)⟩ [24, 37] ⟨areaIndex (0,4,7),true,(4101/40000)⟩,
   .regular ⟨.polynomial 40,[7],⟨areaIndex (1,2,5),true,(145147/500000)⟩⟩, .regular ⟨.polynomial 41,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 41,[70],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 42,[72],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[14, 18, 87, 37, 90, 72, 25],⟨areaIndex (3,5,7),true,(201091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[55, 25, 86, 28, 98, 12, 83],⟨areaIndex (1,2,8),true,(29077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[55, 72, 81, 0, 79, 70, 65],⟨areaIndex (4,5,8),true,(12049/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[52, 9, 31, 35, 52],⟨areaIndex (1,4,7),false,(443299/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(443299/1000000)⟩, ⟨areaIndex (4,5,8),true,(12049/125000)⟩, ⟨areaIndex (1,2,8),true,(29077/250000)⟩,
   ⟨areaIndex (3,5,7),true,(201091/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(145147/500000)⟩, ⟨areaIndex (0,4,7),true,(4101/40000)⟩,
   ⟨areaIndex (0,2,4),true,(40089/250000)⟩, ⟨areaIndex (4,7,9),true,(288789/1000000)⟩, ⟨areaIndex (2,4,8),false,(493271/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[51, 35, 71, 12, 98, 9],⟨areaIndex (0,2,7),true,(15757/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[52, 36, 72, 13, 77, 73],⟨areaIndex (2,5,7),true,(13547/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[53, 37, 73, 14, 75, 71],⟨areaIndex (2,7,9),true,(9371/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[54, 38, 74, 15, 54],⟨areaIndex (3,4,7),false,(495491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[55, 39, 75, 16, 8, 9],⟨areaIndex (4,5,7),false,(207089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[56, 40, 76, 17, 53, 71],⟨areaIndex (4,7,9),false,(438201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[12, 9, 4, 18, 21, 13],⟨areaIndex (1,2,7),true,(124649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[18, 31, 29, 78, 108, 107, 26],⟨areaIndex (0,1,7),true,(66567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[56, 18, 5, 79, 15, 89, 22],⟨areaIndex (1,5,7),true,(104013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[57, 19, 6, 80, 60, 82],⟨areaIndex (2,3,7),false,(109113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[58, 20, 7, 81, 58],⟨areaIndex (2,7,9),false,(50587/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,3,9, false⟩,[59, 21, 8, 82, 60, 24],⟨areaIndex (3,7,9),false,(3289/6250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(3289/6250)⟩, ⟨areaIndex (2,7,9),false,(50587/125000)⟩, ⟨areaIndex (2,3,7),false,(109113/250000)⟩,
   ⟨areaIndex (1,5,7),true,(104013/500000)⟩, ⟨areaIndex (0,1,7),true,(66567/500000)⟩, ⟨areaIndex (1,2,7),true,(124649/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(438201/1000000)⟩, ⟨areaIndex (4,5,7),false,(207089/1000000)⟩, ⟨areaIndex (3,4,7),false,(495491/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(9371/40000)⟩, ⟨areaIndex (2,5,7),true,(13547/125000)⟩, ⟨areaIndex (0,2,7),true,(15757/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[0, 72, 40, 77, 50, 20, 28],⟨areaIndex (0,4,8),true,(72639/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[1, 73, 41, 78, 28, 6, 99],⟨areaIndex (1,2,8),true,(33443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,4, true⟩,[2, 74, 42, 79, 91, 85, 83],⟨areaIndex (2,4,8),true,(305423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, false⟩,[9, 75, 77, 39, 15, 68],⟨areaIndex (1,4,8),false,(608809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,9, false⟩,[10, 76, 78, 40, 10],⟨areaIndex (4,8,9),false,(60603/250000)⟩⟩, .regular ⟨.polynomial 43,[82, 41],⟨areaIndex (2,3,4),true,(702639/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[40, 78],⟨areaIndex (2,4,9),true,(694931/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 110, 97],⟨areaIndex (0,1,8),true,(159567/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 110, 52],⟨areaIndex (0,1,9),true,(388387/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 112, 43],⟨areaIndex (0,2,8),true,(314137/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 111, 84],⟨areaIndex (0,4,9),true,(165639/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 106, 97],⟨areaIndex (1,2,3),true,(79943/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(79943/250000)⟩, ⟨areaIndex (0,4,9),true,(165639/500000)⟩, ⟨areaIndex (0,2,8),true,(314137/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(388387/1000000)⟩, ⟨areaIndex (0,1,8),true,(159567/500000)⟩, ⟨areaIndex (2,4,9),true,(694931/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(702639/1000000)⟩, ⟨areaIndex (4,8,9),false,(60603/250000)⟩, ⟨areaIndex (1,4,8),false,(608809/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(305423/1000000)⟩, ⟨areaIndex (1,2,8),true,(33443/250000)⟩, ⟨areaIndex (0,4,8),true,(72639/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[22, 46, 85],⟨areaIndex (2,5,8),true,(296457/1000000)⟩⟩, .regular ⟨.polynomial 50,[124, 104, 4, 106, 77],⟨areaIndex (0,1,4),true,(110297/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 98, 33, 8, 32],⟨areaIndex (1,2,4),true,(262137/1000000)⟩⟩, .regular ⟨.polynomial 52,[3, 12, 0, 101, 78],⟨areaIndex (1,2,8),true,(2807/20000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 26, 35, 40, 34],⟨areaIndex (1,2,7),true,(128171/1000000)⟩⟩, .regular ⟨.polynomial 7,[41, 10, 102, 100, 80],⟨areaIndex (2,7,9),true,(14661/62500)⟩⟩,
   .regular ⟨.polynomial 54,[4, 11, 7, 3, 83],⟨areaIndex (0,2,4),true,(182803/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 98, 124, 13, 35],⟨areaIndex (0,3,4),true,(16819/62500)⟩⟩,
   .regular ⟨.polynomial 56,[5, 99, 113, 14, 88],⟨areaIndex (2,4,5),true,(110269/1000000)⟩⟩, .regular ⟨.polynomial 56,[89, 37, 6, 100, 15],⟨areaIndex (1,4,5),false,(354791/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 44, 113, 105, 82],⟨areaIndex (1,4,7),true,(178317/1000000)⟩⟩, .regular ⟨.polynomial 57,[134, 2, 128, 42, 1],⟨areaIndex (0,2,5),true,(52499/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(52499/500000)⟩, ⟨areaIndex (1,4,7),true,(178317/1000000)⟩, ⟨areaIndex (1,4,5),false,(354791/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(110269/1000000)⟩, ⟨areaIndex (0,3,4),true,(16819/62500)⟩, ⟨areaIndex (0,2,4),true,(182803/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14661/62500)⟩, ⟨areaIndex (1,2,7),true,(128171/1000000)⟩, ⟨areaIndex (1,2,8),true,(2807/20000)⟩,
   ⟨areaIndex (1,2,4),true,(262137/1000000)⟩, ⟨areaIndex (0,1,4),true,(110297/1000000)⟩, ⟨areaIndex (2,5,8),true,(296457/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[0, 103, 129, 112, 40],⟨areaIndex (0,3,5),true,(15177/62500)⟩⟩, .regular ⟨.polynomial 15,[8, 97, 115, 7, 84],⟨areaIndex (1,7,9),true,(45189/250000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 103, 129, 112, 85],⟨areaIndex (0,3,8),true,(1623/8000)⟩⟩, .regular ⟨.polynomial 18,[113, 100, 14, 104, 86],⟨areaIndex (3,5,8),true,(38813/200000)⟩⟩,
   .regular ⟨.polynomial 19,[114, 100, 60, 105, 87],⟨areaIndex (3,8,9),true,(36527/250000)⟩⟩, .regular ⟨.polynomial 59,[120, 101, 3, 103, 35],⟨areaIndex (1,8,9),true,(3713/20000)⟩⟩,
   .regular ⟨.polynomial 60,[102, 18, 62, 126, 12, 125, 96],⟨areaIndex (2,7,8),true,(99677/1000000)⟩⟩, .regular ⟨.polynomial 61,[141, 124, 25, 142, 11, 50, 98],⟨areaIndex (0,2,4),true,(218943/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[122, 0, 135, 17, 24, 115, 55],⟨areaIndex (0,1,7),true,(15087/100000)⟩⟩, .regular ⟨.polynomial 63,[110, 1, 136, 27, 6, 116, 56],⟨areaIndex (0,3,7),true,(106001/500000)⟩⟩,
   .regular ⟨.polynomial 64,[124, 27, 106, 19, 4, 117, 57],⟨areaIndex (1,7,9),true,(43089/200000)⟩⟩, .regular ⟨.polynomial 65,[112, 28, 107, 29, 6, 118, 58],⟨areaIndex (3,7,9),true,(1819/6250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1819/6250)⟩, ⟨areaIndex (1,7,9),true,(43089/200000)⟩, ⟨areaIndex (0,3,7),true,(106001/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15087/100000)⟩, ⟨areaIndex (0,2,4),true,(218943/1000000)⟩, ⟨areaIndex (2,7,8),true,(99677/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(3713/20000)⟩, ⟨areaIndex (3,8,9),true,(36527/250000)⟩, ⟨areaIndex (3,5,8),true,(38813/200000)⟩,
   ⟨areaIndex (0,3,8),true,(1623/8000)⟩, ⟨areaIndex (1,7,9),true,(45189/250000)⟩, ⟨areaIndex (0,3,5),true,(15177/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[119, 7, 58, 122, 29, 113, 37],⟨areaIndex (3,4,8),true,(64909/250000)⟩⟩, .regular ⟨.polynomial 67,[147, 50, 12, 34, 13, 0, 55],⟨areaIndex (0,4,8),true,(185583/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[32, 141, 18, 7, 6, 115, 109],⟨areaIndex (4,7,8),true,(62561/500000)⟩⟩, .regular ⟨.polynomial 69,[127, 142, 14, 8, 15, 116, 110],⟨areaIndex (5,7,8),true,(21907/200000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 112, 33, 130, 138, 1, 105],⟨areaIndex (2,7,8),true,(112533/1000000)⟩⟩, .regular ⟨.polynomial 26,[129, 143, 16, 23, 17, 5, 112],⟨areaIndex (5,7,9),true,(169079/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 114, 125, 13, 66, 116, 50],⟨areaIndex (2,8,9),true,(10603/50000)⟩⟩, .regular ⟨.polynomial 28,[10, 146, 133],⟨areaIndex (0,1,8),true,(33687/100000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 146, 9],⟨areaIndex (0,1,9),true,(91863/200000)⟩⟩, .regular ⟨.polynomial 29,[116, 18, 131],⟨areaIndex (0,2,8),false,(301743/500000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 147, 17],⟨areaIndex (0,3,9),true,(441983/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 148, 121],⟨areaIndex (0,4,9),true,(371583/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(371583/1000000)⟩, ⟨areaIndex (0,3,9),true,(441983/1000000)⟩, ⟨areaIndex (0,2,8),false,(301743/500000)⟩,
   ⟨areaIndex (0,1,9),true,(91863/200000)⟩, ⟨areaIndex (0,1,8),true,(33687/100000)⟩, ⟨areaIndex (2,8,9),true,(10603/50000)⟩,
   ⟨areaIndex (5,7,9),true,(169079/1000000)⟩, ⟨areaIndex (2,7,8),true,(112533/1000000)⟩, ⟨areaIndex (5,7,8),true,(21907/200000)⟩,
   ⟨areaIndex (4,7,8),true,(62561/500000)⟩, ⟨areaIndex (0,4,8),true,(185583/1000000)⟩, ⟨areaIndex (3,4,8),true,(64909/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[32, 143, 134],⟨areaIndex (1,2,3),true,(6527/20000)⟩⟩, .regular ⟨.polynomial 33,[52, 14, 7],⟨areaIndex (1,5,9),true,(11851/20000)⟩⟩,
   .regular ⟨.polynomial 35,[136, 9, 127],⟨areaIndex (2,3,7),true,(298533/1000000)⟩⟩, .regular ⟨.polynomial 35,[53, 10, 128],⟨areaIndex (2,3,8),false,(230919/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 9, 23],⟨areaIndex (2,3,9),true,(127249/1000000)⟩⟩, .regular ⟨.polynomial 73,[136, 12, 14],⟨areaIndex (2,4,8),true,(66131/200000)⟩⟩,
   .regular ⟨.polynomial 74,[64, 13, 14],⟨areaIndex (2,5,8),true,(82611/250000)⟩⟩, .regular ⟨.polynomial 75,[18, 26, 50],⟨areaIndex (3,4,9),true,(40833/250000)⟩⟩,
   .regular ⟨.polynomial 76,[133, 27, 128],⟨areaIndex (3,7,9),true,(83027/250000)⟩⟩, .regular ⟨.polynomial 37,[18, 131, 129],⟨areaIndex (4,7,9),true,(155561/500000)⟩⟩,
   .support 77 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [14, 54] ⟨areaIndex (0,1,4),true,(136391/1000000)⟩, .support 78 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [66, 65] ⟨areaIndex (4,5,9),false,(72453/200000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(72453/200000)⟩, ⟨areaIndex (0,1,4),true,(136391/1000000)⟩, ⟨areaIndex (4,7,9),true,(155561/500000)⟩,
   ⟨areaIndex (3,7,9),true,(83027/250000)⟩, ⟨areaIndex (3,4,9),true,(40833/250000)⟩, ⟨areaIndex (2,5,8),true,(82611/250000)⟩,
   ⟨areaIndex (2,4,8),true,(66131/200000)⟩, ⟨areaIndex (2,3,9),true,(127249/1000000)⟩, ⟨areaIndex (2,3,8),false,(230919/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(298533/1000000)⟩, ⟨areaIndex (1,5,9),true,(11851/20000)⟩, ⟨areaIndex (1,2,3),true,(6527/20000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 79 ⟨areaIndex (4,7,9), areaIndex (4,5,9), areaIndex (5,7,9), (1023/1000)⟩ [2, 0] ⟨areaIndex (5,7,9),true,(200947/1000000)⟩, .regular ⟨.polynomial 40,[12],⟨areaIndex (1,2,5),true,(6527/20000)⟩⟩,
   .regular ⟨.polynomial 42,[56],⟨areaIndex (2,4,5),false,(297361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[134, 12, 29, 74, 168, 42, 142],⟨areaIndex (4,5,7),true,(9707/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[18, 23, 167, 75, 44, 58, 27],⟨areaIndex (3,4,7),true,(32967/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[19, 24, 168, 76, 40, 153, 37],⟨areaIndex (3,5,7),true,(1401/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,0,4, true⟩,[132, 37, 36, 161, 7, 46, 18],⟨areaIndex (0,4,8),true,(25307/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[132, 9, 32, 44, 132],⟨areaIndex (1,4,7),false,(183887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[131, 3, 151, 17, 178, 36],⟨areaIndex (0,2,7),true,(37347/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[132, 4, 152, 18, 140, 49],⟨areaIndex (0,3,7),false,(402029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[133, 5, 153, 19, 158, 49],⟨areaIndex (2,5,7),true,(112079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[134, 6, 154, 20, 18, 64],⟨areaIndex (2,7,9),true,(126093/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(126093/500000)⟩, ⟨areaIndex (2,5,7),true,(112079/1000000)⟩, ⟨areaIndex (0,3,7),false,(402029/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(37347/250000)⟩, ⟨areaIndex (1,4,7),false,(183887/500000)⟩, ⟨areaIndex (0,4,8),true,(25307/125000)⟩,
   ⟨areaIndex (3,5,7),true,(1401/5000)⟩, ⟨areaIndex (3,4,7),true,(32967/100000)⟩, ⟨areaIndex (4,5,7),true,(9707/100000)⟩,
   ⟨areaIndex (2,4,5),false,(297361/1000000)⟩, ⟨areaIndex (1,2,5),true,(6527/20000)⟩, ⟨areaIndex (5,7,9),true,(200947/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[135, 7, 155, 21, 135],⟨areaIndex (3,4,7),false,(478039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[136, 8, 156, 22, 91, 152],⟨areaIndex (3,5,7),false,(466687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[137, 9, 157, 23, 11, 91],⟨areaIndex (4,5,7),false,(24709/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[138, 10, 158, 24, 135, 19],⟨areaIndex (4,7,9),false,(207447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[94, 48, 21, 162, 27, 14],⟨areaIndex (1,2,8),true,(3809/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[79, 154, 36, 163, 56, 156, 13],⟨areaIndex (4,5,8),true,(48773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,4, true⟩,[138, 20, 6, 161, 63, 169],⟨areaIndex (1,4,7),true,(185761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[139, 21, 7, 162, 17, 172, 29],⟨areaIndex (1,5,7),true,(125267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[140, 22, 8, 163, 143, 27],⟨areaIndex (2,3,7),false,(40771/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[141, 23, 9, 164, 141],⟨areaIndex (2,7,9),false,(382363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, false⟩,[6, 154, 156, 43, 14, 147],⟨areaIndex (1,4,8),false,(3599/6250)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, false⟩,[7, 155, 157, 44, 174, 48],⟨areaIndex (1,8,9),true,(40771/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(40771/200000)⟩, ⟨areaIndex (1,4,8),false,(3599/6250)⟩, ⟨areaIndex (2,7,9),false,(382363/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(40771/100000)⟩, ⟨areaIndex (1,5,7),true,(125267/500000)⟩, ⟨areaIndex (1,4,7),true,(185761/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(48773/500000)⟩, ⟨areaIndex (1,2,8),true,(3809/25000)⟩, ⟨areaIndex (4,7,9),false,(207447/500000)⟩,
   ⟨areaIndex (4,5,7),false,(24709/125000)⟩, ⟨areaIndex (3,5,7),false,(466687/1000000)⟩, ⟨areaIndex (3,4,7),false,(478039/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,9, false⟩,[8, 156, 158, 45, 77, 12],⟨areaIndex (2,8,9),true,(212299/1000000)⟩⟩, .regular ⟨.polynomial 43,[162, 46],⟨areaIndex (2,3,4),true,(181243/250000)⟩⟩,
   .regular ⟨.polynomial 80,[163, 46],⟨areaIndex (2,3,5),true,(141877/200000)⟩⟩, .regular ⟨.polynomial 0,[46, 159],⟨areaIndex (2,4,9),true,(712383/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 191, 47],⟨areaIndex (0,2,8),true,(354921/1000000)⟩⟩, .regular ⟨.polynomial 81,[20, 191, 17],⟨areaIndex (0,2,9),true,(247287/500000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 191, 164],⟨areaIndex (0,4,9),true,(48557/125000)⟩⟩, .regular ⟨.polynomial 48,[14, 186, 177],⟨areaIndex (1,2,3),true,(8459/25000)⟩⟩,
   .regular ⟨.polynomial 82,[188, 12, 26],⟨areaIndex (1,3,5),true,(311867/500000)⟩⟩, .regular ⟨.polynomial 83,[188, 9, 64],⟨areaIndex (1,3,9),true,(442963/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[15, 59, 36],⟨areaIndex (1,4,9),true,(89041/125000)⟩⟩, .regular ⟨.polynomial 85,[15, 185, 55],⟨areaIndex (1,5,8),true,(453069/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(453069/1000000)⟩, ⟨areaIndex (1,4,9),true,(89041/125000)⟩, ⟨areaIndex (1,3,9),true,(442963/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(311867/500000)⟩, ⟨areaIndex (1,2,3),true,(8459/25000)⟩, ⟨areaIndex (0,4,9),true,(48557/125000)⟩,
   ⟨areaIndex (0,2,9),true,(247287/500000)⟩, ⟨areaIndex (0,2,8),true,(354921/1000000)⟩, ⟨areaIndex (2,4,9),true,(712383/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(141877/200000)⟩, ⟨areaIndex (2,3,4),true,(181243/250000)⟩, ⟨areaIndex (2,8,9),true,(212299/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 86,[156, 11, 170],⟨areaIndex (2,4,8),false,(240593/500000)⟩⟩, .regular ⟨.polynomial 87,[26, 25, 36],⟨areaIndex (2,5,9),true,(141303/250000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 77, 36, 12, 116],⟨areaIndex (1,2,4),true,(30199/100000)⟩⟩, .regular ⟨.polynomial 52,[7, 45, 0, 185, 162],⟨areaIndex (1,2,8),true,(160959/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 29, 38, 49, 118],⟨areaIndex (1,2,7),true,(149227/1000000)⟩⟩, .regular ⟨.polynomial 54,[42, 13, 10, 2, 166],⟨areaIndex (0,2,4),true,(23981/100000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 181, 207, 16, 39],⟨areaIndex (0,3,4),true,(37717/125000)⟩⟩, .regular ⟨.polynomial 56,[4, 182, 196, 17, 171],⟨areaIndex (2,4,5),true,(29263/250000)⟩⟩,
   .regular ⟨.polynomial 88,[0, 48, 16, 183, 167],⟨areaIndex (4,5,9),true,(49087/500000)⟩⟩, .regular ⟨.polynomial 89,[216, 18, 80, 43, 172],⟨areaIndex (0,2,5),true,(73331/500000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 185, 211, 19, 43],⟨areaIndex (0,3,5),true,(267729/1000000)⟩⟩, .regular ⟨.polynomial 90,[37, 31, 209, 42, 50],⟨areaIndex (0,4,7),false,(51241/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(51241/125000)⟩, ⟨areaIndex (0,3,5),true,(267729/1000000)⟩, ⟨areaIndex (0,2,5),true,(73331/500000)⟩,
   ⟨areaIndex (4,5,9),true,(49087/500000)⟩, ⟨areaIndex (2,4,5),true,(29263/250000)⟩, ⟨areaIndex (0,3,4),true,(37717/125000)⟩,
   ⟨areaIndex (0,2,4),true,(23981/100000)⟩, ⟨areaIndex (1,2,7),true,(149227/1000000)⟩, ⟨areaIndex (1,2,8),true,(160959/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(30199/100000)⟩, ⟨areaIndex (2,5,9),true,(141303/250000)⟩, ⟨areaIndex (2,4,8),false,(240593/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 91,[204, 47, 28, 51, 34],⟨areaIndex (1,7,9),true,(218331/1000000)⟩⟩, .regular ⟨.polynomial 92,[58, 51, 192, 52, 36],⟨areaIndex (2,7,9),true,(32363/125000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 187, 213, 196, 169],⟨areaIndex (0,3,8),true,(111599/500000)⟩⟩, .regular ⟨.polynomial 19,[197, 183, 26, 188, 170],⟨areaIndex (3,8,9),true,(15213/100000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 184, 3, 186, 36],⟨areaIndex (1,8,9),true,(20861/100000)⟩⟩, .regular ⟨.polynomial 93,[25, 224, 22, 51, 23, 206, 177],⟨areaIndex (0,2,4),true,(64061/250000)⟩⟩,
   .regular ⟨.polynomial 94,[10, 204, 50, 14, 197, 18, 31],⟨areaIndex (2,5,7),true,(119209/1000000)⟩⟩, .regular ⟨.polynomial 62,[205, 1, 218, 16, 71, 198, 18],⟨areaIndex (0,1,7),true,(86499/500000)⟩⟩,
   .regular ⟨.polynomial 95,[59, 2, 218, 30, 69, 199, 176],⟨areaIndex (0,3,7),true,(246193/1000000)⟩⟩, .regular ⟨.polynomial 96,[213, 29, 60, 18, 23, 200, 180],⟨areaIndex (1,7,9),true,(238899/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[59, 8, 27, 17, 73, 201, 183],⟨areaIndex (0,2,7),true,(152063/1000000)⟩⟩, .regular ⟨.polynomial 66,[202, 7, 61, 205, 31, 196, 37],⟨areaIndex (3,4,8),true,(285943/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(285943/1000000)⟩, ⟨areaIndex (0,2,7),true,(152063/1000000)⟩, ⟨areaIndex (1,7,9),true,(238899/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(246193/1000000)⟩, ⟨areaIndex (0,1,7),true,(86499/500000)⟩, ⟨areaIndex (2,5,7),true,(119209/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(64061/250000)⟩, ⟨areaIndex (1,8,9),true,(20861/100000)⟩, ⟨areaIndex (3,8,9),true,(15213/100000)⟩,
   ⟨areaIndex (0,3,8),true,(111599/500000)⟩, ⟨areaIndex (2,7,9),true,(32363/125000)⟩, ⟨areaIndex (1,7,9),true,(218331/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 98,[5, 8, 59, 206, 22, 197, 38],⟨areaIndex (3,5,8),true,(233777/1000000)⟩⟩, .regular ⟨.polynomial 99,[29, 57, 28, 204, 59, 56, 139],⟨areaIndex (1,4,7),true,(109393/500000)⟩⟩,
   .regular ⟨.polynomial 67,[232, 44, 15, 68, 16, 2, 140],⟨areaIndex (0,4,8),true,(109239/500000)⟩⟩, .regular ⟨.polynomial 68,[37, 226, 20, 82, 9, 200, 194],⟨areaIndex (4,7,8),true,(139219/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[37, 227, 17, 83, 18, 201, 195],⟨areaIndex (5,7,8),true,(6101/50000)⟩⟩, .regular ⟨.polynomial 25,[26, 197, 37, 215, 223, 1, 190],⟨areaIndex (2,7,8),true,(59979/500000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 228, 19, 16, 20, 69, 197],⟨areaIndex (5,7,9),true,(40917/200000)⟩⟩, .regular ⟨.polynomial 27,[41, 199, 210, 15, 76, 201, 54],⟨areaIndex (2,8,9),true,(228713/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 231, 218],⟨areaIndex (0,1,8),true,(179499/500000)⟩⟩, .regular ⟨.polynomial 70,[13, 231, 11],⟨areaIndex (0,1,9),true,(504897/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[11, 13, 79],⟨areaIndex (0,2,3),true,(696789/1000000)⟩⟩, .regular ⟨.polynomial 29,[202, 20, 217],⟨areaIndex (0,2,8),false,(583163/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(583163/1000000)⟩, ⟨areaIndex (0,2,3),true,(696789/1000000)⟩, ⟨areaIndex (0,1,9),true,(504897/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(179499/500000)⟩, ⟨areaIndex (2,8,9),true,(228713/1000000)⟩, ⟨areaIndex (5,7,9),true,(40917/200000)⟩,
   ⟨areaIndex (2,7,8),true,(59979/500000)⟩, ⟨areaIndex (5,7,8),true,(6101/50000)⟩, ⟨areaIndex (4,7,8),true,(139219/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(109239/500000)⟩, ⟨areaIndex (1,4,7),true,(109393/500000)⟩, ⟨areaIndex (3,5,8),true,(233777/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 101,[15, 24, 59],⟨areaIndex (0,3,4),false,(320887/500000)⟩⟩, .regular ⟨.polynomial 102,[25, 235, 57],⟨areaIndex (0,4,9),false,(365911/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 235, 208],⟨areaIndex (0,4,9),true,(202239/500000)⟩⟩, .regular ⟨.polynomial 32,[35, 230, 221],⟨areaIndex (1,2,3),true,(346959/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[37, 201, 48],⟨areaIndex (1,2,9),true,(3751/31250)⟩⟩, .regular ⟨.polynomial 104,[15, 19, 79],⟨areaIndex (1,4,9),true,(768807/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[58, 20, 11],⟨areaIndex (1,5,9),true,(347009/500000)⟩⟩, .regular ⟨.polynomial 34,[202, 200, 51],⟨areaIndex (3,4,9),false,(325771/500000)⟩⟩,
   .regular ⟨.polynomial 35,[226, 14, 217],⟨areaIndex (2,3,7),true,(152979/500000)⟩⟩, .regular ⟨.polynomial 35,[60, 15, 218],⟨areaIndex (2,3,8),false,(3043/15625)⟩⟩,
   .regular ⟨.polynomial 72,[0, 14, 30],⟨areaIndex (2,3,9),true,(186091/1000000)⟩⟩, .regular ⟨.polynomial 73,[226, 17, 19],⟨areaIndex (2,4,8),true,(352177/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(352177/1000000)⟩, ⟨areaIndex (2,3,9),true,(186091/1000000)⟩, ⟨areaIndex (2,3,8),false,(3043/15625)⟩,
   ⟨areaIndex (2,3,7),true,(152979/500000)⟩, ⟨areaIndex (3,4,9),false,(325771/500000)⟩, ⟨areaIndex (1,5,9),true,(347009/500000)⟩,
   ⟨areaIndex (1,4,9),true,(768807/1000000)⟩, ⟨areaIndex (1,2,9),true,(3751/31250)⟩, ⟨areaIndex (1,2,3),true,(346959/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(202239/500000)⟩, ⟨areaIndex (0,4,9),false,(365911/500000)⟩, ⟨areaIndex (0,3,4),false,(320887/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 74,[29, 18, 19],⟨areaIndex (2,5,8),true,(361187/1000000)⟩⟩, .regular ⟨.polynomial 105,[80, 88, 69],⟨areaIndex (3,4,9),true,(61721/250000)⟩⟩,
   .regular ⟨.polynomial 76,[223, 34, 218],⟨areaIndex (3,7,9),true,(33813/100000)⟩⟩, .regular ⟨.polynomial 37,[23, 221, 219],⟨areaIndex (4,7,9),true,(325219/1000000)⟩⟩,
   .support 77 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 65] ⟨areaIndex (0,1,4),true,(3923/25000)⟩, .support 78 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [74, 73] ⟨areaIndex (4,5,9),false,(332539/1000000)⟩,
   .support 79 ⟨areaIndex (4,7,9), areaIndex (4,5,9), areaIndex (5,7,9), (1023/1000)⟩ [2, 0] ⟨areaIndex (5,7,9),true,(109751/500000)⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (1,2,5),true,(346959/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[66],⟨areaIndex (2,4,5),false,(68757/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[224, 12, 36, 34, 258, 49, 232],⟨areaIndex (4,5,7),true,(1556/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[22, 28, 257, 35, 51, 68, 34],⟨areaIndex (3,4,7),true,(71841/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[23, 29, 258, 36, 48, 68, 34],⟨areaIndex (3,5,7),true,(4947/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(4947/15625)⟩, ⟨areaIndex (3,4,7),true,(71841/200000)⟩, ⟨areaIndex (4,5,7),true,(1556/15625)⟩,
   ⟨areaIndex (2,4,5),false,(68757/250000)⟩, ⟨areaIndex (1,2,5),true,(346959/1000000)⟩, ⟨areaIndex (5,7,9),true,(109751/500000)⟩,
   ⟨areaIndex (4,5,9),false,(332539/1000000)⟩, ⟨areaIndex (0,1,4),true,(3923/25000)⟩, ⟨areaIndex (4,7,9),true,(325219/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(33813/100000)⟩, ⟨areaIndex (3,4,9),true,(61721/250000)⟩, ⟨areaIndex (2,5,8),true,(361187/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 8,0,4, true⟩,[222, 44, 43, 251, 7, 53, 21],⟨areaIndex (0,4,8),true,(232533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[222, 9, 39, 35, 222],⟨areaIndex (1,4,7),false,(330223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[221, 3, 241, 17, 27, 44],⟨areaIndex (0,2,7),true,(4117/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[222, 4, 242, 18, 16, 71],⟨areaIndex (2,7,9),true,(270553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[223, 5, 243, 19, 223],⟨areaIndex (3,4,7),false,(235307/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[224, 6, 244, 20, 221, 15],⟨areaIndex (4,7,9),false,(399243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[225, 42, 18, 248, 180, 241],⟨areaIndex (3,5,8),false,(108179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[181, 7, 48, 22, 27, 11],⟨areaIndex (1,2,7),true,(162641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[224, 16, 4, 247, 12, 257, 25],⟨areaIndex (1,5,7),true,(275011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[225, 17, 5, 248, 225],⟨areaIndex (2,7,9),false,(184133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,3,9, false⟩,[226, 18, 6, 249, 227, 26],⟨areaIndex (3,7,9),false,(1019/2000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[0, 239, 55, 244, 31, 3, 30],⟨areaIndex (1,2,8),true,(6967/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(6967/40000)⟩, ⟨areaIndex (3,7,9),false,(1019/2000)⟩, ⟨areaIndex (2,7,9),false,(184133/500000)⟩,
   ⟨areaIndex (1,5,7),true,(275011/1000000)⟩, ⟨areaIndex (1,2,7),true,(162641/1000000)⟩, ⟨areaIndex (3,5,8),false,(108179/250000)⟩,
   ⟨areaIndex (4,7,9),false,(399243/1000000)⟩, ⟨areaIndex (3,4,7),false,(235307/500000)⟩, ⟨areaIndex (2,7,9),true,(270553/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4117/25000)⟩, ⟨areaIndex (1,4,7),false,(330223/1000000)⟩, ⟨areaIndex (0,4,8),true,(232533/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,1,4, false⟩,[6, 240, 242, 44, 10, 233],⟨areaIndex (1,4,8),false,(554607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, false⟩,[7, 241, 243, 45, 31, 51],⟨areaIndex (1,8,9),true,(46947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,7, false⟩,[8, 242, 244, 46, 253, 4],⟨areaIndex (2,7,8),false,(35007/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,9, false⟩,[9, 243, 245, 47, 83, 11],⟨areaIndex (2,8,9),true,(45793/200000)⟩⟩,
   .regular ⟨.polynomial 0,[46, 244],⟨areaIndex (2,4,9),true,(11247/15625)⟩⟩, .regular ⟨.polynomial 46,[14, 276, 47],⟨areaIndex (0,2,8),true,(188819/500000)⟩⟩,
   .regular ⟨.polynomial 81,[15, 276, 14],⟨areaIndex (0,2,9),true,(528233/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 276, 249],⟨areaIndex (0,4,9),true,(418533/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 271, 262],⟨areaIndex (1,2,3),true,(14407/40000)⟩⟩, .regular ⟨.polynomial 106,[273, 55, 22],⟨areaIndex (1,3,4),true,(670991/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[274, 13, 22],⟨areaIndex (1,3,5),true,(684619/1000000)⟩⟩, .regular ⟨.polynomial 83,[274, 9, 67],⟨areaIndex (1,3,9),true,(95973/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(95973/200000)⟩, ⟨areaIndex (1,3,5),true,(684619/1000000)⟩, ⟨areaIndex (1,3,4),true,(670991/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(14407/40000)⟩, ⟨areaIndex (0,4,9),true,(418533/1000000)⟩, ⟨areaIndex (0,2,9),true,(528233/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(188819/500000)⟩, ⟨areaIndex (2,4,9),true,(11247/15625)⟩, ⟨areaIndex (2,8,9),true,(45793/200000)⟩,
   ⟨areaIndex (2,7,8),false,(35007/200000)⟩, ⟨areaIndex (1,8,9),true,(46947/200000)⟩, ⟨areaIndex (1,4,8),false,(554607/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 84,[58, 62, 32],⟨areaIndex (1,4,9),true,(97863/125000)⟩⟩, .regular ⟨.polynomial 85,[16, 271, 56],⟨areaIndex (1,5,8),true,(490031/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[41, 265, 27],⟨areaIndex (2,3,4),true,(758163/1000000)⟩⟩, .regular ⟨.polynomial 87,[68, 23, 32],⟨areaIndex (2,5,9),true,(38079/62500)⟩⟩,
   .regular ⟨.polynomial 51,[7, 80, 32, 1, 202],⟨areaIndex (1,2,4),true,(67301/200000)⟩⟩, .regular ⟨.polynomial 53,[8, 70, 33, 44, 203],⟨areaIndex (1,2,7),true,(82189/500000)⟩⟩,
   .regular ⟨.polynomial 54,[37, 13, 10, 1, 251],⟨areaIndex (0,2,4),true,(283773/1000000)⟩⟩, .regular ⟨.polynomial 107,[38, 82, 292, 6, 53],⟨areaIndex (1,4,5),true,(60271/500000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 267, 293, 5, 35],⟨areaIndex (0,3,4),true,(352327/1000000)⟩⟩, .regular ⟨.polynomial 55,[2, 268, 294, 6, 56],⟨areaIndex (2,4,5),true,(150987/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[49, 42, 273, 43, 29],⟨areaIndex (2,7,9),true,(69563/250000)⟩⟩, .regular ⟨.polynomial 16,[17, 268, 294, 277, 20],⟨areaIndex (0,3,8),true,(12503/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(12503/50000)⟩, ⟨areaIndex (2,7,9),true,(69563/250000)⟩, ⟨areaIndex (2,4,5),true,(150987/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(352327/1000000)⟩, ⟨areaIndex (1,4,5),true,(60271/500000)⟩, ⟨areaIndex (0,2,4),true,(283773/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(82189/500000)⟩, ⟨areaIndex (1,2,4),true,(67301/200000)⟩, ⟨areaIndex (2,5,9),true,(38079/62500)⟩,
   ⟨areaIndex (2,3,4),true,(758163/1000000)⟩, ⟨areaIndex (1,5,8),true,(490031/1000000)⟩, ⟨areaIndex (1,4,9),true,(97863/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 108,[287, 47, 10, 278, 29],⟨areaIndex (1,2,8),true,(36589/200000)⟩⟩, .regular ⟨.polynomial 19,[279, 265, 21, 270, 22],⟨areaIndex (3,8,9),true,(171067/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[21, 305, 18, 42, 19, 6, 258],⟨areaIndex (0,2,4),true,(288159/1000000)⟩⟩, .regular ⟨.polynomial 94,[5, 285, 41, 2, 278, 13, 26],⟨areaIndex (2,5,7),true,(140339/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[292, 12, 49, 44, 16, 0, 214],⟨areaIndex (1,7,9),true,(133033/500000)⟩⟩, .regular ⟨.polynomial 97,[48, 6, 21, 11, 67, 280, 262],⟨areaIndex (0,2,7),true,(713/4000)⟩⟩,
   .regular ⟨.polynomial 66,[281, 4, 50, 284, 25, 275, 32],⟨areaIndex (3,4,8),true,(153553/500000)⟩⟩, .regular ⟨.polynomial 99,[22, 45, 20, 282, 47, 44, 217],⟨areaIndex (1,4,7),true,(247151/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[17, 303, 11, 74, 5, 277, 271],⟨areaIndex (4,7,8),true,(15519/100000)⟩⟩, .regular ⟨.polynomial 25,[16, 273, 28, 291, 64, 0, 266],⟨areaIndex (2,7,8),true,(130671/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[24, 274, 2, 8, 298, 276, 41],⟨areaIndex (1,8,9),true,(120407/500000)⟩⟩, .regular ⟨.polynomial 29,[274, 11, 289],⟨areaIndex (0,2,8),false,(556301/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(556301/1000000)⟩, ⟨areaIndex (1,8,9),true,(120407/500000)⟩, ⟨areaIndex (2,7,8),true,(130671/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(15519/100000)⟩, ⟨areaIndex (1,4,7),true,(247151/1000000)⟩, ⟨areaIndex (3,4,8),true,(153553/500000)⟩,
   ⟨areaIndex (0,2,7),true,(713/4000)⟩, ⟨areaIndex (1,7,9),true,(133033/500000)⟩, ⟨areaIndex (2,5,7),true,(140339/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(288159/1000000)⟩, ⟨areaIndex (3,8,9),true,(171067/1000000)⟩, ⟨areaIndex (1,2,8),true,(36589/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 111,[4, 294, 3],⟨areaIndex (1,4,8),true,(495341/1000000)⟩⟩, .regular ⟨.polynomial 112,[0, 270, 2],⟨areaIndex (4,8,9),false,(79093/500000)⟩⟩,
   .regular ⟨.polynomial 35,[292, 4, 283],⟨areaIndex (2,3,7),true,(316671/1000000)⟩⟩, .regular ⟨.polynomial 75,[8, 13, 1],⟨areaIndex (3,4,9),true,(319987/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 282, 280],⟨areaIndex (4,7,9),true,(34119/100000)⟩⟩, .regular ⟨.polynomial 42,[19],⟨areaIndex (2,3,4),false,(849013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[6, 8, 313, 12, 21, 27, 11],⟨areaIndex (3,4,7),true,(393133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[276, 2, 14, 11, 276],⟨areaIndex (1,7,9),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[2, 1, 295, 5, 272, 4],⟨areaIndex (4,7,9),false,(74387/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, false⟩,[0, 285, 287, 12, 13, 1],⟨areaIndex (1,7,8),false,(3647/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(3647/40000)⟩, ⟨areaIndex (4,7,9),false,(74387/200000)⟩, ⟨areaIndex (1,7,9),false,(153/500)⟩,
   ⟨areaIndex (3,4,7),true,(393133/1000000)⟩, ⟨areaIndex (2,3,4),false,(849013/1000000)⟩, ⟨areaIndex (4,7,9),true,(34119/100000)⟩,
   ⟨areaIndex (3,4,9),true,(319987/1000000)⟩, ⟨areaIndex (2,3,7),true,(316671/1000000)⟩, ⟨areaIndex (4,8,9),false,(79093/500000)⟩,
   ⟨areaIndex (1,4,8),true,(495341/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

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
  exact false_of_endpoints (l := 304) (u := 0)
    (index := areaIndex (1,7,8)) (low := (93/1000))
    (high := (3647/40000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmpmpStage0
