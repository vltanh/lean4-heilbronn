module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmmmpStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(212338999/250000000)⟩, ⟨areaIndex (2,4,9),false,(786484347663/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,5,9),false,(957212648337/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(88717/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(20127814089/200000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(29530330753/200000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212338999/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (786484347663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20127814089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (29530330753/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 2 0 3 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 5 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,3,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,7,9)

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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,1,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,3) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,3,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 3 4 5 7 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 4 0 3 7 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 7 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 9 2 3 7 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 8 0 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 4 0 1 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,1,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,2,3) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,1,3,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,1,3,4,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 1 3 2 4 5 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 5 0 1 3 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,5) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 8 0 1 4 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,5,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,5,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 5 1 3 7 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 7 0 1 3 4

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 4 1 2 3 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 3 0 5 7 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,2,3,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 29, 25],⟨areaIndex (3,4,7),false,(124393/250000)⟩⟩, .regular ⟨.polynomial 1,[47, 44, 46, 45, 11],⟨areaIndex (0,3,5),true,(105227/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 33, 50, 41, 14],⟨areaIndex (1,2,4),true,(1837/15625)⟩⟩, .regular ⟨.polynomial 3,[56, 33, 50, 42, 15],⟨areaIndex (1,2,5),true,(50307/500000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 29, 52, 33, 8],⟨areaIndex (0,2,7),true,(30399/250000)⟩⟩, .regular ⟨.polynomial 5,[35, 30, 34, 31, 9],⟨areaIndex (2,5,7),true,(108123/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 34, 55, 41, 15],⟨areaIndex (0,3,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 29, 5, 38, 10],⟨areaIndex (0,3,4),true,(142499/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 30, 45, 39, 11],⟨areaIndex (1,3,4),true,(86439/250000)⟩⟩, .regular ⟨.polynomial 9,[0, 37, 44, 40, 18],⟨areaIndex (3,4,8),true,(139333/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 38, 45, 40, 19],⟨areaIndex (3,5,8),true,(76221/500000)⟩⟩, .regular ⟨.polynomial 11,[40, 28, 36, 31, 10],⟨areaIndex (2,7,9),true,(52147/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(52147/500000)⟩, ⟨areaIndex (3,5,8),true,(76221/500000)⟩, ⟨areaIndex (3,4,8),true,(139333/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(86439/250000)⟩, ⟨areaIndex (0,3,4),true,(142499/1000000)⟩, ⟨areaIndex (0,3,8),true,(130387/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(108123/1000000)⟩, ⟨areaIndex (0,2,7),true,(30399/250000)⟩, ⟨areaIndex (1,2,5),true,(50307/500000)⟩,
   ⟨areaIndex (1,2,4),true,(1837/15625)⟩, ⟨areaIndex (0,3,5),true,(105227/1000000)⟩, ⟨areaIndex (3,4,7),false,(124393/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 50, 31, 65, 52, 51, 23],⟨areaIndex (1,2,8),true,(31319/250000)⟩⟩, .regular ⟨.polynomial 13,[62, 47, 44, 64, 5, 9, 19],⟨areaIndex (0,2,4),true,(153717/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 56, 6, 38, 0, 35, 26],⟨areaIndex (4,7,8),true,(20479/200000)⟩⟩, .regular ⟨.polynomial 15,[46, 29, 37, 3, 41, 35, 18],⟨areaIndex (4,7,9),true,(107437/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 9, 44],⟨areaIndex (0,2,8),false,(337987/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 59, 41],⟨areaIndex (0,2,8),true,(76899/250000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 29, 37],⟨areaIndex (0,8,9),false,(2819/5000)⟩⟩, .regular ⟨.polynomial 19,[6, 54, 47],⟨areaIndex (1,2,3),true,(77819/250000)⟩⟩,
   .regular ⟨.polynomial 20,[45, 44, 5],⟨areaIndex (2,4,8),true,(57679/200000)⟩⟩, .regular ⟨.polynomial 21,[46, 9, 5],⟨areaIndex (2,4,9),true,(304731/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(77819/250000)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(77819/250000)⟩, ⟨areaIndex (2,4,9),true,(304731/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(57679/200000)⟩, ⟨areaIndex (1,2,3),true,(77819/250000)⟩, ⟨areaIndex (0,8,9),false,(2819/5000)⟩,
   ⟨areaIndex (0,2,8),true,(76899/250000)⟩, ⟨areaIndex (0,2,8),false,(337987/500000)⟩, ⟨areaIndex (4,7,9),true,(107437/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20479/200000)⟩, ⟨areaIndex (0,2,4),true,(153717/1000000)⟩, ⟨areaIndex (1,2,8),true,(31319/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[55],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[37, 53, 18, 7, 69, 51, 47],⟨areaIndex (4,5,8),true,(18967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[9, 50, 68, 21, 18, 57, 16],⟨areaIndex (3,4,7),true,(216079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[10, 51, 69, 22, 25, 57, 16],⟨areaIndex (3,5,7),true,(194723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[11, 52, 70, 23, 72, 54, 2],⟨areaIndex (4,5,7),true,(95071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[40, 48, 69, 22, 82, 9, 67],⟨areaIndex (1,2,8),true,(85181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[11, 43, 71, 72, 23, 75],⟨areaIndex (0,3,7),true,(8499/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,2, true⟩,[40, 59, 66, 1, 84, 43],⟨areaIndex (0,2,8),false,(32293/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,1,4, false⟩,[41, 60, 67, 2, 40, 39],⟨areaIndex (1,4,8),false,(94833/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,4, false⟩,[42, 61, 68, 3, 30, 37],⟨areaIndex (2,4,8),false,(310381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[43, 62, 69, 4, 11, 10],⟨areaIndex (2,5,8),false,(622201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[44, 63, 70, 5, 69, 61, 57],⟨areaIndex (4,5,8),true,(12049/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12049/125000)⟩, ⟨areaIndex (2,5,8),false,(622201/1000000)⟩, ⟨areaIndex (2,4,8),false,(310381/500000)⟩,
   ⟨areaIndex (1,4,8),false,(94833/125000)⟩, ⟨areaIndex (0,2,8),false,(32293/50000)⟩, ⟨areaIndex (0,3,7),true,(8499/62500)⟩,
   ⟨areaIndex (1,2,8),true,(85181/500000)⟩, ⟨areaIndex (4,5,7),true,(95071/1000000)⟩, ⟨areaIndex (3,5,7),true,(194723/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(216079/1000000)⟩, ⟨areaIndex (4,5,8),true,(18967/200000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 21, 68, 69, 74, 14, 59],⟨areaIndex (2,7,9),true,(59477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[41, 10, 62, 66, 14, 74, 71],⟨areaIndex (1,5,7),true,(192893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[42, 11, 63, 67, 42],⟨areaIndex (2,3,7),false,(560493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[0, 60, 63, 67, 70, 12],⟨areaIndex (3,4,8),true,(30201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[42, 24, 3, 65, 87, 84, 83],⟨areaIndex (0,5,7),true,(57497/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 56, 65, 35, 94, 92, 91],⟨areaIndex (0,1,7),true,(62661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[43, 56, 5, 36, 21, 6, 58],⟨areaIndex (4,7,8),true,(114869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[43, 59, 62, 3, 15, 14, 57],⟨areaIndex (5,7,8),true,(26727/250000)⟩⟩,
   .regular ⟨.polynomial 25,[65, 1],⟨areaIndex (2,3,4),true,(714719/1000000)⟩⟩, .regular ⟨.polynomial 26,[66, 1],⟨areaIndex (2,3,5),true,(353379/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 15, 82],⟨areaIndex (0,1,3),true,(177153/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 89, 79],⟨areaIndex (0,1,8),true,(155661/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(155661/500000)⟩, ⟨areaIndex (0,1,3),true,(177153/500000)⟩, ⟨areaIndex (2,3,5),true,(353379/500000)⟩,
   ⟨areaIndex (2,3,4),true,(714719/1000000)⟩, ⟨areaIndex (5,7,8),true,(26727/250000)⟩, ⟨areaIndex (4,7,8),true,(114869/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(62661/500000)⟩, ⟨areaIndex (0,5,7),true,(57497/500000)⟩, ⟨areaIndex (3,4,8),true,(30201/200000)⟩,
   ⟨areaIndex (2,3,7),false,(560493/1000000)⟩, ⟨areaIndex (1,5,7),true,(192893/1000000)⟩, ⟨areaIndex (2,7,9),true,(59477/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[7, 89, 62],⟨areaIndex (0,5,9),true,(150497/500000)⟩⟩, .regular ⟨.polynomial 30,[19, 84, 77],⟨areaIndex (1,2,3),true,(178181/500000)⟩⟩,
   .regular ⟨.polynomial 31,[86, 12, 22],⟨areaIndex (1,3,5),true,(60077/125000)⟩⟩, .regular ⟨.polynomial 32,[76, 14, 35],⟨areaIndex (2,4,9),true,(319391/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[46, 15, 66],⟨areaIndex (2,5,9),true,(320077/1000000)⟩⟩, .regular ⟨.polynomial 34,[102, 79, 100, 8, 29],⟨areaIndex (0,2,4),true,(15413/100000)⟩⟩,
   .regular ⟨.polynomial 4,[103, 79, 0, 83, 58],⟨areaIndex (0,2,7),true,(4947/40000)⟩⟩, .regular ⟨.polynomial 35,[5, 81, 32, 10, 31],⟨areaIndex (1,2,4),true,(717/2500)⟩⟩,
   .regular ⟨.polynomial 6,[9, 84, 105, 91, 65],⟨areaIndex (0,3,8),true,(140479/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 85, 92, 11, 66],⟨areaIndex (3,5,8),true,(79557/500000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 79, 86, 31, 19],⟨areaIndex (3,4,8),true,(77221/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 81, 103, 14, 34],⟨areaIndex (0,3,4),true,(264061/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(264061/1000000)⟩, ⟨areaIndex (3,4,8),true,(77221/500000)⟩, ⟨areaIndex (3,5,8),true,(79557/500000)⟩,
   ⟨areaIndex (0,3,8),true,(140479/1000000)⟩, ⟨areaIndex (1,2,4),true,(717/2500)⟩, ⟨areaIndex (0,2,7),true,(4947/40000)⟩,
   ⟨areaIndex (0,2,4),true,(15413/100000)⟩, ⟨areaIndex (2,5,9),true,(320077/1000000)⟩, ⟨areaIndex (2,4,9),true,(319391/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(60077/125000)⟩, ⟨areaIndex (1,2,3),true,(178181/500000)⟩, ⟨areaIndex (0,5,9),true,(150497/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[4, 82, 94, 15, 67],⟨areaIndex (2,4,5),true,(114261/1000000)⟩⟩, .regular ⟨.polynomial 39,[112, 8, 12, 38, 66],⟨areaIndex (0,2,5),true,(128977/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 84, 106, 16, 37],⟨areaIndex (0,3,5),true,(253997/1000000)⟩⟩, .regular ⟨.polynomial 13,[112, 97, 18, 114, 3, 40, 69],⟨areaIndex (0,2,4),true,(44839/200000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 91, 78, 19, 82, 93, 40],⟨areaIndex (4,7,9),true,(111639/1000000)⟩⟩, .regular ⟨.polynomial 42,[86, 1, 107, 20, 8, 90, 31],⟨areaIndex (0,3,7),true,(16171/100000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 37, 15, 91, 43, 39, 42],⟨areaIndex (1,4,7),true,(16079/100000)⟩⟩, .regular ⟨.polynomial 44,[96, 83, 88, 15, 95, 2, 67],⟨areaIndex (2,7,8),true,(23787/250000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 110, 8, 0, 4, 89, 80],⟨areaIndex (4,7,8),true,(62513/500000)⟩⟩, .regular ⟨.polynomial 45,[23, 111, 6, 1, 7, 90, 81],⟨areaIndex (5,7,8),true,(28323/250000)⟩⟩,
   .regular ⟨.polynomial 15,[25, 84, 92, 33, 9, 90, 46],⟨areaIndex (4,7,9),true,(30157/250000)⟩⟩, .regular ⟨.polynomial 46,[99, 3, 92],⟨areaIndex (2,3,7),true,(70287/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(70287/250000)⟩, ⟨areaIndex (4,7,9),true,(30157/250000)⟩, ⟨areaIndex (5,7,8),true,(28323/250000)⟩,
   ⟨areaIndex (4,7,8),true,(62513/500000)⟩, ⟨areaIndex (2,7,8),true,(23787/250000)⟩, ⟨areaIndex (1,4,7),true,(16079/100000)⟩,
   ⟨areaIndex (0,3,7),true,(16171/100000)⟩, ⟨areaIndex (4,7,9),true,(111639/1000000)⟩, ⟨areaIndex (0,2,4),true,(44839/200000)⟩,
   ⟨areaIndex (0,3,5),true,(253997/1000000)⟩, ⟨areaIndex (0,2,5),true,(128977/1000000)⟩, ⟨areaIndex (2,4,5),true,(114261/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[97, 35, 1],⟨areaIndex (2,4,9),true,(166291/500000)⟩⟩, .regular ⟨.polynomial 22,[23],⟨areaIndex (1,2,5),true,(178181/500000)⟩⟩,
   .regular ⟨.polynomial 24,[29],⟨areaIndex (2,4,5),false,(285281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[87, 3, 9, 20, 119, 14, 97],⟨areaIndex (4,5,7),true,(48411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[44, 8, 118, 21, 16, 31, 17],⟨areaIndex (3,4,7),true,(251267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[45, 9, 119, 22, 14, 31, 19],⟨areaIndex (3,5,7),true,(251949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[89, 97, 118, 21, 131, 28, 116],⟨areaIndex (1,2,8),true,(93171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,4, false⟩,[88, 107, 114, 0, 23, 83],⟨areaIndex (2,4,8),false,(149521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[89, 108, 115, 1, 6, 56],⟨areaIndex (2,5,8),false,(616159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[48, 12, 113, 14, 119, 8, 104],⟨areaIndex (2,7,9),true,(1912/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[86, 5, 107, 10, 131, 18],⟨areaIndex (0,2,7),true,(146709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[87, 6, 108, 11, 9, 32, 117],⟨areaIndex (1,5,7),true,(109101/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(109101/500000)⟩, ⟨areaIndex (0,2,7),true,(146709/1000000)⟩, ⟨areaIndex (2,7,9),true,(1912/15625)⟩,
   ⟨areaIndex (2,5,8),false,(616159/1000000)⟩, ⟨areaIndex (2,4,8),false,(149521/250000)⟩, ⟨areaIndex (1,2,8),true,(93171/500000)⟩,
   ⟨areaIndex (3,5,7),true,(251949/1000000)⟩, ⟨areaIndex (3,4,7),true,(251267/1000000)⟩, ⟨areaIndex (4,5,7),true,(48411/500000)⟩,
   ⟨areaIndex (2,4,5),false,(285281/1000000)⟩, ⟨areaIndex (1,2,5),true,(178181/500000)⟩, ⟨areaIndex (2,4,9),true,(166291/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[88, 7, 109, 12, 88],⟨areaIndex (2,3,7),false,(105061/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[89, 8, 110, 13, 39, 24],⟨areaIndex (2,5,7),true,(112529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[1, 107, 18, 114, 135, 20],⟨areaIndex (0,3,8),true,(75747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[2, 108, 19, 115, 42, 10],⟨areaIndex (3,4,8),true,(85509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 18, 20, 2, 141, 139, 40],⟨areaIndex (0,1,7),true,(16609/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[89, 105, 108, 1, 11, 13, 103],⟨areaIndex (5,7,8),true,(28703/250000)⟩⟩,
   .regular ⟨.polynomial 25,[111, 21],⟨areaIndex (2,3,4),true,(181219/250000)⟩⟩, .regular ⟨.polynomial 26,[112, 1],⟨areaIndex (2,3,5),true,(357331/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 134, 124],⟨areaIndex (0,1,8),true,(39859/125000)⟩⟩, .regular ⟨.polynomial 30,[14, 128, 121],⟨areaIndex (1,2,3),true,(186171/500000)⟩⟩,
   .regular ⟨.polynomial 31,[130, 10, 16],⟨areaIndex (1,3,5),true,(563151/1000000)⟩⟩, .regular ⟨.polynomial 32,[120, 13, 24],⟨areaIndex (2,4,9),true,(83999/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(83999/250000)⟩, ⟨areaIndex (1,3,5),true,(563151/1000000)⟩, ⟨areaIndex (1,2,3),true,(186171/500000)⟩,
   ⟨areaIndex (0,1,8),true,(39859/125000)⟩, ⟨areaIndex (2,3,5),true,(357331/500000)⟩, ⟨areaIndex (2,3,4),true,(181219/250000)⟩,
   ⟨areaIndex (5,7,8),true,(28703/250000)⟩, ⟨areaIndex (0,1,7),true,(16609/125000)⟩, ⟨areaIndex (3,4,8),true,(85509/500000)⟩,
   ⟨areaIndex (0,3,8),true,(75747/500000)⟩, ⟨areaIndex (2,5,7),true,(112529/1000000)⟩, ⟨areaIndex (2,3,7),false,(105061/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[2, 35, 22, 5, 72],⟨areaIndex (1,2,4),true,(331711/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 125, 132, 5, 106],⟨areaIndex (3,5,8),true,(85617/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 119, 126, 21, 13],⟨areaIndex (3,4,8),true,(10801/62500)⟩⟩, .regular ⟨.polynomial 37,[35, 121, 143, 8, 24],⟨areaIndex (0,3,4),true,(309391/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 122, 134, 9, 107],⟨areaIndex (2,4,5),true,(120131/1000000)⟩⟩, .regular ⟨.polynomial 47,[152, 9, 38, 27, 107],⟨areaIndex (0,2,5),true,(19817/125000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 124, 146, 10, 27],⟨areaIndex (0,3,5),true,(284657/1000000)⟩⟩, .regular ⟨.polynomial 13,[152, 137, 12, 154, 3, 29, 109],⟨areaIndex (0,2,4),true,(126743/500000)⟩⟩,
   .regular ⟨.polynomial 48,[136, 0, 146, 7, 11, 129, 24],⟨areaIndex (0,1,7),true,(140579/1000000)⟩⟩, .regular ⟨.polynomial 42,[126, 1, 147, 14, 18, 130, 25],⟨areaIndex (0,3,7),true,(21961/125000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 122, 127, 10, 134, 35, 106],⟨areaIndex (2,7,8),true,(19773/200000)⟩⟩, .regular ⟨.polynomial 14,[16, 149, 7, 0, 3, 128, 119],⟨areaIndex (4,7,8),true,(135179/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(135179/1000000)⟩, ⟨areaIndex (2,7,8),true,(19773/200000)⟩, ⟨areaIndex (0,3,7),true,(21961/125000)⟩,
   ⟨areaIndex (0,1,7),true,(140579/1000000)⟩, ⟨areaIndex (0,2,4),true,(126743/500000)⟩, ⟨areaIndex (0,3,5),true,(284657/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(19817/125000)⟩, ⟨areaIndex (2,4,5),true,(120131/1000000)⟩, ⟨areaIndex (0,3,4),true,(309391/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(10801/62500)⟩, ⟨areaIndex (3,5,8),true,(85617/500000)⟩, ⟨areaIndex (1,2,4),true,(331711/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 45,[16, 150, 5, 1, 6, 129, 120],⟨areaIndex (5,7,8),true,(60793/500000)⟩⟩, .regular ⟨.polynomial 49,[4, 151, 141],⟨areaIndex (0,1,8),true,(326579/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[138, 3, 131],⟨areaIndex (2,3,7),true,(56973/200000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(186171/500000)⟩⟩,
   .regular ⟨.polynomial 24,[21],⟨areaIndex (2,4,5),false,(68781/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[81, 6, 155, 30, 13, 22, 14],⟨areaIndex (3,4,7),true,(54643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[82, 7, 156, 31, 11, 22, 16],⟨areaIndex (3,5,7),true,(133423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[126, 134, 155, 28, 168, 21, 153],⟨areaIndex (1,2,8),true,(96003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,4, false⟩,[125, 144, 151, 0, 19, 120],⟨areaIndex (2,4,8),false,(118413/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[121, 3, 142, 6, 166, 13],⟨areaIndex (0,2,7),true,(78631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[122, 4, 143, 7, 130, 18],⟨areaIndex (0,3,7),false,(407197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[123, 5, 144, 8, 7, 24, 153],⟨areaIndex (1,5,7),true,(238377/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(238377/1000000)⟩, ⟨areaIndex (0,3,7),false,(407197/1000000)⟩, ⟨areaIndex (0,2,7),true,(78631/500000)⟩,
   ⟨areaIndex (2,4,8),false,(118413/200000)⟩, ⟨areaIndex (1,2,8),true,(96003/500000)⟩, ⟨areaIndex (3,5,7),true,(133423/500000)⟩,
   ⟨areaIndex (3,4,7),true,(54643/200000)⟩, ⟨areaIndex (2,4,5),false,(68781/250000)⟩, ⟨areaIndex (1,2,5),true,(186171/500000)⟩,
   ⟨areaIndex (2,3,7),true,(56973/200000)⟩, ⟨areaIndex (0,1,8),true,(326579/1000000)⟩, ⟨areaIndex (5,7,8),true,(60793/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[124, 6, 145, 9, 124],⟨areaIndex (2,3,7),false,(503357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 142, 14, 149, 170, 15],⟨areaIndex (0,3,8),true,(160683/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[143, 14],⟨areaIndex (2,3,4),true,(735029/1000000)⟩⟩, .regular ⟨.polynomial 26,[144, 14],⟨areaIndex (2,3,5),true,(180359/250000)⟩⟩,
   .regular ⟨.polynomial 50,[136, 2, 152],⟨areaIndex (0,2,8),false,(322839/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 160, 153],⟨areaIndex (1,2,3),true,(189003/500000)⟩⟩,
   .regular ⟨.polynomial 31,[162, 6, 11],⟨areaIndex (1,3,5),true,(598223/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 26, 15, 4, 103],⟨areaIndex (1,2,4),true,(35181/100000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 149, 156, 14, 7],⟨areaIndex (3,4,8),true,(93141/500000)⟩⟩, .regular ⟨.polynomial 51,[5, 150, 157, 14, 8],⟨areaIndex (3,5,8),true,(91297/500000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 152, 174, 7, 17],⟨areaIndex (0,3,4),true,(334147/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 153, 165, 8, 138],⟨areaIndex (2,4,5),true,(123421/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(123421/1000000)⟩, ⟨areaIndex (0,3,4),true,(334147/1000000)⟩, ⟨areaIndex (3,5,8),true,(91297/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93141/500000)⟩, ⟨areaIndex (1,2,4),true,(35181/100000)⟩, ⟨areaIndex (1,3,5),true,(598223/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(189003/500000)⟩, ⟨areaIndex (0,2,8),false,(322839/500000)⟩, ⟨areaIndex (2,3,5),true,(180359/250000)⟩,
   ⟨areaIndex (2,3,4),true,(735029/1000000)⟩, ⟨areaIndex (0,3,8),true,(160683/1000000)⟩, ⟨areaIndex (2,3,7),false,(503357/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[183, 8, 29, 20, 138],⟨areaIndex (0,2,5),true,(437/2500)⟩⟩, .regular ⟨.polynomial 40,[0, 155, 177, 9, 20],⟨areaIndex (0,3,5),true,(151477/500000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 155, 176, 23, 15],⟨areaIndex (2,7,8),true,(100977/1000000)⟩⟩, .regular ⟨.polynomial 13,[184, 169, 12, 186, 4, 23, 141],⟨areaIndex (0,2,4),true,(134371/500000)⟩⟩,
   .regular ⟨.polynomial 48,[168, 0, 178, 8, 26, 161, 19],⟨areaIndex (0,1,7),true,(37193/250000)⟩⟩, .regular ⟨.polynomial 42,[158, 1, 179, 14, 15, 162, 20],⟨areaIndex (0,3,7),true,(182909/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 180, 7, 3, 2, 159, 150],⟨areaIndex (4,7,8),true,(141313/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 181, 5, 4, 6, 160, 151],⟨areaIndex (5,7,8),true,(126691/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 182, 172],⟨areaIndex (0,1,8),true,(83693/250000)⟩⟩, .regular ⟨.polynomial 46,[169, 6, 162],⟨areaIndex (2,3,7),true,(286977/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16],⟨areaIndex (1,2,5),true,(189003/500000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (2,4,5),false,(264971/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(264971/1000000)⟩, ⟨areaIndex (1,2,5),true,(189003/500000)⟩, ⟨areaIndex (2,3,7),true,(286977/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(83693/250000)⟩, ⟨areaIndex (5,7,8),true,(126691/1000000)⟩, ⟨areaIndex (4,7,8),true,(141313/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(182909/1000000)⟩, ⟨areaIndex (0,1,7),true,(37193/250000)⟩, ⟨areaIndex (0,2,4),true,(134371/500000)⟩,
   ⟨areaIndex (2,7,8),true,(100977/1000000)⟩, ⟨areaIndex (0,3,5),true,(151477/500000)⟩, ⟨areaIndex (0,2,5),true,(437/2500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[156, 2, 6, 26, 156],⟨areaIndex (0,2,7),false,(17179/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[20, 10, 187, 27, 14, 22, 16],⟨areaIndex (3,4,7),true,(57689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[21, 11, 188, 28, 12, 22, 16],⟨areaIndex (3,5,7),true,(69757/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[158, 166, 187, 25, 200, 21, 185],⟨areaIndex (1,2,8),true,(194013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[152, 2, 173, 6, 197, 12],⟨areaIndex (0,2,7),true,(162913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[153, 3, 174, 7, 161, 18],⟨areaIndex (0,3,7),false,(99023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[154, 4, 175, 8, 7, 23, 184],⟨areaIndex (1,5,7),true,(124339/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[155, 5, 176, 9, 155],⟨areaIndex (2,3,7),false,(488127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,2, true⟩,[0, 173, 17, 180, 164, 7],⟨areaIndex (0,2,8),false,(638487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[1, 174, 18, 181, 202, 15],⟨areaIndex (0,3,8),true,(5221/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[2, 175, 19, 182, 31, 8],⟨areaIndex (3,4,8),true,(48749/250000)⟩⟩, .regular ⟨.polynomial 25,[176, 16],⟨areaIndex (2,3,4),true,(741163/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(741163/1000000)⟩, ⟨areaIndex (3,4,8),true,(48749/250000)⟩, ⟨areaIndex (0,3,8),true,(5221/31250)⟩,
   ⟨areaIndex (0,2,8),false,(638487/1000000)⟩, ⟨areaIndex (2,3,7),false,(488127/1000000)⟩, ⟨areaIndex (1,5,7),true,(124339/500000)⟩,
   ⟨areaIndex (0,3,7),false,(99023/250000)⟩, ⟨areaIndex (0,2,7),true,(162913/1000000)⟩, ⟨areaIndex (1,2,8),true,(194013/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(69757/250000)⟩, ⟨areaIndex (3,4,7),true,(57689/200000)⟩, ⟨areaIndex (0,2,7),false,(17179/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[177, 16],⟨areaIndex (2,3,5),true,(726541/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 192, 185],⟨areaIndex (1,2,3),true,(380013/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[194, 7, 11],⟨areaIndex (1,3,5),true,(310353/500000)⟩⟩, .regular ⟨.polynomial 53,[163, 187, 4],⟨areaIndex (2,4,8),false,(72697/125000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 28, 17, 4, 136],⟨areaIndex (1,2,4),true,(360601/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 182, 189, 15, 9],⟨areaIndex (3,4,8),true,(39233/200000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 183, 190, 15, 10],⟨areaIndex (3,5,8),true,(38317/200000)⟩⟩, .regular ⟨.polynomial 37,[27, 185, 207, 7, 19],⟨areaIndex (0,3,4),true,(177229/500000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 186, 198, 8, 171],⟨areaIndex (2,4,5),true,(6253/50000)⟩⟩, .regular ⟨.polynomial 47,[216, 8, 31, 22, 171],⟨areaIndex (0,2,5),true,(183893/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 188, 210, 9, 22],⟨areaIndex (0,3,5),true,(63909/200000)⟩⟩, .regular ⟨.polynomial 52,[18, 188, 209, 25, 17],⟨areaIndex (2,7,8),true,(105631/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(105631/1000000)⟩, ⟨areaIndex (0,3,5),true,(63909/200000)⟩, ⟨areaIndex (0,2,5),true,(183893/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(6253/50000)⟩, ⟨areaIndex (0,3,4),true,(177229/500000)⟩, ⟨areaIndex (3,5,8),true,(38317/200000)⟩,
   ⟨areaIndex (3,4,8),true,(39233/200000)⟩, ⟨areaIndex (1,2,4),true,(360601/1000000)⟩, ⟨areaIndex (2,4,8),false,(72697/125000)⟩,
   ⟨areaIndex (1,3,5),true,(310353/500000)⟩, ⟨areaIndex (1,2,3),true,(380013/1000000)⟩, ⟨areaIndex (2,3,5),true,(726541/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[217, 202, 12, 219, 4, 25, 174],⟨areaIndex (0,2,4),true,(34873/125000)⟩⟩, .regular ⟨.polynomial 48,[201, 0, 211, 8, 28, 194, 9],⟨areaIndex (0,1,7),true,(155809/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[191, 1, 212, 14, 16, 195, 10],⟨areaIndex (0,3,7),true,(23731/125000)⟩⟩, .regular ⟨.polynomial 14,[15, 213, 7, 3, 2, 192, 183],⟨areaIndex (4,7,8),true,(147121/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 214, 5, 4, 6, 193, 184],⟨areaIndex (5,7,8),true,(5267/40000)⟩⟩, .regular ⟨.polynomial 49,[3, 215, 205],⟨areaIndex (0,1,8),true,(341809/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[202, 6, 195],⟨areaIndex (2,3,7),true,(291631/1000000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(380013/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[20],⟨areaIndex (2,4,5),false,(258837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[189, 2, 6, 28, 189],⟨areaIndex (0,2,7),false,(208941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[25, 10, 220, 29, 14, 22, 16],⟨areaIndex (3,4,7),true,(60347/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[26, 11, 221, 30, 12, 22, 16],⟨areaIndex (3,5,7),true,(145337/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(145337/500000)⟩, ⟨areaIndex (3,4,7),true,(60347/200000)⟩, ⟨areaIndex (0,2,7),false,(208941/500000)⟩,
   ⟨areaIndex (2,4,5),false,(258837/1000000)⟩, ⟨areaIndex (1,2,5),true,(380013/1000000)⟩, ⟨areaIndex (2,3,7),true,(291631/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(341809/1000000)⟩, ⟨areaIndex (5,7,8),true,(5267/40000)⟩, ⟨areaIndex (4,7,8),true,(147121/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(23731/125000)⟩, ⟨areaIndex (0,1,7),true,(155809/1000000)⟩, ⟨areaIndex (0,2,4),true,(34873/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[191, 199, 220, 26, 233, 22, 218],⟨areaIndex (1,2,8),true,(7789/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[185, 2, 206, 6, 230, 12],⟨areaIndex (0,2,7),true,(83893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[186, 3, 207, 7, 194, 18],⟨areaIndex (0,3,7),false,(191339/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[187, 4, 208, 8, 7, 24, 217],⟨areaIndex (1,5,7),true,(255941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[188, 5, 209, 9, 188],⟨areaIndex (2,3,7),false,(474837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,2, true⟩,[0, 206, 17, 213, 197, 7],⟨areaIndex (0,2,8),false,(125783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[1, 207, 18, 214, 235, 15],⟨areaIndex (0,3,8),true,(173107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[2, 208, 19, 215, 31, 8],⟨areaIndex (3,4,8),true,(102129/500000)⟩⟩,
   .regular ⟨.polynomial 25,[209, 16],⟨areaIndex (2,3,4),true,(746971/1000000)⟩⟩, .regular ⟨.polynomial 26,[210, 16],⟨areaIndex (2,3,5),true,(29261/40000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 225, 218],⟨areaIndex (1,2,3),true,(15229/40000)⟩⟩, .regular ⟨.polynomial 31,[227, 7, 11],⟨areaIndex (1,3,5),true,(127923/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(127923/200000)⟩, ⟨areaIndex (1,2,3),true,(15229/40000)⟩, ⟨areaIndex (2,3,5),true,(29261/40000)⟩,
   ⟨areaIndex (2,3,4),true,(746971/1000000)⟩, ⟨areaIndex (3,4,8),true,(102129/500000)⟩, ⟨areaIndex (0,3,8),true,(173107/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(125783/200000)⟩, ⟨areaIndex (2,3,7),false,(474837/1000000)⟩, ⟨areaIndex (1,5,7),true,(255941/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(191339/500000)⟩, ⟨areaIndex (0,2,7),true,(83893/500000)⟩, ⟨areaIndex (1,2,8),true,(7789/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 53,[196, 220, 4],⟨areaIndex (2,4,8),false,(286157/500000)⟩⟩, .regular ⟨.polynomial 35,[2, 28, 17, 4, 169],⟨areaIndex (1,2,4),true,(365459/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 215, 222, 15, 9],⟨areaIndex (3,4,8),true,(51349/250000)⟩⟩, .regular ⟨.polynomial 51,[5, 216, 223, 15, 10],⟨areaIndex (3,5,8),true,(50051/250000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 218, 240, 7, 19],⟨areaIndex (0,3,4),true,(2949/8000)⟩⟩, .regular ⟨.polynomial 38,[3, 219, 231, 8, 204],⟨areaIndex (2,4,5),true,(126251/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[249, 8, 31, 22, 204],⟨areaIndex (0,2,5),true,(191343/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 221, 243, 9, 22],⟨areaIndex (0,3,5),true,(66317/200000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 221, 242, 25, 17],⟨areaIndex (2,7,8),true,(111649/1000000)⟩⟩, .regular ⟨.polynomial 13,[250, 235, 12, 252, 4, 25, 207],⟨areaIndex (0,2,4),true,(57137/200000)⟩⟩,
   .regular ⟨.polynomial 48,[234, 0, 244, 8, 28, 227, 9],⟨areaIndex (0,1,7),true,(161353/1000000)⟩⟩, .regular ⟨.polynomial 42,[224, 1, 245, 14, 16, 228, 10],⟨areaIndex (0,3,7),true,(97967/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(97967/500000)⟩, ⟨areaIndex (0,1,7),true,(161353/1000000)⟩, ⟨areaIndex (0,2,4),true,(57137/200000)⟩,
   ⟨areaIndex (2,7,8),true,(111649/1000000)⟩, ⟨areaIndex (0,3,5),true,(66317/200000)⟩, ⟨areaIndex (0,2,5),true,(191343/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(126251/1000000)⟩, ⟨areaIndex (0,3,4),true,(2949/8000)⟩, ⟨areaIndex (3,5,8),true,(50051/250000)⟩,
   ⟨areaIndex (3,4,8),true,(51349/250000)⟩, ⟨areaIndex (1,2,4),true,(365459/1000000)⟩, ⟨areaIndex (2,4,8),false,(286157/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[15, 246, 7, 3, 2, 225, 216],⟨areaIndex (4,7,8),true,(30509/200000)⟩⟩, .regular ⟨.polynomial 45,[15, 247, 5, 4, 6, 226, 217],⟨areaIndex (5,7,8),true,(68297/500000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 2, 242],⟨areaIndex (0,1,3),true,(450287/1000000)⟩⟩, .regular ⟨.polynomial 46,[235, 6, 228],⟨areaIndex (2,3,7),true,(297649/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[233, 7, 3],⟨areaIndex (2,4,8),true,(178597/500000)⟩⟩, .regular ⟨.polynomial 22,[18],⟨areaIndex (1,2,5),true,(15229/40000)⟩⟩,
   .regular ⟨.polynomial 24,[21],⟨areaIndex (2,4,5),false,(253029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[223, 3, 7, 29, 223],⟨areaIndex (0,2,7),false,(202889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[224, 4, 8, 30, 256, 14, 234],⟨areaIndex (4,5,7),true,(25061/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[27, 12, 255, 31, 16, 24, 18],⟨areaIndex (3,4,7),true,(157229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[28, 13, 256, 32, 14, 24, 18],⟨areaIndex (3,5,7),true,(18881/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[219, 1, 240, 7, 264, 13],⟨areaIndex (0,2,7),true,(172011/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(172011/1000000)⟩, ⟨areaIndex (3,5,7),true,(18881/62500)⟩, ⟨areaIndex (3,4,7),true,(157229/500000)⟩,
   ⟨areaIndex (4,5,7),true,(25061/250000)⟩, ⟨areaIndex (0,2,7),false,(202889/500000)⟩, ⟨areaIndex (2,4,5),false,(253029/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(15229/40000)⟩, ⟨areaIndex (2,4,8),true,(178597/500000)⟩, ⟨areaIndex (2,3,7),true,(297649/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(450287/1000000)⟩, ⟨areaIndex (5,7,8),true,(68297/500000)⟩, ⟨areaIndex (4,7,8),true,(30509/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[220, 2, 241, 8, 228, 19],⟨areaIndex (0,3,7),false,(5768/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[221, 3, 242, 9, 7, 25, 251],⟨areaIndex (1,5,7),true,(52447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[222, 4, 243, 10, 222],⟨areaIndex (2,3,7),false,(231057/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, false⟩,[223, 24, 10, 247, 28, 25],⟨areaIndex (1,2,8),true,(48869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,2, true⟩,[1, 241, 19, 248, 232, 8],⟨areaIndex (0,2,8),false,(619033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[2, 242, 20, 249, 270, 17],⟨areaIndex (0,3,8),true,(89549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[3, 243, 21, 250, 33, 8],⟨areaIndex (3,4,8),true,(213611/1000000)⟩⟩, .regular ⟨.polynomial 25,[244, 18],⟨areaIndex (2,3,4),true,(150479/200000)⟩⟩,
   .regular ⟨.polynomial 26,[245, 18],⟨areaIndex (2,3,5),true,(184111/250000)⟩⟩, .regular ⟨.polynomial 30,[5, 260, 253],⟨areaIndex (1,2,3),true,(95369/250000)⟩⟩,
   .regular ⟨.polynomial 31,[262, 8, 11],⟨areaIndex (1,3,5),true,(657331/1000000)⟩⟩, .regular ⟨.polynomial 53,[231, 255, 4],⟨areaIndex (2,4,8),false,(562961/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(562961/1000000)⟩, ⟨areaIndex (1,3,5),true,(657331/1000000)⟩, ⟨areaIndex (1,2,3),true,(95369/250000)⟩,
   ⟨areaIndex (2,3,5),true,(184111/250000)⟩, ⟨areaIndex (2,3,4),true,(150479/200000)⟩, ⟨areaIndex (3,4,8),true,(213611/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(89549/500000)⟩, ⟨areaIndex (0,2,8),false,(619033/1000000)⟩, ⟨areaIndex (1,2,8),true,(48869/250000)⟩,
   ⟨areaIndex (2,3,7),false,(231057/500000)⟩, ⟨areaIndex (1,5,7),true,(52447/200000)⟩, ⟨areaIndex (0,3,7),false,(5768/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[2, 30, 18, 4, 204],⟨areaIndex (1,2,4),true,(368927/1000000)⟩⟩, .regular ⟨.polynomial 55,[3, 20, 0, 257, 233],⟨areaIndex (1,2,8),true,(39231/200000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 251, 258, 16, 11],⟨areaIndex (3,4,8),true,(214703/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 252, 259, 16, 12],⟨areaIndex (3,5,8),true,(41801/200000)⟩⟩,
   .regular ⟨.polynomial 37,[30, 254, 276, 8, 21],⟨areaIndex (0,3,4),true,(190771/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 255, 267, 9, 240],⟨areaIndex (2,4,5),true,(31813/250000)⟩⟩,
   .regular ⟨.polynomial 47,[285, 9, 34, 24, 240],⟨areaIndex (0,2,5),true,(24583/125000)⟩⟩, .regular ⟨.polynomial 40,[0, 257, 279, 10, 24],⟨areaIndex (0,3,5),true,(4287/12500)⟩⟩,
   .regular ⟨.polynomial 52,[20, 257, 278, 28, 19],⟨areaIndex (2,7,8),true,(1479/12500)⟩⟩, .regular ⟨.polynomial 56,[3, 273, 24, 11, 262, 10, 244],⟨areaIndex (2,5,7),true,(24869/200000)⟩⟩,
   .regular ⟨.polynomial 13,[287, 272, 14, 289, 5, 28, 244],⟨areaIndex (0,2,4),true,(145713/500000)⟩⟩, .regular ⟨.polynomial 42,[260, 0, 281, 15, 17, 264, 11],⟨areaIndex (0,3,7),true,(202023/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(202023/1000000)⟩, ⟨areaIndex (0,2,4),true,(145713/500000)⟩, ⟨areaIndex (2,5,7),true,(24869/200000)⟩,
   ⟨areaIndex (2,7,8),true,(1479/12500)⟩, ⟨areaIndex (0,3,5),true,(4287/12500)⟩, ⟨areaIndex (0,2,5),true,(24583/125000)⟩,
   ⟨areaIndex (2,4,5),true,(31813/250000)⟩, ⟨areaIndex (0,3,4),true,(190771/500000)⟩, ⟨areaIndex (3,5,8),true,(41801/200000)⟩,
   ⟨areaIndex (3,4,8),true,(214703/1000000)⟩, ⟨areaIndex (1,2,8),true,(39231/200000)⟩, ⟨areaIndex (1,2,4),true,(368927/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 57,[33, 2, 276, 5, 0, 30, 216],⟨areaIndex (0,1,7),true,(83349/500000)⟩⟩, .regular ⟨.polynomial 14,[17, 283, 8, 4, 2, 262, 253],⟨areaIndex (4,7,8),true,(158133/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 2, 278],⟨areaIndex (0,1,3),true,(461721/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 278, 271],⟨areaIndex (1,2,3),true,(76431/200000)⟩⟩,
   .regular ⟨.polynomial 46,[272, 7, 265],⟨areaIndex (2,3,7),true,(951/3125)⟩⟩, .regular ⟨.polynomial 20,[270, 8, 3],⟨areaIndex (2,4,8),true,(369453/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(76431/200000)⟩⟩, .regular ⟨.polynomial 24,[23],⟨areaIndex (2,4,5),false,(49521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[260, 3, 8, 32, 260],⟨areaIndex (0,2,7),false,(196509/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[261, 4, 9, 33, 293, 15, 271],⟨areaIndex (4,5,7),true,(50347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[29, 13, 292, 34, 17, 26, 19],⟨areaIndex (3,4,7),true,(327371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[30, 14, 293, 35, 15, 26, 19],⟨areaIndex (3,5,7),true,(39231/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(39231/125000)⟩, ⟨areaIndex (3,4,7),true,(327371/1000000)⟩, ⟨areaIndex (4,5,7),true,(50347/500000)⟩,
   ⟨areaIndex (0,2,7),false,(196509/500000)⟩, ⟨areaIndex (2,4,5),false,(49521/200000)⟩, ⟨areaIndex (1,2,5),true,(76431/200000)⟩,
   ⟨areaIndex (2,4,8),true,(369453/1000000)⟩, ⟨areaIndex (2,3,7),true,(951/3125)⟩, ⟨areaIndex (1,2,3),true,(76431/200000)⟩,
   ⟨areaIndex (0,1,3),true,(461721/1000000)⟩, ⟨areaIndex (4,7,8),true,(158133/1000000)⟩, ⟨areaIndex (0,1,7),true,(83349/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[256, 1, 277, 7, 301, 13],⟨areaIndex (0,2,7),true,(176211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[257, 2, 278, 8, 265, 20],⟨areaIndex (0,3,7),false,(44363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[258, 3, 279, 9, 7, 27, 288],⟨areaIndex (1,5,7),true,(268753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[259, 4, 280, 10, 259],⟨areaIndex (2,3,7),false,(449201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[260, 5, 281, 11, 232, 278],⟨areaIndex (3,5,7),false,(7188/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, false⟩,[261, 26, 11, 285, 13, 28],⟨areaIndex (1,2,8),true,(201821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,2, true⟩,[2, 279, 21, 286, 270, 9],⟨areaIndex (0,2,8),false,(608333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[3, 280, 22, 287, 308, 19],⟨areaIndex (0,3,8),true,(185507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[4, 281, 23, 288, 36, 9],⟨areaIndex (3,4,8),true,(55887/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[5, 282, 24, 289, 23, 4],⟨areaIndex (5,7,8),false,(60951/250000)⟩⟩,
   .regular ⟨.polynomial 25,[283, 20],⟨areaIndex (2,3,4),true,(757983/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 298, 291],⟨areaIndex (1,2,3),true,(387821/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(387821/1000000)⟩, ⟨areaIndex (2,3,4),true,(757983/1000000)⟩, ⟨areaIndex (5,7,8),false,(60951/250000)⟩,
   ⟨areaIndex (3,4,8),true,(55887/250000)⟩, ⟨areaIndex (0,3,8),true,(185507/1000000)⟩, ⟨areaIndex (0,2,8),false,(608333/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(201821/1000000)⟩, ⟨areaIndex (3,5,7),false,(7188/15625)⟩, ⟨areaIndex (2,3,7),false,(449201/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(268753/1000000)⟩, ⟨areaIndex (0,3,7),false,(44363/125000)⟩, ⟨areaIndex (0,2,7),true,(176211/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[300, 9, 12],⟨areaIndex (1,3,5),true,(675601/1000000)⟩⟩, .regular ⟨.polynomial 53,[269, 293, 4],⟨areaIndex (2,4,8),false,(8641/15625)⟩⟩,
   .regular ⟨.polynomial 58,[21, 28, 14],⟨areaIndex (2,3,5),true,(742513/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 33, 20, 4, 243],⟨areaIndex (1,2,4),true,(373779/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 22, 0, 296, 272],⟨areaIndex (1,2,8),true,(51187/250000)⟩⟩, .regular ⟨.polynomial 36,[6, 290, 297, 18, 13],⟨areaIndex (3,4,8),true,(44941/200000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 291, 298, 18, 14],⟨areaIndex (3,5,8),true,(109351/500000)⟩⟩, .regular ⟨.polynomial 37,[32, 293, 315, 8, 23],⟨areaIndex (0,3,4),true,(98539/250000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 294, 306, 9, 279],⟨areaIndex (2,4,5),true,(128417/1000000)⟩⟩, .regular ⟨.polynomial 47,[324, 6, 37, 26, 279],⟨areaIndex (0,2,5),true,(202103/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 296, 318, 7, 26],⟨areaIndex (0,3,5),true,(88699/250000)⟩⟩, .regular ⟨.polynomial 52,[22, 296, 317, 30, 21],⟨areaIndex (2,7,8),true,(125919/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(125919/1000000)⟩, ⟨areaIndex (0,3,5),true,(88699/250000)⟩, ⟨areaIndex (0,2,5),true,(202103/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(128417/1000000)⟩, ⟨areaIndex (0,3,4),true,(98539/250000)⟩, ⟨areaIndex (3,5,8),true,(109351/500000)⟩,
   ⟨areaIndex (3,4,8),true,(44941/200000)⟩, ⟨areaIndex (1,2,8),true,(51187/250000)⟩, ⟨areaIndex (1,2,4),true,(373779/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(742513/1000000)⟩, ⟨areaIndex (2,4,8),false,(8641/15625)⟩, ⟨areaIndex (1,3,5),true,(675601/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 56,[3, 312, 26, 12, 301, 11, 283],⟨areaIndex (2,5,7),true,(15909/125000)⟩⟩, .regular ⟨.polynomial 13,[326, 311, 14, 328, 5, 30, 283],⟨areaIndex (0,2,4),true,(29737/100000)⟩⟩,
   .regular ⟨.polynomial 42,[299, 0, 320, 15, 18, 303, 12],⟨areaIndex (0,3,7),true,(20867/100000)⟩⟩, .regular ⟨.polynomial 57,[36, 2, 315, 5, 0, 32, 255],⟨areaIndex (0,1,7),true,(173433/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[314, 322, 324, 312, 331, 38, 18],⟨areaIndex (0,1,4),true,(136099/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 323, 9, 5, 3, 302, 293],⟨areaIndex (4,7,8),true,(41079/250000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 324, 7, 6, 8, 303, 294],⟨areaIndex (5,7,8),true,(73677/500000)⟩⟩, .regular ⟨.polynomial 54,[3, 4, 319],⟨areaIndex (0,1,3),true,(475103/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 319, 312],⟨areaIndex (1,2,3),true,(97687/250000)⟩⟩, .regular ⟨.polynomial 60,[40, 8, 33],⟨areaIndex (2,3,5),true,(4659/6250)⟩⟩,
   .regular ⟨.polynomial 46,[314, 10, 307],⟨areaIndex (2,3,7),true,(311919/1000000)⟩⟩, .regular ⟨.polynomial 20,[312, 11, 5],⟨areaIndex (2,4,8),true,(76647/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(76647/200000)⟩, ⟨areaIndex (2,3,7),true,(311919/1000000)⟩, ⟨areaIndex (2,3,5),true,(4659/6250)⟩,
   ⟨areaIndex (1,2,3),true,(97687/250000)⟩, ⟨areaIndex (0,1,3),true,(475103/1000000)⟩, ⟨areaIndex (5,7,8),true,(73677/500000)⟩,
   ⟨areaIndex (4,7,8),true,(41079/250000)⟩, ⟨areaIndex (0,1,4),true,(136099/1000000)⟩, ⟨areaIndex (0,1,7),true,(173433/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(20867/100000)⟩, ⟨areaIndex (0,2,4),true,(29737/100000)⟩, ⟨areaIndex (2,5,7),true,(15909/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 61,[11, 12, 5],⟨areaIndex (2,5,8),true,(80109/200000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(97687/250000)⟩⟩,
   .regular ⟨.polynomial 24,[27],⟨areaIndex (2,4,5),false,(242017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[303, 4, 12, 38, 303],⟨areaIndex (0,2,7),false,(94693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[304, 5, 13, 39, 336, 19, 314],⟨areaIndex (4,5,7),true,(101217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[34, 17, 335, 40, 21, 30, 23],⟨areaIndex (3,4,7),true,(68261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[35, 18, 336, 41, 19, 8, 23],⟨areaIndex (3,5,7),true,(163699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[299, 1, 320, 8, 344, 17],⟨areaIndex (0,2,7),true,(18089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[300, 2, 321, 9, 308, 24],⟨areaIndex (0,3,7),false,(67837/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[301, 3, 322, 10, 7, 32, 331],⟨areaIndex (1,5,7),true,(27851/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[302, 4, 323, 11, 302],⟨areaIndex (2,3,7),false,(435267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[303, 5, 324, 12, 303],⟨areaIndex (3,4,7),false,(464653/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(464653/1000000)⟩, ⟨areaIndex (2,3,7),false,(435267/1000000)⟩, ⟨areaIndex (1,5,7),true,(27851/100000)⟩,
   ⟨areaIndex (0,3,7),false,(67837/200000)⟩, ⟨areaIndex (0,2,7),true,(18089/100000)⟩, ⟨areaIndex (3,5,7),true,(163699/500000)⟩,
   ⟨areaIndex (3,4,7),true,(68261/200000)⟩, ⟨areaIndex (4,5,7),true,(101217/1000000)⟩, ⟨areaIndex (0,2,7),false,(94693/250000)⟩,
   ⟨areaIndex (2,4,5),false,(242017/1000000)⟩, ⟨areaIndex (1,2,5),true,(97687/250000)⟩, ⟨areaIndex (2,5,8),true,(80109/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[304, 6, 325, 13, 276, 322],⟨areaIndex (3,5,7),false,(451293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[277, 30, 12, 329, 16, 11],⟨areaIndex (1,2,8),true,(1701/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,2, true⟩,[3, 323, 26, 330, 314, 10],⟨areaIndex (0,2,8),false,(148993/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[4, 324, 27, 331, 40, 9],⟨areaIndex (3,4,8),true,(58719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[5, 325, 28, 332, 27, 3],⟨areaIndex (5,7,8),false,(57813/250000)⟩⟩, .regular ⟨.polynomial 25,[326, 23],⟨areaIndex (2,3,4),true,(382083/500000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 27, 19],⟨areaIndex (0,2,3),true,(701479/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 342, 335],⟨areaIndex (1,2,3),true,(3189/8000)⟩⟩,
   .regular ⟨.polynomial 31,[344, 10, 13],⟨areaIndex (1,3,5),true,(174727/250000)⟩⟩, .regular ⟨.polynomial 53,[313, 337, 5],⟨areaIndex (2,4,8),false,(8464/15625)⟩⟩,
   .regular ⟨.polynomial 58,[23, 33, 15],⟨areaIndex (2,3,5),true,(766589/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 336, 33, 24, 315],⟨areaIndex (0,2,7),true,(18169/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(18169/100000)⟩, ⟨areaIndex (2,3,5),true,(766589/1000000)⟩, ⟨areaIndex (2,4,8),false,(8464/15625)⟩,
   ⟨areaIndex (1,3,5),true,(174727/250000)⟩, ⟨areaIndex (1,2,3),true,(3189/8000)⟩, ⟨areaIndex (0,2,3),true,(701479/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(382083/500000)⟩, ⟨areaIndex (5,7,8),false,(57813/250000)⟩, ⟨areaIndex (3,4,8),true,(58719/250000)⟩,
   ⟨areaIndex (0,2,8),false,(148993/250000)⟩, ⟨areaIndex (1,2,8),true,(1701/8000)⟩, ⟨areaIndex (3,5,7),false,(451293/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[4, 39, 22, 6, 288],⟨areaIndex (1,2,4),true,(96413/250000)⟩⟩, .regular ⟨.polynomial 55,[5, 25, 0, 341, 317],⟨areaIndex (1,2,8),true,(108463/500000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 37, 24, 27, 290],⟨areaIndex (1,2,7),true,(95157/500000)⟩⟩, .regular ⟨.polynomial 64,[8, 336, 36, 343, 16],⟨areaIndex (0,3,8),true,(6077/31250)⟩⟩,
   .regular ⟨.polynomial 36,[10, 337, 344, 22, 17],⟨areaIndex (3,4,8),true,(236197/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 338, 345, 22, 18],⟨areaIndex (3,5,8),true,(233743/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[40, 340, 362, 12, 27],⟨areaIndex (0,3,4),true,(101979/250000)⟩⟩, .regular ⟨.polynomial 38,[6, 341, 353, 13, 326],⟨areaIndex (2,4,5),true,(65191/500000)⟩⟩,
   .regular ⟨.polynomial 47,[371, 9, 45, 30, 326],⟨areaIndex (0,2,5),true,(212011/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 343, 365, 10, 30],⟨areaIndex (0,3,5),true,(376047/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 343, 364, 35, 25],⟨areaIndex (2,7,8),true,(6767/50000)⟩⟩, .regular ⟨.polynomial 65,[36, 30, 348, 28, 23],⟨areaIndex (2,5,7),true,(66737/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(66737/500000)⟩, ⟨areaIndex (2,7,8),true,(6767/50000)⟩, ⟨areaIndex (0,3,5),true,(376047/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(212011/1000000)⟩, ⟨areaIndex (2,4,5),true,(65191/500000)⟩, ⟨areaIndex (0,3,4),true,(101979/250000)⟩,
   ⟨areaIndex (3,5,8),true,(233743/1000000)⟩, ⟨areaIndex (3,4,8),true,(236197/1000000)⟩, ⟨areaIndex (0,3,8),true,(6077/31250)⟩,
   ⟨areaIndex (1,2,7),true,(95157/500000)⟩, ⟨areaIndex (1,2,8),true,(108463/500000)⟩, ⟨areaIndex (1,2,4),true,(96413/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 13,[17, 358, 18, 375, 5, 34, 330],⟨areaIndex (0,2,4),true,(307599/1000000)⟩⟩, .regular ⟨.polynomial 42,[346, 0, 367, 19, 9, 350, 15],⟨areaIndex (0,3,7),true,(21739/100000)⟩⟩,
   .regular ⟨.polynomial 66,[362, 37, 347, 36, 361, 2, 302],⟨areaIndex (1,7,8),true,(94821/1000000)⟩⟩, .regular ⟨.polynomial 67,[43, 352, 8, 12, 46, 40, 334],⟨areaIndex (0,2,7),true,(7347/40000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 35, 19, 353, 38, 34, 304],⟨areaIndex (1,4,7),true,(131593/500000)⟩⟩, .regular ⟨.polynomial 59,[363, 371, 373, 2, 380, 47, 24],⟨areaIndex (0,1,4),true,(29341/200000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 372, 11, 7, 5, 351, 342],⟨areaIndex (4,7,8),true,(43053/250000)⟩⟩, .regular ⟨.polynomial 45,[20, 373, 9, 8, 10, 352, 343],⟨areaIndex (5,7,8),true,(157783/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 367, 360],⟨areaIndex (1,2,3),true,(201463/500000)⟩⟩, .regular ⟨.polynomial 60,[46, 9, 38],⟨areaIndex (2,3,5),true,(772791/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[362, 11, 355],⟨areaIndex (2,3,7),true,(16067/50000)⟩⟩, .regular ⟨.polynomial 61,[11, 12, 3],⟨areaIndex (2,5,8),true,(426597/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(426597/1000000)⟩, ⟨areaIndex (2,3,7),true,(16067/50000)⟩, ⟨areaIndex (2,3,5),true,(772791/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(201463/500000)⟩, ⟨areaIndex (5,7,8),true,(157783/1000000)⟩, ⟨areaIndex (4,7,8),true,(43053/250000)⟩,
   ⟨areaIndex (0,1,4),true,(29341/200000)⟩, ⟨areaIndex (1,4,7),true,(131593/500000)⟩, ⟨areaIndex (0,2,7),true,(7347/40000)⟩,
   ⟨areaIndex (1,7,8),true,(94821/1000000)⟩, ⟨areaIndex (0,3,7),true,(21739/100000)⟩, ⟨areaIndex (0,2,4),true,(307599/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(201463/500000)⟩⟩, .regular ⟨.polynomial 24,[31],⟨areaIndex (2,4,5),false,(117917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[350, 3, 12, 10, 382, 18, 360],⟨areaIndex (4,5,7),true,(20407/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[36, 16, 381, 11, 20, 33, 22],⟨areaIndex (3,4,7),true,(357581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[37, 17, 382, 12, 18, 6, 22],⟨areaIndex (3,5,7),true,(10943/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[348, 1, 12, 377, 392, 19, 385],⟨areaIndex (0,5,7),true,(88147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[346, 2, 367, 7, 5, 33, 376],⟨areaIndex (1,5,7),true,(291347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[347, 3, 368, 8, 347],⟨areaIndex (2,3,7),false,(418991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[348, 4, 369, 9, 348],⟨areaIndex (3,4,7),false,(7113/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[349, 5, 370, 10, 321, 367],⟨areaIndex (3,5,7),false,(440459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[322, 5, 22, 11, 358, 24],⟨areaIndex (0,3,7),false,(315149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[323, 6, 23, 12, 351, 27],⟨areaIndex (2,4,7),false,(89787/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(89787/500000)⟩, ⟨areaIndex (0,3,7),false,(315149/1000000)⟩, ⟨areaIndex (3,5,7),false,(440459/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(7113/15625)⟩, ⟨areaIndex (2,3,7),false,(418991/1000000)⟩, ⟨areaIndex (1,5,7),true,(291347/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(88147/500000)⟩, ⟨areaIndex (3,5,7),true,(10943/31250)⟩, ⟨areaIndex (3,4,7),true,(357581/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(20407/200000)⟩, ⟨areaIndex (2,4,5),false,(117917/500000)⟩, ⟨areaIndex (1,2,5),true,(201463/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[324, 30, 12, 376, 15, 11],⟨areaIndex (1,2,8),true,(9233/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,2,4, false⟩,[5, 370, 26, 377, 353, 1],⟨areaIndex (2,4,8),false,(523407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[6, 371, 27, 378, 30, 372, 11],⟨areaIndex (4,5,8),true,(51651/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[7, 372, 28, 379, 27, 5],⟨areaIndex (5,7,8),false,(215303/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[373, 21],⟨areaIndex (2,3,4),true,(386031/500000)⟩⟩, .regular ⟨.polynomial 30,[4, 388, 381],⟨areaIndex (1,2,3),true,(16673/40000)⟩⟩,
   .regular ⟨.polynomial 31,[390, 11, 13],⟨areaIndex (1,3,5),true,(734523/1000000)⟩⟩, .regular ⟨.polynomial 58,[20, 31, 14],⟨areaIndex (2,3,5),true,(80499/100000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 36, 19, 3, 332],⟨areaIndex (1,2,4),true,(4029/10000)⟩⟩, .regular ⟨.polynomial 63,[3, 33, 20, 22, 333],⟨areaIndex (1,2,7),true,(51023/250000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 383, 23, 38, 362],⟨areaIndex (2,5,7),true,(67137/500000)⟩⟩, .regular ⟨.polynomial 68,[371, 13, 33, 3, 24],⟨areaIndex (0,3,5),false,(137633/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(137633/200000)⟩, ⟨areaIndex (2,5,7),true,(67137/500000)⟩, ⟨areaIndex (1,2,7),true,(51023/250000)⟩,
   ⟨areaIndex (1,2,4),true,(4029/10000)⟩, ⟨areaIndex (2,3,5),true,(80499/100000)⟩, ⟨areaIndex (1,3,5),true,(734523/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(16673/40000)⟩, ⟨areaIndex (2,3,4),true,(386031/500000)⟩, ⟨areaIndex (5,7,8),false,(215303/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(51651/500000)⟩, ⟨areaIndex (2,4,8),false,(523407/1000000)⟩, ⟨areaIndex (1,2,8),true,(9233/40000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 36,[7, 381, 388, 20, 16],⟨areaIndex (3,4,8),true,(250737/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 382, 389, 20, 17],⟨areaIndex (3,5,8),true,(128201/500000)⟩⟩,
   .regular ⟨.polynomial 69,[32, 9, 43, 5, 369],⟨areaIndex (0,2,4),true,(77603/250000)⟩⟩, .regular ⟨.polynomial 37,[0, 385, 407, 10, 25],⟨areaIndex (0,3,4),true,(106717/250000)⟩⟩,
   .regular ⟨.polynomial 47,[415, 8, 42, 27, 370],⟨areaIndex (0,2,5),true,(228629/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 387, 409, 9, 27],⟨areaIndex (0,3,5),true,(203801/500000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 388, 410, 10, 6],⟨areaIndex (2,4,5),true,(27937/200000)⟩⟩, .regular ⟨.polynomial 70,[2, 16, 411, 31, 29],⟨areaIndex (0,5,8),true,(67093/250000)⟩⟩,
   .regular ⟨.polynomial 71,[42, 9, 26, 33, 22],⟨areaIndex (0,2,7),true,(194887/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 390, 411, 34, 22],⟨areaIndex (2,7,8),true,(152337/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[35, 31, 395, 29, 25],⟨areaIndex (2,5,7),true,(71781/500000)⟩⟩, .regular ⟨.polynomial 72,[3, 392, 413, 9, 19],⟨areaIndex (0,3,8),true,(9067/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(9067/40000)⟩, ⟨areaIndex (2,5,7),true,(71781/500000)⟩, ⟨areaIndex (2,7,8),true,(152337/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(194887/1000000)⟩, ⟨areaIndex (0,5,8),true,(67093/250000)⟩, ⟨areaIndex (2,4,5),true,(27937/200000)⟩,
   ⟨areaIndex (0,3,5),true,(203801/500000)⟩, ⟨areaIndex (0,2,5),true,(228629/1000000)⟩, ⟨areaIndex (0,3,4),true,(106717/250000)⟩,
   ⟨areaIndex (0,2,4),true,(77603/250000)⟩, ⟨areaIndex (3,5,8),true,(128201/500000)⟩, ⟨areaIndex (3,4,8),true,(250737/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 73,[18, 416, 16, 42, 35, 8, 378],⟨areaIndex (0,2,4),true,(8303/25000)⟩⟩, .regular ⟨.polynomial 74,[31, 408, 415, 18, 5, 409, 21],⟨areaIndex (0,1,3),true,(509349/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[395, 1, 416, 21, 2, 399, 24],⟨areaIndex (0,3,7),true,(236469/1000000)⟩⟩, .regular ⟨.polynomial 67,[1, 400, 11, 17, 45, 40, 382],⟨areaIndex (0,2,7),true,(20309/100000)⟩⟩,
   .regular ⟨.polynomial 75,[0, 1, 41],⟨areaIndex (0,2,3),true,(760899/1000000)⟩⟩, .regular ⟨.polynomial 16,[389, 5, 405],⟨areaIndex (0,2,8),false,(289843/500000)⟩⟩,
   .regular ⟨.polynomial 60,[43, 7, 37],⟨areaIndex (2,3,5),true,(407539/500000)⟩⟩, .regular ⟨.polynomial 46,[407, 9, 400],⟨areaIndex (2,3,7),true,(338337/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (2,3,4),false,(172063/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 11, 423, 5, 17, 28, 20],⟨areaIndex (3,4,7),true,(380659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[4, 12, 424, 6, 16, 3, 20],⟨areaIndex (3,5,7),true,(77153/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[2, 1, 408, 3, 6, 10],⟨areaIndex (0,2,7),true,(106433/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(106433/500000)⟩, ⟨areaIndex (3,5,7),true,(77153/200000)⟩, ⟨areaIndex (3,4,7),true,(380659/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(172063/200000)⟩, ⟨areaIndex (2,3,7),true,(338337/1000000)⟩, ⟨areaIndex (2,3,5),true,(407539/500000)⟩,
   ⟨areaIndex (0,2,8),false,(289843/500000)⟩, ⟨areaIndex (0,2,3),true,(760899/1000000)⟩, ⟨areaIndex (0,2,7),true,(20309/100000)⟩,
   ⟨areaIndex (0,3,7),true,(236469/1000000)⟩, ⟨areaIndex (0,1,3),true,(509349/1000000)⟩, ⟨areaIndex (0,2,4),true,(8303/25000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[360, 1, 13, 4, 396, 18],⟨areaIndex (0,3,7),false,(134737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[361, 2, 14, 5, 361],⟨areaIndex (2,3,7),false,(377673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,7, true⟩,[0, 407, 16, 414, 2, 1],⟨areaIndex (0,7,8),false,(10543/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(10543/125000)⟩, ⟨areaIndex (2,3,7),false,(377673/1000000)⟩, ⟨areaIndex (0,3,7),false,(134737/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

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
  exact false_of_endpoints (l := 429) (u := 0)
    (index := areaIndex (0,7,8)) (low := (93/1000))
    (high := (10543/125000)) hb33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmmmpStage0
