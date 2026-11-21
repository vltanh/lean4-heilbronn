module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpppmStage0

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
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,2,5),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,8),false,(378767130667/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118133/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(88717/200000)⟩, ⟨areaIndex (1,3,4),true,(14528993/100000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(20127814089/200000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (378767130667/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (88717/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (14528993/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20127814089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 2 1 3 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 0 2 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 4 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 1 3 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 1 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,1,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,3,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,3,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,7,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 0 3 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 1 3 4 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 1 3 7 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 8 0 2 4 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 7 9 0 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .affine (2,3,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 1 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,1,3,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,1,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,1,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 8 1 2 5 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,4,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,3,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,5,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 47, 26],⟨areaIndex (0,3,8),false,(527361/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 49, 24],⟨areaIndex (0,4,7),false,(509867/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 24, 22],⟨areaIndex (4,5,8),false,(509867/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 25, 50, 31, 9],⟨areaIndex (2,3,8),true,(55281/500000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 29, 50, 32, 11],⟨areaIndex (2,4,9),true,(108411/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 26, 54, 28, 5],⟨areaIndex (0,2,7),true,(10261/100000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 30, 49, 43, 12],⟨areaIndex (1,4,5),true,(28143/250000)⟩⟩, .regular ⟨.polynomial 7,[10, 4, 0, 29, 31],⟨areaIndex (1,4,8),false,(555179/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 19, 47, 31, 6],⟨areaIndex (2,7,9),true,(53519/500000)⟩⟩, .regular ⟨.polynomial 9,[62, 5, 56, 41, 8],⟨areaIndex (1,2,8),true,(53847/500000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 57, 26, 68, 42, 60, 17],⟨areaIndex (1,4,8),true,(126453/1000000)⟩⟩, .regular ⟨.polynomial 11,[61, 43, 33, 68, 58, 46, 15],⟨areaIndex (0,4,8),true,(47199/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(47199/250000)⟩, ⟨areaIndex (1,4,8),true,(126453/1000000)⟩, ⟨areaIndex (1,2,8),true,(53847/500000)⟩,
   ⟨areaIndex (2,7,9),true,(53519/500000)⟩, ⟨areaIndex (1,4,8),false,(555179/1000000)⟩, ⟨areaIndex (1,4,5),true,(28143/250000)⟩,
   ⟨areaIndex (0,2,7),true,(10261/100000)⟩, ⟨areaIndex (2,4,9),true,(108411/1000000)⟩, ⟨areaIndex (2,3,8),true,(55281/500000)⟩,
   ⟨areaIndex (4,5,8),false,(509867/1000000)⟩, ⟨areaIndex (0,4,7),false,(509867/1000000)⟩, ⟨areaIndex (0,3,8),false,(527361/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 44, 32, 47, 34, 46, 16],⟨areaIndex (4,5,8),true,(52713/250000)⟩⟩, .regular ⟨.polynomial 13,[70, 35, 45, 63, 66, 41, 16],⟨areaIndex (0,3,8),true,(159039/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 9, 52, 51, 66, 36, 20],⟨areaIndex (1,8,9),true,(11643/125000)⟩⟩, .regular ⟨.polynomial 15,[57, 10, 54, 39, 56, 38, 21],⟨areaIndex (5,7,9),true,(114043/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 56, 61, 35, 66, 30, 23],⟨areaIndex (4,7,8),true,(47193/500000)⟩⟩, .regular ⟨.polynomial 17,[23, 5, 39],⟨areaIndex (0,2,8),false,(600071/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 58, 37],⟨areaIndex (0,2,8),true,(28861/100000)⟩⟩, .regular ⟨.polynomial 19,[13, 58, 10],⟨areaIndex (0,2,9),true,(37831/125000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 58, 32],⟨areaIndex (0,3,9),true,(345039/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 53, 17],⟨areaIndex (1,2,3),true,(38907/125000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 11, 44],⟨areaIndex (1,2,4),true,(327147/1000000)⟩⟩, .regular ⟨.polynomial 23,[23, 45, 10],⟨areaIndex (2,5,8),false,(115603/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(115603/200000)⟩, ⟨areaIndex (1,2,4),true,(327147/1000000)⟩, ⟨areaIndex (1,2,3),true,(38907/125000)⟩,
   ⟨areaIndex (0,3,9),true,(345039/1000000)⟩, ⟨areaIndex (0,2,9),true,(37831/125000)⟩, ⟨areaIndex (0,2,8),true,(28861/100000)⟩,
   ⟨areaIndex (0,2,8),false,(600071/1000000)⟩, ⟨areaIndex (4,7,8),true,(47193/500000)⟩, ⟨areaIndex (5,7,9),true,(114043/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(11643/125000)⟩, ⟨areaIndex (0,3,8),true,(159039/1000000)⟩, ⟨areaIndex (4,5,8),true,(52713/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[46, 43, 7],⟨areaIndex (2,4,7),true,(140193/500000)⟩⟩, .regular ⟨.polynomial 25,[46, 16, 9],⟨areaIndex (2,5,9),true,(314081/1000000)⟩⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [79, 18] ⟨areaIndex (0,1,4),true,(127587/1000000)⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(38907/125000)⟩⟩,
   .regular ⟨.polynomial 28,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[37, 59, 69, 83, 9, 65, 47],⟨areaIndex (2,7,9),true,(118737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, false⟩,[36, 52, 18, 11, 3, 33],⟨areaIndex (1,4,8),false,(85373/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,5, false⟩,[37, 53, 19, 12, 86, 33, 32],⟨areaIndex (1,5,8),false,(18911/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[38, 54, 20, 13, 83, 60],⟨areaIndex (2,3,8),true,(111849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 52, 73, 27, 76, 57, 20],⟨areaIndex (4,5,7),true,(25787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,3, true⟩,[39, 4, 73, 28, 85, 13],⟨areaIndex (0,3,7),true,(28803/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[3, 45, 65, 66, 71, 9, 53],⟨areaIndex (2,7,9),true,(6009/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(6009/50000)⟩, ⟨areaIndex (0,3,7),true,(28803/200000)⟩, ⟨areaIndex (4,5,7),true,(25787/125000)⟩,
   ⟨areaIndex (2,3,8),true,(111849/1000000)⟩, ⟨areaIndex (1,5,8),false,(18911/25000)⟩, ⟨areaIndex (1,4,8),false,(85373/200000)⟩,
   ⟨areaIndex (2,7,9),true,(118737/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(38907/125000)⟩,
   ⟨areaIndex (0,1,4),true,(127587/1000000)⟩, ⟨areaIndex (2,5,9),true,(314081/1000000)⟩, ⟨areaIndex (2,4,7),true,(140193/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[36, 2, 57, 11, 86, 85],⟨areaIndex (0,2,7),true,(25689/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[37, 3, 58, 12, 44, 82, 81],⟨areaIndex (0,3,7),false,(239193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[38, 4, 59, 13, 38],⟨areaIndex (2,4,7),false,(582571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[39, 26, 59, 61, 16, 11],⟨areaIndex (1,2,8),true,(5453/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 23, 59, 62, 65, 55, 53],⟨areaIndex (3,8,9),true,(30673/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[17, 51, 60, 62, 99, 96, 94],⟨areaIndex (0,1,7),true,(61463/500000)⟩⟩,
   .regular ⟨.polynomial 29,[82, 25],⟨areaIndex (0,2,4),true,(173559/250000)⟩⟩, .regular ⟨.polynomial 30,[26, 53],⟨areaIndex (2,4,5),true,(173559/250000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 9, 77],⟨areaIndex (0,1,3),true,(359941/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 85, 75],⟨areaIndex (0,1,8),true,(154463/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 85, 75],⟨areaIndex (0,1,9),true,(154463/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 87, 66],⟨areaIndex (0,2,8),true,(72189/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72189/250000)⟩, ⟨areaIndex (0,1,9),true,(154463/500000)⟩, ⟨areaIndex (0,1,8),true,(154463/500000)⟩,
   ⟨areaIndex (0,1,3),true,(359941/1000000)⟩, ⟨areaIndex (2,4,5),true,(173559/250000)⟩, ⟨areaIndex (0,2,4),true,(173559/250000)⟩,
   ⟨areaIndex (0,1,7),true,(61463/500000)⟩, ⟨areaIndex (3,8,9),true,(30673/250000)⟩, ⟨areaIndex (1,2,8),true,(5453/40000)⟩,
   ⟨areaIndex (2,4,7),false,(582571/1000000)⟩, ⟨areaIndex (0,3,7),false,(239193/500000)⟩, ⟨areaIndex (0,2,7),true,(25689/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 35,[8, 37, 70],⟨areaIndex (1,2,4),true,(177889/500000)⟩⟩, .regular ⟨.polynomial 36,[81, 34, 8],⟨areaIndex (1,3,9),true,(77209/250000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 69, 64],⟨areaIndex (2,3,7),true,(297849/1000000)⟩⟩, .regular ⟨.polynomial 38,[72, 15, 35],⟨areaIndex (2,5,9),true,(327223/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[66, 11, 61],⟨areaIndex (3,7,9),true,(77173/250000)⟩⟩, .regular ⟨.polynomial 3,[104, 75, 5, 81, 59],⟨areaIndex (2,3,8),true,(111869/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 75, 103, 29, 54],⟨areaIndex (0,2,7),true,(102781/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 75, 27, 77, 55],⟨areaIndex (1,2,8),true,(145383/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[84, 4, 81, 12, 27],⟨areaIndex (2,4,9),true,(113803/1000000)⟩⟩, .regular ⟨.polynomial 42,[112, 13, 100, 29, 58],⟨areaIndex (0,2,5),true,(106037/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 5, 97, 7, 20],⟨areaIndex (2,7,9),true,(4969/40000)⟩⟩, .regular ⟨.polynomial 11,[16, 91, 81, 14, 11, 94, 63],⟨areaIndex (0,4,8),true,(201717/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(201717/1000000)⟩, ⟨areaIndex (2,7,9),true,(4969/40000)⟩, ⟨areaIndex (0,2,5),true,(106037/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(113803/1000000)⟩, ⟨areaIndex (1,2,8),true,(145383/1000000)⟩, ⟨areaIndex (0,2,7),true,(102781/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(111869/1000000)⟩, ⟨areaIndex (3,7,9),true,(77173/250000)⟩, ⟨areaIndex (2,5,9),true,(327223/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(297849/1000000)⟩, ⟨areaIndex (1,3,9),true,(77209/250000)⟩, ⟨areaIndex (1,2,4),true,(177889/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[16, 92, 80, 95, 82, 94, 64],⟨areaIndex (4,5,8),true,(210883/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 83, 93, 18, 15, 89, 64],⟨areaIndex (0,3,8),true,(4333/25000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 5, 100, 13, 15, 84, 68],⟨areaIndex (1,8,9),true,(27491/250000)⟩⟩, .regular ⟨.polynomial 44,[77, 5, 103, 90, 1, 84, 39],⟨areaIndex (0,3,7),true,(2447/15625)⟩⟩,
   .regular ⟨.polynomial 45,[99, 84, 80, 36, 96, 20, 35],⟨areaIndex (1,4,8),true,(147791/1000000)⟩⟩, .regular ⟨.polynomial 46,[98, 13, 12, 37, 15, 86, 36],⟨areaIndex (1,7,9),true,(10697/62500)⟩⟩,
   .regular ⟨.polynomial 16,[94, 106, 111, 85, 23, 80, 73],⟨areaIndex (4,7,8),true,(94411/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 107, 110, 86, 9, 0, 73],⟨areaIndex (5,7,8),true,(23593/250000)⟩⟩,
   .regular ⟨.polynomial 48,[95, 107, 112, 9, 10, 15, 75],⟨areaIndex (5,7,9),true,(24201/200000)⟩⟩, .regular ⟨.polynomial 17,[75, 9, 91],⟨areaIndex (0,2,8),false,(11743/20000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 110, 89],⟨areaIndex (0,2,8),true,(288781/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 103, 17],⟨areaIndex (1,2,3),true,(87563/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(87563/250000)⟩, ⟨areaIndex (0,2,8),true,(288781/1000000)⟩, ⟨areaIndex (0,2,8),false,(11743/20000)⟩,
   ⟨areaIndex (5,7,9),true,(24201/200000)⟩, ⟨areaIndex (5,7,8),true,(23593/250000)⟩, ⟨areaIndex (4,7,8),true,(94411/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(10697/62500)⟩, ⟨areaIndex (1,4,8),true,(147791/1000000)⟩, ⟨areaIndex (0,3,7),true,(2447/15625)⟩,
   ⟨areaIndex (1,8,9),true,(27491/250000)⟩, ⟨areaIndex (0,3,8),true,(4333/25000)⟩, ⟨areaIndex (4,5,8),true,(210883/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 22,[16, 7, 94],⟨areaIndex (1,2,4),true,(193087/500000)⟩⟩, .regular ⟨.polynomial 24,[95, 92, 6],⟨areaIndex (2,4,7),true,(280411/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[95, 93, 6],⟨areaIndex (2,5,8),true,(70093/250000)⟩⟩, .regular ⟨.polynomial 25,[96, 16, 6],⟨areaIndex (2,5,9),true,(33823/100000)⟩⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 45] ⟨areaIndex (0,1,4),true,(180021/1000000)⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(87563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, false⟩,[84, 100, 18, 7, 1, 81],⟨areaIndex (1,4,8),false,(84237/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[85, 101, 19, 8, 130, 107],⟨areaIndex (2,3,8),true,(1748/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[10, 99, 120, 25, 123, 36, 19],⟨areaIndex (4,5,7),true,(104433/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[84, 103, 16, 25, 3, 81],⟨areaIndex (2,5,8),false,(113267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[82, 1, 103, 8, 39, 24],⟨areaIndex (0,2,7),true,(106929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[83, 2, 104, 9, 90, 128, 127],⟨areaIndex (0,3,7),false,(239179/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(239179/500000)⟩, ⟨areaIndex (0,2,7),true,(106929/1000000)⟩, ⟨areaIndex (2,5,8),false,(113267/200000)⟩,
   ⟨areaIndex (4,5,7),true,(104433/500000)⟩, ⟨areaIndex (2,3,8),true,(1748/15625)⟩, ⟨areaIndex (1,4,8),false,(84237/200000)⟩,
   ⟨areaIndex (1,2,5),true,(87563/250000)⟩, ⟨areaIndex (0,1,4),true,(180021/1000000)⟩, ⟨areaIndex (2,5,9),true,(33823/100000)⟩,
   ⟨areaIndex (2,5,8),true,(70093/250000)⟩, ⟨areaIndex (2,4,7),true,(280411/1000000)⟩, ⟨areaIndex (1,2,4),true,(193087/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[84, 3, 105, 10, 84],⟨areaIndex (2,4,7),false,(580001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[85, 24, 10, 107, 12, 7],⟨areaIndex (1,2,8),true,(159713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 19, 105, 108, 111, 101, 33],⟨areaIndex (3,8,9),true,(25517/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 19, 106, 108, 145, 142, 41],⟨areaIndex (0,1,7),true,(64229/500000)⟩⟩,
   .regular ⟨.polynomial 29,[128, 21],⟨areaIndex (0,2,4),true,(694261/1000000)⟩⟩, .regular ⟨.polynomial 50,[103, 21],⟨areaIndex (2,3,5),true,(347111/500000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 22],⟨areaIndex (2,4,5),true,(695633/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 27, 124],⟨areaIndex (0,1,3),true,(189033/500000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 132, 122],⟨areaIndex (0,1,8),true,(157229/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 132, 27],⟨areaIndex (0,1,9),true,(39261/100000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 134, 113],⟨areaIndex (0,2,8),true,(292929/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 30, 117],⟨areaIndex (1,2,4),true,(50063/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(50063/125000)⟩, ⟨areaIndex (0,2,8),true,(292929/1000000)⟩, ⟨areaIndex (0,1,9),true,(39261/100000)⟩,
   ⟨areaIndex (0,1,8),true,(157229/500000)⟩, ⟨areaIndex (0,1,3),true,(189033/500000)⟩, ⟨areaIndex (2,4,5),true,(695633/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(347111/500000)⟩, ⟨areaIndex (0,2,4),true,(694261/1000000)⟩, ⟨areaIndex (0,1,7),true,(64229/500000)⟩,
   ⟨areaIndex (3,8,9),true,(25517/200000)⟩, ⟨areaIndex (1,2,8),true,(159713/1000000)⟩, ⟨areaIndex (2,4,7),false,(580001/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[128, 33, 9],⟨areaIndex (1,3,9),true,(330549/1000000)⟩⟩, .regular ⟨.polynomial 37,[17, 116, 111],⟨areaIndex (2,3,7),true,(18617/62500)⟩⟩,
   .regular ⟨.polynomial 39,[112, 11, 107],⟨areaIndex (3,7,9),true,(62717/200000)⟩⟩, .regular ⟨.polynomial 3,[150, 121, 4, 127, 105],⟨areaIndex (2,3,8),true,(28107/250000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 121, 42, 26, 100],⟨areaIndex (0,2,7),true,(26733/250000)⟩⟩, .regular ⟨.polynomial 40,[5, 26, 23, 123, 101],⟨areaIndex (1,2,8),true,(164269/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[130, 26, 127, 11, 73],⟨areaIndex (2,4,9),true,(5769/50000)⟩⟩, .regular ⟨.polynomial 42,[158, 12, 146, 25, 104],⟨areaIndex (0,2,5),true,(110297/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 5, 143, 6, 20],⟨areaIndex (2,7,9),true,(128009/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 137, 127, 13, 10, 140, 109],⟨areaIndex (0,4,8),true,(205023/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 138, 31, 141, 128, 140, 110],⟨areaIndex (4,5,8),true,(105679/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 129, 139, 18, 14, 135, 110],⟨areaIndex (0,3,8),true,(176337/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(176337/1000000)⟩, ⟨areaIndex (4,5,8),true,(105679/500000)⟩, ⟨areaIndex (0,4,8),true,(205023/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(128009/1000000)⟩, ⟨areaIndex (0,2,5),true,(110297/1000000)⟩, ⟨areaIndex (2,4,9),true,(5769/50000)⟩,
   ⟨areaIndex (1,2,8),true,(164269/1000000)⟩, ⟨areaIndex (0,2,7),true,(26733/250000)⟩, ⟨areaIndex (2,3,8),true,(28107/250000)⟩,
   ⟨areaIndex (3,7,9),true,(62717/200000)⟩, ⟨areaIndex (2,3,7),true,(18617/62500)⟩, ⟨areaIndex (1,3,9),true,(330549/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[15, 5, 146, 12, 14, 130, 114],⟨areaIndex (1,8,9),true,(62391/500000)⟩⟩, .regular ⟨.polynomial 44,[123, 5, 149, 19, 1, 130, 27],⟨areaIndex (0,3,7),true,(16107/100000)⟩⟩,
   .regular ⟨.polynomial 45,[145, 35, 126, 32, 142, 19, 81],⟨areaIndex (1,4,8),true,(19019/125000)⟩⟩, .regular ⟨.polynomial 46,[144, 35, 12, 33, 14, 132, 82],⟨areaIndex (1,7,9),true,(189669/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[140, 152, 157, 131, 23, 126, 119],⟨areaIndex (4,7,8),true,(94413/1000000)⟩⟩, .regular ⟨.polynomial 47,[22, 153, 156, 132, 9, 0, 119],⟨areaIndex (5,7,8),true,(1484/15625)⟩⟩,
   .regular ⟨.polynomial 48,[24, 153, 158, 9, 10, 15, 121],⟨areaIndex (5,7,9),true,(61741/500000)⟩⟩, .regular ⟨.polynomial 17,[121, 9, 137],⟨areaIndex (0,2,8),false,(145961/250000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 156, 135],⟨areaIndex (0,2,8),true,(73233/250000)⟩⟩, .regular ⟨.polynomial 21,[15, 149, 17],⟨areaIndex (1,2,3),true,(369697/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 7, 140],⟨areaIndex (1,2,4),true,(409421/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 138, 133],⟨areaIndex (2,3,7),true,(74607/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(74607/250000)⟩, ⟨areaIndex (1,2,4),true,(409421/1000000)⟩, ⟨areaIndex (1,2,3),true,(369697/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(73233/250000)⟩, ⟨areaIndex (0,2,8),false,(145961/250000)⟩, ⟨areaIndex (5,7,9),true,(61741/500000)⟩,
   ⟨areaIndex (5,7,8),true,(1484/15625)⟩, ⟨areaIndex (4,7,8),true,(94413/1000000)⟩, ⟨areaIndex (1,7,9),true,(189669/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(19019/125000)⟩, ⟨areaIndex (0,3,7),true,(16107/100000)⟩, ⟨areaIndex (1,8,9),true,(62391/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[142, 139, 7],⟨areaIndex (2,4,7),true,(280413/1000000)⟩⟩, .regular ⟨.polynomial 49,[142, 140, 7],⟨areaIndex (2,5,8),true,(17561/62500)⟩⟩,
   .regular ⟨.polynomial 25,[143, 17, 7],⟨areaIndex (2,5,9),true,(344491/1000000)⟩⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 44] ⟨areaIndex (0,1,4),true,(18499/100000)⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(369697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, false⟩,[131, 147, 19, 8, 1, 128],⟨areaIndex (1,4,8),false,(417007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[10, 145, 166, 25, 169, 35, 19],⟨areaIndex (4,5,7),true,(21067/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[130, 149, 16, 25, 2, 127],⟨areaIndex (2,5,8),false,(11181/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[128, 1, 149, 7, 39, 24],⟨areaIndex (0,2,7),true,(108287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[129, 2, 150, 8, 136, 174, 173],⟨areaIndex (0,3,7),false,(119589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[130, 3, 151, 9, 130],⟨areaIndex (2,4,7),false,(578197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[131, 24, 9, 153, 12, 6],⟨areaIndex (1,2,8),true,(33887/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(33887/200000)⟩, ⟨areaIndex (2,4,7),false,(578197/1000000)⟩, ⟨areaIndex (0,3,7),false,(119589/250000)⟩,
   ⟨areaIndex (0,2,7),true,(108287/1000000)⟩, ⟨areaIndex (2,5,8),false,(11181/20000)⟩, ⟨areaIndex (4,5,7),true,(21067/100000)⟩,
   ⟨areaIndex (1,4,8),false,(417007/1000000)⟩, ⟨areaIndex (1,2,5),true,(369697/1000000)⟩, ⟨areaIndex (0,1,4),true,(18499/100000)⟩,
   ⟨areaIndex (2,5,9),true,(344491/1000000)⟩, ⟨areaIndex (2,5,8),true,(17561/62500)⟩, ⟨areaIndex (2,4,7),true,(280413/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 19, 151, 154, 157, 147, 33],⟨areaIndex (3,8,9),true,(128479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 19, 152, 154, 191, 188, 40],⟨areaIndex (0,1,7),true,(1623/12500)⟩⟩,
   .regular ⟨.polynomial 29,[174, 21],⟨areaIndex (0,2,4),true,(694263/1000000)⟩⟩, .regular ⟨.polynomial 50,[149, 21],⟨areaIndex (2,3,5),true,(347413/500000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 22],⟨areaIndex (2,4,5),true,(696239/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 27, 170],⟨areaIndex (0,1,3),true,(38391/100000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 178, 168],⟨areaIndex (0,1,8),true,(987/3125)⟩⟩, .regular ⟨.polynomial 33,[5, 178, 27],⟨areaIndex (0,1,9),true,(412509/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 180, 159],⟨areaIndex (0,2,8),true,(294287/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 30, 163],⟨areaIndex (1,2,4),true,(414587/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[174, 33, 9],⟨areaIndex (1,3,9),true,(346261/1000000)⟩⟩, .regular ⟨.polynomial 39,[157, 10, 152],⟨areaIndex (3,7,9),true,(314479/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(314479/1000000)⟩, ⟨areaIndex (1,3,9),true,(346261/1000000)⟩, ⟨areaIndex (1,2,4),true,(414587/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(294287/1000000)⟩, ⟨areaIndex (0,1,9),true,(412509/1000000)⟩, ⟨areaIndex (0,1,8),true,(987/3125)⟩,
   ⟨areaIndex (0,1,3),true,(38391/100000)⟩, ⟨areaIndex (2,4,5),true,(696239/1000000)⟩, ⟨areaIndex (2,3,5),true,(347413/500000)⟩,
   ⟨areaIndex (0,2,4),true,(694263/1000000)⟩, ⟨areaIndex (0,1,7),true,(1623/12500)⟩, ⟨areaIndex (3,8,9),true,(128479/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 3,[195, 166, 3, 172, 150],⟨areaIndex (2,3,8),true,(112609/1000000)⟩⟩, .regular ⟨.polynomial 40,[3, 23, 20, 167, 145],⟨areaIndex (1,2,8),true,(171081/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[174, 23, 171, 9, 117],⟨areaIndex (2,4,9),true,(116257/1000000)⟩⟩, .regular ⟨.polynomial 42,[202, 10, 190, 22, 148],⟨areaIndex (0,2,5),true,(112411/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 4, 187, 28, 18],⟨areaIndex (2,7,9),true,(16151/125000)⟩⟩, .regular ⟨.polynomial 11,[14, 181, 171, 11, 8, 184, 153],⟨areaIndex (0,4,8),true,(20609/100000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 172, 182, 15, 11, 178, 153],⟨areaIndex (0,3,8),true,(177247/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 4, 189, 9, 11, 173, 157],⟨areaIndex (1,8,9),true,(128861/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[182, 4, 192, 27, 13, 173, 24],⟨areaIndex (0,1,7),true,(132741/1000000)⟩⟩, .regular ⟨.polynomial 44,[167, 5, 193, 17, 2, 174, 25],⟨areaIndex (0,3,7),true,(40943/250000)⟩⟩,
   .regular ⟨.polynomial 45,[189, 32, 170, 29, 186, 17, 125],⟨areaIndex (1,4,8),true,(30861/200000)⟩⟩, .regular ⟨.polynomial 46,[188, 32, 11, 30, 12, 176, 126],⟨areaIndex (1,7,9),true,(199009/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(199009/1000000)⟩, ⟨areaIndex (1,4,8),true,(30861/200000)⟩, ⟨areaIndex (0,3,7),true,(40943/250000)⟩,
   ⟨areaIndex (0,1,7),true,(132741/1000000)⟩, ⟨areaIndex (1,8,9),true,(128861/1000000)⟩, ⟨areaIndex (0,3,8),true,(177247/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(20609/100000)⟩, ⟨areaIndex (2,7,9),true,(16151/125000)⟩, ⟨areaIndex (0,2,5),true,(112411/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(116257/1000000)⟩, ⟨areaIndex (1,2,8),true,(171081/1000000)⟩, ⟨areaIndex (2,3,8),true,(112609/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[19, 196, 199, 175, 8, 43, 162],⟨areaIndex (5,7,8),true,(47633/500000)⟩⟩, .regular ⟨.polynomial 48,[21, 196, 201, 8, 9, 13, 164],⟨areaIndex (5,7,9),true,(124517/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 4, 191],⟨areaIndex (0,1,3),true,(389513/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 199, 189],⟨areaIndex (0,1,8),true,(318741/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 199, 4],⟨areaIndex (0,1,9),true,(1699/4000)⟩⟩, .regular ⟨.polynomial 17,[167, 11, 183],⟨areaIndex (0,2,8),false,(582777/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 194, 17],⟨areaIndex (1,2,3),true,(37669/100000)⟩⟩, .regular ⟨.polynomial 22,[17, 8, 185],⟨areaIndex (1,2,4),true,(209193/500000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 183, 178],⟨areaIndex (2,3,7),true,(298609/1000000)⟩⟩, .regular ⟨.polynomial 49,[186, 184, 8],⟨areaIndex (2,5,8),true,(140633/500000)⟩⟩,
   .regular ⟨.polynomial 25,[187, 17, 8],⟨areaIndex (2,5,9),true,(13869/40000)⟩⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 41] ⟨areaIndex (0,1,4),true,(47203/250000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(47203/250000)⟩, ⟨areaIndex (2,5,9),true,(13869/40000)⟩, ⟨areaIndex (2,5,8),true,(140633/500000)⟩,
   ⟨areaIndex (2,3,7),true,(298609/1000000)⟩, ⟨areaIndex (1,2,4),true,(209193/500000)⟩, ⟨areaIndex (1,2,3),true,(37669/100000)⟩,
   ⟨areaIndex (0,2,8),false,(582777/1000000)⟩, ⟨areaIndex (0,1,9),true,(1699/4000)⟩, ⟨areaIndex (0,1,8),true,(318741/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(389513/1000000)⟩, ⟨areaIndex (5,7,9),true,(124517/1000000)⟩, ⟨areaIndex (5,7,8),true,(47633/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(37669/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[176, 24, 18, 28, 212, 32, 186],⟨areaIndex (4,5,8),true,(105943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, false⟩,[176, 192, 20, 29, 2, 173],⟨areaIndex (1,4,8),false,(103853/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[9, 190, 211, 42, 214, 34, 1],⟨areaIndex (4,5,7),true,(42271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[175, 194, 17, 26, 3, 172],⟨areaIndex (2,5,8),false,(277883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[173, 1, 194, 52, 38, 25],⟨areaIndex (0,2,7),true,(108959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[174, 2, 195, 53, 174],⟨areaIndex (2,4,7),false,(72189/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[175, 5, 9, 197, 11, 6],⟨areaIndex (1,2,8),true,(86583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 63, 195, 198, 201, 191, 32],⟨areaIndex (3,8,9),true,(64333/500000)⟩⟩, .regular ⟨.polynomial 50,[191, 20],⟨areaIndex (2,3,5),true,(173779/250000)⟩⟩,
   .regular ⟨.polynomial 30,[65, 21],⟨areaIndex (2,4,5),true,(696529/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 219, 198],⟨areaIndex (0,2,8),true,(294959/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(294959/1000000)⟩, ⟨areaIndex (2,4,5),true,(696529/1000000)⟩, ⟨areaIndex (2,3,5),true,(173779/250000)⟩,
   ⟨areaIndex (3,8,9),true,(64333/500000)⟩, ⟨areaIndex (1,2,8),true,(86583/500000)⟩, ⟨areaIndex (2,4,7),false,(72189/125000)⟩,
   ⟨areaIndex (0,2,7),true,(108959/1000000)⟩, ⟨areaIndex (2,5,8),false,(277883/500000)⟩, ⟨areaIndex (4,5,7),true,(42271/200000)⟩,
   ⟨areaIndex (1,4,8),false,(103853/250000)⟩, ⟨areaIndex (4,5,8),true,(105943/500000)⟩, ⟨areaIndex (1,2,5),true,(37669/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[4, 25, 202],⟨areaIndex (1,2,4),true,(420471/1000000)⟩⟩, .regular ⟨.polynomial 36,[213, 29, 4],⟨areaIndex (1,3,9),true,(350527/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[196, 5, 191],⟨areaIndex (3,7,9),true,(157333/500000)⟩⟩, .regular ⟨.polynomial 3,[234, 205, 3, 211, 189],⟨areaIndex (2,3,8),true,(112699/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 18, 15, 206, 184],⟨areaIndex (1,2,8),true,(173831/1000000)⟩⟩, .regular ⟨.polynomial 41,[213, 18, 210, 6, 156],⟨areaIndex (2,4,9),true,(58289/500000)⟩⟩,
   .regular ⟨.polynomial 42,[241, 7, 229, 17, 187],⟨areaIndex (0,2,5),true,(113179/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 4, 226, 22, 57],⟨areaIndex (2,7,9),true,(2027/15625)⟩⟩,
   .regular ⟨.polynomial 11,[53, 220, 210, 29, 8, 223, 192],⟨areaIndex (0,4,8),true,(103491/500000)⟩⟩, .regular ⟨.polynomial 13,[30, 211, 221, 54, 29, 217, 192],⟨areaIndex (0,3,8),true,(4459/25000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 4, 228, 9, 29, 212, 196],⟨areaIndex (1,8,9),true,(131271/1000000)⟩⟩, .regular ⟨.polynomial 52,[221, 4, 231, 22, 31, 212, 18],⟨areaIndex (0,1,7),true,(13531/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(13531/100000)⟩, ⟨areaIndex (1,8,9),true,(131271/1000000)⟩, ⟨areaIndex (0,3,8),true,(4459/25000)⟩,
   ⟨areaIndex (0,4,8),true,(103491/500000)⟩, ⟨areaIndex (2,7,9),true,(2027/15625)⟩, ⟨areaIndex (0,2,5),true,(113179/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(58289/500000)⟩, ⟨areaIndex (1,2,8),true,(173831/1000000)⟩, ⟨areaIndex (2,3,8),true,(112699/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(157333/500000)⟩, ⟨areaIndex (1,3,9),true,(350527/1000000)⟩, ⟨areaIndex (1,2,4),true,(420471/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[206, 5, 232, 14, 2, 213, 19],⟨areaIndex (0,3,7),true,(165103/1000000)⟩⟩, .regular ⟨.polynomial 45,[228, 27, 209, 24, 225, 14, 164],⟨areaIndex (1,4,8),true,(77549/500000)⟩⟩,
   .regular ⟨.polynomial 46,[227, 27, 11, 25, 12, 215, 165],⟨areaIndex (1,7,9),true,(101089/500000)⟩⟩, .regular ⟨.polynomial 47,[16, 235, 238, 214, 8, 82, 201],⟨areaIndex (5,7,8),true,(95379/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 235, 240, 8, 9, 13, 203],⟨areaIndex (5,7,9),true,(124893/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 4, 230],⟨areaIndex (0,1,3),true,(393413/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 238, 228],⟨areaIndex (0,1,8),true,(32131/100000)⟩⟩, .regular ⟨.polynomial 55,[7, 238, 4],⟨areaIndex (0,1,9),true,(53811/125000)⟩⟩,
   .regular ⟨.polynomial 17,[206, 11, 222],⟨areaIndex (0,2,8),false,(116377/200000)⟩⟩, .regular ⟨.polynomial 21,[16, 233, 17],⟨areaIndex (1,2,3),true,(37953/100000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 8, 224],⟨areaIndex (1,2,4),true,(421929/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 222, 217],⟨areaIndex (2,3,7),true,(298699/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(298699/1000000)⟩, ⟨areaIndex (1,2,4),true,(421929/1000000)⟩, ⟨areaIndex (1,2,3),true,(37953/100000)⟩,
   ⟨areaIndex (0,2,8),false,(116377/200000)⟩, ⟨areaIndex (0,1,9),true,(53811/125000)⟩, ⟨areaIndex (0,1,8),true,(32131/100000)⟩,
   ⟨areaIndex (0,1,3),true,(393413/1000000)⟩, ⟨areaIndex (5,7,9),true,(124893/1000000)⟩, ⟨areaIndex (5,7,8),true,(95379/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(101089/500000)⟩, ⟨areaIndex (1,4,8),true,(77549/500000)⟩, ⟨areaIndex (0,3,7),true,(165103/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[225, 223, 8],⟨areaIndex (2,5,8),true,(281379/1000000)⟩⟩, .regular ⟨.polynomial 25,[226, 17, 8],⟨areaIndex (2,5,9),true,(347621/1000000)⟩⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 35] ⟨areaIndex (0,1,4),true,(95417/500000)⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(37953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[215, 24, 18, 28, 251, 29, 225],⟨areaIndex (4,5,8),true,(212691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, false⟩,[215, 231, 20, 29, 2, 212],⟨areaIndex (1,4,8),false,(414607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[9, 229, 250, 36, 253, 31, 1],⟨areaIndex (4,5,7),true,(211871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[214, 233, 17, 26, 3, 211],⟨areaIndex (2,5,8),false,(22181/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[212, 1, 233, 91, 77, 25],⟨areaIndex (0,2,7),true,(109203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[213, 2, 234, 92, 213],⟨areaIndex (2,4,7),false,(144249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[214, 5, 9, 236, 11, 6],⟨areaIndex (1,2,8),true,(3493/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 102, 234, 237, 240, 230, 32],⟨areaIndex (3,8,9),true,(16091/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(16091/125000)⟩, ⟨areaIndex (1,2,8),true,(3493/20000)⟩, ⟨areaIndex (2,4,7),false,(144249/250000)⟩,
   ⟨areaIndex (0,2,7),true,(109203/1000000)⟩, ⟨areaIndex (2,5,8),false,(22181/40000)⟩, ⟨areaIndex (4,5,7),true,(211871/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(414607/1000000)⟩, ⟨areaIndex (4,5,8),true,(212691/1000000)⟩, ⟨areaIndex (1,2,5),true,(37953/100000)⟩,
   ⟨areaIndex (0,1,4),true,(95417/500000)⟩, ⟨areaIndex (2,5,9),true,(347621/1000000)⟩, ⟨areaIndex (2,5,8),true,(281379/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[230, 20],⟨areaIndex (2,3,5),true,(695229/1000000)⟩⟩, .regular ⟨.polynomial 30,[104, 21],⟨areaIndex (2,4,5),true,(348321/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 258, 237],⟨areaIndex (0,2,8),true,(295203/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 25, 241],⟨areaIndex (1,2,4),true,(105687/250000)⟩⟩,
   .regular ⟨.polynomial 36,[252, 29, 4],⟨areaIndex (1,3,9),true,(352999/1000000)⟩⟩, .regular ⟨.polynomial 39,[235, 5, 230],⟨areaIndex (3,7,9),true,(39341/125000)⟩⟩,
   .regular ⟨.polynomial 3,[273, 244, 3, 250, 228],⟨areaIndex (2,3,8),true,(28183/250000)⟩⟩, .regular ⟨.polynomial 40,[3, 18, 15, 245, 223],⟨areaIndex (1,2,8),true,(174911/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[252, 18, 249, 6, 195],⟨areaIndex (2,4,9),true,(58353/500000)⟩⟩, .regular ⟨.polynomial 42,[280, 7, 268, 17, 226],⟨areaIndex (0,2,5),true,(113491/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 4, 265, 22, 96],⟨areaIndex (2,7,9),true,(406/3125)⟩⟩, .regular ⟨.polynomial 11,[92, 259, 249, 29, 8, 262, 231],⟨areaIndex (0,4,8),true,(51889/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(51889/250000)⟩, ⟨areaIndex (2,7,9),true,(406/3125)⟩, ⟨areaIndex (0,2,5),true,(113491/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(58353/500000)⟩, ⟨areaIndex (1,2,8),true,(174911/1000000)⟩, ⟨areaIndex (2,3,8),true,(28183/250000)⟩,
   ⟨areaIndex (3,7,9),true,(39341/125000)⟩, ⟨areaIndex (1,3,9),true,(352999/1000000)⟩, ⟨areaIndex (1,2,4),true,(105687/250000)⟩,
   ⟨areaIndex (0,2,8),true,(295203/1000000)⟩, ⟨areaIndex (2,4,5),true,(348321/500000)⟩, ⟨areaIndex (2,3,5),true,(695229/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 13,[30, 250, 260, 93, 29, 256, 231],⟨areaIndex (0,3,8),true,(89609/500000)⟩⟩, .regular ⟨.polynomial 14,[30, 4, 267, 9, 29, 251, 235],⟨areaIndex (1,8,9),true,(66251/500000)⟩⟩,
   .regular ⟨.polynomial 52,[260, 4, 270, 22, 31, 251, 18],⟨areaIndex (0,1,7),true,(34143/250000)⟩⟩, .regular ⟨.polynomial 44,[245, 5, 271, 14, 2, 252, 19],⟨areaIndex (0,3,7),true,(20711/125000)⟩⟩,
   .regular ⟨.polynomial 45,[267, 27, 248, 24, 264, 14, 203],⟨areaIndex (1,4,8),true,(155419/1000000)⟩⟩, .regular ⟨.polynomial 46,[266, 27, 11, 25, 12, 254, 204],⟨areaIndex (1,7,9),true,(40707/200000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 274, 277, 253, 8, 121, 240],⟨areaIndex (5,7,8),true,(1491/15625)⟩⟩, .regular ⟨.polynomial 48,[18, 274, 279, 8, 9, 13, 242],⟨areaIndex (5,7,9),true,(125041/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 4, 269],⟨areaIndex (0,1,3),true,(19763/50000)⟩⟩, .regular ⟨.polynomial 54,[6, 277, 267],⟨areaIndex (0,1,8),true,(80643/250000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 277, 4],⟨areaIndex (0,1,9),true,(433107/1000000)⟩⟩, .regular ⟨.polynomial 17,[245, 11, 261],⟨areaIndex (0,2,8),false,(581311/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(581311/1000000)⟩, ⟨areaIndex (0,1,9),true,(433107/1000000)⟩, ⟨areaIndex (0,1,8),true,(80643/250000)⟩,
   ⟨areaIndex (0,1,3),true,(19763/50000)⟩, ⟨areaIndex (5,7,9),true,(125041/1000000)⟩, ⟨areaIndex (5,7,8),true,(1491/15625)⟩,
   ⟨areaIndex (1,7,9),true,(40707/200000)⟩, ⟨areaIndex (1,4,8),true,(155419/1000000)⟩, ⟨areaIndex (0,3,7),true,(20711/125000)⟩,
   ⟨areaIndex (0,1,7),true,(34143/250000)⟩, ⟨areaIndex (1,8,9),true,(66251/500000)⟩, ⟨areaIndex (0,3,8),true,(89609/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[16, 272, 17],⟨areaIndex (1,2,3),true,(380643/1000000)⟩⟩, .regular ⟨.polynomial 22,[17, 8, 263],⟨areaIndex (1,2,4),true,(42333/100000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 261, 256],⟨areaIndex (2,3,7),true,(74683/250000)⟩⟩, .regular ⟨.polynomial 49,[264, 262, 8],⟨areaIndex (2,5,8),true,(17589/62500)⟩⟩,
   .regular ⟨.polynomial 25,[265, 17, 8],⟨areaIndex (2,5,9),true,(347961/1000000)⟩⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 35] ⟨areaIndex (0,1,4),true,(95919/500000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(380643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[254, 24, 18, 28, 290, 29, 264],⟨areaIndex (4,5,8),true,(213289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, false⟩,[254, 270, 20, 29, 2, 251],⟨areaIndex (1,4,8),false,(207143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[9, 268, 289, 36, 292, 31, 1],⟨areaIndex (4,5,7),true,(212169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[253, 272, 17, 26, 3, 250],⟨areaIndex (2,5,8),false,(554027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[251, 1, 272, 130, 116, 25],⟨areaIndex (0,2,7),true,(109303/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(109303/1000000)⟩, ⟨areaIndex (2,5,8),false,(554027/1000000)⟩, ⟨areaIndex (4,5,7),true,(212169/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(207143/500000)⟩, ⟨areaIndex (4,5,8),true,(213289/1000000)⟩, ⟨areaIndex (1,2,5),true,(380643/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(95919/500000)⟩, ⟨areaIndex (2,5,9),true,(347961/1000000)⟩, ⟨areaIndex (2,5,8),true,(17589/62500)⟩,
   ⟨areaIndex (2,3,7),true,(74683/250000)⟩, ⟨areaIndex (1,2,4),true,(42333/100000)⟩, ⟨areaIndex (1,2,3),true,(380643/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[252, 2, 273, 131, 252],⟨areaIndex (2,4,7),false,(288349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[253, 5, 9, 275, 11, 6],⟨areaIndex (1,2,8),true,(43809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 141, 273, 276, 279, 269, 32],⟨areaIndex (3,8,9),true,(32189/250000)⟩⟩, .regular ⟨.polynomial 50,[269, 20],⟨areaIndex (2,3,5),true,(347637/500000)⟩⟩,
   .regular ⟨.polynomial 30,[143, 21],⟨areaIndex (2,4,5),true,(696687/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 297, 276],⟨areaIndex (0,2,8),true,(295303/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 25, 280],⟨areaIndex (1,2,4),true,(84731/200000)⟩⟩, .regular ⟨.polynomial 36,[291, 29, 4],⟨areaIndex (1,3,9),true,(177129/500000)⟩⟩,
   .regular ⟨.polynomial 39,[274, 5, 269],⟨areaIndex (3,7,9),true,(78689/250000)⟩⟩, .regular ⟨.polynomial 3,[312, 283, 3, 289, 267],⟨areaIndex (2,3,8),true,(56373/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 18, 15, 284, 262],⟨areaIndex (1,2,8),true,(175339/1000000)⟩⟩, .regular ⟨.polynomial 41,[291, 18, 288, 6, 234],⟨areaIndex (2,4,9),true,(23351/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(23351/200000)⟩, ⟨areaIndex (1,2,8),true,(175339/1000000)⟩, ⟨areaIndex (2,3,8),true,(56373/500000)⟩,
   ⟨areaIndex (3,7,9),true,(78689/250000)⟩, ⟨areaIndex (1,3,9),true,(177129/500000)⟩, ⟨areaIndex (1,2,4),true,(84731/200000)⟩,
   ⟨areaIndex (0,2,8),true,(295303/1000000)⟩, ⟨areaIndex (2,4,5),true,(696687/1000000)⟩, ⟨areaIndex (2,3,5),true,(347637/500000)⟩,
   ⟨areaIndex (3,8,9),true,(32189/250000)⟩, ⟨areaIndex (1,2,8),true,(43809/250000)⟩, ⟨areaIndex (2,4,7),false,(288349/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[319, 7, 307, 17, 265],⟨areaIndex (0,2,5),true,(113613/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 4, 304, 22, 135],⟨areaIndex (2,7,9),true,(129999/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[131, 298, 288, 29, 8, 301, 270],⟨areaIndex (0,4,8),true,(12989/62500)⟩⟩, .regular ⟨.polynomial 13,[30, 289, 299, 132, 29, 295, 270],⟨areaIndex (0,3,8),true,(11227/62500)⟩⟩,
   .regular ⟨.polynomial 14,[30, 4, 306, 9, 29, 290, 274],⟨areaIndex (1,8,9),true,(133059/1000000)⟩⟩, .regular ⟨.polynomial 52,[299, 4, 309, 22, 31, 290, 18],⟨areaIndex (0,1,7),true,(68557/500000)⟩⟩,
   .regular ⟨.polynomial 44,[284, 5, 310, 14, 2, 291, 19],⟨areaIndex (0,3,7),true,(82967/500000)⟩⟩, .regular ⟨.polynomial 45,[306, 27, 287, 24, 303, 14, 242],⟨areaIndex (1,4,8),true,(31109/200000)⟩⟩,
   .regular ⟨.polynomial 46,[305, 27, 11, 25, 12, 293, 243],⟨areaIndex (1,7,9),true,(204097/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 313, 316, 292, 8, 160, 279],⟨areaIndex (5,7,8),true,(47721/500000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 313, 318, 8, 9, 13, 281],⟨areaIndex (5,7,9),true,(1251/10000)⟩⟩, .regular ⟨.polynomial 53,[5, 4, 308],⟨areaIndex (0,1,3),true,(24753/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(24753/62500)⟩, ⟨areaIndex (5,7,9),true,(1251/10000)⟩, ⟨areaIndex (5,7,8),true,(47721/500000)⟩,
   ⟨areaIndex (1,7,9),true,(204097/1000000)⟩, ⟨areaIndex (1,4,8),true,(31109/200000)⟩, ⟨areaIndex (0,3,7),true,(82967/500000)⟩,
   ⟨areaIndex (0,1,7),true,(68557/500000)⟩, ⟨areaIndex (1,8,9),true,(133059/1000000)⟩, ⟨areaIndex (0,3,8),true,(11227/62500)⟩,
   ⟨areaIndex (0,4,8),true,(12989/62500)⟩, ⟨areaIndex (2,7,9),true,(129999/1000000)⟩, ⟨areaIndex (0,2,5),true,(113613/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[6, 316, 306],⟨areaIndex (0,1,8),true,(161557/500000)⟩⟩, .regular ⟨.polynomial 55,[7, 316, 4],⟨areaIndex (0,1,9),true,(434211/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[284, 11, 300],⟨areaIndex (0,2,8),false,(581043/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 311, 17],⟨areaIndex (1,2,3),true,(76217/200000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 8, 302],⟨areaIndex (1,2,4),true,(105971/250000)⟩⟩, .regular ⟨.polynomial 51,[19, 300, 295],⟨areaIndex (2,3,7),true,(149373/500000)⟩⟩,
   .regular ⟨.polynomial 49,[303, 301, 8],⟨areaIndex (2,5,8),true,(140721/500000)⟩⟩, .regular ⟨.polynomial 25,[304, 17, 8],⟨areaIndex (2,5,9),true,(348099/1000000)⟩⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 35] ⟨areaIndex (0,1,4),true,(192261/1000000)⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(76217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[293, 24, 18, 28, 329, 29, 303],⟨areaIndex (4,5,8),true,(26697/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, false⟩,[293, 309, 20, 29, 2, 290],⟨areaIndex (1,4,8),false,(207077/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(207077/500000)⟩, ⟨areaIndex (4,5,8),true,(26697/125000)⟩, ⟨areaIndex (1,2,5),true,(76217/200000)⟩,
   ⟨areaIndex (0,1,4),true,(192261/1000000)⟩, ⟨areaIndex (2,5,9),true,(348099/1000000)⟩, ⟨areaIndex (2,5,8),true,(140721/500000)⟩,
   ⟨areaIndex (2,3,7),true,(149373/500000)⟩, ⟨areaIndex (1,2,4),true,(105971/250000)⟩, ⟨areaIndex (1,2,3),true,(76217/200000)⟩,
   ⟨areaIndex (0,2,8),false,(581043/1000000)⟩, ⟨areaIndex (0,1,9),true,(434211/1000000)⟩, ⟨areaIndex (0,1,8),true,(161557/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[9, 307, 328, 36, 331, 31, 1],⟨areaIndex (4,5,7),true,(106153/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[292, 311, 17, 26, 3, 289],⟨areaIndex (2,5,8),false,(553831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[290, 1, 311, 169, 155, 25],⟨areaIndex (0,2,7),true,(109341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[291, 2, 312, 170, 291],⟨areaIndex (2,4,7),false,(576561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[292, 5, 9, 314, 11, 6],⟨areaIndex (1,2,8),true,(43867/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 180, 312, 315, 318, 308, 32],⟨areaIndex (3,8,9),true,(128769/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[308, 20],⟨areaIndex (2,3,5),true,(173823/250000)⟩⟩, .regular ⟨.polynomial 30,[182, 21],⟨areaIndex (2,4,5),true,(139341/200000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 336, 315],⟨areaIndex (0,2,8),true,(295341/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 25, 319],⟨areaIndex (1,2,4),true,(424013/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[330, 29, 4],⟨areaIndex (1,3,9),true,(88707/250000)⟩⟩, .regular ⟨.polynomial 39,[313, 5, 308],⟨areaIndex (3,7,9),true,(314769/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(314769/1000000)⟩, ⟨areaIndex (1,3,9),true,(88707/250000)⟩, ⟨areaIndex (1,2,4),true,(424013/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(295341/1000000)⟩, ⟨areaIndex (2,4,5),true,(139341/200000)⟩, ⟨areaIndex (2,3,5),true,(173823/250000)⟩,
   ⟨areaIndex (3,8,9),true,(128769/1000000)⟩, ⟨areaIndex (1,2,8),true,(43867/250000)⟩, ⟨areaIndex (2,4,7),false,(576561/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(109341/1000000)⟩, ⟨areaIndex (2,5,8),false,(553831/1000000)⟩, ⟨areaIndex (4,5,7),true,(106153/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 3,[351, 322, 3, 328, 306],⟨areaIndex (2,3,8),true,(112751/1000000)⟩⟩, .regular ⟨.polynomial 40,[3, 18, 15, 323, 301],⟨areaIndex (1,2,8),true,(175509/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[330, 18, 327, 6, 273],⟨areaIndex (2,4,9),true,(4671/40000)⟩⟩, .regular ⟨.polynomial 42,[358, 7, 346, 17, 304],⟨areaIndex (0,2,5),true,(113661/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 4, 343, 22, 174],⟨areaIndex (2,7,9),true,(130029/1000000)⟩⟩, .regular ⟨.polynomial 11,[170, 337, 327, 29, 8, 340, 309],⟨areaIndex (0,4,8),true,(103969/500000)⟩⟩,
   .regular ⟨.polynomial 13,[30, 328, 338, 171, 29, 334, 309],⟨areaIndex (0,3,8),true,(179809/1000000)⟩⟩, .regular ⟨.polynomial 14,[30, 4, 345, 9, 29, 329, 313],⟨areaIndex (1,8,9),true,(33323/250000)⟩⟩,
   .regular ⟨.polynomial 52,[338, 4, 348, 22, 31, 329, 18],⟨areaIndex (0,1,7),true,(17167/125000)⟩⟩, .regular ⟨.polynomial 44,[323, 5, 349, 14, 2, 330, 19],⟨areaIndex (0,3,7),true,(83017/500000)⟩⟩,
   .regular ⟨.polynomial 45,[345, 27, 326, 24, 342, 14, 281],⟨areaIndex (1,4,8),true,(31119/200000)⟩⟩, .regular ⟨.polynomial 46,[344, 27, 11, 25, 12, 332, 282],⟨areaIndex (1,7,9),true,(25541/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(25541/125000)⟩, ⟨areaIndex (1,4,8),true,(31119/200000)⟩, ⟨areaIndex (0,3,7),true,(83017/500000)⟩,
   ⟨areaIndex (0,1,7),true,(17167/125000)⟩, ⟨areaIndex (1,8,9),true,(33323/250000)⟩, ⟨areaIndex (0,3,8),true,(179809/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(103969/500000)⟩, ⟨areaIndex (2,7,9),true,(130029/1000000)⟩, ⟨areaIndex (0,2,5),true,(113661/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(4671/40000)⟩, ⟨areaIndex (1,2,8),true,(175509/1000000)⟩, ⟨areaIndex (2,3,8),true,(112751/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[16, 352, 355, 331, 8, 199, 318],⟨areaIndex (5,7,8),true,(95449/1000000)⟩⟩, .regular ⟨.polynomial 48,[18, 352, 357, 8, 9, 13, 320],⟨areaIndex (5,7,9),true,(31281/250000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 4, 347],⟨areaIndex (0,1,3),true,(39637/100000)⟩⟩, .regular ⟨.polynomial 54,[6, 355, 345],⟨areaIndex (0,1,8),true,(40417/125000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 355, 4],⟨areaIndex (0,1,9),true,(54333/125000)⟩⟩, .regular ⟨.polynomial 17,[323, 11, 339],⟨areaIndex (0,2,8),false,(580929/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 350, 17],⟨areaIndex (1,2,3),true,(19063/50000)⟩⟩, .regular ⟨.polynomial 22,[17, 8, 341],⟨areaIndex (1,2,4),true,(53013/125000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 339, 334],⟨areaIndex (2,3,7),true,(298751/1000000)⟩⟩, .regular ⟨.polynomial 49,[342, 340, 8],⟨areaIndex (2,5,8),true,(281449/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[343, 17, 8],⟨areaIndex (2,5,9),true,(348153/1000000)⟩⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 35] ⟨areaIndex (0,1,4),true,(38487/200000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(38487/200000)⟩, ⟨areaIndex (2,5,9),true,(348153/1000000)⟩, ⟨areaIndex (2,5,8),true,(281449/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(298751/1000000)⟩, ⟨areaIndex (1,2,4),true,(53013/125000)⟩, ⟨areaIndex (1,2,3),true,(19063/50000)⟩,
   ⟨areaIndex (0,2,8),false,(580929/1000000)⟩, ⟨areaIndex (0,1,9),true,(54333/125000)⟩, ⟨areaIndex (0,1,8),true,(40417/125000)⟩,
   ⟨areaIndex (0,1,3),true,(39637/100000)⟩, ⟨areaIndex (5,7,9),true,(31281/250000)⟩, ⟨areaIndex (5,7,8),true,(95449/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(19063/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[332, 24, 18, 28, 368, 29, 342],⟨areaIndex (4,5,8),true,(106849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, false⟩,[332, 348, 20, 29, 2, 329],⟨areaIndex (1,4,8),false,(207051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[9, 346, 367, 36, 370, 31, 1],⟨areaIndex (4,5,7),true,(212363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[331, 350, 17, 26, 3, 328],⟨areaIndex (2,5,8),false,(553753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[329, 1, 350, 208, 194, 25],⟨areaIndex (0,2,7),true,(109357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[330, 2, 351, 209, 330],⟨areaIndex (2,4,7),false,(72063/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[331, 5, 9, 353, 11, 6],⟨areaIndex (1,2,8),true,(4389/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 219, 351, 354, 357, 347, 32],⟨areaIndex (3,8,9),true,(5151/40000)⟩⟩, .regular ⟨.polynomial 50,[347, 20],⟨areaIndex (2,3,5),true,(695299/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[221, 21],⟨areaIndex (2,4,5),true,(87089/125000)⟩⟩, .regular ⟨.polynomial 34,[5, 375, 354],⟨areaIndex (0,2,8),true,(295357/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(295357/1000000)⟩, ⟨areaIndex (2,4,5),true,(87089/125000)⟩, ⟨areaIndex (2,3,5),true,(695299/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(5151/40000)⟩, ⟨areaIndex (1,2,8),true,(4389/25000)⟩, ⟨areaIndex (2,4,7),false,(72063/125000)⟩,
   ⟨areaIndex (0,2,7),true,(109357/1000000)⟩, ⟨areaIndex (2,5,8),false,(553753/1000000)⟩, ⟨areaIndex (4,5,7),true,(212363/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(207051/500000)⟩, ⟨areaIndex (4,5,8),true,(106849/500000)⟩, ⟨areaIndex (1,2,5),true,(19063/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[4, 25, 358],⟨areaIndex (1,2,4),true,(84831/200000)⟩⟩, .regular ⟨.polynomial 36,[369, 29, 4],⟨areaIndex (1,3,9),true,(355067/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[352, 5, 347],⟨areaIndex (3,7,9),true,(12591/40000)⟩⟩, .regular ⟨.polynomial 3,[390, 361, 3, 367, 345],⟨areaIndex (2,3,8),true,(112753/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 18, 15, 362, 340],⟨areaIndex (1,2,8),true,(21947/125000)⟩⟩, .regular ⟨.polynomial 41,[369, 18, 366, 6, 312],⟨areaIndex (2,4,9),true,(116783/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[397, 7, 385, 17, 343],⟨areaIndex (0,2,5),true,(1421/12500)⟩⟩, .regular ⟨.polynomial 43,[13, 4, 382, 22, 213],⟨areaIndex (2,7,9),true,(65021/500000)⟩⟩,
   .regular ⟨.polynomial 11,[209, 376, 366, 29, 8, 379, 348],⟨areaIndex (0,4,8),true,(12999/62500)⟩⟩, .regular ⟨.polynomial 13,[30, 367, 377, 210, 29, 373, 348],⟨areaIndex (0,3,8),true,(179881/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 4, 384, 9, 29, 368, 352],⟨areaIndex (1,8,9),true,(133387/1000000)⟩⟩, .regular ⟨.polynomial 52,[377, 4, 387, 22, 31, 368, 18],⟨areaIndex (0,1,7),true,(5497/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5497/40000)⟩, ⟨areaIndex (1,8,9),true,(133387/1000000)⟩, ⟨areaIndex (0,3,8),true,(179881/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(12999/62500)⟩, ⟨areaIndex (2,7,9),true,(65021/500000)⟩, ⟨areaIndex (0,2,5),true,(1421/12500)⟩,
   ⟨areaIndex (2,4,9),true,(116783/1000000)⟩, ⟨areaIndex (1,2,8),true,(21947/125000)⟩, ⟨areaIndex (2,3,8),true,(112753/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12591/40000)⟩, ⟨areaIndex (1,3,9),true,(355067/1000000)⟩, ⟨areaIndex (1,2,4),true,(84831/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 44,[362, 5, 388, 14, 2, 369, 19],⟨areaIndex (0,3,7),true,(83037/500000)⟩⟩, .regular ⟨.polynomial 45,[384, 27, 365, 24, 381, 14, 320],⟨areaIndex (1,4,8),true,(31123/200000)⟩⟩,
   .regular ⟨.polynomial 46,[383, 27, 11, 25, 12, 371, 321],⟨areaIndex (1,7,9),true,(204421/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 391, 394, 370, 8, 238, 357],⟨areaIndex (5,7,8),true,(23863/250000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 391, 396, 8, 9, 13, 359],⟨areaIndex (5,7,9),true,(125133/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 4, 386],⟨areaIndex (0,1,3),true,(396499/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 394, 384],⟨areaIndex (0,1,8),true,(12937/40000)⟩⟩, .regular ⟨.polynomial 55,[7, 394, 4],⟨areaIndex (0,1,9),true,(217423/500000)⟩⟩,
   .regular ⟨.polynomial 17,[362, 11, 378],⟨areaIndex (0,2,8),false,(580883/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 389, 17],⟨areaIndex (1,2,3),true,(381329/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 8, 380],⟨areaIndex (1,2,4),true,(424191/1000000)⟩⟩, .regular ⟨.polynomial 49,[380, 378, 7],⟨areaIndex (2,5,8),true,(70363/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(70363/250000)⟩, ⟨areaIndex (1,2,4),true,(424191/1000000)⟩, ⟨areaIndex (1,2,3),true,(381329/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(580883/1000000)⟩, ⟨areaIndex (0,1,9),true,(217423/500000)⟩, ⟨areaIndex (0,1,8),true,(12937/40000)⟩,
   ⟨areaIndex (0,1,3),true,(396499/1000000)⟩, ⟨areaIndex (5,7,9),true,(125133/1000000)⟩, ⟨areaIndex (5,7,8),true,(23863/250000)⟩,
   ⟨areaIndex (1,7,9),true,(204421/1000000)⟩, ⟨areaIndex (1,4,8),true,(31123/200000)⟩, ⟨areaIndex (0,3,7),true,(83037/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[381, 16, 7],⟨areaIndex (2,5,9),true,(13927/40000)⟩⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [6, 34] ⟨areaIndex (0,1,4),true,(38501/200000)⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (1,2,5),true,(381329/1000000)⟩⟩, .regular ⟨.polynomial 28,[29],⟨areaIndex (3,4,5),false,(304701/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[29],⟨areaIndex (2,3,4),false,(37911/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[372, 25, 19, 29, 408, 30, 382],⟨areaIndex (4,5,8),true,(53437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, false⟩,[372, 388, 21, 30, 4, 369],⟨areaIndex (1,4,8),false,(1294/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[10, 386, 407, 37, 410, 32, 1],⟨areaIndex (4,5,7),true,(106193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[371, 390, 18, 27, 423, 25, 411],⟨areaIndex (0,5,8),true,(19429/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[372, 391, 19, 28, 6, 369],⟨areaIndex (2,5,8),false,(276861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[370, 2, 391, 249, 235, 27],⟨areaIndex (0,2,7),true,(109363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[371, 3, 392, 250, 371],⟨areaIndex (2,4,7),false,(576481/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(576481/1000000)⟩, ⟨areaIndex (0,2,7),true,(109363/1000000)⟩, ⟨areaIndex (2,5,8),false,(276861/500000)⟩,
   ⟨areaIndex (0,5,8),true,(19429/200000)⟩, ⟨areaIndex (4,5,7),true,(106193/500000)⟩, ⟨areaIndex (1,4,8),false,(1294/3125)⟩,
   ⟨areaIndex (4,5,8),true,(53437/250000)⟩, ⟨areaIndex (2,3,4),false,(37911/125000)⟩, ⟨areaIndex (3,4,5),false,(304701/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(381329/1000000)⟩, ⟨areaIndex (0,1,4),true,(38501/200000)⟩, ⟨areaIndex (2,5,9),true,(13927/40000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[372, 6, 12, 394, 13, 9],⟨areaIndex (1,2,8),true,(43899/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[373, 7, 13, 395, 8, 9],⟨areaIndex (3,4,8),false,(25889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[2, 261, 393, 396, 399, 389, 35],⟨areaIndex (3,8,9),true,(128777/1000000)⟩⟩, .regular ⟨.polynomial 50,[389, 23],⟨areaIndex (2,3,5),true,(347651/500000)⟩⟩,
   .regular ⟨.polynomial 30,[263, 24],⟨areaIndex (2,4,5),true,(139343/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 417, 396],⟨areaIndex (0,2,8),true,(295363/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 28, 400],⟨areaIndex (1,2,4),true,(424211/1000000)⟩⟩, .regular ⟨.polynomial 36,[411, 32, 4],⟨areaIndex (1,3,9),true,(88791/250000)⟩⟩,
   .regular ⟨.polynomial 39,[394, 5, 389],⟨areaIndex (3,7,9),true,(314777/1000000)⟩⟩, .regular ⟨.polynomial 3,[432, 403, 3, 409, 387],⟨areaIndex (2,3,8),true,(56377/500000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 403, 19, 261, 382],⟨areaIndex (1,2,7),true,(16599/100000)⟩⟩, .regular ⟨.polynomial 40,[4, 23, 20, 405, 383],⟨areaIndex (1,2,8),true,(175603/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(175603/1000000)⟩, ⟨areaIndex (1,2,7),true,(16599/100000)⟩, ⟨areaIndex (2,3,8),true,(56377/500000)⟩,
   ⟨areaIndex (3,7,9),true,(314777/1000000)⟩, ⟨areaIndex (1,3,9),true,(88791/250000)⟩, ⟨areaIndex (1,2,4),true,(424211/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(295363/1000000)⟩, ⟨areaIndex (2,4,5),true,(139343/200000)⟩, ⟨areaIndex (2,3,5),true,(347651/500000)⟩,
   ⟨areaIndex (3,8,9),true,(128777/1000000)⟩, ⟨areaIndex (3,4,8),false,(25889/125000)⟩, ⟨areaIndex (1,2,8),true,(43899/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 41,[412, 23, 409, 7, 355],⟨areaIndex (2,4,9),true,(58393/500000)⟩⟩, .regular ⟨.polynomial 42,[440, 8, 428, 22, 386],⟨areaIndex (0,2,5),true,(14211/125000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 426, 407, 31, 3, 17, 29],⟨areaIndex (1,5,7),true,(140591/1000000)⟩⟩, .regular ⟨.polynomial 11,[252, 419, 409, 33, 9, 422, 391],⟨areaIndex (0,4,8),true,(208003/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 410, 420, 253, 33, 416, 391],⟨areaIndex (0,3,8),true,(17991/100000)⟩⟩, .regular ⟨.polynomial 14,[34, 4, 427, 10, 33, 411, 395],⟨areaIndex (1,8,9),true,(5337/40000)⟩⟩,
   .regular ⟨.polynomial 52,[420, 4, 430, 27, 35, 411, 20],⟨areaIndex (0,1,7),true,(6873/50000)⟩⟩, .regular ⟨.polynomial 44,[405, 5, 431, 15, 2, 412, 21],⟨areaIndex (0,3,7),true,(16609/100000)⟩⟩,
   .regular ⟨.polynomial 45,[427, 32, 408, 29, 424, 15, 363],⟨areaIndex (1,4,8),true,(155623/1000000)⟩⟩, .regular ⟨.polynomial 46,[426, 32, 12, 30, 13, 414, 364],⟨areaIndex (1,7,9),true,(102229/500000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 434, 437, 413, 8, 281, 400],⟨areaIndex (5,7,8),true,(95453/1000000)⟩⟩, .regular ⟨.polynomial 54,[4, 435, 425],⟨areaIndex (0,1,8),true,(16173/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(16173/50000)⟩, ⟨areaIndex (5,7,8),true,(95453/1000000)⟩, ⟨areaIndex (1,7,9),true,(102229/500000)⟩,
   ⟨areaIndex (1,4,8),true,(155623/1000000)⟩, ⟨areaIndex (0,3,7),true,(16609/100000)⟩, ⟨areaIndex (0,1,7),true,(6873/50000)⟩,
   ⟨areaIndex (1,8,9),true,(5337/40000)⟩, ⟨areaIndex (0,3,8),true,(17991/100000)⟩, ⟨areaIndex (0,4,8),true,(208003/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(140591/1000000)⟩, ⟨areaIndex (0,2,5),true,(14211/125000)⟩, ⟨areaIndex (2,4,9),true,(58393/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 55,[5, 435, 2],⟨areaIndex (0,1,9),true,(217459/500000)⟩⟩, .regular ⟨.polynomial 17,[403, 9, 419],⟨areaIndex (0,2,8),false,(9076/15625)⟩⟩,
   .regular ⟨.polynomial 20,[9, 436, 23],⟨areaIndex (0,3,9),true,(401687/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 431, 17],⟨areaIndex (1,2,3),true,(381357/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 7, 422],⟨areaIndex (1,2,4),true,(212113/500000)⟩⟩, .regular ⟨.polynomial 59,[433, 34, 27],⟨areaIndex (1,3,4),false,(8253/15625)⟩⟩,
   .regular ⟨.polynomial 60,[434, 12, 27],⟨areaIndex (1,3,9),true,(177601/500000)⟩⟩, .regular ⟨.polynomial 61,[16, 433, 8],⟨areaIndex (1,5,8),true,(82261/250000)⟩⟩,
   .regular ⟨.polynomial 49,[425, 423, 9],⟨areaIndex (2,5,8),true,(281453/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(381357/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[29],⟨areaIndex (2,3,4),false,(60657/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[414, 25, 18, 29, 450, 30, 424],⟨areaIndex (4,5,8),true,(26721/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(26721/125000)⟩, ⟨areaIndex (2,3,4),false,(60657/200000)⟩, ⟨areaIndex (1,2,5),true,(381357/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(281453/1000000)⟩, ⟨areaIndex (1,5,8),true,(82261/250000)⟩, ⟨areaIndex (1,3,9),true,(177601/500000)⟩,
   ⟨areaIndex (1,3,4),false,(8253/15625)⟩, ⟨areaIndex (1,2,4),true,(212113/500000)⟩, ⟨areaIndex (1,2,3),true,(381357/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(401687/1000000)⟩, ⟨areaIndex (0,2,8),false,(9076/15625)⟩, ⟨areaIndex (0,1,9),true,(217459/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[10, 427, 448, 37, 451, 31, 0],⟨areaIndex (4,5,7),true,(53099/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[409, 0, 430, 288, 8, 3],⟨areaIndex (1,2,7),true,(83/500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[410, 1, 431, 289, 410],⟨areaIndex (2,4,7),false,(576471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[411, 3, 6, 433, 10, 5],⟨areaIndex (1,2,8),true,(175611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 299, 431, 434, 437, 427, 31],⟨areaIndex (3,8,9),true,(64389/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(64389/500000)⟩, ⟨areaIndex (1,2,8),true,(175611/1000000)⟩, ⟨areaIndex (2,4,7),false,(576471/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(83/500)⟩, ⟨areaIndex (4,5,7),true,(53099/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(16173/50000)⟩, ⟨areaIndex (0,1,9),true,(217459/500000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,3,7),true,(16609/100000)⟩, ⟨areaIndex (0,3,8),true,(17991/100000)⟩,
   ⟨areaIndex (0,3,9),true,(401687/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(381357/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(212113/500000)⟩, ⟨areaIndex (1,2,5),true,(381357/1000000)⟩, ⟨areaIndex (1,2,7),true,(83/500)⟩,
   ⟨areaIndex (1,2,8),true,(175611/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(8253/15625)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(177601/500000)⟩, ⟨areaIndex (1,5,7),true,(140591/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(82261/250000)⟩, ⟨areaIndex (2,3,4),false,(60657/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(314777/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(64389/500000)⟩, ⟨areaIndex (4,5,7),true,(53099/250000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpppmStage0
