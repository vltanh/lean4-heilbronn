module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmppmpStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(204051593643/250000000000)⟩, ⟨areaIndex (0,1,8),false,(378767130667/500000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118133/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(88717/200000)⟩, ⟨areaIndex (1,3,4),true,(14528993/100000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20127814089/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (204051593643/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20127814089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 9 1 3 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 9 2 3 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 2 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 4 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 3 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 1 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 3 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 1 3 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 0 2 3 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 0 3 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (4,7,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,1,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 8 1 2 5 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 8 2 4 5 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 1 4 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 1 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 1 3 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 1 4 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 3 8 1 2 4 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 8 0 2 4 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,1,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,3,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,7,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,4,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,5,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,7,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (0,1,3) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,3,7) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 4 1 2 5 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,2,4,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,8,9) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (1,3,9) 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (3,7,9) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 2 5 0 3 7 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 5 1 3 7 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 7 0 4 8 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,1,7,9)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (0,4,9) 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (4,7,9) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 2 4 0 3 7 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 3 8 1 2 4 7

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (0,1,4,8)

def clause91 : Clause := [(relation91.index facts false).getD []]

def terms92 : SignedPoly := [((1),[(1,2,7),(0,1,2)]), ((-1023/1000),[(1,2,7)]), ((1023/1000),[(0,2,7)])]

def clause92 : Clause := [(terms92.index facts).getD []]

theorem clause92_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause92).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms92 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms92,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms93 : SignedPoly := [((1),[(0,1,2),(1,2,7)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(0,1,7)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 7) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   clause92_holds S hs,
   clause93_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 37, 14],⟨areaIndex (0,3,8),false,(415187/1000000)⟩⟩, .regular ⟨.polynomial 1,[58, 43, 56, 48, 8],⟨areaIndex (0,1,9),true,(10261/100000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 28, 53, 38, 6],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[54, 26, 51, 31, 10],⟨areaIndex (2,3,8),true,(55281/500000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 26, 53, 28, 4],⟨areaIndex (0,2,7),true,(10261/100000)⟩⟩, .regular ⟨.polynomial 5,[57, 1, 53, 38, 4],⟨areaIndex (1,2,8),true,(13679/100000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 22, 48, 32, 12],⟨areaIndex (2,4,9),true,(1889/20000)⟩⟩, .regular ⟨.polynomial 7,[42, 44, 24, 5, 40, 49, 13],⟨areaIndex (1,4,8),true,(145607/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 45, 25, 5, 31, 52, 13],⟨areaIndex (2,3,8),true,(24383/200000)⟩⟩, .regular ⟨.polynomial 9,[59, 42, 32, 65, 57, 44, 13],⟨areaIndex (0,4,8),true,(47199/250000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 43, 31, 45, 33, 44, 14],⟨areaIndex (4,5,8),true,(52713/250000)⟩⟩, .regular ⟨.polynomial 11,[67, 34, 44, 61, 63, 39, 14],⟨areaIndex (0,3,8),true,(159039/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(159039/1000000)⟩, ⟨areaIndex (4,5,8),true,(52713/250000)⟩, ⟨areaIndex (0,4,8),true,(47199/250000)⟩,
   ⟨areaIndex (2,3,8),true,(24383/200000)⟩, ⟨areaIndex (1,4,8),true,(145607/1000000)⟩, ⟨areaIndex (2,4,9),true,(1889/20000)⟩,
   ⟨areaIndex (1,2,8),true,(13679/100000)⟩, ⟨areaIndex (0,2,7),true,(10261/100000)⟩, ⟨areaIndex (2,3,8),true,(55281/500000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,1,9),true,(10261/100000)⟩, ⟨areaIndex (0,3,8),false,(415187/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[68, 35, 45, 62, 64, 40, 11],⟨areaIndex (1,2,4),true,(297331/1000000)⟩⟩, .regular ⟨.polynomial 12,[65, 6, 50, 0, 11, 36, 20],⟨areaIndex (1,8,9),true,(13477/100000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 7, 51, 42, 58, 37, 21],⟨areaIndex (3,8,9),true,(25519/200000)⟩⟩, .regular ⟨.polynomial 14,[49, 38, 45, 43, 48, 40, 18],⟨areaIndex (3,5,8),true,(178759/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[42, 6, 60, 39, 13, 33, 24],⟨areaIndex (4,8,9),true,(6387/62500)⟩⟩, .regular ⟨.polynomial 16,[63, 29, 33, 56, 59, 32, 23],⟨areaIndex (4,7,8),true,(104867/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[25, 8, 41],⟨areaIndex (0,2,8),false,(600071/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 58, 39],⟨areaIndex (0,2,8),true,(28861/100000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 26, 5],⟨areaIndex (0,8,9),false,(500553/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 27, 58],⟨areaIndex (3,8,9),false,(87287/250000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 55, 13],⟨areaIndex (1,2,3),true,(70341/200000)⟩⟩, .regular ⟨.polynomial 21,[56, 9, 8],⟨areaIndex (1,3,9),true,(71073/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(71073/200000)⟩, ⟨areaIndex (1,2,3),true,(70341/200000)⟩, ⟨areaIndex (3,8,9),false,(87287/250000)⟩,
   ⟨areaIndex (0,8,9),false,(500553/1000000)⟩, ⟨areaIndex (0,2,8),true,(28861/100000)⟩, ⟨areaIndex (0,2,8),false,(600071/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(104867/1000000)⟩, ⟨areaIndex (4,8,9),true,(6387/62500)⟩, ⟨areaIndex (3,5,8),true,(178759/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(25519/200000)⟩, ⟨areaIndex (1,8,9),true,(13477/100000)⟩, ⟨areaIndex (1,2,4),true,(297331/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[15, 44, 39],⟨areaIndex (2,3,7),true,(61583/200000)⟩⟩, .regular ⟨.polynomial 23,[48, 45, 7],⟨areaIndex (2,4,7),true,(290867/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 9, 38],⟨areaIndex (4,7,9),true,(300059/1000000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [79, 6] ⟨areaIndex (0,1,9),true,(28497/200000)⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (1,2,5),true,(70341/200000)⟩⟩, .regular ⟨.polynomial 27,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[40, 59, 69, 83, 76, 65, 47],⟨areaIndex (3,4,7),true,(100357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[38, 54, 21, 11, 75, 57, 47],⟨areaIndex (3,8,9),true,(7819/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[13, 52, 71, 27, 77, 59, 16],⟨areaIndex (3,5,7),true,(25101/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[14, 53, 72, 28, 76, 58, 22],⟨areaIndex (4,5,7),true,(25787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[40, 2, 71, 22, 40],⟨areaIndex (0,3,8),false,(351807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[41, 3, 72, 23, 41],⟨areaIndex (0,8,9),false,(58971/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(58971/125000)⟩, ⟨areaIndex (0,3,8),false,(351807/1000000)⟩, ⟨areaIndex (4,5,7),true,(25787/125000)⟩,
   ⟨areaIndex (3,5,7),true,(25101/125000)⟩, ⟨areaIndex (3,8,9),true,(7819/50000)⟩, ⟨areaIndex (3,4,7),true,(100357/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(70341/200000)⟩, ⟨areaIndex (0,1,9),true,(28497/200000)⟩,
   ⟨areaIndex (4,7,9),true,(300059/1000000)⟩, ⟨areaIndex (2,4,7),true,(290867/1000000)⟩, ⟨areaIndex (2,3,7),true,(61583/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[42, 4, 73, 24, 93, 13, 72],⟨areaIndex (1,2,8),true,(184691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, false⟩,[43, 5, 74, 25, 9, 13],⟨areaIndex (1,8,9),true,(9641/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[2, 50, 76, 77, 26, 82],⟨areaIndex (0,3,7),true,(1051/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[3, 51, 77, 78, 29, 81],⟨areaIndex (0,4,7),true,(87013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[4, 52, 78, 79, 46, 18],⟨areaIndex (3,7,9),false,(272829/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[45, 32, 74, 4, 12, 11],⟨areaIndex (2,5,8),false,(564341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,0,1, true⟩,[44, 10, 4, 75, 53, 51],⟨areaIndex (0,1,8),false,(676411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[45, 11, 5, 76, 75, 12, 16],⟨areaIndex (4,7,8),true,(30491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[45, 10, 75, 76, 77, 61, 28],⟨areaIndex (3,7,8),true,(102043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[15, 12, 67, 20, 16, 79],⟨areaIndex (1,5,7),true,(2467/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[46, 12, 68, 20, 96, 95],⟨areaIndex (0,2,7),true,(51931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 60, 67, 69, 104, 101, 99],⟨areaIndex (0,1,7),true,(123651/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(123651/1000000)⟩, ⟨areaIndex (0,2,7),true,(51931/500000)⟩, ⟨areaIndex (1,5,7),true,(2467/20000)⟩,
   ⟨areaIndex (3,7,8),true,(102043/1000000)⟩, ⟨areaIndex (4,7,8),true,(30491/250000)⟩, ⟨areaIndex (0,1,8),false,(676411/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(564341/1000000)⟩, ⟨areaIndex (3,7,9),false,(272829/500000)⟩, ⟨areaIndex (0,4,7),true,(87013/500000)⟩,
   ⟨areaIndex (0,3,7),true,(1051/6250)⟩, ⟨areaIndex (1,8,9),true,(9641/62500)⟩, ⟨areaIndex (1,2,8),true,(184691/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[7, 60, 16, 3, 9, 92],⟨areaIndex (0,3,8),true,(177977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[8, 61, 17, 4, 95, 9, 91],⟨areaIndex (0,4,8),true,(116317/500000)⟩⟩,
   .regular ⟨.polynomial 28,[89, 6],⟨areaIndex (0,2,4),true,(360907/500000)⟩⟩, .regular ⟨.polynomial 29,[90, 6],⟨areaIndex (0,3,9),true,(701893/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[91, 8],⟨areaIndex (0,4,9),true,(360907/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 66],⟨areaIndex (2,3,5),true,(701893/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 67],⟨areaIndex (2,4,5),true,(360907/500000)⟩⟩, .regular ⟨.polynomial 33,[7, 15, 87],⟨areaIndex (0,1,4),true,(390677/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 95, 85],⟨areaIndex (0,1,8),true,(309651/1000000)⟩⟩, .regular ⟨.polynomial 35,[64, 7, 80],⟨areaIndex (0,2,8),false,(556233/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 97, 78],⟨areaIndex (0,2,8),true,(144931/500000)⟩⟩, .regular ⟨.polynomial 37,[65, 20, 97],⟨areaIndex (3,7,9),false,(526027/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(526027/1000000)⟩, ⟨areaIndex (0,2,8),true,(144931/500000)⟩, ⟨areaIndex (0,2,8),false,(556233/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(309651/1000000)⟩, ⟨areaIndex (0,1,4),true,(390677/1000000)⟩, ⟨areaIndex (2,4,5),true,(360907/500000)⟩,
   ⟨areaIndex (2,3,5),true,(701893/1000000)⟩, ⟨areaIndex (0,4,9),true,(360907/500000)⟩, ⟨areaIndex (0,3,9),true,(701893/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(360907/500000)⟩, ⟨areaIndex (0,4,8),true,(116317/500000)⟩, ⟨areaIndex (0,3,8),true,(177977/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[66, 11, 28],⟨areaIndex (0,8,9),false,(45283/100000)⟩⟩, .regular ⟨.polynomial 38,[24, 53, 84],⟨areaIndex (1,2,4),true,(211649/500000)⟩⟩,
   .regular ⟨.polynomial 39,[94, 16, 28],⟨areaIndex (1,4,5),true,(211323/500000)⟩⟩, .regular ⟨.polynomial 40,[86, 83, 19],⟨areaIndex (2,4,7),true,(76991/250000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 102, 12, 103, 3],⟨areaIndex (0,3,7),true,(180703/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 103, 12, 104, 4],⟨areaIndex (0,4,7),true,(196019/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[15, 88, 115, 2, 66],⟨areaIndex (0,2,7),true,(54299/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 89, 38, 3, 67],⟨areaIndex (1,2,7),true,(167461/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 36, 16, 23, 8],⟨areaIndex (0,3,8),true,(189879/1000000)⟩⟩, .regular ⟨.polynomial 45,[123, 14, 112, 40, 70],⟨areaIndex (0,2,5),true,(113211/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 38, 107, 103, 35],⟨areaIndex (1,8,9),true,(105697/500000)⟩⟩, .regular ⟨.polynomial 47,[12, 26, 110, 62, 36],⟨areaIndex (2,7,8),true,(116303/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(116303/1000000)⟩, ⟨areaIndex (1,8,9),true,(105697/500000)⟩, ⟨areaIndex (0,2,5),true,(113211/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(189879/1000000)⟩, ⟨areaIndex (1,2,7),true,(167461/1000000)⟩, ⟨areaIndex (0,2,7),true,(54299/500000)⟩,
   ⟨areaIndex (0,4,7),true,(196019/1000000)⟩, ⟨areaIndex (0,3,7),true,(180703/1000000)⟩, ⟨areaIndex (2,4,7),true,(76991/250000)⟩,
   ⟨areaIndex (1,4,5),true,(211323/500000)⟩, ⟨areaIndex (1,2,4),true,(211649/500000)⟩, ⟨areaIndex (0,8,9),false,(45283/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[111, 40, 109, 27, 37],⟨areaIndex (7,8,9),true,(15283/125000)⟩⟩, .regular ⟨.polynomial 49,[45, 99, 21, 109, 75],⟨areaIndex (0,2,9),true,(55771/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 90, 21, 100, 80],⟨areaIndex (2,4,9),true,(49227/500000)⟩⟩, .regular ⟨.polynomial 50,[46, 114, 97, 18, 7, 115, 17],⟨areaIndex (1,5,7),true,(69287/500000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 115, 98, 26, 12, 116, 18],⟨areaIndex (4,5,7),true,(21107/100000)⟩⟩, .regular ⟨.polynomial 8,[105, 114, 94, 3, 100, 25, 82],⟨areaIndex (2,3,8),true,(1928/15625)⟩⟩,
   .regular ⟨.polynomial 52,[22, 100, 110, 8, 12, 49, 78],⟨areaIndex (0,1,7),true,(26263/200000)⟩⟩, .regular ⟨.polynomial 53,[114, 101, 48, 50, 111, 25, 79],⟨areaIndex (1,3,7),true,(64683/500000)⟩⟩,
   .regular ⟨.polynomial 54,[115, 101, 97, 51, 113, 25, 50],⟨areaIndex (1,4,8),true,(77383/500000)⟩⟩, .regular ⟨.polynomial 55,[113, 102, 37, 52, 0, 103, 81],⟨areaIndex (1,7,8),true,(18877/200000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 115, 19, 4, 53, 99, 85],⟨areaIndex (3,5,8),true,(6119/31250)⟩⟩, .regular ⟨.polynomial 15,[109, 33, 31, 106, 9, 100, 91],⟨areaIndex (4,8,9),true,(10817/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(10817/100000)⟩, ⟨areaIndex (3,5,8),true,(6119/31250)⟩, ⟨areaIndex (1,7,8),true,(18877/200000)⟩,
   ⟨areaIndex (1,4,8),true,(77383/500000)⟩, ⟨areaIndex (1,3,7),true,(64683/500000)⟩, ⟨areaIndex (0,1,7),true,(26263/200000)⟩,
   ⟨areaIndex (2,3,8),true,(1928/15625)⟩, ⟨areaIndex (4,5,7),true,(21107/100000)⟩, ⟨areaIndex (1,5,7),true,(69287/500000)⟩,
   ⟨areaIndex (2,4,9),true,(49227/500000)⟩, ⟨areaIndex (0,2,9),true,(55771/500000)⟩, ⟨areaIndex (7,8,9),true,(15283/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[29, 123, 127, 12, 14, 40, 91],⟨areaIndex (5,7,8),true,(104043/1000000)⟩⟩, .regular ⟨.polynomial 58,[6, 124, 3],⟨areaIndex (0,1,8),true,(3187/10000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 125, 14],⟨areaIndex (0,2,8),true,(317901/1000000)⟩⟩, .regular ⟨.polynomial 59,[22, 93, 125],⟨areaIndex (3,7,9),false,(128371/250000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 94, 56],⟨areaIndex (0,8,9),false,(13779/31250)⟩⟩, .regular ⟨.polynomial 60,[128, 127, 16],⟨areaIndex (0,8,9),true,(38533/125000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 123, 12],⟨areaIndex (1,2,3),true,(401083/1000000)⟩⟩, .regular ⟨.polynomial 21,[124, 20, 59],⟨areaIndex (1,3,9),true,(230387/500000)⟩⟩,
   .regular ⟨.polynomial 61,[124, 16, 15],⟨areaIndex (1,4,5),true,(110661/250000)⟩⟩, .regular ⟨.polynomial 23,[116, 21, 49],⟨areaIndex (2,4,7),true,(331267/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[116, 22, 9],⟨areaIndex (2,5,8),true,(156673/500000)⟩⟩, .regular ⟨.polynomial 63,[50, 63, 22],⟨areaIndex (3,7,9),true,(380687/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(380687/1000000)⟩, ⟨areaIndex (2,5,8),true,(156673/500000)⟩, ⟨areaIndex (2,4,7),true,(331267/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(110661/250000)⟩, ⟨areaIndex (1,3,9),true,(230387/500000)⟩, ⟨areaIndex (1,2,3),true,(401083/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(38533/125000)⟩, ⟨areaIndex (0,8,9),false,(13779/31250)⟩, ⟨areaIndex (3,7,9),false,(128371/250000)⟩,
   ⟨areaIndex (0,2,8),true,(317901/1000000)⟩, ⟨areaIndex (0,1,8),true,(3187/10000)⟩, ⟨areaIndex (5,7,8),true,(104043/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[52, 12, 23],⟨areaIndex (4,7,9),true,(176199/500000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [11, 8] ⟨areaIndex (0,1,9),true,(36267/200000)⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(401083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[56, 17, 138, 20, 145, 134, 116],⟨areaIndex (3,4,7),true,(20251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[108, 22, 31, 13, 143, 45, 118],⟨areaIndex (4,5,8),true,(225759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[108, 124, 51, 14, 31, 101],⟨areaIndex (2,5,8),false,(272147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[109, 125, 52, 15, 50, 128, 118],⟨areaIndex (3,8,9),true,(39303/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[45, 31, 142, 36, 146, 48, 2],⟨areaIndex (4,5,7),true,(112027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[110, 8, 142, 39, 110],⟨areaIndex (0,3,7),false,(627/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,4, true⟩,[111, 9, 143, 40, 112, 133, 30],⟨areaIndex (2,4,7),false,(538687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[112, 3, 16, 37, 112],⟨areaIndex (0,3,8),false,(321711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[113, 4, 17, 38, 113],⟨areaIndex (0,8,9),false,(13753/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(13753/31250)⟩, ⟨areaIndex (0,3,8),false,(321711/1000000)⟩, ⟨areaIndex (2,4,7),false,(538687/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(627/2000)⟩, ⟨areaIndex (4,5,7),true,(112027/500000)⟩, ⟨areaIndex (3,8,9),true,(39303/250000)⟩,
   ⟨areaIndex (2,5,8),false,(272147/500000)⟩, ⟨areaIndex (4,5,8),true,(225759/1000000)⟩, ⟨areaIndex (3,4,7),true,(20251/200000)⟩,
   ⟨areaIndex (1,2,5),true,(401083/1000000)⟩, ⟨areaIndex (0,1,9),true,(36267/200000)⟩, ⟨areaIndex (4,7,9),true,(176199/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[114, 5, 18, 39, 165, 17, 144],⟨areaIndex (1,2,8),true,(42729/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, false⟩,[115, 6, 19, 40, 11, 17],⟨areaIndex (1,8,9),true,(43331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[2, 37, 148, 149, 41, 58],⟨areaIndex (0,3,7),true,(188447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[3, 38, 149, 150, 61, 58],⟨areaIndex (0,4,7),true,(201691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,0,1, true⟩,[114, 9, 2, 145, 123, 121],⟨areaIndex (0,1,8),false,(67537/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[115, 10, 3, 146, 145, 13, 16],⟨areaIndex (4,7,8),true,(64903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[115, 10, 38, 146, 147, 131, 31],⟨areaIndex (3,7,8),true,(103841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[115, 11, 137, 21, 64, 45],⟨areaIndex (0,2,7),true,(14831/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[116, 12, 138, 22, 17, 23],⟨areaIndex (1,5,7),true,(74291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,5, true⟩,[11, 3, 45, 140, 47, 160, 158],⟨areaIndex (0,5,8),true,(9787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 33, 46, 140, 175, 172, 32],⟨areaIndex (0,1,7),true,(131563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[31, 46, 16, 4, 8, 67],⟨areaIndex (0,3,8),true,(99819/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(99819/500000)⟩, ⟨areaIndex (0,1,7),true,(131563/1000000)⟩, ⟨areaIndex (0,5,8),true,(9787/100000)⟩,
   ⟨areaIndex (1,5,7),true,(74291/500000)⟩, ⟨areaIndex (0,2,7),true,(14831/125000)⟩, ⟨areaIndex (3,7,8),true,(103841/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(64903/500000)⟩, ⟨areaIndex (0,1,8),false,(67537/100000)⟩, ⟨areaIndex (0,4,7),true,(201691/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(188447/1000000)⟩, ⟨areaIndex (1,8,9),true,(43331/200000)⟩, ⟨areaIndex (1,2,8),true,(42729/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[32, 47, 17, 5, 166, 8, 67],⟨areaIndex (0,4,8),true,(257197/1000000)⟩⟩, .regular ⟨.polynomial 28,[160, 7],⟨areaIndex (0,2,4),true,(91207/125000)⟩⟩,
   .regular ⟨.polynomial 29,[161, 7],⟨areaIndex (0,3,9),true,(703691/1000000)⟩⟩, .regular ⟨.polynomial 30,[162, 9],⟨areaIndex (0,4,9),true,(91207/125000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 39],⟨areaIndex (2,3,5),true,(357367/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 40],⟨areaIndex (2,4,5),true,(740699/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[7, 15, 46],⟨areaIndex (0,1,3),true,(14043/31250)⟩⟩, .regular ⟨.polynomial 33,[8, 15, 159],⟨areaIndex (0,1,4),true,(213127/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 167, 46],⟨areaIndex (0,1,8),true,(79737/250000)⟩⟩, .regular ⟨.polynomial 35,[136, 8, 152],⟨areaIndex (0,2,8),false,(53167/100000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 169, 58],⟨areaIndex (0,2,8),true,(327951/1000000)⟩⟩, .regular ⟨.polynomial 37,[137, 20, 169],⟨areaIndex (3,7,9),false,(25287/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(25287/50000)⟩, ⟨areaIndex (0,2,8),true,(327951/1000000)⟩, ⟨areaIndex (0,2,8),false,(53167/100000)⟩,
   ⟨areaIndex (0,1,8),true,(79737/250000)⟩, ⟨areaIndex (0,1,4),true,(213127/500000)⟩, ⟨areaIndex (0,1,3),true,(14043/31250)⟩,
   ⟨areaIndex (2,4,5),true,(740699/1000000)⟩, ⟨areaIndex (2,3,5),true,(357367/500000)⟩, ⟨areaIndex (0,4,9),true,(91207/125000)⟩,
   ⟨areaIndex (0,3,9),true,(703691/1000000)⟩, ⟨areaIndex (0,2,4),true,(91207/125000)⟩, ⟨areaIndex (0,4,8),true,(257197/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[138, 12, 29],⟨areaIndex (0,8,9),false,(430337/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 52, 156],⟨areaIndex (1,2,4),true,(461411/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[166, 17, 30],⟨areaIndex (1,4,5),true,(116409/250000)⟩⟩, .regular ⟨.polynomial 65,[57, 63, 20],⟨areaIndex (2,3,7),true,(21471/62500)⟩⟩,
   .regular ⟨.polynomial 40,[159, 64, 22],⟨areaIndex (2,4,7),true,(339109/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 175, 14, 176, 4],⟨areaIndex (0,3,7),true,(97609/500000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 176, 14, 177, 5],⟨areaIndex (0,4,7),true,(53317/250000)⟩⟩, .regular ⟨.polynomial 4,[17, 161, 69, 2, 139],⟨areaIndex (0,2,7),true,(120481/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 162, 41, 3, 140],⟨areaIndex (1,2,7),true,(20289/100000)⟩⟩, .regular ⟨.polynomial 66,[14, 158, 187, 174, 34],⟨areaIndex (1,3,4),true,(158997/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 39, 19, 27, 10],⟨areaIndex (0,3,8),true,(205169/1000000)⟩⟩, .regular ⟨.polynomial 45,[197, 17, 186, 44, 144],⟨areaIndex (0,2,5),true,(12041/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(12041/100000)⟩, ⟨areaIndex (0,3,8),true,(205169/1000000)⟩, ⟨areaIndex (1,3,4),true,(158997/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(20289/100000)⟩, ⟨areaIndex (0,2,7),true,(120481/1000000)⟩, ⟨areaIndex (0,4,7),true,(53317/250000)⟩,
   ⟨areaIndex (0,3,7),true,(97609/500000)⟩, ⟨areaIndex (2,4,7),true,(339109/1000000)⟩, ⟨areaIndex (2,3,7),true,(21471/62500)⟩,
   ⟨areaIndex (1,4,5),true,(116409/250000)⟩, ⟨areaIndex (1,2,4),true,(461411/1000000)⟩, ⟨areaIndex (0,8,9),false,(430337/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 67,[4, 29, 183, 8, 39],⟨areaIndex (2,7,8),true,(141817/1000000)⟩⟩, .regular ⟨.polynomial 5,[16, 67, 14, 178, 38],⟨areaIndex (1,2,8),true,(13571/62500)⟩⟩,
   .regular ⟨.polynomial 46,[17, 43, 56, 179, 39],⟨areaIndex (1,8,9),true,(122487/500000)⟩⟩, .regular ⟨.polynomial 48,[186, 44, 57, 32, 40],⟨areaIndex (7,8,9),true,(144947/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[50, 174, 25, 184, 150],⟨areaIndex (0,2,9),true,(116911/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 165, 25, 175, 155],⟨areaIndex (2,4,9),true,(20003/200000)⟩⟩,
   .regular ⟨.polynomial 68,[51, 11, 172, 22, 9, 193, 157],⟨areaIndex (1,5,7),true,(10209/62500)⟩⟩, .regular ⟨.polynomial 51,[25, 190, 173, 30, 14, 33, 21],⟨areaIndex (4,5,7),true,(9479/40000)⟩⟩,
   .regular ⟨.polynomial 8,[180, 62, 169, 3, 175, 29, 157],⟨areaIndex (2,3,8),true,(128077/1000000)⟩⟩, .regular ⟨.polynomial 52,[25, 175, 185, 9, 14, 54, 153],⟨areaIndex (0,1,7),true,(77323/500000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 176, 54, 55, 186, 29, 154],⟨areaIndex (1,3,7),true,(138193/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 60, 172, 56, 188, 29, 125],⟨areaIndex (1,4,8),true,(172003/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(172003/1000000)⟩, ⟨areaIndex (1,3,7),true,(138193/1000000)⟩, ⟨areaIndex (0,1,7),true,(77323/500000)⟩,
   ⟨areaIndex (2,3,8),true,(128077/1000000)⟩, ⟨areaIndex (4,5,7),true,(9479/40000)⟩, ⟨areaIndex (1,5,7),true,(10209/62500)⟩,
   ⟨areaIndex (2,4,9),true,(20003/200000)⟩, ⟨areaIndex (0,2,9),true,(116911/1000000)⟩, ⟨areaIndex (7,8,9),true,(144947/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(122487/500000)⟩, ⟨areaIndex (1,2,8),true,(13571/62500)⟩, ⟨areaIndex (2,7,8),true,(141817/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[188, 61, 42, 57, 0, 178, 156],⟨areaIndex (1,7,8),true,(110221/1000000)⟩⟩, .regular ⟨.polynomial 56,[31, 190, 22, 4, 58, 174, 160],⟨areaIndex (3,5,8),true,(3338/15625)⟩⟩,
   .regular ⟨.polynomial 15,[184, 37, 35, 181, 9, 175, 166],⟨areaIndex (4,8,9),true,(111451/1000000)⟩⟩, .regular ⟨.polynomial 57,[33, 198, 202, 14, 15, 45, 166],⟨areaIndex (5,7,8),true,(13849/125000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 199, 3],⟨areaIndex (0,1,8),true,(357867/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 200, 16],⟨areaIndex (0,2,8),true,(177649/500000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 168, 200],⟨areaIndex (3,7,9),false,(498969/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 169, 60],⟨areaIndex (0,8,9),false,(212403/500000)⟩⟩,
   .regular ⟨.polynomial 60,[203, 202, 16],⟨areaIndex (0,8,9),true,(330947/1000000)⟩⟩, .regular ⟨.polynomial 20,[19, 198, 12],⟨areaIndex (1,2,3),true,(438213/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 10, 189],⟨areaIndex (1,2,4),true,(482139/1000000)⟩⟩, .regular ⟨.polynomial 21,[200, 20, 64],⟨areaIndex (1,3,9),true,(247593/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(247593/500000)⟩, ⟨areaIndex (1,2,4),true,(482139/1000000)⟩, ⟨areaIndex (1,2,3),true,(438213/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(330947/1000000)⟩, ⟨areaIndex (0,8,9),false,(212403/500000)⟩, ⟨areaIndex (3,7,9),false,(498969/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(177649/500000)⟩, ⟨areaIndex (0,1,8),true,(357867/1000000)⟩, ⟨areaIndex (5,7,8),true,(13849/125000)⟩,
   ⟨areaIndex (4,8,9),true,(111451/1000000)⟩, ⟨areaIndex (3,5,8),true,(3338/15625)⟩, ⟨areaIndex (1,7,8),true,(110221/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 61,[200, 17, 16],⟨areaIndex (1,4,5),true,(493319/1000000)⟩⟩, .regular ⟨.polynomial 23,[192, 24, 55],⟨areaIndex (2,4,7),true,(364623/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[55, 7, 22],⟨areaIndex (3,8,9),false,(250181/1000000)⟩⟩, .regular ⟨.polynomial 63,[56, 68, 23],⟨areaIndex (3,7,9),true,(203/500)⟩⟩,
   .regular ⟨.polynomial 24,[58, 13, 24],⟨areaIndex (4,7,9),true,(96551/250000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 9] ⟨areaIndex (0,1,9),true,(10463/50000)⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (1,2,5),true,(438213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[62, 18, 214, 21, 221, 33, 192],⟨areaIndex (3,4,7),true,(51667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[184, 23, 33, 14, 219, 50, 194],⟨areaIndex (4,5,8),true,(240757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[184, 200, 56, 15, 54, 203, 193],⟨areaIndex (3,8,9),true,(78701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[48, 33, 217, 38, 221, 52, 1],⟨areaIndex (4,5,7),true,(119889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[185, 7, 217, 41, 185],⟨areaIndex (0,3,7),false,(288187/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(288187/1000000)⟩, ⟨areaIndex (4,5,7),true,(119889/500000)⟩, ⟨areaIndex (3,8,9),true,(78701/500000)⟩,
   ⟨areaIndex (4,5,8),true,(240757/1000000)⟩, ⟨areaIndex (3,4,7),true,(51667/500000)⟩, ⟨areaIndex (1,2,5),true,(438213/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(10463/50000)⟩, ⟨areaIndex (4,7,9),true,(96551/250000)⟩, ⟨areaIndex (3,7,9),true,(203/500)⟩,
   ⟨areaIndex (3,8,9),false,(250181/1000000)⟩, ⟨areaIndex (2,4,7),true,(364623/1000000)⟩, ⟨areaIndex (1,4,5),true,(493319/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[186, 2, 15, 37, 186],⟨areaIndex (0,3,8),false,(149419/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[187, 3, 16, 38, 187],⟨areaIndex (0,8,9),false,(53077/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, false⟩,[188, 4, 17, 39, 8, 14],⟨areaIndex (1,8,9),true,(250027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,4, true⟩,[189, 5, 18, 40, 190, 211, 33],⟨areaIndex (2,4,8),false,(205537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[189, 25, 19, 63, 241, 17, 220],⟨areaIndex (1,2,8),true,(119657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[3, 37, 223, 224, 42, 62],⟨areaIndex (0,3,7),true,(199059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[4, 38, 224, 225, 65, 62],⟨areaIndex (0,4,7),true,(216141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,4, true⟩,[5, 39, 225, 226, 194, 3, 37],⟨areaIndex (2,4,7),false,(129671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[6, 40, 226, 227, 194, 17],⟨areaIndex (3,7,9),false,(497161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,1,9, true⟩,[191, 11, 6, 222, 191],⟨areaIndex (1,8,9),false,(113403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[192, 12, 7, 223, 222, 14, 17],⟨areaIndex (4,7,8),true,(67701/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[192, 12, 40, 223, 224, 208, 33],⟨areaIndex (3,7,8),true,(105721/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(105721/1000000)⟩, ⟨areaIndex (4,7,8),true,(67701/500000)⟩, ⟨areaIndex (1,8,9),false,(113403/250000)⟩,
   ⟨areaIndex (3,7,9),false,(497161/1000000)⟩, ⟨areaIndex (2,4,7),false,(129671/250000)⟩, ⟨areaIndex (0,4,7),true,(216141/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(199059/1000000)⟩, ⟨areaIndex (1,2,8),true,(119657/500000)⟩, ⟨areaIndex (2,4,8),false,(205537/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(250027/1000000)⟩, ⟨areaIndex (0,8,9),false,(53077/125000)⟩, ⟨areaIndex (0,3,8),false,(149419/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[192, 13, 214, 22, 70, 48],⟨areaIndex (0,2,7),true,(126733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[193, 14, 215, 23, 18, 24],⟨areaIndex (1,5,7),true,(171173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[194, 15, 216, 24, 194],⟨areaIndex (4,5,7),false,(106061/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,5, true⟩,[7, 4, 50, 218, 51, 238, 236],⟨areaIndex (0,5,8),true,(20031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[7, 48, 18, 4, 10, 73],⟨areaIndex (0,3,8),true,(212661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[8, 49, 19, 5, 243, 10, 73],⟨areaIndex (0,4,8),true,(270967/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[237, 7],⟨areaIndex (0,2,4),true,(183813/250000)⟩⟩, .regular ⟨.polynomial 29,[238, 7],⟨areaIndex (0,3,9),true,(705571/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[239, 9],⟨areaIndex (0,4,9),true,(183813/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 41],⟨areaIndex (2,3,5),true,(723363/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 42],⟨areaIndex (2,4,5),true,(188261/250000)⟩⟩, .regular ⟨.polynomial 64,[49, 17, 48],⟨areaIndex (0,1,3),true,(245949/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(245949/500000)⟩, ⟨areaIndex (2,4,5),true,(188261/250000)⟩, ⟨areaIndex (2,3,5),true,(723363/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(183813/250000)⟩, ⟨areaIndex (0,3,9),true,(705571/1000000)⟩, ⟨areaIndex (0,2,4),true,(183813/250000)⟩,
   ⟨areaIndex (0,4,8),true,(270967/1000000)⟩, ⟨areaIndex (0,3,8),true,(212661/1000000)⟩, ⟨areaIndex (0,5,8),true,(20031/200000)⟩,
   ⟨areaIndex (4,5,7),false,(106061/250000)⟩, ⟨areaIndex (1,5,7),true,(171173/1000000)⟩, ⟨areaIndex (0,2,7),true,(126733/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[50, 17, 236],⟨areaIndex (0,1,4),true,(463787/1000000)⟩⟩, .regular ⟨.polynomial 35,[212, 7, 228],⟨areaIndex (0,2,8),false,(5179/10000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 245, 61],⟨areaIndex (0,2,8),true,(7231/20000)⟩⟩, .regular ⟨.polynomial 37,[213, 21, 245],⟨areaIndex (3,7,9),false,(61891/125000)⟩⟩,
   .regular ⟨.polynomial 0,[214, 11, 30],⟨areaIndex (0,8,9),false,(104281/250000)⟩⟩, .regular ⟨.polynomial 70,[0, 248, 61],⟨areaIndex (0,7,9),false,(179177/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[1, 249, 248],⟨areaIndex (7,8,9),false,(57781/250000)⟩⟩, .regular ⟨.polynomial 38,[26, 55, 234],⟨areaIndex (1,2,4),true,(504317/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[245, 29, 34],⟨areaIndex (1,3,9),true,(500429/1000000)⟩⟩, .regular ⟨.polynomial 39,[245, 19, 34],⟨areaIndex (1,4,5),true,(503951/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[61, 69, 22],⟨areaIndex (2,3,7),true,(75123/200000)⟩⟩, .regular ⟨.polynomial 40,[238, 70, 24],⟨areaIndex (2,4,7),true,(370219/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(370219/1000000)⟩, ⟨areaIndex (2,3,7),true,(75123/200000)⟩, ⟨areaIndex (1,4,5),true,(503951/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(500429/1000000)⟩, ⟨areaIndex (1,2,4),true,(504317/1000000)⟩, ⟨areaIndex (7,8,9),false,(57781/250000)⟩,
   ⟨areaIndex (0,7,9),false,(179177/1000000)⟩, ⟨areaIndex (0,8,9),false,(104281/250000)⟩, ⟨areaIndex (3,7,9),false,(61891/125000)⟩,
   ⟨areaIndex (0,2,8),true,(7231/20000)⟩, ⟨areaIndex (0,2,8),false,(5179/10000)⟩, ⟨areaIndex (0,1,4),true,(463787/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 72,[24, 38, 68],⟨areaIndex (3,7,9),true,(40807/100000)⟩⟩, .regular ⟨.polynomial 41,[20, 255, 17, 256, 8],⟨areaIndex (0,3,7),true,(51181/250000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 256, 17, 257, 9],⟨areaIndex (0,4,7),true,(224341/1000000)⟩⟩, .regular ⟨.polynomial 4,[20, 241, 75, 3, 219],⟨areaIndex (0,2,7),true,(128087/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[45, 246, 256, 18, 224],⟨areaIndex (2,5,9),true,(155657/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 243, 46, 5, 221],⟨areaIndex (1,2,7),true,(237151/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 239, 268, 255, 41],⟨areaIndex (1,3,4),true,(461/2500)⟩⟩, .regular ⟨.polynomial 44,[5, 45, 23, 31, 15],⟨areaIndex (0,3,8),true,(215737/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[278, 21, 267, 49, 225],⟨areaIndex (0,2,5),true,(125627/1000000)⟩⟩, .regular ⟨.polynomial 67,[5, 33, 264, 10, 45],⟨areaIndex (2,7,8),true,(84101/500000)⟩⟩,
   .regular ⟨.polynomial 74,[7, 248, 267, 10, 31],⟨areaIndex (0,2,7),true,(26067/200000)⟩⟩, .regular ⟨.polynomial 75,[266, 10, 265, 35, 16],⟨areaIndex (0,3,7),true,(206739/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(206739/1000000)⟩, ⟨areaIndex (0,2,7),true,(26067/200000)⟩, ⟨areaIndex (2,7,8),true,(84101/500000)⟩,
   ⟨areaIndex (0,2,5),true,(125627/1000000)⟩, ⟨areaIndex (0,3,8),true,(215737/1000000)⟩, ⟨areaIndex (1,3,4),true,(461/2500)⟩,
   ⟨areaIndex (1,2,7),true,(237151/1000000)⟩, ⟨areaIndex (2,5,9),true,(155657/1000000)⟩, ⟨areaIndex (0,2,7),true,(128087/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(224341/1000000)⟩, ⟨areaIndex (0,3,7),true,(51181/250000)⟩, ⟨areaIndex (3,7,9),true,(40807/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 5,[67, 75, 21, 261, 47],⟨areaIndex (1,2,8),true,(66473/250000)⟩⟩, .regular ⟨.polynomial 76,[68, 246, 31, 262, 48],⟨areaIndex (1,4,8),true,(12231/62500)⟩⟩,
   .regular ⟨.polynomial 46,[69, 52, 65, 263, 49],⟨areaIndex (1,8,9),true,(58297/200000)⟩⟩, .regular ⟨.polynomial 46,[50, 41, 66, 264, 53],⟨areaIndex (0,1,8),false,(26627/40000)⟩⟩,
   .regular ⟨.polynomial 48,[271, 54, 67, 40, 51],⟨areaIndex (7,8,9),true,(10379/62500)⟩⟩, .regular ⟨.polynomial 49,[59, 259, 33, 269, 235],⟨areaIndex (0,2,9),true,(7553/62500)⟩⟩,
   .regular ⟨.polynomial 50,[59, 273, 256, 73, 12, 38, 28],⟨areaIndex (1,5,7),true,(37763/200000)⟩⟩, .regular ⟨.polynomial 51,[32, 274, 257, 37, 19, 39, 29],⟨areaIndex (4,5,7),true,(127739/500000)⟩⟩,
   .regular ⟨.polynomial 8,[264, 71, 253, 2, 259, 36, 241],⟨areaIndex (2,3,8),true,(16467/125000)⟩⟩, .regular ⟨.polynomial 52,[32, 259, 269, 12, 18, 62, 237],⟨areaIndex (0,1,7),true,(43409/250000)⟩⟩,
   .regular ⟨.polynomial 77,[46, 13, 277, 36, 14, 260, 58],⟨areaIndex (2,5,8),true,(17457/50000)⟩⟩, .regular ⟨.polynomial 53,[16, 261, 63, 64, 271, 37, 239],⟨areaIndex (1,3,7),true,(147079/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(147079/1000000)⟩, ⟨areaIndex (2,5,8),true,(17457/50000)⟩, ⟨areaIndex (0,1,7),true,(43409/250000)⟩,
   ⟨areaIndex (2,3,8),true,(16467/125000)⟩, ⟨areaIndex (4,5,7),true,(127739/500000)⟩, ⟨areaIndex (1,5,7),true,(37763/200000)⟩,
   ⟨areaIndex (0,2,9),true,(7553/62500)⟩, ⟨areaIndex (7,8,9),true,(10379/62500)⟩, ⟨areaIndex (0,1,8),false,(26627/40000)⟩,
   ⟨areaIndex (1,8,9),true,(58297/200000)⟩, ⟨areaIndex (1,4,8),true,(12231/62500)⟩, ⟨areaIndex (1,2,8),true,(66473/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 78,[0, 19, 23, 65, 27, 262, 210],⟨areaIndex (1,7,9),true,(27371/100000)⟩⟩, .regular ⟨.polynomial 55,[273, 2, 50, 66, 11, 263, 241],⟨areaIndex (1,7,8),true,(6237/50000)⟩⟩,
   .regular ⟨.polynomial 79,[83, 14, 77, 66, 41, 50, 34],⟨areaIndex (0,4,8),true,(136299/500000)⟩⟩, .regular ⟨.polynomial 56,[40, 276, 29, 6, 68, 260, 246],⟨areaIndex (3,5,8),true,(228257/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[270, 1, 44, 267, 10, 261, 252],⟨areaIndex (4,8,9),true,(22729/200000)⟩⟩, .regular ⟨.polynomial 58,[7, 284, 3],⟨areaIndex (0,1,8),true,(24461/62500)⟩⟩,
   .regular ⟨.polynomial 80,[8, 36, 5],⟨areaIndex (0,1,9),true,(268169/1000000)⟩⟩, .regular ⟨.polynomial 18,[20, 286, 21],⟨areaIndex (0,2,8),true,(391537/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 286, 31],⟨areaIndex (0,3,9),true,(707809/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 255, 287],⟨areaIndex (3,7,9),false,(60931/125000)⟩⟩,
   .regular ⟨.polynomial 60,[289, 288, 17],⟨areaIndex (0,8,9),true,(5501/15625)⟩⟩, .regular ⟨.polynomial 20,[22, 284, 14],⟨areaIndex (1,2,3),true,(122657/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(122657/250000)⟩, ⟨areaIndex (0,8,9),true,(5501/15625)⟩, ⟨areaIndex (3,7,9),false,(60931/125000)⟩,
   ⟨areaIndex (0,3,9),true,(707809/1000000)⟩, ⟨areaIndex (0,2,8),true,(391537/1000000)⟩, ⟨areaIndex (0,1,9),true,(268169/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(24461/62500)⟩, ⟨areaIndex (4,8,9),true,(22729/200000)⟩, ⟨areaIndex (3,5,8),true,(228257/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(136299/500000)⟩, ⟨areaIndex (1,7,8),true,(6237/50000)⟩, ⟨areaIndex (1,7,9),true,(27371/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 69,[23, 22, 275],⟨areaIndex (1,2,4),true,(138647/250000)⟩⟩, .regular ⟨.polynomial 21,[286, 22, 75],⟨areaIndex (1,3,9),true,(541887/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[277, 28, 63],⟨areaIndex (2,4,7),true,(99151/250000)⟩⟩, .regular ⟨.polynomial 63,[63, 5, 22],⟨areaIndex (3,8,9),false,(215663/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[64, 78, 23],⟨areaIndex (3,7,9),true,(429187/1000000)⟩⟩, .regular ⟨.polynomial 24,[66, 12, 24],⟨areaIndex (4,7,9),true,(415111/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (1,2,5),true,(122657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[27, 17, 298, 21, 305, 36, 276],⟨areaIndex (3,4,7),true,(67/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,4, false⟩,[267, 283, 17, 12, 267],⟨areaIndex (0,4,8),false,(39733/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[268, 284, 18, 13, 12, 287, 277],⟨areaIndex (3,8,9),true,(39459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[268, 5, 300, 34, 268],⟨areaIndex (0,3,7),false,(53/200)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[269, 6, 301, 35, 269],⟨areaIndex (0,7,9),false,(151261/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(151261/1000000)⟩, ⟨areaIndex (0,3,7),false,(53/200)⟩, ⟨areaIndex (3,8,9),true,(39459/250000)⟩,
   ⟨areaIndex (0,4,8),false,(39733/100000)⟩, ⟨areaIndex (3,4,7),true,(67/625)⟩, ⟨areaIndex (1,2,5),true,(122657/250000)⟩,
   ⟨areaIndex (4,7,9),true,(415111/1000000)⟩, ⟨areaIndex (3,7,9),true,(429187/1000000)⟩, ⟨areaIndex (3,8,9),false,(215663/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(99151/250000)⟩, ⟨areaIndex (1,3,9),true,(541887/1000000)⟩, ⟨areaIndex (1,2,4),true,(138647/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[270, 2, 13, 40, 270],⟨areaIndex (0,3,8),false,(277287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[271, 3, 14, 41, 271],⟨areaIndex (0,8,9),false,(206807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, false⟩,[272, 4, 15, 42, 19, 12],⟨areaIndex (1,8,9),true,(74031/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[273, 5, 16, 43, 275, 293],⟨areaIndex (2,3,8),false,(225161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[2, 35, 306, 307, 44, 19],⟨areaIndex (0,3,7),true,(25957/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[3, 36, 307, 308, 26, 68],⟨areaIndex (0,4,7),true,(56653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,3, true⟩,[4, 37, 308, 309, 278, 2, 296],⟨areaIndex (2,3,7),false,(3279/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, false⟩,[5, 38, 309, 310, 6, 9],⟨areaIndex (3,7,8),false,(7319/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[6, 39, 310, 311, 278, 16],⟨areaIndex (3,7,9),false,(96337/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[7, 40, 311, 312, 12, 28],⟨areaIndex (4,7,8),false,(193101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,1,9, true⟩,[276, 12, 7, 307, 276],⟨areaIndex (1,8,9),false,(226589/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[277, 13, 8, 308, 307, 15, 17],⟨areaIndex (4,7,8),true,(141523/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(141523/1000000)⟩, ⟨areaIndex (1,8,9),false,(226589/500000)⟩, ⟨areaIndex (4,7,8),false,(193101/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(96337/200000)⟩, ⟨areaIndex (3,7,8),false,(7319/62500)⟩, ⟨areaIndex (2,3,7),false,(3279/6250)⟩,
   ⟨areaIndex (0,4,7),true,(56653/250000)⟩, ⟨areaIndex (0,3,7),true,(25957/125000)⟩, ⟨areaIndex (2,3,8),false,(225161/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(74031/250000)⟩, ⟨areaIndex (0,8,9),false,(206807/500000)⟩, ⟨areaIndex (0,3,8),false,(277287/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[277, 40, 41, 308, 309, 293, 32],⟨areaIndex (3,7,8),true,(107263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[277, 41, 299, 22, 78, 52],⟨areaIndex (0,2,7),true,(33509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[278, 42, 300, 23, 25, 19],⟨areaIndex (1,2,7),true,(279137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[279, 43, 301, 24, 249, 297],⟨areaIndex (3,5,7),false,(78727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[280, 44, 302, 25, 280],⟨areaIndex (4,5,7),false,(392263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[8, 48, 19, 4, 12, 32],⟨areaIndex (0,3,8),true,(11283/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[9, 49, 20, 5, 328, 12, 81],⟨areaIndex (0,4,8),true,(141617/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,9, true⟩,[10, 50, 21, 6, 289, 19],⟨areaIndex (0,8,9),false,(201759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[11, 51, 22, 7, 32, 5, 320],⟨areaIndex (1,2,8),true,(291077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,3, true⟩,[12, 52, 23, 8, 14, 311],⟨areaIndex (2,3,8),false,(20623/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,7,9, true⟩,[13, 53, 24, 9, 13],⟨areaIndex (7,8,9),false,(108293/500000)⟩⟩, .regular ⟨.polynomial 35,[39, 4, 310],⟨areaIndex (0,2,4),true,(767771/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(767771/1000000)⟩, ⟨areaIndex (7,8,9),false,(108293/500000)⟩, ⟨areaIndex (2,3,8),false,(20623/100000)⟩,
   ⟨areaIndex (1,2,8),true,(291077/1000000)⟩, ⟨areaIndex (0,8,9),false,(201759/500000)⟩, ⟨areaIndex (0,4,8),true,(141617/500000)⟩,
   ⟨areaIndex (0,3,8),true,(11283/50000)⟩, ⟨areaIndex (4,5,7),false,(392263/1000000)⟩, ⟨areaIndex (3,5,7),false,(78727/200000)⟩,
   ⟨areaIndex (1,2,7),true,(279137/1000000)⟩, ⟨areaIndex (0,2,7),true,(33509/250000)⟩, ⟨areaIndex (3,7,8),true,(107263/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 35,[295, 5, 311],⟨areaIndex (0,2,8),false,(505633/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 328, 63],⟨areaIndex (0,2,8),true,(197619/500000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 39, 28],⟨areaIndex (0,3,9),true,(18389/25000)⟩⟩, .regular ⟨.polynomial 81,[8, 40, 46],⟨areaIndex (0,4,9),true,(748943/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 62, 315],⟨areaIndex (1,2,4),true,(579773/1000000)⟩⟩, .regular ⟨.polynomial 65,[56, 67, 16],⟨areaIndex (2,3,7),true,(407201/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[317, 68, 18],⟨areaIndex (2,4,7),true,(16109/40000)⟩⟩, .regular ⟨.polynomial 72,[18, 33, 62],⟨areaIndex (3,7,9),true,(431163/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[20, 51, 63],⟨areaIndex (4,7,9),true,(26327/62500)⟩⟩, .regular ⟨.polynomial 41,[15, 335, 6, 336, 13],⟨areaIndex (0,3,7),true,(44307/200000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 336, 6, 337, 14],⟨areaIndex (0,4,7),true,(3717/15625)⟩⟩, .regular ⟨.polynomial 43,[6, 321, 40, 4, 299],⟨areaIndex (1,2,7),true,(142599/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(142599/500000)⟩, ⟨areaIndex (0,4,7),true,(3717/15625)⟩, ⟨areaIndex (0,3,7),true,(44307/200000)⟩,
   ⟨areaIndex (4,7,9),true,(26327/62500)⟩, ⟨areaIndex (3,7,9),true,(431163/1000000)⟩, ⟨areaIndex (2,4,7),true,(16109/40000)⟩,
   ⟨areaIndex (2,3,7),true,(407201/1000000)⟩, ⟨areaIndex (1,2,4),true,(579773/1000000)⟩, ⟨areaIndex (0,4,9),true,(748943/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(18389/25000)⟩, ⟨areaIndex (0,2,8),true,(197619/500000)⟩, ⟨areaIndex (0,2,8),false,(505633/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 83,[346, 23, 2, 317, 35],⟨areaIndex (3,4,7),true,(113231/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 39, 10, 24, 28],⟨areaIndex (0,3,8),true,(59097/250000)⟩⟩,
   .regular ⟨.polynomial 84,[4, 324, 343, 8, 22],⟨areaIndex (0,2,7),true,(2321/15625)⟩⟩, .regular ⟨.polynomial 67,[0, 26, 342, 9, 40],⟨areaIndex (2,7,8),true,(20303/100000)⟩⟩,
   .regular ⟨.polynomial 74,[5, 326, 345, 9, 23],⟨areaIndex (0,2,7),true,(3797/25000)⟩⟩, .regular ⟨.polynomial 75,[344, 9, 343, 28, 18],⟨areaIndex (0,3,7),true,(46239/200000)⟩⟩,
   .regular ⟨.polynomial 85,[345, 9, 344, 30, 19],⟨areaIndex (0,4,7),true,(241641/1000000)⟩⟩, .regular ⟨.polynomial 76,[61, 324, 24, 340, 42],⟨areaIndex (1,4,8),true,(226259/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[43, 33, 57, 341, 46],⟨areaIndex (0,1,8),false,(588703/1000000)⟩⟩, .regular ⟨.polynomial 86,[19, 326, 7, 332, 23],⟨areaIndex (0,4,8),true,(284833/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[0, 329, 59, 333, 21],⟨areaIndex (4,8,9),true,(117143/1000000)⟩⟩, .regular ⟨.polynomial 48,[350, 49, 60, 34, 24],⟨areaIndex (0,3,8),true,(242131/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(242131/1000000)⟩, ⟨areaIndex (4,8,9),true,(117143/1000000)⟩, ⟨areaIndex (0,4,8),true,(284833/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(588703/1000000)⟩, ⟨areaIndex (1,4,8),true,(226259/1000000)⟩, ⟨areaIndex (0,4,7),true,(241641/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(46239/200000)⟩, ⟨areaIndex (0,2,7),true,(3797/25000)⟩, ⟨areaIndex (2,7,8),true,(20303/100000)⟩,
   ⟨areaIndex (0,2,7),true,(2321/15625)⟩, ⟨areaIndex (0,3,8),true,(59097/250000)⟩, ⟨areaIndex (3,4,7),true,(113231/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 88,[335, 35, 8, 329, 38],⟨areaIndex (2,3,8),true,(149441/1000000)⟩⟩, .regular ⟨.polynomial 89,[7, 336, 36, 25, 352, 341, 48],⟨areaIndex (2,4,7),true,(414159/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[3, 8, 63, 13, 22, 37, 41],⟨areaIndex (0,4,8),true,(152881/500000)⟩⟩, .regular ⟨.polynomial 90,[318, 43, 1, 348, 347, 2, 332],⟨areaIndex (1,2,7),false,(103447/250000)⟩⟩,
   .regular ⟨.polynomial 91,[7, 55, 8],⟨areaIndex (0,1,4),false,(379887/500000)⟩⟩, .regular ⟨.polynomial 17,[324, 2, 340],⟨areaIndex (0,2,8),false,(96621/200000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 357, 14],⟨areaIndex (0,2,7),false,(7483/40000)⟩⟩, .support 92 ⟨areaIndex (1,2,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [19, 0] ⟨areaIndex (0,1,2),true,(70393/200000)⟩,
   .support 93 ⟨areaIndex (0,1,2), areaIndex (1,2,7), areaIndex (0,1,7), (1023/1000)⟩ [0, 4] ⟨areaIndex (0,1,7),true,(131/625)⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,8, true⟩,[4, 353, 14, 0, 9, 354, 338],⟨areaIndex (3,7,8),true,(55627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,8, false⟩,[4, 18, 361, 17, 57, 9],⟨areaIndex (3,7,8),false,(53983/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(53983/500000)⟩, ⟨areaIndex (3,7,8),true,(55627/500000)⟩, ⟨areaIndex (0,1,7),true,(131/625)⟩,
   ⟨areaIndex (0,1,2),true,(70393/200000)⟩, ⟨areaIndex (0,2,7),false,(7483/40000)⟩, ⟨areaIndex (0,2,8),false,(96621/200000)⟩,
   ⟨areaIndex (0,1,4),false,(379887/500000)⟩, ⟨areaIndex (1,2,7),false,(103447/250000)⟩, ⟨areaIndex (0,4,8),true,(152881/500000)⟩,
   ⟨areaIndex (2,4,7),true,(414159/1000000)⟩, ⟨areaIndex (2,3,8),true,(149441/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (3,7,8)) (low := (55627/500000))
    (high := (53983/500000)) hb27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmppmpStage0
