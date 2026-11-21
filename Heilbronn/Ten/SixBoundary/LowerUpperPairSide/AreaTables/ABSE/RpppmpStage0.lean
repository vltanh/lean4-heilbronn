module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RpppmpStage0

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
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118133/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20127814089/200000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,9) false false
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20127814089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,3,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (0,3,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,4,5) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 1 2 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 2 4 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 8 1 3 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 9 2 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 3 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 0 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 7 0 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 3 4 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-105741/100000),[(0,1,3)]), ((105741/100000),[(0,1,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation33 : Relation := .fan (0,1,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 7 8 0 2 4 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,1,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,3,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (3,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,2,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((1),[(2,3,9),(2,8,9)]), ((1023/1000),[(2,3,9)]), ((1023/1000),[(3,8,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 8) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation51 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,1,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,2,3,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,5,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 44, 29],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 51, 46],⟨areaIndex (2,3,7),false,(713361/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 52, 43],⟨areaIndex (2,4,7),false,(695867/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 48, 39],⟨areaIndex (3,7,9),false,(601187/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 48, 16],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 26, 16],⟨areaIndex (2,5,8),false,(695867/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 49, 61, 54, 13],⟨areaIndex (0,1,9),true,(17941/125000)⟩⟩, .regular ⟨.polynomial 7,[51, 43, 50, 44, 2],⟨areaIndex (0,3,7),true,(7609/62500)⟩⟩,
   .regular ⟨.polynomial 8,[61, 29, 57, 34, 14],⟨areaIndex (2,3,8),true,(55281/500000)⟩⟩, .regular ⟨.polynomial 9,[61, 29, 60, 31, 9],⟨areaIndex (0,2,7),true,(10261/100000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 23, 2, 1, 8],⟨areaIndex (0,3,8),true,(3417/31250)⟩⟩, .regular ⟨.polynomial 11,[0, 35, 54, 2, 18],⟨areaIndex (3,8,9),true,(96623/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(96623/1000000)⟩, ⟨areaIndex (0,3,8),true,(3417/31250)⟩, ⟨areaIndex (0,2,7),true,(10261/100000)⟩,
   ⟨areaIndex (2,3,8),true,(55281/500000)⟩, ⟨areaIndex (0,3,7),true,(7609/62500)⟩, ⟨areaIndex (0,1,9),true,(17941/125000)⟩,
   ⟨areaIndex (2,5,8),false,(695867/1000000)⟩, ⟨areaIndex (0,8,9),false,(601187/1000000)⟩, ⟨areaIndex (3,7,9),false,(601187/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(695867/1000000)⟩, ⟨areaIndex (2,3,7),false,(713361/1000000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 0, 55, 25, 8],⟨areaIndex (0,3,8),true,(31731/250000)⟩⟩, .regular ⟨.polynomial 13,[6, 37, 56, 45, 15],⟨areaIndex (0,2,9),true,(110637/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 28, 54, 38, 18],⟨areaIndex (2,4,9),true,(95061/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 7, 35, 70, 48, 61, 22],⟨areaIndex (1,5,7),true,(9397/100000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 59, 34, 63, 1, 3, 23],⟨areaIndex (4,8,9),true,(47793/500000)⟩⟩, .regular ⟨.polynomial 17,[48, 54, 1, 4, 47, 55, 16],⟨areaIndex (3,5,7),true,(147471/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 53, 33, 4, 39, 61, 21],⟨areaIndex (2,3,8),true,(61231/500000)⟩⟩, .regular ⟨.polynomial 19,[1, 40, 29, 45, 32, 42, 16],⟨areaIndex (3,5,8),true,(128247/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[33, 71, 57, 45, 7, 40, 14],⟨areaIndex (0,3,7),true,(61071/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 0, 56, 37, 61, 34, 17],⟨areaIndex (0,4,8),true,(169937/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[69, 31, 36, 59, 62, 35, 26],⟨areaIndex (4,7,8),true,(104867/1000000)⟩⟩, .regular ⟨.polynomial 23,[29, 1, 44],⟨areaIndex (0,2,8),false,(61893/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(61893/100000)⟩, ⟨areaIndex (4,7,8),true,(104867/1000000)⟩, ⟨areaIndex (0,4,8),true,(169937/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(61071/500000)⟩, ⟨areaIndex (3,5,8),true,(128247/1000000)⟩, ⟨areaIndex (2,3,8),true,(61231/500000)⟩,
   ⟨areaIndex (3,5,7),true,(147471/1000000)⟩, ⟨areaIndex (4,8,9),true,(47793/500000)⟩, ⟨areaIndex (1,5,7),true,(9397/100000)⟩,
   ⟨areaIndex (2,4,9),true,(95061/1000000)⟩, ⟨areaIndex (0,2,9),true,(110637/1000000)⟩, ⟨areaIndex (0,3,8),true,(31731/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[14, 61, 43],⟨areaIndex (0,2,8),true,(28861/100000)⟩⟩, .regular ⟨.polynomial 25,[12, 29, 60],⟨areaIndex (3,8,9),false,(381263/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 45, 39],⟨areaIndex (2,3,7),true,(154231/500000)⟩⟩, .regular ⟨.polynomial 27,[48, 46, 4],⟨areaIndex (2,4,7),true,(290867/1000000)⟩⟩,
   .support 28 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (105741/100000)⟩ [83, 32] ⟨areaIndex (0,1,9),true,(22169/125000)⟩, .regular ⟨.polynomial 29,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[37, 11, 17, 5, 72, 53, 47],⟨areaIndex (4,5,8),true,(177817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[37, 52, 9, 6, 74, 55, 45],⟨areaIndex (3,8,9),true,(7819/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[8, 51, 69, 22, 78, 57, 12],⟨areaIndex (3,5,7),true,(189149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[9, 52, 70, 23, 75, 56, 2],⟨areaIndex (4,5,7),true,(197367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[38, 2, 69, 21, 38],⟨areaIndex (0,3,8),false,(351807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[39, 3, 70, 22, 39],⟨areaIndex (0,8,9),false,(503883/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(503883/1000000)⟩, ⟨areaIndex (0,3,8),false,(351807/1000000)⟩, ⟨areaIndex (4,5,7),true,(197367/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(189149/1000000)⟩, ⟨areaIndex (3,8,9),true,(7819/50000)⟩, ⟨areaIndex (4,5,8),true,(177817/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,1,9),true,(22169/125000)⟩, ⟨areaIndex (2,4,7),true,(290867/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(154231/500000)⟩, ⟨areaIndex (3,8,9),false,(381263/1000000)⟩, ⟨areaIndex (0,2,8),true,(28861/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[40, 4, 71, 23, 41, 37],⟨areaIndex (2,8,9),false,(255671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[1, 46, 73, 74, 24, 80],⟨areaIndex (0,3,7),true,(30303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[2, 47, 74, 75, 16, 78],⟨areaIndex (0,4,7),true,(159453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[3, 48, 75, 76, 44, 2],⟨areaIndex (2,7,9),false,(532199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[4, 49, 76, 77, 44, 14],⟨areaIndex (3,7,9),false,(566979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 61, 14, 97, 96, 95],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[42, 8, 62, 14, 94, 93],⟨areaIndex (0,2,7),true,(51931/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[2, 52, 11, 56, 5, 86],⟨areaIndex (0,3,8),true,(19453/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[3, 53, 12, 57, 91, 5, 84],⟨areaIndex (0,4,8),true,(53547/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[4, 54, 13, 58, 46, 5],⟨areaIndex (2,8,9),false,(438697/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[83, 23],⟨areaIndex (0,2,4),true,(704717/1000000)⟩⟩, .regular ⟨.polynomial 31,[84, 24],⟨areaIndex (0,4,9),true,(704717/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(704717/1000000)⟩, ⟨areaIndex (0,2,4),true,(704717/1000000)⟩, ⟨areaIndex (2,8,9),false,(438697/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(53547/250000)⟩, ⟨areaIndex (0,3,8),true,(19453/125000)⟩, ⟨areaIndex (0,2,7),true,(51931/500000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (3,7,9),false,(566979/1000000)⟩, ⟨areaIndex (2,7,9),false,(532199/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(159453/1000000)⟩, ⟨areaIndex (0,3,7),true,(30303/200000)⟩, ⟨areaIndex (2,8,9),false,(255671/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[25, 58],⟨areaIndex (2,4,5),true,(704717/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 86, 76],⟨areaIndex (0,1,8),true,(21289/62500)⟩⟩,
   .regular ⟨.polynomial 34,[56, 5, 71],⟨areaIndex (0,2,8),false,(574679/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 88, 70],⟨areaIndex (0,2,8),true,(144931/500000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 14, 88],⟨areaIndex (3,7,9),false,(33917/62500)⟩⟩, .regular ⟨.polynomial 4,[57, 9, 21],⟨areaIndex (0,8,9),false,(475183/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 90, 97, 91, 0],⟨areaIndex (0,3,7),true,(166283/1000000)⟩⟩, .regular ⟨.polynomial 9,[8, 75, 106, 27, 55],⟨areaIndex (0,2,7),true,(3281/31250)⟩⟩,
   .regular ⟨.polynomial 12,[1, 24, 99, 69, 3],⟨areaIndex (0,3,8),true,(3337/20000)⟩⟩, .regular ⟨.polynomial 36,[7, 70, 94, 86, 22],⟨areaIndex (1,7,8),true,(28657/250000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 71, 95, 39, 23],⟨areaIndex (2,7,8),true,(108997/1000000)⟩⟩, .regular ⟨.polynomial 38,[96, 27, 94, 72, 24],⟨areaIndex (7,8,9),true,(28773/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(28773/250000)⟩, ⟨areaIndex (2,7,8),true,(108997/1000000)⟩, ⟨areaIndex (1,7,8),true,(28657/250000)⟩,
   ⟨areaIndex (0,3,8),true,(3337/20000)⟩, ⟨areaIndex (0,2,7),true,(3281/31250)⟩, ⟨areaIndex (0,3,7),true,(166283/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(475183/1000000)⟩, ⟨areaIndex (3,7,9),false,(33917/62500)⟩, ⟨areaIndex (0,2,8),true,(144931/500000)⟩,
   ⟨areaIndex (0,2,8),false,(574679/1000000)⟩, ⟨areaIndex (0,1,8),true,(21289/62500)⟩, ⟨areaIndex (2,4,5),true,(704717/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[31, 84, 103, 92, 62],⟨areaIndex (0,2,9),true,(23021/200000)⟩⟩, .regular ⟨.polynomial 18,[87, 96, 76, 0, 82, 104, 64],⟨areaIndex (2,3,8),true,(61467/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 99, 104, 3, 113, 39, 68],⟨areaIndex (5,7,8),true,(96871/1000000)⟩⟩, .regular ⟨.polynomial 22,[110, 3, 77, 100, 15, 76, 67],⟨areaIndex (4,7,8),true,(54479/500000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 101, 6],⟨areaIndex (0,1,8),true,(90563/250000)⟩⟩, .regular ⟨.polynomial 24,[9, 102, 6],⟨areaIndex (0,2,8),true,(306989/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 70, 102],⟨areaIndex (3,7,9),false,(16497/31250)⟩⟩, .regular ⟨.polynomial 25,[10, 71, 35],⟨areaIndex (0,8,9),false,(463957/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[105, 104, 8],⟨areaIndex (0,8,9),true,(75273/250000)⟩⟩, .regular ⟨.polynomial 43,[98, 11, 82],⟨areaIndex (1,3,7),true,(75157/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 11, 83],⟨areaIndex (2,3,7),true,(324931/1000000)⟩⟩, .regular ⟨.polynomial 27,[92, 12, 7],⟨areaIndex (2,4,7),true,(62191/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(62191/200000)⟩, ⟨areaIndex (2,3,7),true,(324931/1000000)⟩, ⟨areaIndex (1,3,7),true,(75157/250000)⟩,
   ⟨areaIndex (0,8,9),true,(75273/250000)⟩, ⟨areaIndex (0,8,9),false,(463957/1000000)⟩, ⟨areaIndex (3,7,9),false,(16497/31250)⟩,
   ⟨areaIndex (0,2,8),true,(306989/1000000)⟩, ⟨areaIndex (0,1,8),true,(90563/250000)⟩, ⟨areaIndex (4,7,8),true,(54479/500000)⟩,
   ⟨areaIndex (5,7,8),true,(96871/1000000)⟩, ⟨areaIndex (2,3,8),true,(61467/500000)⟩, ⟨areaIndex (0,2,9),true,(23021/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[85, 40, 12],⟨areaIndex (3,7,9),true,(45559/125000)⟩⟩, .support 45 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [8, 5] ⟨areaIndex (0,1,9),true,(197961/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[81, 12, 17, 8, 116, 25, 91],⟨areaIndex (4,5,8),true,(103243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[24, 16, 112, 19, 117, 26, 0],⟨areaIndex (4,5,7),true,(212727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[80, 3, 112, 21, 80],⟨areaIndex (0,3,7),false,(65943/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[81, 4, 113, 22, 84, 101],⟨areaIndex (2,3,7),false,(291743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[10, 18, 114, 115, 21, 121],⟨areaIndex (0,3,7),true,(172557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[11, 19, 115, 116, 34, 31],⟨areaIndex (0,4,7),true,(92097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[12, 20, 116, 117, 85, 34],⟨areaIndex (2,7,9),false,(503713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 94, 22, 19, 32, 98, 5],⟨areaIndex (4,5,8),true,(53931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[15, 22, 50, 95, 3, 125],⟨areaIndex (0,3,8),true,(173377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[16, 23, 51, 96, 130, 3, 35],⟨areaIndex (0,4,8),true,(231809/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(231809/1000000)⟩, ⟨areaIndex (0,3,8),true,(173377/1000000)⟩, ⟨areaIndex (4,5,8),true,(53931/250000)⟩,
   ⟨areaIndex (2,7,9),false,(503713/1000000)⟩, ⟨areaIndex (0,4,7),true,(92097/500000)⟩, ⟨areaIndex (0,3,7),true,(172557/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(291743/500000)⟩, ⟨areaIndex (0,3,7),false,(65943/200000)⟩, ⟨areaIndex (4,5,7),true,(212727/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(103243/500000)⟩, ⟨areaIndex (0,1,9),true,(197961/1000000)⟩, ⟨areaIndex (3,7,9),true,(45559/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[17, 24, 52, 97, 85, 3],⟨areaIndex (2,8,9),false,(82587/200000)⟩⟩, .regular ⟨.polynomial 30,[122, 21],⟨areaIndex (0,2,4),true,(88601/125000)⟩⟩,
   .regular ⟨.polynomial 31,[123, 22],⟨areaIndex (0,4,9),true,(88601/125000)⟩⟩, .regular ⟨.polynomial 32,[23, 24],⟨areaIndex (2,4,5),true,(712679/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[94, 4, 109],⟨areaIndex (0,2,8),false,(278529/500000)⟩⟩, .regular ⟨.polynomial 3,[93, 10, 125],⟨areaIndex (3,7,9),false,(52163/100000)⟩⟩,
   .regular ⟨.polynomial 4,[94, 7, 58],⟨areaIndex (0,8,9),false,(45743/100000)⟩⟩, .regular ⟨.polynomial 7,[8, 127, 134, 128, 0],⟨areaIndex (0,3,7),true,(88173/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 112, 143, 20, 92],⟨areaIndex (0,2,7),true,(53771/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 61, 136, 106, 3],⟨areaIndex (0,3,8),true,(88299/500000)⟩⟩,
   .regular ⟨.polynomial 46,[52, 107, 131, 24, 17],⟨areaIndex (1,7,8),true,(128409/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 108, 132, 24, 18],⟨areaIndex (2,7,8),true,(1906/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(1906/15625)⟩, ⟨areaIndex (1,7,8),true,(128409/1000000)⟩, ⟨areaIndex (0,3,8),true,(88299/500000)⟩,
   ⟨areaIndex (0,2,7),true,(53771/500000)⟩, ⟨areaIndex (0,3,7),true,(88173/500000)⟩, ⟨areaIndex (0,8,9),false,(45743/100000)⟩,
   ⟨areaIndex (3,7,9),false,(52163/100000)⟩, ⟨areaIndex (0,2,8),false,(278529/500000)⟩, ⟨areaIndex (2,4,5),true,(712679/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(88601/125000)⟩, ⟨areaIndex (0,2,4),true,(88601/125000)⟩, ⟨areaIndex (2,8,9),false,(82587/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 48,[133, 23, 132, 109, 19],⟨areaIndex (7,8,9),true,(25807/200000)⟩⟩, .regular ⟨.polynomial 13,[23, 121, 140, 129, 99],⟨areaIndex (0,2,9),true,(117827/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[124, 29, 113, 0, 119, 141, 101],⟨areaIndex (2,3,8),true,(126187/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 136, 141, 3, 150, 35, 105],⟨areaIndex (5,7,8),true,(12439/125000)⟩⟩,
   .regular ⟨.polynomial 22,[147, 3, 114, 137, 13, 113, 104],⟨areaIndex (4,7,8),true,(13903/125000)⟩⟩, .regular ⟨.polynomial 40,[59, 138, 6],⟨areaIndex (0,1,8),true,(376033/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 33, 17],⟨areaIndex (0,2,9),false,(668901/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 107, 139],⟨areaIndex (3,7,9),false,(517841/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 108, 72],⟨areaIndex (0,8,9),false,(454209/1000000)⟩⟩, .regular ⟨.polynomial 42,[142, 141, 8],⟨areaIndex (0,8,9),true,(63007/200000)⟩⟩,
   .regular ⟨.polynomial 43,[135, 11, 119],⟨areaIndex (1,3,7),true,(314409/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 11, 120],⟨areaIndex (2,3,7),true,(341171/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(341171/1000000)⟩, ⟨areaIndex (1,3,7),true,(314409/1000000)⟩, ⟨areaIndex (0,8,9),true,(63007/200000)⟩,
   ⟨areaIndex (0,8,9),false,(454209/1000000)⟩, ⟨areaIndex (3,7,9),false,(517841/1000000)⟩, ⟨areaIndex (0,2,9),false,(668901/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(376033/1000000)⟩, ⟨areaIndex (4,7,8),true,(13903/125000)⟩, ⟨areaIndex (5,7,8),true,(12439/125000)⟩,
   ⟨areaIndex (2,3,8),true,(126187/1000000)⟩, ⟨areaIndex (0,2,9),true,(117827/1000000)⟩, ⟨areaIndex (7,8,9),true,(25807/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[129, 12, 7],⟨areaIndex (2,4,7),true,(5097/15625)⟩⟩, .regular ⟨.polynomial 44,[122, 77, 12],⟨areaIndex (3,7,9),true,(75683/200000)⟩⟩,
   .support 45 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [8, 5] ⟨areaIndex (0,1,9),true,(8363/40000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[22, 15, 148, 18, 153, 23, 29],⟨areaIndex (4,5,7),true,(110073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[116, 2, 148, 20, 116],⟨areaIndex (0,3,7),false,(78943/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[117, 3, 149, 21, 120, 137],⟨areaIndex (2,3,7),false,(1427/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[9, 17, 150, 151, 20, 157],⟨areaIndex (0,3,7),true,(11141/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[10, 18, 151, 152, 31, 28],⟨areaIndex (0,4,7),true,(12037/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[11, 19, 152, 153, 13, 31],⟨areaIndex (2,7,9),false,(239767/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 130, 21, 18, 29, 134, 5],⟨areaIndex (4,5,8),true,(27759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[14, 21, 86, 131, 3, 161],⟨areaIndex (0,3,8),true,(178467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[15, 22, 87, 132, 166, 3, 32],⟨areaIndex (0,4,8),true,(237629/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(237629/1000000)⟩, ⟨areaIndex (0,3,8),true,(178467/1000000)⟩, ⟨areaIndex (4,5,8),true,(27759/125000)⟩,
   ⟨areaIndex (2,7,9),false,(239767/500000)⟩, ⟨areaIndex (0,4,7),true,(12037/62500)⟩, ⟨areaIndex (0,3,7),true,(11141/62500)⟩,
   ⟨areaIndex (2,3,7),false,(1427/2500)⟩, ⟨areaIndex (0,3,7),false,(78943/250000)⟩, ⟨areaIndex (4,5,7),true,(110073/500000)⟩,
   ⟨areaIndex (0,1,9),true,(8363/40000)⟩, ⟨areaIndex (3,7,9),true,(75683/200000)⟩, ⟨areaIndex (2,4,7),true,(5097/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[16, 23, 88, 133, 121, 3],⟨areaIndex (2,8,9),false,(401097/1000000)⟩⟩, .regular ⟨.polynomial 30,[158, 20],⟨areaIndex (0,2,4),true,(355537/500000)⟩⟩,
   .regular ⟨.polynomial 31,[159, 21],⟨areaIndex (0,4,9),true,(355537/500000)⟩⟩, .regular ⟨.polynomial 32,[22, 23],⟨areaIndex (2,4,5),true,(358793/500000)⟩⟩,
   .regular ⟨.polynomial 34,[130, 4, 145],⟨areaIndex (0,2,8),false,(275619/500000)⟩⟩, .regular ⟨.polynomial 3,[129, 10, 161],⟨areaIndex (3,7,9),false,(515931/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[130, 7, 94],⟨areaIndex (0,8,9),false,(22617/50000)⟩⟩, .regular ⟨.polynomial 7,[8, 163, 170, 164, 0],⟨areaIndex (0,3,7),true,(179377/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 148, 179, 19, 128],⟨areaIndex (0,2,7),true,(109389/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 97, 172, 142, 3],⟨areaIndex (0,3,8),true,(179467/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[88, 143, 167, 23, 17],⟨areaIndex (1,7,8),true,(138137/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 144, 168, 23, 18],⟨areaIndex (2,7,8),true,(132697/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(132697/1000000)⟩, ⟨areaIndex (1,7,8),true,(138137/1000000)⟩, ⟨areaIndex (0,3,8),true,(179467/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(109389/1000000)⟩, ⟨areaIndex (0,3,7),true,(179377/1000000)⟩, ⟨areaIndex (0,8,9),false,(22617/50000)⟩,
   ⟨areaIndex (3,7,9),false,(515931/1000000)⟩, ⟨areaIndex (0,2,8),false,(275619/500000)⟩, ⟨areaIndex (2,4,5),true,(358793/500000)⟩,
   ⟨areaIndex (0,4,9),true,(355537/500000)⟩, ⟨areaIndex (0,2,4),true,(355537/500000)⟩, ⟨areaIndex (2,8,9),false,(401097/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 48,[169, 22, 168, 145, 19],⟨areaIndex (7,8,9),true,(138839/1000000)⟩⟩, .regular ⟨.polynomial 13,[22, 157, 176, 165, 135],⟨areaIndex (0,2,9),true,(23859/200000)⟩⟩,
   .regular ⟨.polynomial 18,[160, 28, 149, 0, 155, 177, 137],⟨areaIndex (2,3,8),true,(128213/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 172, 177, 3, 186, 34, 141],⟨areaIndex (5,7,8),true,(50699/500000)⟩⟩,
   .regular ⟨.polynomial 22,[183, 3, 150, 173, 13, 149, 140],⟨areaIndex (4,7,8),true,(22549/200000)⟩⟩, .regular ⟨.polynomial 40,[95, 174, 6],⟨areaIndex (0,1,8),true,(385761/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 32, 17],⟨areaIndex (0,2,9),false,(6373/10000)⟩⟩, .regular ⟨.polynomial 41,[11, 143, 175],⟨areaIndex (3,7,9),false,(51481/100000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 144, 108],⟨areaIndex (0,8,9),false,(22567/50000)⟩⟩, .regular ⟨.polynomial 42,[178, 177, 8],⟨areaIndex (0,8,9),true,(324839/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[171, 11, 155],⟨areaIndex (1,3,7),true,(324137/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 11, 156],⟨areaIndex (2,3,7),true,(35391/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(35391/100000)⟩, ⟨areaIndex (1,3,7),true,(324137/1000000)⟩, ⟨areaIndex (0,8,9),true,(324839/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(22567/50000)⟩, ⟨areaIndex (3,7,9),false,(51481/100000)⟩, ⟨areaIndex (0,2,9),false,(6373/10000)⟩,
   ⟨areaIndex (0,1,8),true,(385761/1000000)⟩, ⟨areaIndex (4,7,8),true,(22549/200000)⟩, ⟨areaIndex (5,7,8),true,(50699/500000)⟩,
   ⟨areaIndex (2,3,8),true,(128213/1000000)⟩, ⟨areaIndex (0,2,9),true,(23859/200000)⟩, ⟨areaIndex (7,8,9),true,(138839/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[165, 12, 7],⟨areaIndex (2,4,7),true,(169221/500000)⟩⟩, .regular ⟨.polynomial 44,[158, 5, 12],⟨areaIndex (3,8,9),false,(282971/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[159, 114, 13],⟨areaIndex (3,7,9),true,(388219/1000000)⟩⟩, .support 45 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 6] ⟨areaIndex (0,1,9),true,(107783/500000)⟩,
   .support 50 ⟨areaIndex (2,3,9), areaIndex (2,8,9), areaIndex (3,8,9), (1023/1000)⟩ [2, 27] ⟨areaIndex (2,3,9),false,(232737/500000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[24, 17, 186, 20, 191, 25, 31],⟨areaIndex (4,5,7),true,(223987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[154, 3, 186, 22, 154],⟨areaIndex (0,3,7),false,(19123/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[155, 4, 187, 23, 158, 175],⟨areaIndex (2,3,7),false,(566979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[11, 19, 188, 189, 22, 195],⟨areaIndex (0,3,7),true,(8999/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[12, 20, 189, 190, 33, 30],⟨areaIndex (0,4,7),true,(195483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[13, 21, 190, 191, 15, 33],⟨areaIndex (2,7,9),false,(457313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 168, 23, 20, 31, 172, 5],⟨areaIndex (4,5,8),true,(225069/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(225069/1000000)⟩, ⟨areaIndex (2,7,9),false,(457313/1000000)⟩, ⟨areaIndex (0,4,7),true,(195483/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(8999/50000)⟩, ⟨areaIndex (2,3,7),false,(566979/1000000)⟩, ⟨areaIndex (0,3,7),false,(19123/62500)⟩,
   ⟨areaIndex (4,5,7),true,(223987/1000000)⟩, ⟨areaIndex (2,3,9),false,(232737/500000)⟩, ⟨areaIndex (0,1,9),true,(107783/500000)⟩,
   ⟨areaIndex (3,7,9),true,(388219/1000000)⟩, ⟨areaIndex (3,8,9),false,(282971/1000000)⟩, ⟨areaIndex (2,4,7),true,(169221/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[16, 23, 124, 169, 3, 199],⟨areaIndex (0,3,8),true,(180041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[17, 24, 125, 170, 204, 3, 34],⟨areaIndex (0,4,8),true,(239723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[18, 25, 126, 171, 9, 3],⟨areaIndex (2,8,9),false,(94727/250000)⟩⟩, .regular ⟨.polynomial 30,[196, 22],⟨areaIndex (0,2,4),true,(142519/200000)⟩⟩,
   .regular ⟨.polynomial 31,[197, 23],⟨areaIndex (0,4,9),true,(142519/200000)⟩⟩, .regular ⟨.polynomial 32,[24, 25],⟨areaIndex (2,4,5),true,(720993/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[168, 4, 183],⟨areaIndex (0,2,8),false,(68643/125000)⟩⟩, .regular ⟨.polynomial 3,[167, 10, 199],⟨areaIndex (3,7,9),false,(514207/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[168, 7, 132],⟨areaIndex (0,8,9),false,(225383/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 201, 208, 202, 0],⟨areaIndex (0,3,7),true,(22541/125000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 186, 217, 21, 166],⟨areaIndex (0,2,7),true,(2771/25000)⟩⟩, .regular ⟨.polynomial 12,[1, 135, 210, 180, 3],⟨areaIndex (0,3,8),true,(90179/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(90179/500000)⟩, ⟨areaIndex (0,2,7),true,(2771/25000)⟩, ⟨areaIndex (0,3,7),true,(22541/125000)⟩,
   ⟨areaIndex (0,8,9),false,(225383/500000)⟩, ⟨areaIndex (3,7,9),false,(514207/1000000)⟩, ⟨areaIndex (0,2,8),false,(68643/125000)⟩,
   ⟨areaIndex (2,4,5),true,(720993/1000000)⟩, ⟨areaIndex (0,4,9),true,(142519/200000)⟩, ⟨areaIndex (0,2,4),true,(142519/200000)⟩,
   ⟨areaIndex (2,8,9),false,(94727/250000)⟩, ⟨areaIndex (0,4,8),true,(239723/1000000)⟩, ⟨areaIndex (0,3,8),true,(180041/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[126, 181, 205, 25, 17],⟨areaIndex (1,7,8),true,(145521/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 182, 206, 25, 18],⟨areaIndex (2,7,8),true,(70631/500000)⟩⟩,
   .regular ⟨.polynomial 48,[207, 23, 206, 183, 19],⟨areaIndex (7,8,9),true,(36567/250000)⟩⟩, .regular ⟨.polynomial 13,[23, 195, 214, 203, 173],⟨areaIndex (0,2,9),true,(120153/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[198, 30, 187, 0, 193, 215, 175],⟨areaIndex (2,3,8),true,(6481/50000)⟩⟩, .regular ⟨.polynomial 39,[11, 210, 215, 3, 224, 36, 179],⟨areaIndex (5,7,8),true,(102821/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[221, 3, 188, 211, 13, 187, 178],⟨areaIndex (4,7,8),true,(56937/500000)⟩⟩, .regular ⟨.polynomial 40,[133, 212, 6],⟨areaIndex (0,1,8),true,(78629/200000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 34, 17],⟨areaIndex (0,2,9),false,(603213/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 181, 213],⟨areaIndex (3,7,9),false,(513859/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 182, 146],⟨areaIndex (0,8,9),false,(450449/1000000)⟩⟩, .regular ⟨.polynomial 42,[216, 215, 8],⟨areaIndex (0,8,9),true,(83067/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(83067/250000)⟩, ⟨areaIndex (0,8,9),false,(450449/1000000)⟩, ⟨areaIndex (3,7,9),false,(513859/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(603213/1000000)⟩, ⟨areaIndex (0,1,8),true,(78629/200000)⟩, ⟨areaIndex (4,7,8),true,(56937/500000)⟩,
   ⟨areaIndex (5,7,8),true,(102821/1000000)⟩, ⟨areaIndex (2,3,8),true,(6481/50000)⟩, ⟨areaIndex (0,2,9),true,(120153/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(36567/250000)⟩, ⟨areaIndex (2,7,8),true,(70631/500000)⟩, ⟨areaIndex (1,7,8),true,(145521/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[209, 11, 193],⟨areaIndex (1,3,7),true,(331521/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 11, 194],⟨areaIndex (2,3,7),true,(181941/500000)⟩⟩,
   .regular ⟨.polynomial 27,[203, 12, 7],⟨areaIndex (2,4,7),true,(43517/125000)⟩⟩, .regular ⟨.polynomial 44,[196, 5, 12],⟨areaIndex (3,8,9),false,(274591/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[197, 152, 13],⟨areaIndex (3,7,9),true,(6182/15625)⟩⟩, .support 45 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 6] ⟨areaIndex (0,1,9),true,(110017/500000)⟩,
   .support 50 ⟨areaIndex (2,3,9), areaIndex (2,8,9), areaIndex (3,8,9), (1023/1000)⟩ [2, 27] ⟨areaIndex (2,3,9),false,(436129/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[24, 17, 224, 20, 229, 25, 31],⟨areaIndex (4,5,7),true,(22601/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[192, 3, 224, 22, 192],⟨areaIndex (0,3,7),false,(298539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[193, 4, 225, 23, 196, 213],⟨areaIndex (2,3,7),false,(28289/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[11, 19, 226, 227, 22, 233],⟨areaIndex (0,3,7),true,(4513/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[12, 20, 227, 228, 33, 30],⟨areaIndex (0,4,7),true,(24577/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(24577/125000)⟩, ⟨areaIndex (0,3,7),true,(4513/25000)⟩, ⟨areaIndex (2,3,7),false,(28289/50000)⟩,
   ⟨areaIndex (0,3,7),false,(298539/1000000)⟩, ⟨areaIndex (4,5,7),true,(22601/100000)⟩, ⟨areaIndex (2,3,9),false,(436129/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(110017/500000)⟩, ⟨areaIndex (3,7,9),true,(6182/15625)⟩, ⟨areaIndex (3,8,9),false,(274591/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(43517/125000)⟩, ⟨areaIndex (2,3,7),true,(181941/500000)⟩, ⟨areaIndex (1,3,7),true,(331521/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[13, 21, 228, 229, 15, 33],⟨areaIndex (2,7,9),false,(108091/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 206, 23, 20, 31, 210, 5],⟨areaIndex (4,5,8),true,(113349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[194, 6, 214, 11, 164, 211],⟨areaIndex (3,5,7),false,(88697/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[195, 7, 215, 12, 195],⟨areaIndex (4,5,7),false,(440731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[18, 25, 164, 209, 5, 239],⟨areaIndex (0,3,8),true,(180539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[19, 26, 165, 210, 244, 5, 36],⟨areaIndex (0,4,8),true,(240601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[20, 27, 166, 211, 11, 5],⟨areaIndex (2,8,9),false,(89013/250000)⟩⟩, .regular ⟨.polynomial 31,[236, 24],⟨areaIndex (0,4,9),true,(178431/250000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 26],⟨areaIndex (2,4,5),true,(144709/200000)⟩⟩, .regular ⟨.polynomial 34,[207, 3, 222],⟨areaIndex (0,2,8),false,(274133/500000)⟩⟩,
   .regular ⟨.polynomial 3,[206, 11, 238],⟨areaIndex (3,7,9),false,(513667/1000000)⟩⟩, .regular ⟨.polynomial 4,[207, 6, 171],⟨areaIndex (0,8,9),false,(112567/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(112567/250000)⟩, ⟨areaIndex (3,7,9),false,(513667/1000000)⟩, ⟨areaIndex (0,2,8),false,(274133/500000)⟩,
   ⟨areaIndex (2,4,5),true,(144709/200000)⟩, ⟨areaIndex (0,4,9),true,(178431/250000)⟩, ⟨areaIndex (2,8,9),false,(89013/250000)⟩,
   ⟨areaIndex (0,4,8),true,(240601/1000000)⟩, ⟨areaIndex (0,3,8),true,(180539/1000000)⟩, ⟨areaIndex (4,5,7),false,(440731/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(88697/200000)⟩, ⟨areaIndex (4,5,8),true,(113349/500000)⟩, ⟨areaIndex (2,7,9),false,(108091/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 7,[7, 240, 247, 241, 0],⟨areaIndex (0,3,7),true,(18063/100000)⟩⟩, .regular ⟨.polynomial 51,[7, 241, 5, 242, 1],⟨areaIndex (0,4,7),true,(197109/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 174, 249, 219, 3],⟨areaIndex (0,3,8),true,(1129/6250)⟩⟩, .regular ⟨.polynomial 46,[165, 220, 244, 26, 18],⟨areaIndex (1,7,8),true,(75721/500000)⟩⟩,
   .regular ⟨.polynomial 52,[3, 228, 247, 26, 13],⟨areaIndex (0,2,7),true,(22837/200000)⟩⟩, .regular ⟨.polynomial 47,[0, 222, 246, 27, 20],⟨areaIndex (2,7,8),true,(74463/500000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 230, 249, 27, 14],⟨areaIndex (0,2,7),true,(115053/1000000)⟩⟩, .regular ⟨.polynomial 48,[248, 26, 247, 224, 22],⟨areaIndex (7,8,9),true,(76111/500000)⟩⟩,
   .regular ⟨.polynomial 13,[26, 236, 255, 244, 214],⟨areaIndex (0,2,9),true,(120743/1000000)⟩⟩, .regular ⟨.polynomial 18,[239, 33, 228, 0, 234, 256, 216],⟨areaIndex (2,3,8),true,(130679/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 251, 256, 4, 265, 39, 220],⟨areaIndex (5,7,8),true,(52009/500000)⟩⟩, .regular ⟨.polynomial 22,[262, 3, 229, 252, 15, 228, 219],⟨areaIndex (4,7,8),true,(114769/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(114769/1000000)⟩, ⟨areaIndex (5,7,8),true,(52009/500000)⟩, ⟨areaIndex (2,3,8),true,(130679/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(120743/1000000)⟩, ⟨areaIndex (7,8,9),true,(76111/500000)⟩, ⟨areaIndex (0,2,7),true,(115053/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(74463/500000)⟩, ⟨areaIndex (0,2,7),true,(22837/200000)⟩, ⟨areaIndex (1,7,8),true,(75721/500000)⟩,
   ⟨areaIndex (0,3,8),true,(1129/6250)⟩, ⟨areaIndex (0,4,7),true,(197109/1000000)⟩, ⟨areaIndex (0,3,7),true,(18063/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[174, 253, 8],⟨areaIndex (0,1,8),true,(199533/500000)⟩⟩, .regular ⟨.polynomial 49,[15, 37, 18],⟨areaIndex (0,2,9),false,(11441/20000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 222, 254],⟨areaIndex (3,7,9),false,(513557/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 223, 187],⟨areaIndex (0,8,9),false,(450167/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[257, 256, 8],⟨areaIndex (0,8,9),true,(169111/500000)⟩⟩, .regular ⟨.polynomial 43,[250, 13, 234],⟨areaIndex (1,3,7),true,(168721/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 12, 235],⟨areaIndex (2,3,7),true,(74521/200000)⟩⟩, .regular ⟨.polynomial 27,[244, 13, 7],⟨areaIndex (2,4,7),true,(71339/200000)⟩⟩,
   .regular ⟨.polynomial 44,[237, 5, 12],⟨areaIndex (3,8,9),false,(53667/200000)⟩⟩, .regular ⟨.polynomial 44,[238, 193, 13],⟨areaIndex (3,7,9),true,(200801/500000)⟩⟩,
   .support 45 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 6] ⟨areaIndex (0,1,9),true,(111729/500000)⟩, .support 50 ⟨areaIndex (2,3,9), areaIndex (2,8,9), areaIndex (3,8,9), (1023/1000)⟩ [2, 28] ⟨areaIndex (2,3,9),false,(411587/1000000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(411587/1000000)⟩, ⟨areaIndex (0,1,9),true,(111729/500000)⟩, ⟨areaIndex (3,7,9),true,(200801/500000)⟩,
   ⟨areaIndex (3,8,9),false,(53667/200000)⟩, ⟨areaIndex (2,4,7),true,(71339/200000)⟩, ⟨areaIndex (2,3,7),true,(74521/200000)⟩,
   ⟨areaIndex (1,3,7),true,(168721/500000)⟩, ⟨areaIndex (0,8,9),true,(169111/500000)⟩, ⟨areaIndex (0,8,9),false,(450167/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(513557/1000000)⟩, ⟨areaIndex (0,2,9),false,(11441/20000)⟩, ⟨areaIndex (0,1,8),true,(199533/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[26, 18, 265, 17, 270, 27, 34],⟨areaIndex (4,5,7),true,(228013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[233, 3, 265, 24, 233],⟨areaIndex (0,3,7),false,(58517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[234, 4, 266, 25, 237, 254],⟨areaIndex (2,3,7),false,(565399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[11, 19, 267, 268, 24, 274],⟨areaIndex (0,3,7),true,(180691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[12, 20, 268, 269, 34, 32],⟨areaIndex (0,4,7),true,(98577/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[13, 21, 269, 270, 15, 34],⟨areaIndex (2,7,9),false,(12789/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 247, 24, 20, 33, 251, 5],⟨areaIndex (4,5,8),true,(2849/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[235, 6, 255, 11, 205, 252],⟨areaIndex (3,5,7),false,(217341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[236, 7, 256, 12, 236],⟨areaIndex (4,5,7),false,(108043/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[18, 25, 205, 250, 5, 280],⟨areaIndex (0,3,8),true,(180697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[19, 26, 206, 251, 285, 5, 38],⟨areaIndex (0,4,8),true,(241051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[20, 27, 207, 252, 11, 5],⟨areaIndex (2,8,9),false,(336341/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(336341/1000000)⟩, ⟨areaIndex (0,4,8),true,(241051/1000000)⟩, ⟨areaIndex (0,3,8),true,(180697/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(108043/250000)⟩, ⟨areaIndex (3,5,7),false,(217341/500000)⟩, ⟨areaIndex (4,5,8),true,(2849/12500)⟩,
   ⟨areaIndex (2,7,9),false,(12789/31250)⟩, ⟨areaIndex (0,4,7),true,(98577/500000)⟩, ⟨areaIndex (0,3,7),true,(180691/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(565399/1000000)⟩, ⟨areaIndex (0,3,7),false,(58517/200000)⟩, ⟨areaIndex (4,5,7),true,(228013/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[277, 24],⟨areaIndex (0,4,9),true,(714619/1000000)⟩⟩, .regular ⟨.polynomial 32,[25, 26],⟨areaIndex (2,4,5),true,(725637/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[248, 3, 263],⟨areaIndex (0,2,8),false,(68477/125000)⟩⟩, .regular ⟨.polynomial 3,[247, 11, 279],⟨areaIndex (3,7,9),false,(64187/125000)⟩⟩,
   .regular ⟨.polynomial 4,[248, 6, 212],⟨areaIndex (0,8,9),false,(45011/100000)⟩⟩, .regular ⟨.polynomial 7,[7, 281, 288, 282, 0],⟨areaIndex (0,3,7),true,(90363/500000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 282, 5, 283, 1],⟨areaIndex (0,4,7),true,(12341/62500)⟩⟩, .regular ⟨.polynomial 12,[1, 215, 290, 260, 3],⟨areaIndex (0,3,8),true,(180729/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[206, 261, 285, 26, 18],⟨areaIndex (1,7,8),true,(78203/500000)⟩⟩, .regular ⟨.polynomial 52,[3, 269, 288, 26, 13],⟨areaIndex (0,2,7),true,(7399/62500)⟩⟩,
   .regular ⟨.polynomial 47,[0, 263, 287, 27, 20],⟨areaIndex (2,7,8),true,(156063/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 271, 290, 27, 14],⟨areaIndex (0,2,7),true,(7453/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(7453/62500)⟩, ⟨areaIndex (2,7,8),true,(156063/1000000)⟩, ⟨areaIndex (0,2,7),true,(7399/62500)⟩,
   ⟨areaIndex (1,7,8),true,(78203/500000)⟩, ⟨areaIndex (0,3,8),true,(180729/1000000)⟩, ⟨areaIndex (0,4,7),true,(12341/62500)⟩,
   ⟨areaIndex (0,3,7),true,(90363/500000)⟩, ⟨areaIndex (0,8,9),false,(45011/100000)⟩, ⟨areaIndex (3,7,9),false,(64187/125000)⟩,
   ⟨areaIndex (0,2,8),false,(68477/125000)⟩, ⟨areaIndex (2,4,5),true,(725637/1000000)⟩, ⟨areaIndex (0,4,9),true,(714619/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[289, 26, 288, 265, 22],⟨areaIndex (7,8,9),true,(39303/250000)⟩⟩, .regular ⟨.polynomial 13,[26, 277, 296, 285, 255],⟨areaIndex (0,2,9),true,(24239/200000)⟩⟩,
   .regular ⟨.polynomial 18,[280, 33, 269, 0, 275, 297, 257],⟨areaIndex (2,3,8),true,(65763/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 292, 297, 4, 306, 39, 261],⟨areaIndex (5,7,8),true,(21017/200000)⟩⟩,
   .regular ⟨.polynomial 22,[303, 3, 270, 293, 15, 269, 260],⟨areaIndex (4,7,8),true,(14439/125000)⟩⟩, .regular ⟨.polynomial 40,[215, 294, 8],⟨areaIndex (0,1,8),true,(40403/100000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 37, 18],⟨areaIndex (0,2,9),false,(109187/200000)⟩⟩, .regular ⟨.polynomial 41,[13, 263, 295],⟨areaIndex (3,7,9),false,(513461/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 264, 228],⟨areaIndex (0,8,9),false,(225039/500000)⟩⟩, .regular ⟨.polynomial 42,[298, 297, 8],⟨areaIndex (0,8,9),true,(85803/250000)⟩⟩,
   .regular ⟨.polynomial 43,[291, 13, 275],⟨areaIndex (1,3,7),true,(171203/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 12, 276],⟨areaIndex (2,3,7),true,(380589/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(380589/1000000)⟩, ⟨areaIndex (1,3,7),true,(171203/500000)⟩, ⟨areaIndex (0,8,9),true,(85803/250000)⟩,
   ⟨areaIndex (0,8,9),false,(225039/500000)⟩, ⟨areaIndex (3,7,9),false,(513461/1000000)⟩, ⟨areaIndex (0,2,9),false,(109187/200000)⟩,
   ⟨areaIndex (0,1,8),true,(40403/100000)⟩, ⟨areaIndex (4,7,8),true,(14439/125000)⟩, ⟨areaIndex (5,7,8),true,(21017/200000)⟩,
   ⟨areaIndex (2,3,8),true,(65763/500000)⟩, ⟨areaIndex (0,2,9),true,(24239/200000)⟩, ⟨areaIndex (7,8,9),true,(39303/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[285, 13, 7],⟨areaIndex (2,4,7),true,(14583/40000)⟩⟩, .regular ⟨.polynomial 44,[278, 5, 12],⟨areaIndex (3,8,9),false,(263249/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[279, 234, 13],⟨areaIndex (3,7,9),true,(6353/15625)⟩⟩, .support 45 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 6] ⟨areaIndex (0,1,9),true,(226273/1000000)⟩,
   .support 50 ⟨areaIndex (2,3,9), areaIndex (2,8,9), areaIndex (3,8,9), (1023/1000)⟩ [2, 28] ⟨areaIndex (2,3,9),false,(78439/200000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[26, 18, 306, 17, 311, 27, 34],⟨areaIndex (4,5,7),true,(28721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[274, 3, 306, 24, 274],⟨areaIndex (0,3,7),false,(57519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[275, 4, 307, 25, 278, 295],⟨areaIndex (2,3,7),false,(282639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[11, 19, 308, 309, 24, 315],⟨areaIndex (0,3,7),true,(36149/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[12, 20, 309, 310, 34, 32],⟨areaIndex (0,4,7),true,(19747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[13, 21, 310, 311, 15, 34],⟨areaIndex (2,7,9),false,(19491/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 288, 24, 20, 33, 292, 5],⟨areaIndex (4,5,8),true,(28613/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(28613/125000)⟩, ⟨areaIndex (2,7,9),false,(19491/50000)⟩, ⟨areaIndex (0,4,7),true,(19747/100000)⟩,
   ⟨areaIndex (0,3,7),true,(36149/200000)⟩, ⟨areaIndex (2,3,7),false,(282639/500000)⟩, ⟨areaIndex (0,3,7),false,(57519/200000)⟩,
   ⟨areaIndex (4,5,7),true,(28721/125000)⟩, ⟨areaIndex (2,3,9),false,(78439/200000)⟩, ⟨areaIndex (0,1,9),true,(226273/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6353/15625)⟩, ⟨areaIndex (3,8,9),false,(263249/1000000)⟩, ⟨areaIndex (2,4,7),true,(14583/40000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[276, 6, 296, 11, 246, 293],⟨areaIndex (3,5,7),false,(426577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[277, 7, 297, 12, 277],⟨areaIndex (4,5,7),false,(106073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[18, 25, 246, 291, 5, 321],⟨areaIndex (0,3,8),true,(180747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[19, 26, 247, 292, 326, 5, 38],⟨areaIndex (0,4,8),true,(30167/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,3, true⟩,[20, 27, 248, 293, 8, 304],⟨areaIndex (2,3,8),false,(272971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[21, 28, 249, 294, 12, 6],⟨areaIndex (2,8,9),false,(80109/250000)⟩⟩,
   .regular ⟨.polynomial 31,[319, 25],⟨areaIndex (0,4,9),true,(357681/500000)⟩⟩, .regular ⟨.polynomial 32,[26, 27],⟨areaIndex (2,4,5),true,(727447/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[290, 4, 305],⟨areaIndex (0,2,8),false,(547531/1000000)⟩⟩, .regular ⟨.polynomial 3,[289, 12, 321],⟨areaIndex (3,7,9),false,(256721/500000)⟩⟩,
   .regular ⟨.polynomial 4,[290, 7, 254],⟨areaIndex (0,8,9),false,(22503/50000)⟩⟩, .regular ⟨.polynomial 7,[8, 323, 330, 324, 0],⟨areaIndex (0,3,7),true,(45189/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(45189/250000)⟩, ⟨areaIndex (0,8,9),false,(22503/50000)⟩, ⟨areaIndex (3,7,9),false,(256721/500000)⟩,
   ⟨areaIndex (0,2,8),false,(547531/1000000)⟩, ⟨areaIndex (2,4,5),true,(727447/1000000)⟩, ⟨areaIndex (0,4,9),true,(357681/500000)⟩,
   ⟨areaIndex (2,8,9),false,(80109/250000)⟩, ⟨areaIndex (2,3,8),false,(272971/1000000)⟩, ⟨areaIndex (0,4,8),true,(30167/125000)⟩,
   ⟨areaIndex (0,3,8),true,(180747/1000000)⟩, ⟨areaIndex (4,5,7),false,(106073/250000)⟩, ⟨areaIndex (3,5,7),false,(426577/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 51,[8, 324, 5, 325, 1],⟨areaIndex (0,4,7),true,(197691/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 257, 332, 302, 3],⟨areaIndex (0,3,8),true,(180757/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[248, 303, 327, 27, 19],⟨areaIndex (1,7,8),true,(6429/40000)⟩⟩, .regular ⟨.polynomial 52,[3, 311, 330, 27, 14],⟨areaIndex (0,2,7),true,(122381/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 305, 329, 28, 21],⟨areaIndex (2,7,8),true,(81323/500000)⟩⟩, .regular ⟨.polynomial 53,[4, 313, 332, 28, 15],⟨areaIndex (0,2,7),true,(61621/500000)⟩⟩,
   .regular ⟨.polynomial 48,[331, 27, 330, 307, 23],⟨areaIndex (7,8,9),true,(161553/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 319, 338, 327, 297],⟨areaIndex (0,2,9),true,(121567/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[322, 34, 311, 0, 317, 339, 299],⟨areaIndex (2,3,8),true,(26447/200000)⟩⟩, .regular ⟨.polynomial 39,[13, 334, 339, 4, 348, 40, 303],⟨areaIndex (5,7,8),true,(106049/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[345, 3, 312, 335, 15, 311, 302],⟨areaIndex (4,7,8),true,(23231/200000)⟩⟩, .regular ⟨.polynomial 40,[257, 336, 8],⟨areaIndex (0,1,8),true,(408349/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(408349/1000000)⟩, ⟨areaIndex (4,7,8),true,(23231/200000)⟩, ⟨areaIndex (5,7,8),true,(106049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(26447/200000)⟩, ⟨areaIndex (0,2,9),true,(121567/1000000)⟩, ⟨areaIndex (7,8,9),true,(161553/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(61621/500000)⟩, ⟨areaIndex (2,7,8),true,(81323/500000)⟩, ⟨areaIndex (0,2,7),true,(122381/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(6429/40000)⟩, ⟨areaIndex (0,3,8),true,(180757/1000000)⟩, ⟨areaIndex (0,4,7),true,(197691/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[15, 38, 18],⟨areaIndex (0,2,9),false,(104951/200000)⟩⟩, .regular ⟨.polynomial 41,[13, 305, 337],⟨areaIndex (3,7,9),false,(513431/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 306, 270],⟨areaIndex (0,8,9),false,(9001/20000)⟩⟩, .regular ⟨.polynomial 42,[340, 339, 8],⟨areaIndex (0,8,9),true,(347553/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[333, 13, 317],⟨areaIndex (1,3,7),true,(13869/40000)⟩⟩, .regular ⟨.polynomial 26,[8, 12, 318],⟨areaIndex (2,3,7),true,(387881/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[327, 13, 7],⟨areaIndex (2,4,7),true,(371801/1000000)⟩⟩, .regular ⟨.polynomial 44,[320, 5, 12],⟨areaIndex (3,8,9),false,(129439/500000)⟩⟩,
   .regular ⟨.polynomial 44,[321, 276, 13],⟨areaIndex (3,7,9),true,(410933/1000000)⟩⟩, .support 45 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 6] ⟨areaIndex (0,1,9),true,(228703/1000000)⟩,
   .support 50 ⟨areaIndex (2,3,9), areaIndex (2,8,9), areaIndex (3,8,9), (1023/1000)⟩ [2, 28] ⟨areaIndex (2,3,9),false,(376951/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[26, 18, 348, 17, 353, 27, 35],⟨areaIndex (4,5,7),true,(231353/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(231353/1000000)⟩, ⟨areaIndex (2,3,9),false,(376951/1000000)⟩, ⟨areaIndex (0,1,9),true,(228703/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(410933/1000000)⟩, ⟨areaIndex (3,8,9),false,(129439/500000)⟩, ⟨areaIndex (2,4,7),true,(371801/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(387881/1000000)⟩, ⟨areaIndex (1,3,7),true,(13869/40000)⟩, ⟨areaIndex (0,8,9),true,(347553/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(9001/20000)⟩, ⟨areaIndex (3,7,9),false,(513431/1000000)⟩, ⟨areaIndex (0,2,9),false,(104951/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[316, 3, 348, 24, 316],⟨areaIndex (0,3,7),false,(141627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[10, 18, 349, 350, 23, 356],⟨areaIndex (0,3,7),true,(180763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[11, 19, 350, 351, 34, 31],⟨areaIndex (0,4,7),true,(39539/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,3, true⟩,[12, 20, 351, 352, 322, 34, 339],⟨areaIndex (2,3,7),false,(564857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[13, 21, 352, 353, 15, 34],⟨areaIndex (2,7,9),false,(374097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 330, 24, 20, 33, 334, 5],⟨areaIndex (4,5,8),true,(114923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[318, 6, 338, 11, 288, 335],⟨areaIndex (3,5,7),false,(83829/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[319, 7, 339, 12, 319],⟨areaIndex (4,5,7),false,(208533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[18, 25, 288, 333, 6, 363],⟨areaIndex (0,3,8),true,(180763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[19, 26, 289, 334, 368, 6, 38],⟨areaIndex (0,4,8),true,(241547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,3, true⟩,[20, 27, 290, 335, 6, 346],⟨areaIndex (2,3,8),false,(267963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[21, 28, 291, 336, 12, 6],⟨areaIndex (2,8,9),false,(307803/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(307803/1000000)⟩, ⟨areaIndex (2,3,8),false,(267963/1000000)⟩, ⟨areaIndex (0,4,8),true,(241547/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(180763/1000000)⟩, ⟨areaIndex (4,5,7),false,(208533/500000)⟩, ⟨areaIndex (3,5,7),false,(83829/200000)⟩,
   ⟨areaIndex (4,5,8),true,(114923/500000)⟩, ⟨areaIndex (2,7,9),false,(374097/1000000)⟩, ⟨areaIndex (2,3,7),false,(564857/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(39539/200000)⟩, ⟨areaIndex (0,3,7),true,(180763/1000000)⟩, ⟨areaIndex (0,3,7),false,(141627/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[361, 25],⟨areaIndex (0,4,9),true,(143201/200000)⟩⟩, .regular ⟨.polynomial 32,[26, 27],⟨areaIndex (2,4,5),true,(364527/500000)⟩⟩,
   .regular ⟨.polynomial 34,[332, 4, 347],⟨areaIndex (0,2,8),false,(13683/25000)⟩⟩, .regular ⟨.polynomial 3,[331, 13, 363],⟨areaIndex (3,7,9),false,(32089/62500)⟩⟩,
   .regular ⟨.polynomial 4,[332, 7, 296],⟨areaIndex (0,8,9),false,(112511/250000)⟩⟩, .regular ⟨.polynomial 7,[8, 365, 372, 366, 0],⟨areaIndex (0,3,7),true,(90383/500000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 366, 5, 367, 1],⟨areaIndex (0,4,7),true,(98937/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 299, 374, 344, 3],⟨areaIndex (0,3,8),true,(180767/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[290, 345, 369, 27, 19],⟨areaIndex (1,7,8),true,(82303/500000)⟩⟩, .regular ⟨.polynomial 52,[3, 353, 372, 27, 14],⟨areaIndex (0,2,7),true,(126171/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 347, 371, 28, 21],⟨areaIndex (2,7,8),true,(168777/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 355, 374, 28, 15],⟨areaIndex (0,2,7),true,(127029/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(127029/1000000)⟩, ⟨areaIndex (2,7,8),true,(168777/1000000)⟩, ⟨areaIndex (0,2,7),true,(126171/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(82303/500000)⟩, ⟨areaIndex (0,3,8),true,(180767/1000000)⟩, ⟨areaIndex (0,4,7),true,(98937/500000)⟩,
   ⟨areaIndex (0,3,7),true,(90383/500000)⟩, ⟨areaIndex (0,8,9),false,(112511/250000)⟩, ⟨areaIndex (3,7,9),false,(32089/62500)⟩,
   ⟨areaIndex (0,2,8),false,(13683/25000)⟩, ⟨areaIndex (2,4,5),true,(364527/500000)⟩, ⟨areaIndex (0,4,9),true,(143201/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 48,[373, 27, 372, 349, 23],⟨areaIndex (7,8,9),true,(82727/500000)⟩⟩, .regular ⟨.polynomial 13,[27, 361, 380, 369, 339],⟨areaIndex (0,2,9),true,(3809/31250)⟩⟩,
   .regular ⟨.polynomial 18,[364, 34, 353, 0, 359, 381, 341],⟨areaIndex (2,3,8),true,(33213/250000)⟩⟩, .regular ⟨.polynomial 39,[13, 376, 381, 4, 390, 40, 345],⟨areaIndex (5,7,8),true,(106933/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[387, 3, 354, 377, 15, 353, 344],⟨areaIndex (4,7,8),true,(11673/100000)⟩⟩, .regular ⟨.polynomial 40,[299, 378, 8],⟨areaIndex (0,1,8),true,(41223/100000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 379, 7],⟨areaIndex (0,2,8),true,(194403/500000)⟩⟩, .regular ⟨.polynomial 49,[16, 39, 19],⟨areaIndex (0,2,9),false,(50757/100000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 348, 380],⟨areaIndex (3,7,9),false,(513421/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 349, 313],⟨areaIndex (0,8,9),false,(11251/25000)⟩⟩,
   .regular ⟨.polynomial 42,[383, 382, 9],⟨areaIndex (0,8,9),true,(175727/500000)⟩⟩, .regular ⟨.polynomial 43,[376, 14, 360],⟨areaIndex (1,3,7),true,(175303/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(175303/500000)⟩, ⟨areaIndex (0,8,9),true,(175727/500000)⟩, ⟨areaIndex (0,8,9),false,(11251/25000)⟩,
   ⟨areaIndex (3,7,9),false,(513421/1000000)⟩, ⟨areaIndex (0,2,9),false,(50757/100000)⟩, ⟨areaIndex (0,2,8),true,(194403/500000)⟩,
   ⟨areaIndex (0,1,8),true,(41223/100000)⟩, ⟨areaIndex (4,7,8),true,(11673/100000)⟩, ⟨areaIndex (5,7,8),true,(106933/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(33213/250000)⟩, ⟨areaIndex (0,2,9),true,(3809/31250)⟩, ⟨areaIndex (7,8,9),true,(82727/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[9, 13, 361],⟨areaIndex (2,3,7),true,(394629/1000000)⟩⟩, .regular ⟨.polynomial 27,[370, 14, 8],⟨areaIndex (2,4,7),true,(378507/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[363, 318, 13],⟨areaIndex (3,7,9),true,(207417/500000)⟩⟩, .support 45 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 5] ⟨areaIndex (0,1,9),true,(230881/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[25, 17, 389, 16, 394, 26, 34],⟨areaIndex (4,5,7),true,(116419/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[357, 2, 389, 23, 357],⟨areaIndex (0,3,7),false,(279353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[8, 17, 390, 391, 22, 397],⟨areaIndex (0,3,7),true,(180769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[9, 18, 391, 392, 33, 30],⟨areaIndex (0,4,7),true,(49469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,3, true⟩,[10, 19, 392, 393, 363, 33, 380],⟨areaIndex (2,3,7),false,(281907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 370, 22, 18, 31, 374, 4],⟨areaIndex (4,5,8),true,(46173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[358, 5, 378, 8, 328, 375],⟨areaIndex (3,5,7),false,(51531/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[359, 6, 379, 9, 359],⟨areaIndex (4,5,7),false,(10259/25000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(10259/25000)⟩, ⟨areaIndex (3,5,7),false,(51531/125000)⟩, ⟨areaIndex (4,5,8),true,(46173/200000)⟩,
   ⟨areaIndex (2,3,7),false,(281907/500000)⟩, ⟨areaIndex (0,4,7),true,(49469/250000)⟩, ⟨areaIndex (0,3,7),true,(180769/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(279353/1000000)⟩, ⟨areaIndex (4,5,7),true,(116419/500000)⟩, ⟨areaIndex (0,1,9),true,(230881/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(207417/500000)⟩, ⟨areaIndex (2,4,7),true,(378507/1000000)⟩, ⟨areaIndex (2,3,7),true,(394629/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[15, 23, 328, 373, 5, 403],⟨areaIndex (0,3,8),true,(180769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[16, 24, 329, 374, 408, 5, 36],⟨areaIndex (0,4,8),true,(120861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,3, true⟩,[17, 25, 330, 375, 5, 386],⟨areaIndex (2,3,8),false,(263147/1000000)⟩⟩, .regular ⟨.polynomial 31,[400, 22],⟨areaIndex (0,4,9),true,(35829/50000)⟩⟩,
   .regular ⟨.polynomial 54,[377, 24],⟨areaIndex (1,3,5),true,(706783/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 25],⟨areaIndex (2,4,5),true,(730513/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[30, 11, 17],⟨areaIndex (0,2,3),true,(702427/1000000)⟩⟩, .regular ⟨.polynomial 34,[24, 5, 388],⟨areaIndex (0,2,4),true,(90441/125000)⟩⟩,
   .regular ⟨.polynomial 34,[374, 6, 389],⟨areaIndex (0,2,8),false,(109429/200000)⟩⟩, .regular ⟨.polynomial 3,[373, 14, 405],⟨areaIndex (3,7,9),false,(256709/500000)⟩⟩,
   .regular ⟨.polynomial 4,[374, 9, 338],⟨areaIndex (0,8,9),false,(225019/500000)⟩⟩, .regular ⟨.polynomial 7,[10, 407, 414, 408, 0],⟨areaIndex (0,3,7),true,(18077/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(18077/100000)⟩, ⟨areaIndex (0,8,9),false,(225019/500000)⟩, ⟨areaIndex (3,7,9),false,(256709/500000)⟩,
   ⟨areaIndex (0,2,8),false,(109429/200000)⟩, ⟨areaIndex (0,2,4),true,(90441/125000)⟩, ⟨areaIndex (0,2,3),true,(702427/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(730513/1000000)⟩, ⟨areaIndex (1,3,5),true,(706783/1000000)⟩, ⟨areaIndex (0,4,9),true,(35829/50000)⟩,
   ⟨areaIndex (2,3,8),false,(263147/1000000)⟩, ⟨areaIndex (0,4,8),true,(120861/500000)⟩, ⟨areaIndex (0,3,8),true,(180769/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[10, 408, 8, 409, 1],⟨areaIndex (0,4,7),true,(12377/62500)⟩⟩, .regular ⟨.polynomial 55,[429, 397, 6, 405, 29],⟨areaIndex (1,2,3),true,(72871/500000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 342, 417, 387, 4],⟨areaIndex (0,3,8),true,(18077/100000)⟩⟩, .regular ⟨.polynomial 46,[333, 388, 412, 27, 21],⟨areaIndex (1,7,8),true,(168197/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 396, 415, 27, 17],⟨areaIndex (0,2,7),true,(25961/200000)⟩⟩, .regular ⟨.polynomial 47,[0, 390, 414, 28, 23],⟨areaIndex (2,7,8),true,(17459/100000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 398, 417, 28, 18],⟨areaIndex (0,2,7),true,(130661/1000000)⟩⟩, .regular ⟨.polynomial 48,[416, 28, 415, 392, 25],⟨areaIndex (7,8,9),true,(21133/125000)⟩⟩,
   .regular ⟨.polynomial 13,[28, 404, 423, 412, 382],⟨areaIndex (0,2,9),true,(1909/15625)⟩⟩, .regular ⟨.polynomial 18,[407, 34, 396, 0, 402, 424, 384],⟨areaIndex (2,3,8),true,(66703/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 419, 424, 4, 433, 41, 388],⟨areaIndex (5,7,8),true,(1347/12500)⟩⟩, .regular ⟨.polynomial 56,[341, 10, 411],⟨areaIndex (0,1,4),true,(55707/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(55707/125000)⟩, ⟨areaIndex (5,7,8),true,(1347/12500)⟩, ⟨areaIndex (2,3,8),true,(66703/500000)⟩,
   ⟨areaIndex (0,2,9),true,(1909/15625)⟩, ⟨areaIndex (7,8,9),true,(21133/125000)⟩, ⟨areaIndex (0,2,7),true,(130661/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(17459/100000)⟩, ⟨areaIndex (0,2,7),true,(25961/200000)⟩, ⟨areaIndex (1,7,8),true,(168197/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(18077/100000)⟩, ⟨areaIndex (1,2,3),true,(72871/500000)⟩, ⟨areaIndex (0,4,7),true,(12377/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 40,[342, 421, 8],⟨areaIndex (0,1,8),true,(415821/1000000)⟩⟩, .regular ⟨.polynomial 57,[6, 13, 36],⟨areaIndex (0,2,3),true,(35303/50000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 423, 8],⟨areaIndex (0,2,8),true,(398251/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 391, 423],⟨areaIndex (3,7,9),false,(513417/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 392, 356],⟨areaIndex (0,8,9),false,(450037/1000000)⟩⟩, .regular ⟨.polynomial 42,[426, 425, 9],⟨areaIndex (0,8,9),true,(44383/125000)⟩⟩,
   .regular ⟨.polynomial 43,[419, 14, 403],⟨areaIndex (1,3,7),true,(354197/1000000)⟩⟩, .regular ⟨.polynomial 58,[411, 13, 8],⟨areaIndex (2,5,8),true,(7507/20000)⟩⟩,
   .regular ⟨.polynomial 44,[405, 360, 12],⟨areaIndex (3,7,9),true,(104611/250000)⟩⟩, .regular ⟨.polynomial 59,[27],⟨areaIndex (2,3,4),false,(269487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[402, 423, 19, 9, 13, 426, 418],⟨areaIndex (2,8,9),true,(96081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[26, 17, 432, 16, 437, 29, 37],⟨areaIndex (4,5,7),true,(234283/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(234283/1000000)⟩, ⟨areaIndex (2,8,9),true,(96081/1000000)⟩, ⟨areaIndex (2,3,4),false,(269487/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(104611/250000)⟩, ⟨areaIndex (2,5,8),true,(7507/20000)⟩, ⟨areaIndex (1,3,7),true,(354197/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(44383/125000)⟩, ⟨areaIndex (0,8,9),false,(450037/1000000)⟩, ⟨areaIndex (3,7,9),false,(513417/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(398251/1000000)⟩, ⟨areaIndex (0,2,3),true,(35303/50000)⟩, ⟨areaIndex (0,1,8),true,(415821/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[400, 3, 432, 24, 452, 22, 428],⟨areaIndex (1,2,7),true,(99231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[401, 365, 7, 22, 453, 23, 429],⟨areaIndex (1,2,8),true,(116789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,3, true⟩,[9, 18, 434, 435, 405, 35, 422],⟨areaIndex (2,3,7),false,(562817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 412, 21, 17, 33, 416, 3],⟨areaIndex (4,5,8),true,(231831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[400, 0, 8, 421, 400],⟨areaIndex (4,5,8),false,(413517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,3, true⟩,[13, 21, 369, 414, 2, 425],⟨areaIndex (2,3,8),false,(64673/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(64673/250000)⟩, ⟨areaIndex (4,5,8),false,(413517/1000000)⟩, ⟨areaIndex (4,5,8),true,(231831/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(562817/1000000)⟩, ⟨areaIndex (1,2,8),true,(116789/1000000)⟩, ⟨areaIndex (1,2,7),true,(99231/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,4),true,(55707/125000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (0,1,8),true,(415821/1000000)⟩, ⟨areaIndex (0,2,3),true,(35303/50000)⟩,
   ⟨areaIndex (0,2,4),true,(90441/125000)⟩, ⟨areaIndex (0,2,7),true,(130661/1000000)⟩, ⟨areaIndex (0,2,8),true,(398251/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(18077/100000)⟩, ⟨areaIndex (0,3,8),true,(18077/100000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(44383/125000)⟩, ⟨areaIndex (1,2,7),true,(99231/1000000)⟩, ⟨areaIndex (1,2,8),true,(116789/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(706783/1000000)⟩, ⟨areaIndex (1,3,7),true,(354197/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(269487/1000000)⟩, ⟨areaIndex (2,3,8),false,(64673/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(7507/20000)⟩,
   ⟨areaIndex (2,8,9),true,(96081/1000000)⟩, ⟨areaIndex (3,7,9),true,(104611/250000)⟩, ⟨areaIndex (3,8,9),true,(7819/50000)⟩,
   ⟨areaIndex (4,5,7),true,(234283/1000000)⟩, ⟨areaIndex (4,5,8),true,(231831/1000000)⟩, ⟨areaIndex (4,5,8),false,(413517/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(21133/125000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RpppmpStage0
