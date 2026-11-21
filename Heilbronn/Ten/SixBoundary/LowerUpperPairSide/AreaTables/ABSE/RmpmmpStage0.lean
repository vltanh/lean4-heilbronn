module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmpStage0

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
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,4),false,(16716544867/20000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(88717/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20127814089/200000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,5) true false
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (16716544867/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (88717/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20127814089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 2 0 3 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 7 0 2 3 4

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 0 1 2 3

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,2,3,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,1,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,3) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 8 1 2 5 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 8 0 2 3 4

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 1 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 1 4 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 7 1 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 8 9 0 1 2 3

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,1,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,1,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,3,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,3,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,4,5,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,3,5) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,4,5) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 3 0 7 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 8 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,7,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 0 3 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 0 1 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,4,7)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (3,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 42, 23],⟨areaIndex (0,2,8),false,(713361/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 43, 13],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 38, 48, 44, 1],⟨areaIndex (0,3,7),true,(513/5000)⟩⟩, .regular ⟨.polynomial 3,[51, 38, 48, 0, 7],⟨areaIndex (0,2,7),true,(2941/31250)⟩⟩,
   .regular ⟨.polynomial 4,[46, 39, 45, 40, 2],⟨areaIndex (0,3,7),true,(7609/62500)⟩⟩, .regular ⟨.polynomial 5,[58, 27, 53, 36, 8],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 29, 54, 35, 9],⟨areaIndex (0,3,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 30, 36, 31, 10],⟨areaIndex (3,5,8),true,(76221/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 39, 20, 61, 42, 41, 12],⟨areaIndex (1,2,8),true,(31319/250000)⟩⟩, .regular ⟨.polynomial 9,[57, 36, 34, 59, 53, 41, 14],⟨areaIndex (1,3,7),true,(113223/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 25, 43, 49, 58, 37, 18],⟨areaIndex (2,4,7),true,(22519/200000)⟩⟩, .regular ⟨.polynomial 11,[17, 4, 34],⟨areaIndex (0,2,8),false,(337987/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(337987/500000)⟩, ⟨areaIndex (2,4,7),true,(22519/200000)⟩, ⟨areaIndex (1,3,7),true,(113223/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(31319/250000)⟩, ⟨areaIndex (3,5,8),true,(76221/500000)⟩, ⟨areaIndex (0,3,8),true,(130387/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(7609/62500)⟩, ⟨areaIndex (0,2,7),true,(2941/31250)⟩,
   ⟨areaIndex (0,3,7),true,(513/5000)⟩, ⟨areaIndex (0,8,9),false,(601187/1000000)⟩, ⟨areaIndex (0,2,8),false,(713361/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[8, 48, 30],⟨areaIndex (0,2,8),true,(17507/62500)⟩⟩, .regular ⟨.polynomial 13,[8, 17, 48],⟨areaIndex (3,7,9),false,(572443/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 18, 26],⟨areaIndex (0,8,9),false,(2819/5000)⟩⟩, .regular ⟨.polynomial 15,[6, 44, 38],⟨areaIndex (1,2,3),true,(77819/250000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 36, 27],⟨areaIndex (2,4,5),true,(59719/200000)⟩⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [66, 2] ⟨areaIndex (0,1,9),true,(31309/250000)⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (1,2,5),true,(77819/250000)⟩⟩, .regular ⟨.polynomial 19,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[45],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(140281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[29, 49, 61, 72, 70, 6, 47],⟨areaIndex (2,3,7),true,(328767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[30, 50, 62, 73, 10, 14, 44],⟨areaIndex (2,7,8),true,(11741/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(11741/100000)⟩, ⟨areaIndex (2,3,7),true,(328767/1000000)⟩, ⟨areaIndex (2,3,4),false,(140281/200000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(77819/250000)⟩,
   ⟨areaIndex (0,1,9),true,(31309/250000)⟩, ⟨areaIndex (2,4,5),true,(59719/200000)⟩, ⟨areaIndex (1,2,3),true,(77819/250000)⟩,
   ⟨areaIndex (0,8,9),false,(2819/5000)⟩, ⟨areaIndex (3,7,9),false,(572443/1000000)⟩, ⟨areaIndex (0,2,8),true,(17507/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[30, 47, 17, 11, 64, 7, 40],⟨areaIndex (4,5,8),true,(61403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 1, 61, 21, 69, 50, 39],⟨areaIndex (3,4,7),true,(29979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[14, 2, 62, 22, 69, 50, 18],⟨areaIndex (3,5,7),true,(4599/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 3, 63, 23, 67, 10, 2],⟨areaIndex (4,5,7),true,(25087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[32, 41, 63, 23, 81, 12, 59],⟨areaIndex (1,2,7),true,(118787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[33, 41, 63, 22, 82, 13, 60],⟨areaIndex (1,2,8),true,(85181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[15, 39, 65, 66, 23, 71],⟨areaIndex (0,3,7),true,(8499/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,2, true⟩,[34, 54, 60, 1, 84, 37],⟨areaIndex (0,2,8),false,(32293/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[35, 55, 61, 2, 14, 26, 36],⟨areaIndex (0,8,9),false,(545297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[36, 56, 62, 3, 14, 13],⟨areaIndex (2,5,8),false,(622201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[37, 57, 63, 4, 62, 17, 50],⟨areaIndex (4,5,8),true,(5819/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,7, false⟩,[38, 58, 64, 5, 62, 24, 9],⟨areaIndex (4,7,8),true,(102233/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(102233/1000000)⟩, ⟨areaIndex (4,5,8),true,(5819/40000)⟩, ⟨areaIndex (2,5,8),false,(622201/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(545297/1000000)⟩, ⟨areaIndex (0,2,8),false,(32293/50000)⟩, ⟨areaIndex (0,3,7),true,(8499/62500)⟩,
   ⟨areaIndex (1,2,8),true,(85181/500000)⟩, ⟨areaIndex (1,2,7),true,(118787/1000000)⟩, ⟨areaIndex (4,5,7),true,(25087/200000)⟩,
   ⟨areaIndex (3,5,7),true,(4599/25000)⟩, ⟨areaIndex (3,4,7),true,(29979/250000)⟩, ⟨areaIndex (4,5,8),true,(61403/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[36, 8, 62, 63, 6, 57, 55],⟨areaIndex (2,7,8),true,(123619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[37, 9, 63, 64, 66, 51, 29],⟨areaIndex (3,7,8),true,(24817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[16, 52, 59, 61, 9, 28, 65],⟨areaIndex (1,7,8),true,(991/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[19, 12, 59, 16, 87, 86],⟨areaIndex (0,2,7),true,(10487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 50, 3, 60, 93, 91, 89],⟨areaIndex (0,1,7),true,(120801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 51, 4, 61, 66, 57, 55],⟨areaIndex (3,4,7),true,(120801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[28, 51, 54, 4, 11, 83],⟨areaIndex (0,3,8),true,(142439/1000000)⟩⟩, .regular ⟨.polynomial 21,[79, 5],⟨areaIndex (0,2,3),true,(349559/500000)⟩⟩,
   .regular ⟨.polynomial 22,[80, 6],⟨areaIndex (0,3,9),true,(349559/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 55],⟨areaIndex (2,3,5),true,(349559/500000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 15, 36],⟨areaIndex (0,1,3),true,(46251/125000)⟩⟩, .regular ⟨.polynomial 25,[6, 83, 8],⟨areaIndex (0,1,8),true,(312901/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(312901/1000000)⟩, ⟨areaIndex (0,1,3),true,(46251/125000)⟩, ⟨areaIndex (2,3,5),true,(349559/500000)⟩,
   ⟨areaIndex (0,3,9),true,(349559/500000)⟩, ⟨areaIndex (0,2,3),true,(349559/500000)⟩, ⟨areaIndex (0,3,8),true,(142439/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120801/1000000)⟩, ⟨areaIndex (0,1,7),true,(120801/1000000)⟩, ⟨areaIndex (0,2,7),true,(10487/100000)⟩,
   ⟨areaIndex (1,7,8),true,(991/10000)⟩, ⟨areaIndex (3,7,8),true,(24817/250000)⟩, ⟨areaIndex (2,7,8),true,(123619/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[8, 87, 37],⟨areaIndex (0,2,4),true,(62093/200000)⟩⟩, .regular ⟨.polynomial 27,[53, 18, 84],⟨areaIndex (3,7,9),false,(558203/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 79, 73],⟨areaIndex (1,2,3),true,(178181/500000)⟩⟩, .regular ⟨.polynomial 29,[71, 14, 61],⟨areaIndex (2,5,8),true,(309619/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 87, 7, 88, 19],⟨areaIndex (0,3,7),true,(71763/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 73, 100, 30, 33],⟨areaIndex (0,2,7),true,(21079/200000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 74, 35, 31, 34],⟨areaIndex (1,2,7),true,(14937/100000)⟩⟩, .regular ⟨.polynomial 32,[2, 67, 10, 17, 5],⟨areaIndex (0,3,8),true,(148239/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 72, 86, 81, 36],⟨areaIndex (1,3,4),true,(172989/1000000)⟩⟩, .regular ⟨.polynomial 7,[87, 80, 86, 11, 60],⟨areaIndex (3,5,8),true,(19141/125000)⟩⟩,
   .regular ⟨.polynomial 34,[109, 12, 101, 39, 60],⟨areaIndex (0,2,5),true,(94899/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 75, 99, 13, 38],⟨areaIndex (0,3,5),true,(51209/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(51209/500000)⟩, ⟨areaIndex (0,2,5),true,(94899/1000000)⟩, ⟨areaIndex (3,5,8),true,(19141/125000)⟩,
   ⟨areaIndex (1,3,4),true,(172989/1000000)⟩, ⟨areaIndex (0,3,8),true,(148239/1000000)⟩, ⟨areaIndex (1,2,7),true,(14937/100000)⟩,
   ⟨areaIndex (0,2,7),true,(21079/200000)⟩, ⟨areaIndex (0,3,7),true,(71763/500000)⟩, ⟨areaIndex (2,5,8),true,(309619/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(178181/500000)⟩, ⟨areaIndex (3,7,9),false,(558203/1000000)⟩, ⟨areaIndex (0,2,4),true,(62093/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[42, 82, 15, 91, 61],⟨areaIndex (0,2,9),true,(3403/31250)⟩⟩, .regular ⟨.polynomial 37,[42, 97, 81, 13, 6, 98, 29],⟨areaIndex (1,5,7),true,(55693/500000)⟩⟩,
   .regular ⟨.polynomial 38,[87, 14, 106, 32, 13, 91, 68],⟨areaIndex (1,4,8),true,(37059/250000)⟩⟩, .regular ⟨.polynomial 39,[6, 83, 21, 44, 90, 17, 42],⟨areaIndex (1,3,7),true,(41161/250000)⟩⟩,
   .regular ⟨.polynomial 40,[91, 12, 28, 45, 1, 84, 43],⟨areaIndex (1,7,8),true,(51597/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 37, 19, 92, 46, 23, 67],⟨areaIndex (2,4,7),true,(74391/500000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 102, 6, 29, 7, 28, 72],⟨areaIndex (5,7,8),true,(19369/200000)⟩⟩, .regular ⟨.polynomial 43,[120, 79, 16, 101, 20, 84, 73],⟨areaIndex (1,8,9),true,(39607/250000)⟩⟩,
   .regular ⟨.polynomial 44,[27, 15, 4],⟨areaIndex (0,1,3),true,(428971/1000000)⟩⟩, .regular ⟨.polynomial 45,[28, 105, 4],⟨areaIndex (0,1,8),true,(63399/200000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 106, 33],⟨areaIndex (0,2,8),true,(161007/500000)⟩⟩, .regular ⟨.polynomial 46,[7, 9, 44],⟨areaIndex (1,3,5),true,(45999/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(45999/100000)⟩, ⟨areaIndex (0,2,8),true,(161007/500000)⟩, ⟨areaIndex (0,1,8),true,(63399/200000)⟩,
   ⟨areaIndex (0,1,3),true,(428971/1000000)⟩, ⟨areaIndex (1,8,9),true,(39607/250000)⟩, ⟨areaIndex (5,7,8),true,(19369/200000)⟩,
   ⟨areaIndex (2,4,7),true,(74391/500000)⟩, ⟨areaIndex (1,7,8),true,(51597/500000)⟩, ⟨areaIndex (1,3,7),true,(41161/250000)⟩,
   ⟨areaIndex (1,4,8),true,(37059/250000)⟩, ⟨areaIndex (1,5,7),true,(55693/500000)⟩, ⟨areaIndex (0,2,9),true,(3403/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[101, 4, 84],⟨areaIndex (1,3,9),true,(86107/250000)⟩⟩, .regular ⟨.polynomial 48,[100, 11, 45],⟨areaIndex (1,4,5),true,(329821/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 94, 46],⟨areaIndex (2,4,5),true,(367217/1000000)⟩⟩, .regular ⟨.polynomial 49,[95, 38, 8],⟨areaIndex (2,5,8),true,(39183/125000)⟩⟩,
   .support 17 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [6, 43] ⟨areaIndex (0,1,9),true,(18503/125000)⟩, .regular ⟨.polynomial 18,[26],⟨areaIndex (1,2,5),true,(178181/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(632783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[86, 106, 118, 38, 8, 49, 100],⟨areaIndex (2,7,8),true,(127089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[48, 0, 116, 26, 124, 105, 94],⟨areaIndex (3,4,7),true,(60643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[49, 1, 117, 27, 21, 35, 23],⟨areaIndex (3,5,7),true,(98307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[50, 2, 118, 28, 122, 7, 47],⟨areaIndex (4,5,7),true,(17631/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[87, 95, 117, 27, 136, 32, 114],⟨areaIndex (1,2,8),true,(93171/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(93171/500000)⟩, ⟨areaIndex (4,5,7),true,(17631/125000)⟩, ⟨areaIndex (3,5,7),true,(98307/500000)⟩,
   ⟨areaIndex (3,4,7),true,(60643/500000)⟩, ⟨areaIndex (2,7,8),true,(127089/1000000)⟩, ⟨areaIndex (2,3,4),false,(632783/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(178181/500000)⟩, ⟨areaIndex (0,1,9),true,(18503/125000)⟩, ⟨areaIndex (2,5,8),true,(39183/125000)⟩,
   ⟨areaIndex (2,4,5),true,(367217/1000000)⟩, ⟨areaIndex (1,4,5),true,(329821/1000000)⟩, ⟨areaIndex (1,3,9),true,(86107/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[51, 93, 119, 120, 28, 39],⟨areaIndex (0,3,7),true,(36129/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[88, 108, 114, 1, 8, 24, 89],⟨areaIndex (0,8,9),false,(67723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[89, 109, 115, 2, 8, 66],⟨areaIndex (2,5,8),false,(616159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[90, 110, 116, 3, 15, 41],⟨areaIndex (3,5,8),true,(155327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[91, 111, 117, 4, 14, 13, 104],⟨areaIndex (4,5,8),true,(80741/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,7, false⟩,[92, 112, 118, 5, 116, 23, 8],⟨areaIndex (4,7,8),true,(10807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[90, 7, 28, 117, 39, 115, 44],⟨areaIndex (2,3,7),true,(167839/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[91, 8, 29, 118, 7, 112, 15],⟨areaIndex (2,7,8),true,(131179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[92, 9, 30, 119, 121, 106, 4],⟨areaIndex (3,7,8),true,(24893/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[14, 107, 114, 116, 15, 21, 19],⟨areaIndex (1,5,8),true,(88213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[74, 12, 114, 3, 147, 25, 145],⟨areaIndex (0,1,7),true,(127449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[75, 13, 115, 4, 17, 23],⟨areaIndex (1,5,7),true,(24883/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(24883/200000)⟩, ⟨areaIndex (0,1,7),true,(127449/1000000)⟩, ⟨areaIndex (1,5,8),true,(88213/250000)⟩,
   ⟨areaIndex (3,7,8),true,(24893/250000)⟩, ⟨areaIndex (2,7,8),true,(131179/1000000)⟩, ⟨areaIndex (2,3,7),true,(167839/500000)⟩,
   ⟨areaIndex (4,7,8),true,(10807/100000)⟩, ⟨areaIndex (4,5,8),true,(80741/500000)⟩, ⟨areaIndex (3,5,8),true,(155327/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(616159/1000000)⟩, ⟨areaIndex (0,8,9),false,(67723/125000)⟩, ⟨areaIndex (0,3,7),true,(36129/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 29, 4, 116, 121, 112, 110],⟨areaIndex (3,4,7),true,(61117/500000)⟩⟩, .regular ⟨.polynomial 21,[133, 4],⟨areaIndex (0,2,3),true,(349711/500000)⟩⟩,
   .regular ⟨.polynomial 22,[134, 5],⟨areaIndex (0,3,9),true,(349711/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 32],⟨areaIndex (2,3,5),true,(703267/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 15, 36],⟨areaIndex (0,1,3),true,(436609/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 130, 124],⟨areaIndex (1,2,3),true,(186171/500000)⟩⟩,
   .regular ⟨.polynomial 50,[38, 6, 20],⟨areaIndex (1,3,5),true,(485673/1000000)⟩⟩, .regular ⟨.polynomial 51,[37, 123, 20],⟨areaIndex (2,4,5),true,(38283/100000)⟩⟩,
   .regular ⟨.polynomial 29,[124, 12, 37],⟨areaIndex (2,5,8),true,(5016/15625)⟩⟩, .regular ⟨.polynomial 30,[7, 125, 46, 14, 85],⟨areaIndex (0,2,7),true,(106837/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 129, 8, 135, 109],⟨areaIndex (0,3,8),true,(76117/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 123, 4, 132, 87],⟨areaIndex (1,3,4),true,(7503/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(7503/40000)⟩, ⟨areaIndex (0,3,8),true,(76117/500000)⟩, ⟨areaIndex (0,2,7),true,(106837/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(5016/15625)⟩, ⟨areaIndex (2,4,5),true,(38283/100000)⟩, ⟨areaIndex (1,3,5),true,(485673/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(186171/500000)⟩, ⟨areaIndex (0,1,3),true,(436609/1000000)⟩, ⟨areaIndex (2,3,5),true,(703267/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(349711/500000)⟩, ⟨areaIndex (0,2,3),true,(349711/500000)⟩, ⟨areaIndex (3,4,7),true,(61117/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[5, 131, 137, 8, 111],⟨areaIndex (3,5,8),true,(39831/250000)⟩⟩, .regular ⟨.polynomial 34,[160, 9, 49, 31, 111],⟨areaIndex (0,2,5),true,(1608/15625)⟩⟩,
   .regular ⟨.polynomial 35,[0, 126, 150, 10, 89],⟨areaIndex (0,3,5),true,(103987/1000000)⟩⟩, .regular ⟨.polynomial 52,[33, 29, 8, 131, 91],⟨areaIndex (1,5,7),true,(15881/125000)⟩⟩,
   .regular ⟨.polynomial 53,[148, 39, 146, 48, 147, 141, 120],⟨areaIndex (7,8,9),true,(49187/500000)⟩⟩, .regular ⟨.polynomial 54,[138, 19, 129, 29, 9, 142, 93],⟨areaIndex (1,4,8),true,(1669/10000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 134, 17, 36, 141, 14, 93],⟨areaIndex (1,3,7),true,(87661/500000)⟩⟩, .regular ⟨.polynomial 40,[142, 10, 25, 37, 1, 135, 94],⟨areaIndex (1,7,8),true,(2327/20000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 33, 16, 143, 38, 19, 118],⟨areaIndex (2,4,7),true,(163083/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 153, 6, 25, 7, 24, 123],⟨areaIndex (5,7,8),true,(99283/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[171, 130, 16, 152, 17, 135, 124],⟨areaIndex (1,8,9),true,(170273/1000000)⟩⟩, .regular ⟨.polynomial 45,[24, 155, 3],⟨areaIndex (0,1,8),true,(336799/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(336799/1000000)⟩, ⟨areaIndex (1,8,9),true,(170273/1000000)⟩, ⟨areaIndex (5,7,8),true,(99283/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(163083/1000000)⟩, ⟨areaIndex (1,7,8),true,(2327/20000)⟩, ⟨areaIndex (1,3,7),true,(87661/500000)⟩,
   ⟨areaIndex (1,4,8),true,(1669/10000)⟩, ⟨areaIndex (7,8,9),true,(49187/500000)⟩, ⟨areaIndex (1,5,7),true,(15881/125000)⟩,
   ⟨areaIndex (0,3,5),true,(103987/1000000)⟩, ⟨areaIndex (0,2,5),true,(1608/15625)⟩, ⟨areaIndex (3,5,8),true,(39831/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 55,[156, 155, 7],⟨areaIndex (0,8,9),true,(142187/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 9, 39],⟨areaIndex (1,3,5),true,(62373/125000)⟩⟩,
   .regular ⟨.polynomial 47,[151, 3, 134],⟨areaIndex (1,3,9),true,(356273/1000000)⟩⟩, .regular ⟨.polynomial 48,[150, 11, 40],⟨areaIndex (1,4,5),true,(45137/125000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 144, 41],⟨areaIndex (2,4,5),true,(397131/1000000)⟩⟩, .regular ⟨.polynomial 49,[145, 33, 7],⟨areaIndex (2,5,8),true,(161731/500000)⟩⟩,
   .regular ⟨.polynomial 18,[24],⟨areaIndex (1,2,5),true,(186171/500000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(602869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[96, 36, 164, 22, 17, 28, 19],⟨areaIndex (3,5,7),true,(199433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[97, 37, 165, 23, 169, 4, 40],⟨areaIndex (4,5,7),true,(148121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[134, 142, 9, 23, 183, 28, 161],⟨areaIndex (1,2,8),true,(193913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[45, 18, 166, 167, 24, 32],⟨areaIndex (0,3,7),true,(146191/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(146191/1000000)⟩, ⟨areaIndex (1,2,8),true,(193913/1000000)⟩, ⟨areaIndex (4,5,7),true,(148121/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(199433/1000000)⟩, ⟨areaIndex (2,3,4),false,(602869/1000000)⟩, ⟨areaIndex (1,2,5),true,(186171/500000)⟩,
   ⟨areaIndex (2,5,8),true,(161731/500000)⟩, ⟨areaIndex (2,4,5),true,(397131/1000000)⟩, ⟨areaIndex (1,4,5),true,(45137/125000)⟩,
   ⟨areaIndex (1,3,9),true,(356273/1000000)⟩, ⟨areaIndex (1,3,5),true,(62373/125000)⟩, ⟨areaIndex (0,8,9),true,(142187/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[135, 155, 161, 1, 5, 112],⟨areaIndex (2,5,8),false,(307009/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[136, 156, 162, 2, 11, 33],⟨areaIndex (3,5,8),true,(40277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[137, 157, 163, 3, 10, 9, 150],⟨areaIndex (4,5,8),true,(169681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,7, false⟩,[138, 158, 164, 4, 162, 18, 38],⟨areaIndex (4,7,8),true,(110559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[136, 6, 24, 163, 34, 161, 36],⟨areaIndex (2,3,7),true,(16971/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[137, 7, 25, 164, 6, 158, 11],⟨areaIndex (2,7,8),true,(134253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[138, 8, 26, 165, 167, 152, 4],⟨areaIndex (3,7,8),true,(50091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[11, 153, 160, 162, 12, 17, 15],⟨areaIndex (1,5,8),true,(384101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[120, 11, 160, 3, 13, 18],⟨areaIndex (1,5,7),true,(26607/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 23, 3, 161, 194, 192, 21],⟨areaIndex (0,1,7),true,(64963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 24, 4, 162, 167, 158, 156],⟨areaIndex (3,4,7),true,(4923/40000)⟩⟩, .regular ⟨.polynomial 21,[179, 4],⟨areaIndex (0,2,3),true,(10938/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(10938/15625)⟩, ⟨areaIndex (3,4,7),true,(4923/40000)⟩, ⟨areaIndex (0,1,7),true,(64963/500000)⟩,
   ⟨areaIndex (1,5,7),true,(26607/200000)⟩, ⟨areaIndex (1,5,8),true,(384101/1000000)⟩, ⟨areaIndex (3,7,8),true,(50091/500000)⟩,
   ⟨areaIndex (2,7,8),true,(134253/1000000)⟩, ⟨areaIndex (2,3,7),true,(16971/50000)⟩, ⟨areaIndex (4,7,8),true,(110559/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(169681/1000000)⟩, ⟨areaIndex (3,5,8),true,(40277/250000)⟩, ⟨areaIndex (2,5,8),false,(307009/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[5, 26],⟨areaIndex (2,3,5),true,(141263/200000)⟩⟩, .regular ⟨.polynomial 24,[3, 13, 30],⟨areaIndex (0,1,3),true,(451439/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 175, 169],⟨areaIndex (1,2,3),true,(379913/1000000)⟩⟩, .regular ⟨.polynomial 50,[32, 6, 18],⟨areaIndex (1,3,5),true,(50779/100000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 168, 18],⟨areaIndex (2,4,5),true,(101051/250000)⟩⟩, .regular ⟨.polynomial 29,[169, 11, 31],⟨areaIndex (2,5,8),true,(40817/125000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 170, 40, 13, 130],⟨areaIndex (0,2,7),true,(11029/100000)⟩⟩, .regular ⟨.polynomial 6,[5, 174, 7, 180, 154],⟨areaIndex (0,3,8),true,(154303/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 168, 4, 177, 132],⟨areaIndex (1,3,4),true,(97577/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 176, 182, 8, 156],⟨areaIndex (3,5,8),true,(162697/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[205, 9, 43, 27, 156],⟨areaIndex (0,2,5),true,(52721/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 171, 195, 10, 134],⟨areaIndex (0,3,5),true,(52353/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(52353/500000)⟩, ⟨areaIndex (0,2,5),true,(52721/500000)⟩, ⟨areaIndex (3,5,8),true,(162697/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(97577/500000)⟩, ⟨areaIndex (0,3,8),true,(154303/1000000)⟩, ⟨areaIndex (0,2,7),true,(11029/100000)⟩,
   ⟨areaIndex (2,5,8),true,(40817/125000)⟩, ⟨areaIndex (2,4,5),true,(101051/250000)⟩, ⟨areaIndex (1,3,5),true,(50779/100000)⟩,
   ⟨areaIndex (1,2,3),true,(379913/1000000)⟩, ⟨areaIndex (0,1,3),true,(451439/1000000)⟩, ⟨areaIndex (2,3,5),true,(141263/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 52,[29, 27, 8, 176, 136],⟨areaIndex (1,5,7),true,(133937/1000000)⟩⟩, .regular ⟨.polynomial 53,[193, 34, 36, 42, 192, 186, 165],⟨areaIndex (7,8,9),true,(104079/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[183, 18, 174, 27, 9, 187, 138],⟨areaIndex (1,4,8),true,(4487/25000)⟩⟩, .regular ⟨.polynomial 56,[20, 4, 195, 14, 7, 179, 26],⟨areaIndex (0,3,7),true,(73777/500000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 180, 17, 33, 187, 15, 139],⟨areaIndex (1,3,7),true,(179837/1000000)⟩⟩, .regular ⟨.polynomial 40,[188, 11, 25, 34, 2, 181, 140],⟨areaIndex (1,7,8),true,(24473/200000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 32, 17, 189, 35, 19, 164],⟨areaIndex (2,4,7),true,(169451/1000000)⟩⟩, .regular ⟨.polynomial 42,[18, 199, 7, 25, 8, 24, 169],⟨areaIndex (5,7,8),true,(100413/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[217, 176, 17, 43, 18, 181, 170],⟨areaIndex (1,8,9),true,(7057/40000)⟩⟩, .regular ⟨.polynomial 45,[23, 201, 3],⟨areaIndex (0,1,8),true,(345291/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[202, 201, 8],⟨areaIndex (0,8,9),true,(290079/1000000)⟩⟩, .regular ⟨.polynomial 46,[6, 10, 38],⟨areaIndex (1,3,5),true,(513207/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(513207/1000000)⟩, ⟨areaIndex (0,8,9),true,(290079/1000000)⟩, ⟨areaIndex (0,1,8),true,(345291/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(7057/40000)⟩, ⟨areaIndex (5,7,8),true,(100413/1000000)⟩, ⟨areaIndex (2,4,7),true,(169451/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24473/200000)⟩, ⟨areaIndex (1,3,7),true,(179837/1000000)⟩, ⟨areaIndex (0,3,7),true,(73777/500000)⟩,
   ⟨areaIndex (1,4,8),true,(4487/25000)⟩, ⟨areaIndex (7,8,9),true,(104079/1000000)⟩, ⟨areaIndex (1,5,7),true,(133937/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[197, 3, 180],⟨areaIndex (1,3,9),true,(14497/40000)⟩⟩, .regular ⟨.polynomial 48,[196, 12, 39],⟨areaIndex (1,4,5),true,(187529/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 190, 40],⟨areaIndex (2,4,5),true,(102643/250000)⟩⟩, .regular ⟨.polynomial 49,[191, 33, 7],⟨areaIndex (2,5,8),true,(163833/500000)⟩⟩,
   .regular ⟨.polynomial 18,[25],⟨areaIndex (1,2,5),true,(379913/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(147357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[142, 36, 210, 23, 18, 29, 20],⟨areaIndex (3,5,7),true,(50309/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[143, 37, 211, 24, 215, 4, 40],⟨areaIndex (4,5,7),true,(75911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[180, 188, 9, 24, 229, 29, 207],⟨areaIndex (1,2,8),true,(198727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[180, 200, 206, 0, 4, 157],⟨areaIndex (2,5,8),false,(153251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[181, 201, 207, 1, 10, 33],⟨areaIndex (3,5,8),true,(81711/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[182, 202, 208, 2, 9, 8, 195],⟨areaIndex (4,5,8),true,(173353/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(173353/1000000)⟩, ⟨areaIndex (3,5,8),true,(81711/500000)⟩, ⟨areaIndex (2,5,8),false,(153251/250000)⟩,
   ⟨areaIndex (1,2,8),true,(198727/1000000)⟩, ⟨areaIndex (4,5,7),true,(75911/500000)⟩, ⟨areaIndex (3,5,7),true,(50309/250000)⟩,
   ⟨areaIndex (2,3,4),false,(147357/250000)⟩, ⟨areaIndex (1,2,5),true,(379913/1000000)⟩, ⟨areaIndex (2,5,8),true,(163833/500000)⟩,
   ⟨areaIndex (2,4,5),true,(102643/250000)⟩, ⟨areaIndex (1,4,5),true,(187529/500000)⟩, ⟨areaIndex (1,3,9),true,(14497/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,4,7, false⟩,[183, 203, 209, 3, 207, 17, 37],⟨areaIndex (4,7,8),true,(6991/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[181, 5, 24, 208, 34, 206, 36],⟨areaIndex (2,3,7),true,(85359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[182, 6, 25, 209, 5, 203, 10],⟨areaIndex (2,7,8),true,(135949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[183, 7, 26, 210, 212, 197, 4],⟨areaIndex (3,7,8),true,(50213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[10, 198, 205, 207, 11, 16, 14],⟨areaIndex (1,5,8),true,(397621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[165, 10, 205, 3, 12, 17],⟨areaIndex (1,5,7),true,(136913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 22, 3, 206, 239, 237, 20],⟨areaIndex (0,1,7),true,(5251/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 23, 4, 207, 212, 203, 201],⟨areaIndex (3,4,7),true,(123467/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[224, 4],⟨areaIndex (0,2,3),true,(175069/250000)⟩⟩, .regular ⟨.polynomial 23,[5, 25],⟨areaIndex (2,3,5),true,(707689/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 30, 29],⟨areaIndex (0,1,3),true,(229333/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 227, 29],⟨areaIndex (0,1,8),true,(4333/12500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(4333/12500)⟩, ⟨areaIndex (0,1,3),true,(229333/500000)⟩, ⟨areaIndex (2,3,5),true,(707689/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(175069/250000)⟩, ⟨areaIndex (3,4,7),true,(123467/1000000)⟩, ⟨areaIndex (0,1,7),true,(5251/40000)⟩,
   ⟨areaIndex (1,5,7),true,(136913/1000000)⟩, ⟨areaIndex (1,5,8),true,(397621/1000000)⟩, ⟨areaIndex (3,7,8),true,(50213/500000)⟩,
   ⟨areaIndex (2,7,8),true,(135949/1000000)⟩, ⟨areaIndex (2,3,7),true,(85359/250000)⟩, ⟨areaIndex (4,7,8),true,(6991/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[15, 221, 215],⟨areaIndex (1,2,3),true,(384727/1000000)⟩⟩, .regular ⟨.polynomial 50,[32, 7, 18],⟨areaIndex (1,3,5),true,(258993/500000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 214, 18],⟨areaIndex (2,4,5),true,(414273/1000000)⟩⟩, .regular ⟨.polynomial 29,[215, 12, 31],⟨areaIndex (2,5,8),true,(164681/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 216, 41, 14, 176],⟨areaIndex (0,2,7),true,(13937/125000)⟩⟩, .regular ⟨.polynomial 6,[6, 220, 8, 226, 200],⟨areaIndex (0,3,8),true,(19413/125000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 214, 4, 223, 178],⟨areaIndex (1,3,4),true,(3106/15625)⟩⟩, .regular ⟨.polynomial 7,[5, 222, 228, 9, 202],⟨areaIndex (3,5,8),true,(164247/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[251, 10, 44, 27, 202],⟨areaIndex (0,2,5),true,(53321/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 217, 241, 11, 180],⟨areaIndex (0,3,5),true,(52519/500000)⟩⟩,
   .regular ⟨.polynomial 52,[29, 27, 8, 222, 182],⟨areaIndex (1,5,7),true,(137403/1000000)⟩⟩, .regular ⟨.polynomial 53,[239, 34, 36, 42, 238, 232, 211],⟨areaIndex (7,8,9),true,(13419/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(13419/125000)⟩, ⟨areaIndex (1,5,7),true,(137403/1000000)⟩, ⟨areaIndex (0,3,5),true,(52519/500000)⟩,
   ⟨areaIndex (0,2,5),true,(53321/500000)⟩, ⟨areaIndex (3,5,8),true,(164247/1000000)⟩, ⟨areaIndex (1,3,4),true,(3106/15625)⟩,
   ⟨areaIndex (0,3,8),true,(19413/125000)⟩, ⟨areaIndex (0,2,7),true,(13937/125000)⟩, ⟨areaIndex (2,5,8),true,(164681/500000)⟩,
   ⟨areaIndex (2,4,5),true,(414273/1000000)⟩, ⟨areaIndex (1,3,5),true,(258993/500000)⟩, ⟨areaIndex (1,2,3),true,(384727/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 54,[229, 19, 220, 27, 9, 233, 184],⟨areaIndex (1,4,8),true,(37033/200000)⟩⟩, .regular ⟨.polynomial 57,[43, 4, 241, 32, 13, 225, 27],⟨areaIndex (0,1,7),true,(65757/500000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 5, 242, 16, 8, 226, 28],⟨areaIndex (0,3,7),true,(148397/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 227, 19, 34, 234, 17, 186],⟨areaIndex (1,3,7),true,(181981/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[235, 12, 27, 35, 3, 228, 187],⟨areaIndex (1,7,8),true,(125307/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 33, 19, 236, 36, 21, 211],⟨areaIndex (2,4,7),true,(17283/100000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 246, 8, 27, 9, 26, 216],⟨areaIndex (5,7,8),true,(20193/200000)⟩⟩, .regular ⟨.polynomial 43,[264, 223, 18, 44, 20, 228, 217],⟨areaIndex (1,8,9),true,(36227/200000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 248, 3],⟨areaIndex (0,1,8),true,(349821/1000000)⟩⟩, .regular ⟨.polynomial 55,[249, 248, 9],⟨areaIndex (0,8,9),true,(36669/125000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 11, 39],⟨areaIndex (1,3,5),true,(26031/50000)⟩⟩, .regular ⟨.polynomial 47,[244, 3, 227],⟨areaIndex (1,3,9),true,(73427/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(73427/200000)⟩, ⟨areaIndex (1,3,5),true,(26031/50000)⟩, ⟨areaIndex (0,8,9),true,(36669/125000)⟩,
   ⟨areaIndex (0,1,8),true,(349821/1000000)⟩, ⟨areaIndex (1,8,9),true,(36227/200000)⟩, ⟨areaIndex (5,7,8),true,(20193/200000)⟩,
   ⟨areaIndex (2,4,7),true,(17283/100000)⟩, ⟨areaIndex (1,7,8),true,(125307/1000000)⟩, ⟨areaIndex (1,3,7),true,(181981/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(148397/1000000)⟩, ⟨areaIndex (0,1,7),true,(65757/500000)⟩, ⟨areaIndex (1,4,8),true,(37033/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[243, 13, 40],⟨areaIndex (1,4,5),true,(15289/40000)⟩⟩, .regular ⟨.polynomial 16,[7, 237, 41],⟨areaIndex (2,4,5),true,(104413/250000)⟩⟩,
   .regular ⟨.polynomial 49,[238, 35, 7],⟨areaIndex (2,5,8),true,(164957/500000)⟩⟩, .regular ⟨.polynomial 18,[26],⟨areaIndex (1,2,5),true,(384727/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(145587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[189, 38, 257, 24, 19, 31, 21],⟨areaIndex (3,5,7),true,(202037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[190, 39, 258, 25, 262, 4, 42],⟨areaIndex (4,5,7),true,(153619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[227, 235, 9, 25, 276, 30, 254],⟨areaIndex (1,2,8),true,(100857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[227, 247, 253, 0, 4, 204],⟨areaIndex (2,5,8),false,(306179/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[228, 248, 254, 1, 10, 35],⟨areaIndex (3,5,8),true,(823/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[229, 249, 255, 2, 9, 8, 242],⟨areaIndex (4,5,8),true,(175263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,7, false⟩,[230, 250, 256, 3, 254, 17, 39],⟨areaIndex (4,7,8),true,(112553/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(112553/1000000)⟩, ⟨areaIndex (4,5,8),true,(175263/1000000)⟩, ⟨areaIndex (3,5,8),true,(823/5000)⟩,
   ⟨areaIndex (2,5,8),false,(306179/500000)⟩, ⟨areaIndex (1,2,8),true,(100857/500000)⟩, ⟨areaIndex (4,5,7),true,(153619/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(202037/1000000)⟩, ⟨areaIndex (2,3,4),false,(145587/250000)⟩, ⟨areaIndex (1,2,5),true,(384727/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(164957/500000)⟩, ⟨areaIndex (2,4,5),true,(104413/250000)⟩, ⟨areaIndex (1,4,5),true,(15289/40000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[228, 5, 25, 255, 35, 253, 38],⟨areaIndex (2,3,7),true,(171313/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[229, 6, 26, 256, 5, 250, 10],⟨areaIndex (2,7,8),true,(68461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[230, 7, 27, 257, 259, 244, 4],⟨areaIndex (3,7,8),true,(2011/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[10, 245, 252, 254, 11, 16, 14],⟨areaIndex (1,5,8),true,(202363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[212, 10, 252, 3, 12, 17],⟨areaIndex (1,5,7),true,(139081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 22, 3, 253, 286, 284, 20],⟨areaIndex (0,1,7),true,(132003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 23, 4, 254, 259, 250, 248],⟨areaIndex (3,4,7),true,(123667/1000000)⟩⟩, .regular ⟨.polynomial 21,[271, 4],⟨areaIndex (0,2,3),true,(1751/2500)⟩⟩,
   .regular ⟨.polynomial 23,[5, 25],⟨areaIndex (2,3,5),true,(141673/200000)⟩⟩, .regular ⟨.polynomial 24,[3, 30, 29],⟨areaIndex (0,1,3),true,(462381/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 274, 29],⟨areaIndex (0,1,8),true,(35031/100000)⟩⟩, .regular ⟨.polynomial 28,[15, 268, 262],⟨areaIndex (1,2,3),true,(193857/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(193857/500000)⟩, ⟨areaIndex (0,1,8),true,(35031/100000)⟩, ⟨areaIndex (0,1,3),true,(462381/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(141673/200000)⟩, ⟨areaIndex (0,2,3),true,(1751/2500)⟩, ⟨areaIndex (3,4,7),true,(123667/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(132003/1000000)⟩, ⟨areaIndex (1,5,7),true,(139081/1000000)⟩, ⟨areaIndex (1,5,8),true,(202363/500000)⟩,
   ⟨areaIndex (3,7,8),true,(2011/20000)⟩, ⟨areaIndex (2,7,8),true,(68461/500000)⟩, ⟨areaIndex (2,3,7),true,(171313/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 50,[32, 7, 18],⟨areaIndex (1,3,5),true,(523099/1000000)⟩⟩, .regular ⟨.polynomial 51,[31, 261, 18],⟨areaIndex (2,4,5),true,(419449/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[262, 12, 31],⟨areaIndex (2,5,8),true,(330887/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 263, 42, 14, 223],⟨areaIndex (0,2,7),true,(1121/10000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 267, 8, 273, 247],⟨areaIndex (0,3,8),true,(155819/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 261, 4, 270, 225],⟨areaIndex (1,3,4),true,(200663/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 269, 275, 9, 249],⟨areaIndex (3,5,8),true,(165023/1000000)⟩⟩, .regular ⟨.polynomial 34,[298, 10, 45, 27, 249],⟨areaIndex (0,2,5),true,(107343/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 264, 288, 11, 227],⟨areaIndex (0,3,5),true,(1644/15625)⟩⟩, .regular ⟨.polynomial 52,[29, 27, 8, 269, 229],⟨areaIndex (1,5,7),true,(27867/200000)⟩⟩,
   .regular ⟨.polynomial 53,[286, 34, 36, 42, 285, 279, 258],⟨areaIndex (7,8,9),true,(6827/62500)⟩⟩, .regular ⟨.polynomial 54,[276, 19, 267, 27, 9, 280, 231],⟨areaIndex (1,4,8),true,(47047/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(47047/250000)⟩, ⟨areaIndex (7,8,9),true,(6827/62500)⟩, ⟨areaIndex (1,5,7),true,(27867/200000)⟩,
   ⟨areaIndex (0,3,5),true,(1644/15625)⟩, ⟨areaIndex (0,2,5),true,(107343/1000000)⟩, ⟨areaIndex (3,5,8),true,(165023/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(200663/1000000)⟩, ⟨areaIndex (0,3,8),true,(155819/1000000)⟩, ⟨areaIndex (0,2,7),true,(1121/10000)⟩,
   ⟨areaIndex (2,5,8),true,(330887/1000000)⟩, ⟨areaIndex (2,4,5),true,(419449/1000000)⟩, ⟨areaIndex (1,3,5),true,(523099/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 57,[43, 4, 288, 32, 13, 272, 27],⟨areaIndex (0,1,7),true,(133597/1000000)⟩⟩, .regular ⟨.polynomial 56,[22, 5, 289, 16, 8, 273, 28],⟨areaIndex (0,3,7),true,(148871/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 274, 19, 34, 281, 17, 233],⟨areaIndex (1,3,7),true,(91621/500000)⟩⟩, .regular ⟨.polynomial 40,[282, 12, 27, 35, 3, 275, 234],⟨areaIndex (1,7,8),true,(31753/250000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 33, 19, 283, 36, 21, 258],⟨areaIndex (2,4,7),true,(174733/1000000)⟩⟩, .regular ⟨.polynomial 42,[20, 293, 8, 27, 9, 26, 263],⟨areaIndex (5,7,8),true,(101269/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[311, 270, 18, 44, 20, 275, 264],⟨areaIndex (1,8,9),true,(91947/500000)⟩⟩, .regular ⟨.polynomial 44,[6, 5, 4],⟨areaIndex (0,1,3),true,(46571/100000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 296, 4],⟨areaIndex (0,1,8),true,(353609/1000000)⟩⟩, .regular ⟨.polynomial 55,[297, 296, 10],⟨areaIndex (0,8,9),true,(4613/15625)⟩⟩,
   .regular ⟨.polynomial 46,[7, 12, 40],⟨areaIndex (1,3,5),true,(262307/500000)⟩⟩, .regular ⟨.polynomial 47,[292, 4, 275],⟨areaIndex (1,3,9),true,(184947/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(184947/500000)⟩, ⟨areaIndex (1,3,5),true,(262307/500000)⟩, ⟨areaIndex (0,8,9),true,(4613/15625)⟩,
   ⟨areaIndex (0,1,8),true,(353609/1000000)⟩, ⟨areaIndex (0,1,3),true,(46571/100000)⟩, ⟨areaIndex (1,8,9),true,(91947/500000)⟩,
   ⟨areaIndex (5,7,8),true,(101269/1000000)⟩, ⟨areaIndex (2,4,7),true,(174733/1000000)⟩, ⟨areaIndex (1,7,8),true,(31753/250000)⟩,
   ⟨areaIndex (1,3,7),true,(91621/500000)⟩, ⟨areaIndex (0,3,7),true,(148871/1000000)⟩, ⟨areaIndex (0,1,7),true,(133597/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 48,[291, 14, 41],⟨areaIndex (1,4,5),true,(192977/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 285, 42],⟨areaIndex (2,4,5),true,(52669/125000)⟩⟩,
   .regular ⟨.polynomial 49,[286, 36, 8],⟨areaIndex (2,5,8),true,(331191/1000000)⟩⟩, .regular ⟨.polynomial 18,[27],⟨areaIndex (1,2,5),true,(193857/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(72331/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[237, 39, 305, 25, 20, 32, 22],⟨areaIndex (3,5,7),true,(101223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[238, 40, 306, 26, 310, 4, 43],⟨areaIndex (4,5,7),true,(77279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[275, 283, 9, 26, 324, 31, 302],⟨areaIndex (1,2,8),true,(203531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[275, 295, 301, 0, 4, 252],⟨areaIndex (2,5,8),false,(305979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[276, 296, 302, 1, 10, 36],⟨areaIndex (3,5,8),true,(82613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[277, 297, 303, 2, 9, 8, 290],⟨areaIndex (4,5,8),true,(88129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,7, false⟩,[278, 298, 304, 3, 302, 18, 40],⟨areaIndex (4,7,8),true,(56473/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(56473/500000)⟩, ⟨areaIndex (4,5,8),true,(88129/500000)⟩, ⟨areaIndex (3,5,8),true,(82613/500000)⟩,
   ⟨areaIndex (2,5,8),false,(305979/500000)⟩, ⟨areaIndex (1,2,8),true,(203531/1000000)⟩, ⟨areaIndex (4,5,7),true,(77279/500000)⟩,
   ⟨areaIndex (3,5,7),true,(101223/500000)⟩, ⟨areaIndex (2,3,4),false,(72331/125000)⟩, ⟨areaIndex (1,2,5),true,(193857/500000)⟩,
   ⟨areaIndex (2,5,8),true,(331191/1000000)⟩, ⟨areaIndex (2,4,5),true,(52669/125000)⟩, ⟨areaIndex (1,4,5),true,(192977/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[276, 5, 26, 303, 36, 301, 39],⟨areaIndex (2,3,7),true,(343333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[277, 6, 27, 304, 5, 298, 10],⟨areaIndex (2,7,8),true,(137491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[278, 7, 28, 305, 307, 292, 4],⟨areaIndex (3,7,8),true,(12577/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[10, 293, 300, 302, 11, 16, 14],⟨areaIndex (1,5,8),true,(204261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[260, 10, 300, 3, 12, 17],⟨areaIndex (1,5,7),true,(140331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 23, 3, 301, 306, 297, 295],⟨areaIndex (3,4,7),true,(123779/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[318, 3],⟨areaIndex (0,2,3),true,(350233/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 25],⟨areaIndex (2,3,5),true,(141747/200000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 313, 307],⟨areaIndex (1,2,3),true,(389531/1000000)⟩⟩, .regular ⟨.polynomial 50,[30, 4, 15],⟨areaIndex (1,3,5),true,(526019/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 306, 15],⟨areaIndex (2,4,5),true,(422291/1000000)⟩⟩, .regular ⟨.polynomial 29,[307, 9, 29],⟨areaIndex (2,5,8),true,(4147/12500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(4147/12500)⟩, ⟨areaIndex (2,4,5),true,(422291/1000000)⟩, ⟨areaIndex (1,3,5),true,(526019/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(389531/1000000)⟩, ⟨areaIndex (2,3,5),true,(141747/200000)⟩, ⟨areaIndex (0,2,3),true,(350233/500000)⟩,
   ⟨areaIndex (3,4,7),true,(123779/1000000)⟩, ⟨areaIndex (1,5,7),true,(140331/1000000)⟩, ⟨areaIndex (1,5,8),true,(204261/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12577/125000)⟩, ⟨areaIndex (2,7,8),true,(137491/1000000)⟩, ⟨areaIndex (2,3,7),true,(343333/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[5, 308, 40, 11, 268],⟨areaIndex (0,2,7),true,(14057/125000)⟩⟩, .regular ⟨.polynomial 6,[29, 312, 6, 318, 292],⟨areaIndex (0,3,8),true,(78137/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 306, 4, 315, 270],⟨areaIndex (1,3,4),true,(50437/250000)⟩⟩, .regular ⟨.polynomial 7,[5, 314, 320, 7, 294],⟨areaIndex (3,5,8),true,(20683/125000)⟩⟩,
   .regular ⟨.polynomial 34,[343, 8, 43, 24, 294],⟨areaIndex (0,2,5),true,(21553/200000)⟩⟩, .regular ⟨.polynomial 35,[0, 309, 333, 9, 272],⟨areaIndex (0,3,5),true,(52659/500000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 24, 8, 314, 274],⟨areaIndex (1,5,7),true,(5619/40000)⟩⟩, .regular ⟨.polynomial 53,[331, 31, 33, 40, 330, 324, 303],⟨areaIndex (7,8,9),true,(22067/200000)⟩⟩,
   .regular ⟨.polynomial 54,[321, 16, 312, 24, 9, 325, 276],⟨areaIndex (1,4,8),true,(189833/1000000)⟩⟩, .regular ⟨.polynomial 57,[41, 4, 333, 29, 36, 317, 24],⟨areaIndex (0,1,7),true,(67513/500000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 5, 334, 14, 8, 318, 25],⟨areaIndex (0,3,7),true,(74587/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 319, 17, 31, 326, 15, 278],⟨areaIndex (1,3,7),true,(92001/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(92001/500000)⟩, ⟨areaIndex (0,3,7),true,(74587/500000)⟩, ⟨areaIndex (0,1,7),true,(67513/500000)⟩,
   ⟨areaIndex (1,4,8),true,(189833/1000000)⟩, ⟨areaIndex (7,8,9),true,(22067/200000)⟩, ⟨areaIndex (1,5,7),true,(5619/40000)⟩,
   ⟨areaIndex (0,3,5),true,(52659/500000)⟩, ⟨areaIndex (0,2,5),true,(21553/200000)⟩, ⟨areaIndex (3,5,8),true,(20683/125000)⟩,
   ⟨areaIndex (1,3,4),true,(50437/250000)⟩, ⟨areaIndex (0,3,8),true,(78137/500000)⟩, ⟨areaIndex (0,2,7),true,(14057/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 40,[327, 12, 24, 32, 3, 320, 279],⟨areaIndex (1,7,8),true,(25603/200000)⟩⟩, .regular ⟨.polynomial 41,[16, 30, 17, 328, 33, 19, 303],⟨areaIndex (2,4,7),true,(43959/250000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 338, 8, 24, 9, 23, 308],⟨areaIndex (5,7,8),true,(25361/250000)⟩⟩, .regular ⟨.polynomial 43,[356, 315, 18, 41, 43, 320, 309],⟨areaIndex (1,8,9),true,(37129/200000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 5, 4],⟨areaIndex (0,1,3),true,(234101/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 341, 4],⟨areaIndex (0,1,8),true,(356041/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[342, 341, 10],⟨areaIndex (0,8,9),true,(59267/200000)⟩⟩, .regular ⟨.polynomial 46,[7, 12, 37],⟨areaIndex (1,3,5),true,(526923/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[337, 4, 320],⟨areaIndex (1,3,9),true,(74329/200000)⟩⟩, .regular ⟨.polynomial 48,[336, 14, 38],⟨areaIndex (1,4,5),true,(388033/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 330, 39],⟨areaIndex (2,4,5),true,(211697/500000)⟩⟩, .regular ⟨.polynomial 49,[331, 33, 8],⟨areaIndex (2,5,8),true,(66387/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(66387/200000)⟩, ⟨areaIndex (2,4,5),true,(211697/500000)⟩, ⟨areaIndex (1,4,5),true,(388033/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(74329/200000)⟩, ⟨areaIndex (1,3,5),true,(526923/1000000)⟩, ⟨areaIndex (0,8,9),true,(59267/200000)⟩,
   ⟨areaIndex (0,1,8),true,(356041/1000000)⟩, ⟨areaIndex (0,1,3),true,(234101/500000)⟩, ⟨areaIndex (1,8,9),true,(37129/200000)⟩,
   ⟨areaIndex (5,7,8),true,(25361/250000)⟩, ⟨areaIndex (2,4,7),true,(43959/250000)⟩, ⟨areaIndex (1,7,8),true,(25603/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 18,[27],⟨areaIndex (1,2,5),true,(389531/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(288303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[282, 36, 350, 25, 20, 30, 22],⟨areaIndex (3,5,7),true,(101339/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[283, 37, 351, 26, 355, 4, 40],⟨areaIndex (4,5,7),true,(155071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[320, 328, 9, 26, 369, 31, 347],⟨areaIndex (1,2,8),true,(51157/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[320, 340, 346, 0, 4, 297],⟨areaIndex (2,5,8),false,(122343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[321, 341, 347, 1, 10, 34],⟨areaIndex (3,5,8),true,(33117/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[322, 342, 348, 2, 9, 8, 335],⟨areaIndex (4,5,8),true,(17681/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,7, false⟩,[323, 343, 349, 3, 347, 18, 38],⟨areaIndex (4,7,8),true,(4527/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[321, 5, 26, 348, 36, 346, 37],⟨areaIndex (2,3,7),true,(68751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[322, 6, 27, 349, 5, 343, 10],⟨areaIndex (2,7,8),true,(68913/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[323, 7, 28, 350, 352, 337, 4],⟨areaIndex (3,7,8),true,(50327/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(50327/500000)⟩, ⟨areaIndex (2,7,8),true,(68913/500000)⟩, ⟨areaIndex (2,3,7),true,(68751/200000)⟩,
   ⟨areaIndex (4,7,8),true,(4527/40000)⟩, ⟨areaIndex (4,5,8),true,(17681/100000)⟩, ⟨areaIndex (3,5,8),true,(33117/200000)⟩,
   ⟨areaIndex (2,5,8),false,(122343/200000)⟩, ⟨areaIndex (1,2,8),true,(51157/250000)⟩, ⟨areaIndex (4,5,7),true,(155071/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(101339/500000)⟩, ⟨areaIndex (2,3,4),false,(288303/500000)⟩, ⟨areaIndex (1,2,5),true,(389531/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[10, 338, 345, 347, 11, 16, 14],⟨areaIndex (1,5,8),true,(16427/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[305, 10, 345, 3, 12, 17],⟨areaIndex (1,5,7),true,(8817/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 23, 3, 346, 351, 342, 340],⟨areaIndex (3,4,7),true,(24769/200000)⟩⟩, .regular ⟨.polynomial 21,[363, 3],⟨areaIndex (0,2,3),true,(87563/125000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 25],⟨areaIndex (2,3,5),true,(177237/250000)⟩⟩, .regular ⟨.polynomial 28,[12, 358, 352],⟨areaIndex (1,2,3),true,(97657/250000)⟩⟩,
   .regular ⟨.polynomial 50,[30, 4, 15],⟨areaIndex (1,3,5),true,(65969/125000)⟩⟩, .regular ⟨.polynomial 51,[29, 351, 15],⟨areaIndex (2,4,5),true,(423907/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[352, 9, 29],⟨areaIndex (2,5,8),true,(33227/100000)⟩⟩, .regular ⟨.polynomial 30,[5, 353, 40, 11, 313],⟨areaIndex (0,2,7),true,(112669/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 357, 6, 363, 337],⟨areaIndex (0,3,8),true,(156613/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 351, 4, 360, 315],⟨areaIndex (1,3,4),true,(202393/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(202393/1000000)⟩, ⟨areaIndex (0,3,8),true,(156613/1000000)⟩, ⟨areaIndex (0,2,7),true,(112669/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(33227/100000)⟩, ⟨areaIndex (2,4,5),true,(423907/1000000)⟩, ⟨areaIndex (1,3,5),true,(65969/125000)⟩,
   ⟨areaIndex (1,2,3),true,(97657/250000)⟩, ⟨areaIndex (2,3,5),true,(177237/250000)⟩, ⟨areaIndex (0,2,3),true,(87563/125000)⟩,
   ⟨areaIndex (3,4,7),true,(24769/200000)⟩, ⟨areaIndex (1,5,7),true,(8817/62500)⟩, ⟨areaIndex (1,5,8),true,(16427/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 7,[5, 359, 365, 7, 339],⟨areaIndex (3,5,8),true,(41431/250000)⟩⟩, .regular ⟨.polynomial 34,[388, 8, 43, 24, 339],⟨areaIndex (0,2,5),true,(54009/500000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 354, 378, 9, 317],⟨areaIndex (0,3,5),true,(52689/500000)⟩⟩, .regular ⟨.polynomial 52,[26, 24, 8, 359, 319],⟨areaIndex (1,5,7),true,(141157/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[376, 31, 33, 40, 375, 369, 348],⟨areaIndex (7,8,9),true,(22201/200000)⟩⟩, .regular ⟨.polynomial 54,[366, 16, 357, 24, 9, 370, 321],⟨areaIndex (1,4,8),true,(95387/500000)⟩⟩,
   .regular ⟨.polynomial 57,[41, 4, 378, 29, 36, 362, 24],⟨areaIndex (0,1,7),true,(27191/200000)⟩⟩, .regular ⟨.polynomial 56,[19, 5, 379, 14, 8, 363, 25],⟨areaIndex (0,3,7),true,(74683/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 364, 17, 31, 371, 15, 323],⟨areaIndex (1,3,7),true,(9223/50000)⟩⟩, .regular ⟨.polynomial 40,[372, 12, 24, 32, 3, 365, 324],⟨areaIndex (1,7,8),true,(12861/100000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 30, 17, 373, 33, 19, 348],⟨areaIndex (2,4,7),true,(88241/500000)⟩⟩, .regular ⟨.polynomial 42,[18, 383, 8, 24, 9, 23, 353],⟨areaIndex (5,7,8),true,(25387/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25387/250000)⟩, ⟨areaIndex (2,4,7),true,(88241/500000)⟩, ⟨areaIndex (1,7,8),true,(12861/100000)⟩,
   ⟨areaIndex (1,3,7),true,(9223/50000)⟩, ⟨areaIndex (0,3,7),true,(74683/500000)⟩, ⟨areaIndex (0,1,7),true,(27191/200000)⟩,
   ⟨areaIndex (1,4,8),true,(95387/500000)⟩, ⟨areaIndex (7,8,9),true,(22201/200000)⟩, ⟨areaIndex (1,5,7),true,(141157/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(52689/500000)⟩, ⟨areaIndex (0,2,5),true,(54009/500000)⟩, ⟨areaIndex (3,5,8),true,(41431/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[401, 360, 18, 41, 43, 365, 354],⟨areaIndex (1,8,9),true,(93371/500000)⟩⟩, .regular ⟨.polynomial 44,[6, 5, 4],⟨areaIndex (0,1,3),true,(469781/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 386, 4],⟨areaIndex (0,1,8),true,(71513/200000)⟩⟩, .regular ⟨.polynomial 55,[387, 386, 10],⟨areaIndex (0,8,9),true,(59401/200000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 12, 37],⟨areaIndex (1,3,5),true,(105659/200000)⟩⟩, .regular ⟨.polynomial 47,[382, 4, 365],⟨areaIndex (1,3,9),true,(186371/500000)⟩⟩,
   .regular ⟨.polynomial 48,[381, 14, 38],⟨areaIndex (1,4,5),true,(97307/250000)⟩⟩, .regular ⟨.polynomial 16,[8, 375, 39],⟨areaIndex (2,4,5),true,(424553/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[376, 33, 8],⟨areaIndex (2,5,8),true,(166187/500000)⟩⟩, .regular ⟨.polynomial 18,[27],⟨areaIndex (1,2,5),true,(97657/250000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(575447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[327, 36, 395, 25, 20, 30, 22],⟨areaIndex (3,5,7),true,(40563/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(40563/200000)⟩, ⟨areaIndex (2,3,4),false,(575447/1000000)⟩, ⟨areaIndex (1,2,5),true,(97657/250000)⟩,
   ⟨areaIndex (2,5,8),true,(166187/500000)⟩, ⟨areaIndex (2,4,5),true,(424553/1000000)⟩, ⟨areaIndex (1,4,5),true,(97307/250000)⟩,
   ⟨areaIndex (1,3,9),true,(186371/500000)⟩, ⟨areaIndex (1,3,5),true,(105659/200000)⟩, ⟨areaIndex (0,8,9),true,(59401/200000)⟩,
   ⟨areaIndex (0,1,8),true,(71513/200000)⟩, ⟨areaIndex (0,1,3),true,(469781/1000000)⟩, ⟨areaIndex (1,8,9),true,(93371/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[328, 37, 396, 26, 400, 4, 40],⟨areaIndex (4,5,7),true,(77681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[365, 373, 9, 26, 414, 31, 392],⟨areaIndex (1,2,8),true,(102647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[365, 385, 391, 0, 4, 342],⟨areaIndex (2,5,8),false,(38223/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[366, 386, 392, 1, 10, 34],⟨areaIndex (3,5,8),true,(165797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[367, 387, 393, 2, 9, 8, 380],⟨areaIndex (4,5,8),true,(88563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,7, false⟩,[368, 388, 394, 3, 392, 18, 38],⟨areaIndex (4,7,8),true,(113311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[366, 5, 26, 393, 36, 391, 37],⟨areaIndex (2,3,7),true,(344007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[367, 6, 27, 394, 5, 388, 10],⟨areaIndex (2,7,8),true,(138027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[368, 7, 28, 395, 397, 382, 4],⟨areaIndex (3,7,8),true,(100677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[10, 383, 390, 392, 11, 16, 14],⟨areaIndex (1,5,8),true,(411929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[350, 10, 390, 3, 12, 17],⟨areaIndex (1,5,7),true,(141517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 23, 3, 391, 396, 387, 385],⟨areaIndex (3,4,7),true,(30971/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30971/250000)⟩, ⟨areaIndex (1,5,7),true,(141517/1000000)⟩, ⟨areaIndex (1,5,8),true,(411929/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(100677/1000000)⟩, ⟨areaIndex (2,7,8),true,(138027/1000000)⟩, ⟨areaIndex (2,3,7),true,(344007/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(113311/1000000)⟩, ⟨areaIndex (4,5,8),true,(88563/500000)⟩, ⟨areaIndex (3,5,8),true,(165797/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(38223/62500)⟩, ⟨areaIndex (1,2,8),true,(102647/500000)⟩, ⟨areaIndex (4,5,7),true,(77681/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 21,[408, 3],⟨areaIndex (0,2,3),true,(700527/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 25],⟨areaIndex (2,3,5),true,(28363/40000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 403, 397],⟨areaIndex (1,2,3),true,(195647/500000)⟩⟩, .regular ⟨.polynomial 50,[30, 4, 15],⟨areaIndex (1,3,5),true,(66099/125000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 396, 15],⟨areaIndex (2,4,5),true,(106211/250000)⟩⟩, .regular ⟨.polynomial 29,[397, 9, 29],⟨areaIndex (2,5,8),true,(13303/40000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 398, 40, 11, 358],⟨areaIndex (0,2,7),true,(56399/500000)⟩⟩, .regular ⟨.polynomial 6,[29, 402, 6, 408, 382],⟨areaIndex (0,3,8),true,(39207/250000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 396, 4, 405, 360],⟨areaIndex (1,3,4),true,(101391/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 404, 410, 7, 384],⟨areaIndex (3,5,8),true,(165881/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[433, 8, 43, 24, 384],⟨areaIndex (0,2,5),true,(10817/100000)⟩⟩, .regular ⟨.polynomial 35,[0, 399, 423, 9, 362],⟨areaIndex (0,3,5),true,(52707/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(52707/500000)⟩, ⟨areaIndex (0,2,5),true,(10817/100000)⟩, ⟨areaIndex (3,5,8),true,(165881/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(101391/500000)⟩, ⟨areaIndex (0,3,8),true,(39207/250000)⟩, ⟨areaIndex (0,2,7),true,(56399/500000)⟩,
   ⟨areaIndex (2,5,8),true,(13303/40000)⟩, ⟨areaIndex (2,4,5),true,(106211/250000)⟩, ⟨areaIndex (1,3,5),true,(66099/125000)⟩,
   ⟨areaIndex (1,2,3),true,(195647/500000)⟩, ⟨areaIndex (2,3,5),true,(28363/40000)⟩, ⟨areaIndex (0,2,3),true,(700527/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 52,[26, 24, 8, 404, 364],⟨areaIndex (1,5,7),true,(2212/15625)⟩⟩, .regular ⟨.polynomial 53,[421, 31, 33, 40, 420, 414, 393],⟨areaIndex (7,8,9),true,(13927/125000)⟩⟩,
   .regular ⟨.polynomial 54,[411, 16, 402, 24, 9, 415, 366],⟨areaIndex (1,4,8),true,(47831/250000)⟩⟩, .regular ⟨.polynomial 57,[41, 4, 423, 29, 36, 407, 24],⟨areaIndex (0,1,7),true,(136523/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 5, 424, 14, 8, 408, 25],⟨areaIndex (0,3,7),true,(149483/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 409, 17, 31, 416, 15, 368],⟨areaIndex (1,3,7),true,(5773/31250)⟩⟩,
   .regular ⟨.polynomial 40,[417, 12, 24, 32, 3, 410, 369],⟨areaIndex (1,7,8),true,(64483/500000)⟩⟩, .regular ⟨.polynomial 41,[16, 30, 17, 418, 33, 19, 393],⟨areaIndex (2,4,7),true,(88433/500000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 428, 8, 24, 9, 23, 398],⟨areaIndex (5,7,8),true,(10161/100000)⟩⟩, .regular ⟨.polynomial 43,[446, 405, 18, 41, 43, 410, 399],⟨areaIndex (1,8,9),true,(23427/125000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 5, 4],⟨areaIndex (0,1,3),true,(235371/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 431, 4],⟨areaIndex (0,1,8),true,(358489/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(358489/1000000)⟩, ⟨areaIndex (0,1,3),true,(235371/500000)⟩, ⟨areaIndex (1,8,9),true,(23427/125000)⟩,
   ⟨areaIndex (5,7,8),true,(10161/100000)⟩, ⟨areaIndex (2,4,7),true,(88433/500000)⟩, ⟨areaIndex (1,7,8),true,(64483/500000)⟩,
   ⟨areaIndex (1,3,7),true,(5773/31250)⟩, ⟨areaIndex (0,3,7),true,(149483/1000000)⟩, ⟨areaIndex (0,1,7),true,(136523/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(47831/250000)⟩, ⟨areaIndex (7,8,9),true,(13927/125000)⟩, ⟨areaIndex (1,5,7),true,(2212/15625)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 14,[16, 400, 408],⟨areaIndex (0,8,9),false,(537359/1000000)⟩⟩, .regular ⟨.polynomial 55,[433, 432, 11],⟨areaIndex (0,8,9),true,(37177/125000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 13, 38],⟨areaIndex (1,3,5),true,(529119/1000000)⟩⟩, .regular ⟨.polynomial 47,[428, 5, 411],⟨areaIndex (1,3,9),true,(46677/125000)⟩⟩,
   .regular ⟨.polynomial 48,[427, 15, 39],⟨areaIndex (1,4,5),true,(38993/100000)⟩⟩, .regular ⟨.polynomial 16,[9, 421, 40],⟨areaIndex (2,4,5),true,(106307/250000)⟩⟩,
   .regular ⟨.polynomial 49,[422, 34, 9],⟨areaIndex (2,5,8),true,(332637/1000000)⟩⟩, .regular ⟨.polynomial 18,[28],⟨areaIndex (1,2,5),true,(195647/500000)⟩⟩,
   .regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(11637/40000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(143693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[374, 38, 442, 27, 22, 32, 24],⟨areaIndex (3,5,7),true,(101449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[375, 39, 443, 28, 447, 5, 42],⟨areaIndex (4,5,7),true,(155531/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(155531/1000000)⟩, ⟨areaIndex (3,5,7),true,(101449/500000)⟩, ⟨areaIndex (2,3,4),false,(143693/250000)⟩,
   ⟨areaIndex (3,4,5),false,(11637/40000)⟩, ⟨areaIndex (1,2,5),true,(195647/500000)⟩, ⟨areaIndex (2,5,8),true,(332637/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(106307/250000)⟩, ⟨areaIndex (1,4,5),true,(38993/100000)⟩, ⟨areaIndex (1,3,9),true,(46677/125000)⟩,
   ⟨areaIndex (1,3,5),true,(529119/1000000)⟩, ⟨areaIndex (0,8,9),true,(37177/125000)⟩, ⟨areaIndex (0,8,9),false,(537359/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[412, 420, 10, 28, 461, 33, 439],⟨areaIndex (1,2,8),true,(205701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,3, true⟩,[12, 23, 444, 445, 417, 438, 9],⟨areaIndex (1,3,7),false,(49499/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[413, 433, 439, 1, 6, 390],⟨areaIndex (2,5,8),false,(305739/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[414, 434, 440, 2, 12, 37],⟨areaIndex (3,5,8),true,(6637/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[415, 435, 441, 3, 11, 10, 428],⟨areaIndex (4,5,8),true,(17731/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,7, false⟩,[416, 436, 442, 4, 440, 21, 41],⟨areaIndex (4,7,8),true,(7087/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[414, 6, 29, 441, 39, 439, 40],⟨areaIndex (2,3,7),true,(344159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[415, 7, 30, 442, 6, 436, 12],⟨areaIndex (2,7,8),true,(34537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[416, 8, 31, 443, 445, 430, 4],⟨areaIndex (3,7,8),true,(10069/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[11, 431, 438, 440, 13, 18, 16],⟨areaIndex (1,5,8),true,(412671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[398, 11, 438, 3, 14, 19],⟨areaIndex (1,5,7),true,(141787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[399, 12, 439, 4, 13, 14],⟨areaIndex (3,4,7),false,(408133/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(408133/1000000)⟩, ⟨areaIndex (1,5,7),true,(141787/1000000)⟩, ⟨areaIndex (1,5,8),true,(412671/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(10069/100000)⟩, ⟨areaIndex (2,7,8),true,(34537/250000)⟩, ⟨areaIndex (2,3,7),true,(344159/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(7087/62500)⟩, ⟨areaIndex (4,5,8),true,(17731/100000)⟩, ⟨areaIndex (3,5,8),true,(6637/40000)⟩,
   ⟨areaIndex (2,5,8),false,(305739/500000)⟩, ⟨areaIndex (1,3,7),false,(49499/100000)⟩, ⟨areaIndex (1,2,8),true,(205701/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 27, 4, 440, 445, 436, 434],⟨areaIndex (3,4,7),true,(123907/1000000)⟩⟩, .regular ⟨.polynomial 21,[457, 4],⟨areaIndex (0,2,3),true,(35027/50000)⟩⟩,
   .regular ⟨.polynomial 22,[458, 5],⟨areaIndex (0,3,9),true,(35027/50000)⟩⟩, .regular ⟨.polynomial 23,[6, 30],⟨areaIndex (2,3,5),true,(14183/20000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 453, 447],⟨areaIndex (1,2,3),true,(391701/1000000)⟩⟩, .regular ⟨.polynomial 50,[35, 6, 18],⟨areaIndex (1,3,5),true,(529421/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 446, 18],⟨areaIndex (2,4,5),true,(425397/1000000)⟩⟩, .regular ⟨.polynomial 29,[447, 11, 34],⟨areaIndex (2,5,8),true,(166379/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 448, 45, 13, 408],⟨areaIndex (0,2,7),true,(903/8000)⟩⟩, .regular ⟨.polynomial 6,[34, 452, 7, 458, 432],⟨areaIndex (0,3,8),true,(78479/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 446, 4, 455, 410],⟨areaIndex (1,3,4),true,(203017/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 454, 460, 7, 434],⟨areaIndex (3,5,8),true,(6639/40000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(6639/40000)⟩, ⟨areaIndex (1,3,4),true,(203017/1000000)⟩, ⟨areaIndex (0,3,8),true,(78479/500000)⟩,
   ⟨areaIndex (0,2,7),true,(903/8000)⟩, ⟨areaIndex (2,5,8),true,(166379/500000)⟩, ⟨areaIndex (2,4,5),true,(425397/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(529421/1000000)⟩, ⟨areaIndex (1,2,3),true,(391701/1000000)⟩, ⟨areaIndex (2,3,5),true,(14183/20000)⟩,
   ⟨areaIndex (0,3,9),true,(35027/50000)⟩, ⟨areaIndex (0,2,3),true,(35027/50000)⟩, ⟨areaIndex (3,4,7),true,(123907/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[483, 8, 48, 28, 434],⟨areaIndex (0,2,5),true,(54131/500000)⟩⟩, .regular ⟨.polynomial 35,[0, 449, 473, 9, 412],⟨areaIndex (0,3,5),true,(21087/200000)⟩⟩,
   .regular ⟨.polynomial 52,[30, 27, 8, 454, 414],⟨areaIndex (1,5,7),true,(141817/1000000)⟩⟩, .regular ⟨.polynomial 53,[471, 35, 37, 45, 470, 464, 443],⟨areaIndex (7,8,9),true,(55833/500000)⟩⟩,
   .regular ⟨.polynomial 54,[461, 18, 452, 27, 9, 465, 416],⟨areaIndex (1,4,8),true,(3833/20000)⟩⟩, .regular ⟨.polynomial 57,[46, 4, 473, 33, 41, 457, 26],⟨areaIndex (0,1,7),true,(34217/250000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 5, 474, 14, 8, 458, 27],⟨areaIndex (0,3,7),true,(149553/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 459, 18, 35, 466, 15, 418],⟨areaIndex (1,3,7),true,(184903/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[467, 12, 26, 36, 3, 460, 419],⟨areaIndex (1,7,8),true,(129181/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 33, 17, 468, 37, 20, 443],⟨areaIndex (2,4,7),true,(22137/125000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 478, 8, 26, 9, 25, 448],⟨areaIndex (5,7,8),true,(101647/1000000)⟩⟩, .regular ⟨.polynomial 43,[496, 455, 18, 45, 48, 460, 449],⟨areaIndex (1,8,9),true,(187829/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(187829/1000000)⟩, ⟨areaIndex (5,7,8),true,(101647/1000000)⟩, ⟨areaIndex (2,4,7),true,(22137/125000)⟩,
   ⟨areaIndex (1,7,8),true,(129181/1000000)⟩, ⟨areaIndex (1,3,7),true,(184903/1000000)⟩, ⟨areaIndex (0,3,7),true,(149553/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(34217/250000)⟩, ⟨areaIndex (1,4,8),true,(3833/20000)⟩, ⟨areaIndex (7,8,9),true,(55833/500000)⟩,
   ⟨areaIndex (1,5,7),true,(141817/1000000)⟩, ⟨areaIndex (0,3,5),true,(21087/200000)⟩, ⟨areaIndex (0,2,5),true,(54131/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 44,[6, 5, 4],⟨areaIndex (0,1,3),true,(117831/250000)⟩⟩, .regular ⟨.polynomial 45,[7, 481, 4],⟨areaIndex (0,1,8),true,(359049/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 450, 458],⟨areaIndex (0,8,9),false,(537229/1000000)⟩⟩, .regular ⟨.polynomial 55,[483, 482, 11],⟨areaIndex (0,8,9),true,(148833/500000)⟩⟩,
   .regular ⟨.polynomial 58,[38, 475, 28],⟨areaIndex (1,3,4),false,(810123/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 14, 42],⟨areaIndex (1,3,5),true,(264809/500000)⟩⟩,
   .regular ⟨.polynomial 47,[479, 6, 462],⟨areaIndex (1,3,9),true,(373829/1000000)⟩⟩, .regular ⟨.polynomial 48,[478, 16, 43],⟨areaIndex (1,4,5),true,(97587/250000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 472, 44],⟨areaIndex (2,4,5),true,(425627/1000000)⟩⟩, .regular ⟨.polynomial 49,[473, 37, 10],⟨areaIndex (2,5,8),true,(66559/200000)⟩⟩,
   .regular ⟨.polynomial 59,[37, 466, 18],⟨areaIndex (3,7,9),true,(76339/250000)⟩⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 8] ⟨areaIndex (0,1,9),true,(85247/500000)⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(85247/500000)⟩, ⟨areaIndex (3,7,9),true,(76339/250000)⟩, ⟨areaIndex (2,5,8),true,(66559/200000)⟩,
   ⟨areaIndex (2,4,5),true,(425627/1000000)⟩, ⟨areaIndex (1,4,5),true,(97587/250000)⟩, ⟨areaIndex (1,3,9),true,(373829/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(264809/500000)⟩, ⟨areaIndex (1,3,4),false,(810123/1000000)⟩, ⟨areaIndex (0,8,9),true,(148833/500000)⟩,
   ⟨areaIndex (0,8,9),false,(537229/1000000)⟩, ⟨areaIndex (0,1,8),true,(359049/1000000)⟩, ⟨areaIndex (0,1,3),true,(117831/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 18,[31],⟨areaIndex (1,2,5),true,(391701/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(574373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[426, 42, 494, 29, 24, 34, 26],⟨areaIndex (3,5,7),true,(101473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[427, 43, 495, 30, 499, 6, 46],⟨areaIndex (4,5,7),true,(15563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[464, 472, 12, 30, 513, 35, 491],⟨areaIndex (1,2,8),true,(4119/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[464, 484, 490, 0, 16, 39],⟨areaIndex (0,3,8),true,(39259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[465, 485, 491, 1, 12, 38],⟨areaIndex (3,5,8),true,(83001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[463, 3, 28, 490, 38, 488, 39],⟨areaIndex (2,3,7),true,(86063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[464, 4, 29, 491, 493, 478, 1],⟨areaIndex (3,7,8),true,(50349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[7, 479, 486, 488, 8, 15, 13],⟨areaIndex (1,5,8),true,(413117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[446, 7, 486, 2, 41, 9],⟨areaIndex (1,2,7),true,(188833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[447, 8, 487, 3, 10, 17],⟨areaIndex (1,5,7),true,(141949/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(141949/1000000)⟩, ⟨areaIndex (1,2,7),true,(188833/1000000)⟩, ⟨areaIndex (1,5,8),true,(413117/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(50349/500000)⟩, ⟨areaIndex (2,3,7),true,(86063/250000)⟩, ⟨areaIndex (3,5,8),true,(83001/500000)⟩,
   ⟨areaIndex (0,3,8),true,(39259/250000)⟩, ⟨areaIndex (1,2,8),true,(4119/20000)⟩, ⟨areaIndex (4,5,7),true,(15563/100000)⟩,
   ⟨areaIndex (3,5,7),true,(101473/500000)⟩, ⟨areaIndex (2,3,4),false,(574373/1000000)⟩, ⟨areaIndex (1,2,5),true,(391701/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[448, 9, 488, 4, 448],⟨areaIndex (3,5,7),false,(117437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[449, 6, 15, 492, 449],⟨areaIndex (3,5,8),false,(96241/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(96241/200000)⟩, ⟨areaIndex (3,5,7),false,(117437/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(117831/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(359049/1000000)⟩, ⟨areaIndex (0,1,9),true,(85247/500000)⟩, ⟨areaIndex (0,2,3),true,(35027/50000)⟩,
   ⟨areaIndex (0,3,7),true,(149553/1000000)⟩, ⟨areaIndex (0,3,8),true,(39259/250000)⟩, ⟨areaIndex (0,3,9),true,(35027/50000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(148833/500000)⟩,
   ⟨areaIndex (1,2,5),true,(391701/1000000)⟩, ⟨areaIndex (1,2,7),true,(188833/1000000)⟩, ⟨areaIndex (1,2,8),true,(4119/20000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(810123/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(373829/1000000)⟩, ⟨areaIndex (1,4,5),true,(97587/250000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(141949/1000000)⟩, ⟨areaIndex (1,5,8),true,(413117/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(86063/250000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(117437/250000)⟩,
   ⟨areaIndex (3,5,8),false,(96241/200000)⟩, ⟨areaIndex (3,7,8),true,(50349/500000)⟩, ⟨areaIndex (3,7,9),true,(76339/250000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmpStage0
