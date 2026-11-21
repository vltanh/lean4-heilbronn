module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(8172839571/12500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(88717/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20127814089/200000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,3,9) false false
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (8172839571/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation9 : Relation := .affine (0,2,3,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,7,8)

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,3,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,8,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,3,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,1,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,1,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,2,3) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,5) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,1,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 0 2 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 3 0 1 8 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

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
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 36, 20],⟨areaIndex (0,2,8),false,(713361/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 37, 11],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 35, 42, 38, 1],⟨areaIndex (0,3,7),true,(513/5000)⟩⟩, .regular ⟨.polynomial 3,[44, 35, 42, 0, 7],⟨areaIndex (0,2,7),true,(2941/31250)⟩⟩,
   .regular ⟨.polynomial 4,[40, 36, 39, 37, 2],⟨areaIndex (0,3,7),true,(7609/62500)⟩⟩, .regular ⟨.polynomial 5,[50, 24, 46, 34, 8],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 26, 47, 32, 9],⟨areaIndex (0,3,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 27, 33, 29, 10],⟨areaIndex (3,5,8),true,(76221/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 37, 18, 53, 39, 38, 12],⟨areaIndex (1,2,8),true,(31319/250000)⟩⟩, .regular ⟨.polynomial 9,[14, 2, 29],⟨areaIndex (0,2,8),false,(337987/500000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 43, 25],⟨areaIndex (0,2,8),true,(17507/62500)⟩⟩, .regular ⟨.polynomial 11,[6, 15, 43],⟨areaIndex (3,7,9),false,(572443/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(572443/1000000)⟩, ⟨areaIndex (0,2,8),true,(17507/62500)⟩, ⟨areaIndex (0,2,8),false,(337987/500000)⟩,
   ⟨areaIndex (1,2,8),true,(31319/250000)⟩, ⟨areaIndex (3,5,8),true,(76221/500000)⟩, ⟨areaIndex (0,3,8),true,(130387/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(7609/62500)⟩, ⟨areaIndex (0,2,7),true,(2941/31250)⟩,
   ⟨areaIndex (0,3,7),true,(513/5000)⟩, ⟨areaIndex (0,8,9),false,(601187/1000000)⟩, ⟨areaIndex (0,2,8),false,(713361/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 16, 22],⟨areaIndex (0,8,9),false,(2819/5000)⟩⟩, .regular ⟨.polynomial 13,[4, 39, 33],⟨areaIndex (1,2,3),true,(77819/250000)⟩⟩,
   .support 14 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [56, 1] ⟨areaIndex (0,1,9),true,(31309/250000)⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (1,2,5),true,(77819/250000)⟩⟩,
   .regular ⟨.polynomial 16,[30],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[40],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[23, 38, 11, 7, 52, 36, 32],⟨areaIndex (4,5,8),true,(23993/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[9, 34, 52, 15, 56, 41, 11],⟨areaIndex (3,5,7),true,(4599/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[10, 35, 53, 16, 54, 38, 1],⟨areaIndex (4,5,7),true,(122343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[25, 31, 52, 14, 66, 7, 50],⟨areaIndex (1,2,8),true,(85181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[9, 30, 54, 55, 15, 57],⟨areaIndex (0,3,7),true,(8499/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,1, true⟩,[26, 43, 49, 1, 30, 29],⟨areaIndex (0,1,8),false,(732117/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(732117/1000000)⟩, ⟨areaIndex (0,3,7),true,(8499/62500)⟩, ⟨areaIndex (1,2,8),true,(85181/500000)⟩,
   ⟨areaIndex (4,5,7),true,(122343/1000000)⟩, ⟨areaIndex (3,5,7),true,(4599/25000)⟩, ⟨areaIndex (4,5,8),true,(23993/200000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(77819/250000)⟩,
   ⟨areaIndex (0,1,9),true,(31309/250000)⟩, ⟨areaIndex (1,2,3),true,(77819/250000)⟩, ⟨areaIndex (0,8,9),false,(2819/5000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,2, true⟩,[27, 44, 50, 2, 69, 29],⟨areaIndex (0,2,8),false,(32293/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[28, 45, 51, 3, 10, 19, 29],⟨areaIndex (0,8,9),false,(545297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[29, 46, 52, 4, 10, 9],⟨areaIndex (2,5,8),false,(622201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[10, 7, 43, 48, 10],⟨areaIndex (3,5,7),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 37, 43, 44, 73, 71, 70],⟨areaIndex (0,1,7),true,(120801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[2, 38, 44, 45, 52, 43, 42],⟨areaIndex (3,4,7),true,(120801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[18, 38, 40, 42, 7, 65],⟨areaIndex (0,3,8),true,(3371/25000)⟩⟩, .regular ⟨.polynomial 18,[2, 8, 58],⟨areaIndex (0,1,3),true,(69957/200000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 65, 56],⟨areaIndex (0,1,8),true,(306801/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 59, 53],⟨areaIndex (1,2,3),true,(178181/500000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 59, 4],⟨areaIndex (1,3,4),true,(306801/1000000)⟩⟩, .regular ⟨.polynomial 22,[52, 51, 14],⟨areaIndex (2,4,5),true,(308343/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(308343/1000000)⟩, ⟨areaIndex (1,3,4),true,(306801/1000000)⟩, ⟨areaIndex (1,2,3),true,(178181/500000)⟩,
   ⟨areaIndex (0,1,8),true,(306801/1000000)⟩, ⟨areaIndex (0,1,3),true,(69957/200000)⟩, ⟨areaIndex (0,3,8),true,(3371/25000)⟩,
   ⟨areaIndex (3,4,7),true,(120801/1000000)⟩, ⟨areaIndex (0,1,7),true,(120801/1000000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩,
   ⟨areaIndex (2,5,8),false,(622201/1000000)⟩, ⟨areaIndex (0,8,9),false,(545297/1000000)⟩, ⟨areaIndex (0,2,8),false,(32293/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[77, 68, 30, 13, 40],⟨areaIndex (0,2,7),true,(6263/62500)⟩⟩, .regular ⟨.polynomial 4,[6, 69, 72, 70, 11],⟨areaIndex (0,3,7),true,(70679/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 54, 22, 59, 21],⟨areaIndex (1,2,7),true,(13229/100000)⟩⟩, .regular ⟨.polynomial 6,[7, 59, 80, 65, 42],⟨areaIndex (0,3,8),true,(139873/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[83, 62, 77, 24, 41],⟨areaIndex (0,2,5),true,(47209/500000)⟩⟩, .regular ⟨.polynomial 25,[0, 55, 75, 63, 23],⟨areaIndex (0,3,5),true,(1589/15625)⟩⟩,
   .regular ⟨.polynomial 26,[27, 61, 77, 71, 42],⟨areaIndex (0,2,9),true,(5411/50000)⟩⟩, .regular ⟨.polynomial 10,[6, 76, 58],⟨areaIndex (0,2,8),true,(4472/15625)⟩⟩,
   .regular ⟨.polynomial 11,[6, 48, 76],⟨areaIndex (3,7,9),false,(552829/1000000)⟩⟩, .support 14 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 19] ⟨areaIndex (0,1,9),true,(4477/31250)⟩,
   .regular ⟨.polynomial 15,[12],⟨areaIndex (1,2,5),true,(178181/500000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,3,4),false,(691657/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(691657/1000000)⟩, ⟨areaIndex (1,2,5),true,(178181/500000)⟩, ⟨areaIndex (0,1,9),true,(4477/31250)⟩,
   ⟨areaIndex (3,7,9),false,(552829/1000000)⟩, ⟨areaIndex (0,2,8),true,(4472/15625)⟩, ⟨areaIndex (0,2,9),true,(5411/50000)⟩,
   ⟨areaIndex (0,3,5),true,(1589/15625)⟩, ⟨areaIndex (0,2,5),true,(47209/500000)⟩, ⟨areaIndex (0,3,8),true,(139873/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(13229/100000)⟩, ⟨areaIndex (0,3,7),true,(70679/500000)⟩, ⟨areaIndex (0,2,7),true,(6263/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[24, 72, 81, 19, 86, 13, 61],⟨areaIndex (3,4,7),true,(121129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[54, 69, 9, 5, 83, 13, 63],⟨areaIndex (4,5,8),true,(126491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[25, 65, 83, 13, 84, 14, 0],⟨areaIndex (4,5,7),true,(32301/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[55, 61, 82, 11, 96, 17, 80],⟨areaIndex (1,2,8),true,(93171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[26, 60, 84, 85, 12, 87],⟨areaIndex (0,3,7),true,(17777/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[56, 73, 79, 1, 7, 10, 57],⟨areaIndex (0,8,9),false,(33907/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[57, 74, 80, 2, 7, 37],⟨areaIndex (2,5,8),false,(616159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[57, 72, 80, 16, 58, 7],⟨areaIndex (2,3,7),false,(610451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 68, 71, 76, 20, 70, 5],⟨areaIndex (4,5,8),true,(65661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 66, 72, 73, 102, 100, 24],⟨areaIndex (0,1,7),true,(12527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[13, 66, 68, 70, 5, 93],⟨areaIndex (0,3,8),true,(2198/15625)⟩⟩, .regular ⟨.polynomial 18,[1, 6, 86],⟨areaIndex (0,1,3),true,(180243/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(180243/500000)⟩, ⟨areaIndex (0,3,8),true,(2198/15625)⟩, ⟨areaIndex (0,1,7),true,(12527/100000)⟩,
   ⟨areaIndex (4,5,8),true,(65661/500000)⟩, ⟨areaIndex (2,3,7),false,(610451/1000000)⟩, ⟨areaIndex (2,5,8),false,(616159/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(33907/62500)⟩, ⟨areaIndex (0,3,7),true,(17777/125000)⟩, ⟨areaIndex (1,2,8),true,(93171/500000)⟩,
   ⟨areaIndex (4,5,7),true,(32301/250000)⟩, ⟨areaIndex (4,5,8),true,(126491/1000000)⟩, ⟨areaIndex (3,4,7),true,(121129/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[2, 93, 84],⟨areaIndex (0,1,8),true,(31127/100000)⟩⟩, .regular ⟨.polynomial 20,[9, 87, 81],⟨areaIndex (1,2,3),true,(186171/500000)⟩⟩,
   .regular ⟨.polynomial 21,[89, 87, 13],⟨areaIndex (1,3,4),true,(307129/1000000)⟩⟩, .regular ⟨.polynomial 22,[80, 79, 12],⟨areaIndex (2,4,5),true,(78801/250000)⟩⟩,
   .regular ⟨.polynomial 3,[105, 96, 21, 11, 68],⟨areaIndex (0,2,7),true,(50771/500000)⟩⟩, .regular ⟨.polynomial 4,[6, 97, 100, 98, 11],⟨areaIndex (0,3,7),true,(143083/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 82, 19, 87, 49],⟨areaIndex (1,2,7),true,(73899/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 87, 108, 93, 70],⟨areaIndex (0,3,8),true,(141307/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[109, 82, 26, 91, 51],⟨areaIndex (0,3,4),true,(51221/500000)⟩⟩, .regular ⟨.polynomial 24,[112, 91, 27, 22, 70],⟨areaIndex (0,2,5),true,(50891/500000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 84, 104, 92, 52],⟨areaIndex (0,3,5),true,(20529/200000)⟩⟩, .regular ⟨.polynomial 26,[25, 90, 106, 100, 71],⟨areaIndex (0,2,9),true,(55301/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(55301/500000)⟩, ⟨areaIndex (0,3,5),true,(20529/200000)⟩, ⟨areaIndex (0,2,5),true,(50891/500000)⟩,
   ⟨areaIndex (0,3,4),true,(51221/500000)⟩, ⟨areaIndex (0,3,8),true,(141307/1000000)⟩, ⟨areaIndex (1,2,7),true,(73899/500000)⟩,
   ⟨areaIndex (0,3,7),true,(143083/1000000)⟩, ⟨areaIndex (0,2,7),true,(50771/500000)⟩, ⟨areaIndex (2,4,5),true,(78801/250000)⟩,
   ⟨areaIndex (1,3,4),true,(307129/1000000)⟩, ⟨areaIndex (1,2,3),true,(186171/500000)⟩, ⟨areaIndex (0,1,8),true,(31127/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[14, 6, 99],⟨areaIndex (0,1,3),true,(361353/1000000)⟩⟩, .support 14 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 19] ⟨areaIndex (0,1,9),true,(73099/500000)⟩,
   .regular ⟨.polynomial 15,[12],⟨areaIndex (1,2,5),true,(186171/500000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,3,4),false,(171199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[52, 100, 109, 18, 7, 13, 89],⟨areaIndex (3,4,7),true,(121399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[52, 92, 110, 12, 6, 99, 69],⟨areaIndex (3,5,7),true,(313/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[53, 93, 111, 13, 112, 14, 21],⟨areaIndex (4,5,7),true,(131021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[83, 89, 110, 11, 124, 17, 108],⟨areaIndex (1,2,8),true,(96003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[26, 88, 112, 113, 12, 115],⟨areaIndex (0,3,7),true,(17899/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[84, 101, 107, 1, 8, 122],⟨areaIndex (0,3,8),true,(141423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[85, 102, 108, 2, 8, 10, 86],⟨areaIndex (0,8,9),false,(2709/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[86, 103, 109, 3, 8, 66],⟨areaIndex (2,5,8),false,(307009/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(307009/500000)⟩, ⟨areaIndex (0,8,9),false,(2709/5000)⟩, ⟨areaIndex (0,3,8),true,(141423/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(17899/125000)⟩, ⟨areaIndex (1,2,8),true,(96003/500000)⟩, ⟨areaIndex (4,5,7),true,(131021/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(313/1600)⟩, ⟨areaIndex (3,4,7),true,(121399/1000000)⟩, ⟨areaIndex (2,3,4),false,(171199/250000)⟩,
   ⟨areaIndex (1,2,5),true,(186171/500000)⟩, ⟨areaIndex (0,1,9),true,(73099/500000)⟩, ⟨areaIndex (0,1,3),true,(361353/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[86, 101, 109, 17, 87, 8],⟨areaIndex (2,3,7),false,(304549/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[68, 7, 101, 106, 126, 15],⟨areaIndex (0,2,7),true,(25617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 98, 101, 106, 22, 100, 7],⟨areaIndex (4,5,8),true,(33183/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 96, 102, 103, 132, 130, 26],⟨areaIndex (0,1,7),true,(126059/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 7, 115],⟨areaIndex (0,1,3),true,(362251/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 122, 113],⟨areaIndex (0,1,8),true,(312059/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 116, 110],⟨areaIndex (1,2,3),true,(189003/500000)⟩⟩, .regular ⟨.polynomial 21,[118, 116, 14],⟨areaIndex (1,3,4),true,(307399/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[109, 108, 13],⟨areaIndex (2,4,5),true,(317021/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 125, 128, 126, 10],⟨areaIndex (0,3,7),true,(717/5000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 110, 19, 115, 77],⟨areaIndex (1,2,7),true,(76647/500000)⟩⟩, .regular ⟨.polynomial 6,[6, 115, 136, 121, 98],⟨areaIndex (0,3,8),true,(141543/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(141543/1000000)⟩, ⟨areaIndex (1,2,7),true,(76647/500000)⟩, ⟨areaIndex (0,3,7),true,(717/5000)⟩,
   ⟨areaIndex (2,4,5),true,(317021/1000000)⟩, ⟨areaIndex (1,3,4),true,(307399/1000000)⟩, ⟨areaIndex (1,2,3),true,(189003/500000)⟩,
   ⟨areaIndex (0,1,8),true,(312059/1000000)⟩, ⟨areaIndex (0,1,3),true,(362251/1000000)⟩, ⟨areaIndex (0,1,7),true,(126059/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(33183/250000)⟩, ⟨areaIndex (0,2,7),true,(25617/250000)⟩, ⟨areaIndex (2,3,7),false,(304549/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[137, 110, 25, 119, 79],⟨areaIndex (0,3,4),true,(51367/500000)⟩⟩, .regular ⟨.polynomial 24,[140, 119, 26, 22, 98],⟨areaIndex (0,2,5),true,(5189/50000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 112, 132, 120, 80],⟨areaIndex (0,3,5),true,(102903/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 118, 134, 128, 99],⟨areaIndex (0,2,9),true,(110989/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[122, 133, 1, 115, 2, 112, 105],⟨areaIndex (5,7,8),true,(5821/62500)⟩⟩, .regular ⟨.polynomial 28,[13, 7, 128],⟨areaIndex (0,1,3),true,(362459/1000000)⟩⟩,
   .support 14 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 19] ⟨areaIndex (0,1,9),true,(73393/500000)⟩, .regular ⟨.polynomial 15,[12],⟨areaIndex (1,2,5),true,(189003/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11],⟨areaIndex (2,3,4),false,(682979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[81, 129, 138, 17, 8, 13, 118],⟨areaIndex (3,4,7),true,(121471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[81, 121, 139, 20, 7, 128, 98],⟨areaIndex (3,5,7),true,(48969/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[82, 122, 140, 21, 141, 14, 20],⟨areaIndex (4,5,7),true,(131561/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(131561/1000000)⟩, ⟨areaIndex (3,5,7),true,(48969/250000)⟩, ⟨areaIndex (3,4,7),true,(121471/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(682979/1000000)⟩, ⟨areaIndex (1,2,5),true,(189003/500000)⟩, ⟨areaIndex (0,1,9),true,(73393/500000)⟩,
   ⟨areaIndex (0,1,3),true,(362459/1000000)⟩, ⟨areaIndex (5,7,8),true,(5821/62500)⟩, ⟨areaIndex (0,2,9),true,(110989/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(102903/1000000)⟩, ⟨areaIndex (0,2,5),true,(5189/50000)⟩, ⟨areaIndex (0,3,4),true,(51367/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[112, 118, 139, 12, 153, 17, 137],⟨areaIndex (1,2,8),true,(194013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[26, 117, 141, 142, 13, 144],⟨areaIndex (0,3,7),true,(143421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[113, 130, 136, 1, 8, 151],⟨areaIndex (0,3,8),true,(141571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[114, 131, 137, 2, 8, 11, 115],⟨areaIndex (0,8,9),false,(541669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[115, 132, 138, 3, 8, 95],⟨areaIndex (2,5,8),false,(613259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[115, 130, 138, 18, 116, 8],⟨areaIndex (2,3,7),false,(304337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[97, 7, 130, 135, 155, 16],⟨areaIndex (0,2,7),true,(103083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 127, 130, 135, 22, 129, 7],⟨areaIndex (4,5,8),true,(416/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 15, 131, 132, 161, 159, 26],⟨areaIndex (0,1,7),true,(6311/50000)⟩⟩, .regular ⟨.polynomial 18,[0, 7, 144],⟨areaIndex (0,1,3),true,(362641/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 151, 142],⟨areaIndex (0,1,8),true,(15611/50000)⟩⟩, .regular ⟨.polynomial 20,[10, 145, 139],⟨areaIndex (1,2,3),true,(380013/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(380013/1000000)⟩, ⟨areaIndex (0,1,8),true,(15611/50000)⟩, ⟨areaIndex (0,1,3),true,(362641/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(6311/50000)⟩, ⟨areaIndex (4,5,8),true,(416/3125)⟩, ⟨areaIndex (0,2,7),true,(103083/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(304337/500000)⟩, ⟨areaIndex (2,5,8),false,(613259/1000000)⟩, ⟨areaIndex (0,8,9),false,(541669/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(141571/1000000)⟩, ⟨areaIndex (0,3,7),true,(143421/1000000)⟩, ⟨areaIndex (1,2,8),true,(194013/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[147, 145, 14],⟨areaIndex (1,3,4),true,(307471/1000000)⟩⟩, .regular ⟨.polynomial 22,[138, 137, 13],⟨areaIndex (2,4,5),true,(317561/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 154, 157, 155, 10],⟨areaIndex (0,3,7),true,(7173/50000)⟩⟩, .regular ⟨.polynomial 23,[3, 139, 19, 144, 106],⟨areaIndex (1,2,7),true,(77621/500000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 144, 165, 150, 127],⟨areaIndex (0,3,8),true,(28319/200000)⟩⟩, .regular ⟨.polynomial 27,[166, 139, 26, 148, 108],⟨areaIndex (0,3,4),true,(102813/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[169, 148, 27, 22, 127],⟨areaIndex (0,2,5),true,(52233/500000)⟩⟩, .regular ⟨.polynomial 25,[0, 141, 161, 149, 109],⟨areaIndex (0,3,5),true,(6437/62500)⟩⟩,
   .regular ⟨.polynomial 26,[25, 147, 163, 157, 128],⟨areaIndex (0,2,9),true,(111067/1000000)⟩⟩, .regular ⟨.polynomial 29,[151, 162, 1, 144, 2, 141, 134],⟨areaIndex (5,7,8),true,(2913/31250)⟩⟩,
   .regular ⟨.polynomial 28,[13, 7, 157],⟨areaIndex (0,1,3),true,(9067/25000)⟩⟩, .support 14 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 19] ⟨areaIndex (0,1,9),true,(73451/500000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(73451/500000)⟩, ⟨areaIndex (0,1,3),true,(9067/25000)⟩, ⟨areaIndex (5,7,8),true,(2913/31250)⟩,
   ⟨areaIndex (0,2,9),true,(111067/1000000)⟩, ⟨areaIndex (0,3,5),true,(6437/62500)⟩, ⟨areaIndex (0,2,5),true,(52233/500000)⟩,
   ⟨areaIndex (0,3,4),true,(102813/1000000)⟩, ⟨areaIndex (0,3,8),true,(28319/200000)⟩, ⟨areaIndex (1,2,7),true,(77621/500000)⟩,
   ⟨areaIndex (0,3,7),true,(7173/50000)⟩, ⟨areaIndex (2,4,5),true,(317561/1000000)⟩, ⟨areaIndex (1,3,4),true,(307471/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[12],⟨areaIndex (1,2,5),true,(380013/1000000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,3,4),false,(682439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[110, 158, 167, 17, 8, 13, 147],⟨areaIndex (3,4,7),true,(12149/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[110, 150, 168, 20, 7, 157, 127],⟨areaIndex (3,5,7),true,(97993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[111, 151, 169, 21, 170, 14, 20],⟨areaIndex (4,5,7),true,(65869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[141, 147, 168, 12, 182, 17, 166],⟨areaIndex (1,2,8),true,(7789/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[26, 146, 170, 171, 13, 173],⟨areaIndex (0,3,7),true,(17933/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[142, 159, 165, 1, 8, 180],⟨areaIndex (0,3,8),true,(141601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[143, 160, 166, 2, 8, 11, 144],⟨areaIndex (0,8,9),false,(541643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[144, 161, 167, 3, 8, 124],⟨areaIndex (2,5,8),false,(61299/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[144, 159, 167, 18, 145, 8],⟨areaIndex (2,3,7),false,(304269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[126, 7, 159, 164, 184, 16],⟨areaIndex (0,2,7),true,(51647/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(51647/500000)⟩, ⟨areaIndex (2,3,7),false,(304269/500000)⟩, ⟨areaIndex (2,5,8),false,(61299/100000)⟩,
   ⟨areaIndex (0,8,9),false,(541643/1000000)⟩, ⟨areaIndex (0,3,8),true,(141601/1000000)⟩, ⟨areaIndex (0,3,7),true,(17933/125000)⟩,
   ⟨areaIndex (1,2,8),true,(7789/40000)⟩, ⟨areaIndex (4,5,7),true,(65869/500000)⟩, ⟨areaIndex (3,5,7),true,(97993/500000)⟩,
   ⟨areaIndex (3,4,7),true,(12149/100000)⟩, ⟨areaIndex (2,3,4),false,(682439/1000000)⟩, ⟨areaIndex (1,2,5),true,(380013/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 156, 159, 164, 22, 158, 7],⟨areaIndex (4,5,8),true,(66619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 15, 160, 161, 190, 188, 26],⟨areaIndex (0,1,7),true,(126259/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 7, 173],⟨areaIndex (0,1,3),true,(362723/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 180, 171],⟨areaIndex (0,1,8),true,(312259/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 174, 168],⟨areaIndex (1,2,3),true,(15229/40000)⟩⟩, .regular ⟨.polynomial 21,[176, 174, 14],⟨areaIndex (1,3,4),true,(30749/100000)⟩⟩,
   .regular ⟨.polynomial 22,[167, 166, 13],⟨areaIndex (2,4,5),true,(158869/500000)⟩⟩, .regular ⟨.polynomial 4,[11, 183, 186, 184, 10],⟨areaIndex (0,3,7),true,(8967/62500)⟩⟩,
   .regular ⟨.polynomial 23,[3, 168, 19, 173, 135],⟨areaIndex (1,2,7),true,(38983/250000)⟩⟩, .regular ⟨.polynomial 6,[6, 173, 194, 179, 156],⟨areaIndex (0,3,8),true,(70803/500000)⟩⟩,
   .regular ⟨.polynomial 27,[195, 168, 26, 177, 137],⟨areaIndex (0,3,4),true,(2571/25000)⟩⟩, .regular ⟨.polynomial 24,[198, 177, 27, 22, 156],⟨areaIndex (0,2,5),true,(104709/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(104709/1000000)⟩, ⟨areaIndex (0,3,4),true,(2571/25000)⟩, ⟨areaIndex (0,3,8),true,(70803/500000)⟩,
   ⟨areaIndex (1,2,7),true,(38983/250000)⟩, ⟨areaIndex (0,3,7),true,(8967/62500)⟩, ⟨areaIndex (2,4,5),true,(158869/500000)⟩,
   ⟨areaIndex (1,3,4),true,(30749/100000)⟩, ⟨areaIndex (1,2,3),true,(15229/40000)⟩, ⟨areaIndex (0,1,8),true,(312259/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(362723/1000000)⟩, ⟨areaIndex (0,1,7),true,(126259/1000000)⟩, ⟨areaIndex (4,5,8),true,(66619/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[0, 170, 190, 178, 138],⟨areaIndex (0,3,5),true,(103023/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 176, 192, 186, 157],⟨areaIndex (0,2,9),true,(55541/500000)⟩⟩,
   .regular ⟨.polynomial 29,[180, 191, 1, 173, 2, 170, 163],⟨areaIndex (5,7,8),true,(18649/200000)⟩⟩, .regular ⟨.polynomial 28,[13, 7, 186],⟨areaIndex (0,1,3),true,(362731/1000000)⟩⟩,
   .support 14 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 19] ⟨areaIndex (0,1,9),true,(9183/62500)⟩, .regular ⟨.polynomial 15,[12],⟨areaIndex (1,2,5),true,(15229/40000)⟩⟩,
   .regular ⟨.polynomial 17,[11],⟨areaIndex (2,3,4),false,(341131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[139, 187, 196, 17, 8, 13, 176],⟨areaIndex (3,4,7),true,(15187/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[139, 179, 197, 20, 7, 186, 156],⟨areaIndex (3,5,7),true,(196023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[140, 180, 198, 21, 199, 14, 20],⟨areaIndex (4,5,7),true,(32949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[170, 176, 197, 12, 211, 17, 195],⟨areaIndex (1,2,8),true,(194977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[26, 175, 199, 200, 13, 202],⟨areaIndex (0,3,7),true,(143473/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(143473/1000000)⟩, ⟨areaIndex (1,2,8),true,(194977/1000000)⟩, ⟨areaIndex (4,5,7),true,(32949/250000)⟩,
   ⟨areaIndex (3,5,7),true,(196023/1000000)⟩, ⟨areaIndex (3,4,7),true,(15187/125000)⟩, ⟨areaIndex (2,3,4),false,(341131/500000)⟩,
   ⟨areaIndex (1,2,5),true,(15229/40000)⟩, ⟨areaIndex (0,1,9),true,(9183/62500)⟩, ⟨areaIndex (0,1,3),true,(362731/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(18649/200000)⟩, ⟨areaIndex (0,2,9),true,(55541/500000)⟩, ⟨areaIndex (0,3,5),true,(103023/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[171, 188, 194, 1, 8, 209],⟨areaIndex (0,3,8),true,(17701/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[172, 189, 195, 2, 8, 11, 173],⟨areaIndex (0,8,9),false,(541637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[173, 190, 196, 3, 8, 153],⟨areaIndex (2,5,8),false,(122579/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[173, 188, 196, 18, 174, 8],⟨areaIndex (2,3,7),false,(152123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[155, 7, 188, 193, 213, 16],⟨areaIndex (0,2,7),true,(103369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 185, 188, 193, 22, 187, 7],⟨areaIndex (4,5,8),true,(133277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 15, 189, 190, 219, 217, 26],⟨areaIndex (0,1,7),true,(12627/100000)⟩⟩, .regular ⟨.polynomial 18,[0, 7, 202],⟨areaIndex (0,1,3),true,(362743/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 209, 200],⟨areaIndex (0,1,8),true,(31227/100000)⟩⟩, .regular ⟨.polynomial 20,[10, 203, 197],⟨areaIndex (1,2,3),true,(380977/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[205, 203, 14],⟨areaIndex (1,3,4),true,(38437/125000)⟩⟩, .regular ⟨.polynomial 22,[196, 195, 13],⟨areaIndex (2,4,5),true,(79449/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(79449/250000)⟩, ⟨areaIndex (1,3,4),true,(38437/125000)⟩, ⟨areaIndex (1,2,3),true,(380977/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(31227/100000)⟩, ⟨areaIndex (0,1,3),true,(362743/1000000)⟩, ⟨areaIndex (0,1,7),true,(12627/100000)⟩,
   ⟨areaIndex (4,5,8),true,(133277/1000000)⟩, ⟨areaIndex (0,2,7),true,(103369/1000000)⟩, ⟨areaIndex (2,3,7),false,(152123/250000)⟩,
   ⟨areaIndex (2,5,8),false,(122579/200000)⟩, ⟨areaIndex (0,8,9),false,(541637/1000000)⟩, ⟨areaIndex (0,3,8),true,(17701/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 4,[11, 212, 215, 213, 10],⟨areaIndex (0,3,7),true,(5739/40000)⟩⟩, .regular ⟨.polynomial 23,[3, 197, 19, 202, 164],⟨areaIndex (1,2,7),true,(156177/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 202, 223, 208, 185],⟨areaIndex (0,3,8),true,(141609/1000000)⟩⟩, .regular ⟨.polynomial 27,[224, 197, 26, 206, 166],⟨areaIndex (0,3,4),true,(2057/20000)⟩⟩,
   .regular ⟨.polynomial 24,[227, 206, 27, 22, 185],⟨areaIndex (0,2,5),true,(20959/200000)⟩⟩, .regular ⟨.polynomial 25,[0, 199, 219, 207, 167],⟨areaIndex (0,3,5),true,(51517/500000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 205, 221, 215, 186],⟨areaIndex (0,2,9),true,(55543/500000)⟩⟩, .regular ⟨.polynomial 29,[209, 220, 1, 202, 2, 199, 192],⟨areaIndex (5,7,8),true,(18651/200000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 192, 220],⟨areaIndex (3,7,9),false,(68839/125000)⟩⟩, .support 14 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 19] ⟨areaIndex (0,1,9),true,(29387/200000)⟩,
   .regular ⟨.polynomial 15,[12],⟨areaIndex (1,2,5),true,(380977/1000000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,3,4),false,(170551/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(170551/250000)⟩, ⟨areaIndex (1,2,5),true,(380977/1000000)⟩, ⟨areaIndex (0,1,9),true,(29387/200000)⟩,
   ⟨areaIndex (3,7,9),false,(68839/125000)⟩, ⟨areaIndex (5,7,8),true,(18651/200000)⟩, ⟨areaIndex (0,2,9),true,(55543/500000)⟩,
   ⟨areaIndex (0,3,5),true,(51517/500000)⟩, ⟨areaIndex (0,2,5),true,(20959/200000)⟩, ⟨areaIndex (0,3,4),true,(2057/20000)⟩,
   ⟨areaIndex (0,3,8),true,(141609/1000000)⟩, ⟨areaIndex (1,2,7),true,(156177/1000000)⟩, ⟨areaIndex (0,3,7),true,(5739/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[168, 216, 225, 17, 8, 13, 205],⟨areaIndex (3,4,7),true,(60749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[168, 208, 226, 20, 7, 215, 185],⟨areaIndex (3,5,7),true,(196037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[169, 209, 227, 21, 228, 14, 20],⟨areaIndex (4,5,7),true,(26363/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[199, 205, 226, 12, 240, 17, 224],⟨areaIndex (1,2,8),true,(97533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[199, 216, 222, 0, 6, 9, 200],⟨areaIndex (0,8,9),false,(135409/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[200, 217, 223, 1, 6, 180],⟨areaIndex (2,5,8),false,(612861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[200, 215, 223, 16, 201, 6],⟨areaIndex (2,3,7),false,(608477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[182, 5, 215, 220, 240, 14],⟨areaIndex (0,2,7),true,(20679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 212, 215, 220, 20, 214, 5],⟨areaIndex (4,5,8),true,(13329/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 13, 216, 217, 246, 244, 24],⟨areaIndex (0,1,7),true,(126273/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 21, 229],⟨areaIndex (0,1,3),true,(90687/250000)⟩⟩, .regular ⟨.polynomial 19,[1, 236, 227],⟨areaIndex (0,1,8),true,(312273/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(312273/1000000)⟩, ⟨areaIndex (0,1,3),true,(90687/250000)⟩, ⟨areaIndex (0,1,7),true,(126273/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(13329/100000)⟩, ⟨areaIndex (0,2,7),true,(20679/200000)⟩, ⟨areaIndex (2,3,7),false,(608477/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(612861/1000000)⟩, ⟨areaIndex (0,8,9),false,(135409/250000)⟩, ⟨areaIndex (1,2,8),true,(97533/500000)⟩,
   ⟨areaIndex (4,5,7),true,(26363/200000)⟩, ⟨areaIndex (3,5,7),true,(196037/1000000)⟩, ⟨areaIndex (3,4,7),true,(60749/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[8, 230, 224],⟨areaIndex (1,2,3),true,(190533/500000)⟩⟩, .regular ⟨.polynomial 21,[232, 230, 12],⟨areaIndex (1,3,4),true,(153749/500000)⟩⟩,
   .regular ⟨.polynomial 22,[223, 222, 11],⟨areaIndex (2,4,5),true,(63563/200000)⟩⟩, .regular ⟨.polynomial 23,[2, 223, 16, 228, 190],⟨areaIndex (1,2,7),true,(19533/125000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 228, 249, 234, 211],⟨areaIndex (0,3,8),true,(14161/100000)⟩⟩, .regular ⟨.polynomial 27,[250, 223, 23, 232, 192],⟨areaIndex (0,3,4),true,(102853/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[253, 232, 24, 19, 211],⟨areaIndex (0,2,5),true,(4193/40000)⟩⟩, .regular ⟨.polynomial 25,[0, 225, 245, 233, 193],⟨areaIndex (0,3,5),true,(51519/500000)⟩⟩,
   .regular ⟨.polynomial 29,[234, 245, 0, 227, 1, 224, 217],⟨areaIndex (5,7,8),true,(46629/500000)⟩⟩, .support 14 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 16] ⟨areaIndex (0,1,9),true,(146937/1000000)⟩,
   .regular ⟨.polynomial 15,[9],⟨areaIndex (1,2,5),true,(190533/500000)⟩⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (2,3,4),false,(136437/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(136437/200000)⟩, ⟨areaIndex (1,2,5),true,(190533/500000)⟩, ⟨areaIndex (0,1,9),true,(146937/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(46629/500000)⟩, ⟨areaIndex (0,3,5),true,(51519/500000)⟩, ⟨areaIndex (0,2,5),true,(4193/40000)⟩,
   ⟨areaIndex (0,3,4),true,(102853/1000000)⟩, ⟨areaIndex (0,3,8),true,(14161/100000)⟩, ⟨areaIndex (1,2,7),true,(19533/125000)⟩,
   ⟨areaIndex (2,4,5),true,(63563/200000)⟩, ⟨areaIndex (1,3,4),true,(153749/500000)⟩, ⟨areaIndex (1,2,3),true,(190533/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[192, 240, 249, 14, 6, 10, 229],⟨areaIndex (3,4,7),true,(121499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[192, 232, 250, 17, 5, 239, 209],⟨areaIndex (3,5,7),true,(98021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[193, 233, 251, 18, 252, 11, 17],⟨areaIndex (4,5,7),true,(65911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[223, 229, 250, 10, 264, 14, 248],⟨areaIndex (1,2,8),true,(97549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[223, 240, 246, 0, 5, 203],⟨areaIndex (2,5,8),false,(612849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[223, 238, 246, 13, 224, 5],⟨areaIndex (2,3,7),false,(76059/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[205, 4, 238, 243, 263, 11],⟨areaIndex (0,2,7),true,(25851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 235, 238, 243, 16, 237, 4],⟨areaIndex (4,5,8),true,(66647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 11, 239, 240, 269, 267, 20],⟨areaIndex (0,1,7),true,(63137/500000)⟩⟩, .regular ⟨.polynomial 19,[0, 258, 249],⟨areaIndex (0,1,8),true,(156137/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 252, 246],⟨areaIndex (1,2,3),true,(190549/500000)⟩⟩, .regular ⟨.polynomial 21,[254, 252, 10],⟨areaIndex (1,3,4),true,(307499/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(307499/1000000)⟩, ⟨areaIndex (1,2,3),true,(190549/500000)⟩, ⟨areaIndex (0,1,8),true,(156137/500000)⟩,
   ⟨areaIndex (0,1,7),true,(63137/500000)⟩, ⟨areaIndex (4,5,8),true,(66647/500000)⟩, ⟨areaIndex (0,2,7),true,(25851/250000)⟩,
   ⟨areaIndex (2,3,7),false,(76059/125000)⟩, ⟨areaIndex (2,5,8),false,(612849/1000000)⟩, ⟨areaIndex (1,2,8),true,(97549/500000)⟩,
   ⟨areaIndex (4,5,7),true,(65911/500000)⟩, ⟨areaIndex (3,5,7),true,(98021/500000)⟩, ⟨areaIndex (3,4,7),true,(121499/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[245, 244, 9],⟨areaIndex (2,4,5),true,(158911/500000)⟩⟩, .regular ⟨.polynomial 23,[2, 245, 14, 250, 212],⟨areaIndex (1,2,7),true,(78147/500000)⟩⟩,
   .regular ⟨.polynomial 24,[273, 252, 18, 15, 231],⟨areaIndex (0,2,5),true,(26209/250000)⟩⟩, .regular ⟨.polynomial 25,[0, 245, 265, 253, 213],⟨areaIndex (0,3,5),true,(103039/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[254, 265, 0, 247, 1, 244, 237],⟨areaIndex (5,7,8),true,(93259/1000000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (1,2,5),true,(190549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[209, 249, 267, 11, 2, 256, 226],⟨areaIndex (3,5,7),true,(196043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[210, 250, 268, 12, 269, 6, 11],⟨areaIndex (4,5,7),true,(8239/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[240, 246, 267, 27, 281, 9, 265],⟨areaIndex (1,2,8),true,(195109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[240, 257, 263, 0, 3, 220],⟨areaIndex (2,5,8),false,(122569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[240, 255, 263, 8, 281, 7, 272],⟨areaIndex (0,5,7),true,(47209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[222, 4, 255, 260, 280, 8],⟨areaIndex (0,2,7),true,(6463/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(6463/62500)⟩, ⟨areaIndex (0,5,7),true,(47209/500000)⟩, ⟨areaIndex (2,5,8),false,(122569/200000)⟩,
   ⟨areaIndex (1,2,8),true,(195109/1000000)⟩, ⟨areaIndex (4,5,7),true,(8239/62500)⟩, ⟨areaIndex (3,5,7),true,(196043/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(190549/500000)⟩, ⟨areaIndex (5,7,8),true,(93259/1000000)⟩, ⟨areaIndex (0,3,5),true,(103039/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(26209/250000)⟩, ⟨areaIndex (1,2,7),true,(78147/500000)⟩, ⟨areaIndex (2,4,5),true,(158911/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[223, 5, 256, 261, 6, 268],⟨areaIndex (1,5,7),true,(25571/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 8, 256, 257, 286, 284, 15],⟨areaIndex (0,1,7),true,(5051/40000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 275, 266],⟨areaIndex (0,1,8),true,(12491/40000)⟩⟩, .regular ⟨.polynomial 20,[6, 269, 263],⟨areaIndex (1,2,3),true,(381109/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[261, 260, 8],⟨areaIndex (2,4,5),true,(4966/15625)⟩⟩, .regular ⟨.polynomial 23,[1, 261, 11, 266, 228],⟨areaIndex (1,2,7),true,(31261/200000)⟩⟩,
   .regular ⟨.polynomial 24,[289, 268, 14, 12, 247],⟨areaIndex (0,2,5),true,(2621/25000)⟩⟩, .regular ⟨.polynomial 25,[0, 261, 281, 269, 229],⟨areaIndex (0,3,5),true,(322/3125)⟩⟩,
   .regular ⟨.polynomial 30,[5, 267, 279, 4, 34, 268, 253],⟨areaIndex (1,8,9),true,(165713/1000000)⟩⟩, .regular ⟨.polynomial 29,[271, 282, 1, 264, 2, 261, 254],⟨areaIndex (5,7,8),true,(4663/50000)⟩⟩,
   .regular ⟨.polynomial 31,[276, 1, 260],⟨areaIndex (1,3,9),true,(351713/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 275, 1],⟨areaIndex (1,5,8),true,(62823/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(62823/200000)⟩, ⟨areaIndex (1,3,9),true,(351713/1000000)⟩, ⟨areaIndex (5,7,8),true,(4663/50000)⟩,
   ⟨areaIndex (1,8,9),true,(165713/1000000)⟩, ⟨areaIndex (0,3,5),true,(322/3125)⟩, ⟨areaIndex (0,2,5),true,(2621/25000)⟩,
   ⟨areaIndex (1,2,7),true,(31261/200000)⟩, ⟨areaIndex (2,4,5),true,(4966/15625)⟩, ⟨areaIndex (1,2,3),true,(381109/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12491/40000)⟩, ⟨areaIndex (0,1,7),true,(5051/40000)⟩, ⟨areaIndex (1,5,7),true,(25571/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[268, 267, 2],⟨areaIndex (2,5,8),true,(13963/50000)⟩⟩, .regular ⟨.polynomial 15,[9],⟨areaIndex (1,2,5),true,(381109/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9],⟨areaIndex (2,3,4),false,(10659/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[230, 270, 288, 15, 7, 277, 247],⟨areaIndex (3,5,7),true,(49011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[260, 266, 287, 47, 301, 12, 285],⟨areaIndex (1,2,8),true,(195113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[259, 274, 282, 11, 260, 2],⟨areaIndex (2,3,7),false,(608469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[241, 2, 274, 279, 14, 4],⟨areaIndex (1,2,7),true,(156309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[242, 251, 6, 279, 242],⟨areaIndex (3,5,8),false,(26737/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,3, true⟩,[71, 268, 270, 272, 2, 279],⟨areaIndex (2,3,8),false,(387257/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(387257/1000000)⟩, ⟨areaIndex (3,5,8),false,(26737/50000)⟩, ⟨areaIndex (1,2,7),true,(156309/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(608469/1000000)⟩, ⟨areaIndex (1,2,8),true,(195113/1000000)⟩, ⟨areaIndex (3,5,7),true,(49011/250000)⟩,
   ⟨areaIndex (2,3,4),false,(10659/15625)⟩, ⟨areaIndex (1,2,5),true,(381109/1000000)⟩, ⟨areaIndex (2,5,8),true,(13963/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(12491/40000)⟩,
   ⟨areaIndex (0,3,7),true,(5739/40000)⟩, ⟨areaIndex (0,3,8),true,(14161/100000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,7),true,(47209/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(381109/1000000)⟩, ⟨areaIndex (1,2,7),true,(156309/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(195113/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(307499/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(351713/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(62823/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,3,4),false,(10659/15625)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),false,(387257/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (3,5,8),false,(26737/50000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmStage0
