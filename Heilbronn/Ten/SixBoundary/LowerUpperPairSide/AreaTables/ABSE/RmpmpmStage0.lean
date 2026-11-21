module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(212338999/250000000)⟩, ⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,8),false,(378767130667/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (0,1,2),false,(8172839571/12500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(88717/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212338999/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 9 1 2 3 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 5 0 3 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,1,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,2,3,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,2,7,9)

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (1,2,3,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,1,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,1,9) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (0,2,9) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,9) 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (1,2,3) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 3 0 1 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 9 0 2 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 5 1 3 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,1,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,5,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 41, 23],⟨areaIndex (0,3,7),false,(527361/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 21, 43, 24, 3],⟨areaIndex (0,2,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 24, 45, 30, 6],⟨areaIndex (0,3,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 3,[33, 25, 31, 27, 7],⟨areaIndex (3,5,8),true,(76221/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 18, 38, 27, 3],⟨areaIndex (2,7,9),true,(98789/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 38, 27, 49, 33, 45, 10],⟨areaIndex (1,2,8),true,(19777/200000)⟩⟩,
   .regular ⟨.polynomial 6,[20, 48, 40, 30, 44, 26, 6],⟨areaIndex (0,3,7),true,(137087/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 0, 36],⟨areaIndex (0,1,3),true,(323087/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 5, 30],⟨areaIndex (0,2,8),false,(337987/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 43, 4],⟨areaIndex (0,2,9),true,(3569/12500)⟩⟩,
   .regular ⟨.polynomial 10,[4, 38, 32],⟨areaIndex (1,2,3),true,(56977/200000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (1,2,5),true,(56977/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(56977/200000)⟩, ⟨areaIndex (1,2,3),true,(56977/200000)⟩, ⟨areaIndex (0,2,9),true,(3569/12500)⟩,
   ⟨areaIndex (0,2,8),false,(337987/500000)⟩, ⟨areaIndex (0,1,3),true,(323087/1000000)⟩, ⟨areaIndex (0,3,7),true,(137087/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(19777/200000)⟩, ⟨areaIndex (2,7,9),true,(98789/1000000)⟩, ⟨areaIndex (3,5,8),true,(76221/500000)⟩,
   ⟨areaIndex (0,3,8),true,(130387/1000000)⟩, ⟨areaIndex (0,2,7),true,(93731/1000000)⟩, ⟨areaIndex (0,3,7),false,(527361/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[28],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 13,[38],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[22, 41, 49, 60, 4, 45, 31],⟨areaIndex (2,7,9),true,(23327/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[6, 33, 50, 13, 54, 39, 11],⟨areaIndex (3,5,7),true,(183927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[22, 1, 50, 14, 21, 17],⟨areaIndex (3,7,9),false,(641629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[22, 30, 50, 14, 66, 6, 48],⟨areaIndex (1,2,8),true,(115669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,1, true⟩,[22, 40, 46, 0, 28, 27],⟨areaIndex (0,1,8),false,(732117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,2, true⟩,[23, 41, 47, 1, 68, 26],⟨areaIndex (0,2,8),false,(32293/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[24, 42, 48, 2, 12, 63],⟨areaIndex (0,3,8),true,(27259/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[25, 43, 49, 3, 9, 8],⟨areaIndex (2,5,8),false,(312869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[9, 6, 42, 45, 65, 64],⟨areaIndex (0,2,7),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[10, 7, 43, 46, 12, 11],⟨areaIndex (1,2,7),true,(116843/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(116843/1000000)⟩, ⟨areaIndex (0,2,7),true,(99767/1000000)⟩, ⟨areaIndex (2,5,8),false,(312869/500000)⟩,
   ⟨areaIndex (0,3,8),true,(27259/200000)⟩, ⟨areaIndex (0,2,8),false,(32293/50000)⟩, ⟨areaIndex (0,1,8),false,(732117/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(115669/1000000)⟩, ⟨areaIndex (3,7,9),false,(641629/1000000)⟩, ⟨areaIndex (3,5,7),true,(183927/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(23327/200000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 36, 42, 44, 73, 71, 69],⟨areaIndex (0,1,7),true,(30161/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[8, 36, 38, 40, 14, 1, 56],⟨areaIndex (1,2,8),true,(31067/250000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 61, 53],⟨areaIndex (0,1,8),true,(76661/250000)⟩⟩, .regular ⟨.polynomial 15,[2, 61, 53],⟨areaIndex (0,1,9),true,(76661/250000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 62, 13],⟨areaIndex (0,2,9),true,(154701/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 62, 42],⟨areaIndex (0,3,9),true,(64459/200000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 58, 52],⟨areaIndex (1,2,3),true,(77567/250000)⟩⟩, .regular ⟨.polynomial 19,[0, 50, 19, 53, 18],⟨areaIndex (1,2,8),true,(124651/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 48, 69, 56, 18],⟨areaIndex (0,3,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 54, 66, 2, 5, 55, 40],⟨areaIndex (1,8,9),true,(95501/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 76, 68, 58, 4, 54, 34],⟨areaIndex (0,3,7),true,(141827/1000000)⟩⟩, .regular ⟨.polynomial 22,[59, 69, 2, 20, 77, 49, 42],⟨areaIndex (5,7,9),true,(113779/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(113779/1000000)⟩, ⟨areaIndex (0,3,7),true,(141827/1000000)⟩, ⟨areaIndex (1,8,9),true,(95501/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(101513/1000000)⟩, ⟨areaIndex (1,2,8),true,(124651/1000000)⟩, ⟨areaIndex (1,2,3),true,(77567/250000)⟩,
   ⟨areaIndex (0,3,9),true,(64459/200000)⟩, ⟨areaIndex (0,2,9),true,(154701/500000)⟩, ⟨areaIndex (0,1,9),true,(76661/250000)⟩,
   ⟨areaIndex (0,1,8),true,(76661/250000)⟩, ⟨areaIndex (1,2,8),true,(31067/250000)⟩, ⟨areaIndex (0,1,7),true,(30161/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[11, 1, 65],⟨areaIndex (0,1,3),true,(355471/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 65, 59],⟨areaIndex (1,2,3),true,(310651/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[66, 4, 51],⟨areaIndex (1,3,9),true,(281501/1000000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (1,2,5),true,(310651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[21, 67, 75, 15, 11, 71, 57],⟨areaIndex (2,7,9),true,(120489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[21, 59, 76, 18, 8, 65, 37],⟨areaIndex (3,5,7),true,(97347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[48, 1, 76, 19, 47, 43],⟨areaIndex (3,7,9),false,(634783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[47, 65, 71, 11, 6, 86],⟨areaIndex (0,3,8),true,(28127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[48, 66, 72, 12, 4, 31],⟨areaIndex (2,5,8),false,(124457/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[32, 3, 65, 68, 7, 5],⟨areaIndex (1,2,7),true,(127411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 58, 64, 66, 95, 93, 19],⟨areaIndex (0,1,7),true,(1952/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[4, 58, 60, 62, 9, 1, 78],⟨areaIndex (1,2,8),true,(16241/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(16241/125000)⟩, ⟨areaIndex (0,1,7),true,(1952/15625)⟩, ⟨areaIndex (1,2,7),true,(127411/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(124457/200000)⟩, ⟨areaIndex (0,3,8),true,(28127/200000)⟩, ⟨areaIndex (3,7,9),false,(634783/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(97347/500000)⟩, ⟨areaIndex (2,7,9),true,(120489/1000000)⟩, ⟨areaIndex (1,2,5),true,(310651/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(281501/1000000)⟩, ⟨areaIndex (1,2,3),true,(310651/1000000)⟩, ⟨areaIndex (0,1,3),true,(355471/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[1, 83, 75],⟨areaIndex (0,1,8),true,(19433/62500)⟩⟩, .regular ⟨.polynomial 16,[26, 83, 8],⟨areaIndex (0,2,9),true,(39157/125000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 83, 63],⟨areaIndex (0,3,9),true,(65327/200000)⟩⟩, .regular ⟨.polynomial 18,[3, 79, 73],⟨areaIndex (1,2,3),true,(39491/125000)⟩⟩,
   .regular ⟨.polynomial 24,[72, 11, 16],⟨areaIndex (2,5,9),true,(81817/250000)⟩⟩, .regular ⟨.polynomial 25,[100, 77, 20, 13, 56],⟨areaIndex (0,2,5),true,(9703/100000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 70, 91, 78, 40],⟨areaIndex (0,3,5),true,(6377/62500)⟩⟩, .regular ⟨.polynomial 6,[69, 1, 89, 79, 4, 75, 55],⟨areaIndex (0,3,7),true,(71813/500000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 3, 70, 16, 17, 76, 43],⟨areaIndex (1,7,9),true,(157979/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 1, 86],⟨areaIndex (0,1,3),true,(180777/500000)⟩⟩,
   .regular ⟨.polynomial 11,[6],⟨areaIndex (1,2,5),true,(39491/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[40, 86, 94, 12, 9, 90, 76],⟨areaIndex (2,7,9),true,(60489/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(60489/500000)⟩, ⟨areaIndex (1,2,5),true,(39491/125000)⟩, ⟨areaIndex (0,1,3),true,(180777/500000)⟩,
   ⟨areaIndex (1,7,9),true,(157979/1000000)⟩, ⟨areaIndex (0,3,7),true,(71813/500000)⟩, ⟨areaIndex (0,3,5),true,(6377/62500)⟩,
   ⟨areaIndex (0,2,5),true,(9703/100000)⟩, ⟨areaIndex (2,5,9),true,(81817/250000)⟩, ⟨areaIndex (1,2,3),true,(39491/125000)⟩,
   ⟨areaIndex (0,3,9),true,(65327/200000)⟩, ⟨areaIndex (0,2,9),true,(39157/125000)⟩, ⟨areaIndex (0,1,8),true,(19433/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[40, 78, 95, 37, 5, 84, 56],⟨areaIndex (3,5,7),true,(97529/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[65, 83, 89, 13, 3, 104],⟨areaIndex (0,3,8),true,(2829/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[66, 84, 90, 14, 3, 49],⟨areaIndex (2,5,8),false,(310789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[50, 2, 83, 86, 106, 9],⟨areaIndex (0,2,7),true,(101007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[51, 3, 84, 87, 12, 5],⟨areaIndex (1,2,7),true,(5183/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 77, 83, 85, 114, 112, 16],⟨areaIndex (0,1,7),true,(62803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[23, 77, 79, 81, 14, 1, 97],⟨areaIndex (1,2,8),true,(65509/500000)⟩⟩, .regular ⟨.polynomial 14,[1, 102, 94],⟨areaIndex (0,1,8),true,(155803/500000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 102, 11],⟨areaIndex (0,1,9),true,(75317/200000)⟩⟩, .regular ⟨.polynomial 16,[5, 103, 9],⟨areaIndex (0,2,9),true,(62997/200000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 103, 83],⟨areaIndex (0,3,9),true,(6549/20000)⟩⟩, .regular ⟨.polynomial 18,[4, 99, 93],⟨areaIndex (1,2,3),true,(158509/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(158509/500000)⟩, ⟨areaIndex (0,3,9),true,(6549/20000)⟩, ⟨areaIndex (0,2,9),true,(62997/200000)⟩,
   ⟨areaIndex (0,1,9),true,(75317/200000)⟩, ⟨areaIndex (0,1,8),true,(155803/500000)⟩, ⟨areaIndex (1,2,8),true,(65509/500000)⟩,
   ⟨areaIndex (0,1,7),true,(62803/500000)⟩, ⟨areaIndex (1,2,7),true,(5183/40000)⟩, ⟨areaIndex (0,2,7),true,(101007/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(310789/500000)⟩, ⟨areaIndex (0,3,8),true,(2829/20000)⟩, ⟨areaIndex (3,5,7),true,(97529/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[119, 96, 17, 13, 75],⟨areaIndex (0,2,5),true,(97737/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 89, 110, 97, 59],⟨areaIndex (0,3,5),true,(25531/250000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 95, 107, 2, 5, 96, 81],⟨areaIndex (1,8,9),true,(20789/200000)⟩⟩, .regular ⟨.polynomial 6,[89, 2, 109, 99, 4, 95, 75],⟨areaIndex (0,3,7),true,(35987/250000)⟩⟩,
   .regular ⟨.polynomial 22,[100, 110, 2, 16, 3, 90, 83],⟨areaIndex (5,7,9),true,(115821/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 1, 106],⟨areaIndex (0,1,3),true,(181277/500000)⟩⟩,
   .regular ⟨.polynomial 23,[106, 3, 91],⟨areaIndex (1,3,9),true,(57989/200000)⟩⟩, .regular ⟨.polynomial 11,[7],⟨areaIndex (1,2,5),true,(158509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[61, 107, 115, 14, 10, 111, 97],⟨areaIndex (2,7,9),true,(60599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[61, 99, 116, 17, 7, 105, 77],⟨areaIndex (3,5,7),true,(195219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[88, 1, 116, 18, 87, 83],⟨areaIndex (3,7,9),false,(19793/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[87, 105, 111, 16, 5, 126],⟨areaIndex (0,3,8),true,(8849/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(8849/62500)⟩, ⟨areaIndex (3,7,9),false,(19793/31250)⟩, ⟨areaIndex (3,5,7),true,(195219/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60599/500000)⟩, ⟨areaIndex (1,2,5),true,(158509/500000)⟩, ⟨areaIndex (1,3,9),true,(57989/200000)⟩,
   ⟨areaIndex (0,1,3),true,(181277/500000)⟩, ⟨areaIndex (5,7,9),true,(115821/1000000)⟩, ⟨areaIndex (0,3,7),true,(35987/250000)⟩,
   ⟨areaIndex (1,8,9),true,(20789/200000)⟩, ⟨areaIndex (0,3,5),true,(25531/250000)⟩, ⟨areaIndex (0,2,5),true,(97737/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[88, 106, 112, 17, 4, 71],⟨areaIndex (2,5,8),false,(77679/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[72, 3, 105, 108, 128, 12],⟨areaIndex (0,2,7),true,(12653/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[73, 4, 106, 109, 14, 6],⟨areaIndex (1,2,7),true,(65011/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 99, 105, 107, 136, 134, 19],⟨areaIndex (0,1,7),true,(25143/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[5, 99, 101, 103, 16, 1, 119],⟨areaIndex (1,2,8),true,(131329/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 124, 116],⟨areaIndex (0,1,8),true,(62343/200000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 124, 9],⟨areaIndex (0,2,9),true,(157711/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 124, 104],⟨areaIndex (0,3,9),true,(10237/31250)⟩⟩,
   .regular ⟨.polynomial 18,[3, 120, 114],⟨areaIndex (1,2,3),true,(317329/1000000)⟩⟩, .regular ⟨.polynomial 24,[113, 12, 16],⟨areaIndex (2,5,9),true,(330019/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[141, 118, 20, 14, 97],⟨areaIndex (0,2,5),true,(48939/500000)⟩⟩, .regular ⟨.polynomial 20,[0, 111, 132, 119, 81],⟨areaIndex (0,3,5),true,(51071/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(51071/500000)⟩, ⟨areaIndex (0,2,5),true,(48939/500000)⟩, ⟨areaIndex (2,5,9),true,(330019/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(317329/1000000)⟩, ⟨areaIndex (0,3,9),true,(10237/31250)⟩, ⟨areaIndex (0,2,9),true,(157711/500000)⟩,
   ⟨areaIndex (0,1,8),true,(62343/200000)⟩, ⟨areaIndex (1,2,8),true,(131329/1000000)⟩, ⟨areaIndex (0,1,7),true,(25143/200000)⟩,
   ⟨areaIndex (1,2,7),true,(65011/500000)⟩, ⟨areaIndex (0,2,7),true,(12653/125000)⟩, ⟨areaIndex (2,5,8),false,(77679/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[110, 1, 130, 120, 4, 116, 96],⟨areaIndex (0,3,7),true,(144009/1000000)⟩⟩, .regular ⟨.polynomial 26,[126, 3, 111, 17, 18, 117, 84],⟨areaIndex (1,7,9),true,(32217/200000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 1, 127],⟨areaIndex (0,1,3),true,(90681/250000)⟩⟩, .regular ⟨.polynomial 11,[6],⟨areaIndex (1,2,5),true,(317329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[81, 127, 135, 12, 9, 131, 117],⟨areaIndex (2,7,9),true,(60627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[81, 119, 136, 15, 5, 125, 97],⟨areaIndex (3,5,7),true,(195249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[108, 1, 136, 16, 107, 103],⟨areaIndex (3,7,9),false,(63313/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[107, 125, 131, 14, 4, 146],⟨areaIndex (0,3,8),true,(141607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[108, 126, 132, 15, 4, 91],⟨areaIndex (2,5,8),false,(62139/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[92, 3, 125, 128, 148, 10],⟨areaIndex (0,2,7),true,(101267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[93, 4, 126, 129, 13, 6],⟨areaIndex (1,2,7),true,(2603/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 119, 125, 127, 156, 154, 17],⟨areaIndex (0,1,7),true,(125733/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(125733/1000000)⟩, ⟨areaIndex (1,2,7),true,(2603/20000)⟩, ⟨areaIndex (0,2,7),true,(101267/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(62139/100000)⟩, ⟨areaIndex (0,3,8),true,(141607/1000000)⟩, ⟨areaIndex (3,7,9),false,(63313/100000)⟩,
   ⟨areaIndex (3,5,7),true,(195249/1000000)⟩, ⟨areaIndex (2,7,9),true,(60627/500000)⟩, ⟨areaIndex (1,2,5),true,(317329/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(90681/250000)⟩, ⟨areaIndex (1,7,9),true,(32217/200000)⟩, ⟨areaIndex (0,3,7),true,(144009/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[5, 119, 121, 123, 15, 1, 139],⟨areaIndex (1,2,8),true,(8213/62500)⟩⟩, .regular ⟨.polynomial 14,[1, 144, 136],⟨areaIndex (0,1,8),true,(311733/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 144, 12],⟨areaIndex (0,1,9),true,(189909/500000)⟩⟩, .regular ⟨.polynomial 16,[5, 145, 10],⟨areaIndex (0,2,9),true,(315521/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 145, 125],⟨areaIndex (0,3,9),true,(327607/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 141, 135],⟨areaIndex (1,2,3),true,(9919/31250)⟩⟩,
   .regular ⟨.polynomial 25,[161, 138, 18, 14, 117],⟨areaIndex (0,2,5),true,(24479/250000)⟩⟩, .regular ⟨.polynomial 20,[0, 131, 152, 139, 101],⟨areaIndex (0,3,5),true,(102147/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 137, 149, 2, 5, 138, 123],⟨areaIndex (1,8,9),true,(104333/1000000)⟩⟩, .regular ⟨.polynomial 6,[131, 2, 151, 141, 4, 137, 117],⟨areaIndex (0,3,7),true,(18003/125000)⟩⟩,
   .regular ⟨.polynomial 22,[142, 152, 2, 17, 3, 132, 125],⟨areaIndex (5,7,9),true,(115911/1000000)⟩⟩, .regular ⟨.polynomial 23,[147, 2, 132],⟨areaIndex (1,3,9),true,(290333/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(290333/1000000)⟩, ⟨areaIndex (5,7,9),true,(115911/1000000)⟩, ⟨areaIndex (0,3,7),true,(18003/125000)⟩,
   ⟨areaIndex (1,8,9),true,(104333/1000000)⟩, ⟨areaIndex (0,3,5),true,(102147/1000000)⟩, ⟨areaIndex (0,2,5),true,(24479/250000)⟩,
   ⟨areaIndex (1,2,3),true,(9919/31250)⟩, ⟨areaIndex (0,3,9),true,(327607/1000000)⟩, ⟨areaIndex (0,2,9),true,(315521/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(189909/500000)⟩, ⟨areaIndex (0,1,8),true,(311733/1000000)⟩, ⟨areaIndex (1,2,8),true,(8213/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 11,[6],⟨areaIndex (1,2,5),true,(9919/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[102, 148, 156, 13, 9, 152, 138],⟨areaIndex (2,7,9),true,(60633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[102, 140, 157, 16, 6, 146, 118],⟨areaIndex (3,5,7),true,(24407/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[129, 1, 157, 17, 128, 124],⟨areaIndex (3,7,9),false,(633081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[128, 146, 152, 15, 3, 111],⟨areaIndex (2,5,8),false,(31069/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[112, 2, 145, 148, 168, 10],⟨areaIndex (0,2,7),true,(101279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[113, 3, 146, 149, 12, 5],⟨areaIndex (1,2,7),true,(65091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 139, 145, 147, 176, 174, 17],⟨areaIndex (0,1,7),true,(125737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[4, 139, 141, 143, 14, 1, 159],⟨areaIndex (1,2,8),true,(131427/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 11, 158],⟨areaIndex (0,1,3),true,(362761/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 165, 157],⟨areaIndex (0,1,8),true,(311737/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 165, 9],⟨areaIndex (0,2,9),true,(63109/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(63109/200000)⟩, ⟨areaIndex (0,1,8),true,(311737/1000000)⟩, ⟨areaIndex (0,1,3),true,(362761/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(131427/1000000)⟩, ⟨areaIndex (0,1,7),true,(125737/1000000)⟩, ⟨areaIndex (1,2,7),true,(65091/500000)⟩,
   ⟨areaIndex (0,2,7),true,(101279/1000000)⟩, ⟨areaIndex (2,5,8),false,(31069/50000)⟩, ⟨areaIndex (3,7,9),false,(633081/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(24407/125000)⟩, ⟨areaIndex (2,7,9),true,(60633/500000)⟩, ⟨areaIndex (1,2,5),true,(9919/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[3, 160, 154],⟨areaIndex (1,2,3),true,(317427/1000000)⟩⟩, .regular ⟨.polynomial 24,[153, 11, 14],⟨areaIndex (2,5,9),true,(330177/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 156, 177, 162, 138],⟨areaIndex (0,3,8),true,(35403/250000)⟩⟩, .regular ⟨.polynomial 25,[182, 159, 19, 14, 138],⟨areaIndex (0,2,5),true,(48963/500000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 152, 173, 160, 122],⟨areaIndex (0,3,5),true,(25537/250000)⟩⟩, .regular ⟨.polynomial 26,[166, 3, 151, 16, 17, 157, 124],⟨areaIndex (1,7,9),true,(161261/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 172, 0],⟨areaIndex (0,1,9),true,(189999/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 172, 152],⟨areaIndex (0,3,9),true,(81903/250000)⟩⟩,
   .regular ⟨.polynomial 11,[7],⟨areaIndex (1,2,5),true,(317427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[122, 168, 176, 13, 9, 172, 158],⟨areaIndex (2,7,9),true,(121269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[122, 160, 177, 16, 5, 166, 138],⟨areaIndex (3,5,7),true,(195257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[149, 1, 177, 17, 148, 144],⟨areaIndex (3,7,9),false,(158267/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(158267/250000)⟩, ⟨areaIndex (3,5,7),true,(195257/1000000)⟩, ⟨areaIndex (2,7,9),true,(121269/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(317427/1000000)⟩, ⟨areaIndex (0,3,9),true,(81903/250000)⟩, ⟨areaIndex (0,1,9),true,(189999/500000)⟩,
   ⟨areaIndex (1,7,9),true,(161261/1000000)⟩, ⟨areaIndex (0,3,5),true,(25537/250000)⟩, ⟨areaIndex (0,2,5),true,(48963/500000)⟩,
   ⟨areaIndex (0,3,8),true,(35403/250000)⟩, ⟨areaIndex (2,5,9),true,(330177/1000000)⟩, ⟨areaIndex (1,2,3),true,(317427/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[131, 1, 164, 167, 187, 8],⟨areaIndex (0,2,7),true,(50641/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[132, 2, 165, 168, 12, 4],⟨areaIndex (1,2,7),true,(13019/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[2, 157, 159, 161, 13, 0, 177],⟨areaIndex (1,2,8),true,(16429/125000)⟩⟩, .regular ⟨.polynomial 16,[2, 181, 5],⟨areaIndex (0,2,9),true,(315551/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 176, 170],⟨areaIndex (1,2,3),true,(39679/125000)⟩⟩, .regular ⟨.polynomial 25,[196, 173, 12, 8, 152],⟨areaIndex (0,2,5),true,(12241/125000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 171, 183, 1, 11, 172, 157],⟨areaIndex (1,8,9),true,(52177/500000)⟩⟩, .regular ⟨.polynomial 22,[175, 185, 14, 9, 1, 165, 158],⟨areaIndex (5,7,9),true,(115917/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[180, 1, 165],⟨areaIndex (1,3,9),true,(145177/500000)⟩⟩, .regular ⟨.polynomial 11,[4],⟨areaIndex (1,2,5),true,(39679/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[135, 181, 189, 26, 6, 185, 171],⟨areaIndex (2,7,9),true,(12127/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[135, 173, 190, 10, 18, 179, 151],⟨areaIndex (3,5,7),true,(97629/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(97629/500000)⟩, ⟨areaIndex (2,7,9),true,(12127/100000)⟩, ⟨areaIndex (1,2,5),true,(39679/125000)⟩,
   ⟨areaIndex (1,3,9),true,(145177/500000)⟩, ⟨areaIndex (5,7,9),true,(115917/1000000)⟩, ⟨areaIndex (1,8,9),true,(52177/500000)⟩,
   ⟨areaIndex (0,2,5),true,(12241/125000)⟩, ⟨areaIndex (1,2,3),true,(39679/125000)⟩, ⟨areaIndex (0,2,9),true,(315551/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(16429/125000)⟩, ⟨areaIndex (1,2,7),true,(13019/100000)⟩, ⟨areaIndex (0,2,7),true,(50641/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[162, 1, 190, 11, 161, 157],⟨areaIndex (3,7,9),false,(79133/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[144, 1, 177, 180, 200, 7],⟨areaIndex (0,2,7),true,(101283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[145, 2, 178, 181, 9, 4],⟨areaIndex (1,2,7),true,(8137/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[146, 3, 179, 182, 5, 189],⟨areaIndex (1,5,7),true,(113819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[3, 171, 173, 175, 11, 1, 191],⟨areaIndex (1,2,8),true,(131433/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 189, 183],⟨areaIndex (1,2,3),true,(317433/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 189, 174],⟨areaIndex (1,5,8),true,(299819/1000000)⟩⟩, .regular ⟨.polynomial 24,[183, 8, 11],⟨areaIndex (2,5,9),true,(330187/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[211, 188, 27, 10, 167],⟨areaIndex (0,2,5),true,(97929/1000000)⟩⟩, .regular ⟨.polynomial 6,[179, 0, 199, 189, 25, 185, 165],⟨areaIndex (0,3,7),true,(144029/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[195, 2, 180, 12, 13, 186, 153],⟨areaIndex (1,7,9),true,(20159/125000)⟩⟩, .regular ⟨.polynomial 28,[39, 201, 0],⟨areaIndex (0,1,9),true,(380009/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(380009/1000000)⟩, ⟨areaIndex (1,7,9),true,(20159/125000)⟩, ⟨areaIndex (0,3,7),true,(144029/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(97929/1000000)⟩, ⟨areaIndex (2,5,9),true,(330187/1000000)⟩, ⟨areaIndex (1,5,8),true,(299819/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(317433/1000000)⟩, ⟨areaIndex (1,2,8),true,(131433/1000000)⟩, ⟨areaIndex (1,5,7),true,(113819/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8137/62500)⟩, ⟨areaIndex (0,2,7),true,(101283/1000000)⟩, ⟨areaIndex (3,7,9),false,(79133/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 11,[6],⟨areaIndex (1,2,5),true,(317433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,9, false⟩,[175, 14, 203, 11, 174, 170],⟨areaIndex (3,7,9),false,(633063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[157, 14, 190, 193, 8, 1],⟨areaIndex (1,2,7),true,(130193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[1, 182, 184, 186, 9, 0, 202],⟨areaIndex (1,2,8),true,(65717/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 200, 194],⟨areaIndex (1,2,3),true,(158717/500000)⟩⟩, .regular ⟨.polynomial 21,[42, 194, 206, 0, 5, 195, 180],⟨areaIndex (1,8,9),true,(26089/250000)⟩⟩,
   .regular ⟨.polynomial 23,[202, 0, 187],⟨areaIndex (1,3,9),true,(72589/250000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(158717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[163, 20, 196, 199, 0, 206],⟨areaIndex (1,5,7),true,(5691/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(5691/50000)⟩, ⟨areaIndex (1,2,5),true,(158717/500000)⟩, ⟨areaIndex (1,3,9),true,(72589/250000)⟩,
   ⟨areaIndex (1,8,9),true,(26089/250000)⟩, ⟨areaIndex (1,2,3),true,(158717/500000)⟩, ⟨areaIndex (1,2,8),true,(65717/500000)⟩,
   ⟨areaIndex (1,2,7),true,(130193/1000000)⟩, ⟨areaIndex (3,7,9),false,(633063/1000000)⟩, ⟨areaIndex (1,2,5),true,(317433/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(311737/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(380009/1000000)⟩, ⟨areaIndex (0,3,7),true,(144029/1000000)⟩, ⟨areaIndex (0,3,8),true,(35403/250000)⟩,
   ⟨areaIndex (0,3,9),true,(81903/250000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(158717/500000)⟩, ⟨areaIndex (1,2,7),true,(130193/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(65717/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(72589/250000)⟩, ⟨areaIndex (1,5,7),true,(5691/50000)⟩, ⟨areaIndex (1,5,8),true,(299819/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmStage0
