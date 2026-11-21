module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmpStage0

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
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20127814089/200000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,3,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 1 2 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 2 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 1 2 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 1 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 7 0 1 2 3

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,3,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-105741/100000),[(0,1,3)]), ((105741/100000),[(0,1,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,1,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 1 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (3,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,4,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 8 0 2 3 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 8 1 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[(1,3,7),(3,7,9)]), ((-1023/1000),[(1,3,7)]), ((-1023/1000),[(1,7,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 43, 38],⟨areaIndex (1,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 38, 23],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 40, 32],⟨areaIndex (3,7,9),false,(601187/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 40, 11],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 34, 40, 35, 0],⟨areaIndex (0,3,7),true,(7609/62500)⟩⟩, .regular ⟨.polynomial 5,[51, 20, 47, 30, 8],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 21, 42, 0, 10],⟨areaIndex (1,3,9),true,(19143/125000)⟩⟩, .regular ⟨.polynomial 7,[46, 30, 2, 31, 12],⟨areaIndex (3,5,7),true,(31357/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 16, 44, 18, 5],⟨areaIndex (0,3,8),true,(12619/100000)⟩⟩, .regular ⟨.polynomial 9,[33, 19, 31, 1, 8],⟨areaIndex (3,5,8),true,(27433/250000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 56, 23, 55, 27, 54, 10],⟨areaIndex (0,1,7),true,(52907/500000)⟩⟩, .regular ⟨.polynomial 11,[39, 6, 32, 53, 37, 51, 16],⟨areaIndex (2,4,7),true,(12099/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(12099/125000)⟩, ⟨areaIndex (0,1,7),true,(52907/500000)⟩, ⟨areaIndex (3,5,8),true,(27433/250000)⟩,
   ⟨areaIndex (0,3,8),true,(12619/100000)⟩, ⟨areaIndex (3,5,7),true,(31357/250000)⟩, ⟨areaIndex (1,3,9),true,(19143/125000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(7609/62500)⟩, ⟨areaIndex (0,8,9),false,(601187/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(601187/1000000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩, ⟨areaIndex (1,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 7, 25, 57, 38, 51, 16],⟨areaIndex (1,5,7),true,(9397/100000)⟩⟩, .regular ⟨.polynomial 13,[37, 44, 0, 4, 36, 45, 11],⟨areaIndex (3,5,7),true,(36843/250000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 0, 8, 47, 59, 27, 18],⟨areaIndex (1,5,7),true,(97909/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 6, 37],⟨areaIndex (0,1,8),false,(661289/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 47, 36],⟨areaIndex (0,1,8),true,(145907/500000)⟩⟩, .regular ⟨.polynomial 17,[12, 19, 47],⟨areaIndex (3,7,9),false,(572443/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 3, 25],⟨areaIndex (1,4,5),true,(283909/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 32, 26],⟨areaIndex (2,4,5),true,(35349/125000)⟩⟩,
   .support 20 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (105741/100000)⟩ [65, 22] ⟨areaIndex (0,1,9),true,(22169/125000)⟩, .regular ⟨.polynomial 21,[15],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 22,[34],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[42],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (0,1,9),true,(22169/125000)⟩, ⟨areaIndex (2,4,5),true,(35349/125000)⟩, ⟨areaIndex (1,4,5),true,(283909/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(572443/1000000)⟩, ⟨areaIndex (0,1,8),true,(145907/500000)⟩, ⟨areaIndex (0,1,8),false,(661289/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(97909/1000000)⟩, ⟨areaIndex (3,5,7),true,(36843/250000)⟩, ⟨areaIndex (1,5,7),true,(9397/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(89651/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[30, 47, 16, 8, 61, 18],⟨areaIndex (3,8,9),true,(95251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[31, 48, 17, 9, 61, 7, 38],⟨areaIndex (4,5,8),true,(120361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[11, 47, 58, 16, 66, 51, 17],⟨areaIndex (3,5,7),true,(90099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[12, 48, 59, 17, 63, 9, 1],⟨areaIndex (4,5,7),true,(62113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[31, 38, 59, 24, 75, 23, 54],⟨areaIndex (1,2,7),true,(11809/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[32, 4, 59, 21, 32],⟨areaIndex (0,8,9),false,(282873/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[33, 5, 60, 22, 77, 25, 56],⟨areaIndex (1,2,8),true,(12177/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[1, 38, 62, 63, 23, 68],⟨areaIndex (0,3,7),true,(67413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 44, 47, 49, 3, 56, 54],⟨areaIndex (1,7,8),true,(117309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 6, 47, 51, 80, 79, 78],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[17, 41, 9, 45, 2, 71],⟨areaIndex (0,3,8),true,(67591/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(67591/500000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (1,7,8),true,(117309/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(67413/500000)⟩, ⟨areaIndex (1,2,8),true,(12177/125000)⟩, ⟨areaIndex (0,8,9),false,(282873/500000)⟩,
   ⟨areaIndex (1,2,7),true,(11809/125000)⟩, ⟨areaIndex (4,5,7),true,(62113/500000)⟩, ⟨areaIndex (3,5,7),true,(90099/500000)⟩,
   ⟨areaIndex (4,5,8),true,(120361/1000000)⟩, ⟨areaIndex (3,8,9),true,(95251/1000000)⟩, ⟨areaIndex (2,3,4),false,(89651/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 0,[41, 1, 3],⟨areaIndex (1,3,7),false,(591029/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 71, 58],⟨areaIndex (0,1,4),true,(21289/62500)⟩⟩,
   .regular ⟨.polynomial 25,[3, 69, 4],⟨areaIndex (0,1,8),true,(364933/1000000)⟩⟩, .regular ⟨.polynomial 2,[41, 6, 69],⟨areaIndex (3,7,9),false,(559361/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 4, 14],⟨areaIndex (0,8,9),false,(278377/500000)⟩⟩, .regular ⟨.polynomial 26,[63, 7, 51],⟨areaIndex (1,3,7),true,(303309/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 72, 78, 73, 1],⟨areaIndex (0,3,7),true,(69253/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 36, 79, 65, 48],⟨areaIndex (3,8,9),true,(19363/200000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 0, 80, 54, 4],⟨areaIndex (0,3,8),true,(69679/500000)⟩⟩, .regular ⟨.polynomial 9,[69, 55, 67, 17, 8],⟨areaIndex (3,5,8),true,(137557/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[87, 58, 81, 64, 22],⟨areaIndex (0,3,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 29,[26, 62, 83, 72, 48],⟨areaIndex (0,2,9),true,(23021/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(23021/200000)⟩, ⟨areaIndex (0,3,5),true,(101513/1000000)⟩, ⟨areaIndex (3,5,8),true,(137557/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(69679/500000)⟩, ⟨areaIndex (3,8,9),true,(19363/200000)⟩, ⟨areaIndex (0,3,7),true,(69253/500000)⟩,
   ⟨areaIndex (1,3,7),true,(303309/1000000)⟩, ⟨areaIndex (0,8,9),false,(278377/500000)⟩, ⟨areaIndex (3,7,9),false,(559361/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(364933/1000000)⟩, ⟨areaIndex (0,1,4),true,(21289/62500)⟩, ⟨areaIndex (1,3,7),false,(591029/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[76, 5, 69, 90, 18, 88, 53],⟨areaIndex (2,4,7),true,(98731/1000000)⟩⟩, .regular ⟨.polynomial 14,[95, 21, 43, 82, 94, 62, 53],⟨areaIndex (1,5,7),true,(101303/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[74, 81, 3, 16, 94, 60, 55],⟨areaIndex (5,7,8),true,(96651/1000000)⟩⟩, .regular ⟨.polynomial 31,[56, 16, 8],⟨areaIndex (1,3,7),false,(587349/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 7, 74],⟨areaIndex (0,1,8),false,(648121/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 55, 83],⟨areaIndex (3,7,9),false,(555681/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 4, 25],⟨areaIndex (1,4,5),true,(318529/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 68, 26],⟨areaIndex (2,4,5),true,(315957/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (2,3,4),false,(684043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[62, 79, 12, 18, 93, 50],⟨areaIndex (3,8,9),true,(48771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[63, 80, 13, 19, 93, 3, 70],⟨areaIndex (4,5,8),true,(25739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[6, 25, 90, 24, 12, 83, 13],⟨areaIndex (3,5,7),true,(195129/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(195129/1000000)⟩, ⟨areaIndex (4,5,8),true,(25739/200000)⟩, ⟨areaIndex (3,8,9),true,(48771/500000)⟩,
   ⟨areaIndex (2,3,4),false,(684043/1000000)⟩, ⟨areaIndex (2,4,5),true,(315957/1000000)⟩, ⟨areaIndex (1,4,5),true,(318529/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(555681/1000000)⟩, ⟨areaIndex (0,1,8),false,(648121/1000000)⟩, ⟨areaIndex (1,3,7),false,(587349/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(96651/1000000)⟩, ⟨areaIndex (1,5,7),true,(101303/1000000)⟩, ⟨areaIndex (2,4,7),true,(98731/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[7, 26, 91, 25, 95, 5, 1],⟨areaIndex (4,5,7),true,(133877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[63, 3, 90, 16, 63],⟨areaIndex (0,8,9),false,(550287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[0, 68, 92, 93, 17, 98],⟨areaIndex (0,3,7),true,(140839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[11, 73, 29, 85, 8, 75, 2],⟨areaIndex (4,5,8),true,(67591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 75, 78, 80, 34, 22, 85],⟨areaIndex (1,7,8),true,(1903/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[11, 71, 7, 75, 2, 101],⟨areaIndex (0,3,8),true,(140871/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[76, 15],⟨areaIndex (1,3,5),true,(696501/1000000)⟩⟩, .regular ⟨.polynomial 33,[77, 16],⟨areaIndex (2,3,5),true,(696501/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[73, 33, 5],⟨areaIndex (1,3,7),false,(73127/125000)⟩⟩, .regular ⟨.polynomial 25,[34, 100, 4],⟨areaIndex (0,1,8),true,(46177/125000)⟩⟩,
   .regular ⟨.polynomial 2,[72, 7, 100],⟨areaIndex (3,7,9),false,(138337/250000)⟩⟩, .regular ⟨.polynomial 3,[73, 5, 13],⟨areaIndex (0,8,9),false,(274387/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(274387/500000)⟩, ⟨areaIndex (3,7,9),false,(138337/250000)⟩, ⟨areaIndex (0,1,8),true,(46177/125000)⟩,
   ⟨areaIndex (1,3,7),false,(73127/125000)⟩, ⟨areaIndex (2,3,5),true,(696501/1000000)⟩, ⟨areaIndex (1,3,5),true,(696501/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(140871/1000000)⟩, ⟨areaIndex (1,7,8),true,(1903/15625)⟩, ⟨areaIndex (4,5,8),true,(67591/500000)⟩,
   ⟨areaIndex (0,3,7),true,(140839/1000000)⟩, ⟨areaIndex (0,8,9),false,(550287/1000000)⟩, ⟨areaIndex (4,5,7),true,(133877/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[94, 7, 82],⟨areaIndex (1,3,7),true,(19237/62500)⟩⟩, .regular ⟨.polynomial 4,[7, 103, 109, 104, 1],⟨areaIndex (0,3,7),true,(35371/250000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 67, 110, 96, 79],⟨areaIndex (3,8,9),true,(19561/200000)⟩⟩, .regular ⟨.polynomial 34,[117, 87, 28, 94, 52],⟨areaIndex (0,3,4),true,(51193/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 1, 112, 86, 5],⟨areaIndex (0,3,8),true,(70823/500000)⟩⟩, .regular ⟨.polynomial 9,[10, 87, 99, 17, 8],⟨areaIndex (3,5,8),true,(70871/500000)⟩⟩,
   .regular ⟨.polynomial 28,[119, 90, 113, 10, 54],⟨areaIndex (0,3,5),true,(20367/200000)⟩⟩, .regular ⟨.polynomial 11,[107, 5, 100, 121, 49, 3, 84],⟨areaIndex (2,4,7),true,(99233/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[126, 20, 74, 113, 125, 93, 84],⟨areaIndex (1,5,7),true,(102847/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 112, 2, 16, 125, 91, 86],⟨areaIndex (5,7,8),true,(24369/250000)⟩⟩,
   .regular ⟨.polynomial 31,[87, 47, 8],⟨areaIndex (1,3,7),false,(584371/1000000)⟩⟩, .regular ⟨.polynomial 15,[88, 6, 105],⟨areaIndex (0,1,8),false,(645833/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(645833/1000000)⟩, ⟨areaIndex (1,3,7),false,(584371/1000000)⟩, ⟨areaIndex (5,7,8),true,(24369/250000)⟩,
   ⟨areaIndex (1,5,7),true,(102847/1000000)⟩, ⟨areaIndex (2,4,7),true,(99233/1000000)⟩, ⟨areaIndex (0,3,5),true,(20367/200000)⟩,
   ⟨areaIndex (3,5,8),true,(70871/500000)⟩, ⟨areaIndex (0,3,8),true,(70823/500000)⟩, ⟨areaIndex (0,3,4),true,(51193/500000)⟩,
   ⟨areaIndex (3,8,9),true,(19561/200000)⟩, ⟨areaIndex (0,3,7),true,(35371/250000)⟩, ⟨areaIndex (1,3,7),true,(19237/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[10, 86, 114],⟨areaIndex (3,7,9),false,(552703/1000000)⟩⟩, .regular ⟨.polynomial 18,[106, 4, 24],⟨areaIndex (1,4,5),true,(82431/250000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 99, 25],⟨areaIndex (2,4,5),true,(32611/100000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,3,4),false,(67389/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[93, 110, 11, 18, 124, 81],⟨areaIndex (3,8,9),true,(4897/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[5, 24, 120, 54, 10, 22, 11],⟨areaIndex (3,5,7),true,(197021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[6, 25, 121, 55, 125, 4, 26],⟨areaIndex (4,5,7),true,(137187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[93, 2, 120, 14, 93],⟨areaIndex (0,8,9),false,(547601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[0, 98, 122, 123, 15, 128],⟨areaIndex (0,3,7),true,(141919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[10, 103, 28, 115, 7, 105, 2],⟨areaIndex (4,5,8),true,(27541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 105, 108, 110, 64, 21, 115],⟨areaIndex (1,7,8),true,(24569/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[10, 101, 6, 105, 2, 131],⟨areaIndex (0,3,8),true,(141923/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(141923/1000000)⟩, ⟨areaIndex (1,7,8),true,(24569/200000)⟩, ⟨areaIndex (4,5,8),true,(27541/200000)⟩,
   ⟨areaIndex (0,3,7),true,(141919/1000000)⟩, ⟨areaIndex (0,8,9),false,(547601/1000000)⟩, ⟨areaIndex (4,5,7),true,(137187/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(197021/1000000)⟩, ⟨areaIndex (3,8,9),true,(4897/50000)⟩, ⟨areaIndex (2,3,4),false,(67389/100000)⟩,
   ⟨areaIndex (2,4,5),true,(32611/100000)⟩, ⟨areaIndex (1,4,5),true,(82431/250000)⟩, ⟨areaIndex (3,7,9),false,(552703/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[106, 14],⟨areaIndex (1,3,5),true,(348663/500000)⟩⟩, .regular ⟨.polynomial 33,[107, 15],⟨areaIndex (2,3,5),true,(348663/500000)⟩⟩,
   .regular ⟨.polynomial 0,[103, 63, 5],⟨areaIndex (1,3,7),false,(9124/15625)⟩⟩, .regular ⟨.polynomial 25,[64, 130, 4],⟨areaIndex (0,1,8),true,(370469/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[102, 7, 130],⟨areaIndex (3,7,9),false,(138067/250000)⟩⟩, .regular ⟨.polynomial 3,[103, 5, 12],⟨areaIndex (0,8,9),false,(136831/250000)⟩⟩,
   .regular ⟨.polynomial 26,[124, 7, 112],⟨areaIndex (1,3,7),true,(61769/200000)⟩⟩, .regular ⟨.polynomial 4,[7, 133, 139, 134, 1],⟨areaIndex (0,3,7),true,(71019/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 97, 140, 126, 109],⟨areaIndex (3,8,9),true,(24497/250000)⟩⟩, .regular ⟨.polynomial 34,[147, 117, 26, 124, 82],⟨areaIndex (0,3,4),true,(20497/200000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 1, 142, 116, 5],⟨areaIndex (0,3,8),true,(35517/250000)⟩⟩, .regular ⟨.polynomial 9,[10, 117, 129, 17, 8],⟨areaIndex (3,5,8),true,(142437/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(142437/1000000)⟩, ⟨areaIndex (0,3,8),true,(35517/250000)⟩, ⟨areaIndex (0,3,4),true,(20497/200000)⟩,
   ⟨areaIndex (3,8,9),true,(24497/250000)⟩, ⟨areaIndex (0,3,7),true,(71019/500000)⟩, ⟨areaIndex (1,3,7),true,(61769/200000)⟩,
   ⟨areaIndex (0,8,9),false,(136831/250000)⟩, ⟨areaIndex (3,7,9),false,(138067/250000)⟩, ⟨areaIndex (0,1,8),true,(370469/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(9124/15625)⟩, ⟨areaIndex (2,3,5),true,(348663/500000)⟩, ⟨areaIndex (1,3,5),true,(348663/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[149, 120, 143, 10, 84],⟨areaIndex (0,3,5),true,(50971/500000)⟩⟩, .regular ⟨.polynomial 11,[137, 5, 130, 151, 79, 3, 114],⟨areaIndex (2,4,7),true,(49651/500000)⟩⟩,
   .regular ⟨.polynomial 14,[156, 20, 104, 143, 155, 123, 114],⟨areaIndex (1,5,7),true,(103043/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 142, 2, 16, 155, 121, 116],⟨areaIndex (5,7,8),true,(977/10000)⟩⟩,
   .regular ⟨.polynomial 31,[117, 77, 8],⟨areaIndex (1,3,7),false,(583817/1000000)⟩⟩, .regular ⟨.polynomial 15,[118, 6, 135],⟨areaIndex (0,1,8),false,(645411/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 116, 144],⟨areaIndex (3,7,9),false,(552149/1000000)⟩⟩, .regular ⟨.polynomial 18,[136, 4, 24],⟨areaIndex (1,4,5),true,(33323/100000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 129, 25],⟨areaIndex (2,4,5),true,(329489/1000000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,3,4),false,(670511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[123, 140, 11, 18, 154, 111],⟨areaIndex (3,8,9),true,(98013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[5, 24, 150, 84, 10, 22, 11],⟨areaIndex (3,5,7),true,(98717/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(98717/500000)⟩, ⟨areaIndex (3,8,9),true,(98013/1000000)⟩, ⟨areaIndex (2,3,4),false,(670511/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(329489/1000000)⟩, ⟨areaIndex (1,4,5),true,(33323/100000)⟩, ⟨areaIndex (3,7,9),false,(552149/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(645411/1000000)⟩, ⟨areaIndex (1,3,7),false,(583817/1000000)⟩, ⟨areaIndex (5,7,8),true,(977/10000)⟩,
   ⟨areaIndex (1,5,7),true,(103043/1000000)⟩, ⟨areaIndex (2,4,7),true,(49651/500000)⟩, ⟨areaIndex (0,3,5),true,(50971/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[6, 25, 151, 85, 155, 4, 26],⟨areaIndex (4,5,7),true,(5533/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[123, 2, 150, 14, 123],⟨areaIndex (0,8,9),false,(273553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[0, 128, 152, 153, 15, 158],⟨areaIndex (0,3,7),true,(142119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[10, 133, 28, 145, 7, 135, 2],⟨areaIndex (4,5,8),true,(138487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 135, 138, 140, 94, 21, 145],⟨areaIndex (1,7,8),true,(123141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[10, 131, 6, 135, 2, 161],⟨areaIndex (0,3,8),true,(3553/25000)⟩⟩,
   .regular ⟨.polynomial 32,[136, 14],⟨areaIndex (1,3,5),true,(13951/20000)⟩⟩, .regular ⟨.polynomial 33,[137, 15],⟨areaIndex (2,3,5),true,(13951/20000)⟩⟩,
   .regular ⟨.polynomial 0,[133, 93, 5],⟨areaIndex (1,3,7),false,(72967/125000)⟩⟩, .regular ⟨.polynomial 25,[94, 160, 4],⟨areaIndex (0,1,8),true,(74153/200000)⟩⟩,
   .regular ⟨.polynomial 2,[132, 7, 160],⟨areaIndex (3,7,9),false,(138017/250000)⟩⟩, .regular ⟨.polynomial 3,[133, 5, 12],⟨areaIndex (0,8,9),false,(273527/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(273527/500000)⟩, ⟨areaIndex (3,7,9),false,(138017/250000)⟩, ⟨areaIndex (0,1,8),true,(74153/200000)⟩,
   ⟨areaIndex (1,3,7),false,(72967/125000)⟩, ⟨areaIndex (2,3,5),true,(13951/20000)⟩, ⟨areaIndex (1,3,5),true,(13951/20000)⟩,
   ⟨areaIndex (0,3,8),true,(3553/25000)⟩, ⟨areaIndex (1,7,8),true,(123141/1000000)⟩, ⟨areaIndex (4,5,8),true,(138487/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(142119/1000000)⟩, ⟨areaIndex (0,8,9),false,(273553/500000)⟩, ⟨areaIndex (4,5,7),true,(5533/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[154, 7, 142],⟨areaIndex (1,3,7),true,(309141/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 163, 169, 164, 1],⟨areaIndex (0,3,7),true,(142141/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 127, 170, 156, 139],⟨areaIndex (3,8,9),true,(49011/500000)⟩⟩, .regular ⟨.polynomial 34,[177, 147, 26, 154, 112],⟨areaIndex (0,3,4),true,(102517/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 1, 172, 146, 5],⟨areaIndex (0,3,8),true,(142147/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 147, 159, 17, 8],⟨areaIndex (3,5,8),true,(142587/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[179, 150, 173, 10, 114],⟨areaIndex (0,3,5),true,(101971/1000000)⟩⟩, .regular ⟨.polynomial 11,[167, 5, 160, 181, 109, 3, 144],⟨areaIndex (2,4,7),true,(24829/250000)⟩⟩,
   .regular ⟨.polynomial 14,[186, 20, 134, 173, 185, 153, 144],⟨areaIndex (1,5,7),true,(20617/200000)⟩⟩, .regular ⟨.polynomial 30,[14, 172, 2, 16, 185, 151, 146],⟨areaIndex (5,7,8),true,(48881/500000)⟩⟩,
   .regular ⟨.polynomial 31,[147, 107, 8],⟨areaIndex (1,3,7),false,(291857/500000)⟩⟩, .regular ⟨.polynomial 15,[148, 6, 165],⟨areaIndex (0,1,8),false,(161333/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(161333/250000)⟩, ⟨areaIndex (1,3,7),false,(291857/500000)⟩, ⟨areaIndex (5,7,8),true,(48881/500000)⟩,
   ⟨areaIndex (1,5,7),true,(20617/200000)⟩, ⟨areaIndex (2,4,7),true,(24829/250000)⟩, ⟨areaIndex (0,3,5),true,(101971/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(142587/1000000)⟩, ⟨areaIndex (0,3,8),true,(142147/1000000)⟩, ⟨areaIndex (0,3,4),true,(102517/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(49011/500000)⟩, ⟨areaIndex (0,3,7),true,(142141/1000000)⟩, ⟨areaIndex (1,3,7),true,(309141/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[10, 146, 174],⟨areaIndex (3,7,9),false,(276023/500000)⟩⟩, .regular ⟨.polynomial 18,[166, 4, 24],⟨areaIndex (1,4,5),true,(33441/100000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 159, 25],⟨areaIndex (2,4,5),true,(330641/1000000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,3,4),false,(669359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[153, 170, 11, 18, 184, 141],⟨areaIndex (3,8,9),true,(98027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[5, 24, 180, 114, 10, 22, 11],⟨areaIndex (3,5,7),true,(49383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[6, 25, 181, 115, 185, 4, 26],⟨areaIndex (4,5,7),true,(2167/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[153, 2, 180, 14, 153],⟨areaIndex (0,8,9),false,(547013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[0, 158, 182, 183, 15, 188],⟨areaIndex (0,3,7),true,(35539/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[10, 163, 28, 175, 7, 165, 2],⟨areaIndex (4,5,8),true,(138741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 165, 168, 170, 124, 21, 175],⟨areaIndex (1,7,8),true,(61617/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[10, 161, 6, 165, 2, 191],⟨areaIndex (0,3,8),true,(35539/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(35539/250000)⟩, ⟨areaIndex (1,7,8),true,(61617/500000)⟩, ⟨areaIndex (4,5,8),true,(138741/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(35539/250000)⟩, ⟨areaIndex (0,8,9),false,(547013/1000000)⟩, ⟨areaIndex (4,5,7),true,(2167/15625)⟩,
   ⟨areaIndex (3,5,7),true,(49383/250000)⟩, ⟨areaIndex (3,8,9),true,(98027/1000000)⟩, ⟨areaIndex (2,3,4),false,(669359/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(330641/1000000)⟩, ⟨areaIndex (1,4,5),true,(33441/100000)⟩, ⟨areaIndex (3,7,9),false,(276023/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[166, 14],⟨areaIndex (1,3,5),true,(174403/250000)⟩⟩, .regular ⟨.polynomial 33,[167, 15],⟨areaIndex (2,3,5),true,(174403/250000)⟩⟩,
   .regular ⟨.polynomial 0,[163, 123, 5],⟨areaIndex (1,3,7),false,(583699/1000000)⟩⟩, .regular ⟨.polynomial 25,[124, 190, 4],⟨areaIndex (0,1,8),true,(185429/500000)⟩⟩,
   .regular ⟨.polynomial 2,[162, 7, 190],⟨areaIndex (3,7,9),false,(552031/1000000)⟩⟩, .regular ⟨.polynomial 3,[163, 5, 12],⟨areaIndex (0,8,9),false,(136751/250000)⟩⟩,
   .regular ⟨.polynomial 26,[184, 7, 172],⟨areaIndex (1,3,7),true,(154617/500000)⟩⟩, .regular ⟨.polynomial 4,[7, 193, 199, 194, 1],⟨areaIndex (0,3,7),true,(1777/12500)⟩⟩,
   .regular ⟨.polynomial 27,[8, 157, 200, 186, 169],⟨areaIndex (3,8,9),true,(24507/250000)⟩⟩, .regular ⟨.polynomial 34,[207, 177, 26, 184, 142],⟨areaIndex (0,3,4),true,(51263/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 1, 202, 176, 5],⟨areaIndex (0,3,8),true,(142161/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 177, 189, 17, 8],⟨areaIndex (3,5,8),true,(71311/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(71311/500000)⟩, ⟨areaIndex (0,3,8),true,(142161/1000000)⟩, ⟨areaIndex (0,3,4),true,(51263/500000)⟩,
   ⟨areaIndex (3,8,9),true,(24507/250000)⟩, ⟨areaIndex (0,3,7),true,(1777/12500)⟩, ⟨areaIndex (1,3,7),true,(154617/500000)⟩,
   ⟨areaIndex (0,8,9),false,(136751/250000)⟩, ⟨areaIndex (3,7,9),false,(552031/1000000)⟩, ⟨areaIndex (0,1,8),true,(185429/500000)⟩,
   ⟨areaIndex (1,3,7),false,(583699/1000000)⟩, ⟨areaIndex (2,3,5),true,(174403/250000)⟩, ⟨areaIndex (1,3,5),true,(174403/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[209, 180, 203, 10, 144],⟨areaIndex (0,3,5),true,(101979/1000000)⟩⟩, .regular ⟨.polynomial 11,[197, 5, 190, 211, 139, 3, 174],⟨areaIndex (2,4,7),true,(99319/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[216, 20, 164, 203, 215, 183, 174],⟨areaIndex (1,5,7),true,(20619/200000)⟩⟩, .regular ⟨.polynomial 30,[14, 202, 2, 16, 215, 181, 176],⟨areaIndex (5,7,8),true,(97781/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[177, 137, 8],⟨areaIndex (1,3,7),false,(116739/200000)⟩⟩, .regular ⟨.polynomial 15,[178, 6, 195],⟨areaIndex (0,1,8),false,(322659/500000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 176, 204],⟨areaIndex (3,7,9),false,(552027/1000000)⟩⟩, .regular ⟨.polynomial 18,[196, 4, 24],⟨areaIndex (1,4,5),true,(334783/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 189, 25],⟨areaIndex (2,4,5),true,(331007/1000000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (2,3,4),false,(668993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[183, 200, 11, 18, 214, 171],⟨areaIndex (3,8,9),true,(98029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[5, 24, 210, 144, 10, 22, 11],⟨areaIndex (3,5,7),true,(197557/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(197557/1000000)⟩, ⟨areaIndex (3,8,9),true,(98029/1000000)⟩, ⟨areaIndex (2,3,4),false,(668993/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(331007/1000000)⟩, ⟨areaIndex (1,4,5),true,(334783/1000000)⟩, ⟨areaIndex (3,7,9),false,(552027/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(322659/500000)⟩, ⟨areaIndex (1,3,7),false,(116739/200000)⟩, ⟨areaIndex (5,7,8),true,(97781/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(20619/200000)⟩, ⟨areaIndex (2,4,7),true,(99319/1000000)⟩, ⟨areaIndex (0,3,5),true,(101979/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[6, 25, 211, 145, 215, 4, 26],⟨areaIndex (4,5,7),true,(34701/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[183, 2, 210, 14, 183],⟨areaIndex (0,8,9),false,(546997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[0, 188, 212, 213, 15, 218],⟨areaIndex (0,3,7),true,(142163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[10, 193, 28, 205, 7, 195, 2],⟨areaIndex (4,5,8),true,(138821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 195, 198, 200, 154, 21, 205],⟨areaIndex (1,7,8),true,(1926/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[10, 191, 6, 195, 2, 221],⟨areaIndex (0,3,8),true,(142163/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[196, 14],⟨areaIndex (1,3,5),true,(697631/1000000)⟩⟩, .regular ⟨.polynomial 33,[197, 15],⟨areaIndex (2,3,5),true,(697631/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[193, 153, 5],⟨areaIndex (1,3,7),false,(145923/250000)⟩⟩, .regular ⟨.polynomial 2,[191, 6, 219],⟨areaIndex (3,7,9),false,(69003/125000)⟩⟩,
   .regular ⟨.polynomial 3,[192, 4, 11],⟨areaIndex (0,8,9),false,(109399/200000)⟩⟩, .regular ⟨.polynomial 26,[213, 6, 201],⟨areaIndex (1,3,7),true,(19329/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(19329/62500)⟩, ⟨areaIndex (0,8,9),false,(109399/200000)⟩, ⟨areaIndex (3,7,9),false,(69003/125000)⟩,
   ⟨areaIndex (1,3,7),false,(145923/250000)⟩, ⟨areaIndex (2,3,5),true,(697631/1000000)⟩, ⟨areaIndex (1,3,5),true,(697631/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(142163/1000000)⟩, ⟨areaIndex (1,7,8),true,(1926/15625)⟩, ⟨areaIndex (4,5,8),true,(138821/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(142163/1000000)⟩, ⟨areaIndex (0,8,9),false,(546997/1000000)⟩, ⟨areaIndex (4,5,7),true,(34701/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 4,[6, 222, 228, 223, 1],⟨areaIndex (0,3,7),true,(35541/250000)⟩⟩, .regular ⟨.polynomial 27,[7, 186, 229, 215, 198],⟨areaIndex (3,8,9),true,(9803/100000)⟩⟩,
   .regular ⟨.polynomial 34,[236, 206, 25, 213, 171],⟨areaIndex (0,3,4),true,(102529/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 1, 231, 205, 5],⟨areaIndex (0,3,8),true,(35541/250000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 206, 218, 16, 7],⟨areaIndex (3,5,8),true,(14263/100000)⟩⟩, .regular ⟨.polynomial 28,[238, 209, 232, 9, 173],⟨areaIndex (0,3,5),true,(101981/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[226, 5, 219, 240, 168, 3, 203],⟨areaIndex (2,4,7),true,(2483/25000)⟩⟩, .regular ⟨.polynomial 14,[245, 19, 193, 232, 244, 212, 203],⟨areaIndex (1,5,7),true,(51549/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 231, 2, 15, 244, 210, 205],⟨areaIndex (5,7,8),true,(48893/500000)⟩⟩, .regular ⟨.polynomial 31,[206, 166, 8],⟨areaIndex (1,3,7),false,(583691/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[207, 6, 224],⟨areaIndex (0,1,8),false,(129063/200000)⟩⟩, .regular ⟨.polynomial 17,[10, 205, 233],⟨areaIndex (3,7,9),false,(552023/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(552023/1000000)⟩, ⟨areaIndex (0,1,8),false,(129063/200000)⟩, ⟨areaIndex (1,3,7),false,(583691/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(48893/500000)⟩, ⟨areaIndex (1,5,7),true,(51549/500000)⟩, ⟨areaIndex (2,4,7),true,(2483/25000)⟩,
   ⟨areaIndex (0,3,5),true,(101981/1000000)⟩, ⟨areaIndex (3,5,8),true,(14263/100000)⟩, ⟨areaIndex (0,3,8),true,(35541/250000)⟩,
   ⟨areaIndex (0,3,4),true,(102529/1000000)⟩, ⟨areaIndex (3,8,9),true,(9803/100000)⟩, ⟨areaIndex (0,3,7),true,(35541/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 18,[225, 4, 23],⟨areaIndex (1,4,5),true,(167451/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 218, 24],⟨areaIndex (2,4,5),true,(82781/250000)⟩⟩,
   .regular ⟨.polynomial 35,[216, 12, 212],⟨areaIndex (3,7,9),true,(28403/100000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,3,4),false,(167219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[5, 23, 239, 173, 10, 21, 11],⟨areaIndex (3,5,7),true,(197563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[6, 24, 240, 174, 244, 4, 25],⟨areaIndex (4,5,7),true,(138841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[8, 220, 25, 232, 5, 222, 0],⟨areaIndex (4,5,8),true,(69423/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[3, 222, 225, 227, 181, 19, 232],⟨areaIndex (1,7,8),true,(123273/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[222, 11],⟨areaIndex (1,3,5),true,(174409/250000)⟩⟩, .regular ⟨.polynomial 33,[223, 12],⟨areaIndex (2,3,5),true,(174409/250000)⟩⟩,
   .regular ⟨.polynomial 26,[236, 2, 224],⟨areaIndex (1,3,7),true,(309273/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 228, 5],⟨areaIndex (2,4,5),true,(331161/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(331161/1000000)⟩, ⟨areaIndex (1,3,7),true,(309273/1000000)⟩, ⟨areaIndex (2,3,5),true,(174409/250000)⟩,
   ⟨areaIndex (1,3,5),true,(174409/250000)⟩, ⟨areaIndex (1,7,8),true,(123273/1000000)⟩, ⟨areaIndex (4,5,8),true,(69423/500000)⟩,
   ⟨areaIndex (4,5,7),true,(138841/1000000)⟩, ⟨areaIndex (3,5,7),true,(197563/1000000)⟩, ⟨areaIndex (2,3,4),false,(167219/250000)⟩,
   ⟨areaIndex (3,7,9),true,(28403/100000)⟩, ⟨areaIndex (2,4,5),true,(82781/250000)⟩, ⟨areaIndex (1,4,5),true,(167451/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[257, 228, 251, 2, 192],⟨areaIndex (0,3,5),true,(50991/500000)⟩⟩, .regular ⟨.polynomial 14,[263, 8, 211, 250, 262, 230, 221],⟨areaIndex (1,5,7),true,(103099/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 249, 1, 6, 262, 228, 223],⟨areaIndex (5,7,8),true,(24447/250000)⟩⟩, .regular ⟨.polynomial 18,[240, 1, 9],⟨areaIndex (1,4,5),true,(16747/50000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(668839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[18, 9, 252, 186, 256, 1, 10],⟨areaIndex (4,5,7),true,(34713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[20, 232, 10, 244, 2, 234, 0],⟨areaIndex (4,5,8),true,(69427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[2, 234, 237, 239, 193, 8, 244],⟨areaIndex (1,7,8),true,(30819/250000)⟩⟩,
   .regular ⟨.polynomial 32,[234, 5],⟨areaIndex (1,3,5),true,(348819/500000)⟩⟩, .regular ⟨.polynomial 25,[190, 256, 1],⟨areaIndex (0,1,8),true,(3709/10000)⟩⟩,
   .regular ⟨.polynomial 26,[248, 2, 236],⟨areaIndex (1,3,7),true,(77319/250000)⟩⟩, .regular ⟨.polynomial 37,[248, 9, 5],⟨areaIndex (1,4,5),true,(334951/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(334951/1000000)⟩, ⟨areaIndex (1,3,7),true,(77319/250000)⟩, ⟨areaIndex (0,1,8),true,(3709/10000)⟩,
   ⟨areaIndex (1,3,5),true,(348819/500000)⟩, ⟨areaIndex (1,7,8),true,(30819/250000)⟩, ⟨areaIndex (4,5,8),true,(69427/500000)⟩,
   ⟨areaIndex (4,5,7),true,(34713/250000)⟩, ⟨areaIndex (2,3,4),false,(668839/1000000)⟩, ⟨areaIndex (1,4,5),true,(16747/50000)⟩,
   ⟨areaIndex (5,7,8),true,(24447/250000)⟩, ⟨areaIndex (1,5,7),true,(103099/1000000)⟩, ⟨areaIndex (0,3,5),true,(50991/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[29, 241, 6],⟨areaIndex (2,4,5),true,(82793/250000)⟩⟩, .regular ⟨.polynomial 38,[244, 3, 265, 197, 181, 251, 233],⟨areaIndex (1,8,9),true,(31357/250000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 261, 13, 6, 274, 240, 235],⟨areaIndex (5,7,8),true,(97789/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,4),false,(167207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[29, 8, 263, 197, 267, 4, 9],⟨areaIndex (4,5,7),true,(17357/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[31, 243, 9, 255, 5, 245, 0],⟨areaIndex (4,5,8),true,(17357/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[2, 245, 248, 250, 204, 7, 255],⟨areaIndex (1,7,8),true,(123277/1000000)⟩⟩, .regular ⟨.polynomial 32,[245, 4],⟨areaIndex (1,3,5),true,(697639/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[201, 267, 1],⟨areaIndex (0,1,8),true,(370901/1000000)⟩⟩, .regular ⟨.polynomial 26,[259, 2, 247],⟨areaIndex (1,3,7),true,(309277/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[259, 20, 5],⟨areaIndex (1,4,5),true,(66991/200000)⟩⟩, .regular ⟨.polynomial 39,[233, 5, 3, 253, 217, 250, 216],⟨areaIndex (1,4,8),true,(24623/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(24623/250000)⟩, ⟨areaIndex (1,4,5),true,(66991/200000)⟩, ⟨areaIndex (1,3,7),true,(309277/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(370901/1000000)⟩, ⟨areaIndex (1,3,5),true,(697639/1000000)⟩, ⟨areaIndex (1,7,8),true,(123277/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(17357/125000)⟩, ⟨areaIndex (4,5,7),true,(17357/125000)⟩, ⟨areaIndex (2,3,4),false,(167207/250000)⟩,
   ⟨areaIndex (5,7,8),true,(97789/1000000)⟩, ⟨areaIndex (1,8,9),true,(31357/250000)⟩, ⟨areaIndex (2,4,5),true,(82793/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[262, 0, 251],⟨areaIndex (1,3,4),true,(71123/250000)⟩⟩, .support 41 ⟨areaIndex (1,3,7), areaIndex (3,7,9), areaIndex (1,7,9), (1023/1000)⟩ [3, 37] ⟨areaIndex (1,7,9),true,(142387/1000000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(142387/1000000)⟩, ⟨areaIndex (1,3,4),true,(71123/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,4),true,(21289/62500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(370901/1000000)⟩, ⟨areaIndex (0,3,8),true,(35541/250000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(11809/125000)⟩,
   ⟨areaIndex (1,2,8),true,(12177/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(71123/250000)⟩,
   ⟨areaIndex (1,3,7),true,(309277/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(66991/200000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(142387/1000000)⟩, ⟨areaIndex (1,8,9),true,(31357/250000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(28403/100000)⟩,
   ⟨areaIndex (3,8,9),true,(9803/100000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmpStage0
