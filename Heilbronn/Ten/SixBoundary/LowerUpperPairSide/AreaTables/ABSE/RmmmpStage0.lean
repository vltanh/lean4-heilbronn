module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmmpStage0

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
   Bracket.fact (4,8,9) true, Bracket.fact (1,3,7) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(786484347663/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(88717/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(29530330753/200000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (29530330753/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,3,4) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,4,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (2,4,9) 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨4,2,3,7,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨9,0,2,4,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 7 2 4 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 8 2 3 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 0 8 2 3 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 2 0 3 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 3 0 2 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 3 0 4 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 3 0 7 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 3 2 7 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 3 8 2 4 7 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 7 0 1 2 3

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 8 0 3 4 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,1,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,2,3,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,2,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,3,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,7,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,3,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,4,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,3,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,4,8,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[(2,7,9),(0,7,9)]), ((1023/1000),[(2,7,9)]), ((1023/1000),[(0,2,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((-1),[(0,2,8),(2,4,8)]), ((-1023/1000),[(0,2,8)]), ((1023/1000),[(0,2,4)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((-1),[(3,4,8),(0,3,8)]), ((-1023/1000),[(3,4,8)]), ((1023/1000),[(0,3,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (1,2,3) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 4 0 3 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,7,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 9],⟨areaIndex (2,7,8),false,(37327/200000)⟩⟩, .regular ⟨.polynomial 0,[1, 17],⟨areaIndex (7,8,9),false,(37327/200000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 40, 24],⟨areaIndex (0,2,8),false,(713361/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 41, 15],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 37, 14],⟨areaIndex (0,4,8),false,(508189/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 28, 24],⟨areaIndex (3,4,7),false,(124393/250000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 25, 17],⟨areaIndex (2,7,9),false,(82897/200000)⟩⟩, .regular ⟨.polynomial 6,[7, 25, 17],⟨areaIndex (2,8,9),false,(82897/200000)⟩⟩,
   .regular ⟨.polynomial 7,[54, 45, 53, 48, 16],⟨areaIndex (0,1,9),true,(50307/500000)⟩⟩, .regular ⟨.polynomial 8,[47, 43, 46, 44, 5],⟨areaIndex (0,3,7),true,(7609/62500)⟩⟩,
   .regular ⟨.polynomial 9,[56, 34, 52, 42, 18],⟨areaIndex (1,2,4),true,(1837/15625)⟩⟩, .regular ⟨.polynomial 10,[54, 30, 53, 34, 14],⟨areaIndex (0,2,7),true,(30399/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(30399/250000)⟩, ⟨areaIndex (1,2,4),true,(1837/15625)⟩, ⟨areaIndex (0,3,7),true,(7609/62500)⟩,
   ⟨areaIndex (0,1,9),true,(50307/500000)⟩, ⟨areaIndex (2,8,9),false,(82897/200000)⟩, ⟨areaIndex (2,7,9),false,(82897/200000)⟩,
   ⟨areaIndex (3,4,7),false,(124393/250000)⟩, ⟨areaIndex (0,4,8),false,(508189/1000000)⟩, ⟨areaIndex (0,8,9),false,(601187/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(713361/1000000)⟩, ⟨areaIndex (7,8,9),false,(37327/200000)⟩, ⟨areaIndex (2,7,8),false,(37327/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[35, 29, 33, 31, 15],⟨areaIndex (2,7,9),true,(116307/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 6, 34, 32, 30],⟨areaIndex (2,3,7),false,(506881/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[57, 29, 53, 38, 16],⟨areaIndex (0,3,4),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 38, 5, 39, 23],⟨areaIndex (3,4,7),true,(2116/15625)⟩⟩,
   .regular ⟨.polynomial 14,[48, 31, 45, 40, 18],⟨areaIndex (1,3,4),true,(86439/250000)⟩⟩, .regular ⟨.polynomial 15,[41, 30, 39, 1, 3],⟨areaIndex (3,4,8),true,(76089/500000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 35, 54, 7, 22],⟨areaIndex (0,2,4),true,(86611/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 29, 55, 37, 19],⟨areaIndex (0,4,8),true,(133337/500000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 31, 39, 34, 20],⟨areaIndex (3,4,7),true,(64297/250000)⟩⟩, .regular ⟨.polynomial 19,[9, 46, 56, 52, 20],⟨areaIndex (0,1,7),true,(26733/250000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 35, 57, 45, 21],⟨areaIndex (0,3,7),true,(3119/15625)⟩⟩, .regular ⟨.polynomial 21,[58, 10, 57, 39, 21],⟨areaIndex (0,2,7),true,(162253/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(162253/1000000)⟩, ⟨areaIndex (0,3,7),true,(3119/15625)⟩, ⟨areaIndex (0,1,7),true,(26733/250000)⟩,
   ⟨areaIndex (3,4,7),true,(64297/250000)⟩, ⟨areaIndex (0,4,8),true,(133337/500000)⟩, ⟨areaIndex (0,2,4),true,(86611/500000)⟩,
   ⟨areaIndex (3,4,8),true,(76089/500000)⟩, ⟨areaIndex (1,3,4),true,(86439/250000)⟩, ⟨areaIndex (3,4,7),true,(2116/15625)⟩,
   ⟨areaIndex (0,3,4),true,(133709/1000000)⟩, ⟨areaIndex (2,3,7),false,(506881/1000000)⟩, ⟨areaIndex (2,7,9),true,(116307/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[65, 37, 59, 46, 23],⟨areaIndex (0,3,8),true,(185367/1000000)⟩⟩, .regular ⟨.polynomial 23,[66, 35, 58, 43, 20],⟨areaIndex (2,8,9),true,(204231/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 36, 59, 8, 21],⟨areaIndex (3,8,9),true,(117469/1000000)⟩⟩, .regular ⟨.polynomial 25,[62, 0, 60, 40, 25],⟨areaIndex (0,3,8),true,(4939/25000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 37, 2, 41, 27],⟨areaIndex (3,8,9),true,(148109/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 46, 65, 59, 33],⟨areaIndex (0,2,9),true,(75121/500000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 40, 63, 56, 36],⟨areaIndex (1,8,9),true,(230613/1000000)⟩⟩, .regular ⟨.polynomial 29,[1, 41, 64, 48, 37],⟨areaIndex (2,8,9),true,(14741/62500)⟩⟩,
   .regular ⟨.polynomial 30,[50, 66, 42, 8, 49, 67, 24],⟨areaIndex (0,4,7),true,(127361/500000)⟩⟩, .regular ⟨.polynomial 31,[57, 68, 52, 5, 56, 13, 27],⟨areaIndex (0,2,8),true,(316169/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[58, 67, 51, 6, 35, 29, 31],⟨areaIndex (3,4,9),true,(22291/200000)⟩⟩, .regular ⟨.polynomial 33,[7, 65, 6, 81, 68, 67, 42],⟨areaIndex (1,2,8),true,(139723/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(139723/1000000)⟩, ⟨areaIndex (3,4,9),true,(22291/200000)⟩, ⟨areaIndex (0,2,8),true,(316169/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(127361/500000)⟩, ⟨areaIndex (2,8,9),true,(14741/62500)⟩, ⟨areaIndex (1,8,9),true,(230613/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(75121/500000)⟩, ⟨areaIndex (3,8,9),true,(148109/1000000)⟩, ⟨areaIndex (0,3,8),true,(4939/25000)⟩,
   ⟨areaIndex (3,8,9),true,(117469/1000000)⟩, ⟨areaIndex (2,8,9),true,(204231/1000000)⟩, ⟨areaIndex (0,3,8),true,(185367/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[12, 63, 71, 68, 2, 64, 35],⟨areaIndex (0,1,3),true,(188711/500000)⟩⟩, .regular ⟨.polynomial 35,[47, 0, 70, 20, 73, 64, 42],⟨areaIndex (0,4,8),true,(278557/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[48, 1, 71, 21, 74, 65, 33],⟨areaIndex (1,3,9),true,(48237/125000)⟩⟩, .regular ⟨.polynomial 36,[74, 0, 72, 67, 73, 66, 37],⟨areaIndex (0,1,3),true,(188829/500000)⟩⟩,
   .regular ⟨.polynomial 37,[49, 72, 8, 68, 27, 67, 45],⟨areaIndex (2,7,8),true,(4937/50000)⟩⟩, .regular ⟨.polynomial 38,[60, 12, 52, 63, 58, 54, 34],⟨areaIndex (3,4,8),true,(62887/250000)⟩⟩,
   .regular ⟨.polynomial 39,[88, 21, 74, 9, 2, 61, 50],⟨areaIndex (1,4,7),true,(144667/1000000)⟩⟩, .regular ⟨.polynomial 40,[28, 52, 8, 78, 79, 56, 50],⟨areaIndex (4,7,8),true,(55477/500000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 79, 69],⟨areaIndex (0,1,8),true,(73233/250000)⟩⟩, .regular ⟨.polynomial 42,[53, 17, 67],⟨areaIndex (0,2,8),false,(608801/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 81, 5],⟨areaIndex (0,2,8),true,(353993/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 54, 81],⟨areaIndex (3,7,9),false,(494571/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(494571/1000000)⟩, ⟨areaIndex (0,2,8),true,(353993/1000000)⟩, ⟨areaIndex (0,2,8),false,(608801/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(73233/250000)⟩, ⟨areaIndex (4,7,8),true,(55477/500000)⟩, ⟨areaIndex (1,4,7),true,(144667/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(62887/250000)⟩, ⟨areaIndex (2,7,8),true,(4937/50000)⟩, ⟨areaIndex (0,1,3),true,(188829/500000)⟩,
   ⟨areaIndex (1,3,9),true,(48237/125000)⟩, ⟨areaIndex (0,4,8),true,(278557/1000000)⟩, ⟨areaIndex (0,1,3),true,(188711/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[55, 81, 19],⟨areaIndex (0,3,8),false,(180039/500000)⟩⟩, .regular ⟨.polynomial 45,[21, 56, 20],⟨areaIndex (0,8,9),false,(220759/500000)⟩⟩,
   .regular ⟨.polynomial 46,[85, 0, 59],⟨areaIndex (0,7,9),false,(127759/500000)⟩⟩, .regular ⟨.polynomial 47,[15, 78, 73],⟨areaIndex (1,2,3),true,(325723/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[56, 21, 62],⟨areaIndex (1,4,8),false,(71341/125000)⟩⟩, .regular ⟨.polynomial 49,[75, 12, 66],⟨areaIndex (2,3,7),true,(14237/50000)⟩⟩,
   .regular ⟨.polynomial 50,[54, 22, 64],⟨areaIndex (2,4,8),false,(457629/1000000)⟩⟩, .support 51 ⟨areaIndex (2,7,9), areaIndex (0,7,9), areaIndex (0,2,9), (1023/1000)⟩ [42, 4] ⟨areaIndex (0,2,9),true,(174513/1000000)⟩,
   .support 52 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [11, 3] ⟨areaIndex (0,1,4),true,(64753/500000)⟩, .support 53 ⟨areaIndex (0,2,8), areaIndex (2,4,8), areaIndex (0,2,4), (1023/1000)⟩ [10, 2] ⟨areaIndex (0,2,4),true,(195637/1000000)⟩,
   .support 54 ⟨areaIndex (3,4,8), areaIndex (0,3,8), areaIndex (0,3,4), (1023/1000)⟩ [16, 9] ⟨areaIndex (0,3,4),true,(163007/1000000)⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (1,2,5),true,(325723/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(325723/1000000)⟩, ⟨areaIndex (0,3,4),true,(163007/1000000)⟩, ⟨areaIndex (0,2,4),true,(195637/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(64753/500000)⟩, ⟨areaIndex (0,2,9),true,(174513/1000000)⟩, ⟨areaIndex (2,4,8),false,(457629/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14237/50000)⟩, ⟨areaIndex (1,4,8),false,(71341/125000)⟩, ⟨areaIndex (1,2,3),true,(325723/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(127759/500000)⟩, ⟨areaIndex (0,8,9),false,(220759/500000)⟩, ⟨areaIndex (0,3,8),false,(180039/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 56,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[15, 20, 96, 37, 2, 85, 19],⟨areaIndex (3,4,7),true,(133859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[69, 33, 95, 34, 108, 10, 92],⟨areaIndex (1,2,8),true,(175483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[69, 73, 96, 25, 6, 67],⟨areaIndex (1,4,8),false,(502677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, false⟩,[70, 74, 97, 26, 6, 64],⟨areaIndex (2,4,8),false,(433417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[71, 75, 98, 27, 9, 82],⟨areaIndex (2,8,9),true,(238421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[2, 22, 91, 23, 96, 83, 0],⟨areaIndex (2,7,9),true,(246041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[70, 5, 86, 13, 2, 25],⟨areaIndex (4,7,8),false,(218239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,4, true⟩,[20, 77, 39, 81, 92, 87, 85],⟨areaIndex (2,4,8),true,(159513/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,7, true⟩,[21, 78, 40, 82, 15, 2],⟨areaIndex (2,7,8),true,(3119/31250)⟩⟩,
   .regular ⟨.polynomial 57,[105, 26],⟨areaIndex (0,4,9),true,(177701/250000)⟩⟩, .regular ⟨.polynomial 58,[84, 27],⟨areaIndex (2,3,4),true,(177701/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(177701/250000)⟩, ⟨areaIndex (0,4,9),true,(177701/250000)⟩, ⟨areaIndex (2,7,8),true,(3119/31250)⟩,
   ⟨areaIndex (2,4,8),true,(159513/500000)⟩, ⟨areaIndex (4,7,8),false,(218239/1000000)⟩, ⟨areaIndex (2,7,9),true,(246041/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(238421/1000000)⟩, ⟨areaIndex (2,4,8),false,(433417/1000000)⟩, ⟨areaIndex (1,4,8),false,(502677/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(175483/1000000)⟩, ⟨areaIndex (3,4,7),true,(133859/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[2, 81],⟨areaIndex (2,4,9),true,(349829/500000)⟩⟩, .regular ⟨.polynomial 59,[10, 100, 95],⟨areaIndex (1,2,3),true,(361483/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 94, 14, 2, 13],⟨areaIndex (1,2,4),true,(2379/8000)⟩⟩, .regular ⟨.polynomial 16,[18, 2, 4, 0, 79],⟨areaIndex (0,2,4),true,(168831/500000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 86, 5, 7, 76],⟨areaIndex (0,4,8),true,(65651/200000)⟩⟩, .regular ⟨.polynomial 61,[0, 90, 112, 35, 9],⟨areaIndex (0,3,8),true,(61769/250000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 88, 111, 36, 73],⟨areaIndex (3,8,9),true,(183317/1000000)⟩⟩, .regular ⟨.polynomial 25,[114, 0, 112, 92, 30],⟨areaIndex (7,8,9),true,(59703/500000)⟩⟩,
   .regular ⟨.polynomial 62,[93, 4, 115, 8, 2, 99, 15],⟨areaIndex (0,3,7),true,(277989/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 88, 115],⟨areaIndex (3,7,9),false,(208099/500000)⟩⟩,
   .regular ⟨.polynomial 63,[95, 3, 2],⟨areaIndex (3,7,9),true,(395723/1000000)⟩⟩, .regular ⟨.polynomial 63,[96, 1, 4],⟨areaIndex (7,8,9),false,(139881/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(139881/1000000)⟩, ⟨areaIndex (3,7,9),true,(395723/1000000)⟩, ⟨areaIndex (3,7,9),false,(208099/500000)⟩,
   ⟨areaIndex (0,3,7),true,(277989/1000000)⟩, ⟨areaIndex (7,8,9),true,(59703/500000)⟩, ⟨areaIndex (3,8,9),true,(183317/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(61769/250000)⟩, ⟨areaIndex (0,4,8),true,(65651/200000)⟩, ⟨areaIndex (0,2,4),true,(168831/500000)⟩,
   ⟨areaIndex (1,2,4),true,(2379/8000)⟩, ⟨areaIndex (1,2,3),true,(361483/1000000)⟩, ⟨areaIndex (2,4,9),true,(349829/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,9,3), 7,7,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (3,7,9),true,(395723/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(277989/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(139881/1000000)⟩]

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
  have hsub : zeroInputs.all (state6.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-462724527/98398375000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmmmpStage0
