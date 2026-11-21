module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmppmmStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,4,5),false,(881867/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118133/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(20127814089/200000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,2,4)]), ((1),[(1,7,8)]), ((1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 2 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,2,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,2,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,2,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 1 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 7 1 2 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 1 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 2 3 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 0 2 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 0 2 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 0 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 7 0 2 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 1 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 0 3 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 3 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 1 2 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,3) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,7,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 7 1 2 3 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 3 4 7 8 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 0 1 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 5 0 3 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 8 0 2 4 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 8 9 1 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,1,2,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,1,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,3,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,7,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (3,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (4,7,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,4,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (1,4,8) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,1,2,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 24],⟨areaIndex (2,7,8),false,(88179/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 35, 13],⟨areaIndex (0,4,8),false,(508189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 29, 21],⟨areaIndex (1,2,7),false,(25263/62500)⟩⟩, .regular ⟨.polynomial 3,[7, 29, 21],⟨areaIndex (1,2,8),false,(25263/62500)⟩⟩,
   .regular ⟨.polynomial 3,[8, 36, 22],⟨areaIndex (1,4,8),false,(9222/15625)⟩⟩, .regular ⟨.polynomial 4,[54, 44, 53, 46, 14],⟨areaIndex (0,1,9),true,(50307/500000)⟩⟩,
   .regular ⟨.polynomial 5,[39, 30, 38, 33, 1],⟨areaIndex (1,2,7),true,(15501/125000)⟩⟩, .regular ⟨.polynomial 6,[56, 27, 52, 38, 12],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 26, 50, 31, 16],⟨areaIndex (2,3,8),true,(55281/500000)⟩⟩, .regular ⟨.polynomial 8,[53, 26, 52, 28, 9],⟨areaIndex (0,2,7),true,(10261/100000)⟩⟩,
   .regular ⟨.polynomial 9,[43, 30, 41, 33, 15],⟨areaIndex (2,4,9),true,(10883/100000)⟩⟩, .regular ⟨.polynomial 10,[37, 0, 36, 29, 15],⟨areaIndex (4,8,9),true,(30567/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(30567/250000)⟩, ⟨areaIndex (2,4,9),true,(10883/100000)⟩, ⟨areaIndex (0,2,7),true,(10261/100000)⟩,
   ⟨areaIndex (2,3,8),true,(55281/500000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,7),true,(15501/125000)⟩,
   ⟨areaIndex (0,1,9),true,(50307/500000)⟩, ⟨areaIndex (1,4,8),false,(9222/15625)⟩, ⟨areaIndex (1,2,8),false,(25263/62500)⟩,
   ⟨areaIndex (1,2,7),false,(25263/62500)⟩, ⟨areaIndex (0,4,8),false,(508189/1000000)⟩, ⟨areaIndex (2,7,8),false,(88179/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[2, 36, 48, 5, 11],⟨areaIndex (0,1,7),true,(119503/1000000)⟩⟩, .regular ⟨.polynomial 12,[42, 32, 40, 34, 10],⟨areaIndex (3,4,7),true,(2006/15625)⟩⟩,
   .regular ⟨.polynomial 13,[56, 27, 50, 5, 13],⟨areaIndex (0,3,8),true,(20543/100000)⟩⟩, .regular ⟨.polynomial 14,[48, 51, 33, 2, 41, 5, 11],⟨areaIndex (0,4,7),true,(51599/200000)⟩⟩,
   .regular ⟨.polynomial 15,[49, 51, 5, 3, 47, 0, 17],⟨areaIndex (0,2,7),true,(113537/1000000)⟩⟩, .regular ⟨.polynomial 16,[50, 51, 35, 11, 43, 9, 23],⟨areaIndex (1,2,8),true,(132021/500000)⟩⟩,
   .regular ⟨.polynomial 17,[41, 52, 33, 10, 36, 57, 24],⟨areaIndex (2,3,8),true,(24383/200000)⟩⟩, .regular ⟨.polynomial 18,[63, 47, 37, 67, 61, 49, 17],⟨areaIndex (1,2,3),true,(66247/200000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 48, 56, 0, 62, 49, 19],⟨areaIndex (0,1,3),true,(381671/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 0, 55, 51, 58, 49, 24],⟨areaIndex (0,4,8),true,(26853/100000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 46, 40, 9, 64, 49, 20],⟨areaIndex (1,2,7),true,(199931/1000000)⟩⟩, .regular ⟨.polynomial 22,[69, 12, 57, 56, 17, 41, 31],⟨areaIndex (1,8,9),true,(52921/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(52921/200000)⟩, ⟨areaIndex (1,2,7),true,(199931/1000000)⟩, ⟨areaIndex (0,4,8),true,(26853/100000)⟩,
   ⟨areaIndex (0,1,3),true,(381671/1000000)⟩, ⟨areaIndex (1,2,3),true,(66247/200000)⟩, ⟨areaIndex (2,3,8),true,(24383/200000)⟩,
   ⟨areaIndex (1,2,8),true,(132021/500000)⟩, ⟨areaIndex (0,2,7),true,(113537/1000000)⟩, ⟨areaIndex (0,4,7),true,(51599/200000)⟩,
   ⟨areaIndex (0,3,8),true,(20543/100000)⟩, ⟨areaIndex (3,4,7),true,(2006/15625)⟩, ⟨areaIndex (0,1,7),true,(119503/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[9, 13, 58, 47, 63, 42, 32],⟨areaIndex (3,8,9),true,(135913/1000000)⟩⟩, .regular ⟨.polynomial 24,[65, 35, 39, 61, 62, 38, 32],⟨areaIndex (4,7,8),true,(104867/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[59, 36, 15, 50, 57, 0, 27],⟨areaIndex (2,7,8),true,(23597/250000)⟩⟩, .regular ⟨.polynomial 26,[14, 63, 51],⟨areaIndex (0,1,8),true,(305503/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 64, 1],⟨areaIndex (0,2,8),true,(12037/40000)⟩⟩, .regular ⟨.polynomial 28,[14, 36, 4],⟨areaIndex (0,8,9),false,(111461/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 58, 11],⟨areaIndex (1,2,3),true,(478957/1000000)⟩⟩, .regular ⟨.polynomial 30,[60, 58, 17],⟨areaIndex (1,3,4),true,(19649/62500)⟩⟩,
   .regular ⟨.polynomial 31,[59, 56, 6],⟨areaIndex (1,4,8),true,(290867/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 6, 46],⟨areaIndex (2,3,7),true,(309303/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[52, 7, 8],⟨areaIndex (2,4,7),true,(58451/200000)⟩⟩, .support 34 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [7, 5] ⟨areaIndex (0,1,9),true,(86179/500000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(86179/500000)⟩, ⟨areaIndex (2,4,7),true,(58451/200000)⟩, ⟨areaIndex (2,3,7),true,(309303/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(290867/1000000)⟩, ⟨areaIndex (1,3,4),true,(19649/62500)⟩, ⟨areaIndex (1,2,3),true,(478957/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(111461/250000)⟩, ⟨areaIndex (0,2,8),true,(12037/40000)⟩, ⟨areaIndex (0,1,8),true,(305503/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(23597/250000)⟩, ⟨areaIndex (4,7,8),true,(104867/1000000)⟩, ⟨areaIndex (3,8,9),true,(135913/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[5],⟨areaIndex (1,2,5),true,(478957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[45, 55, 15, 8, 76, 57, 51],⟨areaIndex (3,8,9),true,(7819/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[45, 0, 72, 23, 45],⟨areaIndex (0,3,8),false,(351807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[45, 27, 73, 17, 88, 72, 70],⟨areaIndex (1,2,8),true,(283503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,4, false⟩,[44, 5, 67, 17, 8, 63],⟨areaIndex (3,4,7),true,(33131/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[45, 59, 8, 1, 90, 49],⟨areaIndex (0,2,8),false,(86921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,2, true⟩,[46, 60, 9, 2, 46],⟨areaIndex (1,2,8),false,(392341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[47, 61, 10, 3, 74, 44],⟨areaIndex (1,8,9),false,(417203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[48, 62, 11, 4, 7, 44],⟨areaIndex (2,5,8),false,(194181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[49, 63, 12, 5, 70, 34],⟨areaIndex (4,8,9),true,(30983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 57, 19, 63, 95, 93, 18],⟨areaIndex (0,1,7),true,(143887/1000000)⟩⟩, .regular ⟨.polynomial 36,[83, 21],⟨areaIndex (0,4,9),true,(704717/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(704717/1000000)⟩, ⟨areaIndex (0,1,7),true,(143887/1000000)⟩, ⟨areaIndex (4,8,9),true,(30983/250000)⟩,
   ⟨areaIndex (2,5,8),false,(194181/500000)⟩, ⟨areaIndex (1,8,9),false,(417203/1000000)⟩, ⟨areaIndex (1,2,8),false,(392341/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(86921/200000)⟩, ⟨areaIndex (3,4,7),true,(33131/250000)⟩, ⟨areaIndex (1,2,8),true,(283503/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(351807/1000000)⟩, ⟨areaIndex (3,8,9),true,(7819/50000)⟩, ⟨areaIndex (1,2,5),true,(478957/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[72, 21],⟨areaIndex (1,2,4),true,(347119/500000)⟩⟩, .regular ⟨.polynomial 37,[23, 60],⟨areaIndex (2,4,5),true,(704717/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 86, 74],⟨areaIndex (0,1,8),true,(329887/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 87, 24],⟨areaIndex (0,2,7),false,(247217/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 80, 33],⟨areaIndex (1,2,3),true,(249209/500000)⟩⟩, .regular ⟨.polynomial 41,[82, 80, 12],⟨areaIndex (1,3,4),true,(79631/250000)⟩⟩,
   .regular ⟨.polynomial 42,[28, 8, 64],⟨areaIndex (4,7,9),true,(321799/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 75, 86, 78, 60],⟨areaIndex (2,4,9),true,(54431/500000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 73, 19, 21, 56],⟨areaIndex (1,2,7),true,(231941/1000000)⟩⟩, .regular ⟨.polynomial 44,[104, 7, 95, 20, 59],⟨areaIndex (0,2,5),true,(124827/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[41, 82, 94, 1, 57],⟨areaIndex (0,1,7),true,(182183/1000000)⟩⟩, .regular ⟨.polynomial 45,[42, 72, 95, 25, 58],⟨areaIndex (0,3,7),true,(111489/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(111489/500000)⟩, ⟨areaIndex (0,1,7),true,(182183/1000000)⟩, ⟨areaIndex (0,2,5),true,(124827/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(231941/1000000)⟩, ⟨areaIndex (2,4,9),true,(54431/500000)⟩, ⟨areaIndex (4,7,9),true,(321799/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(79631/250000)⟩, ⟨areaIndex (1,2,3),true,(249209/500000)⟩, ⟨areaIndex (0,2,7),false,(247217/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(329887/1000000)⟩, ⟨areaIndex (2,4,5),true,(704717/1000000)⟩, ⟨areaIndex (1,2,4),true,(347119/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[31, 73, 96, 41, 59],⟨areaIndex (0,3,8),true,(111489/500000)⟩⟩, .regular ⟨.polynomial 13,[32, 74, 97, 42, 22],⟨areaIndex (2,7,8),true,(111777/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[98, 24, 96, 75, 23],⟨areaIndex (7,8,9),true,(28773/250000)⟩⟩, .regular ⟨.polynomial 47,[30, 79, 39, 81, 20],⟨areaIndex (4,8,9),true,(32917/250000)⟩⟩,
   .regular ⟨.polynomial 48,[28, 84, 103, 95, 67],⟨areaIndex (0,2,9),true,(22889/200000)⟩⟩, .regular ⟨.polynomial 49,[12, 100, 85, 6, 96, 5, 68],⟨areaIndex (0,2,7),true,(59681/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 102, 84, 7, 33, 0, 23],⟨areaIndex (0,4,7),true,(74059/250000)⟩⟩, .regular ⟨.polynomial 15,[18, 102, 11, 8, 98, 0, 68],⟨areaIndex (0,2,7),true,(31293/250000)⟩⟩,
   .regular ⟨.polynomial 17,[91, 102, 83, 3, 86, 107, 74],⟨areaIndex (2,3,8),true,(24573/200000)⟩⟩, .regular ⟨.polynomial 19,[1, 97, 105, 16, 40, 98, 68],⟨areaIndex (0,1,3),true,(48753/100000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 0, 104, 16, 22, 98, 73],⟨areaIndex (0,4,8),true,(310503/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 17, 7, 100, 16, 99, 74],⟨areaIndex (4,7,8),true,(4479/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4479/40000)⟩, ⟨areaIndex (0,4,8),true,(310503/1000000)⟩, ⟨areaIndex (0,1,3),true,(48753/100000)⟩,
   ⟨areaIndex (2,3,8),true,(24573/200000)⟩, ⟨areaIndex (0,2,7),true,(31293/250000)⟩, ⟨areaIndex (0,4,7),true,(74059/250000)⟩,
   ⟨areaIndex (0,2,7),true,(59681/500000)⟩, ⟨areaIndex (0,2,9),true,(22889/200000)⟩, ⟨areaIndex (4,8,9),true,(32917/250000)⟩,
   ⟨areaIndex (7,8,9),true,(28773/250000)⟩, ⟨areaIndex (2,7,8),true,(111777/1000000)⟩, ⟨areaIndex (0,3,8),true,(111489/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[96, 14, 108, 35, 21, 89, 27],⟨areaIndex (0,1,7),true,(223583/1000000)⟩⟩, .regular ⟨.polynomial 52,[86, 15, 109, 95, 12, 90, 28],⟨areaIndex (0,3,7),true,(124739/500000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 110, 112, 12, 16, 2, 82],⟨areaIndex (5,7,8),true,(20391/200000)⟩⟩, .regular ⟨.polynomial 25,[26, 12, 19, 99, 106, 3, 76],⟨areaIndex (2,7,8),true,(22461/200000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 13, 103, 38, 105, 12, 32],⟨areaIndex (3,4,7),true,(152079/1000000)⟩⟩, .regular ⟨.polynomial 55,[4, 25, 20],⟨areaIndex (0,1,2),true,(208307/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 4, 107],⟨areaIndex (0,1,3),true,(566061/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 115, 103],⟨areaIndex (0,1,8),true,(409583/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 116, 4],⟨areaIndex (0,2,8),true,(330477/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 88, 116],⟨areaIndex (3,7,9),false,(444709/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[118, 117, 19],⟨areaIndex (0,8,9),true,(75273/250000)⟩⟩, .regular ⟨.polynomial 29,[43, 111, 14],⟨areaIndex (1,2,3),true,(62421/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(62421/125000)⟩, ⟨areaIndex (0,8,9),true,(75273/250000)⟩, ⟨areaIndex (3,7,9),false,(444709/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(330477/1000000)⟩, ⟨areaIndex (0,1,8),true,(409583/1000000)⟩, ⟨areaIndex (0,1,3),true,(566061/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(208307/1000000)⟩, ⟨areaIndex (3,4,7),true,(152079/1000000)⟩, ⟨areaIndex (2,7,8),true,(22461/200000)⟩,
   ⟨areaIndex (5,7,8),true,(20391/200000)⟩, ⟨areaIndex (0,3,7),true,(124739/500000)⟩, ⟨areaIndex (0,1,7),true,(223583/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[113, 111, 7],⟨areaIndex (1,3,4),true,(338079/1000000)⟩⟩, .regular ⟨.polynomial 31,[112, 109, 13],⟨areaIndex (1,4,8),true,(11919/40000)⟩⟩,
   .regular ⟨.polynomial 33,[104, 10, 14],⟨areaIndex (2,4,7),true,(1983/6250)⟩⟩, .regular ⟨.polynomial 59,[100, 49, 24],⟨areaIndex (3,7,9),true,(45559/125000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 24, 25],⟨areaIndex (4,7,9),true,(71747/200000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (1,2,5),true,(62421/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[97, 2, 125, 16, 97],⟨areaIndex (0,3,7),false,(65943/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[97, 27, 8, 20, 13, 42, 122],⟨areaIndex (1,2,8),true,(157959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,4, false⟩,[96, 5, 119, 35, 7, 115],⟨areaIndex (3,4,7),true,(30469/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[97, 111, 7, 1, 15, 101],⟨areaIndex (0,2,8),false,(206357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,2, true⟩,[98, 112, 8, 2, 98],⟨areaIndex (1,2,8),false,(385233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,4, false⟩,[99, 113, 9, 3, 99],⟨areaIndex (1,4,8),false,(36729/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(36729/100000)⟩, ⟨areaIndex (1,2,8),false,(385233/1000000)⟩, ⟨areaIndex (0,2,8),false,(206357/500000)⟩,
   ⟨areaIndex (3,4,7),true,(30469/200000)⟩, ⟨areaIndex (1,2,8),true,(157959/500000)⟩, ⟨areaIndex (0,3,7),false,(65943/200000)⟩,
   ⟨areaIndex (1,2,5),true,(62421/125000)⟩, ⟨areaIndex (4,7,9),true,(71747/200000)⟩, ⟨areaIndex (3,7,9),true,(45559/125000)⟩,
   ⟨areaIndex (2,4,7),true,(1983/6250)⟩, ⟨areaIndex (1,4,8),true,(11919/40000)⟩, ⟨areaIndex (1,3,4),true,(338079/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[100, 114, 10, 4, 127, 97],⟨areaIndex (1,8,9),false,(204081/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[101, 115, 11, 5, 7, 97],⟨areaIndex (2,5,8),false,(377841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,8, true⟩,[2, 26, 122, 125, 3, 116],⟨areaIndex (2,7,8),false,(166599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,4,7, false⟩,[17, 36, 61, 112, 6, 10],⟨areaIndex (4,7,8),true,(114447/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[113, 25],⟨areaIndex (2,3,5),true,(140361/200000)⟩⟩, .regular ⟨.polynomial 37,[1, 26],⟨areaIndex (2,4,5),true,(180813/250000)⟩⟩,
   .regular ⟨.polynomial 62,[35, 137, 13],⟨areaIndex (0,4,9),true,(747971/1000000)⟩⟩, .regular ⟨.polynomial 41,[132, 130, 10],⟨areaIndex (1,3,4),true,(67669/200000)⟩⟩,
   .regular ⟨.polynomial 63,[131, 128, 4],⟨areaIndex (1,4,8),true,(300447/1000000)⟩⟩, .regular ⟨.polynomial 44,[152, 3, 143, 15, 107],⟨areaIndex (0,2,5),true,(25787/200000)⟩⟩,
   .regular ⟨.polynomial 64,[142, 18, 141, 119, 15],⟨areaIndex (7,8,9),true,(25807/200000)⟩⟩, .regular ⟨.polynomial 65,[27, 123, 24, 15, 13],⟨areaIndex (1,8,9),true,(322769/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(322769/1000000)⟩, ⟨areaIndex (7,8,9),true,(25807/200000)⟩, ⟨areaIndex (0,2,5),true,(25787/200000)⟩,
   ⟨areaIndex (1,4,8),true,(300447/1000000)⟩, ⟨areaIndex (1,3,4),true,(67669/200000)⟩, ⟨areaIndex (0,4,9),true,(747971/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(180813/250000)⟩, ⟨areaIndex (2,3,5),true,(140361/200000)⟩, ⟨areaIndex (4,7,8),true,(114447/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(166599/1000000)⟩, ⟨areaIndex (2,5,8),false,(377841/1000000)⟩, ⟨areaIndex (1,8,9),false,(204081/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[27, 121, 144, 39, 9],⟨areaIndex (0,3,8),true,(253067/1000000)⟩⟩, .regular ⟨.polynomial 47,[4, 125, 1, 127, 14],⟨areaIndex (4,8,9),true,(37613/250000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 31, 27, 6, 7, 138, 113],⟨areaIndex (0,4,8),true,(1139/3125)⟩⟩, .regular ⟨.polynomial 52,[124, 5, 147, 10, 2, 128, 13],⟨areaIndex (0,3,7),true,(266763/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 5, 139, 74, 141, 2, 15],⟨areaIndex (3,4,7),true,(283/1600)⟩⟩, .regular ⟨.polynomial 57,[1, 120, 148],⟨areaIndex (3,7,9),false,(13357/31250)⟩⟩,
   .regular ⟨.polynomial 58,[150, 149, 7],⟨areaIndex (0,8,9),true,(63007/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,7, true⟩,[121, 5, 0, 4, 3, 2, 1],⟨areaIndex (3,7,8),false,(92477/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(92477/1000000)⟩, ⟨areaIndex (0,8,9),true,(63007/200000)⟩, ⟨areaIndex (3,7,9),false,(13357/31250)⟩,
   ⟨areaIndex (3,4,7),true,(283/1600)⟩, ⟨areaIndex (0,3,7),true,(266763/1000000)⟩, ⟨areaIndex (0,4,8),true,(1139/3125)⟩,
   ⟨areaIndex (4,8,9),true,(37613/250000)⟩, ⟨areaIndex (0,3,8),true,(253067/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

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
  exact false_of_endpoints (l := 129) (u := 0)
    (index := areaIndex (3,7,8)) (low := (93/1000))
    (high := (92477/1000000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmppmmStage0
