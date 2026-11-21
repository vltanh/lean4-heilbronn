module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmmStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,9) false false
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
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation4 : Relation := .fan (1,3,4) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,3,4) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 8 1 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 8 1 3 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 0 2 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 3 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 7 0 2 3 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 1 3 4

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,3,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-105741/100000),[(0,1,3)]), ((105741/100000),[(0,1,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(3,7,8)]), ((-1),[(4,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 7 0 1 3 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 7 0 1 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 8 0 1 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,4,5)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (2,3,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,3,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,7,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 8 0 2 3 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,5,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 48, 42],⟨areaIndex (1,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 42, 29],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 44, 36],⟨areaIndex (3,7,9),false,(601187/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 44, 15],⟨areaIndex (0,8,9),false,(601187/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 33, 30],⟨areaIndex (3,4,7),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 33, 19],⟨areaIndex (1,4,8),false,(708341/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 46, 56, 50, 15],⟨areaIndex (0,1,9),true,(17941/125000)⟩⟩, .regular ⟨.polynomial 7,[48, 41, 47, 42, 3],⟨areaIndex (0,3,7),true,(7609/62500)⟩⟩,
   .regular ⟨.polynomial 8,[58, 35, 57, 39, 10],⟨areaIndex (0,1,4),true,(139237/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 35, 0, 38, 12],⟨areaIndex (0,1,7),true,(115603/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 31, 56, 42, 18],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 11,[61, 32, 51, 0, 20],⟨areaIndex (1,3,9),true,(19143/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(19143/125000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,1,7),true,(115603/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(139237/1000000)⟩, ⟨areaIndex (0,3,7),true,(7609/62500)⟩, ⟨areaIndex (0,1,9),true,(17941/125000)⟩,
   ⟨areaIndex (1,4,8),false,(708341/1000000)⟩, ⟨areaIndex (3,4,7),false,(522341/1000000)⟩, ⟨areaIndex (0,8,9),false,(601187/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(601187/1000000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩, ⟨areaIndex (1,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 27, 55, 43, 14],⟨areaIndex (0,3,4),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 13,[0, 42, 5, 44, 23],⟨areaIndex (3,4,7),true,(34317/250000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 43, 6, 44, 24],⟨areaIndex (3,5,7),true,(31357/250000)⟩⟩, .regular ⟨.polynomial 15,[7, 27, 55, 28, 12],⟨areaIndex (0,3,8),true,(12619/100000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 29, 44, 2, 15],⟨areaIndex (3,4,8),true,(111317/1000000)⟩⟩, .regular ⟨.polynomial 17,[47, 30, 45, 2, 16],⟨areaIndex (3,5,8),true,(27433/250000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 37, 44, 41, 13],⟨areaIndex (1,2,7),true,(24837/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 40, 59, 51, 20],⟨areaIndex (0,2,9),true,(110637/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 56, 35, 67, 47, 4, 22],⟨areaIndex (0,4,8),true,(26213/250000)⟩⟩, .regular ⟨.polynomial 21,[52, 56, 47, 5, 50, 0, 19],⟨areaIndex (3,4,7),true,(151957/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 51, 39, 72, 59, 11, 24],⟨areaIndex (0,2,7),true,(25323/250000)⟩⟩, .regular ⟨.polynomial 23,[36, 14, 58, 54, 7, 49, 17],⟨areaIndex (0,3,7),true,(25193/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(25193/200000)⟩, ⟨areaIndex (0,2,7),true,(25323/250000)⟩, ⟨areaIndex (3,4,7),true,(151957/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(26213/250000)⟩, ⟨areaIndex (0,2,9),true,(110637/1000000)⟩, ⟨areaIndex (1,2,7),true,(24837/250000)⟩,
   ⟨areaIndex (3,5,8),true,(27433/250000)⟩, ⟨areaIndex (3,4,8),true,(111317/1000000)⟩, ⟨areaIndex (0,3,8),true,(12619/100000)⟩,
   ⟨areaIndex (3,5,7),true,(31357/250000)⟩, ⟨areaIndex (3,4,7),true,(34317/250000)⟩, ⟨areaIndex (0,3,4),true,(26073/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[45, 62, 64, 43, 4, 2, 33],⟨areaIndex (4,7,9),true,(50037/500000)⟩⟩, .regular ⟨.polynomial 25,[56, 60, 12, 50, 16, 38, 35],⟨areaIndex (4,7,8),true,(101779/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[36, 10, 54],⟨areaIndex (0,1,8),false,(661289/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 62, 52],⟨areaIndex (0,1,8),true,(301603/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 63, 44],⟨areaIndex (0,2,8),true,(71823/250000)⟩⟩, .regular ⟨.polynomial 29,[5, 36, 63],⟨areaIndex (3,7,9),false,(284111/500000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 56, 49],⟨areaIndex (1,2,4),true,(71337/250000)⟩⟩, .regular ⟨.polynomial 31,[53, 49, 14],⟨areaIndex (2,3,4),true,(297317/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (105741/100000)⟩ [82, 39] ⟨areaIndex (0,1,9),true,(22169/125000)⟩, .regular ⟨.polynomial 33,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[58],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (2,4,5),false,(702683/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(702683/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,1,9),true,(22169/125000)⟩, ⟨areaIndex (2,3,4),true,(297317/1000000)⟩, ⟨areaIndex (1,2,4),true,(71337/250000)⟩,
   ⟨areaIndex (3,7,9),false,(284111/500000)⟩, ⟨areaIndex (0,2,8),true,(71823/250000)⟩, ⟨areaIndex (0,1,8),true,(301603/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(661289/1000000)⟩, ⟨areaIndex (4,7,8),true,(101779/1000000)⟩, ⟨areaIndex (4,7,9),true,(50037/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[46, 64, 20, 8, 87, 45],⟨areaIndex (0,2,8),false,(331071/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[47, 65, 21, 9, 28, 40],⟨areaIndex (1,4,8),false,(328497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[48, 66, 22, 10, 25, 69],⟨areaIndex (3,4,8),true,(113233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[49, 67, 23, 11, 79, 27],⟨areaIndex (3,8,9),true,(95251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[13, 65, 75, 30, 27, 71, 1],⟨areaIndex (3,4,7),true,(98659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[14, 66, 76, 31, 84, 71, 23],⟨areaIndex (3,5,7),true,(90223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[51, 64, 26, 13, 81, 62, 57],⟨areaIndex (4,5,8),true,(119097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[6, 59, 78, 20, 82, 63, 0],⟨areaIndex (4,5,7),true,(30779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[51, 4, 77, 28, 51],⟨areaIndex (0,3,8),false,(51617/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[52, 5, 78, 29, 52],⟨areaIndex (0,8,9),false,(282873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[52, 21, 80, 84, 97, 15, 78],⟨areaIndex (1,2,7),true,(113323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[1, 58, 81, 82, 31, 87],⟨areaIndex (0,3,7),true,(67413/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(67413/500000)⟩, ⟨areaIndex (1,2,7),true,(113323/1000000)⟩, ⟨areaIndex (0,8,9),false,(282873/500000)⟩,
   ⟨areaIndex (0,3,8),false,(51617/125000)⟩, ⟨areaIndex (4,5,7),true,(30779/250000)⟩, ⟨areaIndex (4,5,8),true,(119097/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(90223/500000)⟩, ⟨areaIndex (3,4,7),true,(98659/500000)⟩, ⟨areaIndex (3,8,9),true,(95251/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(113233/1000000)⟩, ⟨areaIndex (1,4,8),false,(328497/500000)⟩, ⟨areaIndex (0,2,8),false,(331071/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 6, 65, 71, 99, 98, 97],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[19, 60, 9, 62, 1, 89],⟨areaIndex (0,3,8),true,(68093/500000)⟩⟩,
   .regular ⟨.polynomial 35,[63, 24],⟨areaIndex (1,3,4),true,(701629/1000000)⟩⟩, .regular ⟨.polynomial 0,[61, 2, 3],⟨areaIndex (1,3,7),false,(591029/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 87, 77],⟨areaIndex (0,1,8),true,(21289/62500)⟩⟩, .regular ⟨.polynomial 2,[60, 5, 87],⟨areaIndex (3,7,9),false,(559361/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[61, 4, 14],⟨areaIndex (0,8,9),false,(2223/4000)⟩⟩, .regular ⟨.polynomial 37,[8, 81, 74],⟨areaIndex (1,2,4),true,(299323/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[75, 73, 12],⟨areaIndex (2,4,5),true,(77279/250000)⟩⟩, .regular ⟨.polynomial 7,[7, 91, 97, 92, 2],⟨areaIndex (0,3,7),true,(34731/250000)⟩⟩,
   .regular ⟨.polynomial 8,[108, 85, 107, 7, 60],⟨areaIndex (0,1,4),true,(69977/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 47, 91, 8, 59],⟨areaIndex (1,2,3),true,(24843/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(24843/200000)⟩, ⟨areaIndex (0,1,4),true,(69977/500000)⟩, ⟨areaIndex (0,3,7),true,(34731/250000)⟩,
   ⟨areaIndex (2,4,5),true,(77279/250000)⟩, ⟨areaIndex (1,2,4),true,(299323/1000000)⟩, ⟨areaIndex (0,8,9),false,(2223/4000)⟩,
   ⟨areaIndex (3,7,9),false,(559361/1000000)⟩, ⟨areaIndex (0,1,8),true,(21289/62500)⟩, ⟨areaIndex (1,3,7),false,(591029/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(701629/1000000)⟩, ⟨areaIndex (0,3,8),true,(68093/500000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[110, 81, 100, 0, 69],⟨areaIndex (1,3,9),true,(33523/200000)⟩⟩, .regular ⟨.polynomial 12,[111, 76, 104, 10, 63],⟨areaIndex (0,3,4),true,(131081/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 1, 102, 90, 72],⟨areaIndex (3,8,9),true,(24807/250000)⟩⟩, .regular ⟨.polynomial 15,[5, 0, 103, 76, 9],⟨areaIndex (0,3,8),true,(140029/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 77, 92, 23, 12],⟨areaIndex (3,4,8),true,(141451/1000000)⟩⟩, .regular ⟨.polynomial 17,[95, 78, 93, 23, 13],⟨areaIndex (3,5,8),true,(34399/250000)⟩⟩,
   .regular ⟨.polynomial 41,[111, 81, 105, 90, 30],⟨areaIndex (0,3,5),true,(104159/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 80, 102, 95, 22],⟨areaIndex (1,7,8),true,(97659/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 89, 108, 100, 69],⟨areaIndex (0,2,9),true,(23021/200000)⟩⟩, .regular ⟨.polynomial 23,[82, 10, 104, 18, 5, 95, 31],⟨areaIndex (0,3,7),true,(2779/20000)⟩⟩,
   .regular ⟨.polynomial 43,[120, 87, 3, 23, 119, 93, 72],⟨areaIndex (0,2,7),true,(103307/1000000)⟩⟩, .regular ⟨.polynomial 44,[121, 27, 4, 97, 120, 30, 73],⟨areaIndex (0,4,7),true,(57303/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(57303/500000)⟩, ⟨areaIndex (0,2,7),true,(103307/1000000)⟩, ⟨areaIndex (0,3,7),true,(2779/20000)⟩,
   ⟨areaIndex (0,2,9),true,(23021/200000)⟩, ⟨areaIndex (1,7,8),true,(97659/1000000)⟩, ⟨areaIndex (0,3,5),true,(104159/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(34399/250000)⟩, ⟨areaIndex (3,4,8),true,(141451/1000000)⟩, ⟨areaIndex (0,3,8),true,(140029/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(24807/250000)⟩, ⟨areaIndex (0,3,4),true,(131081/1000000)⟩, ⟨areaIndex (1,3,9),true,(33523/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[93, 0, 112, 91, 3, 31, 81],⟨areaIndex (4,7,9),true,(108869/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 108, 11, 5, 14, 86, 83],⟨areaIndex (4,7,8),true,(10343/100000)⟩⟩,
   .regular ⟨.polynomial 45,[104, 109, 7, 6, 123, 87, 84],⟨areaIndex (5,7,8),true,(94679/1000000)⟩⟩, .regular ⟨.polynomial 26,[85, 11, 103],⟨areaIndex (0,1,8),false,(12949/20000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 111, 8],⟨areaIndex (0,1,8),true,(345283/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 112, 93],⟨areaIndex (0,2,8),true,(289307/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 85, 112],⟨areaIndex (3,7,9),false,(555237/1000000)⟩⟩, .regular ⟨.polynomial 46,[28, 81, 44],⟨areaIndex (1,4,5),false,(118909/200000)⟩⟩,
   .regular ⟨.polynomial 34,[23],⟨areaIndex (2,3,4),false,(172721/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[91, 109, 17, 4, 132, 90],⟨areaIndex (0,2,8),false,(40409/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[92, 110, 18, 5, 23, 85],⟨areaIndex (1,4,8),false,(642861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[93, 111, 19, 6, 129, 23],⟨areaIndex (2,3,8),true,(46529/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(46529/500000)⟩, ⟨areaIndex (1,4,8),false,(642861/1000000)⟩, ⟨areaIndex (0,2,8),false,(40409/62500)⟩,
   ⟨areaIndex (2,3,4),false,(172721/250000)⟩, ⟨areaIndex (1,4,5),false,(118909/200000)⟩, ⟨areaIndex (3,7,9),false,(555237/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(289307/1000000)⟩, ⟨areaIndex (0,1,8),true,(345283/1000000)⟩, ⟨areaIndex (0,1,8),false,(12949/20000)⟩,
   ⟨areaIndex (5,7,8),true,(94679/1000000)⟩, ⟨areaIndex (4,7,8),true,(10343/100000)⟩, ⟨areaIndex (4,7,9),true,(108869/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[94, 112, 20, 7, 124, 23],⟨areaIndex (3,8,9),true,(2499/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[9, 17, 120, 36, 23, 34, 20],⟨areaIndex (3,4,7),true,(215511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[10, 18, 121, 37, 19, 116, 20],⟨areaIndex (3,5,7),true,(196869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[96, 3, 23, 9, 126, 30, 102],⟨areaIndex (4,5,8),true,(15831/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[6, 104, 123, 17, 127, 31, 0],⟨areaIndex (4,5,7),true,(64731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[96, 4, 122, 25, 96],⟨areaIndex (0,3,8),false,(408227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[97, 5, 123, 26, 97],⟨areaIndex (0,8,9),false,(273599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[97, 18, 125, 19, 142, 35, 123],⟨areaIndex (1,2,7),true,(114799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[1, 103, 126, 127, 28, 132],⟨areaIndex (0,3,7),true,(35437/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,3, true⟩,[97, 112, 119, 1, 98, 12],⟨areaIndex (2,3,7),false,(610389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 107, 110, 10, 37, 109, 5],⟨areaIndex (4,5,8),true,(65743/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[16, 106, 10, 108, 2, 135],⟨areaIndex (0,3,8),true,(141761/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(141761/1000000)⟩, ⟨areaIndex (4,5,8),true,(65743/500000)⟩, ⟨areaIndex (2,3,7),false,(610389/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(35437/250000)⟩, ⟨areaIndex (1,2,7),true,(114799/1000000)⟩, ⟨areaIndex (0,8,9),false,(273599/500000)⟩,
   ⟨areaIndex (0,3,8),false,(408227/1000000)⟩, ⟨areaIndex (4,5,7),true,(64731/500000)⟩, ⟨areaIndex (4,5,8),true,(15831/125000)⟩,
   ⟨areaIndex (3,5,7),true,(196869/1000000)⟩, ⟨areaIndex (3,4,7),true,(215511/1000000)⟩, ⟨areaIndex (3,8,9),true,(2499/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[109, 22],⟨areaIndex (1,3,4),true,(8791/12500)⟩⟩, .regular ⟨.polynomial 47,[110, 22],⟨areaIndex (1,3,5),true,(694529/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[111, 23],⟨areaIndex (2,3,5),true,(694529/1000000)⟩⟩, .regular ⟨.polynomial 0,[109, 50, 6],⟨areaIndex (1,3,7),false,(584107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[107, 7, 134],⟨areaIndex (3,7,9),false,(552439/1000000)⟩⟩, .regular ⟨.polynomial 3,[108, 5, 16],⟨areaIndex (0,8,9),false,(272733/500000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 128, 121],⟨areaIndex (1,2,4),true,(300799/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 119, 116],⟨areaIndex (2,3,7),true,(139529/500000)⟩⟩,
   .regular ⟨.polynomial 38,[123, 121, 15],⟨areaIndex (2,4,5),true,(157731/500000)⟩⟩, .regular ⟨.polynomial 7,[9, 139, 145, 140, 3],⟨areaIndex (0,3,7),true,(71247/500000)⟩⟩,
   .regular ⟨.polynomial 8,[156, 133, 155, 9, 108],⟨areaIndex (0,1,4),true,(140109/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 46, 139, 10, 107],⟨areaIndex (1,2,3),true,(129507/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(129507/1000000)⟩, ⟨areaIndex (0,1,4),true,(140109/1000000)⟩, ⟨areaIndex (0,3,7),true,(71247/500000)⟩,
   ⟨areaIndex (2,4,5),true,(157731/500000)⟩, ⟨areaIndex (2,3,7),true,(139529/500000)⟩, ⟨areaIndex (1,2,4),true,(300799/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(272733/500000)⟩, ⟨areaIndex (3,7,9),false,(552439/1000000)⟩, ⟨areaIndex (1,3,7),false,(584107/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(694529/1000000)⟩, ⟨areaIndex (1,3,5),true,(694529/1000000)⟩, ⟨areaIndex (1,3,4),true,(8791/12500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 50,[154, 136, 12, 0, 118],⟨areaIndex (2,3,8),true,(47077/500000)⟩⟩, .regular ⟨.polynomial 11,[159, 130, 149, 1, 118],⟨areaIndex (1,3,9),true,(171699/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[160, 125, 43, 13, 112],⟨areaIndex (0,3,4),true,(69581/500000)⟩⟩, .regular ⟨.polynomial 40,[15, 1, 151, 139, 121],⟨areaIndex (3,8,9),true,(100947/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 0, 152, 125, 11],⟨areaIndex (0,3,8),true,(35717/250000)⟩⟩, .regular ⟨.polynomial 16,[16, 126, 141, 27, 13],⟨areaIndex (3,4,8),true,(146287/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 127, 142, 27, 14],⟨areaIndex (3,5,8),true,(70963/500000)⟩⟩, .regular ⟨.polynomial 51,[164, 130, 154, 17, 35],⟨areaIndex (0,3,5),true,(61593/500000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 129, 151, 144, 26],⟨areaIndex (1,7,8),true,(99847/1000000)⟩⟩, .regular ⟨.polynomial 23,[130, 10, 152, 20, 4, 143, 34],⟨areaIndex (0,3,7),true,(142677/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[168, 135, 2, 26, 167, 14, 120],⟨areaIndex (0,2,7),true,(52837/500000)⟩⟩, .regular ⟨.polynomial 44,[169, 30, 3, 145, 168, 33, 121],⟨areaIndex (0,4,7),true,(122549/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(122549/1000000)⟩, ⟨areaIndex (0,2,7),true,(52837/500000)⟩, ⟨areaIndex (0,3,7),true,(142677/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(99847/1000000)⟩, ⟨areaIndex (0,3,5),true,(61593/500000)⟩, ⟨areaIndex (3,5,8),true,(70963/500000)⟩,
   ⟨areaIndex (3,4,8),true,(146287/1000000)⟩, ⟨areaIndex (0,3,8),true,(35717/250000)⟩, ⟨areaIndex (3,8,9),true,(100947/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(69581/500000)⟩, ⟨areaIndex (1,3,9),true,(171699/1000000)⟩, ⟨areaIndex (2,3,8),true,(47077/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[141, 0, 160, 139, 51, 34, 129],⟨areaIndex (4,7,9),true,(56009/500000)⟩⟩, .regular ⟨.polynomial 25,[24, 156, 10, 4, 14, 134, 131],⟨areaIndex (4,7,8),true,(104863/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 157, 6, 5, 171, 135, 132],⟨areaIndex (5,7,8),true,(97151/1000000)⟩⟩, .regular ⟨.polynomial 26,[133, 10, 151],⟨areaIndex (0,1,8),false,(644611/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[75, 159, 7],⟨areaIndex (0,1,8),true,(347471/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 132, 159],⟨areaIndex (3,7,9),false,(55151/100000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 128, 91],⟨areaIndex (1,4,5),false,(296447/500000)⟩⟩, .regular ⟨.polynomial 52,[155, 10, 140],⟨areaIndex (1,3,7),true,(285847/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 144, 141],⟨areaIndex (2,3,7),true,(140077/500000)⟩⟩, .regular ⟨.polynomial 33,[30],⟨areaIndex (3,4,5),false,(305471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[140, 158, 17, 5, 181, 139],⟨areaIndex (0,2,8),false,(128669/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[141, 159, 18, 6, 24, 134],⟨areaIndex (1,4,8),false,(639961/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(639961/1000000)⟩, ⟨areaIndex (0,2,8),false,(128669/200000)⟩, ⟨areaIndex (3,4,5),false,(305471/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(140077/500000)⟩, ⟨areaIndex (1,3,7),true,(285847/1000000)⟩, ⟨areaIndex (1,4,5),false,(296447/500000)⟩,
   ⟨areaIndex (3,7,9),false,(55151/100000)⟩, ⟨areaIndex (0,1,8),true,(347471/1000000)⟩, ⟨areaIndex (0,1,8),false,(644611/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(97151/1000000)⟩, ⟨areaIndex (4,7,8),true,(104863/1000000)⟩, ⟨areaIndex (4,7,9),true,(56009/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[142, 160, 19, 7, 178, 24],⟨areaIndex (2,3,8),true,(94317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[143, 161, 20, 8, 173, 23],⟨areaIndex (3,8,9),true,(101163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[10, 17, 169, 85, 23, 37, 20],⟨areaIndex (3,4,7),true,(111129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[11, 18, 170, 86, 19, 37, 20],⟨areaIndex (3,5,7),true,(21011/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[5, 152, 171, 17, 175, 31, 41],⟨areaIndex (4,5,7),true,(3287/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[144, 3, 170, 24, 144],⟨areaIndex (0,3,8),false,(25439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[145, 4, 171, 25, 145],⟨areaIndex (0,8,9),false,(135789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[145, 18, 173, 19, 190, 36, 171],⟨areaIndex (1,2,7),true,(22991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[1, 151, 174, 175, 27, 180],⟨areaIndex (0,3,7),true,(143289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[144, 6, 167, 13, 144],⟨areaIndex (1,3,7),false,(579083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[108, 6, 159, 13, 108],⟨areaIndex (2,3,7),false,(60389/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 156, 159, 10, 38, 158, 6],⟨areaIndex (4,5,8),true,(133269/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(133269/1000000)⟩, ⟨areaIndex (2,3,7),false,(60389/100000)⟩, ⟨areaIndex (1,3,7),false,(579083/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(143289/1000000)⟩, ⟨areaIndex (1,2,7),true,(22991/200000)⟩, ⟨areaIndex (0,8,9),false,(135789/250000)⟩,
   ⟨areaIndex (0,3,8),false,(25439/62500)⟩, ⟨areaIndex (4,5,7),true,(3287/25000)⟩, ⟨areaIndex (3,5,7),true,(21011/100000)⟩,
   ⟨areaIndex (3,4,7),true,(111129/500000)⟩, ⟨areaIndex (3,8,9),true,(101163/1000000)⟩, ⟨areaIndex (2,3,8),true,(94317/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[18, 155, 10, 157, 3, 184],⟨areaIndex (0,3,8),true,(143311/1000000)⟩⟩, .regular ⟨.polynomial 35,[158, 23],⟨areaIndex (1,3,4),true,(704713/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[159, 23],⟨areaIndex (1,3,5),true,(697001/1000000)⟩⟩, .regular ⟨.polynomial 48,[160, 24],⟨areaIndex (2,3,5),true,(697001/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[155, 7, 182],⟨areaIndex (3,7,9),false,(275449/500000)⟩⟩, .regular ⟨.polynomial 3,[156, 4, 15],⟨areaIndex (0,8,9),false,(542713/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 176, 169],⟨areaIndex (1,2,4),true,(60191/200000)⟩⟩, .regular ⟨.polynomial 49,[18, 167, 164],⟨areaIndex (2,3,7),true,(280317/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[171, 169, 15],⟨areaIndex (2,4,5),true,(7937/25000)⟩⟩, .regular ⟨.polynomial 7,[8, 187, 193, 188, 3],⟨areaIndex (0,3,7),true,(71741/500000)⟩⟩,
   .regular ⟨.polynomial 8,[204, 181, 203, 8, 156],⟨areaIndex (0,1,4),true,(140243/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 45, 187, 9, 155],⟨areaIndex (1,2,3),true,(131059/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(131059/1000000)⟩, ⟨areaIndex (0,1,4),true,(140243/1000000)⟩, ⟨areaIndex (0,3,7),true,(71741/500000)⟩,
   ⟨areaIndex (2,4,5),true,(7937/25000)⟩, ⟨areaIndex (2,3,7),true,(280317/1000000)⟩, ⟨areaIndex (1,2,4),true,(60191/200000)⟩,
   ⟨areaIndex (0,8,9),false,(542713/1000000)⟩, ⟨areaIndex (3,7,9),false,(275449/500000)⟩, ⟨areaIndex (2,3,5),true,(697001/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(697001/1000000)⟩, ⟨areaIndex (1,3,4),true,(704713/1000000)⟩, ⟨areaIndex (0,3,8),true,(143311/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[202, 184, 11, 0, 166],⟨areaIndex (2,3,8),true,(18927/200000)⟩⟩, .regular ⟨.polynomial 11,[207, 178, 197, 1, 166],⟨areaIndex (1,3,9),true,(172897/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[208, 173, 42, 12, 160],⟨areaIndex (0,3,4),true,(76427/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 1, 199, 187, 169],⟨areaIndex (3,8,9),true,(25361/250000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 0, 200, 173, 11],⟨areaIndex (0,3,8),true,(143579/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 174, 189, 26, 19],⟨areaIndex (3,4,8),true,(14887/100000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 175, 190, 26, 20],⟨areaIndex (3,5,8),true,(1821/12500)⟩⟩, .regular ⟨.polynomial 51,[212, 178, 202, 16, 36],⟨areaIndex (0,3,5),true,(123917/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 177, 199, 192, 26],⟨areaIndex (1,7,8),true,(50321/500000)⟩⟩, .regular ⟨.polynomial 23,[178, 10, 200, 19, 4, 191, 33],⟨areaIndex (0,3,7),true,(28731/200000)⟩⟩,
   .regular ⟨.polynomial 43,[216, 183, 2, 26, 215, 14, 168],⟨areaIndex (0,2,7),true,(13237/125000)⟩⟩, .regular ⟨.polynomial 44,[217, 30, 3, 193, 216, 32, 169],⟨areaIndex (0,4,7),true,(62333/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(62333/500000)⟩, ⟨areaIndex (0,2,7),true,(13237/125000)⟩, ⟨areaIndex (0,3,7),true,(28731/200000)⟩,
   ⟨areaIndex (1,7,8),true,(50321/500000)⟩, ⟨areaIndex (0,3,5),true,(123917/1000000)⟩, ⟨areaIndex (3,5,8),true,(1821/12500)⟩,
   ⟨areaIndex (3,4,8),true,(14887/100000)⟩, ⟨areaIndex (0,3,8),true,(143579/1000000)⟩, ⟨areaIndex (3,8,9),true,(25361/250000)⟩,
   ⟨areaIndex (0,3,4),true,(76427/500000)⟩, ⟨areaIndex (1,3,9),true,(172897/1000000)⟩, ⟨areaIndex (2,3,8),true,(18927/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[189, 0, 208, 187, 99, 33, 177],⟨areaIndex (4,7,9),true,(113101/1000000)⟩⟩, .regular ⟨.polynomial 25,[23, 204, 10, 4, 14, 182, 179],⟨areaIndex (4,7,8),true,(106719/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 205, 6, 5, 219, 183, 180],⟨areaIndex (5,7,8),true,(97607/1000000)⟩⟩, .regular ⟨.polynomial 26,[181, 10, 199],⟨areaIndex (0,1,8),false,(6439/10000)⟩⟩,
   .regular ⟨.polynomial 27,[123, 207, 7],⟨areaIndex (0,1,8),true,(174133/500000)⟩⟩, .regular ⟨.polynomial 29,[7, 180, 207],⟨areaIndex (3,7,9),false,(137633/250000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 176, 44],⟨areaIndex (1,4,5),false,(147733/250000)⟩⟩, .regular ⟨.polynomial 52,[203, 10, 188],⟨areaIndex (1,3,7),true,(143321/500000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 192, 189],⟨areaIndex (2,3,7),true,(56127/200000)⟩⟩, .regular ⟨.polynomial 33,[29],⟨areaIndex (3,4,5),false,(302999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[188, 206, 17, 5, 229, 187],⟨areaIndex (0,2,8),false,(642543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[189, 207, 18, 6, 24, 182],⟨areaIndex (1,4,8),false,(25569/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(25569/40000)⟩, ⟨areaIndex (0,2,8),false,(642543/1000000)⟩, ⟨areaIndex (3,4,5),false,(302999/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(56127/200000)⟩, ⟨areaIndex (1,3,7),true,(143321/500000)⟩, ⟨areaIndex (1,4,5),false,(147733/250000)⟩,
   ⟨areaIndex (3,7,9),false,(137633/250000)⟩, ⟨areaIndex (0,1,8),true,(174133/500000)⟩, ⟨areaIndex (0,1,8),false,(6439/10000)⟩,
   ⟨areaIndex (5,7,8),true,(97607/1000000)⟩, ⟨areaIndex (4,7,8),true,(106719/1000000)⟩, ⟨areaIndex (4,7,9),true,(113101/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[190, 208, 19, 7, 226, 24],⟨areaIndex (2,3,8),true,(3787/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[191, 209, 20, 8, 221, 23],⟨areaIndex (3,8,9),true,(101497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[10, 17, 217, 133, 23, 36, 20],⟨areaIndex (3,4,7),true,(114887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[11, 18, 218, 134, 19, 36, 20],⟨areaIndex (3,5,7),true,(105957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[5, 200, 219, 17, 223, 31, 40],⟨areaIndex (4,5,7),true,(132127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[192, 3, 218, 24, 192],⟨areaIndex (0,3,8),false,(40669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[193, 4, 219, 25, 193],⟨areaIndex (0,8,9),false,(542111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[193, 18, 221, 19, 238, 36, 219],⟨areaIndex (1,2,7),true,(28743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[1, 199, 222, 223, 27, 228],⟨areaIndex (0,3,7),true,(17961/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[192, 6, 215, 13, 192],⟨areaIndex (1,3,7),false,(571567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[156, 6, 207, 13, 156],⟨areaIndex (2,3,7),false,(301043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 204, 207, 10, 38, 206, 6],⟨areaIndex (4,5,8),true,(66913/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(66913/500000)⟩, ⟨areaIndex (2,3,7),false,(301043/500000)⟩, ⟨areaIndex (1,3,7),false,(571567/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(17961/125000)⟩, ⟨areaIndex (1,2,7),true,(28743/250000)⟩, ⟨areaIndex (0,8,9),false,(542111/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(40669/100000)⟩, ⟨areaIndex (4,5,7),true,(132127/1000000)⟩, ⟨areaIndex (3,5,7),true,(105957/500000)⟩,
   ⟨areaIndex (3,4,7),true,(114887/500000)⟩, ⟨areaIndex (3,8,9),true,(101497/1000000)⟩, ⟨areaIndex (2,3,8),true,(3787/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[18, 203, 10, 205, 3, 232],⟨areaIndex (0,3,8),true,(71863/500000)⟩⟩, .regular ⟨.polynomial 35,[206, 23],⟨areaIndex (1,3,4),true,(706569/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[207, 23],⟨areaIndex (1,3,5),true,(697457/1000000)⟩⟩, .regular ⟨.polynomial 48,[208, 24],⟨areaIndex (2,3,5),true,(697457/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[203, 7, 230],⟨areaIndex (3,7,9),false,(550499/1000000)⟩⟩, .regular ⟨.polynomial 3,[204, 4, 15],⟨areaIndex (0,8,9),false,(135491/250000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 224, 217],⟨areaIndex (1,2,4),true,(75243/250000)⟩⟩, .regular ⟨.polynomial 49,[18, 215, 212],⟨areaIndex (2,3,7),true,(11227/40000)⟩⟩,
   .regular ⟨.polynomial 38,[219, 217, 15],⟨areaIndex (2,4,5),true,(318127/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 235, 241, 236, 3],⟨areaIndex (0,3,7),true,(17969/125000)⟩⟩,
   .regular ⟨.polynomial 8,[252, 229, 251, 8, 204],⟨areaIndex (0,1,4),true,(70209/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 45, 235, 9, 203],⟨areaIndex (1,2,3),true,(131659/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(131659/1000000)⟩, ⟨areaIndex (0,1,4),true,(70209/500000)⟩, ⟨areaIndex (0,3,7),true,(17969/125000)⟩,
   ⟨areaIndex (2,4,5),true,(318127/1000000)⟩, ⟨areaIndex (2,3,7),true,(11227/40000)⟩, ⟨areaIndex (1,2,4),true,(75243/250000)⟩,
   ⟨areaIndex (0,8,9),false,(135491/250000)⟩, ⟨areaIndex (3,7,9),false,(550499/1000000)⟩, ⟨areaIndex (2,3,5),true,(697457/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(697457/1000000)⟩, ⟨areaIndex (1,3,4),true,(706569/1000000)⟩, ⟨areaIndex (0,3,8),true,(71863/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 50,[250, 232, 11, 0, 214],⟨areaIndex (2,3,8),true,(47397/500000)⟩⟩, .regular ⟨.polynomial 11,[255, 226, 245, 1, 214],⟨areaIndex (1,3,9),true,(2167/12500)⟩⟩,
   .regular ⟨.polynomial 12,[256, 221, 42, 12, 208],⟨areaIndex (0,3,4),true,(153607/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 1, 247, 235, 217],⟨areaIndex (3,8,9),true,(50801/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 0, 248, 221, 11],⟨areaIndex (0,3,8),true,(71887/500000)⟩⟩, .regular ⟨.polynomial 16,[15, 222, 237, 26, 19],⟨areaIndex (3,4,8),true,(4761/31250)⟩⟩,
   .regular ⟨.polynomial 17,[15, 223, 238, 26, 20],⟨areaIndex (3,5,8),true,(36991/250000)⟩⟩, .regular ⟨.polynomial 51,[260, 226, 250, 16, 36],⟨areaIndex (0,3,5),true,(311/2500)⟩⟩,
   .regular ⟨.polynomial 42,[39, 225, 247, 240, 26],⟨areaIndex (1,7,8),true,(50453/500000)⟩⟩, .regular ⟨.polynomial 23,[226, 10, 248, 19, 4, 239, 33],⟨areaIndex (0,3,7),true,(9009/62500)⟩⟩,
   .regular ⟨.polynomial 43,[264, 231, 2, 26, 263, 14, 216],⟨areaIndex (0,2,7),true,(26497/250000)⟩⟩, .regular ⟨.polynomial 44,[265, 30, 3, 241, 264, 32, 217],⟨areaIndex (0,4,7),true,(125871/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(125871/1000000)⟩, ⟨areaIndex (0,2,7),true,(26497/250000)⟩, ⟨areaIndex (0,3,7),true,(9009/62500)⟩,
   ⟨areaIndex (1,7,8),true,(50453/500000)⟩, ⟨areaIndex (0,3,5),true,(311/2500)⟩, ⟨areaIndex (3,5,8),true,(36991/250000)⟩,
   ⟨areaIndex (3,4,8),true,(4761/31250)⟩, ⟨areaIndex (0,3,8),true,(71887/500000)⟩, ⟨areaIndex (3,8,9),true,(50801/500000)⟩,
   ⟨areaIndex (0,3,4),true,(153607/1000000)⟩, ⟨areaIndex (1,3,9),true,(2167/12500)⟩, ⟨areaIndex (2,3,8),true,(47397/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[237, 0, 256, 235, 147, 33, 225],⟨areaIndex (4,7,9),true,(114187/1000000)⟩⟩, .regular ⟨.polynomial 25,[23, 252, 10, 4, 14, 230, 227],⟨areaIndex (4,7,8),true,(53533/500000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 253, 6, 5, 267, 231, 228],⟨areaIndex (5,7,8),true,(24437/250000)⟩⟩, .regular ⟨.polynomial 26,[229, 10, 247],⟨areaIndex (0,1,8),false,(128741/200000)⟩⟩,
   .regular ⟨.polynomial 27,[171, 255, 7],⟨areaIndex (0,1,8),true,(34853/100000)⟩⟩, .regular ⟨.polynomial 29,[7, 228, 255],⟨areaIndex (3,7,9),false,(550043/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 224, 44],⟨areaIndex (1,4,5),false,(146651/250000)⟩⟩, .regular ⟨.polynomial 52,[251, 10, 236],⟨areaIndex (1,3,7),true,(143453/500000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 240, 237],⟨areaIndex (2,3,7),true,(140397/500000)⟩⟩, .regular ⟨.polynomial 33,[29],⟨areaIndex (3,4,5),false,(302543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[236, 254, 17, 5, 277, 235],⟨areaIndex (0,2,8),false,(160581/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[237, 255, 18, 6, 24, 230],⟨areaIndex (1,4,8),false,(19969/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(19969/31250)⟩, ⟨areaIndex (0,2,8),false,(160581/250000)⟩, ⟨areaIndex (3,4,5),false,(302543/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(140397/500000)⟩, ⟨areaIndex (1,3,7),true,(143453/500000)⟩, ⟨areaIndex (1,4,5),false,(146651/250000)⟩,
   ⟨areaIndex (3,7,9),false,(550043/1000000)⟩, ⟨areaIndex (0,1,8),true,(34853/100000)⟩, ⟨areaIndex (0,1,8),false,(128741/200000)⟩,
   ⟨areaIndex (5,7,8),true,(24437/250000)⟩, ⟨areaIndex (4,7,8),true,(53533/500000)⟩, ⟨areaIndex (4,7,9),true,(114187/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[238, 256, 19, 7, 274, 24],⟨areaIndex (2,3,8),true,(47401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[239, 257, 20, 8, 269, 23],⟨areaIndex (3,8,9),true,(101611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[10, 17, 265, 181, 23, 36, 20],⟨areaIndex (3,4,7),true,(232619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[11, 18, 266, 182, 19, 36, 20],⟨areaIndex (3,5,7),true,(212853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[5, 248, 267, 17, 271, 31, 40],⟨areaIndex (4,5,7),true,(132331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[240, 3, 266, 24, 240],⟨areaIndex (0,3,8),false,(25411/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[240, 17, 268, 18, 285, 35, 266],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[238, 4, 261, 11, 238],⟨areaIndex (1,3,7),false,(284361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[202, 4, 253, 11, 202],⟨areaIndex (2,3,7),false,(601147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 250, 253, 8, 36, 252, 4],⟨areaIndex (4,5,8),true,(13403/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[16, 249, 8, 251, 24, 278],⟨areaIndex (0,3,8),true,(4499/31250)⟩⟩, .regular ⟨.polynomial 35,[252, 21],⟨areaIndex (1,3,4),true,(176729/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(176729/250000)⟩, ⟨areaIndex (0,3,8),true,(4499/31250)⟩, ⟨areaIndex (4,5,8),true,(13403/100000)⟩,
   ⟨areaIndex (2,3,7),false,(601147/1000000)⟩, ⟨areaIndex (1,3,7),false,(284361/500000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩,
   ⟨areaIndex (0,3,8),false,(25411/62500)⟩, ⟨areaIndex (4,5,7),true,(132331/1000000)⟩, ⟨areaIndex (3,5,7),true,(212853/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(232619/1000000)⟩, ⟨areaIndex (3,8,9),true,(101611/1000000)⟩, ⟨areaIndex (2,3,8),true,(47401/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[253, 21],⟨areaIndex (1,3,5),true,(348799/500000)⟩⟩, .regular ⟨.polynomial 48,[254, 22],⟨areaIndex (2,3,5),true,(348799/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 268, 261],⟨areaIndex (1,2,4),true,(150487/500000)⟩⟩, .regular ⟨.polynomial 49,[14, 259, 256],⟨areaIndex (2,3,7),true,(140401/500000)⟩⟩,
   .regular ⟨.polynomial 38,[263, 261, 11],⟨areaIndex (2,4,5),true,(318331/1000000)⟩⟩, .regular ⟨.polynomial 8,[295, 272, 294, 5, 247],⟨areaIndex (0,1,4),true,(2809/20000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 40, 278, 6, 246],⟨areaIndex (1,2,3),true,(131851/1000000)⟩⟩, .regular ⟨.polynomial 50,[293, 275, 8, 0, 257],⟨areaIndex (2,3,8),true,(47431/500000)⟩⟩,
   .regular ⟨.polynomial 11,[298, 269, 288, 1, 257],⟨areaIndex (1,3,9),true,(43377/250000)⟩⟩, .regular ⟨.polynomial 12,[299, 264, 37, 9, 251],⟨areaIndex (0,3,4),true,(30799/200000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 1, 290, 278, 260],⟨areaIndex (3,8,9),true,(101673/1000000)⟩⟩, .regular ⟨.polynomial 15,[37, 0, 291, 264, 29],⟨areaIndex (0,3,8),true,(8999/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(8999/62500)⟩, ⟨areaIndex (3,8,9),true,(101673/1000000)⟩, ⟨areaIndex (0,3,4),true,(30799/200000)⟩,
   ⟨areaIndex (1,3,9),true,(43377/250000)⟩, ⟨areaIndex (2,3,8),true,(47431/500000)⟩, ⟨areaIndex (1,2,3),true,(131851/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(2809/20000)⟩, ⟨areaIndex (2,4,5),true,(318331/1000000)⟩, ⟨areaIndex (2,3,7),true,(140401/500000)⟩,
   ⟨areaIndex (1,2,4),true,(150487/500000)⟩, ⟨areaIndex (2,3,5),true,(348799/500000)⟩, ⟨areaIndex (1,3,5),true,(348799/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[12, 265, 280, 21, 16],⟨areaIndex (3,4,8),true,(153637/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 266, 281, 21, 17],⟨areaIndex (3,5,8),true,(148881/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[303, 269, 293, 13, 31],⟨areaIndex (0,3,5),true,(125341/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 268, 290, 283, 21],⟨areaIndex (1,7,8),true,(20199/200000)⟩⟩,
   .regular ⟨.polynomial 23,[269, 10, 291, 16, 4, 282, 28],⟨areaIndex (0,3,7),true,(144279/1000000)⟩⟩, .regular ⟨.polynomial 43,[307, 274, 2, 22, 306, 13, 259],⟨areaIndex (0,2,7),true,(10611/100000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 293, 8, 2, 12, 271, 268],⟨areaIndex (4,7,8),true,(53583/500000)⟩⟩, .regular ⟨.polynomial 45,[18, 294, 4, 3, 308, 272, 269],⟨areaIndex (5,7,8),true,(97883/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[270, 8, 288],⟨areaIndex (0,1,8),false,(128699/200000)⟩⟩, .regular ⟨.polynomial 27,[212, 296, 5],⟨areaIndex (0,1,8),true,(348619/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 269, 296],⟨areaIndex (3,7,9),false,(137477/250000)⟩⟩, .regular ⟨.polynomial 46,[23, 265, 37],⟨areaIndex (1,4,5),false,(585801/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(585801/1000000)⟩, ⟨areaIndex (3,7,9),false,(137477/250000)⟩, ⟨areaIndex (0,1,8),true,(348619/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(128699/200000)⟩, ⟨areaIndex (5,7,8),true,(97883/1000000)⟩, ⟨areaIndex (4,7,8),true,(53583/500000)⟩,
   ⟨areaIndex (0,2,7),true,(10611/100000)⟩, ⟨areaIndex (0,3,7),true,(144279/1000000)⟩, ⟨areaIndex (1,7,8),true,(20199/200000)⟩,
   ⟨areaIndex (0,3,5),true,(125341/1000000)⟩, ⟨areaIndex (3,5,8),true,(148881/1000000)⟩, ⟨areaIndex (3,4,8),true,(153637/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 52,[292, 8, 277],⟨areaIndex (1,3,7),true,(57399/200000)⟩⟩, .regular ⟨.polynomial 53,[17, 281, 278],⟨areaIndex (2,3,7),true,(140431/500000)⟩⟩,
   .regular ⟨.polynomial 33,[24],⟨areaIndex (3,4,5),false,(151201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[277, 295, 15, 5, 318, 276],⟨areaIndex (0,2,8),false,(642087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[278, 296, 16, 6, 22, 271],⟨areaIndex (1,4,8),false,(638791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[279, 297, 17, 7, 315, 22],⟨areaIndex (2,3,8),true,(5929/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[280, 298, 18, 8, 310, 21],⟨areaIndex (3,8,9),true,(101677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[10, 15, 306, 222, 21, 31, 18],⟨areaIndex (3,4,7),true,(116827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[11, 16, 307, 223, 17, 31, 18],⟨areaIndex (3,5,7),true,(213701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[5, 289, 308, 15, 312, 28, 35],⟨areaIndex (4,5,7),true,(132417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[281, 3, 307, 22, 281],⟨areaIndex (0,3,8),false,(40651/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[278, 3, 301, 10, 278],⟨areaIndex (1,3,7),false,(567687/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(567687/1000000)⟩, ⟨areaIndex (0,3,8),false,(40651/100000)⟩, ⟨areaIndex (4,5,7),true,(132417/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(213701/1000000)⟩, ⟨areaIndex (3,4,7),true,(116827/500000)⟩, ⟨areaIndex (3,8,9),true,(101677/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5929/62500)⟩, ⟨areaIndex (1,4,8),false,(638791/1000000)⟩, ⟨areaIndex (0,2,8),false,(642087/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(151201/500000)⟩, ⟨areaIndex (2,3,7),true,(140431/500000)⟩, ⟨areaIndex (1,3,7),true,(57399/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[242, 3, 293, 10, 242],⟨areaIndex (2,3,7),false,(600299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 290, 293, 7, 32, 292, 3],⟨areaIndex (4,5,8),true,(134137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[15, 289, 7, 291, 21, 318],⟨areaIndex (0,3,8),true,(28809/200000)⟩⟩, .regular ⟨.polynomial 35,[292, 20],⟨areaIndex (1,3,4),true,(88377/125000)⟩⟩,
   .regular ⟨.polynomial 47,[293, 20],⟨areaIndex (1,3,5),true,(697733/1000000)⟩⟩, .regular ⟨.polynomial 48,[294, 21],⟨areaIndex (2,3,5),true,(697733/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 298, 295],⟨areaIndex (2,3,7),true,(8777/31250)⟩⟩, .regular ⟨.polynomial 38,[302, 300, 9],⟨areaIndex (2,4,5),true,(318417/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[334, 311, 333, 4, 286],⟨areaIndex (0,1,4),true,(7023/50000)⟩⟩, .regular ⟨.polynomial 39,[42, 36, 317, 5, 285],⟨areaIndex (1,2,3),true,(131911/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[332, 314, 7, 0, 296],⟨areaIndex (2,3,8),true,(94883/1000000)⟩⟩, .regular ⟨.polynomial 11,[337, 308, 327, 1, 296],⟨areaIndex (1,3,9),true,(86777/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(86777/500000)⟩, ⟨areaIndex (2,3,8),true,(94883/1000000)⟩, ⟨areaIndex (1,2,3),true,(131911/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(7023/50000)⟩, ⟨areaIndex (2,4,5),true,(318417/1000000)⟩, ⟨areaIndex (2,3,7),true,(8777/31250)⟩,
   ⟨areaIndex (2,3,5),true,(697733/1000000)⟩, ⟨areaIndex (1,3,5),true,(697733/1000000)⟩, ⟨areaIndex (1,3,4),true,(88377/125000)⟩,
   ⟨areaIndex (0,3,8),true,(28809/200000)⟩, ⟨areaIndex (4,5,8),true,(134137/1000000)⟩, ⟨areaIndex (2,3,7),false,(600299/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[338, 303, 33, 8, 290],⟨areaIndex (0,3,4),true,(3867/25000)⟩⟩, .regular ⟨.polynomial 40,[10, 1, 329, 317, 299],⟨areaIndex (3,8,9),true,(1589/15625)⟩⟩,
   .regular ⟨.polynomial 15,[33, 0, 330, 303, 27],⟨areaIndex (0,3,8),true,(2881/20000)⟩⟩, .regular ⟨.polynomial 16,[11, 304, 319, 19, 15],⟨areaIndex (3,4,8),true,(154103/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 305, 320, 19, 16],⟨areaIndex (3,5,8),true,(149313/1000000)⟩⟩, .regular ⟨.polynomial 51,[342, 308, 332, 12, 29],⟨areaIndex (0,3,5),true,(62767/500000)⟩⟩,
   .regular ⟨.polynomial 42,[32, 307, 329, 322, 19],⟨areaIndex (1,7,8),true,(12629/125000)⟩⟩, .regular ⟨.polynomial 23,[308, 10, 330, 15, 4, 321, 26],⟨areaIndex (0,3,7),true,(144353/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[346, 313, 2, 61, 345, 13, 298],⟨areaIndex (0,2,7),true,(53069/500000)⟩⟩, .regular ⟨.polynomial 25,[17, 332, 8, 2, 12, 310, 307],⟨areaIndex (4,7,8),true,(107263/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 333, 4, 3, 347, 311, 308],⟨areaIndex (5,7,8),true,(3917/40000)⟩⟩, .regular ⟨.polynomial 26,[309, 8, 327],⟨areaIndex (0,1,8),false,(643429/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(643429/1000000)⟩, ⟨areaIndex (5,7,8),true,(3917/40000)⟩, ⟨areaIndex (4,7,8),true,(107263/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(53069/500000)⟩, ⟨areaIndex (0,3,7),true,(144353/1000000)⟩, ⟨areaIndex (1,7,8),true,(12629/125000)⟩,
   ⟨areaIndex (0,3,5),true,(62767/500000)⟩, ⟨areaIndex (3,5,8),true,(149313/1000000)⟩, ⟨areaIndex (3,4,8),true,(154103/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(2881/20000)⟩, ⟨areaIndex (3,8,9),true,(1589/15625)⟩, ⟨areaIndex (0,3,4),true,(3867/25000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[251, 335, 5],⟨areaIndex (0,1,8),true,(21791/62500)⟩⟩, .regular ⟨.polynomial 29,[5, 308, 335],⟨areaIndex (3,7,9),false,(274917/500000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 304, 35],⟨areaIndex (1,4,5),false,(14639/25000)⟩⟩, .regular ⟨.polynomial 52,[331, 8, 316],⟨areaIndex (1,3,7),true,(35879/125000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 320, 317],⟨areaIndex (2,3,7),true,(280883/1000000)⟩⟩, .regular ⟨.polynomial 54,[318, 15, 316],⟨areaIndex (3,7,9),true,(17981/62500)⟩⟩,
   .regular ⟨.polynomial 33,[24],⟨areaIndex (3,4,5),false,(302267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[317, 335, 16, 6, 358, 316],⟨areaIndex (0,2,8),false,(160503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[318, 336, 17, 7, 23, 311],⟨areaIndex (1,4,8),false,(638723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[319, 337, 18, 8, 355, 23],⟨areaIndex (2,3,8),true,(23721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[320, 338, 19, 9, 350, 22],⟨areaIndex (3,8,9),true,(101697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[11, 16, 346, 262, 22, 31, 19],⟨areaIndex (3,4,7),true,(23411/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(23411/100000)⟩, ⟨areaIndex (3,8,9),true,(101697/1000000)⟩, ⟨areaIndex (2,3,8),true,(23721/250000)⟩,
   ⟨areaIndex (1,4,8),false,(638723/1000000)⟩, ⟨areaIndex (0,2,8),false,(160503/250000)⟩, ⟨areaIndex (3,4,5),false,(302267/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(17981/62500)⟩, ⟨areaIndex (2,3,7),true,(280883/1000000)⟩, ⟨areaIndex (1,3,7),true,(35879/125000)⟩,
   ⟨areaIndex (1,4,5),false,(14639/25000)⟩, ⟨areaIndex (3,7,9),false,(274917/500000)⟩, ⟨areaIndex (0,1,8),true,(21791/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[12, 17, 347, 263, 18, 31, 19],⟨areaIndex (3,5,7),true,(3343/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[5, 329, 348, 16, 352, 29, 35],⟨areaIndex (4,5,7),true,(66227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[321, 8, 348, 18, 321],⟨areaIndex (0,3,7),false,(406491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[318, 3, 341, 11, 318],⟨areaIndex (1,3,7),false,(567231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[282, 3, 333, 11, 282],⟨areaIndex (2,3,7),false,(37503/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 330, 333, 7, 33, 332, 3],⟨areaIndex (4,5,8),true,(5367/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[16, 329, 7, 331, 22, 358],⟨areaIndex (0,3,8),true,(144083/1000000)⟩⟩, .regular ⟨.polynomial 35,[332, 21],⟨areaIndex (1,3,4),true,(707113/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[333, 21],⟨areaIndex (1,3,5),true,(27911/40000)⟩⟩, .regular ⟨.polynomial 48,[334, 22],⟨areaIndex (2,3,5),true,(27911/40000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 338, 335],⟨areaIndex (2,3,7),true,(70221/250000)⟩⟩, .regular ⟨.polynomial 38,[342, 340, 9],⟨areaIndex (2,4,5),true,(159227/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(159227/500000)⟩, ⟨areaIndex (2,3,7),true,(70221/250000)⟩, ⟨areaIndex (2,3,5),true,(27911/40000)⟩,
   ⟨areaIndex (1,3,5),true,(27911/40000)⟩, ⟨areaIndex (1,3,4),true,(707113/1000000)⟩, ⟨areaIndex (0,3,8),true,(144083/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(5367/40000)⟩, ⟨areaIndex (2,3,7),false,(37503/62500)⟩, ⟨areaIndex (1,3,7),false,(567231/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(406491/1000000)⟩, ⟨areaIndex (4,5,7),true,(66227/500000)⟩, ⟨areaIndex (3,5,7),true,(3343/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 8,[374, 351, 373, 4, 326],⟨areaIndex (0,1,4),true,(140469/1000000)⟩⟩, .regular ⟨.polynomial 39,[82, 37, 357, 5, 325],⟨areaIndex (1,2,3),true,(131937/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[372, 354, 7, 0, 336],⟨areaIndex (2,3,8),true,(94893/1000000)⟩⟩, .regular ⟨.polynomial 11,[377, 348, 367, 1, 336],⟨areaIndex (1,3,9),true,(86787/500000)⟩⟩,
   .regular ⟨.polynomial 12,[378, 343, 34, 8, 330],⟨areaIndex (0,3,4),true,(15483/100000)⟩⟩, .regular ⟨.polynomial 40,[10, 1, 369, 357, 339],⟨areaIndex (3,8,9),true,(101707/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[34, 0, 370, 343, 28],⟨areaIndex (0,3,8),true,(72043/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 344, 359, 19, 15],⟨areaIndex (3,4,8),true,(154317/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 345, 360, 19, 16],⟨areaIndex (3,5,8),true,(149481/1000000)⟩⟩, .regular ⟨.polynomial 51,[382, 348, 372, 12, 30],⟨areaIndex (0,3,5),true,(15699/125000)⟩⟩,
   .regular ⟨.polynomial 55,[285, 347, 369, 30, 19],⟨areaIndex (1,7,8),true,(20209/200000)⟩⟩, .regular ⟨.polynomial 23,[348, 10, 370, 15, 4, 361, 26],⟨areaIndex (0,3,7),true,(144389/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(144389/1000000)⟩, ⟨areaIndex (1,7,8),true,(20209/200000)⟩, ⟨areaIndex (0,3,5),true,(15699/125000)⟩,
   ⟨areaIndex (3,5,8),true,(149481/1000000)⟩, ⟨areaIndex (3,4,8),true,(154317/1000000)⟩, ⟨areaIndex (0,3,8),true,(72043/500000)⟩,
   ⟨areaIndex (3,8,9),true,(101707/1000000)⟩, ⟨areaIndex (0,3,4),true,(15483/100000)⟩, ⟨areaIndex (1,3,9),true,(86787/500000)⟩,
   ⟨areaIndex (2,3,8),true,(94893/1000000)⟩, ⟨areaIndex (1,2,3),true,(131937/1000000)⟩, ⟨areaIndex (0,1,4),true,(140469/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 43,[386, 353, 2, 101, 385, 13, 338],⟨areaIndex (0,2,7),true,(106147/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 372, 8, 2, 12, 350, 347],⟨areaIndex (4,7,8),true,(107293/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 373, 4, 3, 387, 351, 348],⟨areaIndex (5,7,8),true,(48969/500000)⟩⟩, .regular ⟨.polynomial 26,[349, 8, 367],⟨areaIndex (0,1,8),false,(643393/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[291, 375, 5],⟨areaIndex (0,1,8),true,(348669/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 348, 375],⟨areaIndex (3,7,9),false,(274899/500000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 344, 35],⟨areaIndex (1,4,5),false,(36583/62500)⟩⟩, .regular ⟨.polynomial 52,[371, 8, 356],⟨areaIndex (1,3,7),true,(57409/200000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 360, 357],⟨areaIndex (2,3,7),true,(280893/1000000)⟩⟩, .regular ⟨.polynomial 54,[358, 15, 356],⟨areaIndex (3,7,9),true,(287707/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[24],⟨areaIndex (3,4,5),false,(12089/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[357, 375, 16, 6, 398, 356],⟨areaIndex (0,2,8),false,(160493/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(160493/250000)⟩, ⟨areaIndex (3,4,5),false,(12089/40000)⟩, ⟨areaIndex (3,7,9),true,(287707/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(280893/1000000)⟩, ⟨areaIndex (1,3,7),true,(57409/200000)⟩, ⟨areaIndex (1,4,5),false,(36583/62500)⟩,
   ⟨areaIndex (3,7,9),false,(274899/500000)⟩, ⟨areaIndex (0,1,8),true,(348669/1000000)⟩, ⟨areaIndex (0,1,8),false,(643393/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(48969/500000)⟩, ⟨areaIndex (4,7,8),true,(107293/1000000)⟩, ⟨areaIndex (0,2,7),true,(106147/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[358, 376, 17, 7, 23, 351],⟨areaIndex (1,4,8),false,(319343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[359, 377, 18, 8, 395, 23],⟨areaIndex (2,3,8),true,(47447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[10, 15, 385, 301, 21, 30, 18],⟨areaIndex (3,4,7),true,(117151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[11, 16, 386, 302, 17, 30, 18],⟨areaIndex (3,5,7),true,(5351/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[4, 368, 387, 15, 391, 28, 34],⟨areaIndex (4,5,7),true,(33117/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[360, 7, 387, 17, 360],⟨areaIndex (0,3,7),false,(5081/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[357, 3, 380, 10, 357],⟨areaIndex (1,3,7),false,(567039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[321, 3, 372, 10, 321],⟨areaIndex (2,3,7),false,(14999/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 369, 372, 6, 32, 371, 3],⟨areaIndex (4,5,8),true,(13419/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[15, 368, 27, 370, 21, 397],⟨areaIndex (0,3,8),true,(72051/500000)⟩⟩,
   .regular ⟨.polynomial 35,[371, 20],⟨areaIndex (1,3,4),true,(707143/1000000)⟩⟩, .regular ⟨.polynomial 47,[372, 20],⟨areaIndex (1,3,5),true,(174447/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(174447/250000)⟩, ⟨areaIndex (1,3,4),true,(707143/1000000)⟩, ⟨areaIndex (0,3,8),true,(72051/500000)⟩,
   ⟨areaIndex (4,5,8),true,(13419/100000)⟩, ⟨areaIndex (2,3,7),false,(14999/25000)⟩, ⟨areaIndex (1,3,7),false,(567039/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(5081/12500)⟩, ⟨areaIndex (4,5,7),true,(33117/250000)⟩, ⟨areaIndex (3,5,7),true,(5351/25000)⟩,
   ⟨areaIndex (3,4,7),true,(117151/500000)⟩, ⟨areaIndex (2,3,8),true,(47447/500000)⟩, ⟨areaIndex (1,4,8),false,(319343/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[10, 376, 373],⟨areaIndex (2,3,7),true,(140447/500000)⟩⟩, .regular ⟨.polynomial 38,[380, 378, 8],⟨areaIndex (2,4,5),true,(79617/250000)⟩⟩,
   .regular ⟨.polynomial 8,[412, 389, 411, 3, 364],⟨areaIndex (0,1,4),true,(140471/1000000)⟩⟩, .regular ⟨.polynomial 39,[120, 35, 395, 4, 363],⟨areaIndex (1,2,3),true,(65973/500000)⟩⟩,
   .regular ⟨.polynomial 50,[410, 392, 6, 0, 374],⟨areaIndex (2,3,8),true,(47449/500000)⟩⟩, .regular ⟨.polynomial 11,[415, 386, 405, 1, 374],⟨areaIndex (1,3,9),true,(173581/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[416, 381, 32, 7, 368],⟨areaIndex (0,3,4),true,(1239/8000)⟩⟩, .regular ⟨.polynomial 40,[9, 1, 407, 395, 377],⟨areaIndex (3,8,9),true,(6357/62500)⟩⟩,
   .regular ⟨.polynomial 15,[32, 0, 408, 381, 26],⟨areaIndex (0,3,8),true,(18013/125000)⟩⟩, .regular ⟨.polynomial 16,[10, 382, 397, 18, 14],⟨areaIndex (3,4,8),true,(77203/500000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 383, 398, 18, 15],⟨areaIndex (3,5,8),true,(37387/250000)⟩⟩, .regular ⟨.polynomial 51,[420, 386, 410, 11, 28],⟨areaIndex (0,3,5),true,(31411/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(31411/250000)⟩, ⟨areaIndex (3,5,8),true,(37387/250000)⟩, ⟨areaIndex (3,4,8),true,(77203/500000)⟩,
   ⟨areaIndex (0,3,8),true,(18013/125000)⟩, ⟨areaIndex (3,8,9),true,(6357/62500)⟩, ⟨areaIndex (0,3,4),true,(1239/8000)⟩,
   ⟨areaIndex (1,3,9),true,(173581/1000000)⟩, ⟨areaIndex (2,3,8),true,(47449/500000)⟩, ⟨areaIndex (1,2,3),true,(65973/500000)⟩,
   ⟨areaIndex (0,1,4),true,(140471/1000000)⟩, ⟨areaIndex (2,4,5),true,(79617/250000)⟩, ⟨areaIndex (2,3,7),true,(140447/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 55,[323, 385, 407, 28, 18],⟨areaIndex (1,7,8),true,(101051/1000000)⟩⟩, .regular ⟨.polynomial 23,[386, 10, 408, 14, 4, 399, 24],⟨areaIndex (0,3,7),true,(28881/200000)⟩⟩,
   .regular ⟨.polynomial 43,[424, 391, 2, 139, 423, 13, 376],⟨areaIndex (0,2,7),true,(53077/500000)⟩⟩, .regular ⟨.polynomial 25,[16, 410, 8, 2, 12, 388, 385],⟨areaIndex (4,7,8),true,(107303/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 411, 4, 3, 425, 389, 386],⟨areaIndex (5,7,8),true,(48973/500000)⟩⟩, .regular ⟨.polynomial 26,[387, 8, 405],⟨areaIndex (0,1,8),false,(5147/8000)⟩⟩,
   .regular ⟨.polynomial 27,[329, 413, 5],⟨areaIndex (0,1,8),true,(13947/40000)⟩⟩, .regular ⟨.polynomial 29,[5, 386, 413],⟨areaIndex (3,7,9),false,(274891/500000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 382, 33],⟨areaIndex (1,4,5),false,(73157/125000)⟩⟩, .regular ⟨.polynomial 52,[409, 8, 394],⟨areaIndex (1,3,7),true,(287051/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 398, 395],⟨areaIndex (2,3,7),true,(140449/500000)⟩⟩, .regular ⟨.polynomial 54,[396, 15, 394],⟨areaIndex (3,7,9),true,(8991/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(8991/31250)⟩, ⟨areaIndex (2,3,7),true,(140449/500000)⟩, ⟨areaIndex (1,3,7),true,(287051/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(73157/125000)⟩, ⟨areaIndex (3,7,9),false,(274891/500000)⟩, ⟨areaIndex (0,1,8),true,(13947/40000)⟩,
   ⟨areaIndex (0,1,8),false,(5147/8000)⟩, ⟨areaIndex (5,7,8),true,(48973/500000)⟩, ⟨areaIndex (4,7,8),true,(107303/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(53077/500000)⟩, ⟨areaIndex (0,3,7),true,(28881/200000)⟩, ⟨areaIndex (1,7,8),true,(101051/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[394, 412, 15, 5, 435, 393],⟨areaIndex (0,2,8),false,(20061/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[395, 413, 16, 6, 22, 388],⟨areaIndex (1,4,8),false,(638667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[8, 13, 421, 337, 19, 27, 16],⟨areaIndex (3,4,7),true,(234377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[9, 14, 422, 338, 15, 27, 16],⟨areaIndex (3,5,7),true,(53523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[3, 404, 423, 13, 427, 26, 31],⟨areaIndex (4,5,7),true,(66237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[396, 5, 423, 15, 396],⟨areaIndex (0,3,7),false,(16259/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[397, 22, 423, 21, 441, 26, 422],⟨areaIndex (1,2,8),true,(106803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[394, 4, 417, 9, 394],⟨areaIndex (1,3,7),false,(141741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[358, 4, 409, 9, 358],⟨areaIndex (2,3,7),false,(149977/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 406, 409, 28, 31, 408, 4],⟨areaIndex (4,5,8),true,(134197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[14, 405, 26, 407, 20, 434],⟨areaIndex (0,3,8),true,(144111/1000000)⟩⟩, .regular ⟨.polynomial 35,[408, 19],⟨areaIndex (1,3,4),true,(707153/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(707153/1000000)⟩, ⟨areaIndex (0,3,8),true,(144111/1000000)⟩, ⟨areaIndex (4,5,8),true,(134197/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(149977/250000)⟩, ⟨areaIndex (1,3,7),false,(141741/250000)⟩, ⟨areaIndex (1,2,8),true,(106803/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(16259/40000)⟩, ⟨areaIndex (4,5,7),true,(66237/500000)⟩, ⟨areaIndex (3,5,7),true,(53523/250000)⟩,
   ⟨areaIndex (3,4,7),true,(234377/1000000)⟩, ⟨areaIndex (1,4,8),false,(638667/1000000)⟩, ⟨areaIndex (0,2,8),false,(20061/31250)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 47,[409, 19],⟨areaIndex (1,3,5),true,(174449/250000)⟩⟩, .regular ⟨.polynomial 48,[410, 20],⟨areaIndex (2,3,5),true,(174449/250000)⟩⟩,
   .regular ⟨.polynomial 1,[408, 3, 426],⟨areaIndex (0,1,8),false,(80421/125000)⟩⟩, .regular ⟨.polynomial 38,[418, 416, 10],⟨areaIndex (2,4,5),true,(159237/500000)⟩⟩,
   .regular ⟨.polynomial 8,[450, 427, 449, 4, 402],⟨areaIndex (0,1,4),true,(17559/125000)⟩⟩, .regular ⟨.polynomial 39,[158, 35, 433, 5, 401],⟨areaIndex (1,2,3),true,(2639/20000)⟩⟩,
   .regular ⟨.polynomial 50,[448, 430, 7, 0, 412],⟨areaIndex (2,3,8),true,(949/10000)⟩⟩, .regular ⟨.polynomial 11,[453, 424, 443, 1, 412],⟨areaIndex (1,3,9),true,(10849/62500)⟩⟩,
   .regular ⟨.polynomial 12,[454, 419, 32, 8, 406],⟨areaIndex (0,3,4),true,(154913/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 1, 445, 433, 415],⟨areaIndex (3,8,9),true,(50857/500000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 419, 434, 19, 14],⟨areaIndex (3,4,8),true,(3861/25000)⟩⟩, .regular ⟨.polynomial 17,[10, 420, 435, 19, 15],⟨areaIndex (3,5,8),true,(74789/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(74789/500000)⟩, ⟨areaIndex (3,4,8),true,(3861/25000)⟩, ⟨areaIndex (3,8,9),true,(50857/500000)⟩,
   ⟨areaIndex (0,3,4),true,(154913/1000000)⟩, ⟨areaIndex (1,3,9),true,(10849/62500)⟩, ⟨areaIndex (2,3,8),true,(949/10000)⟩,
   ⟨areaIndex (1,2,3),true,(2639/20000)⟩, ⟨areaIndex (0,1,4),true,(17559/125000)⟩, ⟨areaIndex (2,4,5),true,(159237/500000)⟩,
   ⟨areaIndex (0,1,8),false,(80421/125000)⟩, ⟨areaIndex (2,3,5),true,(174449/250000)⟩, ⟨areaIndex (1,3,5),true,(174449/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 51,[457, 423, 447, 11, 27],⟨areaIndex (0,3,5),true,(125661/1000000)⟩⟩, .regular ⟨.polynomial 55,[360, 422, 444, 27, 19],⟨areaIndex (1,7,8),true,(101053/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[423, 9, 445, 14, 15, 436, 24],⟨areaIndex (0,3,7),true,(36103/250000)⟩⟩, .regular ⟨.polynomial 56,[432, 32, 451, 20, 342, 439, 420],⟨areaIndex (1,8,9),true,(130373/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[462, 429, 3, 177, 461, 29, 414],⟨areaIndex (0,2,7),true,(26539/250000)⟩⟩, .regular ⟨.polynomial 25,[17, 448, 8, 3, 12, 426, 423],⟨areaIndex (4,7,8),true,(107309/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 449, 5, 4, 463, 427, 424],⟨areaIndex (5,7,8),true,(97949/1000000)⟩⟩, .regular ⟨.polynomial 27,[366, 450, 5],⟨areaIndex (0,1,8),true,(348677/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 423, 450],⟨areaIndex (3,7,9),false,(21991/40000)⟩⟩, .regular ⟨.polynomial 52,[445, 7, 430],⟨areaIndex (1,3,7),true,(287053/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[444, 8, 4],⟨areaIndex (1,4,8),true,(150681/500000)⟩⟩, .regular ⟨.polynomial 53,[16, 435, 432],⟨areaIndex (2,3,7),true,(2809/10000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2809/10000)⟩, ⟨areaIndex (1,4,8),true,(150681/500000)⟩, ⟨areaIndex (1,3,7),true,(287053/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(21991/40000)⟩, ⟨areaIndex (0,1,8),true,(348677/1000000)⟩, ⟨areaIndex (5,7,8),true,(97949/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(107309/1000000)⟩, ⟨areaIndex (0,2,7),true,(26539/250000)⟩, ⟨areaIndex (1,8,9),true,(130373/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(36103/250000)⟩, ⟨areaIndex (1,7,8),true,(101053/1000000)⟩, ⟨areaIndex (0,3,5),true,(125661/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 58,[437, 436, 5],⟨areaIndex (2,5,8),true,(283949/1000000)⟩⟩, .regular ⟨.polynomial 54,[434, 15, 432],⟨areaIndex (3,7,9),true,(143857/500000)⟩⟩,
   .regular ⟨.polynomial 33,[24],⟨areaIndex (3,4,5),false,(75551/250000)⟩⟩, .regular ⟨.polynomial 34,[23],⟨areaIndex (2,3,4),false,(340763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[434, 452, 29, 8, 475, 433],⟨areaIndex (0,2,8),false,(80243/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[26, 15, 460, 376, 20, 29, 18],⟨areaIndex (3,4,7),true,(234409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[27, 16, 461, 377, 17, 29, 18],⟨areaIndex (3,5,7),true,(6691/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[2, 443, 462, 14, 466, 27, 33],⟨areaIndex (4,5,7),true,(132477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[435, 22, 461, 33, 479, 26, 460],⟨areaIndex (1,2,8),true,(26701/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[432, 3, 455, 11, 478, 20, 468],⟨areaIndex (0,5,7),true,(24099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[433, 4, 456, 12, 433],⟨areaIndex (1,3,7),false,(141733/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[0, 444, 21, 459, 34, 4],⟨areaIndex (3,5,8),true,(14959/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(14959/100000)⟩, ⟨areaIndex (1,3,7),false,(141733/250000)⟩, ⟨areaIndex (0,5,7),true,(24099/250000)⟩,
   ⟨areaIndex (1,2,8),true,(26701/250000)⟩, ⟨areaIndex (4,5,7),true,(132477/1000000)⟩, ⟨areaIndex (3,5,7),true,(6691/31250)⟩,
   ⟨areaIndex (3,4,7),true,(234409/1000000)⟩, ⟨areaIndex (0,2,8),false,(80243/125000)⟩, ⟨areaIndex (2,3,4),false,(340763/500000)⟩,
   ⟨areaIndex (3,4,5),false,(75551/250000)⟩, ⟨areaIndex (3,7,9),true,(143857/500000)⟩, ⟨areaIndex (2,5,8),true,(283949/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[398, 5, 449, 12, 398],⟨areaIndex (2,3,7),false,(37493/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[399, 6, 450, 13, 9, 10],⟨areaIndex (3,4,7),false,(494169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[400, 7, 451, 14, 400],⟨areaIndex (3,5,7),false,(5331/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[401, 3, 14, 32, 11, 12],⟨areaIndex (3,4,8),false,(428477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 449, 452, 33, 36, 451, 8],⟨areaIndex (4,5,8),true,(671/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[20, 448, 31, 450, 26, 477],⟨areaIndex (0,3,8),true,(72057/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(72057/500000)⟩, ⟨areaIndex (4,5,8),true,(671/5000)⟩, ⟨areaIndex (3,4,8),false,(428477/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(5331/10000)⟩, ⟨areaIndex (3,4,7),false,(494169/1000000)⟩, ⟨areaIndex (2,3,7),false,(37493/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(348677/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(36103/250000)⟩, ⟨areaIndex (0,3,8),true,(72057/500000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(24099/250000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩,
   ⟨areaIndex (1,2,8),true,(26701/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(707153/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(287053/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(150681/500000)⟩, ⟨areaIndex (1,8,9),true,(130373/1000000)⟩, ⟨areaIndex (2,3,4),false,(340763/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(75551/250000)⟩, ⟨areaIndex (3,4,7),true,(234409/1000000)⟩, ⟨areaIndex (3,4,7),false,(494169/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(428477/1000000)⟩, ⟨areaIndex (3,5,7),false,(5331/10000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(143857/500000)⟩, ⟨areaIndex (3,8,9),true,(50857/500000)⟩, ⟨areaIndex (4,5,7),true,(132477/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(671/5000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmmStage0
