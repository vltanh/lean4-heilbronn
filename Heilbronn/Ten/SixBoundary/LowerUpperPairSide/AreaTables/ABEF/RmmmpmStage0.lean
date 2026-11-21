module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519185642973/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519185642973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 1 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 2 1 3 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 2 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 7 1 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 0 2 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 2 4 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 5 0 2 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 5 2 3 4 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 8 0 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 3 0 4 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 3 0 4 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 4 0 1 3 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 4 1 3 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 7 0 1 3 4

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 7 1 3 4 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 0 1 2 3

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,3,5)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,1,3,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,2,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-1),[(0,4,5),(0,5,7)]), ((-1156/625),[(0,4,5)]), ((1156/625),[(4,5,7)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 7)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 9 0 2 3 4

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (3,4,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (1,5,8) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,4,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,5,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (3,4,7) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,5,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,4,7,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 42, 28],⟨areaIndex (0,1,8),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 43, 23],⟨areaIndex (0,2,8),false,(713361/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 21],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 25, 18],⟨areaIndex (2,4,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 47, 53, 49, 9],⟨areaIndex (0,1,7),true,(50307/500000)⟩⟩, .regular ⟨.polynomial 5,[54, 32, 53, 35, 7],⟨areaIndex (0,1,4),true,(139237/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 32, 1, 34, 5],⟨areaIndex (1,3,7),true,(106409/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 28, 54, 38, 11],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 1, 51, 0, 15],⟨areaIndex (2,3,7),true,(11729/100000)⟩⟩, .regular ⟨.polynomial 9,[58, 30, 50, 1, 14],⟨areaIndex (1,3,9),true,(653/6250)⟩⟩,
   .regular ⟨.polynomial 10,[57, 27, 54, 35, 10],⟨areaIndex (0,3,4),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 11,[41, 23, 4, 26, 8],⟨areaIndex (1,3,8),true,(21779/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(21779/200000)⟩, ⟨areaIndex (0,3,4),true,(133709/1000000)⟩, ⟨areaIndex (1,3,9),true,(653/6250)⟩,
   ⟨areaIndex (2,3,7),true,(11729/100000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (1,3,7),true,(106409/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(139237/1000000)⟩, ⟨areaIndex (0,1,7),true,(50307/500000)⟩, ⟨areaIndex (2,4,8),false,(170893/250000)⟩,
   ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (0,2,8),false,(713361/1000000)⟩, ⟨areaIndex (0,1,8),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 24, 3, 27, 9],⟨areaIndex (2,3,8),true,(13797/125000)⟩⟩, .regular ⟨.polynomial 13,[29, 63, 32, 62, 4, 7, 14],⟨areaIndex (0,1,7),true,(61421/500000)⟩⟩,
   .regular ⟨.polynomial 14,[26, 64, 40, 61, 2, 59, 12],⟨areaIndex (1,3,7),true,(29199/250000)⟩⟩, .regular ⟨.polynomial 15,[50, 58, 34, 64, 48, 4, 20],⟨areaIndex (1,4,7),true,(114441/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 55, 33, 2, 43, 59, 18],⟨areaIndex (0,4,7),true,(106491/1000000)⟩⟩, .regular ⟨.polynomial 17,[37, 66, 57, 9, 63, 47, 19],⟨areaIndex (0,2,4),true,(74571/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 3, 37, 67, 1, 10, 21],⟨areaIndex (0,2,7),true,(104201/1000000)⟩⟩, .regular ⟨.polynomial 19,[66, 46, 44, 67, 8, 53, 21],⟨areaIndex (0,2,4),true,(30359/200000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 54, 39, 49, 11, 47, 21],⟨areaIndex (1,5,7),true,(118313/1000000)⟩⟩, .regular ⟨.polynomial 21,[68, 47, 64, 53, 2, 9, 20],⟨areaIndex (2,3,7),true,(36659/250000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 43, 32, 69, 60, 47, 22],⟨areaIndex (0,4,9),true,(35667/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 44, 59, 48, 0, 1, 28],⟨areaIndex (4,7,9),true,(106037/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(106037/1000000)⟩, ⟨areaIndex (0,4,9),true,(35667/250000)⟩, ⟨areaIndex (2,3,7),true,(36659/250000)⟩,
   ⟨areaIndex (1,5,7),true,(118313/1000000)⟩, ⟨areaIndex (0,2,4),true,(30359/200000)⟩, ⟨areaIndex (0,2,7),true,(104201/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(74571/500000)⟩, ⟨areaIndex (0,4,7),true,(106491/1000000)⟩, ⟨areaIndex (1,4,7),true,(114441/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(29199/250000)⟩, ⟨areaIndex (0,1,7),true,(61421/500000)⟩, ⟨areaIndex (2,3,8),true,(13797/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 43, 9, 4, 67, 59, 25],⟨areaIndex (0,1,7),true,(124449/1000000)⟩⟩, .regular ⟨.polynomial 25,[37, 60, 51, 50, 13, 44, 21],⟨areaIndex (1,3,7),true,(60943/500000)⟩⟩,
   .regular ⟨.polynomial 26,[75, 45, 15, 59, 20, 4, 29],⟨areaIndex (0,2,7),true,(1089/10000)⟩⟩, .regular ⟨.polynomial 27,[44, 60, 54, 5, 56, 46, 30],⟨areaIndex (2,5,7),true,(99161/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[78, 40, 20, 65, 75, 54, 35],⟨areaIndex (2,7,8),true,(18853/200000)⟩⟩, .regular ⟨.polynomial 29,[78, 35, 31],⟨areaIndex (0,3,5),false,(2548/3125)⟩⟩,
   .regular ⟨.polynomial 30,[37, 72, 18],⟨areaIndex (0,1,8),false,(84823/125000)⟩⟩, .regular ⟨.polynomial 31,[6, 68, 57],⟨areaIndex (0,1,8),true,(310449/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 68, 50],⟨areaIndex (0,2,9),true,(2949/10000)⟩⟩, .regular ⟨.polynomial 33,[52, 51, 9],⟨areaIndex (2,4,9),true,(292037/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 5, 42],⟨areaIndex (2,5,8),true,(143213/500000)⟩⟩, .regular ⟨.polynomial 35,[27],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (2,5,8),true,(143213/500000)⟩, ⟨areaIndex (2,4,9),true,(292037/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(2949/10000)⟩, ⟨areaIndex (0,1,8),true,(310449/1000000)⟩, ⟨areaIndex (0,1,8),false,(84823/125000)⟩,
   ⟨areaIndex (0,3,5),false,(2548/3125)⟩, ⟨areaIndex (2,7,8),true,(18853/200000)⟩, ⟨areaIndex (2,5,7),true,(99161/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1089/10000)⟩, ⟨areaIndex (1,3,7),true,(60943/500000)⟩, ⟨areaIndex (0,1,7),true,(124449/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[61],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 37,[63],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[46, 13, 82, 14, 33, 42],⟨areaIndex (1,4,7),false,(467869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,5, false⟩,[47, 28, 82, 8, 46, 10],⟨areaIndex (0,5,8),false,(170809/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[48, 29, 83, 9, 89, 43],⟨areaIndex (1,5,8),false,(93953/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[49, 30, 84, 10, 9, 73, 63],⟨areaIndex (2,8,9),true,(11797/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[12, 69, 80, 18, 49, 2],⟨areaIndex (0,5,7),false,(141779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[13, 70, 81, 19, 91, 36, 31],⟨areaIndex (2,3,7),true,(93511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[14, 71, 82, 20, 12, 76, 2],⟨areaIndex (2,7,9),true,(125249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[15, 72, 83, 21, 87, 36, 57],⟨areaIndex (3,7,9),true,(1876/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,3, false⟩,[52, 2, 90, 20, 52],⟨areaIndex (0,3,7),false,(603439/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(603439/1000000)⟩, ⟨areaIndex (3,7,9),true,(1876/15625)⟩, ⟨areaIndex (2,7,9),true,(125249/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93511/500000)⟩, ⟨areaIndex (0,5,7),false,(141779/250000)⟩, ⟨areaIndex (2,8,9),true,(11797/100000)⟩,
   ⟨areaIndex (1,5,8),false,(93953/125000)⟩, ⟨areaIndex (0,5,8),false,(170809/250000)⟩, ⟨areaIndex (1,4,7),false,(467869/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[0, 60, 85, 90, 18, 4],⟨areaIndex (0,5,8),false,(651441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,4, false⟩,[1, 61, 86, 91, 43, 52, 9],⟨areaIndex (1,4,8),false,(669323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[2, 62, 87, 92, 97, 5],⟨areaIndex (2,3,8),true,(6789/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[3, 63, 88, 93, 18, 72, 5],⟨areaIndex (2,8,9),true,(64543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[2, 61, 78, 36, 44, 77, 1],⟨areaIndex (2,3,7),true,(9621/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 62, 79, 37, 84, 19, 1],⟨areaIndex (2,7,9),true,(5073/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[12, 62, 80, 33, 60, 5],⟨areaIndex (0,5,7),false,(554473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[56, 71, 74, 2, 105, 104, 49],⟨areaIndex (0,1,7),true,(167507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[57, 72, 75, 3, 61, 45],⟨areaIndex (0,3,7),false,(35911/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[58, 73, 76, 4, 21, 86, 84],⟨areaIndex (1,5,7),true,(168449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[59, 74, 77, 5, 59],⟨areaIndex (3,4,7),false,(73019/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[60, 75, 78, 6, 20, 21],⟨areaIndex (4,5,7),false,(14893/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(14893/62500)⟩, ⟨areaIndex (3,4,7),false,(73019/125000)⟩, ⟨areaIndex (1,5,7),true,(168449/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(35911/62500)⟩, ⟨areaIndex (0,1,7),true,(167507/1000000)⟩, ⟨areaIndex (0,5,7),false,(554473/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(5073/40000)⟩, ⟨areaIndex (2,3,7),true,(9621/50000)⟩, ⟨areaIndex (2,8,9),true,(64543/500000)⟩,
   ⟨areaIndex (2,3,8),true,(6789/50000)⟩, ⟨areaIndex (1,4,8),false,(669323/1000000)⟩, ⟨areaIndex (0,5,8),false,(651441/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[23, 73, 25, 9, 61, 80],⟨areaIndex (2,4,8),false,(126883/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 70, 73, 76, 91, 35],⟨areaIndex (1,3,8),true,(129893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 71, 74, 77, 87, 9],⟨areaIndex (2,3,8),true,(70561/500000)⟩⟩, .support 38 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1156/625)⟩ [3, 8] ⟨areaIndex (0,4,5),false,(68061/200000)⟩,
   .regular ⟨.polynomial 39,[35, 76],⟨areaIndex (0,2,3),true,(138823/200000)⟩⟩, .regular ⟨.polynomial 40,[36, 77],⟨areaIndex (2,3,4),true,(138823/200000)⟩⟩,
   .regular ⟨.polynomial 41,[37, 78],⟨areaIndex (2,3,5),true,(138823/200000)⟩⟩, .regular ⟨.polynomial 42,[74, 11, 110],⟨areaIndex (1,3,7),false,(108493/250000)⟩⟩,
   .regular ⟨.polynomial 0,[75, 110, 6],⟨areaIndex (0,1,8),false,(328793/500000)⟩⟩, .regular ⟨.polynomial 6,[118, 95, 13, 7, 0],⟨areaIndex (1,3,7),true,(131237/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[120, 91, 5, 101, 74],⟨areaIndex (1,2,3),true,(105477/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 91, 117, 5, 34],⟨areaIndex (0,2,4),true,(152031/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(152031/1000000)⟩, ⟨areaIndex (1,2,3),true,(105477/1000000)⟩, ⟨areaIndex (1,3,7),true,(131237/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(328793/500000)⟩, ⟨areaIndex (1,3,7),false,(108493/250000)⟩, ⟨areaIndex (2,3,5),true,(138823/200000)⟩,
   ⟨areaIndex (2,3,4),true,(138823/200000)⟩, ⟨areaIndex (0,2,3),true,(138823/200000)⟩, ⟨areaIndex (0,4,5),false,(68061/200000)⟩,
   ⟨areaIndex (2,3,8),true,(70561/500000)⟩, ⟨areaIndex (1,3,8),true,(129893/1000000)⟩, ⟨areaIndex (2,4,8),false,(126883/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[121, 84, 114, 2, 15],⟨areaIndex (1,3,8),true,(133571/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 90, 117, 7, 36],⟨areaIndex (0,3,4),true,(142343/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 11, 116, 8, 79],⟨areaIndex (3,4,8),true,(94111/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 87, 117, 22, 18],⟨areaIndex (2,3,8),true,(143493/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 93, 116, 10, 37],⟨areaIndex (0,3,4),true,(128581/500000)⟩⟩, .regular ⟨.polynomial 48,[123, 94, 117, 10, 38],⟨areaIndex (0,3,5),true,(239221/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 90, 121, 104, 10],⟨areaIndex (0,7,8),true,(47843/500000)⟩⟩, .regular ⟨.polynomial 50,[21, 91, 105, 93, 11],⟨areaIndex (5,7,8),true,(5993/62500)⟩⟩,
   .regular ⟨.polynomial 15,[115, 123, 99, 129, 113, 3, 85],⟨areaIndex (1,4,7),true,(127207/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 108, 15, 129, 4, 45, 83],⟨areaIndex (0,2,4),true,(3333/20000)⟩⟩,
   .regular ⟨.polynomial 25,[94, 117, 108, 16, 9, 101, 21],⟨areaIndex (1,3,7),true,(33741/250000)⟩⟩, .regular ⟨.polynomial 26,[132, 102, 6, 116, 77, 30, 86],⟨areaIndex (0,2,7),true,(25773/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(25773/200000)⟩, ⟨areaIndex (1,3,7),true,(33741/250000)⟩, ⟨areaIndex (0,2,4),true,(3333/20000)⟩,
   ⟨areaIndex (1,4,7),true,(127207/1000000)⟩, ⟨areaIndex (5,7,8),true,(5993/62500)⟩, ⟨areaIndex (0,7,8),true,(47843/500000)⟩,
   ⟨areaIndex (0,3,5),true,(239221/1000000)⟩, ⟨areaIndex (0,3,4),true,(128581/500000)⟩, ⟨areaIndex (2,3,8),true,(143493/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94111/1000000)⟩, ⟨areaIndex (0,3,4),true,(142343/1000000)⟩, ⟨areaIndex (1,3,8),true,(133571/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[134, 96, 13, 5, 19, 110, 91],⟨areaIndex (2,7,8),true,(94601/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 121, 8, 31, 3, 38, 90],⟨areaIndex (4,7,9),true,(130287/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[93, 128, 13],⟨areaIndex (0,1,8),false,(163477/250000)⟩⟩, .regular ⟨.polynomial 31,[31, 8, 113],⟨areaIndex (0,1,8),true,(356193/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 9, 3],⟨areaIndex (0,2,8),true,(19947/62500)⟩⟩, .regular ⟨.polynomial 32,[5, 125, 35],⟨areaIndex (0,2,9),true,(34869/100000)⟩⟩,
   .regular ⟨.polynomial 53,[132, 11, 102],⟨areaIndex (0,3,7),true,(140843/500000)⟩⟩, .regular ⟨.polynomial 33,[110, 37, 5],⟨areaIndex (2,4,9),true,(10941/31250)⟩⟩,
   .regular ⟨.polynomial 54,[17, 104, 101],⟨areaIndex (3,4,7),true,(280111/1000000)⟩⟩, .regular ⟨.polynomial 35,[22],⟨areaIndex (1,2,5),true,(105477/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[30],⟨areaIndex (0,1,5),false,(68061/200000)⟩⟩, .regular ⟨.polynomial 36,[28],⟨areaIndex (3,4,5),false,(61177/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(61177/200000)⟩, ⟨areaIndex (0,1,5),false,(68061/200000)⟩, ⟨areaIndex (1,2,5),true,(105477/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(280111/1000000)⟩, ⟨areaIndex (2,4,9),true,(10941/31250)⟩, ⟨areaIndex (0,3,7),true,(140843/500000)⟩,
   ⟨areaIndex (0,2,9),true,(34869/100000)⟩, ⟨areaIndex (0,2,8),true,(19947/62500)⟩, ⟨areaIndex (0,1,8),true,(356193/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(163477/250000)⟩, ⟨areaIndex (4,7,9),true,(130287/1000000)⟩, ⟨areaIndex (2,7,8),true,(94601/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[30],⟨areaIndex (2,4,5),false,(61177/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,5, false⟩,[104, 24, 139, 9, 2, 67],⟨areaIndex (0,5,8),false,(641491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,3, true⟩,[105, 25, 140, 10, 105],⟨areaIndex (1,3,8),false,(215643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[106, 26, 141, 11, 93, 102],⟨areaIndex (1,4,8),false,(643081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[107, 27, 142, 12, 10, 131, 121],⟨areaIndex (2,8,9),true,(32947/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[14, 127, 22, 45, 6, 3],⟨areaIndex (0,5,7),false,(101237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[15, 128, 23, 46, 37, 31, 26],⟨areaIndex (2,3,7),true,(49733/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[16, 129, 24, 47, 13, 134, 2],⟨areaIndex (2,7,9),true,(1393/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,3, false⟩,[109, 1, 13, 20, 109],⟨areaIndex (0,3,7),false,(142891/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[110, 29, 147, 16, 28, 39],⟨areaIndex (3,4,8),true,(56403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[1, 118, 27, 148, 16, 127, 2],⟨areaIndex (2,8,9),true,(142137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[7, 116, 133, 26, 138, 15, 0],⟨areaIndex (2,7,9),true,(69951/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(69951/500000)⟩, ⟨areaIndex (2,8,9),true,(142137/1000000)⟩, ⟨areaIndex (3,4,8),true,(56403/500000)⟩,
   ⟨areaIndex (0,3,7),false,(142891/250000)⟩, ⟨areaIndex (2,7,9),true,(1393/10000)⟩, ⟨areaIndex (2,3,7),true,(49733/250000)⟩,
   ⟨areaIndex (0,5,7),false,(101237/200000)⟩, ⟨areaIndex (2,8,9),true,(32947/250000)⟩, ⟨areaIndex (1,4,8),false,(643081/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(215643/500000)⟩, ⟨areaIndex (0,5,8),false,(641491/1000000)⟩, ⟨areaIndex (2,4,5),false,(61177/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[109, 15, 127, 5, 158, 157, 102],⟨areaIndex (0,1,7),true,(83927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[110, 16, 128, 6, 114, 32],⟨areaIndex (0,3,7),false,(538597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[111, 17, 129, 7, 16, 139, 137],⟨areaIndex (1,5,7),true,(8423/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[112, 18, 130, 8, 112],⟨areaIndex (3,4,7),false,(14441/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[113, 19, 131, 9, 15, 16],⟨areaIndex (4,5,7),false,(58977/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 122, 125, 7, 143, 30],⟨areaIndex (1,3,8),true,(13809/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[2, 123, 126, 8, 48, 11],⟨areaIndex (2,3,8),true,(150601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 124, 127, 9, 136, 23, 7],⟨areaIndex (2,8,9),true,(71777/500000)⟩⟩,
   .support 38 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1156/625)⟩ [3, 14] ⟨areaIndex (0,4,5),false,(81199/250000)⟩, .regular ⟨.polynomial 39,[32, 129],⟨areaIndex (0,2,3),true,(694451/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[33, 130],⟨areaIndex (2,3,4),true,(694451/1000000)⟩⟩, .regular ⟨.polynomial 41,[34, 131],⟨areaIndex (2,3,5),true,(694451/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(694451/1000000)⟩, ⟨areaIndex (2,3,4),true,(694451/1000000)⟩, ⟨areaIndex (0,2,3),true,(694451/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(81199/250000)⟩, ⟨areaIndex (2,8,9),true,(71777/500000)⟩, ⟨areaIndex (2,3,8),true,(150601/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(13809/100000)⟩, ⟨areaIndex (4,5,7),false,(58977/250000)⟩, ⟨areaIndex (3,4,7),false,(14441/25000)⟩,
   ⟨areaIndex (1,5,7),true,(8423/50000)⟩, ⟨areaIndex (0,3,7),false,(538597/1000000)⟩, ⟨areaIndex (0,1,7),true,(83927/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[127, 11, 29],⟨areaIndex (1,3,7),false,(430939/1000000)⟩⟩, .regular ⟨.polynomial 0,[128, 163, 7],⟨areaIndex (0,1,8),false,(649389/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 148, 42],⟨areaIndex (1,5,8),true,(89337/250000)⟩⟩, .regular ⟨.polynomial 3,[124, 8, 17],⟨areaIndex (2,4,8),false,(121233/200000)⟩⟩,
   .regular ⟨.polynomial 57,[174, 46, 172, 6, 131],⟨areaIndex (0,2,5),true,(49309/500000)⟩⟩, .regular ⟨.polynomial 6,[174, 151, 16, 11, 3],⟨areaIndex (1,3,7),true,(67541/500000)⟩⟩,
   .regular ⟨.polynomial 7,[176, 147, 8, 157, 130],⟨areaIndex (1,2,3),true,(52761/500000)⟩⟩, .regular ⟨.polynomial 58,[0, 147, 33, 8, 90],⟨areaIndex (1,2,4),true,(93051/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[177, 140, 170, 2, 18],⟨areaIndex (1,3,8),true,(71579/500000)⟩⟩, .regular ⟨.polynomial 45,[52, 14, 171, 10, 134],⟨areaIndex (3,4,8),true,(114873/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[52, 15, 172, 10, 135],⟨areaIndex (3,5,8),true,(111869/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 143, 173, 28, 21],⟨areaIndex (2,3,8),true,(154261/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(154261/1000000)⟩, ⟨areaIndex (3,5,8),true,(111869/1000000)⟩, ⟨areaIndex (3,4,8),true,(114873/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(71579/500000)⟩, ⟨areaIndex (1,2,4),true,(93051/1000000)⟩, ⟨areaIndex (1,2,3),true,(52761/500000)⟩,
   ⟨areaIndex (1,3,7),true,(67541/500000)⟩, ⟨areaIndex (0,2,5),true,(49309/500000)⟩, ⟨areaIndex (2,4,8),false,(121233/200000)⟩,
   ⟨areaIndex (1,5,8),true,(89337/250000)⟩, ⟨areaIndex (0,1,8),false,(649389/1000000)⟩, ⟨areaIndex (1,3,7),false,(430939/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[50, 149, 172, 13, 35],⟨areaIndex (0,3,4),true,(52361/200000)⟩⟩, .regular ⟨.polynomial 48,[8, 150, 173, 13, 36],⟨areaIndex (0,3,5),true,(241121/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 146, 43, 160, 13],⟨areaIndex (0,7,8),true,(48507/500000)⟩⟩, .regular ⟨.polynomial 60,[12, 147, 161, 4, 36],⟨areaIndex (5,7,8),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 45, 155, 185, 169, 3, 141],⟨areaIndex (1,4,7),true,(6399/50000)⟩⟩, .regular ⟨.polynomial 19,[19, 164, 18, 185, 4, 43, 139],⟨areaIndex (0,2,4),true,(10451/62500)⟩⟩,
   .regular ⟨.polynomial 25,[150, 10, 164, 19, 9, 157, 14],⟨areaIndex (1,3,7),true,(28557/200000)⟩⟩, .regular ⟨.polynomial 26,[188, 158, 6, 172, 133, 36, 142],⟨areaIndex (0,2,7),true,(65181/500000)⟩⟩,
   .regular ⟨.polynomial 27,[157, 173, 167, 37, 169, 159, 143],⟨areaIndex (2,5,7),true,(5267/50000)⟩⟩, .regular ⟨.polynomial 28,[191, 153, 14, 6, 23, 167, 148],⟨areaIndex (2,7,8),true,(237/2500)⟩⟩,
   .regular ⟨.polynomial 29,[191, 47, 144],⟨areaIndex (0,3,5),false,(636479/1000000)⟩⟩, .regular ⟨.polynomial 30,[150, 185, 14],⟨areaIndex (0,1,8),false,(644321/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(644321/1000000)⟩, ⟨areaIndex (0,3,5),false,(636479/1000000)⟩, ⟨areaIndex (2,7,8),true,(237/2500)⟩,
   ⟨areaIndex (2,5,7),true,(5267/50000)⟩, ⟨areaIndex (0,2,7),true,(65181/500000)⟩, ⟨areaIndex (1,3,7),true,(28557/200000)⟩,
   ⟨areaIndex (0,2,4),true,(10451/62500)⟩, ⟨areaIndex (1,4,7),true,(6399/50000)⟩, ⟨areaIndex (5,7,8),true,(101179/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(48507/500000)⟩, ⟨areaIndex (0,3,5),true,(241121/1000000)⟩, ⟨areaIndex (0,3,4),true,(52361/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[35, 9, 170],⟨areaIndex (0,1,8),true,(89467/250000)⟩⟩, .regular ⟨.polynomial 52,[5, 10, 3],⟨areaIndex (0,2,8),true,(5034/15625)⟩⟩,
   .regular ⟨.polynomial 32,[6, 182, 38],⟨areaIndex (0,2,9),true,(5676/15625)⟩⟩, .regular ⟨.polynomial 53,[189, 12, 159],⟨areaIndex (0,3,7),true,(141507/500000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 174, 157],⟨areaIndex (1,4,8),true,(15699/50000)⟩⟩, .regular ⟨.polynomial 34,[8, 7, 13],⟨areaIndex (2,5,8),true,(301319/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 162, 159],⟨areaIndex (3,4,7),true,(300873/1000000)⟩⟩, .regular ⟨.polynomial 35,[24],⟨areaIndex (1,2,5),true,(52761/500000)⟩⟩,
   .regular ⟨.polynomial 55,[35],⟨areaIndex (0,1,5),false,(81199/250000)⟩⟩, .regular ⟨.polynomial 37,[34],⟨areaIndex (2,4,5),false,(305549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,3, true⟩,[161, 25, 196, 9, 161],⟨areaIndex (1,3,8),false,(429611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[11, 181, 20, 46, 37, 28, 23],⟨areaIndex (2,3,7),true,(203223/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(203223/1000000)⟩, ⟨areaIndex (1,3,8),false,(429611/1000000)⟩, ⟨areaIndex (2,4,5),false,(305549/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(81199/250000)⟩, ⟨areaIndex (1,2,5),true,(52761/500000)⟩, ⟨areaIndex (3,4,7),true,(300873/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(301319/1000000)⟩, ⟨areaIndex (1,4,8),true,(15699/50000)⟩, ⟨areaIndex (0,3,7),true,(141507/500000)⟩,
   ⟨areaIndex (0,2,9),true,(5676/15625)⟩, ⟨areaIndex (0,2,8),true,(5034/15625)⟩, ⟨areaIndex (0,1,8),true,(89467/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[12, 182, 21, 47, 9, 187, 40],⟨areaIndex (2,7,9),true,(145179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[162, 25, 199, 11, 23, 37],⟨areaIndex (3,5,8),true,(7073/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[48, 170, 23, 200, 40, 2],⟨areaIndex (2,3,8),true,(77501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[49, 171, 24, 201, 12, 180, 2],⟨areaIndex (2,8,9),true,(37169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[161, 9, 179, 4, 210, 209, 154],⟨areaIndex (0,1,7),true,(84041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[162, 10, 180, 5, 166, 28],⟨areaIndex (0,3,7),false,(106361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[163, 11, 181, 6, 10, 191, 189],⟨areaIndex (1,5,7),true,(168491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[126, 5, 13, 4, 164, 183],⟨areaIndex (2,4,8),false,(148603/250000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 176],⟨areaIndex (0,2,3),true,(13893/20000)⟩⟩, .regular ⟨.polynomial 40,[23, 177],⟨areaIndex (2,3,4),true,(13893/20000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 178],⟨areaIndex (2,3,5),true,(13893/20000)⟩⟩, .regular ⟨.polynomial 42,[174, 6, 19],⟨areaIndex (1,3,7),false,(429383/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(429383/1000000)⟩, ⟨areaIndex (2,3,5),true,(13893/20000)⟩, ⟨areaIndex (2,3,4),true,(13893/20000)⟩,
   ⟨areaIndex (0,2,3),true,(13893/20000)⟩, ⟨areaIndex (2,4,8),false,(148603/250000)⟩, ⟨areaIndex (1,5,7),true,(168491/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(106361/200000)⟩, ⟨areaIndex (0,1,7),true,(84041/500000)⟩, ⟨areaIndex (2,8,9),true,(37169/250000)⟩,
   ⟨areaIndex (2,3,8),true,(77501/500000)⟩, ⟨areaIndex (3,5,8),true,(7073/62500)⟩, ⟨areaIndex (2,7,9),true,(145179/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[10, 180, 32],⟨areaIndex (3,5,7),true,(307347/1000000)⟩⟩, .regular ⟨.polynomial 57,[219, 35, 217, 4, 176],⟨areaIndex (0,2,5),true,(2471/25000)⟩⟩,
   .regular ⟨.polynomial 63,[219, 210, 218, 37, 27],⟨areaIndex (0,1,4),true,(69829/500000)⟩⟩, .regular ⟨.polynomial 7,[221, 192, 6, 202, 175],⟨areaIndex (1,2,3),true,(105549/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 192, 20, 6, 135],⟨areaIndex (1,2,4),true,(11639/125000)⟩⟩, .regular ⟨.polynomial 44,[222, 185, 215, 34, 11],⟨areaIndex (1,3,8),true,(146333/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 15, 216, 8, 179],⟨areaIndex (3,4,8),true,(14619/125000)⟩⟩, .regular ⟨.polynomial 46,[10, 187, 217, 19, 13],⟨areaIndex (2,3,8),true,(19627/125000)⟩⟩,
   .regular ⟨.polynomial 47,[38, 193, 216, 10, 22],⟨areaIndex (0,3,4),true,(131163/500000)⟩⟩, .regular ⟨.polynomial 64,[225, 194, 217, 206, 34],⟨areaIndex (1,4,5),true,(114993/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 195, 218, 11, 24],⟨areaIndex (0,3,5),true,(120757/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 196, 219, 12, 36],⟨areaIndex (2,4,5),true,(115941/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(115941/1000000)⟩, ⟨areaIndex (0,3,5),true,(120757/500000)⟩, ⟨areaIndex (1,4,5),true,(114993/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(131163/500000)⟩, ⟨areaIndex (2,3,8),true,(19627/125000)⟩, ⟨areaIndex (3,4,8),true,(14619/125000)⟩,
   ⟨areaIndex (1,3,8),true,(146333/1000000)⟩, ⟨areaIndex (1,2,4),true,(11639/125000)⟩, ⟨areaIndex (1,2,3),true,(105549/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(69829/500000)⟩, ⟨areaIndex (0,2,5),true,(2471/25000)⟩, ⟨areaIndex (3,5,7),true,(307347/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[37, 26, 10, 197, 13],⟨areaIndex (0,4,5),false,(26673/100000)⟩⟩, .regular ⟨.polynomial 49,[20, 193, 33, 207, 13],⟨areaIndex (0,7,8),true,(48851/500000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 194, 208, 13, 14],⟨areaIndex (5,7,8),true,(103061/1000000)⟩⟩, .regular ⟨.polynomial 65,[34, 195, 209, 8, 28],⟨areaIndex (4,7,8),true,(18657/200000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 36, 203, 233, 217, 7, 189],⟨areaIndex (1,4,7),true,(128191/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 7, 19, 233, 8, 33, 187],⟨areaIndex (0,2,4),true,(10867/62500)⟩⟩,
   .regular ⟨.polynomial 25,[198, 13, 212, 20, 12, 205, 22],⟨areaIndex (1,3,7),true,(29229/200000)⟩⟩, .regular ⟨.polynomial 26,[236, 206, 10, 220, 16, 31, 190],⟨areaIndex (0,2,7),true,(6559/50000)⟩⟩,
   .regular ⟨.polynomial 27,[205, 221, 10, 32, 217, 207, 191],⟨areaIndex (2,5,7),true,(1687/15625)⟩⟩, .regular ⟨.polynomial 28,[239, 201, 17, 7, 24, 215, 196],⟨areaIndex (2,7,8),true,(94907/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[239, 37, 192],⟨areaIndex (0,3,5),false,(62097/100000)⟩⟩, .regular ⟨.polynomial 30,[198, 233, 17],⟨areaIndex (0,1,8),false,(320573/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(320573/500000)⟩, ⟨areaIndex (0,3,5),false,(62097/100000)⟩, ⟨areaIndex (2,7,8),true,(94907/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(1687/15625)⟩, ⟨areaIndex (0,2,7),true,(6559/50000)⟩, ⟨areaIndex (1,3,7),true,(29229/200000)⟩,
   ⟨areaIndex (0,2,4),true,(10867/62500)⟩, ⟨areaIndex (1,4,7),true,(128191/1000000)⟩, ⟨areaIndex (4,7,8),true,(18657/200000)⟩,
   ⟨areaIndex (5,7,8),true,(103061/1000000)⟩, ⟨areaIndex (0,7,8),true,(48851/500000)⟩, ⟨areaIndex (0,4,5),false,(26673/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 52,[4, 10, 2],⟨areaIndex (0,2,8),true,(323789/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 229, 36],⟨areaIndex (0,2,9),true,(369359/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[236, 12, 206],⟨areaIndex (0,3,7),true,(141851/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 5, 12],⟨areaIndex (2,5,8),true,(19121/62500)⟩⟩,
   .regular ⟨.polynomial 54,[21, 208, 12],⟨areaIndex (3,4,7),true,(303237/1000000)⟩⟩, .regular ⟨.polynomial 35,[25],⟨areaIndex (1,2,5),true,(105549/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[17],⟨areaIndex (0,1,5),false,(26673/100000)⟩⟩, .regular ⟨.polynomial 37,[33],⟨areaIndex (2,4,5),false,(6107/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 226, 18, 39, 35, 28, 24],⟨areaIndex (2,3,7),true,(51123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[9, 227, 19, 40, 7, 232, 41],⟨areaIndex (2,7,9),true,(73841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[207, 26, 244, 9, 25, 36],⟨areaIndex (3,4,8),true,(11763/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[208, 27, 245, 10, 24, 36],⟨areaIndex (3,5,8),true,(28499/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(28499/250000)⟩, ⟨areaIndex (3,4,8),true,(11763/100000)⟩, ⟨areaIndex (2,7,9),true,(73841/500000)⟩,
   ⟨areaIndex (2,3,7),true,(51123/250000)⟩, ⟨areaIndex (2,4,5),false,(6107/20000)⟩, ⟨areaIndex (0,1,5),false,(26673/100000)⟩,
   ⟨areaIndex (1,2,5),true,(105549/1000000)⟩, ⟨areaIndex (3,4,7),true,(303237/1000000)⟩, ⟨areaIndex (2,5,8),true,(19121/62500)⟩,
   ⟨areaIndex (0,3,7),true,(141851/500000)⟩, ⟨areaIndex (0,2,9),true,(369359/1000000)⟩, ⟨areaIndex (0,2,8),true,(323789/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[42, 216, 22, 246, 39, 3],⟨areaIndex (2,3,8),true,(78619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[43, 217, 23, 247, 11, 226, 3],⟨areaIndex (2,8,9),true,(150891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[207, 9, 225, 5, 256, 255, 35],⟨areaIndex (0,1,7),true,(21031/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[208, 10, 226, 6, 212, 30],⟨areaIndex (0,3,7),false,(132497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[209, 11, 227, 7, 10, 237, 30],⟨areaIndex (1,5,7),true,(10669/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[172, 5, 13, 4, 210, 29],⟨areaIndex (2,4,8),false,(589431/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 222],⟨areaIndex (0,2,3),true,(694757/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 223],⟨areaIndex (2,3,4),true,(694757/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 224],⟨areaIndex (2,3,5),true,(694757/1000000)⟩⟩, .regular ⟨.polynomial 42,[220, 6, 18],⟨areaIndex (1,3,7),false,(428529/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 226, 30],⟨areaIndex (3,4,7),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 62,[11, 227, 32],⟨areaIndex (3,5,7),true,(310057/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(310057/1000000)⟩, ⟨areaIndex (3,4,7),true,(60783/200000)⟩, ⟨areaIndex (1,3,7),false,(428529/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(694757/1000000)⟩, ⟨areaIndex (2,3,4),true,(694757/1000000)⟩, ⟨areaIndex (0,2,3),true,(694757/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(589431/1000000)⟩, ⟨areaIndex (1,5,7),true,(10669/62500)⟩, ⟨areaIndex (0,3,7),false,(132497/250000)⟩,
   ⟨areaIndex (0,1,7),true,(21031/125000)⟩, ⟨areaIndex (2,8,9),true,(150891/1000000)⟩, ⟨areaIndex (2,3,8),true,(78619/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 57,[266, 37, 264, 5, 223],⟨areaIndex (0,2,5),true,(98893/1000000)⟩⟩, .regular ⟨.polynomial 5,[266, 39, 265, 247, 219],⟨areaIndex (0,1,4),true,(145779/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[268, 239, 7, 249, 222],⟨areaIndex (1,2,3),true,(105563/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 39, 21, 7, 182],⟨areaIndex (1,2,4),true,(94343/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[269, 232, 262, 33, 12],⟨areaIndex (1,3,8),true,(5897/40000)⟩⟩, .regular ⟨.polynomial 45,[44, 16, 263, 9, 226],⟨areaIndex (3,4,8),true,(23541/200000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 234, 264, 21, 14],⟨areaIndex (2,3,8),true,(39449/250000)⟩⟩, .regular ⟨.polynomial 47,[37, 240, 263, 11, 23],⟨areaIndex (0,3,4),true,(264557/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[272, 241, 264, 253, 33],⟨areaIndex (1,4,5),true,(23573/200000)⟩⟩, .regular ⟨.polynomial 48,[8, 242, 265, 12, 25],⟨areaIndex (0,3,5),true,(6043/25000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 243, 266, 13, 35],⟨areaIndex (2,4,5),true,(118861/1000000)⟩⟩, .regular ⟨.polynomial 48,[36, 27, 10, 244, 14],⟨areaIndex (0,4,5),false,(259683/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(259683/1000000)⟩, ⟨areaIndex (2,4,5),true,(118861/1000000)⟩, ⟨areaIndex (0,3,5),true,(6043/25000)⟩,
   ⟨areaIndex (1,4,5),true,(23573/200000)⟩, ⟨areaIndex (0,3,4),true,(264557/1000000)⟩, ⟨areaIndex (2,3,8),true,(39449/250000)⟩,
   ⟨areaIndex (3,4,8),true,(23541/200000)⟩, ⟨areaIndex (1,3,8),true,(5897/40000)⟩, ⟨areaIndex (1,2,4),true,(94343/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(105563/1000000)⟩, ⟨areaIndex (0,1,4),true,(145779/1000000)⟩, ⟨areaIndex (0,2,5),true,(98893/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[21, 240, 33, 254, 14],⟨areaIndex (0,7,8),true,(49041/500000)⟩⟩, .regular ⟨.polynomial 67,[44, 241, 255, 14, 15],⟨areaIndex (4,7,8),true,(5861/62500)⟩⟩,
   .regular ⟨.polynomial 50,[21, 242, 256, 14, 16],⟨areaIndex (5,7,8),true,(20867/200000)⟩⟩, .regular ⟨.polynomial 15,[11, 36, 250, 280, 264, 7, 236],⟨areaIndex (1,4,7),true,(128881/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 7, 20, 280, 8, 34, 234],⟨areaIndex (0,2,4),true,(88077/500000)⟩⟩, .regular ⟨.polynomial 25,[245, 13, 259, 21, 12, 252, 23],⟨areaIndex (1,3,7),true,(36941/250000)⟩⟩,
   .regular ⟨.polynomial 26,[283, 253, 10, 267, 16, 33, 237],⟨areaIndex (0,2,7),true,(13301/100000)⟩⟩, .regular ⟨.polynomial 27,[252, 268, 10, 34, 264, 254, 238],⟨areaIndex (2,5,7),true,(108787/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[286, 248, 17, 7, 25, 262, 243],⟨areaIndex (2,7,8),true,(18993/200000)⟩⟩, .regular ⟨.polynomial 29,[286, 38, 239],⟨areaIndex (0,3,5),false,(70363/125000)⟩⟩,
   .regular ⟨.polynomial 30,[245, 280, 17],⟨areaIndex (0,1,8),false,(320027/500000)⟩⟩, .regular ⟨.polynomial 52,[4, 10, 2],⟨areaIndex (0,2,8),true,(326057/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(326057/1000000)⟩, ⟨areaIndex (0,1,8),false,(320027/500000)⟩, ⟨areaIndex (0,3,5),false,(70363/125000)⟩,
   ⟨areaIndex (2,7,8),true,(18993/200000)⟩, ⟨areaIndex (2,5,7),true,(108787/1000000)⟩, ⟨areaIndex (0,2,7),true,(13301/100000)⟩,
   ⟨areaIndex (1,3,7),true,(36941/250000)⟩, ⟨areaIndex (0,2,4),true,(88077/500000)⟩, ⟨areaIndex (1,4,7),true,(128881/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(20867/200000)⟩, ⟨areaIndex (4,7,8),true,(5861/62500)⟩, ⟨areaIndex (0,7,8),true,(49041/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[5, 276, 38],⟨areaIndex (0,2,9),true,(93423/250000)⟩⟩, .regular ⟨.polynomial 53,[283, 12, 253],⟨areaIndex (0,3,7),true,(142041/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 5, 11],⟨areaIndex (2,5,8),true,(308087/1000000)⟩⟩, .regular ⟨.polynomial 54,[21, 255, 13],⟨areaIndex (3,4,7),true,(304481/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[25],⟨areaIndex (1,2,5),true,(105563/1000000)⟩⟩, .regular ⟨.polynomial 55,[17],⟨areaIndex (0,1,5),false,(259683/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[34],⟨areaIndex (2,4,5),false,(305243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 273, 18, 40, 36, 28, 24],⟨areaIndex (2,3,7),true,(204903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[9, 274, 19, 41, 7, 279, 42],⟨areaIndex (2,7,9),true,(74501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[254, 26, 291, 9, 25, 37],⟨areaIndex (3,4,8),true,(5913/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[255, 27, 292, 10, 24, 37],⟨areaIndex (3,5,8),true,(114253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[43, 263, 22, 293, 40, 3],⟨areaIndex (2,3,8),true,(39467/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(39467/250000)⟩, ⟨areaIndex (3,5,8),true,(114253/1000000)⟩, ⟨areaIndex (3,4,8),true,(5913/50000)⟩,
   ⟨areaIndex (2,7,9),true,(74501/500000)⟩, ⟨areaIndex (2,3,7),true,(204903/1000000)⟩, ⟨areaIndex (2,4,5),false,(305243/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(259683/1000000)⟩, ⟨areaIndex (1,2,5),true,(105563/1000000)⟩, ⟨areaIndex (3,4,7),true,(304481/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(308087/1000000)⟩, ⟨areaIndex (0,3,7),true,(142041/500000)⟩, ⟨areaIndex (0,2,9),true,(93423/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[44, 264, 23, 294, 11, 273, 3],⟨areaIndex (2,8,9),true,(152081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[254, 9, 272, 5, 303, 302, 35],⟨areaIndex (0,1,7),true,(169713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[255, 10, 273, 6, 259, 30],⟨areaIndex (0,3,7),false,(264457/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[256, 11, 274, 7, 10, 284, 30],⟨areaIndex (1,5,7),true,(85697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[219, 5, 13, 4, 257, 29],⟨areaIndex (2,4,8),false,(73499/125000)⟩⟩, .regular ⟨.polynomial 39,[20, 269],⟨areaIndex (0,2,3),true,(138963/200000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 270],⟨areaIndex (2,3,4),true,(138963/200000)⟩⟩, .regular ⟨.polynomial 41,[22, 271],⟨areaIndex (2,3,5),true,(138963/200000)⟩⟩,
   .regular ⟨.polynomial 42,[267, 6, 18],⟨areaIndex (1,3,7),false,(106671/250000)⟩⟩, .regular ⟨.polynomial 66,[11, 273, 31],⟨areaIndex (3,4,7),true,(76259/250000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 274, 31],⟨areaIndex (3,5,7),true,(77897/250000)⟩⟩, .regular ⟨.polynomial 57,[313, 37, 311, 5, 270],⟨areaIndex (0,2,5),true,(2473/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(2473/25000)⟩, ⟨areaIndex (3,5,7),true,(77897/250000)⟩, ⟨areaIndex (3,4,7),true,(76259/250000)⟩,
   ⟨areaIndex (1,3,7),false,(106671/250000)⟩, ⟨areaIndex (2,3,5),true,(138963/200000)⟩, ⟨areaIndex (2,3,4),true,(138963/200000)⟩,
   ⟨areaIndex (0,2,3),true,(138963/200000)⟩, ⟨areaIndex (2,4,8),false,(73499/125000)⟩, ⟨areaIndex (1,5,7),true,(85697/500000)⟩,
   ⟨areaIndex (0,3,7),false,(264457/500000)⟩, ⟨areaIndex (0,1,7),true,(169713/1000000)⟩, ⟨areaIndex (2,8,9),true,(152081/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 63,[313, 304, 312, 40, 26],⟨areaIndex (0,1,4),true,(158367/1000000)⟩⟩, .regular ⟨.polynomial 7,[315, 286, 7, 296, 269],⟨areaIndex (1,2,3),true,(105571/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 39, 21, 7, 229],⟨areaIndex (1,2,4),true,(47351/500000)⟩⟩, .regular ⟨.polynomial 44,[316, 279, 309, 33, 12],⟨areaIndex (1,3,8),true,(148009/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[44, 16, 310, 9, 273],⟨areaIndex (3,4,8),true,(118287/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 281, 311, 21, 14],⟨areaIndex (2,3,8),true,(158199/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[37, 287, 310, 11, 23],⟨areaIndex (0,3,4),true,(132681/500000)⟩⟩, .regular ⟨.polynomial 64,[319, 288, 311, 300, 33],⟨areaIndex (1,4,5),true,(130023/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 289, 312, 12, 25],⟨areaIndex (0,3,5),true,(241831/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 290, 313, 13, 35],⟨areaIndex (2,4,5),true,(2049/15625)⟩⟩,
   .regular ⟨.polynomial 48,[36, 27, 10, 291, 14],⟨areaIndex (0,4,5),false,(234053/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 287, 33, 301, 14],⟨areaIndex (0,7,8),true,(98909/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(98909/1000000)⟩, ⟨areaIndex (0,4,5),false,(234053/1000000)⟩, ⟨areaIndex (2,4,5),true,(2049/15625)⟩,
   ⟨areaIndex (0,3,5),true,(241831/1000000)⟩, ⟨areaIndex (1,4,5),true,(130023/1000000)⟩, ⟨areaIndex (0,3,4),true,(132681/500000)⟩,
   ⟨areaIndex (2,3,8),true,(158199/1000000)⟩, ⟨areaIndex (3,4,8),true,(118287/1000000)⟩, ⟨areaIndex (1,3,8),true,(148009/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(47351/500000)⟩, ⟨areaIndex (1,2,3),true,(105571/1000000)⟩, ⟨areaIndex (0,1,4),true,(158367/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 67,[44, 288, 302, 14, 15],⟨areaIndex (4,7,8),true,(5911/62500)⟩⟩, .regular ⟨.polynomial 50,[21, 289, 303, 14, 16],⟨areaIndex (5,7,8),true,(10527/100000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 36, 297, 327, 311, 7, 283],⟨areaIndex (1,4,7),true,(64559/500000)⟩⟩, .regular ⟨.polynomial 19,[21, 7, 20, 327, 8, 34, 281],⟨areaIndex (0,2,4),true,(184787/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[292, 13, 306, 21, 12, 299, 23],⟨areaIndex (1,3,7),true,(37071/250000)⟩⟩, .regular ⟨.polynomial 26,[330, 300, 10, 314, 16, 33, 284],⟨areaIndex (0,2,7),true,(34011/250000)⟩⟩,
   .regular ⟨.polynomial 27,[299, 315, 10, 34, 311, 301, 285],⟨areaIndex (2,5,7),true,(111627/1000000)⟩⟩, .regular ⟨.polynomial 28,[333, 295, 17, 7, 25, 309, 290],⟨areaIndex (2,7,8),true,(95071/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[333, 38, 286],⟨areaIndex (0,3,5),false,(555857/1000000)⟩⟩, .regular ⟨.polynomial 30,[292, 327, 17],⟨areaIndex (0,1,8),false,(63947/100000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 10, 2],⟨areaIndex (0,2,8),true,(41253/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 323, 38],⟨areaIndex (0,2,9),true,(189023/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(189023/500000)⟩, ⟨areaIndex (0,2,8),true,(41253/125000)⟩, ⟨areaIndex (0,1,8),false,(63947/100000)⟩,
   ⟨areaIndex (0,3,5),false,(555857/1000000)⟩, ⟨areaIndex (2,7,8),true,(95071/1000000)⟩, ⟨areaIndex (2,5,7),true,(111627/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(34011/250000)⟩, ⟨areaIndex (1,3,7),true,(37071/250000)⟩, ⟨areaIndex (0,2,4),true,(184787/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(64559/500000)⟩, ⟨areaIndex (5,7,8),true,(10527/100000)⟩, ⟨areaIndex (4,7,8),true,(5911/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 53,[330, 12, 300],⟨areaIndex (0,3,7),true,(284909/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 5, 11],⟨areaIndex (2,5,8),true,(9749/31250)⟩⟩,
   .regular ⟨.polynomial 54,[21, 302, 13],⟨areaIndex (3,4,7),true,(305863/1000000)⟩⟩, .regular ⟨.polynomial 35,[25],⟨areaIndex (1,2,5),true,(105571/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[17],⟨areaIndex (0,1,5),false,(234053/1000000)⟩⟩, .regular ⟨.polynomial 37,[34],⟨areaIndex (2,4,5),false,(61037/200000)⟩⟩,
   .regular ⟨.polynomial 37,[20],⟨areaIndex (2,3,4),false,(13576/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 321, 19, 41, 37, 29, 25],⟨areaIndex (2,3,7),true,(205233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[10, 322, 20, 42, 8, 327, 43],⟨areaIndex (2,7,9),true,(75067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[302, 27, 339, 10, 26, 38],⟨areaIndex (3,4,8),true,(59263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[303, 28, 340, 11, 25, 38],⟨areaIndex (3,5,8),true,(114387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[44, 311, 23, 341, 41, 3],⟨areaIndex (2,3,8),true,(158257/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(158257/1000000)⟩, ⟨areaIndex (3,5,8),true,(114387/1000000)⟩, ⟨areaIndex (3,4,8),true,(59263/500000)⟩,
   ⟨areaIndex (2,7,9),true,(75067/500000)⟩, ⟨areaIndex (2,3,7),true,(205233/1000000)⟩, ⟨areaIndex (2,3,4),false,(13576/15625)⟩,
   ⟨areaIndex (2,4,5),false,(61037/200000)⟩, ⟨areaIndex (0,1,5),false,(234053/1000000)⟩, ⟨areaIndex (1,2,5),true,(105571/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(305863/1000000)⟩, ⟨areaIndex (2,5,8),true,(9749/31250)⟩, ⟨areaIndex (0,3,7),true,(284909/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[45, 312, 24, 342, 12, 321, 3],⟨areaIndex (2,8,9),true,(76583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 10, 320, 5, 351, 350, 36],⟨areaIndex (0,1,7),true,(172769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 11, 321, 6, 307, 31],⟨areaIndex (0,3,7),false,(26399/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 12, 322, 7, 11, 332, 31],⟨areaIndex (1,5,7),true,(17433/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[267, 5, 14, 4, 9, 30],⟨areaIndex (2,4,8),false,(584803/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 317],⟨areaIndex (0,2,3),true,(694921/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 318],⟨areaIndex (2,3,4),true,(694921/1000000)⟩⟩, .regular ⟨.polynomial 41,[23, 319],⟨areaIndex (2,3,5),true,(694921/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[315, 6, 19],⟨areaIndex (1,3,7),false,(422801/1000000)⟩⟩, .regular ⟨.polynomial 66,[11, 321, 32],⟨areaIndex (3,4,7),true,(153051/500000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 322, 32],⟨areaIndex (3,5,7),true,(312657/1000000)⟩⟩, .regular ⟨.polynomial 57,[361, 38, 359, 5, 318],⟨areaIndex (0,2,5),true,(98943/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(98943/1000000)⟩, ⟨areaIndex (3,5,7),true,(312657/1000000)⟩, ⟨areaIndex (3,4,7),true,(153051/500000)⟩,
   ⟨areaIndex (1,3,7),false,(422801/1000000)⟩, ⟨areaIndex (2,3,5),true,(694921/1000000)⟩, ⟨areaIndex (2,3,4),true,(694921/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(694921/1000000)⟩, ⟨areaIndex (2,4,8),false,(584803/1000000)⟩, ⟨areaIndex (1,5,7),true,(17433/100000)⟩,
   ⟨areaIndex (0,3,7),false,(26399/50000)⟩, ⟨areaIndex (0,1,7),true,(172769/1000000)⟩, ⟨areaIndex (2,8,9),true,(76583/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 63,[361, 352, 360, 41, 27],⟨areaIndex (0,1,4),true,(16051/100000)⟩⟩, .regular ⟨.polynomial 7,[363, 334, 7, 344, 317],⟨areaIndex (1,2,3),true,(21117/200000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 40, 22, 7, 277],⟨areaIndex (1,2,4),true,(96151/1000000)⟩⟩, .regular ⟨.polynomial 44,[364, 327, 357, 34, 12],⟨areaIndex (1,3,8),true,(74181/500000)⟩⟩,
   .regular ⟨.polynomial 45,[45, 16, 358, 9, 321],⟨areaIndex (3,4,8),true,(59277/500000)⟩⟩, .regular ⟨.polynomial 46,[11, 329, 359, 21, 14],⟨areaIndex (2,3,8),true,(31711/200000)⟩⟩,
   .regular ⟨.polynomial 47,[38, 335, 358, 11, 24],⟨areaIndex (0,3,4),true,(67019/250000)⟩⟩, .regular ⟨.polynomial 64,[367, 336, 359, 348, 34],⟨areaIndex (1,4,5),true,(16459/125000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 337, 360, 12, 26],⟨areaIndex (0,3,5),true,(60479/250000)⟩⟩, .regular ⟨.polynomial 48,[9, 338, 361, 13, 36],⟨areaIndex (2,4,5),true,(6641/50000)⟩⟩,
   .regular ⟨.polynomial 48,[37, 28, 10, 339, 14],⟨areaIndex (0,4,5),false,(28859/125000)⟩⟩, .regular ⟨.polynomial 49,[21, 335, 34, 349, 14],⟨areaIndex (0,7,8),true,(100671/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(100671/1000000)⟩, ⟨areaIndex (0,4,5),false,(28859/125000)⟩, ⟨areaIndex (2,4,5),true,(6641/50000)⟩,
   ⟨areaIndex (0,3,5),true,(60479/250000)⟩, ⟨areaIndex (1,4,5),true,(16459/125000)⟩, ⟨areaIndex (0,3,4),true,(67019/250000)⟩,
   ⟨areaIndex (2,3,8),true,(31711/200000)⟩, ⟨areaIndex (3,4,8),true,(59277/500000)⟩, ⟨areaIndex (1,3,8),true,(74181/500000)⟩,
   ⟨areaIndex (1,2,4),true,(96151/1000000)⟩, ⟨areaIndex (1,2,3),true,(21117/200000)⟩, ⟨areaIndex (0,1,4),true,(16051/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 67,[45, 336, 350, 14, 15],⟨areaIndex (4,7,8),true,(95731/1000000)⟩⟩, .regular ⟨.polynomial 50,[21, 337, 351, 14, 16],⟨areaIndex (5,7,8),true,(53559/500000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 37, 345, 375, 359, 7, 331],⟨areaIndex (1,4,7),true,(16243/125000)⟩⟩, .regular ⟨.polynomial 19,[21, 7, 20, 375, 8, 35, 329],⟨areaIndex (0,2,4),true,(9313/50000)⟩⟩,
   .regular ⟨.polynomial 25,[340, 13, 354, 21, 12, 347, 23],⟨areaIndex (1,3,7),true,(37349/250000)⟩⟩, .regular ⟨.polynomial 26,[378, 348, 10, 362, 16, 33, 332],⟨areaIndex (0,2,7),true,(136877/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[347, 363, 10, 34, 359, 349, 333],⟨areaIndex (2,5,7),true,(112053/1000000)⟩⟩, .regular ⟨.polynomial 28,[381, 343, 17, 7, 25, 357, 338],⟨areaIndex (2,7,8),true,(19059/200000)⟩⟩,
   .regular ⟨.polynomial 29,[381, 39, 334],⟨areaIndex (0,3,5),false,(530227/1000000)⟩⟩, .regular ⟨.polynomial 29,[382, 40, 12],⟨areaIndex (1,3,5),true,(701863/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[341, 376, 18],⟨areaIndex (0,1,8),false,(639117/1000000)⟩⟩, .regular ⟨.polynomial 31,[33, 11, 361],⟨areaIndex (0,1,8),true,(9161/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(9161/25000)⟩, ⟨areaIndex (0,1,8),false,(639117/1000000)⟩, ⟨areaIndex (1,3,5),true,(701863/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(530227/1000000)⟩, ⟨areaIndex (2,7,8),true,(19059/200000)⟩, ⟨areaIndex (2,5,7),true,(112053/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(136877/1000000)⟩, ⟨areaIndex (1,3,7),true,(37349/250000)⟩, ⟨areaIndex (0,2,4),true,(9313/50000)⟩,
   ⟨areaIndex (1,4,7),true,(16243/125000)⟩, ⟨areaIndex (5,7,8),true,(53559/500000)⟩, ⟨areaIndex (4,7,8),true,(95731/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 52,[6, 12, 4],⟨areaIndex (0,2,8),true,(332843/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 373, 40],⟨areaIndex (0,2,9),true,(380011/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[380, 14, 350],⟨areaIndex (0,3,7),true,(286671/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 7, 13],⟨areaIndex (2,5,8),true,(157233/500000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 352, 15],⟨areaIndex (3,4,7),true,(61457/200000)⟩⟩, .regular ⟨.polynomial 35,[27],⟨areaIndex (1,2,5),true,(21117/200000)⟩⟩,
   .regular ⟨.polynomial 55,[19],⟨areaIndex (0,1,5),false,(28859/125000)⟩⟩, .regular ⟨.polynomial 37,[36],⟨areaIndex (2,4,5),false,(305079/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[22],⟨areaIndex (2,3,4),false,(43359/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[352, 29, 387, 9, 24, 11],⟨areaIndex (3,5,8),true,(114897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[11, 372, 22, 44, 40, 32, 28],⟨areaIndex (2,3,7),true,(10283/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[12, 373, 23, 45, 9, 378, 46],⟨areaIndex (2,7,9),true,(37757/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(37757/250000)⟩, ⟨areaIndex (2,3,7),true,(10283/50000)⟩, ⟨areaIndex (3,5,8),true,(114897/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(43359/50000)⟩, ⟨areaIndex (2,4,5),false,(305079/1000000)⟩, ⟨areaIndex (0,1,5),false,(28859/125000)⟩,
   ⟨areaIndex (1,2,5),true,(21117/200000)⟩, ⟨areaIndex (3,4,7),true,(61457/200000)⟩, ⟨areaIndex (2,5,8),true,(157233/500000)⟩,
   ⟨areaIndex (0,3,7),true,(286671/1000000)⟩, ⟨areaIndex (0,2,9),true,(380011/1000000)⟩, ⟨areaIndex (0,2,8),true,(332843/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[353, 30, 390, 11, 29, 41],⟨areaIndex (3,4,8),true,(1489/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[46, 361, 25, 391, 43, 2],⟨areaIndex (2,3,8),true,(158631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[47, 362, 26, 392, 12, 371, 2],⟨areaIndex (2,8,9),true,(9611/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 10, 370, 4, 401, 400, 38],⟨areaIndex (0,1,7),true,(21683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 11, 371, 5, 357, 33],⟨areaIndex (0,3,7),false,(526041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 12, 372, 6, 11, 19, 33],⟨areaIndex (1,5,7),true,(175719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[317, 8, 14, 4, 9, 32],⟨areaIndex (2,4,8),false,(582431/1000000)⟩⟩, .regular ⟨.polynomial 39,[23, 367],⟨areaIndex (0,2,3),true,(139029/200000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 368],⟨areaIndex (2,3,4),true,(139029/200000)⟩⟩, .regular ⟨.polynomial 41,[25, 369],⟨areaIndex (2,3,5),true,(139029/200000)⟩⟩,
   .regular ⟨.polynomial 42,[365, 6, 19],⟨areaIndex (1,3,7),false,(52543/125000)⟩⟩, .regular ⟨.polynomial 66,[10, 371, 34],⟨areaIndex (3,4,7),true,(307851/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(307851/1000000)⟩, ⟨areaIndex (1,3,7),false,(52543/125000)⟩, ⟨areaIndex (2,3,5),true,(139029/200000)⟩,
   ⟨areaIndex (2,3,4),true,(139029/200000)⟩, ⟨areaIndex (0,2,3),true,(139029/200000)⟩, ⟨areaIndex (2,4,8),false,(582431/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(175719/1000000)⟩, ⟨areaIndex (0,3,7),false,(526041/1000000)⟩, ⟨areaIndex (0,1,7),true,(21683/125000)⟩,
   ⟨areaIndex (2,8,9),true,(9611/62500)⟩, ⟨areaIndex (2,3,8),true,(158631/1000000)⟩, ⟨areaIndex (3,4,8),true,(1489/12500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 62,[14, 372, 34],⟨areaIndex (3,5,7),true,(63003/200000)⟩⟩, .regular ⟨.polynomial 57,[411, 40, 409, 5, 368],⟨areaIndex (0,2,5),true,(3093/31250)⟩⟩,
   .regular ⟨.polynomial 63,[411, 402, 410, 43, 29],⟨areaIndex (0,1,4),true,(21093/125000)⟩⟩, .regular ⟨.polynomial 7,[413, 384, 7, 394, 367],⟨areaIndex (1,2,3),true,(21123/200000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 42, 22, 7, 327],⟨areaIndex (1,2,4),true,(24097/250000)⟩⟩, .regular ⟨.polynomial 44,[414, 377, 407, 36, 12],⟨areaIndex (1,3,8),true,(29821/200000)⟩⟩,
   .regular ⟨.polynomial 45,[47, 16, 408, 9, 371],⟨areaIndex (3,4,8),true,(59583/500000)⟩⟩, .regular ⟨.polynomial 46,[11, 379, 409, 20, 14],⟨areaIndex (2,3,8),true,(31851/200000)⟩⟩,
   .regular ⟨.polynomial 47,[40, 385, 408, 11, 24],⟨areaIndex (0,3,4),true,(134343/500000)⟩⟩, .regular ⟨.polynomial 64,[417, 386, 409, 35, 36],⟨areaIndex (1,4,5),true,(17427/125000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 387, 410, 12, 26],⟨areaIndex (0,3,5),true,(242079/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 388, 411, 13, 38],⟨areaIndex (2,4,5),true,(69643/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(69643/500000)⟩, ⟨areaIndex (0,3,5),true,(242079/1000000)⟩, ⟨areaIndex (1,4,5),true,(17427/125000)⟩,
   ⟨areaIndex (0,3,4),true,(134343/500000)⟩, ⟨areaIndex (2,3,8),true,(31851/200000)⟩, ⟨areaIndex (3,4,8),true,(59583/500000)⟩,
   ⟨areaIndex (1,3,8),true,(29821/200000)⟩, ⟨areaIndex (1,2,4),true,(24097/250000)⟩, ⟨areaIndex (1,2,3),true,(21123/200000)⟩,
   ⟨areaIndex (0,1,4),true,(21093/125000)⟩, ⟨areaIndex (0,2,5),true,(3093/31250)⟩, ⟨areaIndex (3,5,7),true,(63003/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 48,[39, 28, 10, 389, 14],⟨areaIndex (0,4,5),false,(10973/50000)⟩⟩, .regular ⟨.polynomial 49,[21, 385, 34, 399, 14],⟨areaIndex (0,7,8),true,(101803/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[47, 386, 400, 14, 15],⟨areaIndex (4,7,8),true,(4843/50000)⟩⟩, .regular ⟨.polynomial 50,[21, 387, 401, 14, 16],⟨areaIndex (5,7,8),true,(108573/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 37, 395, 425, 409, 7, 381],⟨areaIndex (1,4,7),true,(130271/1000000)⟩⟩, .regular ⟨.polynomial 19,[21, 7, 20, 425, 8, 35, 379],⟨areaIndex (0,2,4),true,(23977/125000)⟩⟩,
   .regular ⟨.polynomial 25,[390, 13, 404, 21, 12, 397, 23],⟨areaIndex (1,3,7),true,(37549/250000)⟩⟩, .regular ⟨.polynomial 26,[428, 398, 10, 412, 16, 32, 382],⟨areaIndex (0,2,7),true,(13891/100000)⟩⟩,
   .regular ⟨.polynomial 27,[397, 413, 10, 33, 46, 399, 383],⟨areaIndex (2,5,7),true,(22943/200000)⟩⟩, .regular ⟨.polynomial 28,[431, 393, 17, 7, 25, 407, 388],⟨areaIndex (2,7,8),true,(47729/500000)⟩⟩,
   .regular ⟨.polynomial 29,[431, 39, 384],⟨areaIndex (0,3,5),false,(263523/500000)⟩⟩, .regular ⟨.polynomial 29,[432, 40, 12],⟨areaIndex (1,3,5),true,(705207/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(705207/1000000)⟩, ⟨areaIndex (0,3,5),false,(263523/500000)⟩, ⟨areaIndex (2,7,8),true,(47729/500000)⟩,
   ⟨areaIndex (2,5,7),true,(22943/200000)⟩, ⟨areaIndex (0,2,7),true,(13891/100000)⟩, ⟨areaIndex (1,3,7),true,(37549/250000)⟩,
   ⟨areaIndex (0,2,4),true,(23977/125000)⟩, ⟨areaIndex (1,4,7),true,(130271/1000000)⟩, ⟨areaIndex (5,7,8),true,(108573/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(4843/50000)⟩, ⟨areaIndex (0,7,8),true,(101803/1000000)⟩, ⟨areaIndex (0,4,5),false,(10973/50000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 30,[391, 426, 18],⟨areaIndex (0,1,8),false,(319187/500000)⟩⟩, .regular ⟨.polynomial 31,[33, 11, 411],⟨areaIndex (0,1,8),true,(368267/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 12, 4],⟨areaIndex (0,2,8),true,(336171/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 423, 39],⟨areaIndex (0,2,9),true,(191469/500000)⟩⟩,
   .regular ⟨.polynomial 53,[430, 14, 400],⟨areaIndex (0,3,7),true,(287803/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 7, 13],⟨areaIndex (2,5,8),true,(159373/500000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 402, 15],⟨areaIndex (3,4,7),true,(154513/500000)⟩⟩, .regular ⟨.polynomial 35,[27],⟨areaIndex (1,2,5),true,(21123/200000)⟩⟩,
   .regular ⟨.polynomial 55,[19],⟨areaIndex (0,1,5),false,(10973/50000)⟩⟩, .regular ⟨.polynomial 37,[36],⟨areaIndex (2,4,5),false,(60971/200000)⟩⟩,
   .regular ⟨.polynomial 37,[22],⟨areaIndex (2,3,4),false,(430357/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[402, 29, 437, 9, 24, 11],⟨areaIndex (3,5,8),true,(57741/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(57741/500000)⟩, ⟨areaIndex (2,3,4),false,(430357/500000)⟩, ⟨areaIndex (2,4,5),false,(60971/200000)⟩,
   ⟨areaIndex (0,1,5),false,(10973/50000)⟩, ⟨areaIndex (1,2,5),true,(21123/200000)⟩, ⟨areaIndex (3,4,7),true,(154513/500000)⟩,
   ⟨areaIndex (2,5,8),true,(159373/500000)⟩, ⟨areaIndex (0,3,7),true,(287803/1000000)⟩, ⟨areaIndex (0,2,9),true,(191469/500000)⟩,
   ⟨areaIndex (0,2,8),true,(336171/1000000)⟩, ⟨areaIndex (0,1,8),true,(368267/1000000)⟩, ⟨areaIndex (0,1,8),false,(319187/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[11, 422, 22, 44, 40, 32, 28],⟨areaIndex (2,3,7),true,(103037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[12, 423, 23, 45, 9, 428, 46],⟨areaIndex (2,7,9),true,(151753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[403, 30, 440, 11, 29, 41],⟨areaIndex (3,4,8),true,(5973/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[46, 411, 25, 441, 43, 2],⟨areaIndex (2,3,8),true,(4979/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[47, 412, 26, 442, 12, 421, 2],⟨areaIndex (2,8,9),true,(30929/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 10, 420, 4, 451, 450, 38],⟨areaIndex (0,1,7),true,(22009/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 11, 421, 5, 407, 33],⟨areaIndex (0,3,7),false,(522529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 12, 422, 6, 11, 19, 33],⟨areaIndex (1,5,7),true,(178493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[367, 8, 14, 4, 9, 32],⟨areaIndex (2,4,8),false,(575461/1000000)⟩⟩, .regular ⟨.polynomial 39,[23, 417],⟨areaIndex (0,2,3),true,(173827/250000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 418],⟨areaIndex (2,3,4),true,(173827/250000)⟩⟩, .regular ⟨.polynomial 41,[25, 419],⟨areaIndex (2,3,5),true,(173827/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(173827/250000)⟩, ⟨areaIndex (2,3,4),true,(173827/250000)⟩, ⟨areaIndex (0,2,3),true,(173827/250000)⟩,
   ⟨areaIndex (2,4,8),false,(575461/1000000)⟩, ⟨areaIndex (1,5,7),true,(178493/1000000)⟩, ⟨areaIndex (0,3,7),false,(522529/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(22009/125000)⟩, ⟨areaIndex (2,8,9),true,(30929/200000)⟩, ⟨areaIndex (2,3,8),true,(4979/31250)⟩,
   ⟨areaIndex (3,4,8),true,(5973/50000)⟩, ⟨areaIndex (2,7,9),true,(151753/1000000)⟩, ⟨areaIndex (2,3,7),true,(103037/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 42,[415, 6, 19],⟨areaIndex (1,3,7),false,(104151/250000)⟩⟩, .regular ⟨.polynomial 66,[10, 421, 34],⟨areaIndex (3,4,7),true,(7733/25000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 422, 34],⟨areaIndex (3,5,7),true,(63411/200000)⟩⟩, .regular ⟨.polynomial 57,[461, 40, 459, 5, 418],⟨areaIndex (0,2,5),true,(9901/100000)⟩⟩,
   .regular ⟨.polynomial 63,[461, 452, 460, 43, 29],⟨areaIndex (0,1,4),true,(16987/100000)⟩⟩, .regular ⟨.polynomial 7,[463, 434, 7, 444, 417],⟨areaIndex (1,2,3),true,(105637/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 42, 22, 7, 377],⟨areaIndex (1,2,4),true,(97187/1000000)⟩⟩, .regular ⟨.polynomial 9,[464, 436, 456, 1, 420],⟨areaIndex (1,3,9),true,(20907/200000)⟩⟩,
   .regular ⟨.polynomial 44,[465, 428, 458, 37, 13],⟨areaIndex (1,3,8),true,(601/4000)⟩⟩, .regular ⟨.polynomial 45,[48, 17, 459, 10, 422],⟨areaIndex (3,4,8),true,(119499/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 430, 460, 21, 15],⟨areaIndex (2,3,8),true,(40107/250000)⟩⟩, .regular ⟨.polynomial 47,[41, 436, 459, 12, 25],⟨areaIndex (0,3,4),true,(67657/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(67657/250000)⟩, ⟨areaIndex (2,3,8),true,(40107/250000)⟩, ⟨areaIndex (3,4,8),true,(119499/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(601/4000)⟩, ⟨areaIndex (1,3,9),true,(20907/200000)⟩, ⟨areaIndex (1,2,4),true,(97187/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(105637/1000000)⟩, ⟨areaIndex (0,1,4),true,(16987/100000)⟩, ⟨areaIndex (0,2,5),true,(9901/100000)⟩,
   ⟨areaIndex (3,5,7),true,(63411/200000)⟩, ⟨areaIndex (3,4,7),true,(7733/25000)⟩, ⟨areaIndex (1,3,7),false,(104151/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 64,[468, 437, 460, 36, 37],⟨areaIndex (1,4,5),true,(140847/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 438, 461, 13, 27],⟨areaIndex (0,3,5),true,(242317/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 439, 462, 14, 39],⟨areaIndex (2,4,5),true,(140161/1000000)⟩⟩, .regular ⟨.polynomial 48,[40, 29, 11, 440, 15],⟨areaIndex (0,4,5),false,(217839/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 436, 35, 450, 15],⟨areaIndex (0,7,8),true,(1618/15625)⟩⟩, .regular ⟨.polynomial 67,[48, 437, 451, 15, 16],⟨areaIndex (4,7,8),true,(98131/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 438, 452, 15, 17],⟨areaIndex (5,7,8),true,(55311/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 38, 446, 476, 460, 7, 432],⟨areaIndex (1,4,7),true,(130849/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 7, 21, 476, 8, 36, 430],⟨areaIndex (0,2,4),true,(7723/40000)⟩⟩, .regular ⟨.polynomial 25,[441, 14, 455, 22, 12, 448, 24],⟨areaIndex (1,3,7),true,(38089/250000)⟩⟩,
   .regular ⟨.polynomial 26,[479, 449, 10, 463, 17, 33, 433],⟨areaIndex (0,2,7),true,(2789/20000)⟩⟩, .regular ⟨.polynomial 27,[448, 464, 10, 34, 47, 450, 434],⟨areaIndex (2,5,7),true,(115457/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(115457/1000000)⟩, ⟨areaIndex (0,2,7),true,(2789/20000)⟩, ⟨areaIndex (1,3,7),true,(38089/250000)⟩,
   ⟨areaIndex (0,2,4),true,(7723/40000)⟩, ⟨areaIndex (1,4,7),true,(130849/1000000)⟩, ⟨areaIndex (5,7,8),true,(55311/500000)⟩,
   ⟨areaIndex (4,7,8),true,(98131/1000000)⟩, ⟨areaIndex (0,7,8),true,(1618/15625)⟩, ⟨areaIndex (0,4,5),false,(217839/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(140161/1000000)⟩, ⟨areaIndex (0,3,5),true,(242317/1000000)⟩, ⟨areaIndex (1,4,5),true,(140847/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 28,[482, 444, 18, 7, 26, 458, 439],⟨areaIndex (2,7,8),true,(11961/125000)⟩⟩, .regular ⟨.polynomial 29,[482, 40, 435],⟨areaIndex (0,3,5),false,(257817/500000)⟩⟩,
   .regular ⟨.polynomial 29,[483, 41, 12],⟨areaIndex (1,3,5),true,(716857/1000000)⟩⟩, .regular ⟨.polynomial 30,[442, 477, 18],⟨areaIndex (0,1,8),false,(637229/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 11, 462],⟨areaIndex (0,1,8),true,(23289/62500)⟩⟩, .regular ⟨.polynomial 52,[6, 12, 4],⟨areaIndex (0,2,8),true,(33869/100000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 474, 40],⟨areaIndex (0,2,9),true,(384203/1000000)⟩⟩, .regular ⟨.polynomial 53,[481, 14, 451],⟨areaIndex (0,3,7),true,(18097/62500)⟩⟩,
   .regular ⟨.polynomial 34,[8, 7, 13],⟨areaIndex (2,5,8),true,(321767/1000000)⟩⟩, .regular ⟨.polynomial 54,[23, 453, 15],⟨areaIndex (3,4,7),true,(31063/100000)⟩⟩,
   .regular ⟨.polynomial 35,[28],⟨areaIndex (1,2,5),true,(105637/1000000)⟩⟩, .regular ⟨.polynomial 55,[19],⟨areaIndex (0,1,5),false,(217839/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,5),false,(217839/1000000)⟩, ⟨areaIndex (1,2,5),true,(105637/1000000)⟩, ⟨areaIndex (3,4,7),true,(31063/100000)⟩,
   ⟨areaIndex (2,5,8),true,(321767/1000000)⟩, ⟨areaIndex (0,3,7),true,(18097/62500)⟩, ⟨areaIndex (0,2,9),true,(384203/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(33869/100000)⟩, ⟨areaIndex (0,1,8),true,(23289/62500)⟩, ⟨areaIndex (0,1,8),false,(637229/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(716857/1000000)⟩, ⟨areaIndex (0,3,5),false,(257817/500000)⟩, ⟨areaIndex (2,7,8),true,(11961/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 37,[37],⟨areaIndex (2,4,5),false,(76173/250000)⟩⟩, .regular ⟨.polynomial 37,[22],⟨areaIndex (2,3,4),false,(859839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[453, 29, 488, 9, 24, 11],⟨areaIndex (3,5,8),true,(29267/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[11, 473, 22, 45, 41, 33, 28],⟨areaIndex (2,3,7),true,(41367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[12, 474, 23, 46, 9, 479, 47],⟨areaIndex (2,7,9),true,(38133/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[13, 475, 24, 47, 490, 33, 460],⟨areaIndex (3,7,9),true,(6101/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[455, 31, 492, 12, 30, 43],⟨areaIndex (3,4,8),true,(60087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[48, 463, 26, 493, 45, 3],⟨areaIndex (2,3,8),true,(160563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 10, 471, 4, 502, 501, 39],⟨areaIndex (0,1,7),true,(35299/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 11, 472, 5, 458, 33],⟨areaIndex (0,3,7),false,(104129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 12, 473, 6, 11, 19, 33],⟨areaIndex (1,5,7),true,(22527/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[418, 8, 14, 3, 9, 32],⟨areaIndex (2,4,8),false,(71479/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(71479/125000)⟩, ⟨areaIndex (1,5,7),true,(22527/125000)⟩, ⟨areaIndex (0,3,7),false,(104129/200000)⟩,
   ⟨areaIndex (0,1,7),true,(35299/200000)⟩, ⟨areaIndex (2,3,8),true,(160563/1000000)⟩, ⟨areaIndex (3,4,8),true,(60087/500000)⟩,
   ⟨areaIndex (3,7,9),true,(6101/50000)⟩, ⟨areaIndex (2,7,9),true,(38133/250000)⟩, ⟨areaIndex (2,3,7),true,(41367/200000)⟩,
   ⟨areaIndex (3,5,8),true,(29267/250000)⟩, ⟨areaIndex (2,3,4),false,(859839/1000000)⟩, ⟨areaIndex (2,4,5),false,(76173/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 39,[23, 468],⟨areaIndex (0,2,3),true,(347769/500000)⟩⟩, .regular ⟨.polynomial 40,[24, 469],⟨areaIndex (2,3,4),true,(347769/500000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 470],⟨areaIndex (2,3,5),true,(347769/500000)⟩⟩, .regular ⟨.polynomial 42,[466, 6, 19],⟨areaIndex (1,3,7),false,(12951/31250)⟩⟩,
   .regular ⟨.polynomial 66,[9, 472, 34],⟨areaIndex (3,4,7),true,(62261/200000)⟩⟩, .regular ⟨.polynomial 62,[14, 473, 34],⟨areaIndex (3,5,7),true,(32069/100000)⟩⟩,
   .regular ⟨.polynomial 57,[512, 40, 510, 5, 469],⟨areaIndex (0,2,5),true,(4953/50000)⟩⟩, .regular ⟨.polynomial 63,[512, 503, 511, 43, 29],⟨areaIndex (0,1,4),true,(8699/50000)⟩⟩,
   .regular ⟨.polynomial 7,[514, 485, 7, 495, 468],⟨areaIndex (1,2,3),true,(26417/250000)⟩⟩, .regular ⟨.polynomial 58,[0, 42, 22, 7, 428],⟨areaIndex (1,2,4),true,(97337/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[515, 487, 507, 1, 471],⟨areaIndex (1,3,9),true,(3267/31250)⟩⟩, .regular ⟨.polynomial 44,[516, 479, 509, 37, 13],⟨areaIndex (1,3,8),true,(151179/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(151179/1000000)⟩, ⟨areaIndex (1,3,9),true,(3267/31250)⟩, ⟨areaIndex (1,2,4),true,(97337/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(26417/250000)⟩, ⟨areaIndex (0,1,4),true,(8699/50000)⟩, ⟨areaIndex (0,2,5),true,(4953/50000)⟩,
   ⟨areaIndex (3,5,7),true,(32069/100000)⟩, ⟨areaIndex (3,4,7),true,(62261/200000)⟩, ⟨areaIndex (1,3,7),false,(12951/31250)⟩,
   ⟨areaIndex (2,3,5),true,(347769/500000)⟩, ⟨areaIndex (2,3,4),true,(347769/500000)⟩, ⟨areaIndex (0,2,3),true,(347769/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 45,[48, 16, 510, 10, 473],⟨areaIndex (3,4,8),true,(60119/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 481, 511, 21, 15],⟨areaIndex (2,3,8),true,(80593/500000)⟩⟩,
   .regular ⟨.polynomial 47,[41, 487, 510, 12, 25],⟨areaIndex (0,3,4),true,(67807/250000)⟩⟩, .regular ⟨.polynomial 64,[519, 488, 511, 36, 37],⟨areaIndex (1,4,5),true,(73033/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 489, 512, 13, 27],⟨areaIndex (0,3,5),true,(60633/250000)⟩⟩, .regular ⟨.polynomial 48,[10, 490, 513, 14, 39],⟨areaIndex (2,4,5),true,(71657/500000)⟩⟩,
   .regular ⟨.polynomial 49,[21, 486, 34, 500, 14],⟨areaIndex (0,7,8),true,(52291/500000)⟩⟩, .regular ⟨.polynomial 67,[47, 487, 501, 14, 15],⟨areaIndex (4,7,8),true,(4961/50000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 488, 502, 14, 16],⟨areaIndex (5,7,8),true,(22481/200000)⟩⟩, .regular ⟨.polynomial 15,[11, 37, 496, 526, 510, 6, 482],⟨areaIndex (1,4,7),true,(131149/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 6, 20, 526, 7, 35, 480],⟨areaIndex (0,2,4),true,(39373/200000)⟩⟩, .regular ⟨.polynomial 25,[491, 13, 505, 21, 11, 498, 23],⟨areaIndex (1,3,7),true,(2399/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(2399/15625)⟩, ⟨areaIndex (0,2,4),true,(39373/200000)⟩, ⟨areaIndex (1,4,7),true,(131149/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(22481/200000)⟩, ⟨areaIndex (4,7,8),true,(4961/50000)⟩, ⟨areaIndex (0,7,8),true,(52291/500000)⟩,
   ⟨areaIndex (2,4,5),true,(71657/500000)⟩, ⟨areaIndex (0,3,5),true,(60633/250000)⟩, ⟨areaIndex (1,4,5),true,(73033/500000)⟩,
   ⟨areaIndex (0,3,4),true,(67807/250000)⟩, ⟨areaIndex (2,3,8),true,(80593/500000)⟩, ⟨areaIndex (3,4,8),true,(60119/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 26,[529, 499, 9, 513, 16, 32, 483],⟨areaIndex (0,2,7),true,(140607/1000000)⟩⟩, .regular ⟨.polynomial 28,[531, 493, 16, 6, 24, 507, 488],⟨areaIndex (2,7,8),true,(95839/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 518, 11, 33, 3, 32, 487],⟨areaIndex (4,7,9),true,(144633/1000000)⟩⟩, .regular ⟨.polynomial 29,[532, 39, 10],⟨areaIndex (1,3,5),true,(718693/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[491, 526, 16],⟨areaIndex (0,1,8),false,(6363/10000)⟩⟩, .regular ⟨.polynomial 31,[32, 10, 511],⟨areaIndex (0,1,8),true,(374077/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 11, 4],⟨areaIndex (0,2,8),true,(85257/250000)⟩⟩, .regular ⟨.polynomial 53,[529, 12, 499],⟨areaIndex (0,3,7),true,(145291/500000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 514, 12],⟨areaIndex (1,4,8),true,(323369/1000000)⟩⟩, .regular ⟨.polynomial 68,[34, 515, 12],⟨areaIndex (1,5,8),true,(385621/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[509, 8, 14],⟨areaIndex (2,4,8),true,(288059/1000000)⟩⟩, .regular ⟨.polynomial 33,[510, 42, 8],⟨areaIndex (2,4,9),true,(78033/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(78033/200000)⟩, ⟨areaIndex (2,4,8),true,(288059/1000000)⟩, ⟨areaIndex (1,5,8),true,(385621/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(323369/1000000)⟩, ⟨areaIndex (0,3,7),true,(145291/500000)⟩, ⟨areaIndex (0,2,8),true,(85257/250000)⟩,
   ⟨areaIndex (0,1,8),true,(374077/1000000)⟩, ⟨areaIndex (0,1,8),false,(6363/10000)⟩, ⟨areaIndex (1,3,5),true,(718693/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(144633/1000000)⟩, ⟨areaIndex (2,7,8),true,(95839/1000000)⟩, ⟨areaIndex (0,2,7),true,(140607/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 54,[23, 504, 16],⟨areaIndex (3,4,7),true,(156229/500000)⟩⟩, .regular ⟨.polynomial 35,[28],⟨areaIndex (1,2,5),true,(26417/250000)⟩⟩,
   .regular ⟨.polynomial 37,[20],⟨areaIndex (2,3,4),false,(428343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[502, 27, 537, 9, 22, 11],⟨areaIndex (3,5,8),true,(58777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[11, 522, 21, 43, 39, 31, 26],⟨areaIndex (2,3,7),true,(207281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[12, 523, 22, 44, 538, 30, 508],⟨areaIndex (3,7,9),true,(61041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[503, 28, 540, 11, 27, 40],⟨areaIndex (3,4,8),true,(120533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[45, 511, 24, 541, 548, 19],⟨areaIndex (1,3,8),true,(15139/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[46, 512, 25, 542, 43, 3],⟨areaIndex (2,3,8),true,(32253/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[504, 8, 23, 21, 549, 28, 541],⟨areaIndex (0,5,7),true,(114927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[505, 3, 13, 2, 550, 29, 542],⟨areaIndex (0,5,8),true,(73533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[8, 10, 522, 6, 8],⟨areaIndex (3,4,7),false,(111281/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(111281/200000)⟩, ⟨areaIndex (0,5,8),true,(73533/500000)⟩, ⟨areaIndex (0,5,7),true,(114927/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(32253/200000)⟩, ⟨areaIndex (1,3,8),true,(15139/100000)⟩, ⟨areaIndex (3,4,8),true,(120533/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(61041/500000)⟩, ⟨areaIndex (2,3,7),true,(207281/1000000)⟩, ⟨areaIndex (3,5,8),true,(58777/500000)⟩,
   ⟨areaIndex (2,3,4),false,(428343/500000)⟩, ⟨areaIndex (1,2,5),true,(26417/250000)⟩, ⟨areaIndex (3,4,7),true,(156229/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 11, 523, 7, 467, 521],⟨areaIndex (3,5,7),false,(283291/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[1, 29, 517, 6, 1],⟨areaIndex (3,4,8),false,(72837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 29, 518, 10, 41, 12, 539],⟨areaIndex (1,2,8),true,(12199/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(12199/125000)⟩, ⟨areaIndex (3,4,8),false,(72837/200000)⟩, ⟨areaIndex (3,5,7),false,(283291/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(374077/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(347769/500000)⟩, ⟨areaIndex (0,3,5),true,(60633/250000)⟩, ⟨areaIndex (0,3,7),true,(145291/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(114927/1000000)⟩, ⟨areaIndex (0,5,8),true,(73533/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(12199/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(2399/15625)⟩, ⟨areaIndex (1,3,8),true,(15139/100000)⟩, ⟨areaIndex (1,4,8),true,(323369/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(385621/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347769/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(207281/1000000)⟩, ⟨areaIndex (2,3,8),true,(32253/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(288059/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(78033/200000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(156229/500000)⟩,
   ⟨areaIndex (3,4,8),false,(72837/200000)⟩, ⟨areaIndex (3,7,9),true,(61041/500000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(4961/50000)⟩]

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
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmmpmStage0
