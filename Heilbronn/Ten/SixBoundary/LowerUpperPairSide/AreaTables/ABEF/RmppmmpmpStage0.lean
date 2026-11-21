module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(788867/1000000)), ((119811/1000000),(200087/250000)), ((55857/250000),(907/1000)), ((508943/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(26172543241979/31400000000000)⟩, ⟨areaIndex (0,1,8),false,(160428189581/200000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (26172543241979/31400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (160428189581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 4 5 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 4 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 2 4 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,5)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (1,5,8) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,5) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (4,7,9) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 7 1 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 7 1 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 0 7 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 8 1 3 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,1,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,4,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 36, 19],⟨areaIndex (1,3,8),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 37, 11],⟨areaIndex (1,8,9),false,(522341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 21, 19],⟨areaIndex (4,5,8),false,(398057/1000000)⟩⟩, .regular ⟨.polynomial 3,[43, 20, 42, 22, 3],⟨areaIndex (1,3,8),true,(176737/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 21, 34, 23, 4],⟨areaIndex (2,3,8),true,(1729/15625)⟩⟩, .regular ⟨.polynomial 5,[62, 25, 53, 45, 10],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 16, 42, 24, 7],⟨areaIndex (3,4,8),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 0, 56, 43, 6],⟨areaIndex (0,4,8),true,(103717/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 25, 41, 1, 7],⟨areaIndex (4,5,8),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 9,[26, 44, 23, 3, 25, 45, 12],⟨areaIndex (5,8,9),true,(14087/125000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 47, 20, 44, 23, 42, 7],⟨areaIndex (1,7,9),true,(113241/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 27, 21, 50, 46, 28, 11],⟨areaIndex (1,8,9),true,(110581/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(110581/500000)⟩, ⟨areaIndex (1,7,9),true,(113241/1000000)⟩, ⟨areaIndex (5,8,9),true,(14087/125000)⟩,
   ⟨areaIndex (4,5,8),true,(103717/1000000)⟩, ⟨areaIndex (0,4,8),true,(103717/1000000)⟩, ⟨areaIndex (3,4,8),true,(101179/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(27689/250000)⟩, ⟨areaIndex (2,3,8),true,(1729/15625)⟩, ⟨areaIndex (1,3,8),true,(176737/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(398057/1000000)⟩, ⟨areaIndex (1,8,9),false,(522341/1000000)⟩, ⟨areaIndex (1,3,8),false,(522341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 28, 22, 42, 37, 29, 12],⟨areaIndex (2,8,9),true,(15683/125000)⟩⟩, .regular ⟨.polynomial 13,[53, 15, 13],⟨areaIndex (1,4,5),false,(880231/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 2, 24],⟨areaIndex (1,4,8),false,(580179/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 4, 24],⟨areaIndex (1,5,9),true,(299241/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 42, 9],⟨areaIndex (2,3,4),true,(60967/200000)⟩⟩, .regular ⟨.polynomial 17,[43, 4, 27],⟨areaIndex (2,4,9),true,(38933/125000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 35, 9],⟨areaIndex (3,4,5),true,(37237/125000)⟩⟩, .regular ⟨.polynomial 19,[10, 29, 9],⟨areaIndex (4,5,9),true,(309413/1000000)⟩⟩,
   .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [74, 5] ⟨areaIndex (0,1,4),true,(120769/1000000)⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(87763/125000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,4,5),false,(139033/200000)⟩⟩, .regular ⟨.polynomial 22,[51],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(139033/200000)⟩, ⟨areaIndex (2,3,5),false,(87763/125000)⟩,
   ⟨areaIndex (0,1,4),true,(120769/1000000)⟩, ⟨areaIndex (4,5,9),true,(309413/1000000)⟩, ⟨areaIndex (3,4,5),true,(37237/125000)⟩,
   ⟨areaIndex (2,4,9),true,(38933/125000)⟩, ⟨areaIndex (2,3,4),true,(60967/200000)⟩, ⟨areaIndex (1,5,9),true,(299241/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(580179/1000000)⟩, ⟨areaIndex (1,4,5),false,(880231/1000000)⟩, ⟨areaIndex (2,8,9),true,(15683/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[32, 56, 69, 79, 75, 65, 11],⟨areaIndex (2,7,9),true,(14791/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[32, 14, 69, 80, 74, 21, 39],⟨areaIndex (3,7,8),true,(51171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[32, 1, 70, 78, 74, 54, 6],⟨areaIndex (4,5,7),true,(5877/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[33, 2, 71, 79, 73, 50, 17],⟨areaIndex (5,7,8),true,(30141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[33, 21, 20, 77, 79, 57, 10],⟨areaIndex (2,8,9),true,(69551/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[14, 41, 61, 66, 70, 11, 0],⟨areaIndex (2,7,9),true,(8463/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[31, 40, 18, 66, 33, 68],⟨areaIndex (1,3,8),false,(493329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[32, 41, 19, 67, 35, 7, 60],⟨areaIndex (2,3,8),false,(7254/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[33, 42, 20, 68, 26, 12],⟨areaIndex (4,5,8),true,(54021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[9, 26, 59, 28, 11, 10],⟨areaIndex (2,5,8),false,(37657/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 6, 55, 58, 92, 90, 88],⟨areaIndex (0,1,7),true,(121709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[35, 2, 52, 28, 75, 74],⟨areaIndex (1,3,8),true,(91281/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(91281/500000)⟩, ⟨areaIndex (0,1,7),true,(121709/1000000)⟩, ⟨areaIndex (2,5,8),false,(37657/62500)⟩,
   ⟨areaIndex (4,5,8),true,(54021/500000)⟩, ⟨areaIndex (2,3,8),false,(7254/15625)⟩, ⟨areaIndex (1,3,8),false,(493329/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(8463/62500)⟩, ⟨areaIndex (2,8,9),true,(69551/500000)⟩, ⟨areaIndex (5,7,8),true,(30141/250000)⟩,
   ⟨areaIndex (4,5,7),true,(5877/40000)⟩, ⟨areaIndex (3,7,8),true,(51171/500000)⟩, ⟨areaIndex (2,7,9),true,(14791/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[36, 3, 53, 29, 38, 22],⟨areaIndex (1,5,8),false,(160227/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[37, 4, 54, 30, 75, 72, 21],⟨areaIndex (1,8,9),true,(8977/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[38, 5, 55, 31, 21, 68],⟨areaIndex (2,3,8),true,(60297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[39, 6, 56, 32, 68, 21, 61],⟨areaIndex (2,8,9),true,(160007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[40, 7, 57, 33, 55, 51, 49],⟨areaIndex (7,8,9),true,(15327/125000)⟩⟩, .regular ⟨.polynomial 23,[73, 15],⟨areaIndex (1,3,4),true,(43887/62500)⟩⟩,
   .regular ⟨.polynomial 24,[74, 1],⟨areaIndex (1,4,9),true,(361233/500000)⟩⟩, .regular ⟨.polynomial 1,[44, 5, 53],⟨areaIndex (1,4,8),false,(144229/250000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 76, 16],⟨areaIndex (1,5,8),true,(76641/250000)⟩⟩, .regular ⟨.polynomial 26,[6, 71, 38],⟨areaIndex (2,3,4),true,(314773/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 70, 19],⟨areaIndex (2,4,5),true,(13317/40000)⟩⟩, .regular ⟨.polynomial 28,[73, 7, 57],⟨areaIndex (2,4,9),true,(346007/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(346007/1000000)⟩, ⟨areaIndex (2,4,5),true,(13317/40000)⟩, ⟨areaIndex (2,3,4),true,(314773/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(76641/250000)⟩, ⟨areaIndex (1,4,8),false,(144229/250000)⟩, ⟨areaIndex (1,4,9),true,(361233/500000)⟩,
   ⟨areaIndex (1,3,4),true,(43887/62500)⟩, ⟨areaIndex (7,8,9),true,(15327/125000)⟩, ⟨areaIndex (2,8,9),true,(160007/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(60297/500000)⟩, ⟨areaIndex (1,8,9),true,(8977/40000)⟩, ⟨areaIndex (1,5,8),false,(160227/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[72, 69, 20],⟨areaIndex (2,5,8),true,(76641/250000)⟩⟩, .regular ⟨.polynomial 30,[73, 19, 58],⟨areaIndex (2,5,9),true,(5022/15625)⟩⟩,
   .regular ⟨.polynomial 2,[43, 67, 17],⟨areaIndex (3,4,5),true,(302221/1000000)⟩⟩, .regular ⟨.polynomial 31,[63, 61, 10],⟨areaIndex (4,7,9),true,(38577/125000)⟩⟩,
   .regular ⟨.polynomial 32,[95, 90, 93, 10, 53],⟨areaIndex (1,2,3),true,(102031/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 85, 17, 90, 9],⟨areaIndex (1,3,7),true,(4457/31250)⟩⟩,
   .regular ⟨.polynomial 34,[91, 16, 11, 86, 10],⟨areaIndex (1,7,9),true,(477/3125)⟩⟩, .regular ⟨.polynomial 35,[2, 73, 13, 84, 31],⟨areaIndex (1,3,9),true,(51867/500000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 73, 95, 49, 56],⟨areaIndex (1,3,8),true,(91933/500000)⟩⟩, .regular ⟨.polynomial 4,[11, 74, 87, 50, 57],⟨areaIndex (2,3,8),true,(122177/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[88, 72, 87, 75, 26],⟨areaIndex (3,5,9),true,(101951/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 8, 107, 17, 64],⟨areaIndex (1,4,5),true,(119923/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(119923/1000000)⟩, ⟨areaIndex (3,5,9),true,(101951/1000000)⟩, ⟨areaIndex (2,3,8),true,(122177/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(91933/500000)⟩, ⟨areaIndex (1,3,9),true,(51867/500000)⟩, ⟨areaIndex (1,7,9),true,(477/3125)⟩,
   ⟨areaIndex (1,3,7),true,(4457/31250)⟩, ⟨areaIndex (1,2,3),true,(102031/1000000)⟩, ⟨areaIndex (4,7,9),true,(38577/125000)⟩,
   ⟨areaIndex (3,4,5),true,(302221/1000000)⟩, ⟨areaIndex (2,5,9),true,(5022/15625)⟩, ⟨areaIndex (2,5,8),true,(76641/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[18, 70, 96, 78, 61],⟨areaIndex (3,4,8),true,(102031/1000000)⟩⟩, .regular ⟨.polynomial 37,[114, 10, 109, 91, 38],⟨areaIndex (0,3,5),true,(24019/250000)⟩⟩,
   .regular ⟨.polynomial 8,[98, 79, 17, 1, 31],⟨areaIndex (4,5,8),true,(115999/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 110, 12, 28, 3, 113, 65],⟨areaIndex (0,4,7),true,(114363/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 108, 82, 29, 8, 0, 65],⟨areaIndex (0,3,7),true,(4947/50000)⟩⟩, .regular ⟨.polynomial 40,[19, 112, 14, 117, 18, 0, 43],⟨areaIndex (0,4,7),true,(128641/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[102, 7, 76, 105, 23, 83, 66],⟨areaIndex (1,8,9),true,(229971/1000000)⟩⟩, .regular ⟨.polynomial 41,[85, 22, 24, 84, 11, 4, 70],⟨areaIndex (5,8,9),true,(6023/50000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 3, 14],⟨areaIndex (0,1,3),true,(363273/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 71, 69],⟨areaIndex (1,4,5),false,(872039/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 3, 80],⟨areaIndex (1,4,8),false,(57137/100000)⟩⟩, .regular ⟨.polynomial 15,[105, 16, 80],⟨areaIndex (1,5,9),true,(4233/12500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(4233/12500)⟩, ⟨areaIndex (1,4,8),false,(57137/100000)⟩, ⟨areaIndex (1,4,5),false,(872039/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(363273/1000000)⟩, ⟨areaIndex (5,8,9),true,(6023/50000)⟩, ⟨areaIndex (1,8,9),true,(229971/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(128641/1000000)⟩, ⟨areaIndex (0,3,7),true,(4947/50000)⟩, ⟨areaIndex (0,4,7),true,(114363/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(115999/1000000)⟩, ⟨areaIndex (0,3,5),true,(24019/250000)⟩, ⟨areaIndex (3,4,8),true,(102031/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[14, 98, 11],⟨areaIndex (2,3,4),true,(39651/125000)⟩⟩, .regular ⟨.polynomial 18,[12, 90, 10],⟨areaIndex (3,4,5),true,(31103/100000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 48, 86],⟨areaIndex (3,4,7),true,(297373/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 85, 7],⟨areaIndex (4,5,9),true,(329459/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(68897/100000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(85349/125000)⟩⟩,
   .regular ⟨.polynomial 22,[31],⟨areaIndex (2,3,4),false,(26683/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[86, 24, 123, 44, 128, 22, 93],⟨areaIndex (3,7,8),true,(51569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[86, 50, 124, 132, 18, 110, 21],⟨areaIndex (3,5,7),true,(139727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[87, 51, 125, 133, 129, 34, 5],⟨areaIndex (4,5,7),true,(78419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[88, 52, 126, 134, 128, 33, 14],⟨areaIndex (5,7,8),true,(62649/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[86, 8, 120, 29, 139, 21, 131],⟨areaIndex (0,5,7),true,(93319/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(93319/1000000)⟩, ⟨areaIndex (5,7,8),true,(62649/500000)⟩, ⟨areaIndex (4,5,7),true,(78419/500000)⟩,
   ⟨areaIndex (3,5,7),true,(139727/1000000)⟩, ⟨areaIndex (3,7,8),true,(51569/500000)⟩, ⟨areaIndex (2,3,4),false,(26683/40000)⟩,
   ⟨areaIndex (2,4,5),false,(85349/125000)⟩, ⟨areaIndex (2,3,5),false,(68897/100000)⟩, ⟨areaIndex (4,5,9),true,(329459/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(297373/1000000)⟩, ⟨areaIndex (3,4,5),true,(31103/100000)⟩, ⟨areaIndex (2,3,4),true,(39651/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[87, 23, 120, 27, 140, 22, 132],⟨areaIndex (0,5,8),true,(93959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[14, 97, 117, 122, 126, 37, 45],⟨areaIndex (2,7,9),true,(145087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[87, 96, 19, 122, 90, 7, 115],⟨areaIndex (2,3,8),false,(441563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[50, 4, 119, 121, 34, 117, 29],⟨areaIndex (2,3,7),true,(14081/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[51, 5, 120, 122, 32, 29, 102],⟨areaIndex (3,7,9),true,(95717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 8, 113, 1, 147, 20, 145],⟨areaIndex (0,1,7),true,(64741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[90, 27, 107, 29, 48, 129],⟨areaIndex (1,3,8),true,(184473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[91, 28, 108, 30, 93, 21],⟨areaIndex (1,5,8),false,(798387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[92, 29, 109, 31, 36, 49, 20],⟨areaIndex (1,8,9),true,(243291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[93, 30, 110, 32, 20, 123],⟨areaIndex (2,3,8),true,(123171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[94, 31, 111, 33, 123, 46, 44],⟨areaIndex (2,8,9),true,(173187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[95, 32, 112, 34, 6, 43, 104],⟨areaIndex (7,8,9),true,(1998/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(1998/15625)⟩, ⟨areaIndex (2,8,9),true,(173187/1000000)⟩, ⟨areaIndex (2,3,8),true,(123171/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(243291/1000000)⟩, ⟨areaIndex (1,5,8),false,(798387/1000000)⟩, ⟨areaIndex (1,3,8),true,(184473/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(64741/500000)⟩, ⟨areaIndex (3,7,9),true,(95717/1000000)⟩, ⟨areaIndex (2,3,7),true,(14081/100000)⟩,
   ⟨areaIndex (2,3,8),false,(441563/1000000)⟩, ⟨areaIndex (2,7,9),true,(145087/1000000)⟩, ⟨areaIndex (0,5,8),true,(93959/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[128, 16],⟨areaIndex (1,3,4),true,(175747/250000)⟩⟩, .regular ⟨.polynomial 24,[129, 1],⟨areaIndex (1,4,9),true,(363861/500000)⟩⟩,
   .regular ⟨.polynomial 1,[99, 5, 108],⟨areaIndex (1,4,8),false,(11161/20000)⟩⟩, .regular ⟨.polynomial 25,[133, 131, 16],⟨areaIndex (1,5,8),true,(155649/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 126, 39],⟨areaIndex (2,3,4),true,(159101/500000)⟩⟩, .regular ⟨.polynomial 27,[128, 125, 19],⟨areaIndex (2,4,5),true,(171419/500000)⟩⟩,
   .regular ⟨.polynomial 28,[128, 7, 112],⟨areaIndex (2,4,9),true,(359187/1000000)⟩⟩, .regular ⟨.polynomial 29,[127, 124, 20],⟨areaIndex (2,5,8),true,(155649/500000)⟩⟩,
   .regular ⟨.polynomial 30,[128, 18, 113],⟨areaIndex (2,5,9),true,(331087/1000000)⟩⟩, .regular ⟨.polynomial 31,[117, 115, 9],⟨areaIndex (4,7,9),true,(19617/62500)⟩⟩,
   .regular ⟨.polynomial 32,[149, 50, 147, 9, 107],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 139, 16, 144, 8],⟨areaIndex (1,3,7),true,(18487/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(18487/125000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (4,7,9),true,(19617/62500)⟩,
   ⟨areaIndex (2,5,9),true,(331087/1000000)⟩, ⟨areaIndex (2,5,8),true,(155649/500000)⟩, ⟨areaIndex (2,4,9),true,(359187/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(171419/500000)⟩, ⟨areaIndex (2,3,4),true,(159101/500000)⟩, ⟨areaIndex (1,5,8),true,(155649/500000)⟩,
   ⟨areaIndex (1,4,8),false,(11161/20000)⟩, ⟨areaIndex (1,4,9),true,(363861/500000)⟩, ⟨areaIndex (1,3,4),true,(175747/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[145, 15, 10, 140, 9],⟨areaIndex (1,7,9),true,(8091/50000)⟩⟩, .regular ⟨.polynomial 35,[2, 127, 12, 138, 30],⟨areaIndex (1,3,9),true,(112709/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 127, 149, 49, 110],⟨areaIndex (1,3,8),true,(923/5000)⟩⟩, .regular ⟨.polynomial 4,[10, 128, 141, 50, 111],⟨areaIndex (2,3,8),true,(12333/100000)⟩⟩,
   .regular ⟨.polynomial 36,[142, 126, 141, 129, 25],⟨areaIndex (3,5,9),true,(107191/1000000)⟩⟩, .regular ⟨.polynomial 6,[16, 123, 149, 131, 114],⟨areaIndex (3,4,8),true,(51057/500000)⟩⟩,
   .regular ⟨.polynomial 37,[167, 40, 162, 144, 36],⟨areaIndex (0,3,5),true,(99017/1000000)⟩⟩, .regular ⟨.polynomial 44,[151, 47, 15, 125, 113],⟨areaIndex (4,5,8),true,(59883/500000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 160, 134, 26, 6, 50, 117],⟨areaIndex (0,3,7),true,(51389/500000)⟩⟩, .regular ⟨.polynomial 40,[16, 33, 43, 169, 15, 0, 40],⟨areaIndex (0,4,7),true,(68113/500000)⟩⟩,
   .regular ⟨.polynomial 41,[136, 18, 20, 135, 8, 2, 121],⟨areaIndex (5,8,9),true,(61569/500000)⟩⟩, .regular ⟨.polynomial 42,[29, 2, 11],⟨areaIndex (0,1,3),true,(95039/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(95039/250000)⟩, ⟨areaIndex (5,8,9),true,(61569/500000)⟩, ⟨areaIndex (0,4,7),true,(68113/500000)⟩,
   ⟨areaIndex (0,3,7),true,(51389/500000)⟩, ⟨areaIndex (4,5,8),true,(59883/500000)⟩, ⟨areaIndex (0,3,5),true,(99017/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51057/500000)⟩, ⟨areaIndex (3,5,9),true,(107191/1000000)⟩, ⟨areaIndex (2,3,8),true,(12333/100000)⟩,
   ⟨areaIndex (1,3,8),true,(923/5000)⟩, ⟨areaIndex (1,3,9),true,(112709/1000000)⟩, ⟨areaIndex (1,7,9),true,(8091/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[23, 122, 120],⟨areaIndex (1,4,5),false,(871243/1000000)⟩⟩, .regular ⟨.polynomial 15,[155, 12, 130],⟨areaIndex (1,5,9),true,(17391/50000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 148, 8],⟨areaIndex (2,3,4),true,(79611/250000)⟩⟩, .regular ⟨.polynomial 18,[9, 140, 7],⟨areaIndex (3,4,5),true,(984/3125)⟩⟩,
   .regular ⟨.polynomial 43,[10, 44, 136],⟨areaIndex (3,4,7),true,(74563/250000)⟩⟩, .regular ⟨.polynomial 19,[9, 135, 6],⟨areaIndex (4,5,9),true,(10497/31250)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(2141/3125)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(170389/250000)⟩⟩,
   .regular ⟨.polynomial 22,[26],⟨areaIndex (2,3,4),false,(328581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[136, 20, 173, 39, 178, 18, 143],⟨areaIndex (3,7,8),true,(5161/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[136, 44, 174, 182, 15, 160, 17],⟨areaIndex (3,5,7),true,(71291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[137, 45, 175, 183, 179, 29, 5],⟨areaIndex (4,5,7),true,(15903/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15903/100000)⟩, ⟨areaIndex (3,5,7),true,(71291/500000)⟩, ⟨areaIndex (3,7,8),true,(5161/50000)⟩,
   ⟨areaIndex (2,3,4),false,(328581/500000)⟩, ⟨areaIndex (2,4,5),false,(170389/250000)⟩, ⟨areaIndex (2,3,5),false,(2141/3125)⟩,
   ⟨areaIndex (4,5,9),true,(10497/31250)⟩, ⟨areaIndex (3,4,7),true,(74563/250000)⟩, ⟨areaIndex (3,4,5),true,(984/3125)⟩,
   ⟨areaIndex (2,3,4),true,(79611/250000)⟩, ⟨areaIndex (1,5,9),true,(17391/50000)⟩, ⟨areaIndex (1,4,5),false,(871243/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[138, 46, 176, 184, 47, 28, 13],⟨areaIndex (5,7,8),true,(126993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[136, 8, 170, 25, 189, 18, 181],⟨areaIndex (0,5,7),true,(749/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[137, 20, 170, 23, 190, 19, 182],⟨areaIndex (0,5,8),true,(94877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[36, 147, 167, 172, 28, 12, 23],⟨areaIndex (2,3,7),true,(143933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[37, 148, 168, 173, 177, 33, 41],⟨areaIndex (2,7,9),true,(150723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[138, 147, 44, 173, 141, 8, 166],⟨areaIndex (2,3,8),false,(219233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[46, 5, 170, 172, 28, 25, 152],⟨areaIndex (3,7,9),true,(97787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 8, 163, 3, 197, 19, 195],⟨areaIndex (0,1,7),true,(131979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[140, 24, 157, 26, 43, 179],⟨areaIndex (1,3,8),true,(184659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[141, 25, 158, 27, 143, 20],⟨areaIndex (1,5,8),false,(798119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[142, 26, 159, 28, 32, 44, 20],⟨areaIndex (1,8,9),true,(251743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[143, 27, 160, 29, 20, 173],⟨areaIndex (2,3,8),true,(123427/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(123427/1000000)⟩, ⟨areaIndex (1,8,9),true,(251743/1000000)⟩, ⟨areaIndex (1,5,8),false,(798119/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(184659/1000000)⟩, ⟨areaIndex (0,1,7),true,(131979/1000000)⟩, ⟨areaIndex (3,7,9),true,(97787/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(219233/500000)⟩, ⟨areaIndex (2,7,9),true,(150723/1000000)⟩, ⟨areaIndex (2,3,7),true,(143933/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(94877/1000000)⟩, ⟨areaIndex (0,5,7),true,(749/8000)⟩, ⟨areaIndex (5,7,8),true,(126993/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[144, 28, 161, 30, 173, 41, 39],⟨areaIndex (2,8,9),true,(177011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[145, 29, 162, 31, 6, 39, 154],⟨areaIndex (7,8,9),true,(129151/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[178, 16],⟨areaIndex (1,3,4),true,(70307/100000)⟩⟩, .regular ⟨.polynomial 24,[179, 1],⟨areaIndex (1,4,9),true,(729001/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[149, 5, 158],⟨areaIndex (1,4,8),false,(274799/500000)⟩⟩, .regular ⟨.polynomial 25,[183, 181, 16],⟨areaIndex (1,5,8),true,(312993/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 176, 36],⟨areaIndex (2,3,4),true,(318541/1000000)⟩⟩, .regular ⟨.polynomial 27,[178, 175, 19],⟨areaIndex (2,4,5),true,(34503/100000)⟩⟩,
   .regular ⟨.polynomial 28,[178, 7, 162],⟨areaIndex (2,4,9),true,(363011/1000000)⟩⟩, .regular ⟨.polynomial 29,[177, 174, 20],⟨areaIndex (2,5,8),true,(312993/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[178, 17, 163],⟨areaIndex (2,5,9),true,(336723/1000000)⟩⟩, .regular ⟨.polynomial 31,[167, 165, 9],⟨areaIndex (4,7,9),true,(315151/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(315151/1000000)⟩, ⟨areaIndex (2,5,9),true,(336723/1000000)⟩, ⟨areaIndex (2,5,8),true,(312993/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(363011/1000000)⟩, ⟨areaIndex (2,4,5),true,(34503/100000)⟩, ⟨areaIndex (2,3,4),true,(318541/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(312993/1000000)⟩, ⟨areaIndex (1,4,8),false,(274799/500000)⟩, ⟨areaIndex (1,4,9),true,(729001/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(70307/100000)⟩, ⟨areaIndex (7,8,9),true,(129151/1000000)⟩, ⟨areaIndex (2,8,9),true,(177011/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[199, 46, 197, 9, 157],⟨areaIndex (1,2,3),true,(108271/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 189, 16, 194, 8],⟨areaIndex (1,3,7),true,(18777/125000)⟩⟩,
   .regular ⟨.polynomial 34,[195, 15, 10, 190, 9],⟨areaIndex (1,7,9),true,(41489/250000)⟩⟩, .regular ⟨.polynomial 35,[2, 177, 12, 188, 30],⟨areaIndex (1,3,9),true,(114819/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 177, 199, 46, 160],⟨areaIndex (1,3,8),true,(5771/31250)⟩⟩, .regular ⟨.polynomial 4,[10, 178, 191, 47, 161],⟨areaIndex (2,3,8),true,(123443/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[192, 176, 191, 179, 24],⟨areaIndex (3,5,9),true,(26987/250000)⟩⟩, .regular ⟨.polynomial 6,[16, 173, 199, 181, 164],⟨areaIndex (3,4,8),true,(51061/500000)⟩⟩,
   .regular ⟨.polynomial 37,[217, 40, 212, 194, 36],⟨areaIndex (0,3,5),true,(49861/500000)⟩⟩, .regular ⟨.polynomial 44,[201, 46, 15, 175, 163],⟨areaIndex (4,5,8),true,(60749/500000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 210, 184, 26, 6, 48, 167],⟨areaIndex (0,3,7),true,(104323/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 33, 43, 219, 15, 0, 40],⟨areaIndex (0,4,7),true,(13881/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(13881/100000)⟩, ⟨areaIndex (0,3,7),true,(104323/1000000)⟩, ⟨areaIndex (4,5,8),true,(60749/500000)⟩,
   ⟨areaIndex (0,3,5),true,(49861/500000)⟩, ⟨areaIndex (3,4,8),true,(51061/500000)⟩, ⟨areaIndex (3,5,9),true,(26987/250000)⟩,
   ⟨areaIndex (2,3,8),true,(123443/1000000)⟩, ⟨areaIndex (1,3,8),true,(5771/31250)⟩, ⟨areaIndex (1,3,9),true,(114819/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(41489/250000)⟩, ⟨areaIndex (1,3,7),true,(18777/125000)⟩, ⟨areaIndex (1,2,3),true,(108271/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 41,[186, 18, 20, 185, 8, 2, 171],⟨areaIndex (5,8,9),true,(7747/62500)⟩⟩, .regular ⟨.polynomial 42,[29, 2, 11],⟨areaIndex (0,1,3),true,(193259/500000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 172, 170],⟨areaIndex (1,4,5),false,(871161/1000000)⟩⟩, .regular ⟨.polynomial 15,[205, 12, 180],⟨areaIndex (1,5,9),true,(87989/250000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 198, 8],⟨areaIndex (2,3,4),true,(63713/200000)⟩⟩, .regular ⟨.polynomial 18,[9, 190, 7],⟨areaIndex (3,4,5),true,(15831/50000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 44, 186],⟨areaIndex (3,4,7),true,(149171/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 185, 6],⟨areaIndex (4,5,9),true,(6769/20000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(34169/50000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(136287/200000)⟩⟩,
   .regular ⟨.polynomial 22,[26],⟨areaIndex (2,3,4),false,(65497/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[186, 20, 223, 39, 228, 18, 193],⟨areaIndex (3,7,8),true,(25807/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(25807/250000)⟩, ⟨areaIndex (2,3,4),false,(65497/100000)⟩, ⟨areaIndex (2,4,5),false,(136287/200000)⟩,
   ⟨areaIndex (2,3,5),false,(34169/50000)⟩, ⟨areaIndex (4,5,9),true,(6769/20000)⟩, ⟨areaIndex (3,4,7),true,(149171/500000)⟩,
   ⟨areaIndex (3,4,5),true,(15831/50000)⟩, ⟨areaIndex (2,3,4),true,(63713/200000)⟩, ⟨areaIndex (1,5,9),true,(87989/250000)⟩,
   ⟨areaIndex (1,4,5),false,(871161/1000000)⟩, ⟨areaIndex (0,1,3),true,(193259/500000)⟩, ⟨areaIndex (5,8,9),true,(7747/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[186, 43, 224, 232, 15, 210, 17],⟨areaIndex (3,5,7),true,(143199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[187, 44, 225, 233, 229, 29, 5],⟨areaIndex (4,5,7),true,(31933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[188, 45, 226, 234, 47, 28, 13],⟨areaIndex (5,7,8),true,(64001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[186, 8, 220, 25, 239, 18, 231],⟨areaIndex (0,5,7),true,(93699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[187, 20, 220, 23, 240, 19, 232],⟨areaIndex (0,5,8),true,(95097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[36, 197, 217, 222, 28, 12, 23],⟨areaIndex (2,3,7),true,(146423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[37, 198, 218, 223, 227, 33, 41],⟨areaIndex (2,7,9),true,(30581/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[188, 197, 44, 223, 191, 8, 216],⟨areaIndex (2,3,8),false,(7/16)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[46, 5, 220, 222, 28, 25, 202],⟨areaIndex (3,7,9),true,(98241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 8, 213, 3, 247, 19, 245],⟨areaIndex (0,1,7),true,(8309/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[190, 24, 207, 26, 43, 229],⟨areaIndex (1,3,8),true,(184677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[191, 25, 208, 27, 193, 20],⟨areaIndex (1,5,8),false,(199523/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(199523/250000)⟩, ⟨areaIndex (1,3,8),true,(184677/1000000)⟩, ⟨areaIndex (0,1,7),true,(8309/62500)⟩,
   ⟨areaIndex (3,7,9),true,(98241/1000000)⟩, ⟨areaIndex (2,3,8),false,(7/16)⟩, ⟨areaIndex (2,7,9),true,(30581/200000)⟩,
   ⟨areaIndex (2,3,7),true,(146423/1000000)⟩, ⟨areaIndex (0,5,8),true,(95097/1000000)⟩, ⟨areaIndex (0,5,7),true,(93699/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(64001/500000)⟩, ⟨areaIndex (4,5,7),true,(31933/200000)⟩, ⟨areaIndex (3,5,7),true,(143199/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[192, 26, 209, 28, 32, 44, 20],⟨areaIndex (1,8,9),true,(254079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[193, 27, 210, 29, 20, 223],⟨areaIndex (2,3,8),true,(30863/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[194, 28, 211, 30, 223, 41, 39],⟨areaIndex (2,8,9),true,(11163/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[195, 29, 212, 31, 6, 39, 204],⟨areaIndex (7,8,9),true,(129463/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[228, 16],⟨areaIndex (1,3,4),true,(351539/500000)⟩⟩, .regular ⟨.polynomial 24,[229, 1],⟨areaIndex (1,4,9),true,(729313/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[199, 5, 208],⟨areaIndex (1,4,8),false,(273631/500000)⟩⟩, .regular ⟨.polynomial 25,[233, 231, 16],⟨areaIndex (1,5,8),true,(157001/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 226, 36],⟨areaIndex (2,3,4),true,(159287/500000)⟩⟩, .regular ⟨.polynomial 27,[228, 225, 19],⟨areaIndex (2,4,5),true,(69133/200000)⟩⟩,
   .regular ⟨.polynomial 28,[228, 7, 212],⟨areaIndex (2,4,9),true,(5697/15625)⟩⟩, .regular ⟨.polynomial 29,[227, 224, 20],⟨areaIndex (2,5,8),true,(157001/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(157001/500000)⟩, ⟨areaIndex (2,4,9),true,(5697/15625)⟩, ⟨areaIndex (2,4,5),true,(69133/200000)⟩,
   ⟨areaIndex (2,3,4),true,(159287/500000)⟩, ⟨areaIndex (1,5,8),true,(157001/500000)⟩, ⟨areaIndex (1,4,8),false,(273631/500000)⟩,
   ⟨areaIndex (1,4,9),true,(729313/1000000)⟩, ⟨areaIndex (1,3,4),true,(351539/500000)⟩, ⟨areaIndex (7,8,9),true,(129463/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(11163/62500)⟩, ⟨areaIndex (2,3,8),true,(30863/250000)⟩, ⟨areaIndex (1,8,9),true,(254079/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[228, 17, 213],⟨areaIndex (2,5,9),true,(67781/200000)⟩⟩, .regular ⟨.polynomial 31,[217, 215, 9],⟨areaIndex (4,7,9),true,(315463/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[249, 46, 247, 9, 207],⟨areaIndex (1,2,3),true,(10893/100000)⟩⟩, .regular ⟨.polynomial 33,[10, 239, 16, 244, 8],⟨areaIndex (1,3,7),true,(75431/500000)⟩⟩,
   .regular ⟨.polynomial 34,[245, 15, 10, 240, 9],⟨areaIndex (1,7,9),true,(83557/500000)⟩⟩, .regular ⟨.polynomial 35,[2, 227, 12, 238, 30],⟨areaIndex (1,3,9),true,(57649/500000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 227, 249, 46, 210],⟨areaIndex (1,3,8),true,(184679/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 228, 241, 47, 211],⟨areaIndex (2,3,8),true,(61727/500000)⟩⟩,
   .regular ⟨.polynomial 36,[242, 226, 241, 229, 24],⟨areaIndex (3,5,9),true,(54093/500000)⟩⟩, .regular ⟨.polynomial 6,[16, 223, 249, 231, 214],⟨areaIndex (3,4,8),true,(102123/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[267, 40, 262, 244, 36],⟨areaIndex (0,3,5),true,(99977/1000000)⟩⟩, .regular ⟨.polynomial 44,[251, 46, 15, 225, 213],⟨areaIndex (4,5,8),true,(122113/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(122113/1000000)⟩, ⟨areaIndex (0,3,5),true,(99977/1000000)⟩, ⟨areaIndex (3,4,8),true,(102123/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(54093/500000)⟩, ⟨areaIndex (2,3,8),true,(61727/500000)⟩, ⟨areaIndex (1,3,8),true,(184679/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(57649/500000)⟩, ⟨areaIndex (1,7,9),true,(83557/500000)⟩, ⟨areaIndex (1,3,7),true,(75431/500000)⟩,
   ⟨areaIndex (1,2,3),true,(10893/100000)⟩, ⟨areaIndex (4,7,9),true,(315463/1000000)⟩, ⟨areaIndex (2,5,9),true,(67781/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[19, 260, 234, 26, 6, 48, 217],⟨areaIndex (0,3,7),true,(10483/100000)⟩⟩, .regular ⟨.polynomial 40,[16, 33, 43, 269, 15, 0, 40],⟨areaIndex (0,4,7),true,(139793/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[236, 18, 20, 235, 8, 2, 221],⟨areaIndex (5,8,9),true,(62117/500000)⟩⟩, .regular ⟨.polynomial 42,[29, 2, 11],⟨areaIndex (0,1,3),true,(97159/250000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 222, 220],⟨areaIndex (1,4,5),false,(871153/1000000)⟩⟩, .regular ⟨.polynomial 15,[255, 12, 230],⟨areaIndex (1,5,9),true,(176557/500000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 248, 8],⟨areaIndex (2,3,4),true,(318577/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 240, 7],⟨areaIndex (3,4,5),true,(79309/250000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 44, 236],⟨areaIndex (3,4,7),true,(298351/1000000)⟩⟩, .regular ⟨.polynomial 19,[9, 235, 6],⟨areaIndex (4,5,9),true,(339347/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(170691/250000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(681423/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(681423/1000000)⟩, ⟨areaIndex (2,3,5),false,(170691/250000)⟩, ⟨areaIndex (4,5,9),true,(339347/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(298351/1000000)⟩, ⟨areaIndex (3,4,5),true,(79309/250000)⟩, ⟨areaIndex (2,3,4),true,(318577/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(176557/500000)⟩, ⟨areaIndex (1,4,5),false,(871153/1000000)⟩, ⟨areaIndex (0,1,3),true,(97159/250000)⟩,
   ⟨areaIndex (5,8,9),true,(62117/500000)⟩, ⟨areaIndex (0,4,7),true,(139793/1000000)⟩, ⟨areaIndex (0,3,7),true,(10483/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[26],⟨areaIndex (2,3,4),false,(130867/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[236, 20, 273, 39, 278, 18, 243],⟨areaIndex (3,7,8),true,(103229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[236, 43, 274, 282, 15, 260, 17],⟨areaIndex (3,5,7),true,(71709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[237, 44, 275, 283, 279, 29, 5],⟨areaIndex (4,5,7),true,(15987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[238, 45, 276, 284, 47, 28, 13],⟨areaIndex (5,7,8),true,(8021/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[236, 8, 270, 25, 289, 18, 281],⟨areaIndex (0,5,7),true,(3749/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[237, 20, 270, 23, 290, 19, 282],⟨areaIndex (0,5,8),true,(11897/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[36, 247, 267, 272, 28, 12, 23],⟨areaIndex (2,3,7),true,(9189/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[37, 248, 268, 273, 277, 33, 41],⟨areaIndex (2,7,9),true,(19213/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[238, 247, 44, 273, 241, 8, 266],⟨areaIndex (2,3,8),false,(218609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[46, 5, 270, 272, 28, 25, 252],⟨areaIndex (3,7,9),true,(19671/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 8, 263, 3, 297, 19, 295],⟨areaIndex (0,1,7),true,(33317/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(33317/250000)⟩, ⟨areaIndex (3,7,9),true,(19671/200000)⟩, ⟨areaIndex (2,3,8),false,(218609/500000)⟩,
   ⟨areaIndex (2,7,9),true,(19213/125000)⟩, ⟨areaIndex (2,3,7),true,(9189/62500)⟩, ⟨areaIndex (0,5,8),true,(11897/125000)⟩,
   ⟨areaIndex (0,5,7),true,(3749/40000)⟩, ⟨areaIndex (5,7,8),true,(8021/62500)⟩, ⟨areaIndex (4,5,7),true,(15987/100000)⟩,
   ⟨areaIndex (3,5,7),true,(71709/500000)⟩, ⟨areaIndex (3,7,8),true,(103229/1000000)⟩, ⟨areaIndex (2,3,4),false,(130867/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[240, 24, 257, 26, 242, 19],⟨areaIndex (1,5,8),false,(798089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[241, 25, 258, 27, 31, 43, 19],⟨areaIndex (1,8,9),true,(5093/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[242, 26, 259, 28, 19, 272],⟨areaIndex (2,3,8),true,(24691/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[243, 27, 260, 29, 272, 40, 38],⟨areaIndex (2,8,9),true,(35849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[244, 28, 261, 30, 5, 38, 253],⟨areaIndex (7,8,9),true,(64771/500000)⟩⟩, .regular ⟨.polynomial 23,[277, 15],⟨areaIndex (1,3,4),true,(703079/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[278, 1],⟨areaIndex (1,4,9),true,(45587/62500)⟩⟩, .regular ⟨.polynomial 1,[248, 5, 257],⟨areaIndex (1,4,8),false,(546691/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[282, 280, 15],⟨areaIndex (1,5,8),true,(9823/31250)⟩⟩, .regular ⟨.polynomial 26,[6, 275, 35],⟨areaIndex (2,3,4),true,(159289/500000)⟩⟩,
   .regular ⟨.polynomial 27,[277, 274, 18],⟨areaIndex (2,4,5),true,(34587/100000)⟩⟩, .regular ⟨.polynomial 28,[277, 7, 261],⟨areaIndex (2,4,9),true,(73049/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(73049/200000)⟩, ⟨areaIndex (2,4,5),true,(34587/100000)⟩, ⟨areaIndex (2,3,4),true,(159289/500000)⟩,
   ⟨areaIndex (1,5,8),true,(9823/31250)⟩, ⟨areaIndex (1,4,8),false,(546691/1000000)⟩, ⟨areaIndex (1,4,9),true,(45587/62500)⟩,
   ⟨areaIndex (1,3,4),true,(703079/1000000)⟩, ⟨areaIndex (7,8,9),true,(64771/500000)⟩, ⟨areaIndex (2,8,9),true,(35849/200000)⟩,
   ⟨areaIndex (2,3,8),true,(24691/200000)⟩, ⟨areaIndex (1,8,9),true,(5093/20000)⟩, ⟨areaIndex (1,5,8),false,(798089/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[276, 273, 19],⟨areaIndex (2,5,8),true,(9823/31250)⟩⟩, .regular ⟨.polynomial 30,[277, 16, 262],⟨areaIndex (2,5,9),true,(42463/125000)⟩⟩,
   .regular ⟨.polynomial 45,[40, 24, 266],⟨areaIndex (3,4,7),true,(18647/62500)⟩⟩, .regular ⟨.polynomial 31,[267, 265, 10],⟨areaIndex (4,7,9),true,(157771/500000)⟩⟩,
   .regular ⟨.polynomial 32,[299, 46, 297, 10, 257],⟨areaIndex (1,2,3),true,(109079/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 289, 46, 294, 9],⟨areaIndex (1,3,7),true,(7551/50000)⟩⟩,
   .regular ⟨.polynomial 34,[295, 16, 11, 290, 10],⟨areaIndex (1,7,9),true,(167399/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 277, 13, 288, 30],⟨areaIndex (1,3,9),true,(115431/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 277, 299, 46, 260],⟨areaIndex (1,3,8),true,(4617/25000)⟩⟩, .regular ⟨.polynomial 36,[291, 275, 290, 278, 23],⟨areaIndex (3,5,9),true,(3383/31250)⟩⟩,
   .regular ⟨.polynomial 37,[315, 38, 310, 292, 34],⟨areaIndex (0,3,5),true,(100063/1000000)⟩⟩, .regular ⟨.polynomial 44,[299, 44, 14, 273, 261],⟨areaIndex (4,5,8),true,(122323/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(122323/1000000)⟩, ⟨areaIndex (0,3,5),true,(100063/1000000)⟩, ⟨areaIndex (3,5,9),true,(3383/31250)⟩,
   ⟨areaIndex (1,3,8),true,(4617/25000)⟩, ⟨areaIndex (1,3,9),true,(115431/1000000)⟩, ⟨areaIndex (1,7,9),true,(167399/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(7551/50000)⟩, ⟨areaIndex (1,2,3),true,(109079/1000000)⟩, ⟨areaIndex (4,7,9),true,(157771/500000)⟩,
   ⟨areaIndex (3,4,7),true,(18647/62500)⟩, ⟨areaIndex (2,5,9),true,(42463/125000)⟩, ⟨areaIndex (2,5,8),true,(9823/31250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[18, 308, 282, 24, 4, 46, 265],⟨areaIndex (0,3,7),true,(26253/250000)⟩⟩, .regular ⟨.polynomial 40,[15, 31, 41, 317, 14, 0, 38],⟨areaIndex (0,4,7),true,(140139/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[284, 17, 19, 283, 6, 2, 269],⟨areaIndex (5,8,9),true,(62161/500000)⟩⟩, .regular ⟨.polynomial 42,[27, 2, 9],⟨areaIndex (0,1,3),true,(3893/10000)⟩⟩,
   .regular ⟨.polynomial 15,[302, 9, 277],⟨areaIndex (1,5,9),true,(353399/1000000)⟩⟩, .regular ⟨.polynomial 18,[55, 286, 5],⟨areaIndex (3,4,5),true,(158723/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 280, 3],⟨areaIndex (4,5,9),true,(67929/200000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,5),false,(341277/500000)⟩⟩,
   .regular ⟨.polynomial 22,[22],⟨areaIndex (2,4,5),false,(340711/500000)⟩⟩, .regular ⟨.polynomial 22,[22],⟨areaIndex (2,3,4),false,(65413/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[280, 37, 318, 326, 11, 304, 12],⟨areaIndex (3,5,7),true,(14349/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[281, 38, 319, 327, 323, 24, 4],⟨areaIndex (4,5,7),true,(159937/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(159937/1000000)⟩, ⟨areaIndex (3,5,7),true,(14349/100000)⟩, ⟨areaIndex (2,3,4),false,(65413/100000)⟩,
   ⟨areaIndex (2,4,5),false,(340711/500000)⟩, ⟨areaIndex (2,3,5),false,(341277/500000)⟩, ⟨areaIndex (4,5,9),true,(67929/200000)⟩,
   ⟨areaIndex (3,4,5),true,(158723/500000)⟩, ⟨areaIndex (1,5,9),true,(353399/1000000)⟩, ⟨areaIndex (0,1,3),true,(3893/10000)⟩,
   ⟨areaIndex (5,8,9),true,(62161/500000)⟩, ⟨areaIndex (0,4,7),true,(140139/1000000)⟩, ⟨areaIndex (0,3,7),true,(26253/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[282, 39, 320, 328, 41, 23, 9],⟨areaIndex (5,7,8),true,(2569/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[280, 22, 314, 19, 333, 14, 325],⟨areaIndex (0,5,7),true,(46867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[281, 64, 314, 17, 334, 15, 326],⟨areaIndex (0,5,8),true,(95203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[31, 291, 311, 316, 22, 29, 36],⟨areaIndex (2,3,7),true,(147163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[32, 292, 312, 317, 321, 28, 36],⟨areaIndex (2,7,9),true,(2406/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[282, 291, 39, 317, 285, 7, 310],⟨areaIndex (2,3,8),false,(218567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[41, 5, 314, 316, 22, 20, 296],⟨areaIndex (3,7,9),true,(98387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 307, 3, 341, 15, 339],⟨areaIndex (0,1,7),true,(133371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[284, 20, 301, 70, 24, 37, 15],⟨areaIndex (1,8,9),true,(254801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[285, 21, 302, 71, 314, 33, 31],⟨areaIndex (2,8,9),true,(89743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[286, 22, 303, 72, 3, 30, 295],⟨areaIndex (7,8,9),true,(129563/1000000)⟩⟩, .regular ⟨.polynomial 24,[319, 0],⟨areaIndex (1,4,9),true,(729413/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(729413/1000000)⟩, ⟨areaIndex (7,8,9),true,(129563/1000000)⟩, ⟨areaIndex (2,8,9),true,(89743/500000)⟩,
   ⟨areaIndex (1,8,9),true,(254801/1000000)⟩, ⟨areaIndex (0,1,7),true,(133371/1000000)⟩, ⟨areaIndex (3,7,9),true,(98387/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(218567/500000)⟩, ⟨areaIndex (2,7,9),true,(2406/15625)⟩, ⟨areaIndex (2,3,7),true,(147163/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(95203/1000000)⟩, ⟨areaIndex (0,5,7),true,(46867/500000)⟩, ⟨areaIndex (5,7,8),true,(2569/20000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 1,[289, 3, 298],⟨areaIndex (1,4,8),false,(27327/50000)⟩⟩, .regular ⟨.polynomial 25,[323, 321, 12],⟨areaIndex (1,5,8),true,(6289/20000)⟩⟩,
   .regular ⟨.polynomial 27,[317, 314, 14],⟨areaIndex (2,4,5),true,(345937/1000000)⟩⟩, .regular ⟨.polynomial 28,[317, 5, 301],⟨areaIndex (2,4,9),true,(182743/500000)⟩⟩,
   .regular ⟨.polynomial 29,[316, 313, 15],⟨areaIndex (2,5,8),true,(6289/20000)⟩⟩, .regular ⟨.polynomial 30,[317, 12, 302],⟨areaIndex (2,5,9),true,(21249/62500)⟩⟩,
   .regular ⟨.polynomial 31,[306, 304, 7],⟨areaIndex (4,7,9),true,(315563/1000000)⟩⟩, .regular ⟨.polynomial 32,[338, 35, 336, 49, 296],⟨areaIndex (1,2,3),true,(109121/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[50, 328, 35, 333, 7],⟨areaIndex (1,3,7),true,(75531/500000)⟩⟩, .regular ⟨.polynomial 34,[334, 12, 9, 329, 8],⟨areaIndex (1,7,9),true,(6699/40000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 316, 52, 327, 24],⟨areaIndex (1,3,9),true,(115473/1000000)⟩⟩, .regular ⟨.polynomial 36,[329, 313, 328, 316, 17],⟨areaIndex (3,5,9),true,(108277/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(108277/1000000)⟩, ⟨areaIndex (1,3,9),true,(115473/1000000)⟩, ⟨areaIndex (1,7,9),true,(6699/40000)⟩,
   ⟨areaIndex (1,3,7),true,(75531/500000)⟩, ⟨areaIndex (1,2,3),true,(109121/1000000)⟩, ⟨areaIndex (4,7,9),true,(315563/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(21249/62500)⟩, ⟨areaIndex (2,5,8),true,(6289/20000)⟩, ⟨areaIndex (2,4,9),true,(182743/500000)⟩,
   ⟨areaIndex (2,4,5),true,(345937/1000000)⟩, ⟨areaIndex (1,5,8),true,(6289/20000)⟩, ⟨areaIndex (1,4,8),false,(27327/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[353, 30, 348, 330, 27],⟨areaIndex (0,3,5),true,(25023/250000)⟩⟩, .regular ⟨.polynomial 44,[337, 34, 11, 311, 299],⟨areaIndex (4,5,8),true,(12239/100000)⟩⟩,
   .regular ⟨.polynomial 39,[56, 346, 320, 18, 3, 36, 303],⟨areaIndex (0,3,7),true,(52537/500000)⟩⟩, .regular ⟨.polynomial 40,[53, 25, 33, 355, 12, 0, 31],⟨areaIndex (0,4,7),true,(140257/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[322, 14, 16, 321, 5, 2, 307],⟨areaIndex (5,8,9),true,(2487/20000)⟩⟩, .regular ⟨.polynomial 42,[21, 2, 8],⟨areaIndex (0,1,3),true,(389507/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[340, 8, 315],⟨areaIndex (1,5,9),true,(14139/40000)⟩⟩, .regular ⟨.polynomial 18,[93, 324, 5],⟨areaIndex (3,4,5),true,(317513/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 318, 3],⟨areaIndex (4,5,9),true,(16987/50000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,5),false,(682487/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19],⟨areaIndex (2,3,4),false,(654063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[317, 30, 355, 363, 10, 341, 11],⟨areaIndex (3,5,7),true,(71757/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(71757/500000)⟩, ⟨areaIndex (2,3,4),false,(654063/1000000)⟩, ⟨areaIndex (2,3,5),false,(682487/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(16987/50000)⟩, ⟨areaIndex (3,4,5),true,(317513/1000000)⟩, ⟨areaIndex (1,5,9),true,(14139/40000)⟩,
   ⟨areaIndex (0,1,3),true,(389507/1000000)⟩, ⟨areaIndex (5,8,9),true,(2487/20000)⟩, ⟨areaIndex (0,4,7),true,(140257/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(52537/500000)⟩, ⟨areaIndex (4,5,8),true,(12239/100000)⟩, ⟨areaIndex (0,3,5),true,(25023/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[318, 31, 356, 364, 360, 21, 3],⟨areaIndex (4,5,7),true,(159959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[319, 32, 357, 365, 34, 20, 8],⟨areaIndex (5,7,8),true,(128489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[317, 59, 351, 17, 370, 13, 362],⟨areaIndex (0,5,7),true,(93737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[318, 101, 351, 54, 371, 14, 363],⟨areaIndex (0,5,8),true,(23803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[27, 328, 348, 353, 20, 66, 73],⟨areaIndex (2,3,7),true,(147201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[28, 329, 349, 354, 358, 25, 31],⟨areaIndex (2,7,9),true,(154083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[319, 328, 33, 354, 322, 7, 347],⟨areaIndex (2,3,8),false,(437109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[78, 5, 351, 353, 20, 19, 333],⟨areaIndex (3,7,9),true,(49199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 8, 344, 3, 378, 14, 376],⟨areaIndex (0,1,7),true,(133403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[321, 19, 338, 107, 22, 33, 14],⟨areaIndex (1,8,9),true,(127423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[322, 20, 339, 108, 351, 30, 28],⟨areaIndex (2,8,9),true,(179573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[323, 21, 340, 109, 3, 28, 332],⟨areaIndex (7,8,9),true,(12957/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(12957/100000)⟩, ⟨areaIndex (2,8,9),true,(179573/1000000)⟩, ⟨areaIndex (1,8,9),true,(127423/500000)⟩,
   ⟨areaIndex (0,1,7),true,(133403/1000000)⟩, ⟨areaIndex (3,7,9),true,(49199/500000)⟩, ⟨areaIndex (2,3,8),false,(437109/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(154083/1000000)⟩, ⟨areaIndex (2,3,7),true,(147201/1000000)⟩, ⟨areaIndex (0,5,8),true,(23803/250000)⟩,
   ⟨areaIndex (0,5,7),true,(93737/1000000)⟩, ⟨areaIndex (5,7,8),true,(128489/1000000)⟩, ⟨areaIndex (4,5,7),true,(159959/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[356, 0],⟨areaIndex (1,4,9),true,(36471/50000)⟩⟩, .regular ⟨.polynomial 1,[326, 3, 335],⟨areaIndex (1,4,8),false,(109299/200000)⟩⟩,
   .regular ⟨.polynomial 25,[360, 358, 12],⟨areaIndex (1,5,8),true,(314489/1000000)⟩⟩, .regular ⟨.polynomial 27,[354, 351, 14],⟨areaIndex (2,4,5),true,(345959/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[354, 5, 338],⟨areaIndex (2,4,9),true,(365573/1000000)⟩⟩, .regular ⟨.polynomial 29,[353, 350, 15],⟨areaIndex (2,5,8),true,(314489/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[342, 340, 6],⟨areaIndex (4,7,9),true,(31557/100000)⟩⟩, .regular ⟨.polynomial 32,[374, 32, 372, 85, 332],⟨areaIndex (1,2,3),true,(54567/500000)⟩⟩,
   .regular ⟨.polynomial 33,[86, 364, 71, 369, 6],⟨areaIndex (1,3,7),true,(75537/500000)⟩⟩, .regular ⟨.polynomial 34,[370, 11, 8, 365, 7],⟨areaIndex (1,7,9),true,(167497/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 352, 88, 363, 23],⟨areaIndex (1,3,9),true,(115487/1000000)⟩⟩, .regular ⟨.polynomial 36,[365, 349, 364, 352, 16],⟨areaIndex (3,5,9),true,(108283/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(108283/1000000)⟩, ⟨areaIndex (1,3,9),true,(115487/1000000)⟩, ⟨areaIndex (1,7,9),true,(167497/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(75537/500000)⟩, ⟨areaIndex (1,2,3),true,(54567/500000)⟩, ⟨areaIndex (4,7,9),true,(31557/100000)⟩,
   ⟨areaIndex (2,5,8),true,(314489/1000000)⟩, ⟨areaIndex (2,4,9),true,(365573/1000000)⟩, ⟨areaIndex (2,4,5),true,(345959/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(314489/1000000)⟩, ⟨areaIndex (1,4,8),false,(109299/200000)⟩, ⟨areaIndex (1,4,9),true,(36471/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[389, 28, 384, 366, 63],⟨areaIndex (0,3,5),true,(100101/1000000)⟩⟩, .regular ⟨.polynomial 44,[373, 32, 10, 347, 335],⟨areaIndex (4,5,8),true,(30603/250000)⟩⟩,
   .regular ⟨.polynomial 39,[92, 382, 356, 17, 3, 34, 339],⟨areaIndex (0,3,7),true,(52547/500000)⟩⟩, .regular ⟨.polynomial 40,[89, 24, 31, 391, 11, 0, 29],⟨areaIndex (0,4,7),true,(70147/500000)⟩⟩,
   .regular ⟨.polynomial 41,[358, 13, 15, 357, 5, 2, 343],⟨areaIndex (5,8,9),true,(3109/25000)⟩⟩, .regular ⟨.polynomial 42,[20, 2, 8],⟨areaIndex (0,1,3),true,(389571/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[376, 8, 351],⟨areaIndex (1,5,9),true,(353497/1000000)⟩⟩, .regular ⟨.polynomial 18,[129, 360, 5],⟨areaIndex (3,4,5),true,(63507/200000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 354, 3],⟨areaIndex (4,5,9),true,(84943/250000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,5),false,(136493/200000)⟩⟩,
   .regular ⟨.polynomial 22,[18],⟨areaIndex (2,3,4),false,(654041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[353, 29, 391, 399, 10, 377, 11],⟨areaIndex (3,5,7),true,(71761/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(71761/500000)⟩, ⟨areaIndex (2,3,4),false,(654041/1000000)⟩, ⟨areaIndex (2,3,5),false,(136493/200000)⟩,
   ⟨areaIndex (4,5,9),true,(84943/250000)⟩, ⟨areaIndex (3,4,5),true,(63507/200000)⟩, ⟨areaIndex (1,5,9),true,(353497/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(389571/1000000)⟩, ⟨areaIndex (5,8,9),true,(3109/25000)⟩, ⟨areaIndex (0,4,7),true,(70147/500000)⟩,
   ⟨areaIndex (0,3,7),true,(52547/500000)⟩, ⟨areaIndex (4,5,8),true,(30603/250000)⟩, ⟨areaIndex (0,3,5),true,(100101/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[354, 30, 392, 400, 396, 20, 3],⟨areaIndex (4,5,7),true,(79983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[355, 31, 393, 401, 33, 19, 8],⟨areaIndex (5,7,8),true,(64251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[353, 95, 387, 17, 406, 13, 398],⟨areaIndex (0,5,7),true,(46869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[25, 363, 383, 388, 19, 101, 108],⟨areaIndex (2,3,7),true,(147213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[26, 364, 384, 389, 393, 23, 29],⟨areaIndex (2,7,9),true,(154117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[354, 363, 31, 389, 357, 6, 382],⟨areaIndex (2,3,8),false,(4371/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[113, 4, 386, 388, 19, 18, 368],⟨areaIndex (3,7,9),true,(98401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 7, 379, 3, 413, 13, 411],⟨areaIndex (0,1,7),true,(133413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[356, 18, 373, 142, 21, 31, 13],⟨areaIndex (1,8,9),true,(12743/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[357, 19, 374, 143, 2, 26, 366],⟨areaIndex (7,8,9),true,(32393/250000)⟩⟩,
   .regular ⟨.polynomial 24,[390, 0],⟨areaIndex (1,4,9),true,(364711/500000)⟩⟩, .regular ⟨.polynomial 1,[360, 2, 369],⟨areaIndex (1,4,8),false,(546481/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(546481/1000000)⟩, ⟨areaIndex (1,4,9),true,(364711/500000)⟩, ⟨areaIndex (7,8,9),true,(32393/250000)⟩,
   ⟨areaIndex (1,8,9),true,(12743/50000)⟩, ⟨areaIndex (0,1,7),true,(133413/1000000)⟩, ⟨areaIndex (3,7,9),true,(98401/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(4371/10000)⟩, ⟨areaIndex (2,7,9),true,(154117/1000000)⟩, ⟨areaIndex (2,3,7),true,(147213/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(46869/500000)⟩, ⟨areaIndex (5,7,8),true,(64251/500000)⟩, ⟨areaIndex (4,5,7),true,(79983/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[394, 392, 10],⟨areaIndex (1,5,8),true,(157251/500000)⟩⟩, .regular ⟨.polynomial 27,[388, 385, 12],⟨areaIndex (2,4,5),true,(172983/500000)⟩⟩,
   .regular ⟨.polynomial 32,[405, 27, 403, 116, 363],⟨areaIndex (1,2,3),true,(54569/500000)⟩⟩, .regular ⟨.polynomial 33,[117, 395, 102, 400, 3],⟨areaIndex (1,3,7),true,(75539/500000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 382, 118, 393, 17],⟨areaIndex (1,3,9),true,(115491/1000000)⟩⟩, .regular ⟨.polynomial 36,[395, 379, 394, 382, 11],⟨areaIndex (3,5,9),true,(21657/200000)⟩⟩,
   .regular ⟨.polynomial 37,[419, 22, 414, 396, 93],⟨areaIndex (0,3,5),true,(12513/125000)⟩⟩, .regular ⟨.polynomial 44,[403, 26, 6, 377, 365],⟨areaIndex (4,5,8),true,(6121/50000)⟩⟩,
   .regular ⟨.polynomial 39,[122, 412, 386, 12, 3, 28, 369],⟨areaIndex (0,3,7),true,(105101/1000000)⟩⟩, .regular ⟨.polynomial 40,[119, 18, 25, 421, 7, 0, 23],⟨areaIndex (0,4,7),true,(140307/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 1, 6],⟨areaIndex (0,1,3),true,(48699/125000)⟩⟩, .regular ⟨.polynomial 18,[157, 388, 3],⟨areaIndex (3,4,5),true,(317543/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(317543/1000000)⟩, ⟨areaIndex (0,1,3),true,(48699/125000)⟩, ⟨areaIndex (0,4,7),true,(140307/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(105101/1000000)⟩, ⟨areaIndex (4,5,8),true,(6121/50000)⟩, ⟨areaIndex (0,3,5),true,(12513/125000)⟩,
   ⟨areaIndex (3,5,9),true,(21657/200000)⟩, ⟨areaIndex (1,3,9),true,(115491/1000000)⟩, ⟨areaIndex (1,3,7),true,(75539/500000)⟩,
   ⟨areaIndex (1,2,3),true,(54569/500000)⟩, ⟨areaIndex (2,4,5),true,(172983/500000)⟩, ⟨areaIndex (1,5,8),true,(157251/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 21,[0],⟨areaIndex (2,3,5),false,(682457/1000000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (2,3,4),false,(327017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[380, 21, 418, 426, 7, 404, 8],⟨areaIndex (3,5,7),true,(35881/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[15, 387, 407, 412, 12, 125, 132],⟨areaIndex (2,3,7),true,(9201/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[3, 1, 400, 0, 434, 5, 432],⟨areaIndex (0,1,7),true,(133417/1000000)⟩⟩, .regular ⟨.polynomial 32,[420, 12, 418, 131, 378],⟨areaIndex (1,2,3),true,(109139/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 396, 132, 407, 4],⟨areaIndex (1,3,9),true,(28873/250000)⟩⟩, .regular ⟨.polynomial 39,[133, 423, 397, 2, 0, 9, 380],⟨areaIndex (0,3,7),true,(105103/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(105103/1000000)⟩, ⟨areaIndex (1,3,9),true,(28873/250000)⟩, ⟨areaIndex (1,2,3),true,(109139/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(133417/1000000)⟩, ⟨areaIndex (2,3,7),true,(9201/62500)⟩, ⟨areaIndex (3,5,7),true,(35881/250000)⟩,
   ⟨areaIndex (2,3,4),false,(327017/500000)⟩, ⟨areaIndex (2,3,5),false,(682457/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(105103/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(46869/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(703079/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(364711/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmpStage0
