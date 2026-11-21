module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,8),false,(160428189581/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (160428189581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 1 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 3 4 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 1 3 4 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,5)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation21 : Relation := .fan (0,1,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,5,8) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,8) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 7 2 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,1,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 32, 17],⟨areaIndex (1,3,8),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 18, 16],⟨areaIndex (4,5,8),false,(398057/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 36, 39, 38, 5],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 19, 39, 29, 5],⟨areaIndex (1,3,9),true,(21337/200000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 19, 39, 21, 5],⟨areaIndex (1,3,8),true,(176737/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 20, 32, 22, 6],⟨areaIndex (2,3,8),true,(1729/15625)⟩⟩,
   .regular ⟨.polynomial 6,[59, 25, 50, 42, 13],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 24, 53, 39, 6],⟨areaIndex (0,4,8),true,(24837/250000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 23, 38, 25, 7],⟨areaIndex (4,5,8),true,(24837/250000)⟩⟩, .regular ⟨.polynomial 9,[45, 52, 28, 60, 2, 56, 13],⟨areaIndex (0,4,7),true,(101789/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 39, 25, 43, 27, 41, 8],⟨areaIndex (1,3,7),true,(679/6250)⟩⟩, .regular ⟨.polynomial 11,[47, 31, 27, 49, 7, 35, 14],⟨areaIndex (2,3,7),true,(112273/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(112273/1000000)⟩, ⟨areaIndex (1,3,7),true,(679/6250)⟩, ⟨areaIndex (0,4,7),true,(101789/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(24837/250000)⟩, ⟨areaIndex (0,4,8),true,(24837/250000)⟩, ⟨areaIndex (1,4,5),true,(27689/250000)⟩,
   ⟨areaIndex (2,3,8),true,(1729/15625)⟩, ⟨areaIndex (1,3,8),true,(176737/1000000)⟩, ⟨areaIndex (1,3,9),true,(21337/200000)⟩,
   ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (4,5,8),false,(398057/1000000)⟩, ⟨areaIndex (1,3,8),false,(522341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 59, 0],⟨areaIndex (0,2,3),true,(298273/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 17, 14],⟨areaIndex (1,4,5),false,(880231/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 9, 31],⟨areaIndex (1,4,8),false,(156151/250000)⟩⟩, .regular ⟨.polynomial 15,[9, 38, 32],⟨areaIndex (2,3,4),true,(18541/62500)⟩⟩,
   .regular ⟨.polynomial 16,[33, 31, 7],⟨areaIndex (3,4,5),true,(71337/250000)⟩⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [67, 2] ⟨areaIndex (0,1,4),true,(108653/1000000)⟩,
   .support 18 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [36, 19] ⟨areaIndex (3,5,7),true,(119711/1000000)⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,5),false,(178663/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(43959/62500)⟩⟩, .regular ⟨.polynomial 20,[46],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[33, 11, 69, 73, 64, 52, 37],⟨areaIndex (5,7,8),true,(56323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[33, 52, 64, 74, 10, 20, 17],⟨areaIndex (2,3,7),true,(15641/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(15641/125000)⟩, ⟨areaIndex (5,7,8),true,(56323/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(43959/62500)⟩, ⟨areaIndex (2,3,5),false,(178663/250000)⟩, ⟨areaIndex (3,5,7),true,(119711/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(108653/1000000)⟩, ⟨areaIndex (3,4,5),true,(71337/250000)⟩, ⟨areaIndex (2,3,4),true,(18541/62500)⟩,
   ⟨areaIndex (1,4,8),false,(156151/250000)⟩, ⟨areaIndex (1,4,5),false,(880231/1000000)⟩, ⟨areaIndex (0,2,3),true,(298273/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[33, 0, 71, 72, 68, 49, 7],⟨areaIndex (4,5,7),true,(132123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[33, 49, 15, 73, 70, 51, 41],⟨areaIndex (3,7,9),true,(13223/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,5, false⟩,[33, 43, 18, 72, 78, 30, 12],⟨areaIndex (1,5,8),false,(107433/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[33, 40, 67, 17, 81, 66, 64],⟨areaIndex (1,2,7),true,(28163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[33, 45, 60, 23, 21, 11],⟨areaIndex (4,5,8),true,(50267/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[2, 6, 58, 60, 26, 56, 23],⟨areaIndex (2,3,7),true,(17033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[8, 47, 53, 24, 10, 9],⟨areaIndex (2,5,8),false,(9699/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 8, 52, 53, 85, 83, 81],⟨areaIndex (0,1,7),true,(60433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[33, 3, 47, 49, 79, 22, 75],⟨areaIndex (0,7,8),true,(94399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[34, 4, 48, 50, 38, 26],⟨areaIndex (1,4,8),false,(147973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[35, 5, 49, 51, 38, 20],⟨areaIndex (1,5,8),false,(407501/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[36, 6, 50, 52, 19, 62],⟨areaIndex (2,3,8),true,(113467/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(113467/1000000)⟩, ⟨areaIndex (1,5,8),false,(407501/500000)⟩, ⟨areaIndex (1,4,8),false,(147973/250000)⟩,
   ⟨areaIndex (0,7,8),true,(94399/1000000)⟩, ⟨areaIndex (0,1,7),true,(60433/500000)⟩, ⟨areaIndex (2,5,8),false,(9699/15625)⟩,
   ⟨areaIndex (2,3,7),true,(17033/125000)⟩, ⟨areaIndex (4,5,8),true,(50267/500000)⟩, ⟨areaIndex (1,2,7),true,(28163/250000)⟩,
   ⟨areaIndex (1,5,8),false,(107433/125000)⟩, ⟨areaIndex (3,7,9),true,(13223/100000)⟩, ⟨areaIndex (4,5,7),true,(132123/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[36, 48, 50, 53, 6, 60, 56],⟨areaIndex (2,7,8),true,(98797/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 4, 66],⟨areaIndex (0,1,8),true,(61653/200000)⟩⟩,
   .regular ⟨.polynomial 22,[85, 78, 12],⟨areaIndex (0,3,9),true,(31823/100000)⟩⟩, .regular ⟨.polynomial 23,[11, 72, 63],⟨areaIndex (1,2,4),true,(74663/250000)⟩⟩,
   .regular ⟨.polynomial 24,[71, 69, 17],⟨areaIndex (1,5,8),true,(149323/500000)⟩⟩, .regular ⟨.polynomial 25,[5, 64, 58],⟨areaIndex (2,3,4),true,(299467/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[66, 64, 17],⟨areaIndex (2,4,5),true,(318123/1000000)⟩⟩, .regular ⟨.polynomial 27,[65, 6, 20],⟨areaIndex (2,5,8),true,(304443/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[61, 59, 15],⟨areaIndex (3,4,5),true,(143267/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 41, 82, 81, 48],⟨areaIndex (1,2,3),true,(6737/62500)⟩⟩,
   .regular ⟨.polynomial 28,[82, 75, 41, 79, 12],⟨areaIndex (1,3,7),true,(136813/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 63, 83, 73, 25],⟨areaIndex (1,3,9),true,(32807/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(32807/250000)⟩, ⟨areaIndex (1,3,7),true,(136813/1000000)⟩, ⟨areaIndex (1,2,3),true,(6737/62500)⟩,
   ⟨areaIndex (3,4,5),true,(143267/500000)⟩, ⟨areaIndex (2,5,8),true,(304443/1000000)⟩, ⟨areaIndex (2,4,5),true,(318123/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(299467/1000000)⟩, ⟨areaIndex (1,5,8),true,(149323/500000)⟩, ⟨areaIndex (1,2,4),true,(74663/250000)⟩,
   ⟨areaIndex (0,3,9),true,(31823/100000)⟩, ⟨areaIndex (0,1,8),true,(61653/200000)⟩, ⟨areaIndex (2,7,8),true,(98797/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[6, 63, 75, 65, 49],⟨areaIndex (2,3,8),true,(22783/200000)⟩⟩, .regular ⟨.polynomial 6,[31, 4, 93, 85, 56],⟨areaIndex (1,4,5),true,(1761/15625)⟩⟩,
   .regular ⟨.polynomial 8,[82, 65, 9, 67, 49],⟨areaIndex (4,5,8),true,(51423/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 94, 6, 99, 8, 98, 31],⟨areaIndex (0,4,7),true,(14707/125000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 99, 5],⟨areaIndex (0,1,3),true,(350679/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 76, 70],⟨areaIndex (2,3,4),true,(59983/200000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 69, 3],⟨areaIndex (3,4,5),true,(144423/500000)⟩⟩, .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 21] ⟨areaIndex (0,1,4),true,(129907/1000000)⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(355577/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(140017/200000)⟩⟩,
   .regular ⟨.polynomial 20,[15],⟨areaIndex (2,3,4),false,(681877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[68, 29, 106, 107, 103, 16, 4],⟨areaIndex (4,5,7),true,(136531/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(136531/1000000)⟩, ⟨areaIndex (2,3,4),false,(681877/1000000)⟩, ⟨areaIndex (2,4,5),false,(140017/200000)⟩,
   ⟨areaIndex (2,3,5),false,(355577/500000)⟩, ⟨areaIndex (0,1,4),true,(129907/1000000)⟩, ⟨areaIndex (3,4,5),true,(144423/500000)⟩,
   ⟨areaIndex (2,3,4),true,(59983/200000)⟩, ⟨areaIndex (0,1,3),true,(350679/1000000)⟩, ⟨areaIndex (0,4,7),true,(14707/125000)⟩,
   ⟨areaIndex (4,5,8),true,(51423/500000)⟩, ⟨areaIndex (1,4,5),true,(1761/15625)⟩, ⟨areaIndex (2,3,8),true,(22783/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[69, 30, 107, 108, 102, 16, 75],⟨areaIndex (5,7,8),true,(7179/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[69, 85, 9, 109, 22, 87, 77],⟨areaIndex (3,7,9),true,(136367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[68, 75, 102, 10, 116, 22, 99],⟨areaIndex (1,2,7),true,(114729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 2, 92, 94, 17, 90, 14],⟨areaIndex (2,3,7),true,(143653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 45, 86, 0, 118, 11, 116],⟨areaIndex (0,1,7),true,(126697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[66, 14, 80, 82, 112, 13, 108],⟨areaIndex (0,7,8),true,(48463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[67, 15, 81, 83, 71, 16],⟨areaIndex (1,4,8),false,(295791/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[68, 16, 82, 84, 13, 94],⟨areaIndex (2,3,8),true,(56993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[68, 80, 82, 85, 4, 92, 88],⟨areaIndex (2,7,8),true,(99787/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 3, 98],⟨areaIndex (0,1,8),true,(316623/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[117, 110, 8],⟨areaIndex (0,3,9),true,(322367/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 104, 95],⟨areaIndex (1,2,4),true,(300729/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300729/1000000)⟩, ⟨areaIndex (0,3,9),true,(322367/1000000)⟩, ⟨areaIndex (0,1,8),true,(316623/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(99787/1000000)⟩, ⟨areaIndex (2,3,8),true,(56993/500000)⟩, ⟨areaIndex (1,4,8),false,(295791/500000)⟩,
   ⟨areaIndex (0,7,8),true,(48463/500000)⟩, ⟨areaIndex (0,1,7),true,(126697/1000000)⟩, ⟨areaIndex (2,3,7),true,(143653/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114729/1000000)⟩, ⟨areaIndex (3,7,9),true,(136367/1000000)⟩, ⟨areaIndex (5,7,8),true,(7179/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[103, 101, 11],⟨areaIndex (1,5,8),true,(4701/15625)⟩⟩, .regular ⟨.polynomial 25,[5, 96, 90],⟨areaIndex (2,3,4),true,(149993/500000)⟩⟩,
   .regular ⟨.polynomial 26,[98, 96, 14],⟨areaIndex (2,4,5),true,(322531/1000000)⟩⟩, .regular ⟨.polynomial 27,[97, 6, 14],⟨areaIndex (2,5,8),true,(307651/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 28, 113, 112, 79],⟨areaIndex (1,2,3),true,(116293/1000000)⟩⟩, .regular ⟨.polynomial 28,[113, 106, 72, 110, 10],⟨areaIndex (1,3,7),true,(34221/250000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 94, 114, 104, 19],⟨areaIndex (1,3,9),true,(35559/250000)⟩⟩, .regular ⟨.polynomial 5,[5, 94, 106, 96, 80],⟨areaIndex (2,3,8),true,(56999/500000)⟩⟩,
   .regular ⟨.polynomial 6,[24, 25, 124, 116, 87],⟨areaIndex (1,4,5),true,(15029/125000)⟩⟩, .regular ⟨.polynomial 31,[130, 26, 125, 108, 23],⟨areaIndex (0,3,5),true,(11703/125000)⟩⟩,
   .regular ⟨.polynomial 8,[114, 97, 9, 99, 81],⟨areaIndex (4,5,8),true,(103241/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 126, 28, 131, 8, 130, 26],⟨areaIndex (0,4,7),true,(59591/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(59591/500000)⟩, ⟨areaIndex (4,5,8),true,(103241/1000000)⟩, ⟨areaIndex (0,3,5),true,(11703/125000)⟩,
   ⟨areaIndex (1,4,5),true,(15029/125000)⟩, ⟨areaIndex (2,3,8),true,(56999/500000)⟩, ⟨areaIndex (1,3,9),true,(35559/250000)⟩,
   ⟨areaIndex (1,3,7),true,(34221/250000)⟩, ⟨areaIndex (1,2,3),true,(116293/1000000)⟩, ⟨areaIndex (2,5,8),true,(307651/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(322531/1000000)⟩, ⟨areaIndex (2,3,4),true,(149993/500000)⟩, ⟨areaIndex (1,5,8),true,(4701/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[4, 107, 101],⟨areaIndex (2,3,4),true,(149999/500000)⟩⟩, .regular ⟨.polynomial 16,[102, 100, 2],⟨areaIndex (3,4,5),true,(289241/1000000)⟩⟩,
   .support 17 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [16, 19] ⟨areaIndex (0,1,4),true,(5341/40000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(710759/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(350001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[98, 25, 136, 137, 133, 14, 3],⟨areaIndex (4,5,7),true,(137027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[99, 26, 137, 138, 132, 14, 105],⟨areaIndex (5,7,8),true,(28799/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[99, 115, 7, 139, 20, 117, 107],⟨areaIndex (3,7,9),true,(136803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[98, 105, 132, 8, 146, 20, 129],⟨areaIndex (1,2,7),true,(28737/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[98, 111, 126, 15, 145, 11, 137],⟨areaIndex (0,5,7),true,(11633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[99, 111, 126, 89, 146, 12, 138],⟨areaIndex (0,5,8),true,(46597/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[60, 4, 124, 126, 18, 122, 15],⟨areaIndex (2,3,7),true,(148777/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(148777/1000000)⟩, ⟨areaIndex (0,5,8),true,(46597/500000)⟩, ⟨areaIndex (0,5,7),true,(11633/125000)⟩,
   ⟨areaIndex (1,2,7),true,(28737/250000)⟩, ⟨areaIndex (3,7,9),true,(136803/1000000)⟩, ⟨areaIndex (5,7,8),true,(28799/250000)⟩,
   ⟨areaIndex (4,5,7),true,(137027/1000000)⟩, ⟨areaIndex (2,4,5),false,(350001/500000)⟩, ⟨areaIndex (2,3,5),false,(710759/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(5341/40000)⟩, ⟨areaIndex (3,4,5),true,(289241/1000000)⟩, ⟨areaIndex (2,3,4),true,(149999/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[97, 13, 111, 113, 101, 15],⟨areaIndex (1,4,8),false,(590383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[98, 14, 112, 114, 12, 124],⟨areaIndex (2,3,8),true,(57/500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[98, 110, 112, 115, 2, 122, 118],⟨areaIndex (2,7,8),true,(50237/500000)⟩⟩, .regular ⟨.polynomial 22,[146, 139, 7],⟨areaIndex (0,3,9),true,(322803/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 133, 124],⟨areaIndex (1,2,4),true,(75237/250000)⟩⟩, .regular ⟨.polynomial 24,[132, 130, 10],⟨areaIndex (1,5,8),true,(75299/250000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 125, 119],⟨areaIndex (2,3,4),true,(3/10)⟩⟩, .regular ⟨.polynomial 26,[127, 125, 13],⟨areaIndex (2,4,5),true,(323027/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[126, 5, 13],⟨areaIndex (2,5,8),true,(30867/100000)⟩⟩, .regular ⟨.polynomial 2,[4, 26, 142, 141, 108],⟨areaIndex (1,2,3),true,(120029/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[142, 135, 101, 139, 9],⟨areaIndex (1,3,7),true,(68581/500000)⟩⟩, .regular ⟨.polynomial 6,[20, 21, 151, 143, 114],⟨areaIndex (1,4,5),true,(4861/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(4861/40000)⟩, ⟨areaIndex (1,3,7),true,(68581/500000)⟩, ⟨areaIndex (1,2,3),true,(120029/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(30867/100000)⟩, ⟨areaIndex (2,4,5),true,(323027/1000000)⟩, ⟨areaIndex (2,3,4),true,(3/10)⟩,
   ⟨areaIndex (1,5,8),true,(75299/250000)⟩, ⟨areaIndex (1,2,4),true,(75237/250000)⟩, ⟨areaIndex (0,3,9),true,(322803/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50237/500000)⟩, ⟨areaIndex (2,3,8),true,(57/500)⟩, ⟨areaIndex (1,4,8),false,(590383/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[157, 22, 152, 135, 19],⟨areaIndex (0,3,5),true,(11711/125000)⟩⟩, .regular ⟨.polynomial 8,[141, 124, 7, 126, 108],⟨areaIndex (4,5,8),true,(1033/10000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 16, 24, 158, 6, 157, 22],⟨areaIndex (0,4,7),true,(119393/1000000)⟩⟩, .regular ⟨.polynomial 16,[128, 126, 1],⟨areaIndex (3,4,5),true,(2893/10000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,3,5),false,(7107/10000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (2,4,5),false,(7/10)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[123, 18, 161, 162, 158, 10, 2],⟨areaIndex (4,5,7),true,(27417/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[124, 19, 162, 163, 20, 10, 130],⟨areaIndex (5,7,8),true,(115333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[124, 140, 5, 164, 16, 142, 132],⟨areaIndex (3,7,9),true,(136849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[123, 130, 157, 6, 171, 16, 154],⟨areaIndex (1,2,7),true,(114971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[123, 136, 151, 11, 170, 9, 162],⟨areaIndex (0,5,7),true,(93071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[84, 3, 148, 150, 13, 146, 21],⟨areaIndex (2,3,7),true,(149307/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(149307/1000000)⟩, ⟨areaIndex (0,5,7),true,(93071/1000000)⟩, ⟨areaIndex (1,2,7),true,(114971/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(136849/1000000)⟩, ⟨areaIndex (5,7,8),true,(115333/1000000)⟩, ⟨areaIndex (4,5,7),true,(27417/200000)⟩,
   ⟨areaIndex (2,4,5),false,(7/10)⟩, ⟨areaIndex (2,3,5),false,(7107/10000)⟩, ⟨areaIndex (3,4,5),true,(2893/10000)⟩,
   ⟨areaIndex (0,4,7),true,(119393/1000000)⟩, ⟨areaIndex (4,5,8),true,(1033/10000)⟩, ⟨areaIndex (0,3,5),true,(11711/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[121, 10, 135, 137, 125, 12],⟨areaIndex (1,4,8),false,(590177/1000000)⟩⟩, .regular ⟨.polynomial 22,[168, 161, 4],⟨areaIndex (0,3,9),true,(322849/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 155, 146],⟨areaIndex (1,2,4),true,(300971/1000000)⟩⟩, .regular ⟨.polynomial 24,[154, 152, 7],⟨areaIndex (1,5,8),true,(301333/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[148, 146, 9],⟨areaIndex (2,4,5),true,(64617/200000)⟩⟩, .regular ⟨.polynomial 28,[161, 154, 120, 158, 4],⟨areaIndex (1,3,7),true,(13721/100000)⟩⟩,
   .regular ⟨.polynomial 31,[175, 14, 170, 153, 12],⟨areaIndex (0,3,5),true,(1464/15625)⟩⟩, .regular ⟨.polynomial 8,[159, 142, 3, 144, 126],⟨areaIndex (4,5,8),true,(4133/40000)⟩⟩,
   .regular ⟨.polynomial 29,[25, 9, 16, 176, 3, 175, 15],⟨areaIndex (0,4,7),true,(119421/1000000)⟩⟩, .regular ⟨.polynomial 16,[146, 144, 1],⟨areaIndex (3,4,5),true,(11573/40000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,3,5),false,(28427/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[140, 11, 178, 179, 175, 6, 1],⟨areaIndex (4,5,7),true,(137093/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(137093/1000000)⟩, ⟨areaIndex (2,3,5),false,(28427/40000)⟩, ⟨areaIndex (3,4,5),true,(11573/40000)⟩,
   ⟨areaIndex (0,4,7),true,(119421/1000000)⟩, ⟨areaIndex (4,5,8),true,(4133/40000)⟩, ⟨areaIndex (0,3,5),true,(1464/15625)⟩,
   ⟨areaIndex (1,3,7),true,(13721/100000)⟩, ⟨areaIndex (2,4,5),true,(64617/200000)⟩, ⟨areaIndex (1,5,8),true,(301333/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(300971/1000000)⟩, ⟨areaIndex (0,3,9),true,(322849/1000000)⟩, ⟨areaIndex (1,4,8),false,(590177/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[140, 156, 3, 180, 10, 158, 148],⟨areaIndex (3,7,9),true,(68427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[139, 146, 173, 4, 187, 10, 170],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[139, 152, 167, 8, 186, 7, 178],⟨areaIndex (0,5,7),true,(5817/62500)⟩⟩, .regular ⟨.polynomial 22,[182, 175, 2],⟨areaIndex (0,3,9),true,(161427/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 169, 160],⟨areaIndex (1,2,4),true,(150487/500000)⟩⟩, .regular ⟨.polynomial 26,[161, 159, 5],⟨areaIndex (2,4,5),true,(323093/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 3, 8, 186, 0, 185, 7],⟨areaIndex (0,4,7),true,(11943/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[147, 163, 0, 187, 3, 165, 155],⟨areaIndex (3,7,9),true,(27371/200000)⟩⟩,
   .regular ⟨.polynomial 22,[187, 180, 0],⟨areaIndex (0,3,9),true,(64571/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(64571/200000)⟩, ⟨areaIndex (3,7,9),true,(27371/200000)⟩, ⟨areaIndex (0,4,7),true,(11943/100000)⟩,
   ⟨areaIndex (2,4,5),true,(323093/1000000)⟩, ⟨areaIndex (1,2,4),true,(150487/500000)⟩, ⟨areaIndex (0,3,9),true,(161427/500000)⟩,
   ⟨areaIndex (0,5,7),true,(5817/62500)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (3,7,9),true,(68427/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(64571/200000)⟩, ⟨areaIndex (0,5,7),true,(5817/62500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(150487/500000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmStage0
