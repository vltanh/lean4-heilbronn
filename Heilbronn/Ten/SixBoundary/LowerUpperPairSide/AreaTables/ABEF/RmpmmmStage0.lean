module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmmmStage0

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,4,8) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,8),false,(160428189581/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(16716544867/20000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(29530330753/200000000000)⟩,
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (29530330753/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 7 2 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 1 3 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (1,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,4,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,1,3) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,1,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,2,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,5,8) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (2,5,8) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (3,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 5 0 2 3 4

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 7 0 1 3 4

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 7 1 3 4 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 3 5 1 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 3 5 2 4 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 3 8 0 2 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 8 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 8 1 2 3 4

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,4,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (1,3,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,1,4,5)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,3,5,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[(0,2,3),(0,2,5)]), ((-110889/40000),[(0,2,3)]), ((110889/40000),[(2,3,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (833/1000)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .six 5 8 1 2 3 4

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (2,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((1),[(0,5,8),(0,5,7)]), ((1023/1000),[(0,5,8)]), ((1023/1000),[(5,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 3) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .six 3 7 0 1 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,3,5,7)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,1,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,3,5)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,2,3,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 22, 16],⟨areaIndex (2,3,8),false,(124393/250000)⟩⟩, .regular ⟨.polynomial 0,[3, 26, 17],⟨areaIndex (2,4,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 1,[34, 17, 33, 18, 2],⟨areaIndex (1,3,8),true,(176737/1000000)⟩⟩, .regular ⟨.polynomial 2,[30, 18, 29, 19, 3],⟨areaIndex (2,3,8),true,(176737/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[58, 22, 46, 36, 10],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩, .regular ⟨.polynomial 4,[55, 23, 47, 32, 11],⟨areaIndex (2,4,5),true,(124557/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[56, 22, 52, 28, 8],⟨areaIndex (0,4,8),true,(105307/1000000)⟩⟩, .regular ⟨.polynomial 6,[43, 24, 39, 30, 9],⟨areaIndex (1,4,7),true,(104061/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[30, 23, 28, 24, 7],⟨areaIndex (4,5,8),true,(52147/500000)⟩⟩, .regular ⟨.polynomial 8,[36, 50, 27, 57, 3, 54, 10],⟨areaIndex (0,4,7),true,(10573/100000)⟩⟩,
   .regular ⟨.polynomial 9,[24, 46, 38, 37, 7, 33, 8],⟨areaIndex (1,3,7),true,(32779/250000)⟩⟩, .regular ⟨.polynomial 10,[14, 8, 27],⟨areaIndex (1,4,8),false,(156151/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(156151/250000)⟩, ⟨areaIndex (1,3,7),true,(32779/250000)⟩, ⟨areaIndex (0,4,7),true,(10573/100000)⟩,
   ⟨areaIndex (4,5,8),true,(52147/500000)⟩, ⟨areaIndex (1,4,7),true,(104061/1000000)⟩, ⟨areaIndex (0,4,8),true,(105307/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(124557/1000000)⟩, ⟨areaIndex (1,4,5),true,(27689/250000)⟩, ⟨areaIndex (2,3,8),true,(176737/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(176737/1000000)⟩, ⟨areaIndex (2,4,8),false,(170893/250000)⟩, ⟨areaIndex (2,3,8),false,(124393/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[4, 40, 24],⟨areaIndex (1,4,8),true,(290061/1000000)⟩⟩, .regular ⟨.polynomial 12,[29, 28, 4],⟨areaIndex (3,4,5),true,(145147/500000)⟩⟩,
   .support 13 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [65, 2] ⟨areaIndex (0,1,4),true,(108653/1000000)⟩, .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [32, 15] ⟨areaIndex (3,5,7),true,(119711/1000000)⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(354853/500000)⟩⟩, .regular ⟨.polynomial 16,[44],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[28, 7, 63, 70, 58, 47, 33],⟨areaIndex (5,7,8),true,(56323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[27, 47, 58, 71, 62, 49, 32],⟨areaIndex (3,7,9),true,(28641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[26, 36, 13, 64, 30, 29],⟨areaIndex (0,1,8),false,(779127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[24, 37, 8, 18, 56, 4, 3],⟨areaIndex (2,5,8),false,(68307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[10, 34, 50, 14, 54, 19],⟨areaIndex (1,3,7),true,(132777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[11, 35, 51, 15, 60, 50, 19],⟨areaIndex (2,3,7),true,(49109/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(49109/250000)⟩, ⟨areaIndex (1,3,7),true,(132777/1000000)⟩, ⟨areaIndex (2,5,8),false,(68307/125000)⟩,
   ⟨areaIndex (0,1,8),false,(779127/1000000)⟩, ⟨areaIndex (3,7,9),true,(28641/250000)⟩, ⟨areaIndex (5,7,8),true,(56323/500000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(354853/500000)⟩, ⟨areaIndex (3,5,7),true,(119711/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(108653/1000000)⟩, ⟨areaIndex (3,4,5),true,(145147/500000)⟩, ⟨areaIndex (1,4,8),true,(290061/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[26, 41, 47, 0, 59, 55, 19],⟨areaIndex (1,5,7),true,(131549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[27, 41, 47, 21, 72, 30, 29],⟨areaIndex (0,8,9),false,(186567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[28, 42, 48, 22, 63, 29],⟨areaIndex (1,3,8),false,(501799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[29, 43, 49, 23, 21, 13],⟨areaIndex (4,5,8),true,(106461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 9, 47, 49, 83, 81, 79],⟨areaIndex (0,1,7),true,(62327/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[29, 1, 44, 45, 74, 19, 70],⟨areaIndex (0,7,8),true,(95027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[30, 2, 45, 46, 33, 25],⟨areaIndex (1,4,8),false,(147973/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[31, 3, 46, 47, 33, 25],⟨areaIndex (2,4,8),false,(572813/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 77, 9],⟨areaIndex (0,1,3),true,(350431/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 3, 61],⟨areaIndex (0,1,8),true,(312681/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[82, 79, 10],⟨areaIndex (0,2,3),true,(95609/250000)⟩⟩, .regular ⟨.polynomial 20,[80, 73, 15],⟨areaIndex (0,3,9),true,(75141/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(75141/250000)⟩, ⟨areaIndex (0,2,3),true,(95609/250000)⟩, ⟨areaIndex (0,1,8),true,(312681/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(350431/1000000)⟩, ⟨areaIndex (2,4,8),false,(572813/1000000)⟩, ⟨areaIndex (1,4,8),false,(147973/250000)⟩,
   ⟨areaIndex (0,7,8),true,(95027/1000000)⟩, ⟨areaIndex (0,1,7),true,(62327/500000)⟩, ⟨areaIndex (4,5,8),true,(106461/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(501799/1000000)⟩, ⟨areaIndex (0,8,9),false,(186567/250000)⟩, ⟨areaIndex (1,5,7),true,(131549/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[11, 64, 17],⟨areaIndex (1,5,8),true,(67439/200000)⟩⟩, .regular ⟨.polynomial 22,[58, 56, 18],⟨areaIndex (2,5,8),true,(149323/500000)⟩⟩,
   .regular ⟨.polynomial 23,[54, 53, 10],⟨areaIndex (3,4,5),true,(292461/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 33, 88, 66, 22],⟨areaIndex (0,2,4),true,(158061/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[77, 34, 75, 67, 23],⟨areaIndex (1,2,4),true,(107263/1000000)⟩⟩, .regular ⟨.polynomial 26,[44, 24, 78, 2, 68],⟨areaIndex (1,3,5),false,(87539/100000)⟩⟩,
   .regular ⟨.polynomial 3,[27, 3, 84, 74, 48],⟨areaIndex (1,4,5),true,(113463/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 4, 85, 70, 25],⟨areaIndex (0,3,4),true,(361989/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 5, 86, 71, 50],⟨areaIndex (2,4,5),true,(32621/250000)⟩⟩, .regular ⟨.polynomial 4,[51, 27, 87, 72, 6],⟨areaIndex (0,2,4),false,(667513/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 28, 6, 7, 73],⟨areaIndex (0,4,5),false,(30769/100000)⟩⟩, .regular ⟨.polynomial 27,[2, 63, 69, 8, 49],⟨areaIndex (4,5,8),true,(10779/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(10779/100000)⟩, ⟨areaIndex (0,4,5),false,(30769/100000)⟩, ⟨areaIndex (0,2,4),false,(667513/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(32621/250000)⟩, ⟨areaIndex (0,3,4),true,(361989/1000000)⟩, ⟨areaIndex (1,4,5),true,(113463/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(87539/100000)⟩, ⟨areaIndex (1,2,4),true,(107263/1000000)⟩, ⟨areaIndex (0,2,4),true,(158061/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(292461/1000000)⟩, ⟨areaIndex (2,5,8),true,(149323/500000)⟩, ⟨areaIndex (1,5,8),true,(67439/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[97, 9, 90, 74, 30],⟨areaIndex (0,3,5),true,(215299/1000000)⟩⟩, .regular ⟨.polynomial 29,[98, 1, 91, 11, 31],⟨areaIndex (0,5,8),true,(30881/250000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 65, 13, 66, 23],⟨areaIndex (4,5,8),true,(116251/1000000)⟩⟩, .regular ⟨.polynomial 8,[78, 92, 12, 99, 6, 96, 34],⟨areaIndex (0,4,7),true,(36591/250000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 9, 79, 105, 8, 87, 10],⟨areaIndex (0,2,4),true,(32351/200000)⟩⟩, .regular ⟨.polynomial 9,[67, 12, 81, 80, 50, 76, 21],⟨areaIndex (1,3,7),true,(2481/15625)⟩⟩,
   .regular ⟨.polynomial 32,[21, 77, 10, 88, 39, 30, 57],⟨areaIndex (0,2,7),true,(97947/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 89, 12, 31, 86, 78, 58],⟨areaIndex (2,5,7),true,(49293/500000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 40, 79, 87, 90, 17, 39],⟨areaIndex (1,4,7),true,(55461/500000)⟩⟩, .regular ⟨.polynomial 35,[80, 72, 76, 18, 79, 41, 40],⟨areaIndex (4,7,8),true,(97571/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 73, 100, 54, 107, 74, 40],⟨areaIndex (0,3,8),true,(131139/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 8, 10, 81, 108, 75, 42],⟨areaIndex (0,4,8),true,(39867/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(39867/250000)⟩, ⟨areaIndex (0,3,8),true,(131139/1000000)⟩, ⟨areaIndex (4,7,8),true,(97571/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(55461/500000)⟩, ⟨areaIndex (2,5,7),true,(49293/500000)⟩, ⟨areaIndex (0,2,7),true,(97947/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(2481/15625)⟩, ⟨areaIndex (0,2,4),true,(32351/200000)⟩, ⟨areaIndex (0,4,7),true,(36591/250000)⟩,
   ⟨areaIndex (4,5,8),true,(116251/1000000)⟩, ⟨areaIndex (0,5,8),true,(30881/250000)⟩, ⟨areaIndex (0,3,5),true,(215299/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[97, 2, 87, 88, 19, 74, 63],⟨areaIndex (2,7,8),true,(93467/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 89, 3],⟨areaIndex (1,4,8),true,(301493/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[85, 1, 4],⟨areaIndex (2,4,8),true,(142019/500000)⟩⟩, .regular ⟨.polynomial 12,[79, 78, 12],⟨areaIndex (3,4,5),true,(302251/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[80, 78, 6],⟨areaIndex (3,4,7),true,(283571/1000000)⟩⟩, .support 13 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 34] ⟨areaIndex (0,1,4),true,(16471/125000)⟩,
   .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 66] ⟨areaIndex (3,5,7),true,(121673/1000000)⟩, .regular ⟨.polynomial 41,[20],⟨areaIndex (0,1,5),false,(30769/100000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,3,5),false,(697749/1000000)⟩⟩, .regular ⟨.polynomial 16,[24],⟨areaIndex (2,3,4),false,(217379/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[80, 16, 115, 41, 20, 33, 85],⟨areaIndex (5,7,8),true,(124297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[50, 99, 41, 42, 35, 101, 84],⟨areaIndex (3,7,9),true,(4711/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(4711/40000)⟩, ⟨areaIndex (5,7,8),true,(124297/1000000)⟩, ⟨areaIndex (2,3,4),false,(217379/250000)⟩,
   ⟨areaIndex (2,3,5),false,(697749/1000000)⟩, ⟨areaIndex (0,1,5),false,(30769/100000)⟩, ⟨areaIndex (3,5,7),true,(121673/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(16471/125000)⟩, ⟨areaIndex (3,4,7),true,(283571/1000000)⟩, ⟨areaIndex (3,4,5),true,(302251/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(142019/500000)⟩, ⟨areaIndex (1,4,8),true,(301493/1000000)⟩, ⟨areaIndex (2,7,8),true,(93467/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[78, 88, 12, 13, 127, 109, 31],⟨areaIndex (1,2,8),true,(95203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[47, 84, 111, 43, 128, 0, 106],⟨areaIndex (1,2,7),true,(46637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[77, 9, 17, 20, 127, 25, 116],⟨areaIndex (0,5,7),true,(13521/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[78, 91, 13, 72, 130, 82, 29],⟨areaIndex (0,2,8),false,(46897/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[79, 92, 14, 73, 129, 27, 118],⟨areaIndex (0,5,8),true,(33557/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[46, 19, 105, 20, 114, 104, 73],⟨areaIndex (2,3,7),true,(203123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[8, 94, 15, 74, 125, 83, 82],⟨areaIndex (0,8,9),false,(745721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 95, 16, 75, 116, 82],⟨areaIndex (1,3,8),false,(31037/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[48, 22, 19, 103, 135, 14, 46],⟨areaIndex (0,1,7),true,(8437/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[49, 23, 20, 104, 116, 38, 44],⟨areaIndex (1,5,7),true,(27197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[82, 31, 97, 98, 127, 30, 7],⟨areaIndex (0,7,8),true,(12989/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[83, 32, 98, 99, 86, 40],⟨areaIndex (1,4,8),false,(591461/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(591461/1000000)⟩, ⟨areaIndex (0,7,8),true,(12989/125000)⟩, ⟨areaIndex (1,5,7),true,(27197/200000)⟩,
   ⟨areaIndex (0,1,7),true,(8437/62500)⟩, ⟨areaIndex (1,3,8),false,(31037/62500)⟩, ⟨areaIndex (0,8,9),false,(745721/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(203123/1000000)⟩, ⟨areaIndex (0,5,8),true,(33557/250000)⟩, ⟨areaIndex (0,2,8),false,(46897/62500)⟩,
   ⟨areaIndex (0,5,7),true,(13521/125000)⟩, ⟨areaIndex (1,2,7),true,(46637/500000)⟩, ⟨areaIndex (1,2,8),true,(95203/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[84, 33, 99, 100, 14, 39],⟨areaIndex (2,4,8),false,(71479/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[85, 34, 100, 101, 16, 67],⟨areaIndex (2,5,8),false,(131067/250000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 131, 32],⟨areaIndex (0,1,3),true,(48347/125000)⟩⟩, .regular ⟨.polynomial 18,[6, 4, 115],⟨areaIndex (0,1,8),true,(5186/15625)⟩⟩,
   .regular ⟨.polynomial 19,[33, 133, 10],⟨areaIndex (0,2,3),true,(39407/100000)⟩⟩, .regular ⟨.polynomial 20,[134, 127, 17],⟨areaIndex (0,3,9),true,(12151/40000)⟩⟩,
   .regular ⟨.polynomial 42,[36, 8, 23],⟨areaIndex (1,3,5),true,(208221/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 119, 20],⟨areaIndex (1,5,8),true,(176641/500000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 36, 25],⟨areaIndex (2,3,5),true,(211691/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 48, 142, 120, 24],⟨areaIndex (0,2,4),true,(83097/500000)⟩⟩,
   .regular ⟨.polynomial 25,[131, 49, 129, 121, 25],⟨areaIndex (1,2,4),true,(109891/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 31, 46, 122, 26],⟨areaIndex (0,3,4),true,(76969/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(76969/200000)⟩, ⟨areaIndex (1,2,4),true,(109891/1000000)⟩, ⟨areaIndex (0,2,4),true,(83097/500000)⟩,
   ⟨areaIndex (2,3,5),true,(211691/500000)⟩, ⟨areaIndex (1,5,8),true,(176641/500000)⟩, ⟨areaIndex (1,3,5),true,(208221/500000)⟩,
   ⟨areaIndex (0,3,9),true,(12151/40000)⟩, ⟨areaIndex (0,2,3),true,(39407/100000)⟩, ⟨areaIndex (0,1,8),true,(5186/15625)⟩,
   ⟨areaIndex (0,1,3),true,(48347/125000)⟩, ⟨areaIndex (2,5,8),false,(131067/250000)⟩, ⟨areaIndex (2,4,8),false,(71479/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 44,[102, 27, 7, 32, 123],⟨areaIndex (0,3,5),false,(681861/1000000)⟩⟩, .regular ⟨.polynomial 26,[100, 28, 134, 33, 124],⟨areaIndex (1,3,5),false,(858669/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[130, 113, 7, 114, 98],⟨areaIndex (1,3,8),true,(11051/62500)⟩⟩, .regular ⟨.polynomial 2,[126, 114, 6, 115, 99],⟨areaIndex (2,3,8),true,(177921/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[34, 36, 142, 132, 106],⟨areaIndex (1,4,5),true,(61473/500000)⟩⟩, .regular ⟨.polynomial 4,[7, 37, 143, 128, 107],⟨areaIndex (2,4,5),true,(135203/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[108, 84, 8, 38, 129],⟨areaIndex (0,4,5),false,(301919/1000000)⟩⟩, .regular ⟨.polynomial 45,[106, 85, 8, 39, 130],⟨areaIndex (1,4,5),false,(86619/250000)⟩⟩,
   .regular ⟨.polynomial 28,[153, 40, 146, 11, 86],⟨areaIndex (0,3,5),true,(44107/200000)⟩⟩, .regular ⟨.polynomial 28,[8, 87, 147, 12, 41],⟨areaIndex (0,2,5),false,(35003/62500)⟩⟩,
   .regular ⟨.polynomial 30,[44, 121, 14, 122, 26],⟨areaIndex (4,5,8),true,(122623/1000000)⟩⟩, .regular ⟨.polynomial 8,[134, 32, 43, 52, 5, 152, 38],⟨areaIndex (0,4,7),true,(42009/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(42009/250000)⟩, ⟨areaIndex (4,5,8),true,(122623/1000000)⟩, ⟨areaIndex (0,2,5),false,(35003/62500)⟩,
   ⟨areaIndex (0,3,5),true,(44107/200000)⟩, ⟨areaIndex (1,4,5),false,(86619/250000)⟩, ⟨areaIndex (0,4,5),false,(301919/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(135203/1000000)⟩, ⟨areaIndex (1,4,5),true,(61473/500000)⟩, ⟨areaIndex (2,3,8),true,(177921/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(11051/62500)⟩, ⟨areaIndex (1,3,5),false,(858669/1000000)⟩, ⟨areaIndex (0,3,5),false,(681861/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[19, 7, 135, 161, 12, 143, 10],⟨areaIndex (0,2,4),true,(17327/100000)⟩⟩, .regular ⟨.polynomial 9,[123, 14, 137, 136, 10, 132, 24],⟨areaIndex (1,3,7),true,(159497/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 133, 14, 36, 44, 32, 113],⟨areaIndex (0,2,7),true,(110283/1000000)⟩⟩, .regular ⟨.polynomial 33,[47, 37, 10, 33, 20, 134, 114],⟨areaIndex (2,5,7),true,(411/4000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 45, 135, 21, 38, 48, 43],⟨areaIndex (1,4,7),true,(1798/15625)⟩⟩, .regular ⟨.polynomial 35,[136, 128, 52, 49, 50, 46, 44],⟨areaIndex (4,7,8),true,(102413/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 129, 156, 14, 163, 130, 96],⟨areaIndex (0,3,8),true,(134999/1000000)⟩⟩, .regular ⟨.polynomial 37,[26, 8, 10, 52, 164, 131, 46],⟨areaIndex (0,4,8),true,(5357/31250)⟩⟩,
   .regular ⟨.polynomial 38,[153, 2, 143, 144, 21, 130, 119],⟨areaIndex (2,7,8),true,(94243/1000000)⟩⟩, .regular ⟨.polynomial 46,[49, 159, 13],⟨areaIndex (0,1,4),false,(280583/500000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 146, 4],⟨areaIndex (1,4,8),true,(62097/200000)⟩⟩, .regular ⟨.polynomial 47,[41, 7, 52],⟨areaIndex (2,3,5),true,(213773/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(213773/500000)⟩, ⟨areaIndex (1,4,8),true,(62097/200000)⟩, ⟨areaIndex (0,1,4),false,(280583/500000)⟩,
   ⟨areaIndex (2,7,8),true,(94243/1000000)⟩, ⟨areaIndex (0,4,8),true,(5357/31250)⟩, ⟨areaIndex (0,3,8),true,(134999/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(102413/1000000)⟩, ⟨areaIndex (1,4,7),true,(1798/15625)⟩, ⟨areaIndex (2,5,7),true,(411/4000)⟩,
   ⟨areaIndex (0,2,7),true,(110283/1000000)⟩, ⟨areaIndex (1,3,7),true,(159497/1000000)⟩, ⟨areaIndex (0,2,4),true,(17327/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[143, 3, 6],⟨areaIndex (2,4,8),true,(36207/125000)⟩⟩, .regular ⟨.polynomial 12,[137, 136, 14],⟨areaIndex (3,4,5),true,(308623/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[138, 136, 8],⟨areaIndex (3,4,7),true,(288413/1000000)⟩⟩, .support 13 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 39] ⟨areaIndex (0,1,4),true,(140009/1000000)⟩,
   .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 124] ⟨areaIndex (3,5,7),true,(99/800)⟩, .regular ⟨.polynomial 41,[22],⟨areaIndex (0,1,5),false,(301919/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,3,5),false,(691377/1000000)⟩⟩, .regular ⟨.polynomial 15,[7],⟨areaIndex (3,4,5),false,(286227/500000)⟩⟩,
   .regular ⟨.polynomial 16,[26],⟨areaIndex (2,3,4),false,(864797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[139, 19, 174, 48, 52, 37, 144],⟨areaIndex (5,7,8),true,(3199/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[54, 13, 47, 19, 40, 154, 143],⟨areaIndex (3,7,9),true,(7467/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[137, 147, 15, 16, 186, 168, 36],⟨areaIndex (1,2,8),true,(47843/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(47843/500000)⟩, ⟨areaIndex (3,7,9),true,(7467/62500)⟩, ⟨areaIndex (5,7,8),true,(3199/25000)⟩,
   ⟨areaIndex (2,3,4),false,(864797/1000000)⟩, ⟨areaIndex (3,4,5),false,(286227/500000)⟩, ⟨areaIndex (2,3,5),false,(691377/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(301919/1000000)⟩, ⟨areaIndex (3,5,7),true,(99/800)⟩, ⟨areaIndex (0,1,4),true,(140009/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(288413/1000000)⟩, ⟨areaIndex (3,4,5),true,(308623/1000000)⟩, ⟨areaIndex (2,4,8),true,(36207/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[53, 143, 170, 49, 187, 0, 165],⟨areaIndex (1,2,7),true,(46667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[136, 10, 20, 23, 186, 28, 175],⟨areaIndex (0,5,7),true,(109409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[137, 150, 15, 35, 144, 16],⟨areaIndex (0,1,8),false,(72579/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[138, 151, 16, 36, 188, 30, 177],⟨areaIndex (0,5,8),true,(5491/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[52, 22, 164, 23, 173, 163, 36],⟨areaIndex (2,3,7),true,(204021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[8, 153, 16, 37, 184, 142, 141],⟨areaIndex (0,8,9),false,(744383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[9, 154, 17, 38, 175, 141],⟨areaIndex (1,3,8),false,(122153/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[54, 25, 22, 162, 174, 38, 47],⟨areaIndex (1,5,7),true,(70133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[54, 10, 23, 28, 195, 193, 52],⟨areaIndex (0,1,7),true,(69911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,4, false⟩,[13, 34, 156, 157, 147, 183],⟨areaIndex (0,4,8),false,(55797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[14, 35, 157, 158, 187, 34, 8],⟨areaIndex (0,7,8),true,(6741/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[15, 36, 158, 159, 146, 42],⟨areaIndex (1,4,8),false,(583781/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(583781/1000000)⟩, ⟨areaIndex (0,7,8),true,(6741/62500)⟩, ⟨areaIndex (0,4,8),false,(55797/100000)⟩,
   ⟨areaIndex (0,1,7),true,(69911/500000)⟩, ⟨areaIndex (1,5,7),true,(70133/500000)⟩, ⟨areaIndex (1,3,8),false,(122153/250000)⟩,
   ⟨areaIndex (0,8,9),false,(744383/1000000)⟩, ⟨areaIndex (2,3,7),true,(204021/1000000)⟩, ⟨areaIndex (0,5,8),true,(5491/40000)⟩,
   ⟨areaIndex (0,1,8),false,(72579/100000)⟩, ⟨areaIndex (0,5,7),true,(109409/1000000)⟩, ⟨areaIndex (1,2,7),true,(46667/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[16, 37, 159, 160, 15, 42],⟨areaIndex (2,4,8),false,(112369/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[17, 38, 160, 161, 18, 127],⟨areaIndex (2,5,8),false,(10329/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[18, 39, 161, 162, 18],⟨areaIndex (4,5,8),false,(193227/500000)⟩⟩, .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [20, 41] ⟨areaIndex (0,2,3),false,(866411/1000000)⟩,
   .regular ⟨.polynomial 49,[31, 162],⟨areaIndex (2,3,4),true,(694093/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 194, 39],⟨areaIndex (0,1,3),true,(392319/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 7, 178],⟨areaIndex (0,1,8),true,(170339/500000)⟩⟩, .regular ⟨.polynomial 19,[40, 196, 14],⟨areaIndex (0,2,3),true,(50913/125000)⟩⟩,
   .regular ⟨.polynomial 20,[197, 190, 21],⟨areaIndex (0,3,9),true,(4773/15625)⟩⟩, .regular ⟨.polynomial 42,[43, 13, 28],⟨areaIndex (1,3,5),true,(423513/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 182, 24],⟨areaIndex (1,5,8),true,(180613/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 43, 30],⟨areaIndex (2,3,5),true,(430521/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(430521/1000000)⟩, ⟨areaIndex (1,5,8),true,(180613/500000)⟩, ⟨areaIndex (1,3,5),true,(423513/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(4773/15625)⟩, ⟨areaIndex (0,2,3),true,(50913/125000)⟩, ⟨areaIndex (0,1,8),true,(170339/500000)⟩,
   ⟨areaIndex (0,1,3),true,(392319/1000000)⟩, ⟨areaIndex (2,3,4),true,(694093/1000000)⟩, ⟨areaIndex (0,2,3),false,(866411/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(193227/500000)⟩, ⟨areaIndex (2,5,8),false,(10329/20000)⟩, ⟨areaIndex (2,4,8),false,(112369/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[193, 54, 191, 7, 29],⟨areaIndex (1,2,4),true,(1743/15625)⟩⟩, .regular ⟨.polynomial 44,[5, 35, 52, 8, 30],⟨areaIndex (0,3,4),true,(403217/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[164, 31, 6, 36, 9],⟨areaIndex (0,3,5),false,(332237/500000)⟩⟩, .regular ⟨.polynomial 26,[162, 32, 196, 37, 10],⟨areaIndex (1,3,5),false,(84949/100000)⟩⟩,
   .regular ⟨.polynomial 1,[192, 175, 6, 176, 32],⟨areaIndex (1,3,8),true,(181549/1000000)⟩⟩, .regular ⟨.polynomial 2,[12, 176, 5, 177, 33],⟨areaIndex (2,3,8),true,(182703/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[38, 40, 204, 194, 168],⟨areaIndex (1,4,5),true,(126931/1000000)⟩⟩, .regular ⟨.polynomial 4,[54, 41, 205, 14, 169],⟨areaIndex (2,4,5),true,(139033/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[170, 146, 206, 15, 42],⟨areaIndex (0,2,4),false,(632529/1000000)⟩⟩, .regular ⟨.polynomial 45,[168, 147, 8, 43, 16],⟨areaIndex (1,4,5),false,(172341/500000)⟩⟩,
   .regular ⟨.polynomial 28,[215, 44, 208, 10, 148],⟨areaIndex (0,3,5),true,(224641/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 149, 209, 11, 45],⟨areaIndex (0,2,5),false,(105819/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),false,(105819/200000)⟩, ⟨areaIndex (0,3,5),true,(224641/1000000)⟩, ⟨areaIndex (1,4,5),false,(172341/500000)⟩,
   ⟨areaIndex (0,2,4),false,(632529/1000000)⟩, ⟨areaIndex (2,4,5),true,(139033/1000000)⟩, ⟨areaIndex (1,4,5),true,(126931/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(182703/1000000)⟩, ⟨areaIndex (1,3,8),true,(181549/1000000)⟩, ⟨areaIndex (1,3,5),false,(84949/100000)⟩,
   ⟨areaIndex (0,3,5),false,(332237/500000)⟩, ⟨areaIndex (0,3,4),true,(403217/1000000)⟩, ⟨areaIndex (1,2,4),true,(1743/15625)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[49, 183, 13, 184, 29],⟨areaIndex (4,5,8),true,(2557/20000)⟩⟩, .regular ⟨.polynomial 8,[20, 35, 47, 58, 5, 214, 42],⟨areaIndex (0,4,7),true,(177769/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 7, 21, 223, 12, 205, 10],⟨areaIndex (0,2,4),true,(18099/100000)⟩⟩, .regular ⟨.polynomial 9,[185, 14, 199, 22, 10, 194, 26],⟨areaIndex (1,3,7),true,(81703/500000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 195, 14, 39, 48, 35, 175],⟨areaIndex (0,2,7),true,(22963/200000)⟩⟩, .regular ⟨.polynomial 33,[51, 40, 10, 36, 19, 196, 176],⟨areaIndex (2,5,7),true,(26301/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 49, 197, 20, 41, 52, 47],⟨areaIndex (1,4,7),true,(59299/500000)⟩⟩, .regular ⟨.polynomial 35,[198, 190, 58, 53, 54, 50, 48],⟨areaIndex (4,7,8),true,(13303/125000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 191, 218, 14, 225, 192, 158],⟨areaIndex (0,3,8),true,(69399/500000)⟩⟩, .regular ⟨.polynomial 37,[25, 8, 10, 56, 226, 193, 50],⟨areaIndex (0,4,8),true,(181943/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[181, 32, 215, 9, 21, 193, 29],⟨areaIndex (1,5,8),false,(633371/1000000)⟩⟩, .regular ⟨.polynomial 38,[216, 3, 30, 207, 22, 193, 182],⟨areaIndex (2,7,8),true,(94843/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(94843/1000000)⟩, ⟨areaIndex (1,5,8),false,(633371/1000000)⟩, ⟨areaIndex (0,4,8),true,(181943/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(69399/500000)⟩, ⟨areaIndex (4,7,8),true,(13303/125000)⟩, ⟨areaIndex (1,4,7),true,(59299/500000)⟩,
   ⟨areaIndex (2,5,7),true,(26301/250000)⟩, ⟨areaIndex (0,2,7),true,(22963/200000)⟩, ⟨areaIndex (1,3,7),true,(81703/500000)⟩,
   ⟨areaIndex (0,2,4),true,(18099/100000)⟩, ⟨areaIndex (0,4,7),true,(177769/1000000)⟩, ⟨areaIndex (4,5,8),true,(2557/20000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[54, 222, 14],⟨areaIndex (0,1,4),false,(553601/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 209, 5],⟨areaIndex (1,4,8),true,(159011/500000)⟩⟩,
   .regular ⟨.polynomial 47,[45, 8, 57],⟨areaIndex (2,3,5),true,(17319/40000)⟩⟩, .regular ⟨.polynomial 39,[206, 3, 7],⟨areaIndex (2,4,8),true,(294267/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[200, 199, 15],⟨areaIndex (3,4,5),true,(6277/20000)⟩⟩, .regular ⟨.polynomial 40,[201, 199, 9],⟨areaIndex (3,4,7),true,(36553/125000)⟩⟩,
   .support 13 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 42] ⟨areaIndex (0,1,4),true,(36567/250000)⟩, .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 59] ⟨areaIndex (3,5,7),true,(32197/250000)⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,5),false,(13723/20000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (3,4,5),false,(22681/40000)⟩⟩,
   .regular ⟨.polynomial 16,[41],⟨areaIndex (2,4,5),false,(305907/1000000)⟩⟩, .regular ⟨.polynomial 16,[27],⟨areaIndex (2,3,4),false,(860967/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(860967/1000000)⟩, ⟨areaIndex (2,4,5),false,(305907/1000000)⟩, ⟨areaIndex (3,4,5),false,(22681/40000)⟩,
   ⟨areaIndex (2,3,5),false,(13723/20000)⟩, ⟨areaIndex (3,5,7),true,(32197/250000)⟩, ⟨areaIndex (0,1,4),true,(36567/250000)⟩,
   ⟨areaIndex (3,4,7),true,(36553/125000)⟩, ⟨areaIndex (3,4,5),true,(6277/20000)⟩, ⟨areaIndex (2,4,8),true,(294267/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(17319/40000)⟩, ⟨areaIndex (1,4,8),true,(159011/500000)⟩, ⟨areaIndex (0,1,4),false,(553601/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[202, 20, 237, 51, 56, 37, 207],⟨areaIndex (5,7,8),true,(32387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[58, 221, 50, 52, 40, 223, 206],⟨areaIndex (3,7,9),true,(4809/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[200, 210, 16, 17, 249, 231, 37],⟨areaIndex (1,2,8),true,(96033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[57, 206, 233, 52, 250, 0, 228],⟨areaIndex (1,2,7),true,(46689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[199, 10, 21, 24, 249, 29, 238],⟨areaIndex (0,5,7),true,(13807/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[200, 213, 15, 36, 252, 49, 32],⟨areaIndex (0,2,8),false,(11237/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[201, 214, 16, 37, 251, 31, 240],⟨areaIndex (0,5,8),true,(13981/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[55, 23, 227, 24, 236, 50, 37],⟨areaIndex (2,3,7),true,(206981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[21, 7, 228, 60, 19, 242, 58],⟨areaIndex (0,4,7),false,(461493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[9, 15, 224, 1, 9],⟨areaIndex (3,4,7),false,(280493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 16, 225, 2, 13, 17],⟨areaIndex (3,5,7),false,(371629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[11, 219, 19, 41, 250, 208, 207],⟨areaIndex (0,8,9),false,(743281/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(743281/1000000)⟩, ⟨areaIndex (3,5,7),false,(371629/1000000)⟩, ⟨areaIndex (3,4,7),false,(280493/500000)⟩,
   ⟨areaIndex (0,4,7),false,(461493/1000000)⟩, ⟨areaIndex (2,3,7),true,(206981/1000000)⟩, ⟨areaIndex (0,5,8),true,(13981/100000)⟩,
   ⟨areaIndex (0,2,8),false,(11237/15625)⟩, ⟨areaIndex (0,5,7),true,(13807/125000)⟩, ⟨areaIndex (1,2,7),true,(46689/500000)⟩,
   ⟨areaIndex (1,2,8),true,(96033/1000000)⟩, ⟨areaIndex (3,7,9),true,(4809/40000)⟩, ⟨areaIndex (5,7,8),true,(32387/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 220, 20, 42, 241, 207],⟨areaIndex (1,3,8),false,(482017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[60, 29, 25, 228, 240, 42, 50],⟨areaIndex (1,5,7),true,(71563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[60, 13, 26, 32, 261, 259, 55],⟨areaIndex (0,1,7),true,(143453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[61, 14, 27, 33, 16, 60],⟨areaIndex (4,5,7),false,(3691/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[18, 39, 223, 224, 253, 38, 11],⟨areaIndex (0,7,8),true,(54883/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[19, 40, 224, 225, 212, 46],⟨areaIndex (1,4,8),false,(290077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[20, 41, 225, 226, 18, 46],⟨areaIndex (2,4,8),false,(555743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[21, 42, 226, 227, 22, 20],⟨areaIndex (2,5,8),false,(511247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[22, 43, 227, 228, 22],⟨areaIndex (4,5,8),false,(15241/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,5,7, true⟩,[11, 37, 227, 229, 10, 5],⟨areaIndex (5,7,8),false,(74341/250000)⟩⟩,
   .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [25, 46] ⟨areaIndex (0,2,3),false,(169599/200000)⟩, .regular ⟨.polynomial 49,[35, 229],⟨areaIndex (2,3,4),true,(694693/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(694693/1000000)⟩, ⟨areaIndex (0,2,3),false,(169599/200000)⟩, ⟨areaIndex (5,7,8),false,(74341/250000)⟩,
   ⟨areaIndex (4,5,8),false,(15241/40000)⟩, ⟨areaIndex (2,5,8),false,(511247/1000000)⟩, ⟨areaIndex (2,4,8),false,(555743/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(290077/500000)⟩, ⟨areaIndex (0,7,8),true,(54883/500000)⟩, ⟨areaIndex (4,5,7),false,(3691/12500)⟩,
   ⟨areaIndex (0,1,7),true,(143453/1000000)⟩, ⟨areaIndex (1,5,7),true,(71563/500000)⟩, ⟨areaIndex (1,3,8),false,(482017/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[9, 261, 44],⟨areaIndex (0,1,3),true,(399859/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 8, 245],⟨areaIndex (0,1,8),true,(346219/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[45, 263, 18],⟨areaIndex (0,2,3),true,(103699/250000)⟩⟩, .regular ⟨.polynomial 20,[264, 257, 25],⟨areaIndex (0,3,9),true,(12249/40000)⟩⟩,
   .regular ⟨.polynomial 42,[48, 14, 32],⟨areaIndex (1,3,5),true,(10883/25000)⟩⟩, .regular ⟨.polynomial 21,[15, 249, 28],⟨areaIndex (1,5,8),true,(182837/500000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 48, 34],⟨areaIndex (2,3,5),true,(440973/1000000)⟩⟩, .regular ⟨.polynomial 25,[260, 59, 258, 7, 34],⟨areaIndex (1,2,4),true,(56501/500000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 39, 57, 8, 35],⟨areaIndex (0,3,4),true,(26073/62500)⟩⟩, .regular ⟨.polynomial 44,[231, 36, 6, 40, 9],⟨areaIndex (0,3,5),false,(81383/125000)⟩⟩,
   .regular ⟨.polynomial 26,[229, 37, 263, 41, 10],⟨areaIndex (1,3,5),false,(52583/62500)⟩⟩, .regular ⟨.polynomial 1,[259, 242, 6, 243, 37],⟨areaIndex (1,3,8),true,(23153/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(23153/125000)⟩, ⟨areaIndex (1,3,5),false,(52583/62500)⟩, ⟨areaIndex (0,3,5),false,(81383/125000)⟩,
   ⟨areaIndex (0,3,4),true,(26073/62500)⟩, ⟨areaIndex (1,2,4),true,(56501/500000)⟩, ⟨areaIndex (2,3,5),true,(440973/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(182837/500000)⟩, ⟨areaIndex (1,3,5),true,(10883/25000)⟩, ⟨areaIndex (0,3,9),true,(12249/40000)⟩,
   ⟨areaIndex (0,2,3),true,(103699/250000)⟩, ⟨areaIndex (0,1,8),true,(346219/1000000)⟩, ⟨areaIndex (0,1,3),true,(399859/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 2,[12, 243, 5, 244, 38],⟨areaIndex (2,3,8),true,(37253/200000)⟩⟩, .regular ⟨.polynomial 3,[42, 44, 271, 261, 235],⟨areaIndex (1,4,5),true,(130107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 45, 272, 14, 236],⟨areaIndex (2,4,5),true,(7151/50000)⟩⟩, .regular ⟨.polynomial 4,[237, 40, 273, 15, 46],⟨areaIndex (0,2,4),false,(124313/200000)⟩⟩,
   .regular ⟨.polynomial 4,[238, 41, 61, 47, 16],⟨areaIndex (0,4,5),false,(73011/250000)⟩⟩, .regular ⟨.polynomial 28,[282, 48, 275, 10, 42],⟨areaIndex (0,3,5),true,(57369/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 43, 276, 11, 49],⟨areaIndex (0,2,5),false,(251959/500000)⟩⟩, .regular ⟨.polynomial 30,[53, 250, 13, 251, 30],⟨areaIndex (4,5,8),true,(131911/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 35, 51, 63, 5, 281, 20],⟨areaIndex (0,5,7),false,(384801/1000000)⟩⟩, .regular ⟨.polynomial 8,[21, 40, 52, 64, 6, 282, 48],⟨areaIndex (0,4,7),true,(183733/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 8, 22, 291, 13, 273, 11],⟨areaIndex (0,2,4),true,(3741/20000)⟩⟩, .regular ⟨.polynomial 9,[253, 15, 267, 23, 11, 262, 28],⟨areaIndex (1,3,7),true,(83079/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(83079/500000)⟩, ⟨areaIndex (0,2,4),true,(3741/20000)⟩, ⟨areaIndex (0,4,7),true,(183733/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(384801/1000000)⟩, ⟨areaIndex (4,5,8),true,(131911/1000000)⟩, ⟨areaIndex (0,2,5),false,(251959/500000)⟩,
   ⟨areaIndex (0,3,5),true,(57369/250000)⟩, ⟨areaIndex (0,4,5),false,(73011/250000)⟩, ⟨areaIndex (0,2,4),false,(124313/200000)⟩,
   ⟨areaIndex (2,4,5),true,(7151/50000)⟩, ⟨areaIndex (1,4,5),true,(130107/1000000)⟩, ⟨areaIndex (2,3,8),true,(37253/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[23, 263, 15, 44, 53, 40, 243],⟨areaIndex (0,2,7),true,(29747/250000)⟩⟩, .regular ⟨.polynomial 33,[56, 45, 11, 41, 20, 264, 244],⟨areaIndex (2,5,7),true,(108147/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 54, 265, 21, 46, 57, 53],⟨areaIndex (1,4,7),true,(30731/250000)⟩⟩, .regular ⟨.polynomial 35,[266, 258, 63, 58, 59, 55, 54],⟨areaIndex (4,7,8),true,(111219/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 259, 286, 15, 293, 260, 53],⟨areaIndex (0,3,8),true,(70883/500000)⟩⟩, .regular ⟨.polynomial 37,[26, 9, 11, 61, 294, 261, 56],⟨areaIndex (0,4,8),true,(190763/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[249, 34, 283, 10, 22, 261, 30],⟨areaIndex (1,5,8),false,(156347/250000)⟩⟩, .regular ⟨.polynomial 38,[284, 3, 31, 275, 23, 261, 250],⟨areaIndex (2,7,8),true,(19111/200000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 276, 4],⟨areaIndex (1,4,8),true,(327143/1000000)⟩⟩, .regular ⟨.polynomial 47,[49, 7, 61],⟨areaIndex (2,3,5),true,(110979/250000)⟩⟩,
   .regular ⟨.polynomial 39,[273, 2, 6],⟨areaIndex (2,4,8),true,(149887/500000)⟩⟩, .regular ⟨.polynomial 51,[9, 3, 58],⟨areaIndex (2,5,8),true,(1333/4000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1333/4000)⟩, ⟨areaIndex (2,4,8),true,(149887/500000)⟩, ⟨areaIndex (2,3,5),true,(110979/250000)⟩,
   ⟨areaIndex (1,4,8),true,(327143/1000000)⟩, ⟨areaIndex (2,7,8),true,(19111/200000)⟩, ⟨areaIndex (1,5,8),false,(156347/250000)⟩,
   ⟨areaIndex (0,4,8),true,(190763/1000000)⟩, ⟨areaIndex (0,3,8),true,(70883/500000)⟩, ⟨areaIndex (4,7,8),true,(111219/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(30731/250000)⟩, ⟨areaIndex (2,5,7),true,(108147/1000000)⟩, ⟨areaIndex (0,2,7),true,(29747/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[268, 267, 16],⟨areaIndex (3,4,5),true,(317911/1000000)⟩⟩, .regular ⟨.polynomial 40,[269, 267, 9],⟨areaIndex (3,4,7),true,(297219/1000000)⟩⟩,
   .support 13 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [36, 44] ⟨areaIndex (0,1,4),true,(74937/500000)⟩, .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 65] ⟨areaIndex (3,5,7),true,(132477/1000000)⟩,
   .support 52 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [42, 19] ⟨areaIndex (0,5,8),false,(23833/50000)⟩, .regular ⟨.polynomial 41,[24],⟨areaIndex (0,1,5),false,(73011/250000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (2,3,5),false,(682089/1000000)⟩⟩, .regular ⟨.polynomial 15,[9],⟨areaIndex (3,4,5),false,(139021/250000)⟩⟩,
   .regular ⟨.polynomial 16,[44],⟨areaIndex (2,4,5),false,(305307/1000000)⟩⟩, .regular ⟨.polynomial 16,[30],⟨areaIndex (2,3,4),false,(42849/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[47, 62, 307, 21, 63, 10, 277],⟨areaIndex (5,7,8),true,(130773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[65, 15, 54, 22, 43, 287, 276],⟨areaIndex (3,7,9),true,(12133/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(12133/100000)⟩, ⟨areaIndex (5,7,8),true,(130773/1000000)⟩, ⟨areaIndex (2,3,4),false,(42849/50000)⟩,
   ⟨areaIndex (2,4,5),false,(305307/1000000)⟩, ⟨areaIndex (3,4,5),false,(139021/250000)⟩, ⟨areaIndex (2,3,5),false,(682089/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(73011/250000)⟩, ⟨areaIndex (0,5,8),false,(23833/50000)⟩, ⟨areaIndex (3,5,7),true,(132477/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(74937/500000)⟩, ⟨areaIndex (3,4,7),true,(297219/1000000)⟩, ⟨areaIndex (3,4,5),true,(317911/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[270, 280, 18, 19, 319, 301, 40],⟨areaIndex (1,2,8),true,(4817/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[61, 276, 303, 56, 320, 0, 298],⟨areaIndex (1,2,7),true,(93417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[269, 12, 23, 26, 319, 32, 308],⟨areaIndex (0,5,7),true,(55879/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[270, 283, 18, 39, 322, 52, 35],⟨areaIndex (0,2,8),false,(703249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[271, 284, 19, 40, 321, 34, 310],⟨areaIndex (0,5,8),true,(142921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[272, 285, 20, 41, 272],⟨areaIndex (1,3,8),false,(237099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[60, 26, 298, 27, 307, 54, 41],⟨areaIndex (2,3,7),true,(209213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[24, 8, 299, 65, 13, 14],⟨areaIndex (0,5,7),false,(367173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 18, 295, 1, 10],⟨areaIndex (3,4,7),false,(554767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 19, 296, 2, 14, 20],⟨areaIndex (3,5,7),false,(363941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 290, 23, 45, 321, 279, 278],⟨areaIndex (0,8,9),false,(371023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[64, 31, 27, 298, 310, 45, 53],⟨areaIndex (1,5,7),true,(14501/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(14501/100000)⟩, ⟨areaIndex (0,8,9),false,(371023/500000)⟩, ⟨areaIndex (3,5,7),false,(363941/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(554767/1000000)⟩, ⟨areaIndex (0,5,7),false,(367173/1000000)⟩, ⟨areaIndex (2,3,7),true,(209213/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(237099/500000)⟩, ⟨areaIndex (0,5,8),true,(142921/1000000)⟩, ⟨areaIndex (0,2,8),false,(703249/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(55879/500000)⟩, ⟨areaIndex (1,2,7),true,(93417/1000000)⟩, ⟨areaIndex (1,2,8),true,(4817/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[64, 13, 28, 34, 331, 329, 58],⟨areaIndex (0,1,7),true,(36641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[65, 14, 29, 35, 16, 64],⟨areaIndex (4,5,7),false,(145221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[18, 42, 293, 294, 323, 40, 11],⟨areaIndex (0,7,8),true,(111311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[19, 43, 294, 295, 282, 49],⟨areaIndex (1,4,8),false,(573441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[20, 44, 295, 296, 18, 49],⟨areaIndex (2,4,8),false,(546417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[21, 45, 296, 297, 22, 20],⟨areaIndex (2,5,8),false,(505003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[22, 46, 297, 298, 22],⟨areaIndex (4,5,8),false,(92521/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,5,7, true⟩,[10, 39, 297, 299, 9, 5],⟨areaIndex (5,7,8),false,(29061/100000)⟩⟩,
   .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [25, 49] ⟨areaIndex (0,2,3),false,(41681/50000)⟩, .regular ⟨.polynomial 49,[37, 299],⟨areaIndex (2,3,4),true,(139081/200000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 331, 46],⟨areaIndex (0,1,3),true,(202861/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 8, 315],⟨areaIndex (0,1,8),true,(2807/8000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(2807/8000)⟩, ⟨areaIndex (0,1,3),true,(202861/500000)⟩, ⟨areaIndex (2,3,4),true,(139081/200000)⟩,
   ⟨areaIndex (0,2,3),false,(41681/50000)⟩, ⟨areaIndex (5,7,8),false,(29061/100000)⟩, ⟨areaIndex (4,5,8),false,(92521/250000)⟩,
   ⟨areaIndex (2,5,8),false,(505003/1000000)⟩, ⟨areaIndex (2,4,8),false,(546417/1000000)⟩, ⟨areaIndex (1,4,8),false,(573441/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(111311/1000000)⟩, ⟨areaIndex (4,5,7),false,(145221/500000)⟩, ⟨areaIndex (0,1,7),true,(36641/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 19,[47, 333, 17],⟨areaIndex (0,2,3),true,(421201/1000000)⟩⟩, .regular ⟨.polynomial 20,[334, 327, 25],⟨areaIndex (0,3,9),true,(30733/100000)⟩⟩,
   .regular ⟨.polynomial 42,[50, 14, 34],⟨areaIndex (1,3,5),true,(88729/200000)⟩⟩, .regular ⟨.polynomial 21,[15, 319, 28],⟨areaIndex (1,5,8),true,(368783/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 50, 36],⟨areaIndex (2,3,5),true,(449837/1000000)⟩⟩, .regular ⟨.polynomial 25,[330, 62, 328, 7, 34],⟨areaIndex (1,2,4),true,(22863/200000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 41, 60, 8, 35],⟨areaIndex (0,3,4),true,(430271/1000000)⟩⟩, .regular ⟨.polynomial 44,[301, 36, 6, 42, 9],⟨areaIndex (0,3,5),false,(640089/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[299, 37, 333, 43, 10],⟨areaIndex (1,3,5),false,(8347/10000)⟩⟩, .regular ⟨.polynomial 1,[329, 312, 6, 313, 37],⟨areaIndex (1,3,8),true,(9513/50000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 313, 5, 314, 38],⟨areaIndex (2,3,8),true,(191531/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 46, 341, 331, 305],⟨areaIndex (1,4,5),true,(132157/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(132157/1000000)⟩, ⟨areaIndex (2,3,8),true,(191531/1000000)⟩, ⟨areaIndex (1,3,8),true,(9513/50000)⟩,
   ⟨areaIndex (1,3,5),false,(8347/10000)⟩, ⟨areaIndex (0,3,5),false,(640089/1000000)⟩, ⟨areaIndex (0,3,4),true,(430271/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(22863/200000)⟩, ⟨areaIndex (2,3,5),true,(449837/1000000)⟩, ⟨areaIndex (1,5,8),true,(368783/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(88729/200000)⟩, ⟨areaIndex (0,3,9),true,(30733/100000)⟩, ⟨areaIndex (0,2,3),true,(421201/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[61, 47, 342, 14, 306],⟨areaIndex (2,4,5),true,(146233/1000000)⟩⟩, .regular ⟨.polynomial 4,[307, 40, 343, 15, 48],⟨areaIndex (0,2,4),false,(122363/200000)⟩⟩,
   .regular ⟨.polynomial 4,[308, 41, 63, 49, 16],⟨areaIndex (0,4,5),false,(57437/200000)⟩⟩, .regular ⟨.polynomial 28,[352, 50, 345, 10, 42],⟨areaIndex (0,3,5),true,(29233/125000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 43, 346, 11, 51],⟨areaIndex (0,2,5),false,(483119/1000000)⟩⟩, .regular ⟨.polynomial 30,[56, 320, 13, 321, 35],⟨areaIndex (4,5,8),true,(27297/200000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 39, 53, 65, 5, 351, 47],⟨areaIndex (0,4,7),true,(23667/125000)⟩⟩, .regular ⟨.polynomial 31,[18, 7, 21, 360, 12, 342, 10],⟨areaIndex (0,2,4),true,(192107/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[322, 14, 336, 22, 10, 331, 27],⟨areaIndex (1,3,7),true,(42549/250000)⟩⟩, .regular ⟨.polynomial 32,[22, 332, 14, 43, 54, 38, 312],⟨areaIndex (0,2,7),true,(122193/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[57, 44, 10, 39, 19, 333, 313],⟨areaIndex (2,5,7),true,(22051/200000)⟩⟩, .regular ⟨.polynomial 34,[17, 55, 334, 20, 45, 58, 52],⟨areaIndex (1,4,7),true,(126231/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(126231/1000000)⟩, ⟨areaIndex (2,5,7),true,(22051/200000)⟩, ⟨areaIndex (0,2,7),true,(122193/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(42549/250000)⟩, ⟨areaIndex (0,2,4),true,(192107/1000000)⟩, ⟨areaIndex (0,4,7),true,(23667/125000)⟩,
   ⟨areaIndex (4,5,8),true,(27297/200000)⟩, ⟨areaIndex (0,2,5),false,(483119/1000000)⟩, ⟨areaIndex (0,3,5),true,(29233/125000)⟩,
   ⟨areaIndex (0,4,5),false,(57437/200000)⟩, ⟨areaIndex (0,2,4),false,(122363/200000)⟩, ⟨areaIndex (2,4,5),true,(146233/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[335, 327, 64, 59, 61, 56, 53],⟨areaIndex (4,7,8),true,(115439/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 328, 355, 14, 362, 329, 52],⟨areaIndex (0,3,8),true,(145189/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 8, 10, 63, 363, 330, 55],⟨areaIndex (0,4,8),true,(199743/1000000)⟩⟩, .regular ⟨.polynomial 50,[318, 33, 352, 9, 21, 330, 29],⟨areaIndex (1,5,8),false,(61593/100000)⟩⟩,
   .regular ⟨.polynomial 38,[353, 3, 30, 344, 22, 330, 319],⟨areaIndex (2,7,8),true,(24051/250000)⟩⟩, .regular ⟨.polynomial 11,[5, 345, 4],⟨areaIndex (1,4,8),true,(33467/100000)⟩⟩,
   .regular ⟨.polynomial 47,[47, 7, 62],⟨areaIndex (2,3,5),true,(90389/200000)⟩⟩, .regular ⟨.polynomial 39,[342, 2, 6],⟨areaIndex (2,4,8),true,(304643/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 3, 57],⟨areaIndex (2,5,8),true,(21077/62500)⟩⟩, .regular ⟨.polynomial 12,[337, 336, 15],⟨areaIndex (3,4,5),true,(64497/200000)⟩⟩,
   .regular ⟨.polynomial 40,[338, 336, 9],⟨areaIndex (3,4,7),true,(301439/1000000)⟩⟩, .support 13 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 43] ⟨areaIndex (0,1,4),true,(9637/62500)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(9637/62500)⟩, ⟨areaIndex (3,4,7),true,(301439/1000000)⟩, ⟨areaIndex (3,4,5),true,(64497/200000)⟩,
   ⟨areaIndex (2,5,8),true,(21077/62500)⟩, ⟨areaIndex (2,4,8),true,(304643/1000000)⟩, ⟨areaIndex (2,3,5),true,(90389/200000)⟩,
   ⟨areaIndex (1,4,8),true,(33467/100000)⟩, ⟨areaIndex (2,7,8),true,(24051/250000)⟩, ⟨areaIndex (1,5,8),false,(61593/100000)⟩,
   ⟨areaIndex (0,4,8),true,(199743/1000000)⟩, ⟨areaIndex (0,3,8),true,(145189/1000000)⟩, ⟨areaIndex (4,7,8),true,(115439/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 64] ⟨areaIndex (3,5,7),true,(68791/500000)⟩, .support 52 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [41, 53] ⟨areaIndex (0,5,8),false,(7083/15625)⟩,
   .regular ⟨.polynomial 41,[23],⟨areaIndex (0,1,5),false,(57437/200000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,3,5),false,(135503/200000)⟩⟩,
   .regular ⟨.polynomial 15,[9],⟨areaIndex (3,4,5),false,(109611/200000)⟩⟩, .regular ⟨.polynomial 16,[43],⟨areaIndex (2,4,5),false,(60919/200000)⟩⟩,
   .regular ⟨.polynomial 16,[29],⟨areaIndex (2,3,4),false,(853767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[46, 60, 376, 21, 62, 10, 346],⟨areaIndex (5,7,8),true,(5311/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[64, 15, 53, 22, 42, 356, 345],⟨areaIndex (3,7,9),true,(1529/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[339, 349, 18, 19, 388, 370, 39],⟨areaIndex (1,2,8),true,(19329/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[59, 345, 372, 55, 389, 0, 367],⟨areaIndex (1,2,7),true,(5841/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[338, 12, 23, 26, 388, 31, 377],⟨areaIndex (0,5,7),true,(56441/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(56441/500000)⟩, ⟨areaIndex (1,2,7),true,(5841/62500)⟩, ⟨areaIndex (1,2,8),true,(19329/200000)⟩,
   ⟨areaIndex (3,7,9),true,(1529/12500)⟩, ⟨areaIndex (5,7,8),true,(5311/40000)⟩, ⟨areaIndex (2,3,4),false,(853767/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(60919/200000)⟩, ⟨areaIndex (3,4,5),false,(109611/200000)⟩, ⟨areaIndex (2,3,5),false,(135503/200000)⟩,
   ⟨areaIndex (0,1,5),false,(57437/200000)⟩, ⟨areaIndex (0,5,8),false,(7083/15625)⟩, ⟨areaIndex (3,5,7),true,(68791/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[339, 352, 18, 38, 391, 51, 34],⟨areaIndex (0,2,8),false,(345039/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[340, 353, 19, 39, 390, 33, 379],⟨areaIndex (0,5,8),true,(9107/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[341, 354, 20, 40, 341],⟨areaIndex (1,3,8),false,(466671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[59, 26, 367, 27, 376, 53, 40],⟨areaIndex (2,3,7),true,(106193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[24, 8, 368, 64, 13, 14],⟨areaIndex (0,5,7),false,(69811/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 357, 21, 42, 388, 346, 345],⟨areaIndex (0,8,9),false,(185249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 17, 31, 2, 14],⟨areaIndex (3,5,7),false,(177437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[62, 30, 26, 366, 378, 43, 51],⟨areaIndex (1,5,7),true,(9177/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[62, 12, 27, 33, 399, 397, 56],⟨areaIndex (0,1,7),true,(1493/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[63, 13, 28, 34, 15, 62],⟨areaIndex (4,5,7),false,(56473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[17, 40, 361, 362, 391, 39, 10],⟨areaIndex (0,7,8),true,(112721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[18, 41, 362, 363, 350, 47],⟨areaIndex (1,4,8),false,(71049/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(71049/125000)⟩, ⟨areaIndex (0,7,8),true,(112721/1000000)⟩, ⟨areaIndex (4,5,7),false,(56473/200000)⟩,
   ⟨areaIndex (0,1,7),true,(1493/10000)⟩, ⟨areaIndex (1,5,7),true,(9177/62500)⟩, ⟨areaIndex (3,5,7),false,(177437/500000)⟩,
   ⟨areaIndex (0,8,9),false,(185249/250000)⟩, ⟨areaIndex (0,5,7),false,(69811/200000)⟩, ⟨areaIndex (2,3,7),true,(106193/500000)⟩,
   ⟨areaIndex (1,3,8),false,(466671/1000000)⟩, ⟨areaIndex (0,5,8),true,(9107/62500)⟩, ⟨areaIndex (0,2,8),false,(345039/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[19, 42, 363, 364, 17, 47],⟨areaIndex (2,4,8),false,(337/625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[20, 43, 364, 365, 21, 19],⟨areaIndex (2,5,8),false,(249633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[21, 44, 365, 366, 21],⟨areaIndex (4,5,8),false,(72411/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,7, true⟩,[22, 45, 366, 367, 8, 5],⟨areaIndex (5,7,8),false,(282351/1000000)⟩⟩,
   .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [24, 47] ⟨areaIndex (0,2,3),false,(410253/500000)⟩, .regular ⟨.polynomial 49,[36, 367],⟨areaIndex (2,3,4),true,(348027/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 399, 45],⟨areaIndex (0,1,3),true,(25781/62500)⟩⟩, .regular ⟨.polynomial 18,[10, 8, 383],⟨areaIndex (0,1,8),true,(355021/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[46, 401, 16],⟨areaIndex (0,2,3),true,(427579/1000000)⟩⟩, .regular ⟨.polynomial 20,[402, 395, 24],⟨areaIndex (0,3,9),true,(1927/6250)⟩⟩,
   .regular ⟨.polynomial 42,[49, 14, 33],⟨areaIndex (1,3,5),true,(45461/100000)⟩⟩, .regular ⟨.polynomial 21,[15, 387, 27],⟨areaIndex (1,5,8),true,(372607/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(372607/1000000)⟩, ⟨areaIndex (1,3,5),true,(45461/100000)⟩, ⟨areaIndex (0,3,9),true,(1927/6250)⟩,
   ⟨areaIndex (0,2,3),true,(427579/1000000)⟩, ⟨areaIndex (0,1,8),true,(355021/1000000)⟩, ⟨areaIndex (0,1,3),true,(25781/62500)⟩,
   ⟨areaIndex (2,3,4),true,(348027/500000)⟩, ⟨areaIndex (0,2,3),false,(410253/500000)⟩, ⟨areaIndex (5,7,8),false,(282351/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(72411/200000)⟩, ⟨areaIndex (2,5,8),false,(249633/500000)⟩, ⟨areaIndex (2,4,8),false,(337/625)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[20, 49, 35],⟨areaIndex (2,3,5),true,(460223/1000000)⟩⟩, .regular ⟨.polynomial 25,[398, 60, 396, 7, 33],⟨areaIndex (1,2,4),true,(115617/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 40, 58, 8, 34],⟨areaIndex (0,3,4),true,(443783/1000000)⟩⟩, .regular ⟨.polynomial 44,[369, 35, 6, 41, 9],⟨areaIndex (0,3,5),false,(628191/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[367, 36, 401, 42, 10],⟨areaIndex (1,3,5),false,(413717/500000)⟩⟩, .regular ⟨.polynomial 1,[397, 380, 6, 381, 36],⟨areaIndex (1,3,8),true,(48727/250000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 381, 5, 382, 37],⟨areaIndex (2,3,8),true,(196209/1000000)⟩⟩, .regular ⟨.polynomial 3,[43, 45, 409, 399, 373],⟨areaIndex (1,4,5),true,(26921/200000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 46, 410, 14, 374],⟨areaIndex (2,4,5),true,(149233/1000000)⟩⟩, .regular ⟨.polynomial 4,[375, 39, 411, 15, 47],⟨areaIndex (0,2,4),false,(24043/40000)⟩⟩,
   .regular ⟨.polynomial 4,[376, 40, 62, 48, 16],⟨areaIndex (0,4,5),false,(282477/1000000)⟩⟩, .regular ⟨.polynomial 45,[374, 41, 3, 17, 49],⟨areaIndex (1,2,4),false,(110839/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(110839/200000)⟩, ⟨areaIndex (0,4,5),false,(282477/1000000)⟩, ⟨areaIndex (0,2,4),false,(24043/40000)⟩,
   ⟨areaIndex (2,4,5),true,(149233/1000000)⟩, ⟨areaIndex (1,4,5),true,(26921/200000)⟩, ⟨areaIndex (2,3,8),true,(196209/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(48727/250000)⟩, ⟨areaIndex (1,3,5),false,(413717/500000)⟩, ⟨areaIndex (0,3,5),false,(628191/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(443783/1000000)⟩, ⟨areaIndex (1,2,4),true,(115617/1000000)⟩, ⟨areaIndex (2,3,5),true,(460223/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[421, 50, 414, 11, 42],⟨areaIndex (0,3,5),true,(238979/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 43, 415, 12, 51],⟨areaIndex (0,2,5),false,(460621/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[56, 389, 14, 390, 35],⟨areaIndex (4,5,8),true,(35237/250000)⟩⟩, .regular ⟨.polynomial 8,[21, 39, 53, 65, 6, 420, 47],⟨areaIndex (0,4,7),true,(194617/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 8, 22, 429, 13, 411, 11],⟨areaIndex (0,2,4),true,(19767/100000)⟩⟩, .regular ⟨.polynomial 9,[391, 15, 405, 23, 11, 400, 28],⟨areaIndex (1,3,7),true,(43403/250000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 401, 15, 43, 54, 38, 381],⟨areaIndex (0,2,7),true,(25177/200000)⟩⟩, .regular ⟨.polynomial 33,[57, 44, 11, 39, 20, 402, 382],⟨areaIndex (2,5,7),true,(56469/500000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 55, 403, 21, 45, 58, 52],⟨areaIndex (1,4,7),true,(32591/250000)⟩⟩, .regular ⟨.polynomial 35,[404, 396, 64, 59, 61, 56, 53],⟨areaIndex (4,7,8),true,(6021/50000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 427, 424, 4, 435, 59, 39],⟨areaIndex (0,1,4),true,(159769/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 398, 425, 16, 432, 399, 53],⟨areaIndex (0,3,8),true,(29731/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(29731/200000)⟩, ⟨areaIndex (0,1,4),true,(159769/1000000)⟩, ⟨areaIndex (4,7,8),true,(6021/50000)⟩,
   ⟨areaIndex (1,4,7),true,(32591/250000)⟩, ⟨areaIndex (2,5,7),true,(56469/500000)⟩, ⟨areaIndex (0,2,7),true,(25177/200000)⟩,
   ⟨areaIndex (1,3,7),true,(43403/250000)⟩, ⟨areaIndex (0,2,4),true,(19767/100000)⟩, ⟨areaIndex (0,4,7),true,(194617/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(35237/250000)⟩, ⟨areaIndex (0,2,5),false,(460621/1000000)⟩, ⟨areaIndex (0,3,5),true,(238979/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 37,[27, 9, 11, 64, 433, 400, 56],⟨areaIndex (0,4,8),true,(104587/500000)⟩⟩, .regular ⟨.polynomial 50,[388, 35, 422, 10, 23, 400, 31],⟨areaIndex (1,5,8),false,(303607/500000)⟩⟩,
   .regular ⟨.polynomial 38,[423, 4, 32, 414, 24, 400, 389],⟨areaIndex (2,7,8),true,(3877/40000)⟩⟩, .regular ⟨.polynomial 54,[432, 46, 44],⟨areaIndex (0,3,5),false,(610929/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 416, 6],⟨areaIndex (1,4,8),true,(42973/125000)⟩⟩, .regular ⟨.polynomial 47,[49, 9, 64],⟨areaIndex (2,3,5),true,(231453/500000)⟩⟩,
   .regular ⟨.polynomial 39,[413, 3, 8],⟨areaIndex (2,4,8),true,(62069/200000)⟩⟩, .regular ⟨.polynomial 51,[11, 4, 59],⟨areaIndex (2,5,8),true,(171319/500000)⟩⟩,
   .regular ⟨.polynomial 12,[408, 407, 17],⟨areaIndex (3,4,5),true,(81737/250000)⟩⟩, .regular ⟨.polynomial 40,[409, 407, 11],⟨areaIndex (3,4,7),true,(15321/50000)⟩⟩,
   .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 65] ⟨areaIndex (3,5,7),true,(7113/50000)⟩, .support 52 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [43, 54] ⟨areaIndex (0,5,8),false,(428589/1000000)⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(428589/1000000)⟩, ⟨areaIndex (3,5,7),true,(7113/50000)⟩, ⟨areaIndex (3,4,7),true,(15321/50000)⟩,
   ⟨areaIndex (3,4,5),true,(81737/250000)⟩, ⟨areaIndex (2,5,8),true,(171319/500000)⟩, ⟨areaIndex (2,4,8),true,(62069/200000)⟩,
   ⟨areaIndex (2,3,5),true,(231453/500000)⟩, ⟨areaIndex (1,4,8),true,(42973/125000)⟩, ⟨areaIndex (0,3,5),false,(610929/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3877/40000)⟩, ⟨areaIndex (1,5,8),false,(303607/500000)⟩, ⟨areaIndex (0,4,8),true,(104587/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 41,[25],⟨areaIndex (0,1,5),false,(282477/1000000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (2,3,5),false,(168263/250000)⟩⟩,
   .regular ⟨.polynomial 15,[8],⟨areaIndex (3,4,5),false,(268547/500000)⟩⟩, .regular ⟨.polynomial 16,[45],⟨areaIndex (2,4,5),false,(151973/500000)⟩⟩,
   .regular ⟨.polynomial 16,[31],⟨areaIndex (2,3,4),false,(850767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[48, 61, 446, 22, 63, 9, 416],⟨areaIndex (5,7,8),true,(134939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[65, 15, 55, 23, 44, 426, 415],⟨areaIndex (3,7,9),true,(61621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[409, 419, 18, 19, 458, 440, 41],⟨areaIndex (1,2,8),true,(303/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[62, 415, 442, 57, 459, 0, 437],⟨areaIndex (1,2,7),true,(93497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[408, 11, 24, 27, 458, 32, 447],⟨areaIndex (0,5,7),true,(57139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[409, 422, 17, 40, 461, 53, 36],⟨areaIndex (0,2,8),false,(169423/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[410, 423, 18, 41, 460, 34, 449],⟨areaIndex (0,5,8),true,(74557/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(74557/500000)⟩, ⟨areaIndex (0,2,8),false,(169423/250000)⟩, ⟨areaIndex (0,5,7),true,(57139/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93497/1000000)⟩, ⟨areaIndex (1,2,8),true,(303/3125)⟩, ⟨areaIndex (3,7,9),true,(61621/500000)⟩,
   ⟨areaIndex (5,7,8),true,(134939/1000000)⟩, ⟨areaIndex (2,3,4),false,(850767/1000000)⟩, ⟨areaIndex (2,4,5),false,(151973/500000)⟩,
   ⟨areaIndex (3,4,5),false,(268547/500000)⟩, ⟨areaIndex (2,3,5),false,(168263/250000)⟩, ⟨areaIndex (0,1,5),false,(282477/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[411, 424, 19, 42, 411],⟨areaIndex (1,3,8),false,(457557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[61, 27, 437, 28, 446, 55, 42],⟨areaIndex (2,3,7),true,(107671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[24, 8, 438, 66, 13, 14],⟨areaIndex (0,5,7),false,(330477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 427, 20, 44, 458, 416, 415],⟨areaIndex (0,8,9),false,(369941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 17, 32, 2, 14],⟨areaIndex (3,5,7),false,(86193/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[64, 31, 26, 436, 448, 45, 53],⟨areaIndex (1,5,7),true,(4647/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[64, 12, 27, 34, 469, 467, 58],⟨areaIndex (0,1,7),true,(152271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[65, 13, 28, 35, 15, 64],⟨areaIndex (4,5,7),false,(276063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[17, 41, 431, 432, 461, 40, 10],⟨areaIndex (0,7,8),true,(114279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[18, 42, 432, 433, 420, 49],⟨areaIndex (1,4,8),false,(561317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[19, 43, 433, 434, 17, 49],⟨areaIndex (2,4,8),false,(5303/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[20, 44, 434, 435, 21, 19],⟨areaIndex (2,5,8),false,(492599/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(492599/1000000)⟩, ⟨areaIndex (2,4,8),false,(5303/10000)⟩, ⟨areaIndex (1,4,8),false,(561317/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(114279/1000000)⟩, ⟨areaIndex (4,5,7),false,(276063/1000000)⟩, ⟨areaIndex (0,1,7),true,(152271/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(4647/31250)⟩, ⟨areaIndex (3,5,7),false,(86193/250000)⟩, ⟨areaIndex (0,8,9),false,(369941/500000)⟩,
   ⟨areaIndex (0,5,7),false,(330477/1000000)⟩, ⟨areaIndex (2,3,7),true,(107671/500000)⟩, ⟨areaIndex (1,3,8),false,(457557/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,5,7, true⟩,[21, 45, 435, 436, 7, 4],⟨areaIndex (5,7,8),false,(273177/1000000)⟩⟩, .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [23, 47] ⟨areaIndex (0,2,3),false,(12612/15625)⟩,
   .regular ⟨.polynomial 49,[35, 436],⟨areaIndex (2,3,4),true,(27871/40000)⟩⟩, .regular ⟨.polynomial 17,[8, 468, 45],⟨areaIndex (0,1,3),true,(418883/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 7, 452],⟨areaIndex (0,1,8),true,(7191/20000)⟩⟩, .regular ⟨.polynomial 19,[46, 470, 15],⟨areaIndex (0,2,3),true,(434227/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[471, 464, 23],⟨areaIndex (0,3,9),true,(154621/500000)⟩⟩, .regular ⟨.polynomial 42,[49, 13, 32],⟨areaIndex (1,3,5),true,(7259/15625)⟩⟩,
   .regular ⟨.polynomial 21,[14, 456, 26],⟨areaIndex (1,5,8),true,(376643/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 49, 34],⟨areaIndex (2,3,5),true,(23527/50000)⟩⟩,
   .regular ⟨.polynomial 25,[467, 61, 465, 7, 32],⟨areaIndex (1,2,4),true,(58449/500000)⟩⟩, .regular ⟨.polynomial 25,[59, 33, 468, 62, 8],⟨areaIndex (1,2,5),false,(32213/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(32213/62500)⟩, ⟨areaIndex (1,2,4),true,(58449/500000)⟩, ⟨areaIndex (2,3,5),true,(23527/50000)⟩,
   ⟨areaIndex (1,5,8),true,(376643/1000000)⟩, ⟨areaIndex (1,3,5),true,(7259/15625)⟩, ⟨areaIndex (0,3,9),true,(154621/500000)⟩,
   ⟨areaIndex (0,2,3),true,(434227/1000000)⟩, ⟨areaIndex (0,1,8),true,(7191/20000)⟩, ⟨areaIndex (0,1,3),true,(418883/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(27871/40000)⟩, ⟨areaIndex (0,2,3),false,(12612/15625)⟩, ⟨areaIndex (5,7,8),false,(273177/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 44,[6, 39, 59, 9, 34],⟨areaIndex (0,3,4),true,(14323/31250)⟩⟩, .regular ⟨.polynomial 26,[436, 35, 470, 40, 10],⟨areaIndex (1,3,5),false,(410127/500000)⟩⟩,
   .regular ⟨.polynomial 1,[466, 449, 6, 450, 35],⟨areaIndex (1,3,8),true,(50153/250000)⟩⟩, .regular ⟨.polynomial 2,[12, 450, 5, 451, 36],⟨areaIndex (2,3,8),true,(1617/8000)⟩⟩,
   .regular ⟨.polynomial 3,[53, 43, 478, 468, 442],⟨areaIndex (1,4,5),true,(34391/250000)⟩⟩, .regular ⟨.polynomial 4,[60, 44, 479, 14, 443],⟨areaIndex (2,4,5),true,(30493/200000)⟩⟩,
   .regular ⟨.polynomial 4,[444, 38, 480, 15, 45],⟨areaIndex (0,2,4),false,(29549/50000)⟩⟩, .regular ⟨.polynomial 4,[445, 39, 62, 46, 16],⟨areaIndex (0,4,5),false,(277553/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[489, 47, 482, 10, 40],⟨areaIndex (0,3,5),true,(244011/1000000)⟩⟩, .regular ⟨.polynomial 28,[53, 41, 483, 11, 48],⟨areaIndex (0,2,5),false,(54263/125000)⟩⟩,
   .regular ⟨.polynomial 30,[53, 457, 13, 458, 33],⟨areaIndex (4,5,8),true,(146429/1000000)⟩⟩, .regular ⟨.polynomial 8,[20, 37, 50, 64, 5, 488, 45],⟨areaIndex (0,4,7),true,(50131/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(50131/250000)⟩, ⟨areaIndex (4,5,8),true,(146429/1000000)⟩, ⟨areaIndex (0,2,5),false,(54263/125000)⟩,
   ⟨areaIndex (0,3,5),true,(244011/1000000)⟩, ⟨areaIndex (0,4,5),false,(277553/1000000)⟩, ⟨areaIndex (0,2,4),false,(29549/50000)⟩,
   ⟨areaIndex (2,4,5),true,(30493/200000)⟩, ⟨areaIndex (1,4,5),true,(34391/250000)⟩, ⟨areaIndex (2,3,8),true,(1617/8000)⟩,
   ⟨areaIndex (1,3,8),true,(50153/250000)⟩, ⟨areaIndex (1,3,5),false,(410127/500000)⟩, ⟨areaIndex (0,3,4),true,(14323/31250)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 31,[18, 7, 21, 497, 11, 479, 10],⟨areaIndex (0,2,4),true,(203789/1000000)⟩⟩, .regular ⟨.polynomial 9,[459, 14, 473, 22, 10, 468, 26],⟨areaIndex (1,3,7),true,(177877/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 469, 13, 41, 63, 36, 449],⟨areaIndex (0,2,7),true,(129943/1000000)⟩⟩, .regular ⟨.polynomial 33,[54, 42, 10, 37, 19, 470, 450],⟨areaIndex (2,5,7),true,(115613/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 53, 471, 20, 43, 55, 50],⟨areaIndex (1,4,7),true,(134319/1000000)⟩⟩, .regular ⟨.polynomial 35,[472, 464, 62, 56, 58, 54, 51],⟨areaIndex (4,7,8),true,(125529/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 495, 492, 4, 503, 56, 37],⟨areaIndex (0,1,4),true,(83871/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 466, 493, 15, 500, 467, 51],⟨areaIndex (0,3,8),true,(30531/200000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 9, 11, 61, 501, 468, 54],⟨areaIndex (0,4,8),true,(109917/500000)⟩⟩, .regular ⟨.polynomial 50,[456, 33, 490, 10, 22, 468, 30],⟨areaIndex (1,5,8),false,(298563/500000)⟩⟩,
   .regular ⟨.polynomial 38,[491, 4, 31, 482, 23, 468, 457],⟨areaIndex (2,7,8),true,(1526/15625)⟩⟩, .regular ⟨.polynomial 11,[6, 483, 5],⟨areaIndex (1,4,8),true,(22053/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(22053/62500)⟩, ⟨areaIndex (2,7,8),true,(1526/15625)⟩, ⟨areaIndex (1,5,8),false,(298563/500000)⟩,
   ⟨areaIndex (0,4,8),true,(109917/500000)⟩, ⟨areaIndex (0,3,8),true,(30531/200000)⟩, ⟨areaIndex (0,1,4),true,(83871/500000)⟩,
   ⟨areaIndex (4,7,8),true,(125529/1000000)⟩, ⟨areaIndex (1,4,7),true,(134319/1000000)⟩, ⟨areaIndex (2,5,7),true,(115613/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(129943/1000000)⟩, ⟨areaIndex (1,3,7),true,(177877/1000000)⟩, ⟨areaIndex (0,2,4),true,(203789/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 47,[46, 8, 61],⟨areaIndex (2,3,5),true,(94643/200000)⟩⟩, .regular ⟨.polynomial 39,[480, 2, 7],⟨areaIndex (2,4,8),true,(316193/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 3, 56],⟨areaIndex (2,5,8),true,(43527/125000)⟩⟩, .regular ⟨.polynomial 12,[475, 474, 16],⟨areaIndex (3,4,5),true,(332429/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[476, 474, 10],⟨areaIndex (3,4,7),true,(311529/1000000)⟩⟩, .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 62] ⟨areaIndex (3,5,7),true,(14797/100000)⟩,
   .support 52 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [41, 51] ⟨areaIndex (0,5,8),false,(20177/50000)⟩, .regular ⟨.polynomial 55,[31],⟨areaIndex (1,2,3),false,(32213/62500)⟩⟩,
   .regular ⟨.polynomial 41,[24],⟨areaIndex (0,1,5),false,(277553/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (2,3,5),false,(667571/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9],⟨areaIndex (3,4,5),false,(105357/200000)⟩⟩, .regular ⟨.polynomial 16,[44],⟨areaIndex (2,4,5),false,(12129/40000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(12129/40000)⟩, ⟨areaIndex (3,4,5),false,(105357/200000)⟩, ⟨areaIndex (2,3,5),false,(667571/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(277553/1000000)⟩, ⟨areaIndex (1,2,3),false,(32213/62500)⟩, ⟨areaIndex (0,5,8),false,(20177/50000)⟩,
   ⟨areaIndex (3,5,7),true,(14797/100000)⟩, ⟨areaIndex (3,4,7),true,(311529/1000000)⟩, ⟨areaIndex (3,4,5),true,(332429/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(43527/125000)⟩, ⟨areaIndex (2,4,8),true,(316193/1000000)⟩, ⟨areaIndex (2,3,5),true,(94643/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 16,[30],⟨areaIndex (2,3,4),false,(169507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[47, 59, 514, 22, 61, 10, 484],⟨areaIndex (5,7,8),true,(1099/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[63, 15, 53, 23, 43, 494, 483],⟨areaIndex (3,7,9),true,(124163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[477, 487, 18, 19, 526, 508, 40],⟨areaIndex (1,2,8),true,(97297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[60, 483, 510, 55, 527, 0, 505],⟨areaIndex (1,2,7),true,(4677/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[476, 12, 24, 27, 526, 32, 515],⟨areaIndex (0,5,7),true,(115679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[477, 490, 18, 39, 529, 52, 35],⟨areaIndex (0,2,8),false,(665069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[478, 491, 19, 40, 528, 34, 517],⟨areaIndex (0,5,8),true,(76289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[479, 492, 20, 41, 479],⟨areaIndex (1,3,8),false,(448493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[59, 27, 505, 28, 514, 54, 41],⟨areaIndex (2,3,7),true,(219147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[24, 8, 506, 64, 13, 15],⟨areaIndex (0,5,7),false,(155853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 495, 21, 43, 526, 484, 483],⟨areaIndex (0,8,9),false,(147741/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(147741/200000)⟩, ⟨areaIndex (0,5,7),false,(155853/500000)⟩, ⟨areaIndex (2,3,7),true,(219147/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(448493/1000000)⟩, ⟨areaIndex (0,5,8),true,(76289/500000)⟩, ⟨areaIndex (0,2,8),false,(665069/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(115679/1000000)⟩, ⟨areaIndex (1,2,7),true,(4677/50000)⟩, ⟨areaIndex (1,2,8),true,(97297/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(124163/1000000)⟩, ⟨areaIndex (5,7,8),true,(1099/8000)⟩, ⟨areaIndex (2,3,4),false,(169507/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 18, 32, 2, 14],⟨areaIndex (3,5,7),false,(332811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[62, 31, 26, 504, 516, 44, 52],⟨areaIndex (1,5,7),true,(3019/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[62, 12, 27, 34, 537, 535, 57],⟨areaIndex (0,1,7),true,(155559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[16, 40, 498, 499, 528, 39, 9],⟨areaIndex (0,7,8),true,(57993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[17, 41, 499, 500, 487, 47],⟨areaIndex (1,4,8),false,(554277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[18, 42, 500, 501, 16, 47],⟨areaIndex (2,4,8),false,(521367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[19, 43, 501, 502, 20, 18],⟨areaIndex (2,5,8),false,(242697/500000)⟩⟩, .support 48 ⟨areaIndex (0,2,3), areaIndex (0,2,5), areaIndex (2,3,5), (110889/40000)⟩ [21, 45] ⟨areaIndex (0,2,3),false,(158303/200000)⟩,
   .regular ⟨.polynomial 49,[33, 502],⟨areaIndex (2,3,4),true,(348757/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 534, 43],⟨areaIndex (0,1,3),true,(106609/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 6, 518],⟨areaIndex (0,1,8),true,(72909/200000)⟩⟩, .regular ⟨.polynomial 19,[44, 536, 13],⟨areaIndex (0,2,3),true,(44209/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(44209/100000)⟩, ⟨areaIndex (0,1,8),true,(72909/200000)⟩, ⟨areaIndex (0,1,3),true,(106609/250000)⟩,
   ⟨areaIndex (2,3,4),true,(348757/500000)⟩, ⟨areaIndex (0,2,3),false,(158303/200000)⟩, ⟨areaIndex (2,5,8),false,(242697/500000)⟩,
   ⟨areaIndex (2,4,8),false,(521367/1000000)⟩, ⟨areaIndex (1,4,8),false,(554277/1000000)⟩, ⟨areaIndex (0,7,8),true,(57993/500000)⟩,
   ⟨areaIndex (0,1,7),true,(155559/1000000)⟩, ⟨areaIndex (1,5,7),true,(3019/20000)⟩, ⟨areaIndex (3,5,7),false,(332811/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 20,[537, 530, 21],⟨areaIndex (0,3,9),true,(310163/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 11, 31],⟨areaIndex (1,3,5),true,(476797/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 522, 24],⟨areaIndex (1,5,8),true,(15253/40000)⟩⟩, .regular ⟨.polynomial 43,[17, 47, 33],⟨areaIndex (2,3,5),true,(48273/100000)⟩⟩,
   .regular ⟨.polynomial 56,[551, 520, 4, 529, 32],⟨areaIndex (0,2,9),true,(96551/1000000)⟩⟩, .regular ⟨.polynomial 25,[534, 59, 532, 8, 31],⟨areaIndex (1,2,4),true,(118411/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 38, 57, 9, 32],⟨areaIndex (0,3,4),true,(237551/500000)⟩⟩, .regular ⟨.polynomial 26,[502, 33, 536, 39, 10],⟨areaIndex (1,3,5),false,(405813/500000)⟩⟩,
   .regular ⟨.polynomial 1,[532, 515, 6, 516, 33],⟨areaIndex (1,3,8),true,(41339/200000)⟩⟩, .regular ⟨.polynomial 2,[12, 516, 5, 517, 34],⟨areaIndex (2,3,8),true,(208363/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[51, 42, 544, 534, 508],⟨areaIndex (1,4,5),true,(141717/1000000)⟩⟩, .regular ⟨.polynomial 4,[58, 43, 545, 14, 509],⟨areaIndex (2,4,5),true,(78109/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(78109/500000)⟩, ⟨areaIndex (1,4,5),true,(141717/1000000)⟩, ⟨areaIndex (2,3,8),true,(208363/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(41339/200000)⟩, ⟨areaIndex (1,3,5),false,(405813/500000)⟩, ⟨areaIndex (0,3,4),true,(237551/500000)⟩,
   ⟨areaIndex (1,2,4),true,(118411/1000000)⟩, ⟨areaIndex (0,2,9),true,(96551/1000000)⟩, ⟨areaIndex (2,3,5),true,(48273/100000)⟩,
   ⟨areaIndex (1,5,8),true,(15253/40000)⟩, ⟨areaIndex (1,3,5),true,(476797/1000000)⟩, ⟨areaIndex (0,3,9),true,(310163/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 4,[510, 36, 546, 15, 44],⟨areaIndex (0,2,4),false,(579189/1000000)⟩⟩, .regular ⟨.polynomial 28,[554, 45, 547, 9, 37],⟨areaIndex (0,3,5),true,(250011/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[50, 521, 11, 522, 29],⟨areaIndex (4,5,8),true,(76119/500000)⟩⟩, .regular ⟨.polynomial 8,[18, 33, 47, 60, 3, 552, 41],⟨areaIndex (0,4,7),true,(207337/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 5, 19, 561, 9, 543, 8],⟨areaIndex (0,2,4),true,(52889/250000)⟩⟩, .regular ⟨.polynomial 9,[523, 11, 537, 20, 8, 532, 23],⟨areaIndex (1,3,7),true,(45603/250000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 533, 11, 37, 59, 32, 513],⟨areaIndex (0,2,7),true,(67569/500000)⟩⟩, .regular ⟨.polynomial 33,[51, 38, 8, 33, 17, 534, 514],⟨areaIndex (2,5,7),true,(4763/40000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 50, 535, 18, 39, 52, 46],⟨areaIndex (1,4,7),true,(139249/1000000)⟩⟩, .regular ⟨.polynomial 35,[536, 528, 58, 53, 55, 51, 47],⟨areaIndex (4,7,8),true,(5267/40000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 559, 556, 4, 567, 53, 33],⟨areaIndex (0,1,4),true,(88813/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 530, 557, 13, 564, 531, 47],⟨areaIndex (0,3,8),true,(157313/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(157313/1000000)⟩, ⟨areaIndex (0,1,4),true,(88813/500000)⟩, ⟨areaIndex (4,7,8),true,(5267/40000)⟩,
   ⟨areaIndex (1,4,7),true,(139249/1000000)⟩, ⟨areaIndex (2,5,7),true,(4763/40000)⟩, ⟨areaIndex (0,2,7),true,(67569/500000)⟩,
   ⟨areaIndex (1,3,7),true,(45603/250000)⟩, ⟨areaIndex (0,2,4),true,(52889/250000)⟩, ⟨areaIndex (0,4,7),true,(207337/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(76119/500000)⟩, ⟨areaIndex (0,3,5),true,(250011/1000000)⟩, ⟨areaIndex (0,2,4),false,(579189/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 37,[24, 9, 10, 58, 565, 532, 50],⟨areaIndex (0,4,8),true,(23219/100000)⟩⟩, .regular ⟨.polynomial 38,[554, 3, 28, 545, 19, 531, 520],⟨areaIndex (2,7,8),true,(49269/500000)⟩⟩,
   .regular ⟨.polynomial 54,[563, 39, 37],⟨areaIndex (0,3,5),false,(551517/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 547, 5],⟨areaIndex (1,4,8),true,(90981/250000)⟩⟩,
   .regular ⟨.polynomial 47,[42, 8, 58],⟨areaIndex (2,3,5),true,(30387/62500)⟩⟩, .regular ⟨.polynomial 39,[544, 3, 7],⟨areaIndex (2,4,8),true,(323213/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 4, 52],⟨areaIndex (2,5,8),true,(88747/250000)⟩⟩, .regular ⟨.polynomial 12,[539, 538, 16],⟨areaIndex (3,4,5),true,(169119/500000)⟩⟩,
   .regular ⟨.polynomial 40,[540, 538, 10],⟨areaIndex (3,4,7),true,(12707/40000)⟩⟩, .support 14 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 58] ⟨areaIndex (3,5,7),true,(154091/1000000)⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,5),false,(330881/500000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (3,4,5),false,(32113/62500)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(32113/62500)⟩, ⟨areaIndex (2,3,5),false,(330881/500000)⟩, ⟨areaIndex (3,5,7),true,(154091/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12707/40000)⟩, ⟨areaIndex (3,4,5),true,(169119/500000)⟩, ⟨areaIndex (2,5,8),true,(88747/250000)⟩,
   ⟨areaIndex (2,4,8),true,(323213/1000000)⟩, ⟨areaIndex (2,3,5),true,(30387/62500)⟩, ⟨areaIndex (1,4,8),true,(90981/250000)⟩,
   ⟨areaIndex (0,3,5),false,(551517/1000000)⟩, ⟨areaIndex (2,7,8),true,(49269/500000)⟩, ⟨areaIndex (0,4,8),true,(23219/100000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 16,[39],⟨areaIndex (2,4,5),false,(151243/500000)⟩⟩, .regular ⟨.polynomial 16,[25],⟨areaIndex (2,3,4),false,(421891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[42, 52, 575, 19, 54, 7, 545],⟨areaIndex (5,7,8),true,(140277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[56, 13, 47, 20, 38, 555, 544],⟨areaIndex (3,7,9),true,(5007/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[538, 548, 15, 16, 587, 569, 34],⟨areaIndex (1,2,8),true,(97709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[53, 544, 571, 49, 588, 0, 566],⟨areaIndex (1,2,7),true,(11699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[537, 9, 21, 24, 587, 28, 576],⟨areaIndex (0,5,7),true,(58723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[538, 551, 15, 34, 590, 47, 30],⟨areaIndex (0,2,8),false,(325233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[539, 552, 16, 35, 539],⟨areaIndex (1,3,8),false,(437417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[540, 553, 17, 36, 34, 13],⟨areaIndex (4,5,8),true,(38093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[53, 24, 566, 25, 575, 49, 36],⟨areaIndex (2,3,7),true,(223411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[9, 555, 17, 37, 42, 544, 543],⟨areaIndex (0,8,9),false,(73691/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(73691/100000)⟩, ⟨areaIndex (2,3,7),true,(223411/1000000)⟩, ⟨areaIndex (4,5,8),true,(38093/250000)⟩,
   ⟨areaIndex (1,3,8),false,(437417/1000000)⟩, ⟨areaIndex (0,2,8),false,(325233/500000)⟩, ⟨areaIndex (0,5,7),true,(58723/500000)⟩,
   ⟨areaIndex (1,2,7),true,(11699/125000)⟩, ⟨areaIndex (1,2,8),true,(97709/1000000)⟩, ⟨areaIndex (3,7,9),true,(5007/40000)⟩,
   ⟨areaIndex (5,7,8),true,(140277/1000000)⟩, ⟨areaIndex (2,3,4),false,(421891/500000)⟩, ⟨areaIndex (2,4,5),false,(151243/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[54, 26, 22, 563, 575, 37, 45],⟨areaIndex (1,5,7),true,(76819/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[54, 10, 23, 29, 596, 594, 50],⟨areaIndex (0,1,7),true,(79807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[14, 4, 557, 558, 587, 34, 7],⟨areaIndex (0,7,8),true,(118119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[15, 5, 558, 559, 546, 40],⟨areaIndex (1,4,8),false,(68117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[16, 6, 559, 560, 14, 40],⟨areaIndex (2,4,8),false,(102011/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[17, 7, 560, 561, 18, 16],⟨areaIndex (2,5,8),false,(476953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[18, 8, 561, 562, 18],⟨areaIndex (4,5,8),false,(5122/15625)⟩⟩, .regular ⟨.polynomial 49,[29, 561],⟨areaIndex (2,3,4),true,(174597/250000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 593, 38],⟨areaIndex (0,1,3),true,(217513/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 6, 577],⟨areaIndex (0,1,8),true,(370733/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[39, 595, 11],⟨areaIndex (0,2,3),true,(451549/1000000)⟩⟩, .regular ⟨.polynomial 20,[596, 589, 19],⟨areaIndex (0,3,9),true,(12447/40000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(12447/40000)⟩, ⟨areaIndex (0,2,3),true,(451549/1000000)⟩, ⟨areaIndex (0,1,8),true,(370733/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(217513/500000)⟩, ⟨areaIndex (2,3,4),true,(174597/250000)⟩, ⟨areaIndex (4,5,8),false,(5122/15625)⟩,
   ⟨areaIndex (2,5,8),false,(476953/1000000)⟩, ⟨areaIndex (2,4,8),false,(102011/200000)⟩, ⟨areaIndex (1,4,8),false,(68117/125000)⟩,
   ⟨areaIndex (0,7,8),true,(118119/1000000)⟩, ⟨areaIndex (0,1,7),true,(79807/500000)⟩, ⟨areaIndex (1,5,7),true,(76819/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 42,[42, 11, 26],⟨areaIndex (1,3,5),true,(490141/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 581, 22],⟨areaIndex (1,5,8),true,(77383/200000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 42, 28],⟨areaIndex (2,3,5),true,(496577/1000000)⟩⟩, .regular ⟨.polynomial 22,[43, 37, 24],⟨areaIndex (2,5,8),true,(35789/100000)⟩⟩,
   .regular ⟨.polynomial 23,[572, 571, 18],⟨areaIndex (3,4,5),true,(84593/250000)⟩⟩, .regular ⟨.polynomial 25,[594, 53, 592, 9, 30],⟨areaIndex (1,2,4),true,(120101/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 1, 52, 10, 31],⟨areaIndex (0,3,4),true,(247367/500000)⟩⟩, .regular ⟨.polynomial 26,[562, 32, 596, 2, 11],⟨areaIndex (1,3,5),false,(40119/50000)⟩⟩,
   .regular ⟨.polynomial 1,[592, 575, 7, 576, 32],⟨areaIndex (1,3,8),true,(214331/1000000)⟩⟩, .regular ⟨.polynomial 2,[13, 576, 6, 577, 33],⟨areaIndex (2,3,8),true,(21629/100000)⟩⟩,
   .regular ⟨.polynomial 3,[47, 5, 604, 594, 568],⟨areaIndex (1,4,5),true,(146831/1000000)⟩⟩, .regular ⟨.polynomial 4,[54, 6, 605, 15, 569],⟨areaIndex (2,4,5),true,(160837/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(160837/1000000)⟩, ⟨areaIndex (1,4,5),true,(146831/1000000)⟩, ⟨areaIndex (2,3,8),true,(21629/100000)⟩,
   ⟨areaIndex (1,3,8),true,(214331/1000000)⟩, ⟨areaIndex (1,3,5),false,(40119/50000)⟩, ⟨areaIndex (0,3,4),true,(247367/500000)⟩,
   ⟨areaIndex (1,2,4),true,(120101/1000000)⟩, ⟨areaIndex (3,4,5),true,(84593/250000)⟩, ⟨areaIndex (2,5,8),true,(35789/100000)⟩,
   ⟨areaIndex (2,3,5),true,(496577/1000000)⟩, ⟨areaIndex (1,5,8),true,(77383/200000)⟩, ⟨areaIndex (1,3,5),true,(490141/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 45,[567, 35, 1, 16, 7],⟨areaIndex (1,2,4),false,(248219/500000)⟩⟩, .regular ⟨.polynomial 57,[2, 581, 45, 8, 568],⟨areaIndex (4,5,8),true,(76479/500000)⟩⟩,
   .regular ⟨.polynomial 28,[615, 9, 608, 11, 37],⟨areaIndex (0,3,5),true,(128353/500000)⟩⟩, .regular ⟨.polynomial 28,[48, 38, 609, 12, 10],⟨areaIndex (0,2,5),false,(71309/200000)⟩⟩,
   .regular ⟨.polynomial 29,[617, 2, 610, 12, 39],⟨areaIndex (0,5,8),true,(157061/1000000)⟩⟩, .regular ⟨.polynomial 30,[49, 584, 15, 585, 32],⟨areaIndex (4,5,8),true,(159637/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[22, 35, 13, 59, 6, 615, 43],⟨areaIndex (0,4,7),true,(215647/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 8, 23, 624, 12, 606, 11],⟨areaIndex (0,2,4),true,(220919/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[586, 14, 600, 24, 11, 595, 27],⟨areaIndex (1,3,7),true,(188317/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 596, 14, 39, 58, 34, 576],⟨areaIndex (0,2,7),true,(70691/500000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 40, 11, 35, 21, 597, 577],⟨areaIndex (2,5,7),true,(123057/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 49, 598, 22, 41, 18, 48],⟨areaIndex (1,4,7),true,(72351/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(72351/500000)⟩, ⟨areaIndex (2,5,7),true,(123057/1000000)⟩, ⟨areaIndex (0,2,7),true,(70691/500000)⟩,
   ⟨areaIndex (1,3,7),true,(188317/1000000)⟩, ⟨areaIndex (0,2,4),true,(220919/1000000)⟩, ⟨areaIndex (0,4,7),true,(215647/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(159637/1000000)⟩, ⟨areaIndex (0,5,8),true,(157061/1000000)⟩, ⟨areaIndex (0,2,5),false,(71309/200000)⟩,
   ⟨areaIndex (0,3,5),true,(128353/500000)⟩, ⟨areaIndex (4,5,8),true,(76479/500000)⟩, ⟨areaIndex (1,2,4),false,(248219/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 35,[599, 591, 58, 19, 54, 50, 49],⟨areaIndex (4,7,8),true,(69357/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 592, 619, 15, 626, 593, 48],⟨areaIndex (0,3,8),true,(163013/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 8, 11, 56, 627, 594, 51],⟨areaIndex (0,4,8),true,(1979/8000)⟩⟩, .regular ⟨.polynomial 50,[582, 33, 616, 9, 21, 594, 31],⟨areaIndex (1,5,8),false,(286763/500000)⟩⟩,
   .regular ⟨.polynomial 38,[617, 3, 32, 608, 22, 594, 583],⟨areaIndex (2,7,8),true,(6221/62500)⟩⟩, .regular ⟨.polynomial 58,[39, 626, 8],⟨areaIndex (0,1,3),true,(440931/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 15, 55],⟨areaIndex (0,2,3),false,(761601/1000000)⟩⟩, .regular ⟨.polynomial 60,[9, 628, 44],⟨areaIndex (0,2,3),true,(457793/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 612, 7],⟨areaIndex (1,4,8),true,(11763/31250)⟩⟩, .regular ⟨.polynomial 47,[46, 10, 59],⟨areaIndex (2,3,5),true,(500559/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[609, 5, 9],⟨areaIndex (2,4,8),true,(53/160)⟩⟩, .regular ⟨.polynomial 51,[12, 6, 56],⟨areaIndex (2,5,8),true,(36287/100000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(36287/100000)⟩, ⟨areaIndex (2,4,8),true,(53/160)⟩, ⟨areaIndex (2,3,5),true,(500559/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(11763/31250)⟩, ⟨areaIndex (0,2,3),true,(457793/1000000)⟩, ⟨areaIndex (0,2,3),false,(761601/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(440931/1000000)⟩, ⟨areaIndex (2,7,8),true,(6221/62500)⟩, ⟨areaIndex (1,5,8),false,(286763/500000)⟩,
   ⟨areaIndex (0,4,8),true,(1979/8000)⟩, ⟨areaIndex (0,3,8),true,(163013/1000000)⟩, ⟨areaIndex (4,7,8),true,(69357/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 12,[604, 603, 18],⟨areaIndex (3,4,5),true,(345637/1000000)⟩⟩, .regular ⟨.polynomial 40,[605, 603, 12],⟨areaIndex (3,4,7),true,(162357/500000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (2,3,5),false,(654363/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (3,4,5),false,(499441/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44],⟨areaIndex (2,4,5),false,(75403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[10, 54, 638, 19, 24, 5, 608],⟨areaIndex (5,7,8),true,(72373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[58, 13, 51, 20, 42, 618, 607],⟨areaIndex (3,7,9),true,(25277/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[601, 611, 16, 17, 650, 632, 37],⟨areaIndex (1,2,8),true,(24551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[56, 607, 634, 53, 651, 0, 629],⟨areaIndex (1,2,7),true,(11707/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[600, 7, 21, 24, 650, 30, 639],⟨areaIndex (0,5,7),true,(119487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[601, 614, 13, 37, 651, 31, 640],⟨areaIndex (0,5,8),true,(161901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[602, 615, 14, 38, 36, 10],⟨areaIndex (4,5,8),true,(80371/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(80371/500000)⟩, ⟨areaIndex (0,5,8),true,(161901/1000000)⟩, ⟨areaIndex (0,5,7),true,(119487/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11707/125000)⟩, ⟨areaIndex (1,2,8),true,(24551/250000)⟩, ⟨areaIndex (3,7,9),true,(25277/200000)⟩,
   ⟨areaIndex (5,7,8),true,(72373/500000)⟩, ⟨areaIndex (2,4,5),false,(75403/250000)⟩, ⟨areaIndex (3,4,5),false,(499441/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(654363/1000000)⟩, ⟨areaIndex (3,4,7),true,(162357/500000)⟩, ⟨areaIndex (3,4,5),true,(345637/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[56, 23, 628, 24, 637, 52, 38],⟨areaIndex (2,3,7),true,(45811/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,4, false⟩,[21, 7, 629, 60, 38, 57],⟨areaIndex (1,4,7),false,(295233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[56, 8, 21, 27, 54, 13, 618],⟨areaIndex (3,4,7),true,(164723/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[57, 9, 22, 28, 10, 56],⟨areaIndex (4,5,7),false,(31431/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[12, 4, 619, 620, 607, 41],⟨areaIndex (1,4,8),false,(533933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[13, 5, 620, 621, 57, 19],⟨areaIndex (2,3,8),true,(223253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[14, 6, 621, 622, 15, 13],⟨areaIndex (2,5,8),false,(466831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,4, true⟩,[15, 7, 622, 623, 15],⟨areaIndex (3,4,8),false,(245699/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(245699/1000000)⟩, ⟨areaIndex (2,5,8),false,(466831/1000000)⟩, ⟨areaIndex (2,3,8),true,(223253/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(533933/1000000)⟩, ⟨areaIndex (4,5,7),false,(31431/125000)⟩, ⟨areaIndex (3,4,7),true,(164723/500000)⟩,
   ⟨areaIndex (1,4,7),false,(295233/1000000)⟩, ⟨areaIndex (2,3,7),true,(45811/200000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(440931/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(370733/1000000)⟩, ⟨areaIndex (0,2,3),true,(457793/1000000)⟩, ⟨areaIndex (0,3,5),true,(128353/500000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(163013/1000000)⟩, ⟨areaIndex (0,3,9),true,(12447/40000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(215647/1000000)⟩, ⟨areaIndex (0,4,8),true,(1979/8000)⟩,
   ⟨areaIndex (0,5,7),true,(119487/1000000)⟩, ⟨areaIndex (0,5,8),true,(161901/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(248219/500000)⟩, ⟨areaIndex (1,2,7),true,(11707/125000)⟩, ⟨areaIndex (1,2,8),true,(24551/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(188317/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(295233/1000000)⟩, ⟨areaIndex (1,4,8),true,(11763/31250)⟩, ⟨areaIndex (1,4,8),false,(533933/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(174597/250000)⟩, ⟨areaIndex (2,3,5),false,(654363/1000000)⟩, ⟨areaIndex (2,3,7),true,(45811/200000)⟩,
   ⟨areaIndex (2,3,8),true,(223253/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(53/160)⟩, ⟨areaIndex (2,5,8),false,(466831/1000000)⟩, ⟨areaIndex (3,4,5),true,(345637/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(164723/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(245699/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(25277/200000)⟩, ⟨areaIndex (4,5,7),false,(31431/125000)⟩,
   ⟨areaIndex (4,7,8),true,(69357/500000)⟩]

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
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmmmStage0
