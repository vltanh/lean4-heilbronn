module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmpStage0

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(26172543241979/31400000000000)⟩, ⟨areaIndex (0,1,8),false,(160428189581/200000000000)⟩, ⟨areaIndex (0,1,4),false,(16716544867/20000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 7 1 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 7 3 4 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 3 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 1 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (0,8,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,5,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 8 0 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,1,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,1,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 8 1 3 4 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,7,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (4,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 43],⟨areaIndex (4,7,8),false,(280339/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 43, 13],⟨areaIndex (0,4,7),false,(508189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 36, 21],⟨areaIndex (1,3,8),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 37, 14],⟨areaIndex (1,8,9),false,(522341/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 21, 32, 23, 4],⟨areaIndex (2,3,8),true,(1729/15625)⟩⟩, .regular ⟨.polynomial 5,[58, 26, 52, 43, 10],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 17, 52, 40, 7],⟨areaIndex (0,4,8),true,(7109/31250)⟩⟩, .regular ⟨.polynomial 7,[45, 18, 41, 25, 8],⟨areaIndex (3,4,8),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 20, 50, 28, 6],⟨areaIndex (3,7,9),true,(20423/200000)⟩⟩, .regular ⟨.polynomial 9,[44, 25, 39, 29, 8],⟨areaIndex (1,3,7),true,(123407/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 27, 41, 2, 7],⟨areaIndex (4,5,8),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 53, 22, 62, 44, 54, 7],⟨areaIndex (0,4,7),true,(37959/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(37959/200000)⟩, ⟨areaIndex (4,5,8),true,(103717/1000000)⟩, ⟨areaIndex (1,3,7),true,(123407/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(20423/200000)⟩, ⟨areaIndex (3,4,8),true,(101179/1000000)⟩, ⟨areaIndex (0,4,8),true,(7109/31250)⟩,
   ⟨areaIndex (1,4,5),true,(27689/250000)⟩, ⟨areaIndex (2,3,8),true,(1729/15625)⟩, ⟨areaIndex (1,8,9),false,(522341/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(522341/1000000)⟩, ⟨areaIndex (0,4,7),false,(508189/1000000)⟩, ⟨areaIndex (4,7,8),false,(280339/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 54, 26, 60, 30, 57, 10],⟨areaIndex (3,5,9),true,(59567/500000)⟩⟩, .regular ⟨.polynomial 13,[30, 46, 28, 7, 0, 47, 15],⟨areaIndex (5,8,9),true,(120849/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 1, 25, 51, 47, 31, 14],⟨areaIndex (1,8,9),true,(116823/500000)⟩⟩, .regular ⟨.polynomial 15,[63, 57, 6],⟨areaIndex (0,3,9),true,(57623/200000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 19, 27],⟨areaIndex (0,8,9),false,(559701/1000000)⟩⟩, .regular ⟨.polynomial 17,[18, 2, 28],⟨areaIndex (1,4,8),false,(113539/200000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 42, 10],⟨areaIndex (2,3,4),true,(60967/200000)⟩⟩, .regular ⟨.polynomial 19,[11, 36, 8],⟨areaIndex (3,4,5),true,(37237/125000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 36, 33],⟨areaIndex (3,4,7),true,(287179/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 32, 7],⟨areaIndex (4,5,9),true,(158783/500000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [72, 5] ⟨areaIndex (0,1,9),true,(63177/500000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [73, 5] ⟨areaIndex (0,1,4),true,(62087/500000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(62087/500000)⟩, ⟨areaIndex (0,1,9),true,(63177/500000)⟩, ⟨areaIndex (4,5,9),true,(158783/500000)⟩,
   ⟨areaIndex (3,4,7),true,(287179/1000000)⟩, ⟨areaIndex (3,4,5),true,(37237/125000)⟩, ⟨areaIndex (2,3,4),true,(60967/200000)⟩,
   ⟨areaIndex (1,4,8),false,(113539/200000)⟩, ⟨areaIndex (0,8,9),false,(559701/1000000)⟩, ⟨areaIndex (0,3,9),true,(57623/200000)⟩,
   ⟨areaIndex (1,8,9),true,(116823/500000)⟩, ⟨areaIndex (5,8,9),true,(120849/1000000)⟩, ⟨areaIndex (3,5,9),true,(59567/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [3, 24] ⟨areaIndex (3,5,7),true,(123221/1000000)⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(87763/125000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (2,4,5),false,(139033/200000)⟩⟩, .regular ⟨.polynomial 26,[53],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[37, 18, 76, 79, 72, 59, 45],⟨areaIndex (5,7,8),true,(56323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[36, 59, 72, 80, 13, 65, 44],⟨areaIndex (3,7,9),true,(115621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[34, 0, 72, 78, 77, 10, 8],⟨areaIndex (4,5,7),true,(143737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[34, 43, 73, 19, 85, 71, 70],⟨areaIndex (1,2,7),true,(28163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[35, 43, 73, 25, 40, 38],⟨areaIndex (0,1,8),false,(746919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[36, 44, 74, 26, 9, 34],⟨areaIndex (1,4,8),false,(12581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[35, 45, 19, 68, 11, 37],⟨areaIndex (0,8,9),false,(500937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[36, 46, 20, 69, 29, 13],⟨areaIndex (4,5,8),true,(22117/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(22117/200000)⟩, ⟨areaIndex (0,8,9),false,(500937/1000000)⟩, ⟨areaIndex (1,4,8),false,(12581/25000)⟩,
   ⟨areaIndex (0,1,8),false,(746919/1000000)⟩, ⟨areaIndex (1,2,7),true,(28163/250000)⟩, ⟨areaIndex (4,5,7),true,(143737/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(115621/1000000)⟩, ⟨areaIndex (5,7,8),true,(56323/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(139033/200000)⟩, ⟨areaIndex (2,3,5),false,(87763/125000)⟩, ⟨areaIndex (3,5,7),true,(123221/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[8, 28, 60, 31, 10, 9],⟨areaIndex (2,5,8),false,(37657/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 8, 59, 60, 91, 89, 87],⟨areaIndex (0,1,7),true,(121709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[38, 2, 55, 30, 86, 26, 83],⟨areaIndex (0,7,8),true,(27103/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[39, 3, 56, 31, 77, 76],⟨areaIndex (1,3,8),true,(91281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[40, 4, 57, 32, 21, 68],⟨areaIndex (2,3,8),true,(60297/500000)⟩⟩, .regular ⟨.polynomial 0,[2, 54],⟨areaIndex (0,4,9),true,(354131/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 3, 72],⟨areaIndex (0,1,8),true,(323121/1000000)⟩⟩, .regular ⟨.polynomial 28,[91, 85, 13],⟨areaIndex (0,3,9),true,(301621/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 86, 54],⟨areaIndex (0,8,9),true,(73603/250000)⟩⟩, .regular ⟨.polynomial 30,[13, 80, 70],⟨areaIndex (1,2,4),true,(74663/250000)⟩⟩,
   .regular ⟨.polynomial 31,[78, 76, 17],⟨areaIndex (1,5,8),true,(149323/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 71, 39],⟨areaIndex (2,3,4),true,(314773/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(314773/1000000)⟩, ⟨areaIndex (1,5,8),true,(149323/500000)⟩, ⟨areaIndex (1,2,4),true,(74663/250000)⟩,
   ⟨areaIndex (0,8,9),true,(73603/250000)⟩, ⟨areaIndex (0,3,9),true,(301621/1000000)⟩, ⟨areaIndex (0,1,8),true,(323121/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(354131/500000)⟩, ⟨areaIndex (2,3,8),true,(60297/500000)⟩, ⟨areaIndex (1,3,8),true,(91281/500000)⟩,
   ⟨areaIndex (0,7,8),true,(27103/250000)⟩, ⟨areaIndex (0,1,7),true,(121709/1000000)⟩, ⟨areaIndex (2,5,8),false,(37657/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[73, 71, 17],⟨areaIndex (2,4,5),true,(329737/1000000)⟩⟩, .regular ⟨.polynomial 34,[41, 66, 13],⟨areaIndex (3,4,5),true,(76191/250000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 86, 89, 88, 51],⟨areaIndex (1,2,3),true,(103223/1000000)⟩⟩, .regular ⟨.polynomial 36,[89, 81, 11, 86, 17],⟨areaIndex (1,3,7),true,(16199/100000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 70, 90, 79, 24],⟨areaIndex (1,3,9),true,(102831/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 70, 81, 45, 53],⟨areaIndex (2,3,8),true,(122177/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[30, 4, 101, 92, 59],⟨areaIndex (1,4,5),true,(120609/1000000)⟩⟩, .regular ⟨.polynomial 6,[31, 66, 13, 89, 56],⟨areaIndex (0,4,8),true,(233863/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[105, 6, 103, 84, 29],⟨areaIndex (0,3,5),true,(96417/1000000)⟩⟩, .regular ⟨.polynomial 39,[91, 43, 10, 68, 53],⟨areaIndex (4,5,8),true,(117721/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[92, 100, 69, 20, 91, 19, 54],⟨areaIndex (0,4,7),true,(215383/1000000)⟩⟩, .regular ⟨.polynomial 40,[77, 103, 17, 76, 15, 1, 64],⟨areaIndex (5,8,9),true,(16201/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(16201/125000)⟩, ⟨areaIndex (0,4,7),true,(215383/1000000)⟩, ⟨areaIndex (4,5,8),true,(117721/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(96417/1000000)⟩, ⟨areaIndex (0,4,8),true,(233863/1000000)⟩, ⟨areaIndex (1,4,5),true,(120609/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(122177/1000000)⟩, ⟨areaIndex (1,3,9),true,(102831/1000000)⟩, ⟨areaIndex (1,3,7),true,(16199/100000)⟩,
   ⟨areaIndex (1,2,3),true,(103223/1000000)⟩, ⟨areaIndex (3,4,5),true,(76191/250000)⟩, ⟨areaIndex (2,4,5),true,(329737/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[22, 108, 8],⟨areaIndex (0,1,3),true,(376699/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 85, 53],⟨areaIndex (2,3,4),true,(79089/250000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 79, 4],⟨areaIndex (3,4,5),true,(3119/10000)⟩⟩, .regular ⟨.polynomial 21,[5, 74, 3],⟨areaIndex (4,5,9),true,(340329/1000000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 29] ⟨areaIndex (0,1,9),true,(5153/31250)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 31] ⟨areaIndex (0,1,4),true,(164169/1000000)⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,5),false,(6881/10000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(170911/250000)⟩⟩,
   .regular ⟨.polynomial 26,[19],⟨areaIndex (2,3,4),false,(670263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[78, 17, 117, 31, 113, 22, 86],⟨areaIndex (5,7,8),true,(114721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[37, 100, 31, 32, 26, 17, 85],⟨areaIndex (3,7,9),true,(60201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[74, 83, 113, 12, 125, 25, 110],⟨areaIndex (1,2,7),true,(114729/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114729/1000000)⟩, ⟨areaIndex (3,7,9),true,(60201/500000)⟩, ⟨areaIndex (5,7,8),true,(114721/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(670263/1000000)⟩, ⟨areaIndex (2,4,5),false,(170911/250000)⟩, ⟨areaIndex (2,3,5),false,(6881/10000)⟩,
   ⟨areaIndex (0,1,4),true,(164169/1000000)⟩, ⟨areaIndex (0,1,9),true,(5153/31250)⟩, ⟨areaIndex (4,5,9),true,(340329/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(3119/10000)⟩, ⟨areaIndex (2,3,4),true,(79089/250000)⟩, ⟨areaIndex (0,1,3),true,(376699/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[75, 83, 27, 16, 80, 78],⟨areaIndex (0,1,8),false,(373451/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[76, 84, 28, 17, 7, 74],⟨areaIndex (1,4,8),false,(241677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[77, 85, 29, 18, 9, 107],⟨areaIndex (1,8,9),true,(62389/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[40, 85, 117, 36, 122, 17, 11],⟨areaIndex (4,5,7),true,(37779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[78, 55, 111, 24, 128, 19, 123],⟨areaIndex (0,5,7),true,(18671/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[79, 69, 111, 37, 129, 20, 124],⟨areaIndex (0,5,8),true,(18813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 91, 108, 113, 116, 38],⟨areaIndex (1,3,7),true,(33731/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 92, 109, 114, 28, 17, 25],⟨areaIndex (2,3,7),true,(147877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[81, 91, 5, 114, 15, 83],⟨areaIndex (0,8,9),false,(496929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[82, 92, 6, 115, 26, 17],⟨areaIndex (4,5,8),true,(118711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 57, 105, 2, 136, 21, 134],⟨areaIndex (0,1,7),true,(131343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[83, 1, 100, 75, 131, 24, 6],⟨areaIndex (0,7,8),true,(28137/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(28137/250000)⟩, ⟨areaIndex (0,1,7),true,(131343/1000000)⟩, ⟨areaIndex (4,5,8),true,(118711/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(496929/1000000)⟩, ⟨areaIndex (2,3,7),true,(147877/1000000)⟩, ⟨areaIndex (1,3,7),true,(33731/200000)⟩,
   ⟨areaIndex (0,5,8),true,(18813/200000)⟩, ⟨areaIndex (0,5,7),true,(18671/200000)⟩, ⟨areaIndex (4,5,7),true,(37779/250000)⟩,
   ⟨areaIndex (1,8,9),true,(62389/250000)⟩, ⟨areaIndex (1,4,8),false,(241677/500000)⟩, ⟨areaIndex (0,1,8),false,(373451/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[84, 2, 101, 76, 22, 112],⟨areaIndex (2,3,8),true,(122429/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 98],⟨areaIndex (0,4,9),true,(356199/500000)⟩⟩,
   .regular ⟨.polynomial 0,[89, 2],⟨areaIndex (4,7,8),false,(260791/1000000)⟩⟩, .regular ⟨.polynomial 42,[4, 135, 8],⟨areaIndex (0,1,3),true,(196499/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 4, 118],⟨areaIndex (0,1,8),true,(336891/1000000)⟩⟩, .regular ⟨.polynomial 28,[137, 131, 18],⟨areaIndex (0,3,9),true,(153201/500000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 125, 115],⟨areaIndex (1,2,4),true,(300729/1000000)⟩⟩, .regular ⟨.polynomial 31,[123, 121, 21],⟨areaIndex (1,5,8),true,(300721/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 116, 84],⟨areaIndex (2,3,4),true,(4947/15625)⟩⟩, .regular ⟨.polynomial 33,[118, 116, 17],⟨areaIndex (2,4,5),true,(84279/250000)⟩⟩,
   .regular ⟨.polynomial 34,[86, 111, 12],⟨areaIndex (3,4,5),true,(31289/100000)⟩⟩, .regular ⟨.polynomial 43,[13, 106, 35],⟨areaIndex (4,5,9),true,(341319/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(341319/1000000)⟩, ⟨areaIndex (3,4,5),true,(31289/100000)⟩, ⟨areaIndex (2,4,5),true,(84279/250000)⟩,
   ⟨areaIndex (2,3,4),true,(4947/15625)⟩, ⟨areaIndex (1,5,8),true,(300721/1000000)⟩, ⟨areaIndex (1,2,4),true,(300729/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(153201/500000)⟩, ⟨areaIndex (0,1,8),true,(336891/1000000)⟩, ⟨areaIndex (0,1,3),true,(196499/500000)⟩,
   ⟨areaIndex (4,7,8),false,(260791/1000000)⟩, ⟨areaIndex (0,4,9),true,(356199/500000)⟩, ⟨areaIndex (2,3,8),true,(122429/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[5, 43, 135, 134, 97],⟨areaIndex (1,2,3),true,(13343/125000)⟩⟩, .regular ⟨.polynomial 37,[0, 115, 135, 124, 28],⟨areaIndex (1,3,9),true,(1736/15625)⟩⟩,
   .regular ⟨.polynomial 4,[5, 115, 126, 90, 98],⟨areaIndex (2,3,8),true,(122469/1000000)⟩⟩, .regular ⟨.polynomial 44,[33, 3, 146, 132, 102],⟨areaIndex (1,4,5),true,(34247/250000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 111, 14, 134, 101],⟨areaIndex (0,4,8),true,(14957/62500)⟩⟩, .regular ⟨.polynomial 38,[150, 6, 148, 129, 33],⟨areaIndex (0,3,5),true,(99147/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[137, 32, 132, 26, 15],⟨areaIndex (1,5,7),true,(94799/1000000)⟩⟩, .regular ⟨.polynomial 39,[137, 43, 11, 114, 99],⟨areaIndex (4,5,8),true,(122769/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[138, 146, 115, 21, 137, 20, 100],⟨areaIndex (0,4,7),true,(111297/500000)⟩⟩, .regular ⟨.polynomial 40,[123, 27, 19, 122, 15, 1, 110],⟨areaIndex (5,8,9),true,(132663/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[124, 136, 139, 122, 8, 119, 108],⟨areaIndex (7,8,9),true,(93391/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 149, 0],⟨areaIndex (0,8,9),true,(298939/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(298939/1000000)⟩, ⟨areaIndex (7,8,9),true,(93391/1000000)⟩, ⟨areaIndex (5,8,9),true,(132663/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(111297/500000)⟩, ⟨areaIndex (4,5,8),true,(122769/1000000)⟩, ⟨areaIndex (1,5,7),true,(94799/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(99147/1000000)⟩, ⟨areaIndex (0,4,8),true,(14957/62500)⟩, ⟨areaIndex (1,4,5),true,(34247/250000)⟩,
   ⟨areaIndex (2,3,8),true,(122469/1000000)⟩, ⟨areaIndex (1,3,9),true,(1736/15625)⟩, ⟨areaIndex (1,2,3),true,(13343/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[5, 138, 38],⟨areaIndex (1,5,8),true,(7563/25000)⟩⟩, .regular ⟨.polynomial 18,[10, 133, 101],⟨areaIndex (2,3,4),true,(39581/125000)⟩⟩,
   .regular ⟨.polynomial 19,[102, 127, 6],⟨areaIndex (3,4,5),true,(79237/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 122, 5],⟨areaIndex (4,5,9),true,(21777/62500)⟩⟩,
   .regular ⟨.polynomial 49,[125, 123, 5],⟨areaIndex (4,7,9),true,(279391/1000000)⟩⟩, .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [24, 32] ⟨areaIndex (0,1,9),true,(173243/1000000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 40] ⟨areaIndex (0,1,4),true,(88857/500000)⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,5),false,(170763/250000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(85419/125000)⟩⟩, .regular ⟨.polynomial 26,[23],⟨areaIndex (2,3,4),false,(165721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[127, 39, 166, 35, 40, 9, 135],⟨areaIndex (5,7,8),true,(57667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[46, 149, 35, 36, 29, 21, 134],⟨areaIndex (3,7,9),true,(122299/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(122299/1000000)⟩, ⟨areaIndex (5,7,8),true,(57667/500000)⟩, ⟨areaIndex (2,3,4),false,(165721/250000)⟩,
   ⟨areaIndex (2,4,5),false,(85419/125000)⟩, ⟨areaIndex (2,3,5),false,(170763/250000)⟩, ⟨areaIndex (0,1,4),true,(88857/500000)⟩,
   ⟨areaIndex (0,1,9),true,(173243/1000000)⟩, ⟨areaIndex (4,7,9),true,(279391/1000000)⟩, ⟨areaIndex (4,5,9),true,(21777/62500)⟩,
   ⟨areaIndex (3,4,5),true,(79237/250000)⟩, ⟨areaIndex (2,3,4),true,(39581/125000)⟩, ⟨areaIndex (1,5,8),true,(7563/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[123, 7, 162, 15, 174, 29, 159],⟨areaIndex (1,2,7),true,(28737/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[124, 132, 13, 20, 129, 127],⟨areaIndex (0,1,8),false,(93361/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[125, 133, 14, 21, 7, 123],⟨areaIndex (1,4,8),false,(119331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[126, 134, 15, 22, 9, 156],⟨areaIndex (1,8,9),true,(31751/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[43, 17, 166, 40, 171, 20, 12],⟨areaIndex (4,5,7),true,(156423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[127, 104, 160, 46, 177, 23, 172],⟨areaIndex (0,5,7),true,(93639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[128, 118, 160, 86, 178, 24, 173],⟨areaIndex (0,5,8),true,(94917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 140, 157, 162, 165, 87],⟨areaIndex (1,3,7),true,(85393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 141, 158, 163, 31, 18, 29],⟨areaIndex (2,3,7),true,(9419/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[130, 140, 5, 163, 15, 132],⟨areaIndex (0,8,9),false,(496061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[131, 141, 6, 164, 30, 18],⟨areaIndex (4,5,8),true,(61471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 106, 154, 2, 185, 43, 183],⟨areaIndex (0,1,7),true,(26769/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(26769/200000)⟩, ⟨areaIndex (4,5,8),true,(61471/500000)⟩, ⟨areaIndex (0,8,9),false,(496061/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(9419/62500)⟩, ⟨areaIndex (1,3,7),true,(85393/500000)⟩, ⟨areaIndex (0,5,8),true,(94917/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(93639/1000000)⟩, ⟨areaIndex (4,5,7),true,(156423/1000000)⟩, ⟨areaIndex (1,8,9),true,(31751/125000)⟩,
   ⟨areaIndex (1,4,8),false,(119331/250000)⟩, ⟨areaIndex (0,1,8),false,(93361/125000)⟩, ⟨areaIndex (1,2,7),true,(28737/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[132, 1, 149, 124, 180, 27, 6],⟨areaIndex (0,7,8),true,(56873/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[133, 2, 150, 125, 23, 161],⟨areaIndex (2,3,8),true,(4899/40000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 147],⟨areaIndex (0,4,9),true,(178399/250000)⟩⟩, .regular ⟨.polynomial 0,[138, 2],⟨areaIndex (4,7,8),false,(259593/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 184, 8],⟨areaIndex (0,1,3),true,(397631/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 4, 167],⟨areaIndex (0,1,8),true,(340591/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[186, 180, 18],⟨areaIndex (0,3,9),true,(308299/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 174, 164],⟨areaIndex (1,2,4),true,(75237/250000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 170, 21],⟨areaIndex (1,5,8),true,(303133/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 165, 133],⟨areaIndex (2,3,4),true,(158327/500000)⟩⟩,
   .regular ⟨.polynomial 33,[167, 165, 17],⟨areaIndex (2,4,5),true,(342423/1000000)⟩⟩, .regular ⟨.polynomial 34,[135, 160, 12],⟨areaIndex (3,4,5),true,(317121/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(317121/1000000)⟩, ⟨areaIndex (2,4,5),true,(342423/1000000)⟩, ⟨areaIndex (2,3,4),true,(158327/500000)⟩,
   ⟨areaIndex (1,5,8),true,(303133/1000000)⟩, ⟨areaIndex (1,2,4),true,(75237/250000)⟩, ⟨areaIndex (0,3,9),true,(308299/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(340591/1000000)⟩, ⟨areaIndex (0,1,3),true,(397631/1000000)⟩, ⟨areaIndex (4,7,8),false,(259593/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(178399/250000)⟩, ⟨areaIndex (2,3,8),true,(4899/40000)⟩, ⟨areaIndex (0,7,8),true,(56873/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[4, 46, 183, 182, 145],⟨areaIndex (1,2,3),true,(109553/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 163, 183, 172, 27],⟨areaIndex (1,3,9),true,(22547/200000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 163, 174, 138, 146],⟨areaIndex (2,3,8),true,(30619/250000)⟩⟩, .regular ⟨.polynomial 6,[32, 158, 12, 181, 148],⟨areaIndex (0,4,8),true,(120547/500000)⟩⟩,
   .regular ⟨.polynomial 38,[197, 4, 195, 176, 31],⟨areaIndex (0,3,5),true,(19953/200000)⟩⟩, .regular ⟨.polynomial 45,[184, 30, 179, 24, 13],⟨areaIndex (1,5,7),true,(97357/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[184, 44, 9, 161, 146],⟨areaIndex (4,5,8),true,(12483/100000)⟩⟩, .regular ⟨.polynomial 11,[185, 193, 162, 19, 184, 18, 147],⟨areaIndex (0,4,7),true,(224631/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[170, 25, 17, 169, 13, 1, 157],⟨areaIndex (5,8,9),true,(13391/100000)⟩⟩, .regular ⟨.polynomial 46,[171, 183, 186, 169, 7, 166, 155],⟨areaIndex (7,8,9),true,(2339/25000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 196, 0],⟨areaIndex (0,8,9),true,(150153/500000)⟩⟩, .regular ⟨.polynomial 48,[5, 185, 36],⟨areaIndex (1,5,8),true,(305691/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(305691/1000000)⟩, ⟨areaIndex (0,8,9),true,(150153/500000)⟩, ⟨areaIndex (7,8,9),true,(2339/25000)⟩,
   ⟨areaIndex (5,8,9),true,(13391/100000)⟩, ⟨areaIndex (0,4,7),true,(224631/1000000)⟩, ⟨areaIndex (4,5,8),true,(12483/100000)⟩,
   ⟨areaIndex (1,5,7),true,(97357/1000000)⟩, ⟨areaIndex (0,3,5),true,(19953/200000)⟩, ⟨areaIndex (0,4,8),true,(120547/500000)⟩,
   ⟨areaIndex (2,3,8),true,(30619/250000)⟩, ⟨areaIndex (1,3,9),true,(22547/200000)⟩, ⟨areaIndex (1,2,3),true,(109553/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[9, 180, 148],⟨areaIndex (2,3,4),true,(63331/200000)⟩⟩, .regular ⟨.polynomial 19,[149, 174, 6],⟨areaIndex (3,4,5),true,(319009/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 169, 5],⟨areaIndex (4,5,9),true,(17587/50000)⟩⟩, .regular ⟨.polynomial 49,[172, 170, 5],⟨areaIndex (4,7,9),true,(6989/25000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [22, 30] ⟨areaIndex (0,1,9),true,(35087/200000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 38] ⟨areaIndex (0,1,4),true,(181673/1000000)⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,5),false,(680991/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(136669/200000)⟩⟩,
   .regular ⟨.polynomial 26,[21],⟨areaIndex (2,3,4),false,(657577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[174, 37, 213, 33, 38, 9, 182],⟨areaIndex (5,7,8),true,(115837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[44, 196, 33, 34, 27, 20, 181],⟨areaIndex (3,7,9),true,(122813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[170, 7, 209, 15, 221, 27, 206],⟨areaIndex (1,2,7),true,(114971/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114971/1000000)⟩, ⟨areaIndex (3,7,9),true,(122813/1000000)⟩, ⟨areaIndex (5,7,8),true,(115837/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(657577/1000000)⟩, ⟨areaIndex (2,4,5),false,(136669/200000)⟩, ⟨areaIndex (2,3,5),false,(680991/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(181673/1000000)⟩, ⟨areaIndex (0,1,9),true,(35087/200000)⟩, ⟨areaIndex (4,7,9),true,(6989/25000)⟩,
   ⟨areaIndex (4,5,9),true,(17587/50000)⟩, ⟨areaIndex (3,4,5),true,(319009/1000000)⟩, ⟨areaIndex (2,3,4),true,(63331/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[171, 179, 13, 20, 176, 174],⟨areaIndex (0,1,8),false,(746883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[172, 180, 14, 21, 7, 170],⟨areaIndex (1,4,8),false,(118879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[173, 181, 15, 22, 9, 203],⟨areaIndex (1,8,9),true,(255317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[41, 17, 213, 38, 218, 20, 12],⟨areaIndex (4,5,7),true,(19787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[174, 151, 207, 44, 224, 23, 219],⟨areaIndex (0,5,7),true,(93703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[175, 165, 207, 133, 225, 24, 220],⟨areaIndex (0,5,8),true,(9511/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 187, 204, 209, 212, 134],⟨areaIndex (1,3,7),true,(34287/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 188, 205, 210, 30, 18, 28],⟨areaIndex (2,3,7),true,(19073/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[177, 187, 5, 210, 15, 179],⟨areaIndex (0,8,9),false,(495833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 152, 200, 1, 231, 40, 229],⟨areaIndex (0,1,7),true,(67301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[178, 27, 195, 170, 226, 26, 5],⟨areaIndex (0,7,8),true,(114081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[179, 28, 196, 171, 22, 207],⟨areaIndex (2,3,8),true,(122477/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(122477/1000000)⟩, ⟨areaIndex (0,7,8),true,(114081/1000000)⟩, ⟨areaIndex (0,1,7),true,(67301/500000)⟩,
   ⟨areaIndex (0,8,9),false,(495833/1000000)⟩, ⟨areaIndex (2,3,7),true,(19073/125000)⟩, ⟨areaIndex (1,3,7),true,(34287/200000)⟩,
   ⟨areaIndex (0,5,8),true,(9511/100000)⟩, ⟨areaIndex (0,5,7),true,(93703/1000000)⟩, ⟨areaIndex (4,5,7),true,(19787/125000)⟩,
   ⟨areaIndex (1,8,9),true,(255317/1000000)⟩, ⟨areaIndex (1,4,8),false,(118879/250000)⟩, ⟨areaIndex (0,1,8),false,(746883/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 0,[1, 193],⟨areaIndex (0,4,9),true,(713931/1000000)⟩⟩, .regular ⟨.polynomial 0,[184, 2],⟨areaIndex (4,7,8),false,(129629/500000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 230, 7],⟨areaIndex (0,1,3),true,(399037/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 4, 213],⟨areaIndex (0,1,8),true,(341683/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[232, 226, 17],⟨areaIndex (0,3,9),true,(308813/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 220, 210],⟨areaIndex (1,2,4),true,(300971/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 216, 20],⟨areaIndex (1,5,8),true,(153097/500000)⟩⟩, .regular ⟨.polynomial 32,[7, 211, 179],⟨areaIndex (2,3,4),true,(19791/62500)⟩⟩,
   .regular ⟨.polynomial 33,[213, 211, 16],⟨areaIndex (2,4,5),true,(43037/125000)⟩⟩, .regular ⟨.polynomial 35,[3, 43, 228, 227, 190],⟨areaIndex (1,2,3),true,(22021/200000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 208, 228, 217, 25],⟨areaIndex (1,3,9),true,(113723/1000000)⟩⟩, .regular ⟨.polynomial 6,[29, 202, 10, 225, 192],⟨areaIndex (0,4,8),true,(24161/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(24161/100000)⟩, ⟨areaIndex (1,3,9),true,(113723/1000000)⟩, ⟨areaIndex (1,2,3),true,(22021/200000)⟩,
   ⟨areaIndex (2,4,5),true,(43037/125000)⟩, ⟨areaIndex (2,3,4),true,(19791/62500)⟩, ⟨areaIndex (1,5,8),true,(153097/500000)⟩,
   ⟨areaIndex (1,2,4),true,(300971/1000000)⟩, ⟨areaIndex (0,3,9),true,(308813/1000000)⟩, ⟨areaIndex (0,1,8),true,(341683/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(399037/1000000)⟩, ⟨areaIndex (4,7,8),false,(129629/500000)⟩, ⟨areaIndex (0,4,9),true,(713931/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[241, 34, 239, 220, 28],⟨areaIndex (0,3,5),true,(100023/1000000)⟩⟩, .regular ⟨.polynomial 45,[228, 27, 223, 21, 11],⟨areaIndex (1,5,7),true,(19667/200000)⟩⟩,
   .regular ⟨.polynomial 39,[228, 41, 7, 205, 190],⟨areaIndex (4,5,8),true,(63021/500000)⟩⟩, .regular ⟨.polynomial 11,[229, 237, 206, 17, 228, 16, 191],⟨areaIndex (0,4,7),true,(225211/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[214, 22, 15, 213, 11, 1, 201],⟨areaIndex (5,8,9),true,(33621/250000)⟩⟩, .regular ⟨.polynomial 46,[215, 227, 230, 213, 6, 210, 199],⟨areaIndex (7,8,9),true,(93663/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 240, 0],⟨areaIndex (0,8,9),true,(37593/125000)⟩⟩, .regular ⟨.polynomial 48,[5, 229, 33],⟨areaIndex (1,5,8),true,(76793/250000)⟩⟩,
   .regular ⟨.polynomial 19,[192, 217, 5],⟨areaIndex (3,4,5),true,(320221/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 212, 4],⟨areaIndex (4,5,9),true,(176763/500000)⟩⟩,
   .regular ⟨.polynomial 49,[215, 213, 4],⟨areaIndex (4,7,9),true,(279663/1000000)⟩⟩, .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 26] ⟨areaIndex (0,1,9),true,(88037/500000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(88037/500000)⟩, ⟨areaIndex (4,7,9),true,(279663/1000000)⟩, ⟨areaIndex (4,5,9),true,(176763/500000)⟩,
   ⟨areaIndex (3,4,5),true,(320221/1000000)⟩, ⟨areaIndex (1,5,8),true,(76793/250000)⟩, ⟨areaIndex (0,8,9),true,(37593/125000)⟩,
   ⟨areaIndex (7,8,9),true,(93663/1000000)⟩, ⟨areaIndex (5,8,9),true,(33621/250000)⟩, ⟨areaIndex (0,4,7),true,(225211/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(63021/500000)⟩, ⟨areaIndex (1,5,7),true,(19667/200000)⟩, ⟨areaIndex (0,3,5),true,(100023/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 34] ⟨areaIndex (0,1,4),true,(9143/50000)⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,5),false,(679779/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18],⟨areaIndex (2,4,5),false,(42709/62500)⟩⟩, .regular ⟨.polynomial 26,[18],⟨areaIndex (2,3,4),false,(81963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[217, 33, 256, 30, 34, 8, 225],⟨areaIndex (5,7,8),true,(1813/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[40, 239, 30, 31, 24, 18, 224],⟨areaIndex (3,7,9),true,(123037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[213, 7, 252, 14, 264, 24, 249],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[214, 222, 12, 19, 219, 217],⟨areaIndex (0,1,8),false,(373441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[215, 223, 13, 20, 7, 213],⟨areaIndex (1,4,8),false,(237473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[216, 224, 14, 21, 9, 246],⟨areaIndex (1,8,9),true,(25573/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[37, 16, 256, 35, 261, 19, 12],⟨areaIndex (4,5,7),true,(159139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[217, 194, 250, 40, 267, 22, 262],⟨areaIndex (0,5,7),true,(9373/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(9373/100000)⟩, ⟨areaIndex (4,5,7),true,(159139/1000000)⟩, ⟨areaIndex (1,8,9),true,(25573/100000)⟩,
   ⟨areaIndex (1,4,8),false,(237473/500000)⟩, ⟨areaIndex (0,1,8),false,(373441/500000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩,
   ⟨areaIndex (3,7,9),true,(123037/1000000)⟩, ⟨areaIndex (5,7,8),true,(1813/15625)⟩, ⟨areaIndex (2,3,4),false,(81963/125000)⟩,
   ⟨areaIndex (2,4,5),false,(42709/62500)⟩, ⟨areaIndex (2,3,5),false,(679779/1000000)⟩, ⟨areaIndex (0,1,4),true,(9143/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[218, 208, 250, 176, 268, 23, 263],⟨areaIndex (0,5,8),true,(9519/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 230, 247, 252, 255, 177],⟨areaIndex (1,3,7),true,(171641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 231, 248, 253, 28, 30, 38],⟨areaIndex (2,3,7),true,(38243/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[220, 230, 5, 253, 15, 222],⟨areaIndex (0,8,9),false,(247883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 195, 243, 1, 274, 37, 272],⟨areaIndex (0,1,7),true,(33717/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[221, 26, 238, 213, 269, 25, 5],⟨areaIndex (0,7,8),true,(57089/500000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 235],⟨areaIndex (0,4,9),true,(178507/250000)⟩⟩, .regular ⟨.polynomial 0,[226, 1],⟨areaIndex (4,7,8),false,(259161/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 272, 6],⟨areaIndex (0,1,3),true,(399509/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 3, 255],⟨areaIndex (0,1,8),true,(171023/500000)⟩⟩,
   .regular ⟨.polynomial 28,[274, 268, 16],⟨areaIndex (0,3,9),true,(309037/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 262, 252],⟨areaIndex (1,2,4),true,(150487/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(150487/500000)⟩, ⟨areaIndex (0,3,9),true,(309037/1000000)⟩, ⟨areaIndex (0,1,8),true,(171023/500000)⟩,
   ⟨areaIndex (0,1,3),true,(399509/1000000)⟩, ⟨areaIndex (4,7,8),false,(259161/1000000)⟩, ⟨areaIndex (0,4,9),true,(178507/250000)⟩,
   ⟨areaIndex (0,7,8),true,(57089/500000)⟩, ⟨areaIndex (0,1,7),true,(33717/250000)⟩, ⟨areaIndex (0,8,9),false,(247883/500000)⟩,
   ⟨areaIndex (2,3,7),true,(38243/250000)⟩, ⟨areaIndex (1,3,7),true,(171641/1000000)⟩, ⟨areaIndex (0,5,8),true,(9519/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[34, 258, 19],⟨areaIndex (1,5,8),true,(307367/1000000)⟩⟩, .regular ⟨.polynomial 33,[254, 252, 14],⟨areaIndex (2,4,5),true,(345139/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 39, 269, 268, 231],⟨areaIndex (1,2,3),true,(55219/500000)⟩⟩, .regular ⟨.polynomial 37,[0, 249, 269, 258, 23],⟨areaIndex (1,3,9),true,(22819/200000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 243, 9, 266, 233],⟨areaIndex (0,4,8),true,(60441/250000)⟩⟩, .regular ⟨.polynomial 38,[282, 32, 280, 261, 26],⟨areaIndex (0,3,5),true,(25047/250000)⟩⟩,
   .regular ⟨.polynomial 45,[269, 25, 264, 19, 10],⟨areaIndex (1,5,7),true,(19749/200000)⟩⟩, .regular ⟨.polynomial 39,[269, 38, 6, 246, 231],⟨areaIndex (4,5,8),true,(126557/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[270, 278, 247, 15, 269, 14, 232],⟨areaIndex (0,4,7),true,(225387/1000000)⟩⟩, .regular ⟨.polynomial 40,[255, 20, 14, 254, 10, 1, 242],⟨areaIndex (5,8,9),true,(5389/40000)⟩⟩,
   .regular ⟨.polynomial 46,[256, 268, 271, 254, 6, 251, 240],⟨areaIndex (7,8,9),true,(46851/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 281, 0],⟨areaIndex (0,8,9),true,(3761/12500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(3761/12500)⟩, ⟨areaIndex (7,8,9),true,(46851/500000)⟩, ⟨areaIndex (5,8,9),true,(5389/40000)⟩,
   ⟨areaIndex (0,4,7),true,(225387/1000000)⟩, ⟨areaIndex (4,5,8),true,(126557/1000000)⟩, ⟨areaIndex (1,5,7),true,(19749/200000)⟩,
   ⟨areaIndex (0,3,5),true,(25047/250000)⟩, ⟨areaIndex (0,4,8),true,(60441/250000)⟩, ⟨areaIndex (1,3,9),true,(22819/200000)⟩,
   ⟨areaIndex (1,2,3),true,(55219/500000)⟩, ⟨areaIndex (2,4,5),true,(345139/1000000)⟩, ⟨areaIndex (1,5,8),true,(307367/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[5, 270, 31],⟨areaIndex (1,5,8),true,(307777/1000000)⟩⟩, .regular ⟨.polynomial 19,[233, 258, 5],⟨areaIndex (3,4,5),true,(10023/31250)⟩⟩,
   .regular ⟨.polynomial 21,[6, 253, 4],⟨areaIndex (4,5,9),true,(177141/500000)⟩⟩, .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [17, 23] ⟨areaIndex (0,1,9),true,(176283/1000000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [18, 31] ⟨areaIndex (0,1,4),true,(36649/200000)⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,5),false,(21227/31250)⟩⟩,
   .regular ⟨.polynomial 26,[16],⟨areaIndex (2,3,4),false,(654861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[256, 29, 295, 26, 30, 6, 264],⟨areaIndex (5,7,8),true,(7257/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[36, 278, 26, 27, 21, 16, 263],⟨areaIndex (3,7,9),true,(197/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[252, 260, 9, 16, 257, 255],⟨areaIndex (0,1,8),false,(746881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[253, 261, 10, 17, 5, 251],⟨areaIndex (1,4,8),false,(474767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[254, 262, 11, 18, 7, 284],⟨areaIndex (1,8,9),true,(255859/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(255859/1000000)⟩, ⟨areaIndex (1,4,8),false,(474767/1000000)⟩, ⟨areaIndex (0,1,8),false,(746881/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(197/1600)⟩, ⟨areaIndex (5,7,8),true,(7257/62500)⟩, ⟨areaIndex (2,3,4),false,(654861/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(21227/31250)⟩, ⟨areaIndex (0,1,4),true,(36649/200000)⟩, ⟨areaIndex (0,1,9),true,(176283/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(177141/500000)⟩, ⟨areaIndex (3,4,5),true,(10023/31250)⟩, ⟨areaIndex (1,5,8),true,(307777/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[32, 13, 294, 30, 299, 16, 9],⟨areaIndex (4,5,7),true,(159469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[255, 232, 288, 35, 305, 19, 300],⟨areaIndex (0,5,7),true,(93747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[256, 246, 288, 214, 306, 20, 301],⟨areaIndex (0,5,8),true,(47621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 268, 285, 290, 293, 215],⟨areaIndex (1,3,7),true,(34341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 269, 286, 291, 25, 68, 76],⟨areaIndex (2,3,7),true,(153191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[258, 268, 5, 291, 13, 260],⟨areaIndex (0,8,9),false,(99149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 233, 281, 1, 312, 33, 310],⟨areaIndex (0,1,7),true,(26993/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[259, 23, 276, 251, 307, 22, 5],⟨areaIndex (0,7,8),true,(114209/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 273],⟨areaIndex (0,4,9),true,(714059/1000000)⟩⟩, .regular ⟨.polynomial 0,[264, 1],⟨areaIndex (4,7,8),false,(25913/100000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 310, 6],⟨areaIndex (0,1,3),true,(39967/100000)⟩⟩, .regular ⟨.polynomial 27,[4, 3, 293],⟨areaIndex (0,1,8),true,(171087/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(171087/500000)⟩, ⟨areaIndex (0,1,3),true,(39967/100000)⟩, ⟨areaIndex (4,7,8),false,(25913/100000)⟩,
   ⟨areaIndex (0,4,9),true,(714059/1000000)⟩, ⟨areaIndex (0,7,8),true,(114209/1000000)⟩, ⟨areaIndex (0,1,7),true,(26993/200000)⟩,
   ⟨areaIndex (0,8,9),false,(99149/200000)⟩, ⟨areaIndex (2,3,7),true,(153191/1000000)⟩, ⟨areaIndex (1,3,7),true,(34341/200000)⟩,
   ⟨areaIndex (0,5,8),true,(47621/500000)⟩, ⟨areaIndex (0,5,7),true,(93747/1000000)⟩, ⟨areaIndex (4,5,7),true,(159469/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[312, 306, 15],⟨areaIndex (0,3,9),true,(2473/8000)⟩⟩, .regular ⟨.polynomial 31,[30, 295, 17],⟨areaIndex (1,5,8),true,(307857/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[291, 289, 13],⟨areaIndex (2,4,5),true,(345469/1000000)⟩⟩, .regular ⟨.polynomial 35,[39, 35, 306, 305, 268],⟨areaIndex (1,2,3),true,(110563/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 286, 306, 295, 21],⟨areaIndex (1,3,9),true,(114259/1000000)⟩⟩, .regular ⟨.polynomial 6,[24, 280, 8, 303, 270],⟨areaIndex (0,4,8),true,(120907/500000)⟩⟩,
   .regular ⟨.polynomial 38,[319, 28, 317, 298, 63],⟨areaIndex (0,3,5),true,(50129/500000)⟩⟩, .regular ⟨.polynomial 45,[306, 23, 301, 18, 9],⟨areaIndex (1,5,7),true,(12363/125000)⟩⟩,
   .regular ⟨.polynomial 39,[306, 34, 6, 283, 268],⟨areaIndex (4,5,8),true,(126773/1000000)⟩⟩, .regular ⟨.polynomial 11,[307, 315, 284, 14, 306, 13, 269],⟨areaIndex (0,4,7),true,(112723/500000)⟩⟩,
   .regular ⟨.polynomial 40,[292, 19, 13, 291, 9, 1, 279],⟨areaIndex (5,8,9),true,(5393/40000)⟩⟩, .regular ⟨.polynomial 46,[293, 305, 308, 291, 6, 288, 277],⟨areaIndex (7,8,9),true,(93719/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(93719/1000000)⟩, ⟨areaIndex (5,8,9),true,(5393/40000)⟩, ⟨areaIndex (0,4,7),true,(112723/500000)⟩,
   ⟨areaIndex (4,5,8),true,(126773/1000000)⟩, ⟨areaIndex (1,5,7),true,(12363/125000)⟩, ⟨areaIndex (0,3,5),true,(50129/500000)⟩,
   ⟨areaIndex (0,4,8),true,(120907/500000)⟩, ⟨areaIndex (1,3,9),true,(114259/1000000)⟩, ⟨areaIndex (1,2,3),true,(110563/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(345469/1000000)⟩, ⟨areaIndex (1,5,8),true,(307857/1000000)⟩, ⟨areaIndex (0,3,9),true,(2473/8000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 47,[16, 318, 0],⟨areaIndex (0,8,9),true,(4702/15625)⟩⟩, .regular ⟨.polynomial 48,[5, 307, 29],⟨areaIndex (1,5,8),true,(19251/62500)⟩⟩,
   .regular ⟨.polynomial 19,[270, 295, 5],⟨areaIndex (3,4,5),true,(40119/125000)⟩⟩, .regular ⟨.polynomial 21,[6, 290, 4],⟨areaIndex (4,5,9),true,(177299/500000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [16, 22] ⟨areaIndex (0,1,9),true,(44089/250000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 30] ⟨areaIndex (0,1,4),true,(183373/1000000)⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,5),false,(84881/125000)⟩⟩, .regular ⟨.polynomial 26,[16],⟨areaIndex (2,3,4),false,(654531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[293, 28, 332, 25, 29, 6, 301],⟨areaIndex (5,7,8),true,(29037/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[35, 315, 25, 26, 20, 16, 300],⟨areaIndex (3,7,9),true,(61581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[289, 297, 9, 16, 4, 287],⟨areaIndex (1,4,8),false,(94941/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[290, 298, 10, 17, 6, 320],⟨areaIndex (1,8,9),true,(51181/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(51181/200000)⟩, ⟨areaIndex (1,4,8),false,(94941/200000)⟩, ⟨areaIndex (3,7,9),true,(61581/500000)⟩,
   ⟨areaIndex (5,7,8),true,(29037/250000)⟩, ⟨areaIndex (2,3,4),false,(654531/1000000)⟩, ⟨areaIndex (2,3,5),false,(84881/125000)⟩,
   ⟨areaIndex (0,1,4),true,(183373/1000000)⟩, ⟨areaIndex (0,1,9),true,(44089/250000)⟩, ⟨areaIndex (4,5,9),true,(177299/500000)⟩,
   ⟨areaIndex (3,4,5),true,(40119/125000)⟩, ⟨areaIndex (1,5,8),true,(19251/62500)⟩, ⟨areaIndex (0,8,9),true,(4702/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[30, 12, 330, 28, 335, 15, 8],⟨areaIndex (4,5,7),true,(79801/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[291, 268, 324, 33, 341, 18, 336],⟨areaIndex (0,5,7),true,(46877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[292, 282, 324, 250, 342, 19, 337],⟨areaIndex (0,5,8),true,(2977/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 304, 321, 326, 329, 251],⟨areaIndex (1,3,7),true,(10733/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 305, 322, 327, 24, 104, 112],⟨areaIndex (2,3,7),true,(153273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[294, 304, 5, 327, 12, 296],⟨areaIndex (0,8,9),false,(495737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 269, 317, 1, 348, 31, 346],⟨areaIndex (0,1,7),true,(27/200)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[295, 22, 312, 287, 343, 21, 5],⟨areaIndex (0,7,8),true,(5711/50000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 309],⟨areaIndex (0,4,9),true,(71407/100000)⟩⟩, .regular ⟨.polynomial 0,[300, 1],⟨areaIndex (4,7,8),false,(259119/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 346, 6],⟨areaIndex (0,1,3),true,(24983/62500)⟩⟩, .regular ⟨.polynomial 27,[4, 3, 329],⟨areaIndex (0,1,8),true,(17111/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(17111/50000)⟩, ⟨areaIndex (0,1,3),true,(24983/62500)⟩, ⟨areaIndex (4,7,8),false,(259119/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(71407/100000)⟩, ⟨areaIndex (0,7,8),true,(5711/50000)⟩, ⟨areaIndex (0,1,7),true,(27/200)⟩,
   ⟨areaIndex (0,8,9),false,(495737/1000000)⟩, ⟨areaIndex (2,3,7),true,(153273/1000000)⟩, ⟨areaIndex (1,3,7),true,(10733/62500)⟩,
   ⟨areaIndex (0,5,8),true,(2977/31250)⟩, ⟨areaIndex (0,5,7),true,(46877/500000)⟩, ⟨areaIndex (4,5,7),true,(79801/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[348, 342, 14],⟨areaIndex (0,3,9),true,(154581/500000)⟩⟩, .regular ⟨.polynomial 31,[29, 331, 16],⟨areaIndex (1,5,8),true,(77013/250000)⟩⟩,
   .regular ⟨.polynomial 33,[327, 325, 13],⟨areaIndex (2,4,5),true,(172801/500000)⟩⟩, .regular ⟨.polynomial 35,[75, 34, 342, 341, 304],⟨areaIndex (1,2,3),true,(55309/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 322, 342, 331, 20],⟨areaIndex (1,3,9),true,(4573/40000)⟩⟩, .regular ⟨.polynomial 6,[23, 316, 8, 339, 306],⟨areaIndex (0,4,8),true,(24183/100000)⟩⟩,
   .regular ⟨.polynomial 38,[355, 27, 353, 334, 99],⟨areaIndex (0,3,5),true,(1567/15625)⟩⟩, .regular ⟨.polynomial 45,[342, 22, 337, 18, 9],⟨areaIndex (1,5,7),true,(98969/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[342, 33, 6, 319, 304],⟨areaIndex (4,5,8),true,(126861/1000000)⟩⟩, .regular ⟨.polynomial 11,[343, 351, 320, 14, 342, 13, 305],⟨areaIndex (0,4,7),true,(225467/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[328, 19, 13, 327, 9, 1, 315],⟨areaIndex (5,8,9),true,(134867/1000000)⟩⟩, .regular ⟨.polynomial 46,[329, 341, 344, 327, 6, 324, 313],⟨areaIndex (7,8,9),true,(46863/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(46863/500000)⟩, ⟨areaIndex (5,8,9),true,(134867/1000000)⟩, ⟨areaIndex (0,4,7),true,(225467/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(126861/1000000)⟩, ⟨areaIndex (1,5,7),true,(98969/1000000)⟩, ⟨areaIndex (0,3,5),true,(1567/15625)⟩,
   ⟨areaIndex (0,4,8),true,(24183/100000)⟩, ⟨areaIndex (1,3,9),true,(4573/40000)⟩, ⟨areaIndex (1,2,3),true,(55309/500000)⟩,
   ⟨areaIndex (2,4,5),true,(172801/500000)⟩, ⟨areaIndex (1,5,8),true,(77013/250000)⟩, ⟨areaIndex (0,3,9),true,(154581/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[16, 354, 0],⟨areaIndex (0,8,9),true,(150473/500000)⟩⟩, .regular ⟨.polynomial 48,[5, 343, 28],⟨areaIndex (1,5,8),true,(308117/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[306, 331, 5],⟨areaIndex (3,4,5),true,(4013/12500)⟩⟩, .regular ⟨.polynomial 21,[6, 326, 4],⟨areaIndex (4,5,9),true,(44341/125000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [16, 22] ⟨areaIndex (0,1,9),true,(176383/1000000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 30] ⟨areaIndex (0,1,4),true,(91709/500000)⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,5),false,(8487/12500)⟩⟩, .regular ⟨.polynomial 26,[16],⟨areaIndex (2,3,4),false,(327199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[329, 28, 368, 25, 29, 6, 337],⟨areaIndex (5,7,8),true,(116163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[71, 351, 25, 26, 20, 16, 336],⟨areaIndex (3,7,9),true,(123177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[325, 333, 9, 16, 4, 323],⟨areaIndex (1,4,8),false,(237341/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[326, 334, 10, 17, 6, 356],⟨areaIndex (1,8,9),true,(127961/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(127961/500000)⟩, ⟨areaIndex (1,4,8),false,(237341/500000)⟩, ⟨areaIndex (3,7,9),true,(123177/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(116163/1000000)⟩, ⟨areaIndex (2,3,4),false,(327199/500000)⟩, ⟨areaIndex (2,3,5),false,(8487/12500)⟩,
   ⟨areaIndex (0,1,4),true,(91709/500000)⟩, ⟨areaIndex (0,1,9),true,(176383/1000000)⟩, ⟨areaIndex (4,5,9),true,(44341/125000)⟩,
   ⟨areaIndex (3,4,5),true,(4013/12500)⟩, ⟨areaIndex (1,5,8),true,(308117/1000000)⟩, ⟨areaIndex (0,8,9),true,(150473/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[30, 12, 366, 28, 371, 15, 8],⟨areaIndex (4,5,7),true,(31931/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[327, 304, 360, 33, 377, 18, 372],⟨areaIndex (0,5,7),true,(93757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[3, 339, 356, 361, 364, 286],⟨areaIndex (1,3,7),true,(21467/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[4, 340, 357, 362, 23, 139, 147],⟨areaIndex (2,3,7),true,(38327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[329, 339, 4, 362, 11, 331],⟨areaIndex (0,8,9),false,(247867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 304, 352, 1, 383, 30, 381],⟨areaIndex (0,1,7),true,(135013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[330, 21, 347, 322, 378, 20, 4],⟨areaIndex (0,7,8),true,(114223/1000000)⟩⟩, .regular ⟨.polynomial 0,[0, 344],⟨areaIndex (0,4,9),true,(714073/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 380, 5],⟨areaIndex (0,1,3),true,(399749/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 2, 363],⟨areaIndex (0,1,8),true,(85559/250000)⟩⟩,
   .regular ⟨.polynomial 28,[382, 376, 12],⟨areaIndex (0,3,9),true,(309177/1000000)⟩⟩, .regular ⟨.polynomial 31,[27, 365, 14],⟨areaIndex (1,5,8),true,(77033/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(77033/250000)⟩, ⟨areaIndex (0,3,9),true,(309177/1000000)⟩, ⟨areaIndex (0,1,8),true,(85559/250000)⟩,
   ⟨areaIndex (0,1,3),true,(399749/1000000)⟩, ⟨areaIndex (0,4,9),true,(714073/1000000)⟩, ⟨areaIndex (0,7,8),true,(114223/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(135013/1000000)⟩, ⟨areaIndex (0,8,9),false,(247867/500000)⟩, ⟨areaIndex (2,3,7),true,(38327/250000)⟩,
   ⟨areaIndex (1,3,7),true,(21467/125000)⟩, ⟨areaIndex (0,5,7),true,(93757/1000000)⟩, ⟨areaIndex (4,5,7),true,(31931/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[361, 359, 11],⟨areaIndex (2,4,5),true,(69131/200000)⟩⟩, .regular ⟨.polynomial 35,[109, 32, 376, 375, 338],⟨areaIndex (1,2,3),true,(110641/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 356, 376, 365, 18],⟨areaIndex (1,3,9),true,(114351/1000000)⟩⟩, .regular ⟨.polynomial 6,[21, 350, 7, 373, 340],⟨areaIndex (0,4,8),true,(60459/250000)⟩⟩,
   .regular ⟨.polynomial 38,[389, 25, 387, 368, 133],⟨areaIndex (0,3,5),true,(1003/10000)⟩⟩, .regular ⟨.polynomial 39,[375, 30, 5, 352, 337],⟨areaIndex (4,5,8),true,(63449/500000)⟩⟩,
   .regular ⟨.polynomial 11,[376, 384, 353, 12, 375, 11, 338],⟨areaIndex (0,4,7),true,(225473/1000000)⟩⟩, .regular ⟨.polynomial 46,[361, 373, 376, 359, 4, 356, 345],⟨areaIndex (7,8,9),true,(2929/31250)⟩⟩,
   .regular ⟨.polynomial 47,[13, 386, 0],⟨areaIndex (0,8,9),true,(300951/1000000)⟩⟩, .regular ⟨.polynomial 19,[337, 362, 3],⟨areaIndex (3,4,5),true,(321077/1000000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 17] ⟨areaIndex (0,1,9),true,(22049/125000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [13, 24] ⟨areaIndex (0,1,4),true,(36687/200000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(36687/200000)⟩, ⟨areaIndex (0,1,9),true,(22049/125000)⟩, ⟨areaIndex (3,4,5),true,(321077/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(300951/1000000)⟩, ⟨areaIndex (7,8,9),true,(2929/31250)⟩, ⟨areaIndex (0,4,7),true,(225473/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(63449/500000)⟩, ⟨areaIndex (0,3,5),true,(1003/10000)⟩, ⟨areaIndex (0,4,8),true,(60459/250000)⟩,
   ⟨areaIndex (1,3,9),true,(114351/1000000)⟩, ⟨areaIndex (1,2,3),true,(110641/1000000)⟩, ⟨areaIndex (2,4,5),true,(69131/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,5),false,(678923/1000000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(130869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[100, 380, 19, 20, 15, 11, 365],⟨areaIndex (3,7,9),true,(123183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[354, 362, 6, 11, 3, 352],⟨areaIndex (1,4,8),false,(18987/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[355, 363, 7, 12, 5, 385],⟨areaIndex (1,8,9),true,(255927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[355, 332, 388, 26, 405, 12, 400],⟨areaIndex (0,5,7),true,(93759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[2, 367, 384, 389, 16, 166, 174],⟨areaIndex (2,3,7),true,(153323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[356, 366, 2, 389, 7, 23],⟨areaIndex (0,4,8),true,(120919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[357, 367, 3, 390, 9, 359],⟨areaIndex (0,8,9),false,(495733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 332, 380, 2, 411, 24, 409],⟨areaIndex (0,1,7),true,(67509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[358, 16, 375, 350, 406, 15, 4],⟨areaIndex (0,7,8),true,(4569/40000)⟩⟩, .regular ⟨.polynomial 0,[0, 372],⟨areaIndex (0,4,9),true,(28563/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(28563/40000)⟩, ⟨areaIndex (0,7,8),true,(4569/40000)⟩, ⟨areaIndex (0,1,7),true,(67509/500000)⟩,
   ⟨areaIndex (0,8,9),false,(495733/1000000)⟩, ⟨areaIndex (0,4,8),true,(120919/500000)⟩, ⟨areaIndex (2,3,7),true,(153323/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(93759/1000000)⟩, ⟨areaIndex (1,8,9),true,(255927/1000000)⟩, ⟨areaIndex (1,4,8),false,(18987/40000)⟩,
   ⟨areaIndex (3,7,9),true,(123183/1000000)⟩, ⟨areaIndex (2,3,4),false,(130869/200000)⟩, ⟨areaIndex (2,3,5),false,(678923/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 27,[2, 1, 390],⟨areaIndex (0,1,8),true,(342243/1000000)⟩⟩, .regular ⟨.polynomial 28,[409, 403, 10],⟨areaIndex (0,3,9),true,(309183/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[134, 23, 401, 400, 363],⟨areaIndex (1,2,3),true,(110649/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 381, 401, 390, 13],⟨areaIndex (1,3,9),true,(57181/500000)⟩⟩,
   .regular ⟨.polynomial 46,[382, 394, 397, 380, 0, 377, 366],⟨areaIndex (7,8,9),true,(9373/100000)⟩⟩, .regular ⟨.polynomial 47,[6, 407, 0],⟨areaIndex (0,8,9),true,(60191/200000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [5, 9] ⟨areaIndex (0,1,9),true,(44099/250000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [6, 15] ⟨areaIndex (0,1,4),true,(183441/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[371, 379, 2, 12, 1, 401],⟨areaIndex (1,8,9),true,(255931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[370, 380, 0, 403, 1, 9],⟨areaIndex (0,4,8),true,(241839/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(241839/1000000)⟩, ⟨areaIndex (1,8,9),true,(255931/1000000)⟩, ⟨areaIndex (0,1,4),true,(183441/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(44099/250000)⟩, ⟨areaIndex (0,8,9),true,(60191/200000)⟩, ⟨areaIndex (7,8,9),true,(9373/100000)⟩,
   ⟨areaIndex (1,3,9),true,(57181/500000)⟩, ⟨areaIndex (1,2,3),true,(110649/1000000)⟩, ⟨areaIndex (0,3,9),true,(309183/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(342243/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(309183/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(241839/1000000)⟩, ⟨areaIndex (0,4,9),true,(28563/40000)⟩, ⟨areaIndex (0,5,7),true,(93759/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(150487/500000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmpStage0
