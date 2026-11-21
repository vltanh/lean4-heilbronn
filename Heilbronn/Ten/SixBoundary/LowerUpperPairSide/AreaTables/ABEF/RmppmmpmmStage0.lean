module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmmStage0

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(828340151/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (0,1,9),false,(26172543241979/31400000000000)⟩,
   ⟨areaIndex (0,1,8),false,(160428189581/200000000000)⟩, ⟨areaIndex (0,1,4),false,(16716544867/20000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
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
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (828340151/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 7 1 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 7 1 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 7 3 4 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 8 1 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,5)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (1,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,5,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,5,8) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,5,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 7 2 3 5 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 5 0 3 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 8 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 1 3 4 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 7 2 3 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 2 3 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,5,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 7 8 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 8 0 2 3 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 37, 20],⟨areaIndex (1,3,8),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 21, 19],⟨areaIndex (4,5,8),false,(398057/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 41, 44, 43, 6],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 22, 44, 32, 6],⟨areaIndex (1,3,9),true,(21337/200000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 22, 44, 24, 6],⟨areaIndex (1,3,8),true,(176737/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 23, 35, 25, 7],⟨areaIndex (2,3,8),true,(1729/15625)⟩⟩,
   .regular ⟨.polynomial 6,[36, 25, 35, 27, 9],⟨areaIndex (3,5,9),true,(163293/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 28, 56, 48, 15],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 28, 58, 45, 7],⟨areaIndex (0,4,8),true,(24837/250000)⟩⟩, .regular ⟨.polynomial 9,[46, 27, 43, 29, 8],⟨areaIndex (4,5,8),true,(24837/250000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 58, 31, 67, 2, 61, 15],⟨areaIndex (0,4,7),true,(101789/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 56, 30, 68, 7, 0, 15],⟨areaIndex (0,3,7),true,(113321/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(113321/1000000)⟩, ⟨areaIndex (0,4,7),true,(101789/1000000)⟩, ⟨areaIndex (4,5,8),true,(24837/250000)⟩,
   ⟨areaIndex (0,4,8),true,(24837/250000)⟩, ⟨areaIndex (1,4,5),true,(27689/250000)⟩, ⟨areaIndex (3,5,9),true,(163293/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1729/15625)⟩, ⟨areaIndex (1,3,8),true,(176737/1000000)⟩, ⟨areaIndex (1,3,9),true,(21337/200000)⟩,
   ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (4,5,8),false,(398057/1000000)⟩, ⟨areaIndex (1,3,8),false,(522341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 45, 30, 50, 32, 47, 10],⟨areaIndex (1,3,7),true,(679/6250)⟩⟩, .regular ⟨.polynomial 13,[54, 35, 32, 56, 9, 40, 17],⟨areaIndex (2,3,7),true,(112273/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 48, 50, 32, 10, 4, 20],⟨areaIndex (5,8,9),true,(1279/10000)⟩⟩, .regular ⟨.polynomial 15,[72, 3, 2],⟨areaIndex (0,1,3),true,(314961/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 4, 2],⟨areaIndex (0,2,3),true,(159297/500000)⟩⟩, .regular ⟨.polynomial 17,[67, 8, 37],⟨areaIndex (0,3,4),true,(71337/250000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 23, 20],⟨areaIndex (1,4,5),false,(880231/1000000)⟩⟩, .regular ⟨.polynomial 19,[25, 14, 39],⟨areaIndex (1,4,8),false,(156151/250000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 46, 40],⟨areaIndex (2,3,4),true,(18541/62500)⟩⟩, .regular ⟨.polynomial 21,[41, 39, 11],⟨areaIndex (3,4,5),true,(71337/250000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [78, 2] ⟨areaIndex (0,1,4),true,(108653/1000000)⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,3,5),false,(178663/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(178663/250000)⟩, ⟨areaIndex (0,1,4),true,(108653/1000000)⟩, ⟨areaIndex (3,4,5),true,(71337/250000)⟩,
   ⟨areaIndex (2,3,4),true,(18541/62500)⟩, ⟨areaIndex (1,4,8),false,(156151/250000)⟩, ⟨areaIndex (1,4,5),false,(880231/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(71337/250000)⟩, ⟨areaIndex (0,2,3),true,(159297/500000)⟩, ⟨areaIndex (0,1,3),true,(314961/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(1279/10000)⟩, ⟨areaIndex (2,3,7),true,(112273/1000000)⟩, ⟨areaIndex (1,3,7),true,(679/6250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(43959/62500)⟩⟩, .regular ⟨.polynomial 24,[53],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[40, 13, 14, 83, 79, 68, 55],⟨areaIndex (2,7,9),true,(2319/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[39, 60, 73, 84, 10, 24, 21],⟨areaIndex (2,3,7),true,(31871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[39, 60, 73, 85, 10, 69, 47],⟨areaIndex (3,4,7),true,(326011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[40, 61, 74, 86, 79, 24, 46],⟨areaIndex (3,7,8),true,(51171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[41, 62, 75, 87, 21, 67, 46],⟨areaIndex (4,7,8),true,(114461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[41, 3, 19, 85, 80, 59, 9],⟨areaIndex (4,5,7),true,(68163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[41, 5, 77, 86, 84, 62, 25],⟨areaIndex (3,5,7),true,(29139/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[42, 6, 78, 87, 80, 57, 18],⟨areaIndex (5,7,8),true,(122601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[42, 54, 25, 84, 48, 47],⟨areaIndex (0,1,8),false,(779127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,5, false⟩,[43, 55, 26, 85, 93, 40, 16],⟨areaIndex (1,5,8),false,(107433/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(107433/125000)⟩, ⟨areaIndex (0,1,8),false,(779127/1000000)⟩, ⟨areaIndex (5,7,8),true,(122601/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(29139/200000)⟩, ⟨areaIndex (4,5,7),true,(68163/500000)⟩, ⟨areaIndex (4,7,8),true,(114461/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(51171/500000)⟩, ⟨areaIndex (3,4,7),true,(326011/1000000)⟩, ⟨areaIndex (2,3,7),true,(31871/250000)⟩,
   ⟨areaIndex (2,7,9),true,(2319/20000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(43959/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[42, 56, 73, 31, 13, 18],⟨areaIndex (0,4,8),true,(25079/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[43, 57, 74, 32, 29, 15],⟨areaIndex (4,5,8),true,(50267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[2, 4, 71, 73, 35, 68, 32],⟨areaIndex (2,3,7),true,(17033/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 6, 64, 0, 99, 23, 97],⟨areaIndex (0,1,7),true,(30471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[42, 2, 58, 60, 28, 29, 88],⟨areaIndex (0,7,8),true,(97897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[43, 3, 59, 61, 47, 33],⟨areaIndex (1,4,8),false,(147973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[44, 4, 60, 62, 47, 23],⟨areaIndex (1,5,8),false,(407501/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[45, 5, 61, 63, 22, 73],⟨areaIndex (2,3,8),true,(113467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[45, 60, 61, 64, 5, 71, 17],⟨areaIndex (2,7,8),true,(101873/1000000)⟩⟩, .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [68, 20] ⟨areaIndex (2,4,9),true,(34581/200000)⟩,
   .regular ⟨.polynomial 26,[79, 16],⟨areaIndex (1,3,4),true,(43887/62500)⟩⟩, .regular ⟨.polynomial 27,[7, 6, 80],⟨areaIndex (0,1,8),true,(312781/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(312781/1000000)⟩, ⟨areaIndex (1,3,4),true,(43887/62500)⟩, ⟨areaIndex (2,4,9),true,(34581/200000)⟩,
   ⟨areaIndex (2,7,8),true,(101873/1000000)⟩, ⟨areaIndex (2,3,8),true,(113467/1000000)⟩, ⟨areaIndex (1,5,8),false,(407501/500000)⟩,
   ⟨areaIndex (1,4,8),false,(147973/250000)⟩, ⟨areaIndex (0,7,8),true,(97897/1000000)⟩, ⟨areaIndex (0,1,7),true,(30471/250000)⟩,
   ⟨areaIndex (2,3,7),true,(17033/125000)⟩, ⟨areaIndex (4,5,8),true,(50267/500000)⟩, ⟨areaIndex (0,4,8),true,(25079/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[102, 93, 21],⟨areaIndex (0,2,9),true,(6039/20000)⟩⟩, .regular ⟨.polynomial 29,[99, 12, 69],⟨areaIndex (0,3,4),true,(71579/250000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 83, 19],⟨areaIndex (1,4,8),true,(300461/1000000)⟩⟩, .regular ⟨.polynomial 31,[86, 84, 17],⟨areaIndex (1,5,8),true,(308601/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 78, 72],⟨areaIndex (2,3,4),true,(299467/1000000)⟩⟩, .regular ⟨.polynomial 33,[80, 78, 21],⟨areaIndex (2,4,5),true,(161163/500000)⟩⟩,
   .regular ⟨.polynomial 34,[79, 9, 20],⟨areaIndex (2,5,8),true,(158737/500000)⟩⟩, .regular ⟨.polynomial 35,[80, 28, 70],⟨areaIndex (2,5,9),true,(6039/20000)⟩⟩,
   .regular ⟨.polynomial 1,[76, 74, 18],⟨areaIndex (3,4,5),true,(143267/500000)⟩⟩, .regular ⟨.polynomial 2,[101, 53, 99, 10, 61],⟨areaIndex (1,2,3),true,(1063/10000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 91, 53, 96, 16],⟨areaIndex (1,3,7),true,(1381/10000)⟩⟩, .regular ⟨.polynomial 3,[1, 78, 12, 88, 33],⟨areaIndex (1,3,9),true,(32927/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(32927/250000)⟩, ⟨areaIndex (1,3,7),true,(1381/10000)⟩, ⟨areaIndex (1,2,3),true,(1063/10000)⟩,
   ⟨areaIndex (3,4,5),true,(143267/500000)⟩, ⟨areaIndex (2,5,9),true,(6039/20000)⟩, ⟨areaIndex (2,5,8),true,(158737/500000)⟩,
   ⟨areaIndex (2,4,5),true,(161163/500000)⟩, ⟨areaIndex (2,3,4),true,(299467/1000000)⟩, ⟨areaIndex (1,5,8),true,(308601/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(300461/1000000)⟩, ⟨areaIndex (0,3,4),true,(71579/250000)⟩, ⟨areaIndex (0,2,9),true,(6039/20000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[13, 78, 100, 80, 62],⟨areaIndex (1,3,8),true,(178041/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 79, 91, 81, 63],⟨areaIndex (2,3,8),true,(22783/200000)⟩⟩,
   .regular ⟨.polynomial 6,[92, 81, 91, 5, 36],⟨areaIndex (3,5,9),true,(197913/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 6, 112, 16, 71],⟨areaIndex (1,4,5),true,(113601/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 84, 114, 13, 63],⟨areaIndex (0,4,8),true,(1706/15625)⟩⟩, .regular ⟨.polynomial 9,[14, 83, 13, 85, 64],⟨areaIndex (4,5,8),true,(2711/25000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 114, 9, 26, 2, 54, 71],⟨areaIndex (0,4,7),true,(114223/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 112, 86, 27, 7, 0, 71],⟨areaIndex (0,3,7),true,(127863/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 111, 12, 9, 97, 103, 44],⟨areaIndex (1,7,9),true,(48103/500000)⟩⟩, .regular ⟨.polynomial 38,[19, 94, 40, 124, 1, 15, 45],⟨areaIndex (0,4,7),true,(137353/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[89, 15, 24, 88, 99, 4, 44],⟨areaIndex (5,8,9),true,(7957/50000)⟩⟩, .regular ⟨.polynomial 15,[31, 3, 12],⟨areaIndex (0,1,3),true,(387847/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(387847/1000000)⟩, ⟨areaIndex (5,8,9),true,(7957/50000)⟩, ⟨areaIndex (0,4,7),true,(137353/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(48103/500000)⟩, ⟨areaIndex (0,3,7),true,(127863/1000000)⟩, ⟨areaIndex (0,4,7),true,(114223/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(2711/25000)⟩, ⟨areaIndex (0,4,8),true,(1706/15625)⟩, ⟨areaIndex (1,4,5),true,(113601/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(197913/1000000)⟩, ⟨areaIndex (2,3,8),true,(22783/200000)⟩, ⟨areaIndex (1,3,8),true,(178041/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[126, 4, 33],⟨areaIndex (0,2,3),true,(357127/1000000)⟩⟩, .regular ⟨.polynomial 17,[123, 8, 93],⟨areaIndex (0,3,4),true,(18449/62500)⟩⟩,
   .regular ⟨.polynomial 18,[27, 79, 76],⟨areaIndex (1,4,5),false,(872039/1000000)⟩⟩, .regular ⟨.polynomial 19,[81, 24, 95],⟨areaIndex (1,3,8),false,(6261/12500)⟩⟩,
   .regular ⟨.polynomial 20,[14, 102, 96],⟨areaIndex (2,3,4),true,(59983/200000)⟩⟩, .regular ⟨.polynomial 21,[97, 95, 11],⟨areaIndex (3,4,5),true,(7361/25000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 36] ⟨areaIndex (0,1,4),true,(13181/100000)⟩, .regular ⟨.polynomial 40,[21],⟨areaIndex (1,2,5),true,(1063/10000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(17639/25000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(140017/200000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,3,4),false,(338837/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[97, 24, 15, 43, 34, 125, 112],⟨areaIndex (2,7,9),true,(125773/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(125773/1000000)⟩, ⟨areaIndex (2,3,4),false,(338837/500000)⟩, ⟨areaIndex (2,4,5),false,(140017/200000)⟩,
   ⟨areaIndex (2,3,5),false,(17639/25000)⟩, ⟨areaIndex (1,2,5),true,(1063/10000)⟩, ⟨areaIndex (0,1,4),true,(13181/100000)⟩,
   ⟨areaIndex (3,4,5),true,(7361/25000)⟩, ⟨areaIndex (2,3,4),true,(59983/200000)⟩, ⟨areaIndex (1,3,8),false,(6261/12500)⟩,
   ⟨areaIndex (1,4,5),false,(872039/1000000)⟩, ⟨areaIndex (0,3,4),true,(18449/62500)⟩, ⟨areaIndex (0,2,3),true,(357127/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[49, 117, 43, 44, 11, 26, 22],⟨areaIndex (2,3,7),true,(137431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[96, 16, 130, 45, 11, 38, 104],⟨areaIndex (3,4,7),true,(65617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[97, 17, 131, 46, 136, 25, 103],⟨areaIndex (3,7,8),true,(12811/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[98, 18, 132, 47, 22, 36, 103],⟨areaIndex (4,7,8),true,(23603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[98, 3, 20, 142, 137, 34, 10],⟨areaIndex (4,5,7),true,(146433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[98, 5, 134, 143, 141, 119, 26],⟨areaIndex (3,5,7),true,(30067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[99, 6, 135, 144, 137, 35, 19],⟨areaIndex (5,7,8),true,(131943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[97, 111, 40, 30, 12, 17],⟨areaIndex (0,4,8),true,(903/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[98, 112, 41, 31, 28, 14],⟨areaIndex (4,5,8),true,(27683/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[50, 2, 126, 128, 35, 123, 31],⟨areaIndex (2,3,7),true,(71251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 4, 119, 0, 154, 22, 152],⟨areaIndex (0,1,7),true,(131863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[97, 2, 113, 115, 27, 25, 143],⟨areaIndex (0,7,8),true,(6667/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6667/62500)⟩, ⟨areaIndex (0,1,7),true,(131863/1000000)⟩, ⟨areaIndex (2,3,7),true,(71251/500000)⟩,
   ⟨areaIndex (4,5,8),true,(27683/250000)⟩, ⟨areaIndex (0,4,8),true,(903/8000)⟩, ⟨areaIndex (5,7,8),true,(131943/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(30067/200000)⟩, ⟨areaIndex (4,5,7),true,(146433/1000000)⟩, ⟨areaIndex (4,7,8),true,(23603/200000)⟩,
   ⟨areaIndex (3,7,8),true,(12811/125000)⟩, ⟨areaIndex (3,4,7),true,(65617/200000)⟩, ⟨areaIndex (2,3,7),true,(137431/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[98, 3, 114, 116, 102, 32],⟨areaIndex (1,4,8),false,(591439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[99, 4, 115, 117, 102, 22],⟨areaIndex (1,5,8),false,(813697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[100, 5, 116, 118, 21, 128],⟨areaIndex (2,3,8),true,(56993/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[100, 115, 116, 119, 5, 126, 15],⟨areaIndex (2,7,8),true,(4161/40000)⟩⟩,
   .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [44, 18] ⟨areaIndex (2,4,9),true,(9383/50000)⟩, .regular ⟨.polynomial 26,[134, 14],⟨areaIndex (1,3,4),true,(351169/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 6, 135],⟨areaIndex (0,1,8),true,(66307/200000)⟩⟩, .regular ⟨.polynomial 28,[157, 148, 19],⟨areaIndex (0,2,9),true,(311773/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[154, 12, 124],⟨areaIndex (0,3,4),true,(2391/8000)⟩⟩, .regular ⟨.polynomial 30,[143, 138, 17],⟨areaIndex (1,4,8),true,(60803/200000)⟩⟩,
   .regular ⟨.polynomial 31,[141, 139, 15],⟨areaIndex (1,5,8),true,(317943/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 133, 127],⟨areaIndex (2,3,4),true,(149993/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(149993/500000)⟩, ⟨areaIndex (1,5,8),true,(317943/1000000)⟩, ⟨areaIndex (1,4,8),true,(60803/200000)⟩,
   ⟨areaIndex (0,3,4),true,(2391/8000)⟩, ⟨areaIndex (0,2,9),true,(311773/1000000)⟩, ⟨areaIndex (0,1,8),true,(66307/200000)⟩,
   ⟨areaIndex (1,3,4),true,(351169/500000)⟩, ⟨areaIndex (2,4,9),true,(9383/50000)⟩, ⟨areaIndex (2,7,8),true,(4161/40000)⟩,
   ⟨areaIndex (2,3,8),true,(56993/500000)⟩, ⟨areaIndex (1,5,8),false,(813697/1000000)⟩, ⟨areaIndex (1,4,8),false,(591439/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[135, 133, 19],⟨areaIndex (2,4,5),true,(332433/1000000)⟩⟩, .regular ⟨.polynomial 34,[134, 9, 18],⟨areaIndex (2,5,8),true,(41121/125000)⟩⟩,
   .regular ⟨.polynomial 35,[135, 26, 125],⟨areaIndex (2,5,9),true,(311773/1000000)⟩⟩, .regular ⟨.polynomial 1,[131, 129, 18],⟨areaIndex (3,4,5),true,(74183/250000)⟩⟩,
   .regular ⟨.polynomial 2,[156, 52, 154, 10, 116],⟨areaIndex (1,2,3),true,(114121/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 146, 52, 151, 16],⟨areaIndex (1,3,7),true,(138433/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 133, 12, 143, 31],⟨areaIndex (1,3,9),true,(17921/125000)⟩⟩, .regular ⟨.polynomial 4,[13, 133, 155, 135, 117],⟨areaIndex (1,3,8),true,(35613/200000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 134, 146, 136, 118],⟨areaIndex (2,3,8),true,(56999/500000)⟩⟩, .regular ⟨.polynomial 6,[147, 136, 146, 5, 34],⟨areaIndex (3,5,9),true,(105983/500000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 6, 167, 16, 126],⟨areaIndex (1,4,5),true,(123017/1000000)⟩⟩, .regular ⟨.polynomial 41,[174, 7, 168, 149, 37],⟨areaIndex (0,3,5),true,(5917/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5917/62500)⟩, ⟨areaIndex (1,4,5),true,(123017/1000000)⟩, ⟨areaIndex (3,5,9),true,(105983/500000)⟩,
   ⟨areaIndex (2,3,8),true,(56999/500000)⟩, ⟨areaIndex (1,3,8),true,(35613/200000)⟩, ⟨areaIndex (1,3,9),true,(17921/125000)⟩,
   ⟨areaIndex (1,3,7),true,(138433/1000000)⟩, ⟨areaIndex (1,2,3),true,(114121/1000000)⟩, ⟨areaIndex (3,4,5),true,(74183/250000)⟩,
   ⟨areaIndex (2,5,9),true,(311773/1000000)⟩, ⟨areaIndex (2,5,8),true,(41121/125000)⟩, ⟨areaIndex (2,4,5),true,(332433/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[17, 140, 170, 14, 44],⟨areaIndex (0,4,8),true,(29501/250000)⟩⟩, .regular ⟨.polynomial 9,[15, 139, 14, 141, 45],⟨areaIndex (4,5,8),true,(2887/25000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 167, 141, 27, 7, 52, 126],⟨areaIndex (0,3,7),true,(34047/250000)⟩⟩, .regular ⟨.polynomial 37,[5, 166, 12, 9, 152, 158, 42],⟨areaIndex (1,7,9),true,(12671/125000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 149, 38, 179, 1, 15, 43],⟨areaIndex (0,4,7),true,(73403/500000)⟩⟩, .regular ⟨.polynomial 42,[23, 14, 144, 45, 10, 16, 44],⟨areaIndex (1,4,9),true,(419933/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 42, 145, 169, 11, 153, 130],⟨areaIndex (2,3,7),true,(35673/250000)⟩⟩, .regular ⟨.polynomial 43,[9, 154, 16, 41, 156, 38, 46],⟨areaIndex (4,7,9),true,(96107/500000)⟩⟩,
   .regular ⟨.polynomial 44,[158, 144, 17, 148, 157, 6, 128],⟨areaIndex (2,4,8),true,(94667/1000000)⟩⟩, .regular ⟨.polynomial 39,[148, 19, 28, 147, 158, 7, 46],⟨areaIndex (5,8,9),true,(88519/500000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 7, 16],⟨areaIndex (0,1,3),true,(101621/250000)⟩⟩, .regular ⟨.polynomial 16,[185, 8, 4],⟨areaIndex (0,2,3),true,(9297/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(9297/25000)⟩, ⟨areaIndex (0,1,3),true,(101621/250000)⟩, ⟨areaIndex (5,8,9),true,(88519/500000)⟩,
   ⟨areaIndex (2,4,8),true,(94667/1000000)⟩, ⟨areaIndex (4,7,9),true,(96107/500000)⟩, ⟨areaIndex (2,3,7),true,(35673/250000)⟩,
   ⟨areaIndex (1,4,9),true,(419933/1000000)⟩, ⟨areaIndex (0,4,7),true,(73403/500000)⟩, ⟨areaIndex (1,7,9),true,(12671/125000)⟩,
   ⟨areaIndex (0,3,7),true,(34047/250000)⟩, ⟨areaIndex (4,5,8),true,(2887/25000)⟩, ⟨areaIndex (0,4,8),true,(29501/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[182, 11, 152],⟨areaIndex (0,3,4),true,(76001/250000)⟩⟩, .regular ⟨.polynomial 18,[31, 138, 135],⟨areaIndex (1,4,5),false,(871893/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[140, 28, 154],⟨areaIndex (1,3,8),false,(248663/500000)⟩⟩, .regular ⟨.polynomial 45,[170, 11, 150],⟨areaIndex (1,5,9),true,(35921/125000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 7, 156],⟨areaIndex (2,3,4),true,(60333/200000)⟩⟩, .regular ⟨.polynomial 21,[157, 155, 15],⟨areaIndex (3,4,5),true,(7537/25000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 41] ⟨areaIndex (0,1,4),true,(6993/50000)⟩, .regular ⟨.polynomial 40,[26],⟨areaIndex (1,2,5),true,(114121/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(17463/25000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(139667/200000)⟩⟩,
   .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(667567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[157, 29, 20, 48, 39, 185, 172],⟨areaIndex (2,7,9),true,(31849/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(31849/250000)⟩, ⟨areaIndex (2,3,4),false,(667567/1000000)⟩, ⟨areaIndex (2,4,5),false,(139667/200000)⟩,
   ⟨areaIndex (2,3,5),false,(17463/25000)⟩, ⟨areaIndex (1,2,5),true,(114121/1000000)⟩, ⟨areaIndex (0,1,4),true,(6993/50000)⟩,
   ⟨areaIndex (3,4,5),true,(7537/25000)⟩, ⟨areaIndex (2,3,4),true,(60333/200000)⟩, ⟨areaIndex (1,5,9),true,(35921/125000)⟩,
   ⟨areaIndex (1,3,8),false,(248663/500000)⟩, ⟨areaIndex (1,4,5),false,(871893/1000000)⟩, ⟨areaIndex (0,3,4),true,(76001/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[109, 177, 48, 49, 12, 31, 27],⟨areaIndex (2,3,7),true,(36199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[156, 21, 190, 50, 12, 43, 164],⟨areaIndex (3,4,7),true,(164637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[157, 22, 191, 51, 196, 30, 163],⟨areaIndex (3,7,8),true,(102491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[158, 23, 192, 52, 26, 41, 163],⟨areaIndex (4,7,8),true,(3737/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[158, 3, 25, 202, 197, 39, 10],⟨areaIndex (4,5,7),true,(75407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[158, 5, 194, 203, 29, 179, 31],⟨areaIndex (3,5,7),true,(76721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[159, 6, 195, 204, 197, 40, 20],⟨areaIndex (5,7,8),true,(67941/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[157, 5, 189, 37, 209, 31, 200],⟨areaIndex (0,5,7),true,(93173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[158, 172, 46, 36, 210, 32, 201],⟨areaIndex (0,5,8),true,(1462/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[55, 2, 186, 188, 40, 183, 36],⟨areaIndex (2,3,7),true,(9283/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 4, 179, 0, 214, 23, 212],⟨areaIndex (0,1,7),true,(8421/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 6, 180, 182, 184, 174, 37],⟨areaIndex (3,7,9),true,(133613/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(133613/1000000)⟩, ⟨areaIndex (0,1,7),true,(8421/62500)⟩, ⟨areaIndex (2,3,7),true,(9283/62500)⟩,
   ⟨areaIndex (0,5,8),true,(1462/15625)⟩, ⟨areaIndex (0,5,7),true,(93173/1000000)⟩, ⟨areaIndex (5,7,8),true,(67941/500000)⟩,
   ⟨areaIndex (3,5,7),true,(76721/500000)⟩, ⟨areaIndex (4,5,7),true,(75407/500000)⟩, ⟨areaIndex (4,7,8),true,(3737/31250)⟩,
   ⟨areaIndex (3,7,8),true,(102491/1000000)⟩, ⟨areaIndex (3,4,7),true,(164637/500000)⟩, ⟨areaIndex (2,3,7),true,(36199/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[158, 34, 174, 176, 33, 31, 4],⟨areaIndex (0,7,8),true,(110217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[159, 35, 175, 177, 163, 38],⟨areaIndex (1,4,8),false,(29497/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[160, 36, 176, 178, 163, 24],⟨areaIndex (1,5,8),false,(406837/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[161, 37, 177, 179, 44, 33, 23],⟨areaIndex (1,8,9),true,(105167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[162, 38, 178, 180, 23, 190],⟨areaIndex (2,3,8),true,(22853/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[163, 39, 179, 181, 20, 19],⟨areaIndex (2,5,8),false,(117453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[164, 40, 180, 182, 191, 61, 51],⟨areaIndex (2,8,9),true,(35727/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[165, 41, 181, 183, 7, 35, 178],⟨areaIndex (7,8,9),true,(116827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[165, 180, 181, 184, 10, 191, 20],⟨areaIndex (2,7,8),true,(2101/20000)⟩⟩, .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [54, 23] ⟨areaIndex (2,4,9),true,(194059/1000000)⟩,
   .regular ⟨.polynomial 26,[199, 19],⟨areaIndex (1,3,4),true,(702341/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 10, 200],⟨areaIndex (0,1,8),true,(337953/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(337953/1000000)⟩, ⟨areaIndex (1,3,4),true,(702341/1000000)⟩, ⟨areaIndex (2,4,9),true,(194059/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(2101/20000)⟩, ⟨areaIndex (7,8,9),true,(116827/1000000)⟩, ⟨areaIndex (2,8,9),true,(35727/250000)⟩,
   ⟨areaIndex (2,5,8),false,(117453/200000)⟩, ⟨areaIndex (2,3,8),true,(22853/200000)⟩, ⟨areaIndex (1,8,9),true,(105167/500000)⟩,
   ⟨areaIndex (1,5,8),false,(406837/500000)⟩, ⟨areaIndex (1,4,8),false,(29497/50000)⟩, ⟨areaIndex (0,7,8),true,(110217/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[222, 45, 14],⟨areaIndex (0,2,3),true,(94429/250000)⟩⟩, .regular ⟨.polynomial 28,[223, 214, 25],⟨areaIndex (0,2,9),true,(78349/250000)⟩⟩,
   .regular ⟨.polynomial 30,[208, 203, 22],⟨areaIndex (1,4,8),true,(19099/62500)⟩⟩, .regular ⟨.polynomial 31,[206, 204, 20],⟨areaIndex (1,5,8),true,(160941/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 43, 192],⟨areaIndex (2,3,4),true,(75483/250000)⟩⟩, .regular ⟨.polynomial 33,[200, 198, 24],⟨areaIndex (2,4,5),true,(168407/500000)⟩⟩,
   .regular ⟨.polynomial 34,[199, 9, 23],⟨areaIndex (2,5,8),true,(83483/250000)⟩⟩, .regular ⟨.polynomial 35,[200, 31, 190],⟨areaIndex (2,5,9),true,(78349/250000)⟩⟩,
   .regular ⟨.polynomial 2,[220, 61, 218, 9, 180],⟨areaIndex (1,2,3),true,(117759/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 210, 61, 215, 19],⟨areaIndex (1,3,7),true,(138789/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 197, 11, 207, 35],⟨areaIndex (1,3,9),true,(7353/50000)⟩⟩, .regular ⟨.polynomial 5,[6, 197, 209, 199, 181],⟨areaIndex (2,3,8),true,(114307/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(114307/1000000)⟩, ⟨areaIndex (1,3,9),true,(7353/50000)⟩, ⟨areaIndex (1,3,7),true,(138789/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(117759/1000000)⟩, ⟨areaIndex (2,5,9),true,(78349/250000)⟩, ⟨areaIndex (2,5,8),true,(83483/250000)⟩,
   ⟨areaIndex (2,4,5),true,(168407/500000)⟩, ⟨areaIndex (2,3,4),true,(75483/250000)⟩, ⟨areaIndex (1,5,8),true,(160941/500000)⟩,
   ⟨areaIndex (1,4,8),true,(19099/62500)⟩, ⟨areaIndex (0,2,9),true,(78349/250000)⟩, ⟨areaIndex (0,2,3),true,(94429/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[210, 199, 209, 42, 37],⟨areaIndex (3,5,9),true,(215837/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 43, 230, 14, 189],⟨areaIndex (1,4,5),true,(63307/500000)⟩⟩,
   .regular ⟨.polynomial 41,[237, 44, 231, 212, 40],⟨areaIndex (0,3,5),true,(47771/500000)⟩⟩, .regular ⟨.polynomial 8,[15, 203, 233, 12, 48],⟨areaIndex (0,4,8),true,(120341/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 202, 12, 204, 49],⟨areaIndex (4,5,8),true,(14667/125000)⟩⟩, .regular ⟨.polynomial 11,[18, 230, 204, 30, 6, 60, 189],⟨areaIndex (0,3,7),true,(69603/500000)⟩⟩,
   .regular ⟨.polynomial 38,[53, 211, 40, 241, 0, 12, 45],⟨areaIndex (0,4,7),true,(37859/250000)⟩⟩, .regular ⟨.polynomial 42,[20, 11, 206, 47, 8, 13, 46],⟨areaIndex (1,4,9),true,(431601/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[221, 12, 24, 48, 28, 213, 26],⟨areaIndex (1,7,9),true,(105641/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 216, 13, 43, 218, 40, 48],⟨areaIndex (4,7,9),true,(98273/500000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 206, 219, 6, 20, 210, 197],⟨areaIndex (2,4,8),true,(47933/500000)⟩⟩, .regular ⟨.polynomial 39,[210, 16, 25, 209, 220, 6, 48],⟨areaIndex (5,8,9),true,(182943/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(182943/1000000)⟩, ⟨areaIndex (2,4,8),true,(47933/500000)⟩, ⟨areaIndex (4,7,9),true,(98273/500000)⟩,
   ⟨areaIndex (1,7,9),true,(105641/1000000)⟩, ⟨areaIndex (1,4,9),true,(431601/1000000)⟩, ⟨areaIndex (0,4,7),true,(37859/250000)⟩,
   ⟨areaIndex (0,3,7),true,(69603/500000)⟩, ⟨areaIndex (4,5,8),true,(14667/125000)⟩, ⟨areaIndex (0,4,8),true,(120341/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(47771/500000)⟩, ⟨areaIndex (1,4,5),true,(63307/500000)⟩, ⟨areaIndex (3,5,9),true,(215837/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[37, 6, 14],⟨areaIndex (0,1,3),true,(412731/1000000)⟩⟩, .regular ⟨.polynomial 17,[243, 9, 213],⟨areaIndex (0,3,4),true,(306341/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[27, 199, 196],⟨areaIndex (1,4,5),false,(87189/100000)⟩⟩, .regular ⟨.polynomial 19,[201, 24, 215],⟨areaIndex (1,3,8),false,(495757/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[231, 7, 211],⟨areaIndex (1,5,9),true,(291641/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 6, 217],⟨areaIndex (2,3,4),true,(303173/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[218, 216, 13],⟨areaIndex (3,4,5),true,(37917/125000)⟩⟩, .support 22 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 41] ⟨areaIndex (0,1,4),true,(143063/1000000)⟩,
   .regular ⟨.polynomial 40,[23],⟨areaIndex (1,2,5),true,(117759/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(87083/125000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(696827/1000000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (2,3,4),false,(331593/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(331593/500000)⟩, ⟨areaIndex (2,4,5),false,(696827/1000000)⟩, ⟨areaIndex (2,3,5),false,(87083/125000)⟩,
   ⟨areaIndex (1,2,5),true,(117759/1000000)⟩, ⟨areaIndex (0,1,4),true,(143063/1000000)⟩, ⟨areaIndex (3,4,5),true,(37917/125000)⟩,
   ⟨areaIndex (2,3,4),true,(303173/1000000)⟩, ⟨areaIndex (1,5,9),true,(291641/1000000)⟩, ⟨areaIndex (1,3,8),false,(495757/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(87189/100000)⟩, ⟨areaIndex (0,3,4),true,(306341/1000000)⟩, ⟨areaIndex (0,1,3),true,(412731/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[169, 237, 47, 49, 34, 246, 41],⟨areaIndex (2,7,9),true,(63969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[216, 16, 250, 50, 11, 38, 224],⟨areaIndex (3,4,7),true,(329699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[217, 17, 251, 51, 22, 35, 222],⟨areaIndex (4,7,8),true,(15023/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[217, 53, 21, 261, 256, 33, 8],⟨areaIndex (4,5,7),true,(19061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[217, 3, 253, 262, 25, 238, 27],⟨areaIndex (3,5,7),true,(154597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[218, 4, 254, 263, 56, 34, 17],⟨areaIndex (5,7,8),true,(68877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[216, 4, 248, 32, 268, 27, 259],⟨areaIndex (0,5,7),true,(5829/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[217, 231, 40, 95, 269, 28, 260],⟨areaIndex (0,5,8),true,(23467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[53, 2, 245, 247, 35, 242, 32],⟨areaIndex (2,3,7),true,(149367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 4, 238, 0, 273, 20, 271],⟨areaIndex (0,1,7),true,(135681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 239, 241, 243, 233, 33],⟨areaIndex (3,7,9),true,(67109/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[217, 30, 233, 235, 29, 28, 4],⟨areaIndex (0,7,8),true,(27939/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(27939/250000)⟩, ⟨areaIndex (3,7,9),true,(67109/500000)⟩, ⟨areaIndex (0,1,7),true,(135681/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(149367/1000000)⟩, ⟨areaIndex (0,5,8),true,(23467/250000)⟩, ⟨areaIndex (0,5,7),true,(5829/62500)⟩,
   ⟨areaIndex (5,7,8),true,(68877/500000)⟩, ⟨areaIndex (3,5,7),true,(154597/1000000)⟩, ⟨areaIndex (4,5,7),true,(19061/125000)⟩,
   ⟨areaIndex (4,7,8),true,(15023/125000)⟩, ⟨areaIndex (3,4,7),true,(329699/1000000)⟩, ⟨areaIndex (2,7,9),true,(63969/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[218, 31, 234, 236, 222, 34],⟨areaIndex (1,4,8),false,(589367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[219, 32, 235, 237, 222, 22],⟨areaIndex (1,5,8),false,(813673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[220, 33, 236, 238, 39, 30, 21],⟨areaIndex (1,8,9),true,(215389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[221, 34, 237, 239, 21, 249],⟨areaIndex (2,3,8),true,(22901/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[222, 35, 238, 240, 18, 17],⟨areaIndex (2,5,8),false,(292919/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[223, 36, 239, 241, 250, 55, 45],⟨areaIndex (2,8,9),true,(28837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[224, 37, 240, 242, 7, 32, 237],⟨areaIndex (7,8,9),true,(14721/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[224, 239, 240, 243, 10, 250, 18],⟨areaIndex (2,7,8),true,(21047/200000)⟩⟩,
   .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [48, 21] ⟨areaIndex (2,4,9),true,(7813/40000)⟩, .regular ⟨.polynomial 27,[11, 9, 258],⟨areaIndex (0,1,8),true,(340437/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[280, 40, 13],⟨areaIndex (0,2,3),true,(381573/1000000)⟩⟩, .regular ⟨.polynomial 28,[281, 272, 22],⟨areaIndex (0,2,9),true,(156969/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(156969/500000)⟩, ⟨areaIndex (0,2,3),true,(381573/1000000)⟩, ⟨areaIndex (0,1,8),true,(340437/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(7813/40000)⟩, ⟨areaIndex (2,7,8),true,(21047/200000)⟩, ⟨areaIndex (7,8,9),true,(14721/125000)⟩,
   ⟨areaIndex (2,8,9),true,(28837/200000)⟩, ⟨areaIndex (2,5,8),false,(292919/500000)⟩, ⟨areaIndex (2,3,8),true,(22901/200000)⟩,
   ⟨areaIndex (1,8,9),true,(215389/1000000)⟩, ⟨areaIndex (1,5,8),false,(813673/1000000)⟩, ⟨areaIndex (1,4,8),false,(589367/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[266, 261, 21],⟨areaIndex (1,4,8),true,(38273/125000)⟩⟩, .regular ⟨.polynomial 31,[264, 262, 19],⟨areaIndex (1,5,8),true,(161877/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 39, 250],⟨areaIndex (2,3,4),true,(303371/1000000)⟩⟩, .regular ⟨.polynomial 33,[258, 256, 23],⟨areaIndex (2,4,5),true,(42311/125000)⟩⟩,
   .regular ⟨.polynomial 34,[257, 8, 22],⟨areaIndex (2,5,8),true,(335989/1000000)⟩⟩, .regular ⟨.polynomial 35,[258, 28, 248],⟨areaIndex (2,5,9),true,(156969/500000)⟩⟩,
   .regular ⟨.polynomial 2,[278, 55, 276, 67, 238],⟨areaIndex (1,2,3),true,(118911/1000000)⟩⟩, .regular ⟨.polynomial 36,[68, 268, 119, 273, 18],⟨areaIndex (1,3,7),true,(34731/250000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 255, 69, 265, 32],⟨areaIndex (1,3,9),true,(37129/250000)⟩⟩, .regular ⟨.polynomial 5,[6, 255, 267, 257, 239],⟨areaIndex (2,3,8),true,(114537/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[268, 257, 267, 39, 34],⟨areaIndex (3,5,9),true,(217523/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 40, 288, 72, 247],⟨areaIndex (1,4,5),true,(2001/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(2001/15625)⟩, ⟨areaIndex (3,5,9),true,(217523/1000000)⟩, ⟨areaIndex (2,3,8),true,(114537/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(37129/250000)⟩, ⟨areaIndex (1,3,7),true,(34731/250000)⟩, ⟨areaIndex (1,2,3),true,(118911/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(156969/500000)⟩, ⟨areaIndex (2,5,8),true,(335989/1000000)⟩, ⟨areaIndex (2,4,5),true,(42311/125000)⟩,
   ⟨areaIndex (2,3,4),true,(303371/1000000)⟩, ⟨areaIndex (1,5,8),true,(161877/500000)⟩, ⟨areaIndex (1,4,8),true,(38273/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[295, 41, 289, 270, 37],⟨areaIndex (0,3,5),true,(23999/250000)⟩⟩, .regular ⟨.polynomial 8,[15, 261, 291, 12, 45],⟨areaIndex (0,4,8),true,(1213/10000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 260, 12, 262, 46],⟨areaIndex (4,5,8),true,(118171/1000000)⟩⟩, .regular ⟨.polynomial 11,[76, 288, 262, 29, 6, 56, 247],⟨areaIndex (0,3,7),true,(140509/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[50, 269, 38, 299, 0, 12, 42],⟨areaIndex (0,4,7),true,(19147/125000)⟩⟩, .regular ⟨.polynomial 42,[78, 11, 264, 44, 8, 13, 43],⟨areaIndex (1,4,9),true,(87163/200000)⟩⟩,
   .regular ⟨.polynomial 47,[279, 12, 23, 45, 27, 271, 25],⟨areaIndex (1,7,9),true,(107701/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 274, 13, 41, 276, 39, 45],⟨areaIndex (4,7,9),true,(98983/500000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 264, 277, 6, 20, 268, 255],⟨areaIndex (2,4,8),true,(96499/1000000)⟩⟩, .regular ⟨.polynomial 39,[268, 16, 24, 267, 278, 6, 45],⟨areaIndex (5,8,9),true,(185311/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[36, 6, 14],⟨areaIndex (0,1,3),true,(207557/500000)⟩⟩, .regular ⟨.polynomial 17,[301, 9, 271],⟨areaIndex (0,3,4),true,(3073/10000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(3073/10000)⟩, ⟨areaIndex (0,1,3),true,(207557/500000)⟩, ⟨areaIndex (5,8,9),true,(185311/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(96499/1000000)⟩, ⟨areaIndex (4,7,9),true,(98983/500000)⟩, ⟨areaIndex (1,7,9),true,(107701/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(87163/200000)⟩, ⟨areaIndex (0,4,7),true,(19147/125000)⟩, ⟨areaIndex (0,3,7),true,(140509/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(118171/1000000)⟩, ⟨areaIndex (0,4,8),true,(1213/10000)⟩, ⟨areaIndex (0,3,5),true,(23999/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[258, 23, 272],⟨areaIndex (1,3,8),false,(495157/1000000)⟩⟩, .regular ⟨.polynomial 45,[288, 6, 268],⟨areaIndex (1,5,9),true,(293701/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 5, 274],⟨areaIndex (2,3,4),true,(76009/250000)⟩⟩, .regular ⟨.polynomial 21,[275, 273, 12],⟨areaIndex (3,4,5),true,(304171/1000000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 39] ⟨areaIndex (0,1,4),true,(28861/200000)⟩, .regular ⟨.polynomial 40,[22],⟨areaIndex (1,2,5),true,(118911/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(695829/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(173991/250000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,3,4),false,(82689/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[226, 294, 45, 47, 33, 303, 39],⟨areaIndex (2,7,9),true,(25657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[273, 15, 307, 48, 10, 95, 281],⟨areaIndex (3,4,7),true,(32989/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[274, 16, 308, 49, 21, 34, 279],⟨areaIndex (4,7,8),true,(60221/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(60221/500000)⟩, ⟨areaIndex (3,4,7),true,(32989/100000)⟩, ⟨areaIndex (2,7,9),true,(25657/200000)⟩,
   ⟨areaIndex (2,3,4),false,(82689/125000)⟩, ⟨areaIndex (2,4,5),false,(173991/250000)⟩, ⟨areaIndex (2,3,5),false,(695829/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(118911/1000000)⟩, ⟨areaIndex (0,1,4),true,(28861/200000)⟩, ⟨areaIndex (3,4,5),true,(304171/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(76009/250000)⟩, ⟨areaIndex (1,5,9),true,(293701/1000000)⟩, ⟨areaIndex (1,3,8),false,(495157/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[274, 51, 20, 318, 313, 32, 8],⟨areaIndex (4,5,7),true,(153189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[274, 3, 310, 319, 24, 295, 26],⟨areaIndex (3,5,7),true,(38789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[275, 4, 311, 320, 54, 33, 16],⟨areaIndex (5,7,8),true,(138567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[273, 4, 305, 31, 325, 26, 316],⟨areaIndex (0,5,7),true,(93311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[274, 288, 39, 152, 326, 27, 317],⟨areaIndex (0,5,8),true,(3761/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[51, 2, 302, 304, 34, 299, 31],⟨areaIndex (2,3,7),true,(149731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 4, 295, 0, 330, 19, 328],⟨areaIndex (0,1,7),true,(136051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 296, 298, 300, 290, 32],⟨areaIndex (3,7,9),true,(67247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[274, 29, 290, 292, 28, 27, 4],⟨areaIndex (0,7,8),true,(14049/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[275, 30, 291, 293, 279, 33],⟨areaIndex (1,4,8),false,(36821/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[276, 31, 292, 294, 37, 28, 20],⟨areaIndex (1,8,9),true,(10869/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[277, 32, 293, 295, 20, 305],⟨areaIndex (2,3,8),true,(114643/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(114643/1000000)⟩, ⟨areaIndex (1,8,9),true,(10869/50000)⟩, ⟨areaIndex (1,4,8),false,(36821/62500)⟩,
   ⟨areaIndex (0,7,8),true,(14049/125000)⟩, ⟨areaIndex (3,7,9),true,(67247/500000)⟩, ⟨areaIndex (0,1,7),true,(136051/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(149731/1000000)⟩, ⟨areaIndex (0,5,8),true,(3761/40000)⟩, ⟨areaIndex (0,5,7),true,(93311/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(138567/1000000)⟩, ⟨areaIndex (3,5,7),true,(38789/250000)⟩, ⟨areaIndex (4,5,7),true,(153189/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[278, 33, 294, 296, 17, 16],⟨areaIndex (2,5,8),false,(292559/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[279, 34, 295, 297, 306, 52, 43],⟨areaIndex (2,8,9),true,(144473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[280, 35, 296, 298, 6, 30, 293],⟨areaIndex (7,8,9),true,(118109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[280, 295, 296, 299, 9, 306, 17],⟨areaIndex (2,7,8),true,(10533/100000)⟩⟩,
   .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 20] ⟨areaIndex (2,4,9),true,(19581/100000)⟩, .regular ⟨.polynomial 27,[10, 8, 314],⟨areaIndex (0,1,8),true,(341443/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[336, 38, 12],⟨areaIndex (0,2,3),true,(9581/25000)⟩⟩, .regular ⟨.polynomial 28,[337, 328, 21],⟨areaIndex (0,2,9),true,(62857/200000)⟩⟩,
   .regular ⟨.polynomial 30,[322, 317, 20],⟨areaIndex (1,4,8),true,(153221/500000)⟩⟩, .regular ⟨.polynomial 31,[320, 318, 18],⟨areaIndex (1,5,8),true,(324567/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 37, 306],⟨areaIndex (2,3,4),true,(152071/500000)⟩⟩, .regular ⟨.polynomial 33,[314, 312, 22],⟨areaIndex (2,4,5),true,(339189/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(339189/1000000)⟩, ⟨areaIndex (2,3,4),true,(152071/500000)⟩, ⟨areaIndex (1,5,8),true,(324567/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(153221/500000)⟩, ⟨areaIndex (0,2,9),true,(62857/200000)⟩, ⟨areaIndex (0,2,3),true,(9581/25000)⟩,
   ⟨areaIndex (0,1,8),true,(341443/1000000)⟩, ⟨areaIndex (2,4,9),true,(19581/100000)⟩, ⟨areaIndex (2,7,8),true,(10533/100000)⟩,
   ⟨areaIndex (7,8,9),true,(118109/1000000)⟩, ⟨areaIndex (2,8,9),true,(144473/1000000)⟩, ⟨areaIndex (2,5,8),false,(292559/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[313, 8, 21],⟨areaIndex (2,5,8),true,(336897/1000000)⟩⟩, .regular ⟨.polynomial 35,[314, 27, 304],⟨areaIndex (2,5,9),true,(62857/200000)⟩⟩,
   .regular ⟨.polynomial 2,[334, 53, 332, 123, 294],⟨areaIndex (1,2,3),true,(23873/200000)⟩⟩, .regular ⟨.polynomial 36,[124, 324, 175, 329, 17],⟨areaIndex (1,3,7),true,(138979/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 311, 125, 321, 31],⟨areaIndex (1,3,9),true,(149083/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 311, 323, 313, 295],⟨areaIndex (2,3,8),true,(114659/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[324, 313, 323, 38, 33],⟨areaIndex (3,5,9),true,(218191/1000000)⟩⟩, .regular ⟨.polynomial 7,[38, 39, 344, 128, 303],⟨areaIndex (1,4,5),true,(2573/20000)⟩⟩,
   .regular ⟨.polynomial 41,[351, 40, 345, 326, 36],⟨areaIndex (0,3,5),true,(96227/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 317, 347, 12, 44],⟨areaIndex (0,4,8),true,(24337/200000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 316, 12, 318, 45],⟨areaIndex (4,5,8),true,(23703/200000)⟩⟩, .regular ⟨.polynomial 11,[132, 344, 318, 28, 6, 54, 303],⟨areaIndex (0,3,7),true,(14101/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(14101/100000)⟩, ⟨areaIndex (4,5,8),true,(23703/200000)⟩, ⟨areaIndex (0,4,8),true,(24337/200000)⟩,
   ⟨areaIndex (0,3,5),true,(96227/1000000)⟩, ⟨areaIndex (1,4,5),true,(2573/20000)⟩, ⟨areaIndex (3,5,9),true,(218191/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(114659/1000000)⟩, ⟨areaIndex (1,3,9),true,(149083/1000000)⟩, ⟨areaIndex (1,3,7),true,(138979/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(23873/200000)⟩, ⟨areaIndex (2,5,9),true,(62857/200000)⟩, ⟨areaIndex (2,5,8),true,(336897/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[48, 325, 37, 355, 0, 12, 41],⟨areaIndex (0,4,7),true,(153899/1000000)⟩⟩, .regular ⟨.polynomial 42,[134, 11, 320, 43, 8, 13, 42],⟨areaIndex (1,4,9),true,(54697/125000)⟩⟩,
   .regular ⟨.polynomial 47,[335, 12, 23, 44, 27, 327, 25],⟨areaIndex (1,7,9),true,(54253/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 330, 13, 40, 332, 38, 44],⟨areaIndex (4,7,9),true,(198637/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 320, 333, 6, 20, 324, 311],⟨areaIndex (2,4,8),true,(96783/1000000)⟩⟩, .regular ⟨.polynomial 39,[324, 16, 24, 323, 334, 6, 44],⟨areaIndex (5,8,9),true,(4657/25000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 6, 14],⟨areaIndex (0,1,3),true,(10401/25000)⟩⟩, .regular ⟨.polynomial 17,[357, 9, 327],⟨areaIndex (0,3,4),true,(61537/200000)⟩⟩,
   .regular ⟨.polynomial 19,[314, 23, 328],⟨areaIndex (1,3,8),false,(494899/1000000)⟩⟩, .regular ⟨.polynomial 45,[344, 6, 324],⟨areaIndex (1,5,9),true,(147253/500000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 5, 330],⟨areaIndex (2,3,4),true,(152221/500000)⟩⟩, .regular ⟨.polynomial 21,[331, 329, 12],⟨areaIndex (3,4,5),true,(60903/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(60903/200000)⟩, ⟨areaIndex (2,3,4),true,(152221/500000)⟩, ⟨areaIndex (1,5,9),true,(147253/500000)⟩,
   ⟨areaIndex (1,3,8),false,(494899/1000000)⟩, ⟨areaIndex (0,3,4),true,(61537/200000)⟩, ⟨areaIndex (0,1,3),true,(10401/25000)⟩,
   ⟨areaIndex (5,8,9),true,(4657/25000)⟩, ⟨areaIndex (2,4,8),true,(96783/1000000)⟩, ⟨areaIndex (4,7,9),true,(198637/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(54253/500000)⟩, ⟨areaIndex (1,4,9),true,(54697/125000)⟩, ⟨areaIndex (0,4,7),true,(153899/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.support 22 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 38] ⟨areaIndex (0,1,4),true,(144809/1000000)⟩, .regular ⟨.polynomial 40,[22],⟨areaIndex (1,2,5),true,(23873/200000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(139097/200000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(347779/500000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,3,4),false,(660811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[282, 350, 44, 46, 33, 359, 39],⟨areaIndex (2,7,9),true,(128401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[329, 15, 363, 47, 10, 151, 337],⟨areaIndex (3,4,7),true,(20623/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[330, 16, 364, 48, 21, 34, 335],⟨areaIndex (4,7,8),true,(30137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[330, 50, 20, 374, 369, 32, 8],⟨areaIndex (4,5,7),true,(153471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[330, 3, 366, 375, 24, 351, 26],⟨areaIndex (3,5,7),true,(77707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[331, 4, 367, 376, 53, 33, 16],⟨areaIndex (5,7,8),true,(138933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[329, 4, 361, 31, 381, 26, 372],⟨areaIndex (0,5,7),true,(18667/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(18667/200000)⟩, ⟨areaIndex (5,7,8),true,(138933/1000000)⟩, ⟨areaIndex (3,5,7),true,(77707/500000)⟩,
   ⟨areaIndex (4,5,7),true,(153471/1000000)⟩, ⟨areaIndex (4,7,8),true,(30137/250000)⟩, ⟨areaIndex (3,4,7),true,(20623/62500)⟩,
   ⟨areaIndex (2,7,9),true,(128401/1000000)⟩, ⟨areaIndex (2,3,4),false,(660811/1000000)⟩, ⟨areaIndex (2,4,5),false,(347779/500000)⟩,
   ⟨areaIndex (2,3,5),false,(139097/200000)⟩, ⟨areaIndex (1,2,5),true,(23873/200000)⟩, ⟨areaIndex (0,1,4),true,(144809/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[330, 344, 39, 208, 382, 27, 373],⟨areaIndex (0,5,8),true,(18821/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[107, 2, 358, 360, 34, 355, 31],⟨areaIndex (2,3,7),true,(74949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 4, 351, 0, 386, 19, 384],⟨areaIndex (0,1,7),true,(34049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 352, 354, 356, 346, 32],⟨areaIndex (3,7,9),true,(134607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[330, 29, 346, 348, 28, 27, 4],⟨areaIndex (0,7,8),true,(28163/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[331, 30, 347, 349, 335, 33],⟨areaIndex (1,4,8),false,(589043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[332, 31, 348, 350, 37, 28, 20],⟨areaIndex (1,8,9),true,(8727/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[333, 32, 349, 351, 20, 361],⟨areaIndex (2,3,8),true,(114707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[334, 33, 350, 352, 17, 16],⟨areaIndex (2,5,8),false,(584789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[335, 34, 351, 353, 362, 52, 43],⟨areaIndex (2,8,9),true,(28921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[336, 35, 352, 354, 6, 30, 349],⟨areaIndex (7,8,9),true,(118263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[336, 351, 352, 355, 9, 362, 17],⟨areaIndex (2,7,8),true,(13171/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13171/125000)⟩, ⟨areaIndex (7,8,9),true,(118263/1000000)⟩, ⟨areaIndex (2,8,9),true,(28921/200000)⟩,
   ⟨areaIndex (2,5,8),false,(584789/1000000)⟩, ⟨areaIndex (2,3,8),true,(114707/1000000)⟩, ⟨areaIndex (1,8,9),true,(8727/40000)⟩,
   ⟨areaIndex (1,4,8),false,(589043/1000000)⟩, ⟨areaIndex (0,7,8),true,(28163/250000)⟩, ⟨areaIndex (3,7,9),true,(134607/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(34049/250000)⟩, ⟨areaIndex (2,3,7),true,(74949/500000)⟩, ⟨areaIndex (0,5,8),true,(18821/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 20] ⟨areaIndex (2,4,9),true,(39219/200000)⟩, .regular ⟨.polynomial 27,[10, 8, 370],⟨areaIndex (0,1,8),true,(42731/125000)⟩⟩,
   .regular ⟨.polynomial 46,[392, 38, 12],⟨areaIndex (0,2,3),true,(95977/250000)⟩⟩, .regular ⟨.polynomial 28,[393, 384, 21],⟨areaIndex (0,2,9),true,(314401/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[378, 373, 20],⟨areaIndex (1,4,8),true,(76637/250000)⟩⟩, .regular ⟨.polynomial 31,[376, 374, 18],⟨areaIndex (1,5,8),true,(324933/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 37, 362],⟨areaIndex (2,3,4),true,(30449/100000)⟩⟩, .regular ⟨.polynomial 33,[370, 368, 22],⟨areaIndex (2,4,5),true,(339471/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[369, 8, 21],⟨areaIndex (2,5,8),true,(337301/1000000)⟩⟩, .regular ⟨.polynomial 35,[370, 27, 360],⟨areaIndex (2,5,9),true,(314401/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[390, 53, 388, 179, 350],⟨areaIndex (1,2,3),true,(59771/500000)⟩⟩, .regular ⟨.polynomial 36,[180, 380, 231, 385, 17],⟨areaIndex (1,3,7),true,(139001/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(139001/1000000)⟩, ⟨areaIndex (1,2,3),true,(59771/500000)⟩, ⟨areaIndex (2,5,9),true,(314401/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(337301/1000000)⟩, ⟨areaIndex (2,4,5),true,(339471/1000000)⟩, ⟨areaIndex (2,3,4),true,(30449/100000)⟩,
   ⟨areaIndex (1,5,8),true,(324933/1000000)⟩, ⟨areaIndex (1,4,8),true,(76637/250000)⟩, ⟨areaIndex (0,2,9),true,(314401/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(95977/250000)⟩, ⟨areaIndex (0,1,8),true,(42731/125000)⟩, ⟨areaIndex (2,4,9),true,(39219/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 3,[1, 367, 181, 377, 31],⟨areaIndex (1,3,9),true,(37329/250000)⟩⟩, .regular ⟨.polynomial 5,[6, 367, 379, 369, 351],⟨areaIndex (2,3,8),true,(22943/200000)⟩⟩,
   .regular ⟨.polynomial 6,[380, 369, 379, 38, 33],⟨areaIndex (3,5,9),true,(21847/100000)⟩⟩, .regular ⟨.polynomial 7,[38, 39, 400, 184, 359],⟨areaIndex (1,4,5),true,(128889/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[407, 40, 401, 382, 36],⟨areaIndex (0,3,5),true,(96329/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 373, 403, 12, 44],⟨areaIndex (0,4,8),true,(30461/250000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 372, 12, 374, 45],⟨areaIndex (4,5,8),true,(59333/500000)⟩⟩, .regular ⟨.polynomial 11,[188, 400, 374, 28, 6, 54, 359],⟨areaIndex (0,3,7),true,(4413/31250)⟩⟩,
   .regular ⟨.polynomial 38,[48, 381, 37, 411, 0, 12, 41],⟨areaIndex (0,4,7),true,(30839/200000)⟩⟩, .regular ⟨.polynomial 42,[190, 11, 376, 43, 8, 13, 42],⟨areaIndex (1,4,9),true,(219133/500000)⟩⟩,
   .regular ⟨.polynomial 47,[391, 12, 23, 44, 27, 383, 25],⟨areaIndex (1,7,9),true,(21767/200000)⟩⟩, .regular ⟨.polynomial 43,[8, 386, 13, 40, 388, 38, 44],⟨areaIndex (4,7,9),true,(198901/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(198901/1000000)⟩, ⟨areaIndex (1,7,9),true,(21767/200000)⟩, ⟨areaIndex (1,4,9),true,(219133/500000)⟩,
   ⟨areaIndex (0,4,7),true,(30839/200000)⟩, ⟨areaIndex (0,3,7),true,(4413/31250)⟩, ⟨areaIndex (4,5,8),true,(59333/500000)⟩,
   ⟨areaIndex (0,4,8),true,(30461/250000)⟩, ⟨areaIndex (0,3,5),true,(96329/1000000)⟩, ⟨areaIndex (1,4,5),true,(128889/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(21847/100000)⟩, ⟨areaIndex (2,3,8),true,(22943/200000)⟩, ⟨areaIndex (1,3,9),true,(37329/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 48,[21, 376, 389, 6, 20, 380, 367],⟨areaIndex (2,4,8),true,(48447/500000)⟩⟩, .regular ⟨.polynomial 39,[380, 16, 24, 379, 390, 6, 44],⟨areaIndex (5,8,9),true,(186709/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 6, 14],⟨areaIndex (0,1,3),true,(416413/1000000)⟩⟩, .regular ⟨.polynomial 17,[413, 9, 383],⟨areaIndex (0,3,4),true,(76961/250000)⟩⟩,
   .regular ⟨.polynomial 19,[370, 23, 384],⟨areaIndex (1,3,8),false,(494793/1000000)⟩⟩, .regular ⟨.polynomial 45,[400, 6, 380],⟨areaIndex (1,5,9),true,(58967/200000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 5, 386],⟨areaIndex (2,3,4),true,(304609/1000000)⟩⟩, .regular ⟨.polynomial 21,[387, 385, 12],⟨areaIndex (3,4,5),true,(152333/500000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 38] ⟨areaIndex (0,1,4),true,(36253/250000)⟩, .regular ⟨.polynomial 40,[22],⟨areaIndex (1,2,5),true,(59771/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(347667/500000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(695391/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(695391/1000000)⟩, ⟨areaIndex (2,3,5),false,(347667/500000)⟩, ⟨areaIndex (1,2,5),true,(59771/500000)⟩,
   ⟨areaIndex (0,1,4),true,(36253/250000)⟩, ⟨areaIndex (3,4,5),true,(152333/500000)⟩, ⟨areaIndex (2,3,4),true,(304609/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(58967/200000)⟩, ⟨areaIndex (1,3,8),false,(494793/1000000)⟩, ⟨areaIndex (0,3,4),true,(76961/250000)⟩,
   ⟨areaIndex (0,1,3),true,(416413/1000000)⟩, ⟨areaIndex (5,8,9),true,(186709/1000000)⟩, ⟨areaIndex (2,4,8),true,(48447/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 24,[28],⟨areaIndex (2,3,4),false,(660529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[338, 406, 44, 46, 33, 415, 39],⟨areaIndex (2,7,9),true,(2007/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[385, 15, 419, 47, 10, 207, 393],⟨areaIndex (3,4,7),true,(33/100)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[386, 16, 420, 48, 21, 34, 391],⟨areaIndex (4,7,8),true,(7537/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[386, 50, 20, 430, 425, 32, 8],⟨areaIndex (4,5,7),true,(38397/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[386, 3, 422, 431, 24, 407, 26],⟨areaIndex (3,5,7),true,(77763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[387, 4, 423, 432, 53, 33, 16],⟨areaIndex (5,7,8),true,(4347/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[385, 4, 417, 31, 437, 26, 428],⟨areaIndex (0,5,7),true,(46673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[386, 400, 39, 264, 438, 27, 429],⟨areaIndex (0,5,8),true,(94141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[163, 2, 414, 416, 34, 411, 31],⟨areaIndex (2,3,7),true,(149969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 4, 407, 0, 442, 19, 440],⟨areaIndex (0,1,7),true,(2129/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 408, 410, 412, 402, 32],⟨areaIndex (3,7,9),true,(26931/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(26931/200000)⟩, ⟨areaIndex (0,1,7),true,(2129/15625)⟩, ⟨areaIndex (2,3,7),true,(149969/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(94141/1000000)⟩, ⟨areaIndex (0,5,7),true,(46673/500000)⟩, ⟨areaIndex (5,7,8),true,(4347/31250)⟩,
   ⟨areaIndex (3,5,7),true,(77763/500000)⟩, ⟨areaIndex (4,5,7),true,(38397/250000)⟩, ⟨areaIndex (4,7,8),true,(7537/62500)⟩,
   ⟨areaIndex (3,4,7),true,(33/100)⟩, ⟨areaIndex (2,7,9),true,(2007/15625)⟩, ⟨areaIndex (2,3,4),false,(660529/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[386, 29, 402, 404, 28, 27, 4],⟨areaIndex (0,7,8),true,(112761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[387, 30, 403, 405, 391, 33],⟨areaIndex (1,4,8),false,(117801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[388, 31, 404, 406, 37, 28, 20],⟨areaIndex (1,8,9),true,(3414/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[389, 32, 405, 407, 20, 417],⟨areaIndex (2,3,8),true,(57367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[390, 33, 406, 408, 17, 16],⟨areaIndex (2,5,8),false,(146163/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[391, 34, 407, 409, 418, 52, 43],⟨areaIndex (2,8,9),true,(144669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[392, 35, 408, 410, 6, 30, 405],⟨areaIndex (7,8,9),true,(4733/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[392, 407, 408, 411, 9, 418, 17],⟨areaIndex (2,7,8),true,(13173/125000)⟩⟩,
   .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 20] ⟨areaIndex (2,4,9),true,(49049/250000)⟩, .regular ⟨.polynomial 27,[10, 8, 426],⟨areaIndex (0,1,8),true,(342017/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[448, 38, 12],⟨areaIndex (0,2,3),true,(76837/200000)⟩⟩, .regular ⟨.polynomial 28,[449, 440, 21],⟨areaIndex (0,2,9),true,(19653/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(19653/62500)⟩, ⟨areaIndex (0,2,3),true,(76837/200000)⟩, ⟨areaIndex (0,1,8),true,(342017/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(49049/250000)⟩, ⟨areaIndex (2,7,8),true,(13173/125000)⟩, ⟨areaIndex (7,8,9),true,(4733/40000)⟩,
   ⟨areaIndex (2,8,9),true,(144669/1000000)⟩, ⟨areaIndex (2,5,8),false,(146163/250000)⟩, ⟨areaIndex (2,3,8),true,(57367/500000)⟩,
   ⟨areaIndex (1,8,9),true,(3414/15625)⟩, ⟨areaIndex (1,4,8),false,(117801/200000)⟩, ⟨areaIndex (0,7,8),true,(112761/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[434, 429, 20],⟨areaIndex (1,4,8),true,(9581/31250)⟩⟩, .regular ⟨.polynomial 31,[432, 430, 18],⟨areaIndex (1,5,8),true,(20319/62500)⟩⟩,
   .regular ⟨.polynomial 32,[10, 37, 418],⟨areaIndex (2,3,4),true,(76157/250000)⟩⟩, .regular ⟨.polynomial 33,[426, 424, 22],⟨areaIndex (2,4,5),true,(84897/250000)⟩⟩,
   .regular ⟨.polynomial 34,[425, 8, 21],⟨areaIndex (2,5,8),true,(21093/62500)⟩⟩, .regular ⟨.polynomial 35,[426, 27, 416],⟨areaIndex (2,5,9),true,(19653/62500)⟩⟩,
   .regular ⟨.polynomial 2,[446, 53, 444, 235, 406],⟨areaIndex (1,2,3),true,(23923/200000)⟩⟩, .regular ⟨.polynomial 36,[236, 436, 287, 441, 17],⟨areaIndex (1,3,7),true,(13901/100000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 423, 237, 433, 31],⟨areaIndex (1,3,9),true,(14941/100000)⟩⟩, .regular ⟨.polynomial 5,[6, 423, 435, 425, 407],⟨areaIndex (2,3,8),true,(114737/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[436, 425, 435, 38, 33],⟨areaIndex (3,5,9),true,(43717/200000)⟩⟩, .regular ⟨.polynomial 7,[38, 39, 456, 240, 415],⟨areaIndex (1,4,5),true,(32247/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(32247/250000)⟩, ⟨areaIndex (3,5,9),true,(43717/200000)⟩, ⟨areaIndex (2,3,8),true,(114737/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(14941/100000)⟩, ⟨areaIndex (1,3,7),true,(13901/100000)⟩, ⟨areaIndex (1,2,3),true,(23923/200000)⟩,
   ⟨areaIndex (2,5,9),true,(19653/62500)⟩, ⟨areaIndex (2,5,8),true,(21093/62500)⟩, ⟨areaIndex (2,4,5),true,(84897/250000)⟩,
   ⟨areaIndex (2,3,4),true,(76157/250000)⟩, ⟨areaIndex (1,5,8),true,(20319/62500)⟩, ⟨areaIndex (1,4,8),true,(9581/31250)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 41,[463, 40, 457, 438, 36],⟨areaIndex (0,3,5),true,(24093/250000)⟩⟩, .regular ⟨.polynomial 8,[15, 429, 459, 12, 44],⟨areaIndex (0,4,8),true,(12191/100000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 428, 12, 430, 45],⟨areaIndex (4,5,8),true,(118731/1000000)⟩⟩, .regular ⟨.polynomial 11,[244, 456, 430, 28, 6, 54, 415],⟨areaIndex (0,3,7),true,(141301/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[48, 437, 37, 467, 0, 12, 41],⟨areaIndex (0,4,7),true,(154319/1000000)⟩⟩, .regular ⟨.polynomial 42,[246, 11, 432, 43, 8, 13, 42],⟨areaIndex (1,4,9),true,(438551/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[447, 12, 23, 44, 27, 439, 25],⟨areaIndex (1,7,9),true,(13621/125000)⟩⟩, .regular ⟨.polynomial 43,[8, 442, 13, 40, 444, 38, 44],⟨areaIndex (4,7,9),true,(49753/250000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 432, 445, 6, 20, 436, 423],⟨areaIndex (2,4,8),true,(4847/50000)⟩⟩, .regular ⟨.polynomial 39,[436, 16, 24, 435, 446, 6, 44],⟨areaIndex (5,8,9),true,(186891/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 6, 14],⟨areaIndex (0,1,3),true,(416567/1000000)⟩⟩, .regular ⟨.polynomial 17,[469, 9, 439],⟨areaIndex (0,3,4),true,(30791/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(30791/100000)⟩, ⟨areaIndex (0,1,3),true,(416567/1000000)⟩, ⟨areaIndex (5,8,9),true,(186891/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(4847/50000)⟩, ⟨areaIndex (4,7,9),true,(49753/250000)⟩, ⟨areaIndex (1,7,9),true,(13621/125000)⟩,
   ⟨areaIndex (1,4,9),true,(438551/1000000)⟩, ⟨areaIndex (0,4,7),true,(154319/1000000)⟩, ⟨areaIndex (0,3,7),true,(141301/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(118731/1000000)⟩, ⟨areaIndex (0,4,8),true,(12191/100000)⟩, ⟨areaIndex (0,3,5),true,(24093/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 19,[426, 23, 440],⟨areaIndex (1,3,8),false,(494749/1000000)⟩⟩, .regular ⟨.polynomial 45,[456, 6, 436],⟨areaIndex (1,5,9),true,(36871/125000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 5, 442],⟨areaIndex (2,3,4),true,(304677/1000000)⟩⟩, .regular ⟨.polynomial 21,[443, 441, 12],⟨areaIndex (3,4,5),true,(304731/1000000)⟩⟩,
   .support 22 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 38] ⟨areaIndex (0,1,4),true,(18137/125000)⟩, .regular ⟨.polynomial 40,[22],⟨areaIndex (1,2,5),true,(23923/200000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(695269/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(695323/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (2,3,4),false,(165103/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[394, 462, 44, 46, 33, 471, 39],⟨areaIndex (2,7,9),true,(128469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[441, 15, 475, 47, 10, 263, 449],⟨areaIndex (3,4,7),true,(330013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[442, 16, 476, 48, 21, 34, 447],⟨areaIndex (4,7,8),true,(12061/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(12061/100000)⟩, ⟨areaIndex (3,4,7),true,(330013/1000000)⟩, ⟨areaIndex (2,7,9),true,(128469/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(165103/250000)⟩, ⟨areaIndex (2,4,5),false,(695323/1000000)⟩, ⟨areaIndex (2,3,5),false,(695269/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(23923/200000)⟩, ⟨areaIndex (0,1,4),true,(18137/125000)⟩, ⟨areaIndex (3,4,5),true,(304731/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(304677/1000000)⟩, ⟨areaIndex (1,5,9),true,(36871/125000)⟩, ⟨areaIndex (1,3,8),false,(494749/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[442, 50, 20, 486, 481, 32, 8],⟨areaIndex (4,5,7),true,(38409/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[442, 3, 478, 487, 24, 463, 26],⟨areaIndex (3,5,7),true,(155573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[443, 4, 479, 488, 53, 33, 16],⟨areaIndex (5,7,8),true,(139179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[441, 4, 473, 31, 493, 26, 484],⟨areaIndex (0,5,7),true,(1867/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[442, 456, 39, 320, 494, 27, 485],⟨areaIndex (0,5,8),true,(18831/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[219, 2, 470, 472, 34, 467, 31],⟨areaIndex (2,3,7),true,(74999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 4, 463, 0, 498, 19, 496],⟨areaIndex (0,1,7),true,(3407/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 6, 464, 466, 468, 458, 32],⟨areaIndex (3,7,9),true,(67337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[442, 29, 458, 460, 28, 27, 4],⟨areaIndex (0,7,8),true,(22561/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[443, 30, 459, 461, 447, 33],⟨areaIndex (1,4,8),false,(588989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[444, 31, 460, 462, 37, 28, 20],⟨areaIndex (1,8,9),true,(218627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[445, 32, 461, 463, 20, 473],⟨areaIndex (2,3,8),true,(22949/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(22949/200000)⟩, ⟨areaIndex (1,8,9),true,(218627/1000000)⟩, ⟨areaIndex (1,4,8),false,(588989/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(22561/200000)⟩, ⟨areaIndex (3,7,9),true,(67337/500000)⟩, ⟨areaIndex (0,1,7),true,(3407/25000)⟩,
   ⟨areaIndex (2,3,7),true,(74999/500000)⟩, ⟨areaIndex (0,5,8),true,(18831/200000)⟩, ⟨areaIndex (0,5,7),true,(1867/20000)⟩,
   ⟨areaIndex (5,7,8),true,(139179/1000000)⟩, ⟨areaIndex (3,5,7),true,(155573/1000000)⟩, ⟨areaIndex (4,5,7),true,(38409/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[446, 33, 462, 464, 17, 16],⟨areaIndex (2,5,8),false,(146149/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[447, 34, 463, 465, 474, 52, 43],⟨areaIndex (2,8,9),true,(144693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[448, 35, 464, 466, 6, 30, 461],⟨areaIndex (7,8,9),true,(7397/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[448, 463, 464, 467, 9, 474, 17],⟨areaIndex (2,7,8),true,(105391/1000000)⟩⟩,
   .support 25 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 20] ⟨areaIndex (2,4,9),true,(196237/1000000)⟩, .regular ⟨.polynomial 27,[10, 8, 482],⟨areaIndex (0,1,8),true,(68417/200000)⟩⟩,
   .regular ⟨.polynomial 46,[504, 38, 12],⟨areaIndex (0,2,3),true,(384299/1000000)⟩⟩, .regular ⟨.polynomial 28,[505, 496, 21],⟨areaIndex (0,2,9),true,(314469/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[490, 485, 20],⟨areaIndex (1,4,8),true,(30661/100000)⟩⟩, .regular ⟨.polynomial 31,[488, 486, 18],⟨areaIndex (1,5,8),true,(325179/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 37, 474],⟨areaIndex (2,3,4),true,(60937/200000)⟩⟩, .regular ⟨.polynomial 33,[482, 480, 22],⟨areaIndex (2,4,5),true,(84909/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(84909/250000)⟩, ⟨areaIndex (2,3,4),true,(60937/200000)⟩, ⟨areaIndex (1,5,8),true,(325179/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(30661/100000)⟩, ⟨areaIndex (0,2,9),true,(314469/1000000)⟩, ⟨areaIndex (0,2,3),true,(384299/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(68417/200000)⟩, ⟨areaIndex (2,4,9),true,(196237/1000000)⟩, ⟨areaIndex (2,7,8),true,(105391/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(7397/62500)⟩, ⟨areaIndex (2,8,9),true,(144693/1000000)⟩, ⟨areaIndex (2,5,8),false,(146149/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 34,[481, 8, 21],⟨areaIndex (2,5,8),true,(33757/100000)⟩⟩, .regular ⟨.polynomial 35,[482, 27, 472],⟨areaIndex (2,5,9),true,(314469/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[502, 53, 500, 291, 462],⟨areaIndex (1,2,3),true,(29911/250000)⟩⟩, .regular ⟨.polynomial 36,[292, 492, 343, 497, 17],⟨areaIndex (1,3,7),true,(69507/500000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 479, 293, 489, 31],⟨areaIndex (1,3,9),true,(149449/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 479, 491, 481, 463],⟨areaIndex (2,3,8),true,(57373/500000)⟩⟩,
   .regular ⟨.polynomial 6,[492, 481, 491, 38, 33],⟨areaIndex (3,5,9),true,(218633/1000000)⟩⟩, .regular ⟨.polynomial 7,[38, 39, 512, 296, 471],⟨areaIndex (1,4,5),true,(129029/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[519, 40, 513, 494, 36],⟨areaIndex (0,3,5),true,(9639/100000)⟩⟩, .regular ⟨.polynomial 8,[15, 485, 515, 12, 44],⟨areaIndex (0,4,8),true,(121937/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 484, 12, 486, 45],⟨areaIndex (4,5,8),true,(118759/1000000)⟩⟩, .regular ⟨.polynomial 11,[300, 512, 486, 28, 6, 54, 471],⟨areaIndex (0,3,7),true,(17667/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(17667/125000)⟩, ⟨areaIndex (4,5,8),true,(118759/1000000)⟩, ⟨areaIndex (0,4,8),true,(121937/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(9639/100000)⟩, ⟨areaIndex (1,4,5),true,(129029/1000000)⟩, ⟨areaIndex (3,5,9),true,(218633/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(57373/500000)⟩, ⟨areaIndex (1,3,9),true,(149449/1000000)⟩, ⟨areaIndex (1,3,7),true,(69507/500000)⟩,
   ⟨areaIndex (1,2,3),true,(29911/250000)⟩, ⟨areaIndex (2,5,9),true,(314469/1000000)⟩, ⟨areaIndex (2,5,8),true,(33757/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 38,[48, 493, 37, 523, 0, 12, 41],⟨areaIndex (0,4,7),true,(154371/1000000)⟩⟩, .regular ⟨.polynomial 42,[302, 11, 488, 43, 8, 13, 42],⟨areaIndex (1,4,9),true,(27417/62500)⟩⟩,
   .regular ⟨.polynomial 47,[503, 12, 23, 44, 27, 495, 25],⟨areaIndex (1,7,9),true,(109023/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 498, 13, 40, 500, 38, 44],⟨areaIndex (4,7,9),true,(199059/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 488, 501, 6, 20, 492, 479],⟨areaIndex (2,4,8),true,(96959/1000000)⟩⟩, .regular ⟨.polynomial 39,[492, 16, 24, 491, 502, 6, 44],⟨areaIndex (5,8,9),true,(186969/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 6, 14],⟨areaIndex (0,1,3),true,(41663/100000)⟩⟩, .regular ⟨.polynomial 17,[525, 9, 495],⟨areaIndex (0,3,4),true,(307937/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[482, 23, 496],⟨areaIndex (1,3,8),false,(494731/1000000)⟩⟩, .regular ⟨.polynomial 45,[512, 6, 492],⟨areaIndex (1,5,9),true,(295023/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 5, 498],⟨areaIndex (2,3,4),true,(60941/200000)⟩⟩, .regular ⟨.polynomial 21,[499, 497, 12],⟨areaIndex (3,4,5),true,(304759/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(304759/1000000)⟩, ⟨areaIndex (2,3,4),true,(60941/200000)⟩, ⟨areaIndex (1,5,9),true,(295023/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(494731/1000000)⟩, ⟨areaIndex (0,3,4),true,(307937/1000000)⟩, ⟨areaIndex (0,1,3),true,(41663/100000)⟩,
   ⟨areaIndex (5,8,9),true,(186969/1000000)⟩, ⟨areaIndex (2,4,8),true,(96959/1000000)⟩, ⟨areaIndex (4,7,9),true,(199059/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(109023/1000000)⟩, ⟨areaIndex (1,4,9),true,(27417/62500)⟩, ⟨areaIndex (0,4,7),true,(154371/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 40,[21],⟨areaIndex (1,2,5),true,(29911/250000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (2,3,5),false,(695241/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(139059/200000)⟩⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (2,3,4),false,(165091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[449, 517, 43, 45, 32, 526, 38],⟨areaIndex (2,7,9),true,(128477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[496, 14, 530, 46, 9, 318, 504],⟨areaIndex (3,4,7),true,(330019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[497, 15, 531, 47, 20, 33, 502],⟨areaIndex (4,7,8),true,(60309/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[497, 49, 19, 541, 536, 31, 7],⟨areaIndex (4,5,7),true,(19207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[497, 3, 533, 542, 23, 518, 25],⟨areaIndex (3,5,7),true,(155593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[498, 4, 534, 543, 52, 32, 15],⟨areaIndex (5,7,8),true,(139211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[496, 4, 528, 30, 548, 25, 539],⟨areaIndex (0,5,7),true,(11669/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[273, 1, 524, 526, 32, 521, 29],⟨areaIndex (2,3,7),true,(150009/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(150009/1000000)⟩, ⟨areaIndex (0,5,7),true,(11669/125000)⟩, ⟨areaIndex (5,7,8),true,(139211/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(155593/1000000)⟩, ⟨areaIndex (4,5,7),true,(19207/125000)⟩, ⟨areaIndex (4,7,8),true,(60309/500000)⟩,
   ⟨areaIndex (3,4,7),true,(330019/1000000)⟩, ⟨areaIndex (2,7,9),true,(128477/1000000)⟩, ⟨areaIndex (2,3,4),false,(165091/250000)⟩,
   ⟨areaIndex (2,4,5),false,(139059/200000)⟩, ⟨areaIndex (2,3,5),false,(695241/1000000)⟩, ⟨areaIndex (1,2,5),true,(29911/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 3, 517, 0, 552, 17, 550],⟨areaIndex (0,1,7),true,(13629/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 5, 518, 520, 522, 512, 30],⟨areaIndex (3,7,9),true,(67341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[496, 27, 512, 514, 26, 25, 3],⟨areaIndex (0,7,8),true,(14103/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[497, 28, 513, 515, 501, 31],⟨areaIndex (1,4,8),false,(294491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[498, 29, 514, 516, 35, 26, 18],⟨areaIndex (1,8,9),true,(109341/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[499, 30, 515, 517, 15, 14],⟨areaIndex (2,5,8),false,(146143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[500, 31, 516, 518, 4, 26, 513],⟨areaIndex (7,8,9),true,(118363/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 4, 532],⟨areaIndex (0,1,8),true,(171057/500000)⟩⟩,
   .regular ⟨.polynomial 46,[554, 32, 8],⟨areaIndex (0,2,3),true,(76869/200000)⟩⟩, .regular ⟨.polynomial 28,[555, 546, 16],⟨areaIndex (0,2,9),true,(314477/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[540, 535, 15],⟨areaIndex (1,4,8),true,(153309/500000)⟩⟩, .regular ⟨.polynomial 35,[528, 18, 518],⟨areaIndex (2,5,9),true,(314477/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(314477/1000000)⟩, ⟨areaIndex (1,4,8),true,(153309/500000)⟩, ⟨areaIndex (0,2,9),true,(314477/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(76869/200000)⟩, ⟨areaIndex (0,1,8),true,(171057/500000)⟩, ⟨areaIndex (7,8,9),true,(118363/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(146143/250000)⟩, ⟨areaIndex (1,8,9),true,(109341/500000)⟩, ⟨areaIndex (1,4,8),false,(294491/500000)⟩,
   ⟨areaIndex (0,7,8),true,(14103/125000)⟩, ⟨areaIndex (3,7,9),true,(67341/500000)⟩, ⟨areaIndex (0,1,7),true,(13629/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 2,[548, 43, 546, 337, 508],⟨areaIndex (1,2,3),true,(14957/125000)⟩⟩, .regular ⟨.polynomial 36,[338, 538, 389, 543, 9],⟨areaIndex (1,3,7),true,(27803/200000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 525, 30, 535, 22],⟨areaIndex (0,3,9),true,(823/4000)⟩⟩, .regular ⟨.polynomial 3,[2, 526, 340, 536, 23],⟨areaIndex (1,3,9),true,(29893/200000)⟩⟩,
   .regular ⟨.polynomial 41,[563, 28, 557, 538, 25],⟨areaIndex (0,3,5),true,(48199/500000)⟩⟩, .regular ⟨.polynomial 8,[9, 529, 559, 6, 32],⟨areaIndex (0,4,8),true,(121949/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[343, 555, 529, 17, 2, 41, 514],⟨areaIndex (0,3,7),true,(2827/20000)⟩⟩, .regular ⟨.polynomial 47,[544, 7, 12, 30, 14, 536, 13],⟨areaIndex (1,7,9),true,(21809/200000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 528, 541, 2, 10, 532, 519],⟨areaIndex (2,4,8),true,(96967/1000000)⟩⟩, .regular ⟨.polynomial 17,[563, 3, 533],⟨areaIndex (0,3,4),true,(307949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[525, 2, 559, 21, 0, 347, 533],⟨areaIndex (3,4,7),true,(330021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[521, 0, 553, 9, 573, 6, 564],⟨areaIndex (0,5,7),true,(93353/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(93353/1000000)⟩, ⟨areaIndex (3,4,7),true,(330021/1000000)⟩, ⟨areaIndex (0,3,4),true,(307949/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(96967/1000000)⟩, ⟨areaIndex (1,7,9),true,(21809/200000)⟩, ⟨areaIndex (0,3,7),true,(2827/20000)⟩,
   ⟨areaIndex (0,4,8),true,(121949/1000000)⟩, ⟨areaIndex (0,3,5),true,(48199/500000)⟩, ⟨areaIndex (1,3,9),true,(29893/200000)⟩,
   ⟨areaIndex (0,3,9),true,(823/4000)⟩, ⟨areaIndex (1,3,7),true,(27803/200000)⟩, ⟨areaIndex (1,2,3),true,(14957/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(2827/20000)⟩,
   ⟨areaIndex (0,3,9),true,(823/4000)⟩, ⟨areaIndex (0,5,7),true,(93353/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(702341/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(153309/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(96967/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmmStage0
