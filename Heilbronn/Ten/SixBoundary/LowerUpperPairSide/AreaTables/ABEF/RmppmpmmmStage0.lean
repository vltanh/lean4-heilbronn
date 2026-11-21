module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(34153/50000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((436751/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(788867/1000000)), ((119811/1000000),(355587/500000)), ((229099/1000000),(907/1000)), ((140327/500000),(442847/500000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(828340151/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,8),false,(399115828839/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (0,2,3),false,(44027264799/50000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (399115828839/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (44027264799/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 4 0 3 5 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 8 2 3 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 5 1 3 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 0 1 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 8 2 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,8,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 7 1 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 4 3 5 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,1,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 7 0 1 3 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 8 9 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 40, 21],⟨areaIndex (1,5,8),false,(402087/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 34, 22],⟨areaIndex (2,5,8),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 41, 45, 44, 6],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 35, 46, 37, 10],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 28, 56, 46, 14],⟨areaIndex (1,3,8),true,(21319/200000)⟩⟩, .regular ⟨.polynomial 5,[2, 28, 47, 37, 8],⟨areaIndex (1,3,9),true,(21337/200000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 28, 47, 35, 8],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 43, 28, 67, 59, 45, 13],⟨areaIndex (0,5,8),true,(109011/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 43, 30, 52, 37, 3, 7],⟨areaIndex (2,3,7),true,(124851/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 54, 44, 43, 4, 38, 7],⟨areaIndex (1,3,7),true,(853/8000)⟩⟩,
   .regular ⟨.polynomial 10,[70, 31, 46, 64, 67, 36, 15],⟨areaIndex (0,4,8),true,(114741/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 26, 7, 35, 43, 29, 11],⟨areaIndex (2,4,8),true,(100199/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(100199/1000000)⟩, ⟨areaIndex (0,4,8),true,(114741/1000000)⟩, ⟨areaIndex (1,3,7),true,(853/8000)⟩,
   ⟨areaIndex (2,3,7),true,(124851/1000000)⟩, ⟨areaIndex (0,5,8),true,(109011/1000000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(21337/200000)⟩, ⟨areaIndex (1,3,8),true,(21319/200000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (2,5,8),false,(194851/250000)⟩, ⟨areaIndex (1,5,8),false,(402087/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 65, 2],⟨areaIndex (0,1,3),true,(2341/8000)⟩⟩, .regular ⟨.polynomial 13,[68, 66, 4],⟨areaIndex (0,2,3),true,(310851/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 6, 35],⟨areaIndex (0,3,5),true,(295011/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 50, 29],⟨areaIndex (1,5,8),true,(279731/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13],⟨areaIndex (1,2,5),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 17,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 17,[52],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[50],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[32, 50, 70, 75, 67, 47, 35],⟨areaIndex (7,8,9),true,(22523/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[32, 49, 70, 76, 72, 52, 39],⟨areaIndex (4,5,7),true,(11467/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[32, 46, 11, 74, 9, 64],⟨areaIndex (1,3,8),true,(13511/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[32, 44, 15, 75, 83, 29, 61],⟨areaIndex (1,4,8),false,(683023/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(683023/1000000)⟩, ⟨areaIndex (1,3,8),true,(13511/125000)⟩, ⟨areaIndex (4,5,7),true,(11467/100000)⟩,
   ⟨areaIndex (7,8,9),true,(22523/200000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101179/1000000)⟩, ⟨areaIndex (1,5,8),true,(279731/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(295011/1000000)⟩, ⟨areaIndex (0,2,3),true,(310851/1000000)⟩, ⟨areaIndex (0,1,3),true,(2341/8000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[33, 45, 16, 76, 83, 29],⟨areaIndex (1,5,8),false,(385553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[34, 46, 17, 77, 11, 59],⟨areaIndex (2,3,8),true,(106171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[35, 47, 18, 78, 82, 8],⟨areaIndex (2,5,8),false,(705509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[35, 43, 75, 77, 89, 73, 70],⟨areaIndex (1,2,7),true,(28163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[34, 53, 65, 18, 87, 13, 79],⟨areaIndex (0,5,7),true,(57003/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[35, 53, 65, 6, 88, 14, 80],⟨areaIndex (0,5,8),true,(156019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[35, 51, 14, 7, 73, 62, 26],⟨areaIndex (2,8,9),true,(2359/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[7, 48, 66, 68, 73, 8],⟨areaIndex (1,3,7),true,(109211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 46, 67, 25, 29, 66, 6],⟨areaIndex (2,3,7),true,(173283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[8, 47, 68, 26, 76, 29, 2],⟨areaIndex (2,7,9),true,(23667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[14, 58, 22, 8, 47, 46],⟨areaIndex (0,2,8),false,(383967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[17, 57, 64, 2, 18, 76],⟨areaIndex (1,5,7),true,(102283/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(102283/1000000)⟩, ⟨areaIndex (0,2,8),false,(383967/500000)⟩, ⟨areaIndex (2,7,9),true,(23667/250000)⟩,
   ⟨areaIndex (2,3,7),true,(173283/1000000)⟩, ⟨areaIndex (1,3,7),true,(109211/1000000)⟩, ⟨areaIndex (2,8,9),true,(2359/25000)⟩,
   ⟨areaIndex (0,5,8),true,(156019/1000000)⟩, ⟨areaIndex (0,5,7),true,(57003/500000)⟩, ⟨areaIndex (1,2,7),true,(28163/250000)⟩,
   ⟨areaIndex (2,5,8),false,(705509/1000000)⟩, ⟨areaIndex (2,3,8),true,(106171/1000000)⟩, ⟨areaIndex (1,5,8),false,(385553/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[18, 58, 65, 3, 16, 17],⟨areaIndex (3,4,7),false,(283893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[19, 59, 66, 4, 19],⟨areaIndex (3,5,7),false,(640717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 52, 66, 67, 100, 97, 95],⟨areaIndex (0,1,7),true,(58759/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 56, 59, 63, 81, 7],⟨areaIndex (1,3,8),true,(131561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[41, 55, 59, 64, 7, 70, 6],⟨areaIndex (2,7,8),true,(103981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 55, 61, 62, 75, 8],⟨areaIndex (2,3,8),true,(62943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 56, 62, 63, 74, 38, 8],⟨areaIndex (2,8,9),true,(1901/20000)⟩⟩, .regular ⟨.polynomial 19,[2, 63],⟨areaIndex (2,3,5),true,(703831/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 93, 79],⟨areaIndex (0,1,8),true,(151759/500000)⟩⟩, .regular ⟨.polynomial 21,[97, 15, 66],⟨areaIndex (0,3,5),true,(342019/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[95, 94, 25],⟨areaIndex (0,8,9),true,(59723/200000)⟩⟩, .regular ⟨.polynomial 23,[19, 84, 77],⟨areaIndex (1,2,4),true,(74663/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(74663/250000)⟩, ⟨areaIndex (0,8,9),true,(59723/200000)⟩, ⟨areaIndex (0,3,5),true,(342019/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(151759/500000)⟩, ⟨areaIndex (2,3,5),true,(703831/1000000)⟩, ⟨areaIndex (2,8,9),true,(1901/20000)⟩,
   ⟨areaIndex (2,3,8),true,(62943/500000)⟩, ⟨areaIndex (2,7,8),true,(103981/1000000)⟩, ⟨areaIndex (1,3,8),true,(131561/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(58759/500000)⟩, ⟨areaIndex (3,5,7),false,(640717/1000000)⟩, ⟨areaIndex (3,4,7),false,(283893/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[54, 8, 72],⟨areaIndex (1,4,8),false,(33489/50000)⟩⟩, .regular ⟨.polynomial 1,[31, 7, 70],⟨areaIndex (2,5,8),false,(344057/500000)⟩⟩,
   .regular ⟨.polynomial 25,[80, 79, 28],⟨areaIndex (2,4,5),true,(30067/100000)⟩⟩, .regular ⟨.polynomial 2,[3, 45, 94, 93, 55],⟨areaIndex (1,2,3),true,(6737/62500)⟩⟩,
   .regular ⟨.polynomial 26,[94, 87, 12, 89, 3],⟨areaIndex (1,3,7),true,(11463/100000)⟩⟩, .regular ⟨.polynomial 3,[36, 85, 96, 9, 60],⟨areaIndex (2,5,9),true,(863/8000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 77, 96, 86, 34],⟨areaIndex (1,3,9),true,(32807/250000)⟩⟩, .regular ⟨.polynomial 27,[97, 75, 2, 79, 18],⟨areaIndex (1,3,8),true,(4139/31250)⟩⟩,
   .regular ⟨.polynomial 28,[12, 76, 23, 77, 18],⟨areaIndex (2,3,8),true,(7957/62500)⟩⟩, .regular ⟨.polynomial 29,[99, 28, 83, 18, 95, 110, 62],⟨areaIndex (0,4,7),true,(50433/500000)⟩⟩,
   .regular ⟨.polynomial 9,[78, 41, 93, 14, 2, 87, 8],⟨areaIndex (1,3,7),true,(126699/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 74, 5, 83, 91, 77, 59],⟨areaIndex (2,4,8),true,(101573/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(101573/1000000)⟩, ⟨areaIndex (1,3,7),true,(126699/1000000)⟩, ⟨areaIndex (0,4,7),true,(50433/500000)⟩,
   ⟨areaIndex (2,3,8),true,(7957/62500)⟩, ⟨areaIndex (1,3,8),true,(4139/31250)⟩, ⟨areaIndex (1,3,9),true,(32807/250000)⟩,
   ⟨areaIndex (2,5,9),true,(863/8000)⟩, ⟨areaIndex (1,3,7),true,(11463/100000)⟩, ⟨areaIndex (1,2,3),true,(6737/62500)⟩,
   ⟨areaIndex (2,4,5),true,(30067/100000)⟩, ⟨areaIndex (2,5,8),false,(344057/500000)⟩, ⟨areaIndex (1,4,8),false,(33489/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 30,[65, 4, 81],⟨areaIndex (1,5,8),false,(382363/500000)⟩⟩, .regular ⟨.polynomial 31,[43, 4, 82],⟨areaIndex (2,5,8),false,(21459/31250)⟩⟩,
   .regular ⟨.polynomial 16,[10],⟨areaIndex (1,2,5),true,(6737/62500)⟩⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (3,4,5),false,(296169/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13],⟨areaIndex (2,3,4),false,(69933/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[77, 95, 7, 120, 18, 22, 80],⟨areaIndex (7,8,9),true,(57459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[31, 25, 115, 121, 117, 15, 84],⟨areaIndex (4,5,7),true,(118149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[75, 83, 115, 9, 129, 19, 110],⟨areaIndex (1,2,7),true,(114729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[74, 93, 105, 9, 127, 22, 119],⟨areaIndex (0,5,7),true,(59447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[75, 93, 105, 13, 128, 23, 120],⟨areaIndex (0,5,8),true,(42671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 84, 105, 34, 18, 26, 13],⟨areaIndex (2,3,7),true,(22861/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[10, 85, 106, 35, 114, 17, 28],⟨areaIndex (2,7,9),true,(95083/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(95083/1000000)⟩, ⟨areaIndex (2,3,7),true,(22861/125000)⟩, ⟨areaIndex (0,5,8),true,(42671/250000)⟩,
   ⟨areaIndex (0,5,7),true,(59447/500000)⟩, ⟨areaIndex (1,2,7),true,(114729/1000000)⟩, ⟨areaIndex (4,5,7),true,(118149/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(57459/500000)⟩, ⟨areaIndex (2,3,4),false,(69933/100000)⟩, ⟨areaIndex (3,4,5),false,(296169/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(6737/62500)⟩, ⟨areaIndex (2,5,8),false,(21459/31250)⟩, ⟨areaIndex (1,5,8),false,(382363/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[7, 96, 12, 15, 85, 84],⟨areaIndex (0,2,8),false,(764401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[55, 95, 102, 2, 10, 114],⟨areaIndex (1,5,7),true,(104317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[56, 96, 103, 3, 9, 10],⟨areaIndex (3,4,7),false,(546331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[57, 97, 104, 4, 57],⟨areaIndex (3,5,7),false,(78889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[14, 90, 35, 105, 138, 135, 31],⟨areaIndex (0,1,7),true,(121511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 94, 97, 101, 119, 18],⟨areaIndex (1,3,8),true,(17463/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[79, 93, 97, 102, 7, 108, 6],⟨areaIndex (2,7,8),true,(26331/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 93, 99, 100, 35, 8],⟨areaIndex (2,3,8),true,(26133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 94, 100, 101, 112, 26, 8],⟨areaIndex (2,8,9),true,(47749/500000)⟩⟩, .regular ⟨.polynomial 19,[2, 101],⟨areaIndex (2,3,5),true,(352587/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 131, 117],⟨areaIndex (0,1,8),true,(307511/1000000)⟩⟩, .regular ⟨.polynomial 21,[135, 13, 104],⟨areaIndex (0,3,5),true,(89171/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(89171/250000)⟩, ⟨areaIndex (0,1,8),true,(307511/1000000)⟩, ⟨areaIndex (2,3,5),true,(352587/500000)⟩,
   ⟨areaIndex (2,8,9),true,(47749/500000)⟩, ⟨areaIndex (2,3,8),true,(26133/200000)⟩, ⟨areaIndex (2,7,8),true,(26331/250000)⟩,
   ⟨areaIndex (1,3,8),true,(17463/125000)⟩, ⟨areaIndex (0,1,7),true,(121511/1000000)⟩, ⟨areaIndex (3,5,7),false,(78889/125000)⟩,
   ⟨areaIndex (3,4,7),false,(546331/1000000)⟩, ⟨areaIndex (1,5,7),true,(104317/1000000)⟩, ⟨areaIndex (0,2,8),false,(764401/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[133, 132, 18],⟨areaIndex (0,8,9),true,(150459/500000)⟩⟩, .regular ⟨.polynomial 23,[17, 122, 115],⟨areaIndex (1,2,4),true,(300729/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[91, 8, 107],⟨areaIndex (1,5,8),false,(75747/100000)⟩⟩, .regular ⟨.polynomial 1,[69, 7, 108],⟨areaIndex (2,5,8),false,(136667/200000)⟩⟩,
   .regular ⟨.polynomial 25,[118, 117, 21],⟨areaIndex (2,4,5),true,(304149/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 34, 132, 131, 93],⟨areaIndex (1,2,3),true,(116293/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[27, 122, 133, 8, 97],⟨areaIndex (2,5,9),true,(54471/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 114, 133, 123, 26],⟨areaIndex (1,3,9),true,(69343/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 112, 21, 113, 16],⟨areaIndex (2,3,8),true,(130863/1000000)⟩⟩, .regular ⟨.polynomial 29,[135, 24, 119, 16, 131, 146, 98],⟨areaIndex (0,4,7),true,(104667/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[116, 34, 114, 5, 115, 124, 29],⟨areaIndex (5,7,8),true,(93337/1000000)⟩⟩, .regular ⟨.polynomial 9,[115, 32, 130, 13, 17, 124, 7],⟨areaIndex (1,3,7),true,(25931/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(25931/200000)⟩, ⟨areaIndex (5,7,8),true,(93337/1000000)⟩, ⟨areaIndex (0,4,7),true,(104667/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(130863/1000000)⟩, ⟨areaIndex (1,3,9),true,(69343/500000)⟩, ⟨areaIndex (2,5,9),true,(54471/500000)⟩,
   ⟨areaIndex (1,2,3),true,(116293/1000000)⟩, ⟨areaIndex (2,4,5),true,(304149/1000000)⟩, ⟨areaIndex (2,5,8),false,(136667/200000)⟩,
   ⟨areaIndex (1,5,8),false,(75747/100000)⟩, ⟨areaIndex (1,2,4),true,(300729/1000000)⟩, ⟨areaIndex (0,8,9),true,(150459/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[14, 111, 5, 120, 128, 114, 96],⟨areaIndex (2,4,8),true,(25461/250000)⟩⟩, .regular ⟨.polynomial 15,[23, 132, 2],⟨areaIndex (1,5,8),true,(145327/500000)⟩⟩,
   .regular ⟨.polynomial 33,[119, 118, 3],⟨areaIndex (3,5,7),true,(279337/1000000)⟩⟩, .regular ⟨.polynomial 16,[9],⟨areaIndex (1,2,5),true,(116293/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[18],⟨areaIndex (3,4,5),false,(147413/500000)⟩⟩, .regular ⟨.polynomial 18,[12],⟨areaIndex (2,3,4),false,(695851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[114, 132, 8, 157, 17, 21, 117],⟨areaIndex (7,8,9),true,(115223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[30, 24, 152, 158, 154, 14, 121],⟨areaIndex (4,5,7),true,(118689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[112, 120, 152, 10, 166, 18, 147],⟨areaIndex (1,2,7),true,(28737/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[111, 130, 142, 9, 164, 21, 156],⟨areaIndex (0,5,7),true,(120419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[112, 130, 142, 28, 165, 22, 157],⟨areaIndex (0,5,8),true,(175259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[112, 128, 9, 29, 7, 89],⟨areaIndex (2,5,8),false,(682921/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(682921/1000000)⟩, ⟨areaIndex (0,5,8),true,(175259/1000000)⟩, ⟨areaIndex (0,5,7),true,(120419/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(28737/250000)⟩, ⟨areaIndex (4,5,7),true,(118689/1000000)⟩, ⟨areaIndex (7,8,9),true,(115223/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(695851/1000000)⟩, ⟨areaIndex (3,4,5),false,(147413/500000)⟩, ⟨areaIndex (1,2,5),true,(116293/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(279337/1000000)⟩, ⟨areaIndex (1,5,8),true,(145327/500000)⟩, ⟨areaIndex (2,4,8),true,(25461/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[21, 13, 143, 34, 18, 26, 15],⟨areaIndex (2,3,7),true,(953/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[22, 14, 144, 35, 152, 18, 28],⟨areaIndex (2,7,9),true,(95301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[8, 134, 13, 17, 123, 122],⟨areaIndex (0,2,8),false,(763813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[93, 12, 140, 2, 11, 152],⟨areaIndex (1,5,7),true,(4279/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[94, 13, 141, 3, 10, 11],⟨areaIndex (3,4,7),false,(540229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[95, 14, 142, 4, 95],⟨areaIndex (3,5,7),false,(3117/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 19, 35, 143, 176, 173, 31],⟨areaIndex (0,1,7),true,(30553/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 132, 135, 139, 157, 19],⟨areaIndex (1,3,8),true,(141791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[117, 131, 135, 140, 7, 146, 6],⟨areaIndex (2,7,8),true,(106387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 22, 137, 138, 35, 8],⟨areaIndex (2,3,8),true,(133633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 23, 138, 139, 150, 27, 8],⟨areaIndex (2,8,9),true,(95721/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 139],⟨areaIndex (2,3,5),true,(706237/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(706237/1000000)⟩, ⟨areaIndex (2,8,9),true,(95721/1000000)⟩, ⟨areaIndex (2,3,8),true,(133633/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(106387/1000000)⟩, ⟨areaIndex (1,3,8),true,(141791/1000000)⟩, ⟨areaIndex (0,1,7),true,(30553/250000)⟩,
   ⟨areaIndex (3,5,7),false,(3117/5000)⟩, ⟨areaIndex (3,4,7),false,(540229/1000000)⟩, ⟨areaIndex (1,5,7),true,(4279/40000)⟩,
   ⟨areaIndex (0,2,8),false,(763813/1000000)⟩, ⟨areaIndex (2,7,9),true,(95301/1000000)⟩, ⟨areaIndex (2,3,7),true,(953/5000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[5, 169, 155],⟨areaIndex (0,1,8),true,(77053/250000)⟩⟩, .regular ⟨.polynomial 21,[173, 14, 142],⟨areaIndex (0,3,5),true,(361259/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[171, 170, 19],⟨areaIndex (0,8,9),true,(301223/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 160, 153],⟨areaIndex (1,2,4),true,(75237/250000)⟩⟩,
   .regular ⟨.polynomial 0,[129, 8, 145],⟨areaIndex (1,5,8),false,(755383/1000000)⟩⟩, .regular ⟨.polynomial 1,[107, 7, 146],⟨areaIndex (2,5,8),false,(680367/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[156, 155, 22],⟨areaIndex (2,4,5),true,(304689/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 35, 170, 169, 131],⟨areaIndex (1,2,3),true,(23767/200000)⟩⟩,
   .regular ⟨.polynomial 3,[28, 160, 171, 8, 135],⟨areaIndex (2,5,9),true,(110223/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 152, 171, 161, 27],⟨areaIndex (1,3,9),true,(140399/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 150, 21, 151, 16],⟨areaIndex (2,3,8),true,(133791/1000000)⟩⟩, .regular ⟨.polynomial 29,[173, 25, 157, 16, 169, 184, 136],⟨areaIndex (0,4,7),true,(52901/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(52901/500000)⟩, ⟨areaIndex (2,3,8),true,(133791/1000000)⟩, ⟨areaIndex (1,3,9),true,(140399/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(110223/1000000)⟩, ⟨areaIndex (1,2,3),true,(23767/200000)⟩, ⟨areaIndex (2,4,5),true,(304689/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(680367/1000000)⟩, ⟨areaIndex (1,5,8),false,(755383/1000000)⟩, ⟨areaIndex (1,2,4),true,(75237/250000)⟩,
   ⟨areaIndex (0,8,9),true,(301223/1000000)⟩, ⟨areaIndex (0,3,5),true,(361259/1000000)⟩, ⟨areaIndex (0,1,8),true,(77053/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[33, 35, 152, 5, 153, 162, 30],⟨areaIndex (5,7,8),true,(47017/500000)⟩⟩, .regular ⟨.polynomial 9,[153, 33, 168, 13, 17, 162, 7],⟨areaIndex (1,3,7),true,(131813/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 149, 5, 158, 166, 152, 134],⟨areaIndex (2,4,8),true,(102107/1000000)⟩⟩, .regular ⟨.polynomial 31,[117, 4, 156],⟨areaIndex (2,5,8),false,(680209/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[157, 156, 3],⟨areaIndex (3,5,7),true,(140017/500000)⟩⟩, .regular ⟨.polynomial 16,[9],⟨areaIndex (1,2,5),true,(23767/200000)⟩⟩,
   .regular ⟨.polynomial 17,[18],⟨areaIndex (3,4,5),false,(293763/1000000)⟩⟩, .regular ⟨.polynomial 18,[12],⟨areaIndex (2,3,4),false,(695311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[152, 170, 8, 195, 17, 21, 155],⟨areaIndex (7,8,9),true,(23057/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[30, 24, 190, 196, 192, 14, 159],⟨areaIndex (4,5,7),true,(59387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[150, 158, 190, 10, 204, 18, 185],⟨areaIndex (1,2,7),true,(114971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[149, 168, 180, 9, 202, 21, 194],⟨areaIndex (0,5,7),true,(24179/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(24179/200000)⟩, ⟨areaIndex (1,2,7),true,(114971/1000000)⟩, ⟨areaIndex (4,5,7),true,(59387/500000)⟩,
   ⟨areaIndex (7,8,9),true,(23057/200000)⟩, ⟨areaIndex (2,3,4),false,(695311/1000000)⟩, ⟨areaIndex (3,4,5),false,(293763/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(23767/200000)⟩, ⟨areaIndex (3,5,7),true,(140017/500000)⟩, ⟨areaIndex (2,5,8),false,(680209/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(102107/1000000)⟩, ⟨areaIndex (1,3,7),true,(131813/1000000)⟩, ⟨areaIndex (5,7,8),true,(47017/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[150, 168, 180, 28, 203, 22, 195],⟨areaIndex (0,5,8),true,(88343/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 12, 180, 33, 17, 25, 14],⟨areaIndex (2,3,7),true,(193271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[21, 13, 181, 34, 189, 17, 27],⟨areaIndex (2,7,9),true,(19101/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[7, 171, 12, 16, 160, 159],⟨areaIndex (0,2,8),false,(763721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[130, 11, 177, 2, 10, 189],⟨areaIndex (1,5,7),true,(107849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[131, 12, 178, 3, 9, 10],⟨areaIndex (3,4,7),false,(134613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[132, 13, 179, 4, 132],⟨areaIndex (3,5,7),false,(620729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[15, 18, 34, 180, 213, 210, 30],⟨areaIndex (0,1,7),true,(15303/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 169, 172, 176, 194, 18],⟨areaIndex (1,3,8),true,(17829/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[154, 168, 172, 177, 7, 183, 6],⟨areaIndex (2,7,8),true,(26693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 21, 174, 175, 34, 8],⟨areaIndex (2,3,8),true,(134767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 22, 175, 176, 187, 26, 8],⟨areaIndex (2,8,9),true,(19191/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(19191/200000)⟩, ⟨areaIndex (2,3,8),true,(134767/1000000)⟩, ⟨areaIndex (2,7,8),true,(26693/250000)⟩,
   ⟨areaIndex (1,3,8),true,(17829/125000)⟩, ⟨areaIndex (0,1,7),true,(15303/125000)⟩, ⟨areaIndex (3,5,7),false,(620729/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(134613/250000)⟩, ⟨areaIndex (1,5,7),true,(107849/1000000)⟩, ⟨areaIndex (0,2,8),false,(763721/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19101/200000)⟩, ⟨areaIndex (2,3,7),true,(193271/1000000)⟩, ⟨areaIndex (0,5,8),true,(88343/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[2, 176],⟨areaIndex (2,3,5),true,(353311/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 206, 192],⟨areaIndex (0,1,8),true,(38553/125000)⟩⟩,
   .regular ⟨.polynomial 21,[210, 13, 179],⟨areaIndex (0,3,5),true,(181343/500000)⟩⟩, .regular ⟨.polynomial 22,[208, 207, 18],⟨areaIndex (0,8,9),true,(60257/200000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 197, 190],⟨areaIndex (1,2,4),true,(300971/1000000)⟩⟩, .regular ⟨.polynomial 0,[166, 8, 182],⟨areaIndex (1,5,8),false,(377271/500000)⟩⟩,
   .regular ⟨.polynomial 1,[144, 7, 183],⟨areaIndex (2,5,8),false,(679233/1000000)⟩⟩, .regular ⟨.polynomial 25,[193, 192, 21],⟨areaIndex (2,4,5),true,(152387/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 34, 207, 206, 168],⟨areaIndex (1,2,3),true,(23883/200000)⟩⟩, .regular ⟨.polynomial 3,[27, 197, 208, 8, 172],⟨areaIndex (2,5,9),true,(22123/200000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 189, 208, 198, 26],⟨areaIndex (1,3,9),true,(140741/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 187, 21, 188, 16],⟨areaIndex (2,3,8),true,(5393/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(5393/40000)⟩, ⟨areaIndex (1,3,9),true,(140741/1000000)⟩, ⟨areaIndex (2,5,9),true,(22123/200000)⟩,
   ⟨areaIndex (1,2,3),true,(23883/200000)⟩, ⟨areaIndex (2,4,5),true,(152387/500000)⟩, ⟨areaIndex (2,5,8),false,(679233/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(377271/500000)⟩, ⟨areaIndex (1,2,4),true,(300971/1000000)⟩, ⟨areaIndex (0,8,9),true,(60257/200000)⟩,
   ⟨areaIndex (0,3,5),true,(181343/500000)⟩, ⟨areaIndex (0,1,8),true,(38553/125000)⟩, ⟨areaIndex (2,3,5),true,(353311/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[210, 24, 194, 16, 206, 221, 173],⟨areaIndex (0,4,7),true,(21231/200000)⟩⟩, .regular ⟨.polynomial 32,[32, 34, 189, 5, 190, 199, 29],⟨areaIndex (5,7,8),true,(47163/500000)⟩⟩,
   .regular ⟨.polynomial 9,[190, 32, 205, 13, 17, 199, 7],⟨areaIndex (1,3,7),true,(132549/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 186, 5, 195, 203, 189, 171],⟨areaIndex (2,4,8),true,(51097/500000)⟩⟩,
   .regular ⟨.polynomial 31,[154, 4, 193],⟨areaIndex (2,5,8),false,(27167/40000)⟩⟩, .regular ⟨.polynomial 33,[194, 193, 3],⟨areaIndex (3,5,7),true,(140163/500000)⟩⟩,
   .regular ⟨.polynomial 16,[9],⟨areaIndex (1,2,5),true,(23883/200000)⟩⟩, .regular ⟨.polynomial 17,[18],⟨areaIndex (3,4,5),false,(146689/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12],⟨areaIndex (2,3,4),false,(347613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[189, 207, 8, 232, 17, 21, 192],⟨areaIndex (7,8,9),true,(115321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[30, 24, 227, 233, 229, 14, 196],⟨areaIndex (4,5,7),true,(29697/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[187, 195, 227, 10, 241, 18, 222],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (4,5,7),true,(29697/250000)⟩, ⟨areaIndex (7,8,9),true,(115321/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(347613/500000)⟩, ⟨areaIndex (3,4,5),false,(146689/500000)⟩, ⟨areaIndex (1,2,5),true,(23883/200000)⟩,
   ⟨areaIndex (3,5,7),true,(140163/500000)⟩, ⟨areaIndex (2,5,8),false,(27167/40000)⟩, ⟨areaIndex (2,4,8),true,(51097/500000)⟩,
   ⟨areaIndex (1,3,7),true,(132549/1000000)⟩, ⟨areaIndex (5,7,8),true,(47163/500000)⟩, ⟨areaIndex (0,4,7),true,(21231/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[186, 205, 217, 9, 239, 21, 231],⟨areaIndex (0,5,7),true,(121043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[187, 205, 217, 28, 240, 22, 232],⟨areaIndex (0,5,8),true,(177131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 12, 217, 33, 17, 25, 14],⟨areaIndex (2,3,7),true,(24249/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[21, 13, 218, 34, 226, 17, 27],⟨areaIndex (2,7,9),true,(95593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[7, 208, 12, 16, 197, 196],⟨areaIndex (0,2,8),false,(381853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[167, 11, 214, 2, 10, 226],⟨areaIndex (1,5,7),true,(108067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[168, 12, 215, 3, 9, 10],⟨areaIndex (3,4,7),false,(67249/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[169, 13, 216, 4, 169],⟨areaIndex (3,5,7),false,(77501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[15, 18, 34, 217, 250, 247, 30],⟨areaIndex (0,1,7),true,(61249/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 206, 209, 213, 231, 18],⟨areaIndex (1,3,8),true,(142881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[191, 205, 209, 214, 7, 220, 6],⟨areaIndex (2,7,8),true,(334/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 21, 211, 212, 34, 8],⟨areaIndex (2,3,8),true,(13509/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(13509/100000)⟩, ⟨areaIndex (2,7,8),true,(334/3125)⟩, ⟨areaIndex (1,3,8),true,(142881/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(61249/500000)⟩, ⟨areaIndex (3,5,7),false,(77501/125000)⟩, ⟨areaIndex (3,4,7),false,(67249/125000)⟩,
   ⟨areaIndex (1,5,7),true,(108067/1000000)⟩, ⟨areaIndex (0,2,8),false,(381853/500000)⟩, ⟨areaIndex (2,7,9),true,(95593/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(24249/125000)⟩, ⟨areaIndex (0,5,8),true,(177131/1000000)⟩, ⟨areaIndex (0,5,7),true,(121043/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 22, 212, 213, 224, 26, 8],⟨areaIndex (2,8,9),true,(96031/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 213],⟨areaIndex (2,3,5),true,(70673/100000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 247, 23],⟨areaIndex (0,1,3),true,(348047/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 244, 230],⟨areaIndex (0,1,8),true,(154249/500000)⟩⟩,
   .regular ⟨.polynomial 21,[248, 14, 217],⟨areaIndex (0,3,5),true,(363131/1000000)⟩⟩, .regular ⟨.polynomial 22,[246, 245, 19],⟨areaIndex (0,8,9),true,(301321/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 235, 228],⟨areaIndex (1,2,4),true,(150487/500000)⟩⟩, .regular ⟨.polynomial 0,[204, 9, 220],⟨areaIndex (1,5,8),false,(754293/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[182, 8, 221],⟨areaIndex (2,5,8),false,(67891/100000)⟩⟩, .regular ⟨.polynomial 25,[231, 230, 22],⟨areaIndex (2,4,5),true,(76197/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 35, 245, 244, 206],⟨areaIndex (1,2,3),true,(11953/100000)⟩⟩, .regular ⟨.polynomial 3,[28, 235, 246, 9, 210],⟨areaIndex (2,5,9),true,(27677/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(27677/250000)⟩, ⟨areaIndex (1,2,3),true,(11953/100000)⟩, ⟨areaIndex (2,4,5),true,(76197/250000)⟩,
   ⟨areaIndex (2,5,8),false,(67891/100000)⟩, ⟨areaIndex (1,5,8),false,(754293/1000000)⟩, ⟨areaIndex (1,2,4),true,(150487/500000)⟩,
   ⟨areaIndex (0,8,9),true,(301321/1000000)⟩, ⟨areaIndex (0,3,5),true,(363131/1000000)⟩, ⟨areaIndex (0,1,8),true,(154249/500000)⟩,
   ⟨areaIndex (0,1,3),true,(348047/1000000)⟩, ⟨areaIndex (2,3,5),true,(70673/100000)⟩, ⟨areaIndex (2,8,9),true,(96031/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 5,[1, 227, 246, 236, 27],⟨areaIndex (1,3,9),true,(35201/250000)⟩⟩, .regular ⟨.polynomial 28,[11, 225, 22, 226, 17],⟨areaIndex (2,3,8),true,(67553/500000)⟩⟩,
   .regular ⟨.polynomial 29,[248, 25, 232, 17, 244, 259, 211],⟨areaIndex (0,4,7),true,(53133/500000)⟩⟩, .regular ⟨.polynomial 32,[33, 35, 227, 5, 228, 237, 30],⟨areaIndex (5,7,8),true,(47209/500000)⟩⟩,
   .regular ⟨.polynomial 9,[228, 33, 243, 14, 18, 237, 7],⟨areaIndex (1,3,7),true,(132741/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 238, 12, 29, 268, 26, 214],⟨areaIndex (0,2,7),true,(46537/500000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 225, 6, 234, 242, 228, 210],⟨areaIndex (2,4,8),true,(102217/1000000)⟩⟩, .regular ⟨.polynomial 31,[193, 5, 232],⟨areaIndex (2,5,8),false,(339447/500000)⟩⟩,
   .regular ⟨.polynomial 33,[233, 232, 4],⟨areaIndex (3,5,7),true,(140209/500000)⟩⟩, .regular ⟨.polynomial 16,[10],⟨areaIndex (1,2,5),true,(11953/100000)⟩⟩,
   .regular ⟨.polynomial 17,[20],⟨areaIndex (3,4,5),false,(29327/100000)⟩⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (2,3,4),false,(173803/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(173803/250000)⟩, ⟨areaIndex (3,4,5),false,(29327/100000)⟩, ⟨areaIndex (1,2,5),true,(11953/100000)⟩,
   ⟨areaIndex (3,5,7),true,(140209/500000)⟩, ⟨areaIndex (2,5,8),false,(339447/500000)⟩, ⟨areaIndex (2,4,8),true,(102217/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(46537/500000)⟩, ⟨areaIndex (1,3,7),true,(132741/1000000)⟩, ⟨areaIndex (5,7,8),true,(47209/500000)⟩,
   ⟨areaIndex (0,4,7),true,(53133/500000)⟩, ⟨areaIndex (2,3,8),true,(67553/500000)⟩, ⟨areaIndex (1,3,9),true,(35201/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[228, 246, 9, 6, 18, 23, 231],⟨areaIndex (7,8,9),true,(57667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[32, 26, 266, 7, 268, 15, 235],⟨areaIndex (4,5,7),true,(11879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[224, 243, 255, 9, 277, 21, 269],⟨areaIndex (0,5,7),true,(12109/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[225, 243, 255, 29, 278, 22, 270],⟨areaIndex (0,5,8),true,(17727/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 12, 255, 34, 17, 26, 14],⟨areaIndex (2,3,7),true,(194159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[21, 13, 256, 35, 264, 17, 28],⟨areaIndex (2,7,9),true,(95617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[204, 9, 251, 1, 8, 263],⟨areaIndex (1,5,7),true,(21623/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[205, 10, 252, 2, 7, 8],⟨areaIndex (3,4,7),false,(268943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[206, 11, 253, 3, 206],⟨areaIndex (3,5,7),false,(619841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 17, 34, 254, 287, 284, 29],⟨areaIndex (0,1,7),true,(3063/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 243, 246, 250, 268, 17],⟨areaIndex (1,3,8),true,(71471/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[228, 242, 246, 251, 6, 257, 5],⟨areaIndex (2,7,8),true,(53453/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(53453/500000)⟩, ⟨areaIndex (1,3,8),true,(71471/500000)⟩, ⟨areaIndex (0,1,7),true,(3063/25000)⟩,
   ⟨areaIndex (3,5,7),false,(619841/1000000)⟩, ⟨areaIndex (3,4,7),false,(268943/500000)⟩, ⟨areaIndex (1,5,7),true,(21623/200000)⟩,
   ⟨areaIndex (2,7,9),true,(95617/1000000)⟩, ⟨areaIndex (2,3,7),true,(194159/1000000)⟩, ⟨areaIndex (0,5,8),true,(17727/100000)⟩,
   ⟨areaIndex (0,5,7),true,(12109/100000)⟩, ⟨areaIndex (4,5,7),true,(11879/100000)⟩, ⟨areaIndex (7,8,9),true,(57667/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 20, 248, 249, 34, 7],⟨areaIndex (2,3,8),true,(2112/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 21, 249, 250, 261, 25, 7],⟨areaIndex (2,8,9),true,(96049/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 250],⟨areaIndex (2,3,5),true,(176689/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 284, 22],⟨areaIndex (0,1,3),true,(348261/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[284, 12, 253],⟨areaIndex (0,3,5),true,(36327/100000)⟩⟩, .regular ⟨.polynomial 22,[282, 281, 16],⟨areaIndex (0,8,9),true,(150667/500000)⟩⟩,
   .regular ⟨.polynomial 0,[239, 7, 255],⟨areaIndex (1,5,8),false,(94279/125000)⟩⟩, .regular ⟨.polynomial 1,[217, 6, 256],⟨areaIndex (2,5,8),false,(42427/62500)⟩⟩,
   .regular ⟨.polynomial 25,[266, 265, 18],⟨areaIndex (2,4,5),true,(30479/100000)⟩⟩, .regular ⟨.polynomial 2,[38, 32, 280, 279, 241],⟨areaIndex (1,2,3),true,(1868/15625)⟩⟩,
   .regular ⟨.polynomial 3,[24, 270, 281, 7, 245],⟨areaIndex (2,5,9),true,(110727/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 262, 281, 271, 23],⟨areaIndex (1,3,9),true,(8801/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(8801/62500)⟩, ⟨areaIndex (2,5,9),true,(110727/1000000)⟩, ⟨areaIndex (1,2,3),true,(1868/15625)⟩,
   ⟨areaIndex (2,4,5),true,(30479/100000)⟩, ⟨areaIndex (2,5,8),false,(42427/62500)⟩, ⟨areaIndex (1,5,8),false,(94279/125000)⟩,
   ⟨areaIndex (0,8,9),true,(150667/500000)⟩, ⟨areaIndex (0,3,5),true,(36327/100000)⟩, ⟨areaIndex (0,1,3),true,(348261/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(176689/250000)⟩, ⟨areaIndex (2,8,9),true,(96049/1000000)⟩, ⟨areaIndex (2,3,8),true,(2112/15625)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[9, 260, 19, 261, 15],⟨areaIndex (2,3,8),true,(135171/1000000)⟩⟩, .regular ⟨.polynomial 29,[283, 22, 267, 15, 279, 294, 246],⟨areaIndex (0,4,7),true,(106301/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[29, 31, 262, 5, 263, 272, 26],⟨areaIndex (5,7,8),true,(94443/1000000)⟩⟩, .regular ⟨.polynomial 9,[263, 29, 278, 12, 16, 272, 7],⟨areaIndex (1,3,7),true,(8299/62500)⟩⟩,
   .regular ⟨.polynomial 35,[12, 273, 11, 64, 303, 23, 249],⟨areaIndex (0,2,7),true,(46563/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 260, 6, 269, 277, 263, 245],⟨areaIndex (2,4,8),true,(51111/500000)⟩⟩,
   .regular ⟨.polynomial 33,[267, 266, 3],⟨areaIndex (3,5,7),true,(280443/1000000)⟩⟩, .regular ⟨.polynomial 16,[9],⟨areaIndex (1,2,5),true,(1868/15625)⟩⟩,
   .regular ⟨.polynomial 17,[17],⟨areaIndex (3,4,5),false,(73311/250000)⟩⟩, .regular ⟨.polynomial 18,[12],⟨areaIndex (2,3,4),false,(69521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[262, 280, 8, 5, 16, 20, 265],⟨areaIndex (7,8,9),true,(57669/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[257, 275, 287, 24, 310, 18, 302],⟨areaIndex (0,5,8),true,(177313/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(177313/1000000)⟩, ⟨areaIndex (7,8,9),true,(57669/500000)⟩, ⟨areaIndex (2,3,4),false,(69521/100000)⟩,
   ⟨areaIndex (3,4,5),false,(73311/250000)⟩, ⟨areaIndex (1,2,5),true,(1868/15625)⟩, ⟨areaIndex (3,5,7),true,(280443/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(51111/500000)⟩, ⟨areaIndex (0,2,7),true,(46563/500000)⟩, ⟨areaIndex (1,3,7),true,(8299/62500)⟩,
   ⟨areaIndex (5,7,8),true,(94443/1000000)⟩, ⟨areaIndex (0,4,7),true,(106301/1000000)⟩, ⟨areaIndex (2,3,8),true,(135171/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 9, 287, 29, 14, 21, 11],⟨areaIndex (2,3,7),true,(38839/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 10, 288, 30, 296, 14, 23],⟨areaIndex (2,7,9),true,(47811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[236, 7, 283, 1, 6, 295],⟨areaIndex (1,5,7),true,(173/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[237, 8, 284, 2, 5, 6],⟨areaIndex (3,4,7),false,(537863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[238, 9, 285, 3, 238],⟨areaIndex (3,5,7),false,(123961/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 274, 277, 281, 299, 13],⟨areaIndex (1,3,8),true,(35739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[259, 273, 277, 282, 5, 288, 4],⟨areaIndex (2,7,8),true,(3341/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 16, 279, 280, 28, 6],⟨areaIndex (2,3,8),true,(27037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 17, 280, 281, 292, 21, 6],⟨areaIndex (2,8,9),true,(96053/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 281],⟨areaIndex (2,3,5),true,(353381/500000)⟩⟩,
   .regular ⟨.polynomial 21,[314, 10, 283],⟨areaIndex (0,3,5),true,(363313/1000000)⟩⟩, .regular ⟨.polynomial 22,[312, 311, 12],⟨areaIndex (0,8,9),true,(150669/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(150669/500000)⟩, ⟨areaIndex (0,3,5),true,(363313/1000000)⟩, ⟨areaIndex (2,3,5),true,(353381/500000)⟩,
   ⟨areaIndex (2,8,9),true,(96053/1000000)⟩, ⟨areaIndex (2,3,8),true,(27037/200000)⟩, ⟨areaIndex (2,7,8),true,(3341/31250)⟩,
   ⟨areaIndex (1,3,8),true,(35739/250000)⟩, ⟨areaIndex (3,5,7),false,(123961/200000)⟩, ⟨areaIndex (3,4,7),false,(537863/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(173/1600)⟩, ⟨areaIndex (2,7,9),true,(47811/500000)⟩, ⟨areaIndex (2,3,7),true,(38839/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 0,[269, 6, 285],⟨areaIndex (1,5,8),false,(377109/500000)⟩⟩, .regular ⟨.polynomial 1,[247, 5, 286],⟨areaIndex (2,5,8),false,(135763/200000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 26, 309, 308, 270],⟨areaIndex (1,2,3),true,(29889/250000)⟩⟩, .regular ⟨.polynomial 3,[19, 299, 310, 5, 274],⟨areaIndex (2,5,9),true,(11073/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 288, 15, 289, 11],⟨areaIndex (2,3,8),true,(67593/500000)⟩⟩, .regular ⟨.polynomial 32,[22, 23, 289, 32, 290, 299, 19],⟨areaIndex (5,7,8),true,(94449/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[290, 22, 305, 8, 12, 299, 4],⟨areaIndex (1,3,7),true,(132793/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 286, 3, 295, 303, 289, 271],⟨areaIndex (2,4,8),true,(102223/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[298, 11, 35, 291, 10, 287, 22],⟨areaIndex (5,8,9),true,(148167/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 1, 297],⟨areaIndex (2,3,4),true,(330409/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[295, 294, 4],⟨areaIndex (3,5,7),true,(280449/1000000)⟩⟩, .regular ⟨.polynomial 38,[296, 294, 2],⟨areaIndex (3,5,9),true,(334167/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(334167/1000000)⟩, ⟨areaIndex (3,5,7),true,(280449/1000000)⟩, ⟨areaIndex (2,3,4),true,(330409/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(148167/1000000)⟩, ⟨areaIndex (2,4,8),true,(102223/1000000)⟩, ⟨areaIndex (1,3,7),true,(132793/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(94449/1000000)⟩, ⟨areaIndex (2,3,8),true,(67593/500000)⟩, ⟨areaIndex (2,5,9),true,(11073/100000)⟩,
   ⟨areaIndex (1,2,3),true,(29889/250000)⟩, ⟨areaIndex (2,5,8),false,(135763/200000)⟩, ⟨areaIndex (1,5,8),false,(377109/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[9],⟨areaIndex (1,2,5),true,(29889/250000)⟩⟩, .regular ⟨.polynomial 17,[15],⟨areaIndex (3,4,5),false,(146619/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,4,5),false,(669591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[285, 303, 315, 21, 338, 16, 330],⟨areaIndex (0,5,8),true,(177327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 10, 315, 25, 13, 18, 11],⟨areaIndex (2,3,7),true,(194203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[16, 11, 316, 26, 324, 13, 20],⟨areaIndex (2,7,9),true,(95623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[264, 7, 311, 1, 32, 4],⟨areaIndex (3,4,7),false,(268929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[265, 8, 312, 2, 265],⟨areaIndex (3,5,7),false,(619797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 66, 313, 314, 316, 307, 8],⟨areaIndex (3,7,9),true,(152329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 302, 305, 309, 327, 14],⟨areaIndex (1,3,8),true,(142959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[287, 301, 305, 310, 5, 316, 4],⟨areaIndex (2,7,8),true,(106913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 17, 307, 308, 25, 6],⟨areaIndex (2,3,8),true,(135189/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(135189/1000000)⟩, ⟨areaIndex (2,7,8),true,(106913/1000000)⟩, ⟨areaIndex (1,3,8),true,(142959/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(152329/1000000)⟩, ⟨areaIndex (3,5,7),false,(619797/1000000)⟩, ⟨areaIndex (3,4,7),false,(268929/500000)⟩,
   ⟨areaIndex (2,7,9),true,(95623/1000000)⟩, ⟨areaIndex (2,3,7),true,(194203/1000000)⟩, ⟨areaIndex (0,5,8),true,(177327/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(669591/1000000)⟩, ⟨areaIndex (3,4,5),false,(146619/500000)⟩, ⟨areaIndex (1,2,5),true,(29889/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 19,[1, 308],⟨areaIndex (2,3,5),true,(706763/1000000)⟩⟩, .regular ⟨.polynomial 21,[341, 9, 310],⟨areaIndex (0,3,5),true,(363327/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[343, 338, 5],⟨areaIndex (0,3,9),true,(338329/1000000)⟩⟩, .regular ⟨.polynomial 1,[273, 3, 312],⟨areaIndex (2,5,8),false,(678811/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 20, 312, 55, 313, 322, 42],⟨areaIndex (5,7,8),true,(1889/20000)⟩⟩, .regular ⟨.polynomial 9,[313, 16, 328, 4, 7, 322, 1],⟨areaIndex (1,3,7),true,(26559/200000)⟩⟩,
   .regular ⟨.polynomial 33,[315, 314, 1],⟨areaIndex (3,5,7),true,(5609/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[301, 320, 332, 1, 354, 5, 346],⟨areaIndex (0,5,7),true,(12111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[302, 320, 332, 10, 355, 6, 347],⟨areaIndex (0,5,8),true,(177331/1000000)⟩⟩, .regular ⟨.polynomial 21,[349, 0, 318],⟨areaIndex (0,3,5),true,(363331/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(363331/1000000)⟩, ⟨areaIndex (0,5,8),true,(177331/1000000)⟩, ⟨areaIndex (0,5,7),true,(12111/100000)⟩,
   ⟨areaIndex (3,5,7),true,(5609/20000)⟩, ⟨areaIndex (1,3,7),true,(26559/200000)⟩, ⟨areaIndex (5,7,8),true,(1889/20000)⟩,
   ⟨areaIndex (2,5,8),false,(678811/1000000)⟩, ⟨areaIndex (0,3,9),true,(338329/1000000)⟩, ⟨areaIndex (0,3,5),true,(363327/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(706763/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(363331/1000000)⟩, ⟨areaIndex (0,3,9),true,(338329/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(12111/100000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(150669/500000)⟩,
   ⟨areaIndex (1,2,4),true,(150487/500000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(102223/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(5609/20000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmStage0
