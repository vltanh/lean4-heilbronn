module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmmStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(828340151/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(44027264799/50000000000)⟩, ⟨areaIndex (0,1,9),false,(5713238963653/7850000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519185642973/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(40757628829/50000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (44027264799/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (5713238963653/7850000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (40757628829/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 7 1 3 4 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 0 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 8 2 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 1 3 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 0 1 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,1,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,8) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,4,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,5,8) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 7 1 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 7 0 1 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 8 0 1 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 9 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,3,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,5,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 7 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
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
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 7 2 4 8 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 7 0 1 3 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (0,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 8 0 2 3 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 8 9 1 2 3 4

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 42, 20],⟨areaIndex (1,5,8),false,(402087/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 35, 21],⟨areaIndex (2,5,8),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 43, 47, 46, 6],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 26, 56, 47, 11],⟨areaIndex (1,3,8),true,(21319/200000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 24, 57, 39, 11],⟨areaIndex (2,3,8),true,(51403/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 27, 49, 38, 8],⟨areaIndex (1,3,9),true,(21337/200000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 27, 49, 36, 8],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 26, 35, 31, 9],⟨areaIndex (4,5,9),true,(107507/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 58, 30, 68, 2, 59, 12],⟨areaIndex (0,3,7),true,(112273/1000000)⟩⟩, .regular ⟨.polynomial 9,[63, 47, 29, 71, 62, 49, 15],⟨areaIndex (0,5,8),true,(109011/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 47, 31, 56, 40, 6, 9],⟨areaIndex (2,3,7),true,(124851/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 59, 48, 46, 7, 41, 9],⟨areaIndex (1,3,7),true,(853/8000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(853/8000)⟩, ⟨areaIndex (2,3,7),true,(124851/1000000)⟩, ⟨areaIndex (0,5,8),true,(109011/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(112273/1000000)⟩, ⟨areaIndex (4,5,9),true,(107507/1000000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(21337/200000)⟩, ⟨areaIndex (2,3,8),true,(51403/500000)⟩, ⟨areaIndex (1,3,8),true,(21319/200000)⟩,
   ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (2,5,8),false,(194851/250000)⟩, ⟨areaIndex (1,5,8),false,(402087/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[74, 32, 50, 66, 71, 36, 17],⟨areaIndex (0,4,8),true,(114741/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 27, 41, 36, 46, 28, 13],⟨areaIndex (2,4,8),true,(59841/500000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 64, 68, 50, 75, 31, 27],⟨areaIndex (5,7,9),true,(60809/500000)⟩⟩, .regular ⟨.polynomial 15,[39, 40, 47, 31, 50, 29, 18],⟨areaIndex (5,8,9),true,(114007/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[76, 7, 4],⟨areaIndex (0,1,3),true,(155949/500000)⟩⟩, .regular ⟨.polynomial 17,[73, 8, 6],⟨areaIndex (0,2,3),true,(82531/250000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 5, 41],⟨areaIndex (0,3,4),true,(300741/1000000)⟩⟩, .regular ⟨.polynomial 19,[72, 9, 39],⟨areaIndex (0,3,5),true,(295011/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 6, 43],⟨areaIndex (2,3,4),true,(9859/31250)⟩⟩, .regular ⟨.polynomial 21,[51, 47, 6],⟨areaIndex (2,5,9),true,(153809/500000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 38, 6],⟨areaIndex (3,5,9),true,(300007/1000000)⟩⟩, .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(101179/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(101179/1000000)⟩, ⟨areaIndex (3,5,9),true,(300007/1000000)⟩, ⟨areaIndex (2,5,9),true,(153809/500000)⟩,
   ⟨areaIndex (2,3,4),true,(9859/31250)⟩, ⟨areaIndex (0,3,5),true,(295011/1000000)⟩, ⟨areaIndex (0,3,4),true,(300741/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(82531/250000)⟩, ⟨areaIndex (0,1,3),true,(155949/500000)⟩, ⟨areaIndex (5,8,9),true,(114007/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(60809/500000)⟩, ⟨areaIndex (2,4,8),true,(59841/500000)⟩, ⟨areaIndex (0,4,8),true,(114741/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[60],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(21391/31250)⟩⟩, .regular ⟨.polynomial 25,[59],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[41, 16, 19, 88, 83, 73, 61],⟨areaIndex (2,7,9),true,(117329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[40, 65, 79, 89, 10, 73, 51],⟨areaIndex (3,4,7),true,(334807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[41, 66, 80, 90, 83, 26, 46],⟨areaIndex (3,7,8),true,(94737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[42, 67, 81, 91, 18, 69, 45],⟨areaIndex (4,7,8),true,(23909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[41, 3, 82, 88, 12, 67, 9],⟨areaIndex (3,5,7),true,(349147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[42, 4, 83, 89, 85, 65, 25],⟨areaIndex (4,5,7),true,(119869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[43, 5, 84, 90, 24, 63, 18],⟨areaIndex (5,7,8),true,(132459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[43, 58, 22, 88, 18, 79],⟨areaIndex (1,3,8),true,(110199/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(110199/1000000)⟩, ⟨areaIndex (5,7,8),true,(132459/1000000)⟩, ⟨areaIndex (4,5,7),true,(119869/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(349147/1000000)⟩, ⟨areaIndex (4,7,8),true,(23909/200000)⟩, ⟨areaIndex (3,7,8),true,(94737/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(334807/1000000)⟩, ⟨areaIndex (2,7,9),true,(117329/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(21391/31250)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[43, 56, 26, 89, 49, 48],⟨areaIndex (0,1,8),false,(697753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[44, 57, 27, 90, 99, 43, 77],⟨areaIndex (1,4,8),false,(683023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[45, 58, 28, 91, 99, 43],⟨areaIndex (1,5,8),false,(385553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[46, 59, 29, 92, 21, 74],⟨areaIndex (2,3,8),true,(6763/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[47, 60, 30, 93, 97, 15],⟨areaIndex (2,5,8),false,(705509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[48, 61, 31, 94, 96, 74, 19],⟨areaIndex (2,8,9),true,(4229/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[48, 12, 81, 30, 103, 22, 94],⟨areaIndex (0,5,7),true,(57003/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[49, 66, 81, 7, 104, 23, 95],⟨areaIndex (0,5,8),true,(156019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[6, 12, 81, 83, 88, 8],⟨areaIndex (1,3,7),true,(109499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 10, 82, 38, 42, 80, 5],⟨areaIndex (2,3,7),true,(173531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[7, 11, 83, 39, 91, 24, 4],⟨areaIndex (2,7,9),true,(124029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[22, 14, 77, 1, 22],⟨areaIndex (2,3,7),false,(464853/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(464853/1000000)⟩, ⟨areaIndex (2,7,9),true,(124029/1000000)⟩, ⟨areaIndex (2,3,7),true,(173531/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(109499/1000000)⟩, ⟨areaIndex (0,5,8),true,(156019/1000000)⟩, ⟨areaIndex (0,5,7),true,(57003/500000)⟩,
   ⟨areaIndex (2,8,9),true,(4229/31250)⟩, ⟨areaIndex (2,5,8),false,(705509/1000000)⟩, ⟨areaIndex (2,3,8),true,(6763/62500)⟩,
   ⟨areaIndex (1,5,8),false,(385553/500000)⟩, ⟨areaIndex (1,4,8),false,(683023/1000000)⟩, ⟨areaIndex (0,1,8),false,(697753/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[23, 15, 78, 2, 23],⟨areaIndex (3,5,7),false,(640469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[22, 15, 79, 80, 21, 23],⟨areaIndex (3,4,7),false,(28333/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[23, 16, 80, 81, 83, 72, 27],⟨areaIndex (3,7,9),true,(29279/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 16, 78, 81, 115, 112, 110],⟨areaIndex (0,1,7),true,(58759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 20, 21, 75, 96, 7],⟨areaIndex (1,3,8),true,(133997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[54, 67, 69, 76, 7, 84, 6],⟨areaIndex (2,7,8),true,(107949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[55, 68, 70, 77, 21, 20, 39],⟨areaIndex (5,7,8),true,(150827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 24, 75, 90, 9],⟨areaIndex (2,3,8),true,(31963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[56, 40, 72, 76, 47, 13, 106],⟨areaIndex (0,7,8),true,(98011/1000000)⟩⟩, .regular ⟨.polynomial 26,[94, 26],⟨areaIndex (1,3,4),true,(694587/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[95, 27],⟨areaIndex (1,3,5),true,(694587/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 28],⟨areaIndex (2,3,5),true,(22173/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(22173/31250)⟩, ⟨areaIndex (1,3,5),true,(694587/1000000)⟩, ⟨areaIndex (1,3,4),true,(694587/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(98011/1000000)⟩, ⟨areaIndex (2,3,8),true,(31963/250000)⟩, ⟨areaIndex (5,7,8),true,(150827/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107949/1000000)⟩, ⟨areaIndex (1,3,8),true,(133997/1000000)⟩, ⟨areaIndex (0,1,7),true,(58759/500000)⟩,
   ⟨areaIndex (3,7,9),true,(29279/200000)⟩, ⟨areaIndex (3,4,7),false,(28333/50000)⟩, ⟨areaIndex (3,5,7),false,(640469/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 29,[8, 51, 15],⟨areaIndex (0,1,3),true,(33929/100000)⟩⟩, .regular ⟨.polynomial 30,[9, 4, 98],⟨areaIndex (0,1,8),true,(308529/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[118, 112, 15],⟨areaIndex (0,2,9),true,(310029/1000000)⟩⟩, .regular ⟨.polynomial 32,[116, 19, 83],⟨areaIndex (0,3,5),true,(342019/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[70, 11, 87],⟨areaIndex (1,4,8),false,(41709/62500)⟩⟩, .regular ⟨.polynomial 34,[104, 102, 33],⟨areaIndex (1,4,8),true,(61109/200000)⟩⟩,
   .regular ⟨.polynomial 1,[41, 10, 86],⟨areaIndex (2,5,8),false,(171537/250000)⟩⟩, .regular ⟨.polynomial 35,[98, 97, 33],⟨areaIndex (2,4,5),true,(305869/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[98, 14, 13],⟨areaIndex (2,5,8),true,(10993/31250)⟩⟩, .regular ⟨.polynomial 37,[99, 22, 54],⟨areaIndex (2,5,9),true,(338647/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[119, 64, 115, 12, 74],⟨areaIndex (1,2,3),true,(105509/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 108, 18, 110, 6],⟨areaIndex (1,3,7),true,(11547/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(11547/100000)⟩, ⟨areaIndex (1,2,3),true,(105509/1000000)⟩, ⟨areaIndex (2,5,9),true,(338647/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(10993/31250)⟩, ⟨areaIndex (2,4,5),true,(305869/1000000)⟩, ⟨areaIndex (2,5,8),false,(171537/250000)⟩,
   ⟨areaIndex (1,4,8),true,(61109/200000)⟩, ⟨areaIndex (1,4,8),false,(41709/62500)⟩, ⟨areaIndex (0,3,5),true,(342019/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(310029/1000000)⟩, ⟨areaIndex (0,1,8),true,(308529/1000000)⟩, ⟨areaIndex (0,1,3),true,(33929/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[1, 94, 14, 105, 44],⟨areaIndex (1,3,9),true,(130421/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 42, 1, 96, 23],⟨areaIndex (1,3,8),true,(5403/40000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 43, 28, 94, 25],⟨areaIndex (2,3,8),true,(130151/1000000)⟩⟩, .regular ⟨.polynomial 41,[136, 15, 11, 51, 80],⟨areaIndex (0,2,5),true,(10159/100000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 43, 17, 106, 51],⟨areaIndex (1,5,7),true,(13771/125000)⟩⟩, .regular ⟨.polynomial 42,[108, 44, 107, 47, 29],⟨areaIndex (4,5,7),true,(68417/500000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 35, 102, 26, 118, 69, 83],⟨areaIndex (0,4,7),true,(10299/100000)⟩⟩, .regular ⟨.polynomial 8,[21, 129, 101, 27, 6, 0, 83],⟨areaIndex (0,3,7),true,(30977/250000)⟩⟩,
   .regular ⟨.polynomial 11,[49, 56, 117, 20, 6, 110, 13],⟨areaIndex (1,3,7),true,(128447/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 3, 17, 120, 142, 51, 86],⟨areaIndex (0,4,7),true,(13807/125000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 97, 18, 16, 143, 105, 87],⟨areaIndex (0,4,8),true,(146141/1000000)⟩⟩, .regular ⟨.polynomial 13,[23, 97, 13, 106, 116, 98, 83],⟨areaIndex (2,4,8),true,(128123/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(128123/1000000)⟩, ⟨areaIndex (0,4,8),true,(146141/1000000)⟩, ⟨areaIndex (0,4,7),true,(13807/125000)⟩,
   ⟨areaIndex (1,3,7),true,(128447/1000000)⟩, ⟨areaIndex (0,3,7),true,(30977/250000)⟩, ⟨areaIndex (0,4,7),true,(10299/100000)⟩,
   ⟨areaIndex (4,5,7),true,(68417/500000)⟩, ⟨areaIndex (1,5,7),true,(13771/125000)⟩, ⟨areaIndex (0,2,5),true,(10159/100000)⟩,
   ⟨areaIndex (2,3,8),true,(130151/1000000)⟩, ⟨areaIndex (1,3,8),true,(5403/40000)⟩, ⟨areaIndex (1,3,9),true,(130421/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 46,[24, 134, 20, 37, 8, 33, 94],⟨areaIndex (5,7,9),true,(140003/1000000)⟩⟩, .regular ⟨.polynomial 15,[109, 43, 17, 101, 25, 99, 57],⟨areaIndex (5,8,9),true,(14843/100000)⟩⟩,
   .regular ⟨.polynomial 18,[139, 3, 109],⟨areaIndex (0,3,4),true,(332141/1000000)⟩⟩, .regular ⟨.polynomial 47,[92, 13, 107],⟨areaIndex (1,5,8),false,(762099/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 4, 111],⟨areaIndex (2,3,4),true,(175637/500000)⟩⟩, .regular ⟨.polynomial 48,[64, 14, 109],⟨areaIndex (2,5,8),false,(683849/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[121, 120, 12],⟨areaIndex (2,4,5),true,(161417/500000)⟩⟩, .regular ⟨.polynomial 21,[121, 44, 6],⟨areaIndex (2,5,9),true,(44629/125000)⟩⟩,
   .regular ⟨.polynomial 22,[112, 108, 6],⟨areaIndex (3,5,9),true,(33443/100000)⟩⟩, .regular ⟨.polynomial 23,[22],⟨areaIndex (1,2,5),true,(105509/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[34],⟨areaIndex (3,4,5),false,(9077/31250)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,4,5),false,(324363/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(324363/500000)⟩, ⟨areaIndex (3,4,5),false,(9077/31250)⟩, ⟨areaIndex (1,2,5),true,(105509/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(33443/100000)⟩, ⟨areaIndex (2,5,9),true,(44629/125000)⟩, ⟨areaIndex (2,4,5),true,(161417/500000)⟩,
   ⟨areaIndex (2,5,8),false,(683849/1000000)⟩, ⟨areaIndex (2,3,4),true,(175637/500000)⟩, ⟨areaIndex (1,5,8),false,(762099/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(332141/1000000)⟩, ⟨areaIndex (5,8,9),true,(14843/100000)⟩, ⟨areaIndex (5,7,9),true,(140003/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(338583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[60, 134, 40, 45, 34, 142, 55],⟨areaIndex (2,7,9),true,(25811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[109, 134, 148, 46, 11, 40, 120],⟨areaIndex (3,4,7),true,(67779/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[110, 135, 149, 47, 152, 25, 115],⟨areaIndex (3,7,8),true,(12297/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[111, 136, 150, 48, 17, 34, 114],⟨areaIndex (4,7,8),true,(126949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[110, 3, 151, 157, 37, 41, 8],⟨areaIndex (3,5,7),true,(386107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[111, 4, 152, 158, 58, 33, 16],⟨areaIndex (5,7,8),true,(17709/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[110, 123, 59, 156, 40, 136, 11],⟨areaIndex (2,8,9),true,(35957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[110, 5, 143, 23, 165, 40, 156],⟨areaIndex (0,5,7),true,(59447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[111, 128, 39, 31, 166, 41, 157],⟨areaIndex (0,5,8),true,(7123/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 3, 143, 29, 35, 46, 31],⟨areaIndex (2,3,7),true,(182781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 4, 144, 30, 152, 15, 3],⟨areaIndex (2,7,9),true,(132567/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(132567/1000000)⟩, ⟨areaIndex (2,3,7),true,(182781/1000000)⟩, ⟨areaIndex (0,5,8),true,(7123/40000)⟩,
   ⟨areaIndex (0,5,7),true,(59447/500000)⟩, ⟨areaIndex (2,8,9),true,(35957/250000)⟩, ⟨areaIndex (5,7,8),true,(17709/100000)⟩,
   ⟨areaIndex (3,5,7),true,(386107/1000000)⟩, ⟨areaIndex (4,7,8),true,(126949/1000000)⟩, ⟨areaIndex (3,7,8),true,(12297/125000)⟩,
   ⟨areaIndex (3,4,7),true,(67779/200000)⟩, ⟨areaIndex (2,7,9),true,(25811/200000)⟩, ⟨areaIndex (2,3,4),false,(338583/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[83, 6, 138, 1, 83],⟨areaIndex (2,3,7),false,(427893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[84, 7, 139, 2, 84],⟨areaIndex (3,5,7),false,(631219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[85, 8, 140, 3, 19, 134],⟨areaIndex (4,5,7),true,(29393/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 0, 141, 142, 14, 16],⟨areaIndex (3,4,7),false,(524653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 1, 142, 143, 145, 134, 19],⟨areaIndex (3,7,9),true,(6171/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[23, 10, 59, 143, 177, 174, 51],⟨areaIndex (0,1,7),true,(12231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[115, 128, 130, 137, 7, 145, 6],⟨areaIndex (2,7,8),true,(110333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 12, 15, 135, 55, 8],⟨areaIndex (2,3,8),true,(137511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[116, 30, 132, 136, 36, 11, 166],⟨areaIndex (0,7,8),true,(20289/200000)⟩⟩, .regular ⟨.polynomial 26,[154, 17],⟨areaIndex (1,3,4),true,(349113/500000)⟩⟩,
   .regular ⟨.polynomial 27,[155, 18],⟨areaIndex (1,3,5),true,(349113/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 19],⟨areaIndex (2,3,5),true,(715559/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(715559/1000000)⟩, ⟨areaIndex (1,3,5),true,(349113/500000)⟩, ⟨areaIndex (1,3,4),true,(349113/500000)⟩,
   ⟨areaIndex (0,7,8),true,(20289/200000)⟩, ⟨areaIndex (2,3,8),true,(137511/1000000)⟩, ⟨areaIndex (2,7,8),true,(110333/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(12231/100000)⟩, ⟨areaIndex (3,7,9),true,(6171/40000)⟩, ⟨areaIndex (3,4,7),false,(524653/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(29393/200000)⟩, ⟨areaIndex (3,5,7),false,(631219/1000000)⟩, ⟨areaIndex (2,3,7),false,(427893/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[6, 40, 39],⟨areaIndex (0,1,3),true,(74933/200000)⟩⟩, .regular ⟨.polynomial 30,[7, 4, 158],⟨areaIndex (0,1,8),true,(63351/200000)⟩⟩,
   .regular ⟨.polynomial 31,[178, 172, 14],⟨areaIndex (0,2,9),true,(318567/1000000)⟩⟩, .regular ⟨.polynomial 32,[176, 17, 143],⟨areaIndex (0,3,5),true,(14563/40000)⟩⟩,
   .regular ⟨.polynomial 34,[163, 161, 23],⟨areaIndex (1,4,8),true,(312949/1000000)⟩⟩, .regular ⟨.polynomial 1,[100, 9, 145],⟨areaIndex (2,5,8),false,(676489/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[157, 156, 15],⟨areaIndex (2,4,5),true,(66593/200000)⟩⟩, .regular ⟨.polynomial 36,[157, 12, 24],⟨areaIndex (2,5,8),true,(380423/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[158, 20, 43],⟨areaIndex (2,5,9),true,(36557/100000)⟩⟩, .regular ⟨.polynomial 2,[178, 56, 174, 11, 133],⟨areaIndex (1,2,3),true,(28323/250000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 152, 12, 163, 33],⟨areaIndex (1,3,9),true,(142569/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 31, 50, 154, 19],⟨areaIndex (1,3,8),true,(15369/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(15369/100000)⟩, ⟨areaIndex (1,3,9),true,(142569/1000000)⟩, ⟨areaIndex (1,2,3),true,(28323/250000)⟩,
   ⟨areaIndex (2,5,9),true,(36557/100000)⟩, ⟨areaIndex (2,5,8),true,(380423/1000000)⟩, ⟨areaIndex (2,4,5),true,(66593/200000)⟩,
   ⟨areaIndex (2,5,8),false,(676489/1000000)⟩, ⟨areaIndex (1,4,8),true,(312949/1000000)⟩, ⟨areaIndex (0,3,5),true,(14563/40000)⟩,
   ⟨areaIndex (0,2,9),true,(318567/1000000)⟩, ⟨areaIndex (0,1,8),true,(63351/200000)⟩, ⟨areaIndex (0,1,3),true,(74933/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[12, 32, 25, 152, 22],⟨areaIndex (2,3,8),true,(2769/20000)⟩⟩, .regular ⟨.polynomial 41,[194, 13, 9, 39, 138],⟨areaIndex (0,2,5),true,(106001/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 32, 15, 164, 109],⟨areaIndex (1,5,7),true,(29127/250000)⟩⟩, .regular ⟨.polynomial 42,[166, 33, 165, 36, 26],⟨areaIndex (4,5,7),true,(78787/500000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 186, 158, 22, 5, 54, 140],⟨areaIndex (0,3,7),true,(12837/100000)⟩⟩, .regular ⟨.polynomial 50,[44, 184, 8, 56, 170, 2, 112],⟨areaIndex (1,7,9),true,(12251/125000)⟩⟩,
   .regular ⟨.polynomial 11,[38, 44, 175, 18, 6, 168, 12],⟨areaIndex (1,3,7),true,(67421/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 3, 15, 178, 200, 40, 144],⟨areaIndex (0,4,7),true,(7853/62500)⟩⟩,
   .regular ⟨.polynomial 45,[19, 155, 16, 15, 201, 163, 145],⟨areaIndex (0,4,8),true,(9937/62500)⟩⟩, .regular ⟨.polynomial 13,[21, 155, 12, 164, 174, 156, 141],⟨areaIndex (2,4,8),true,(65911/500000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 192, 18, 34, 8, 29, 152],⟨areaIndex (5,7,9),true,(74479/500000)⟩⟩, .regular ⟨.polynomial 15,[167, 39, 16, 159, 23, 157, 46],⟨areaIndex (5,8,9),true,(81877/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(81877/500000)⟩, ⟨areaIndex (5,7,9),true,(74479/500000)⟩, ⟨areaIndex (2,4,8),true,(65911/500000)⟩,
   ⟨areaIndex (0,4,8),true,(9937/62500)⟩, ⟨areaIndex (0,4,7),true,(7853/62500)⟩, ⟨areaIndex (1,3,7),true,(67421/500000)⟩,
   ⟨areaIndex (1,7,9),true,(12251/125000)⟩, ⟨areaIndex (0,3,7),true,(12837/100000)⟩, ⟨areaIndex (4,5,7),true,(78787/500000)⟩,
   ⟨areaIndex (1,5,7),true,(29127/250000)⟩, ⟨areaIndex (0,2,5),true,(106001/1000000)⟩, ⟨areaIndex (2,3,8),true,(2769/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[197, 3, 167],⟨areaIndex (0,3,4),true,(10781/31250)⟩⟩, .regular ⟨.polynomial 47,[150, 13, 165],⟨areaIndex (1,5,8),false,(185871/250000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 183, 43],⟨areaIndex (1,5,8),true,(193299/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 5, 170],⟨areaIndex (2,3,4),true,(45409/125000)⟩⟩,
   .regular ⟨.polynomial 49,[179, 178, 12],⟨areaIndex (2,4,5),true,(171787/500000)⟩⟩, .regular ⟨.polynomial 21,[179, 41, 6],⟨areaIndex (2,5,9),true,(14981/40000)⟩⟩,
   .regular ⟨.polynomial 22,[170, 166, 6],⟨areaIndex (3,5,9),true,(174877/500000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(28323/250000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(284441/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(79591/125000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(328213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[166, 17, 205, 41, 10, 37, 177],⟨areaIndex (3,4,7),true,(21341/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(21341/62500)⟩, ⟨areaIndex (2,3,4),false,(328213/500000)⟩, ⟨areaIndex (2,4,5),false,(79591/125000)⟩,
   ⟨areaIndex (3,4,5),false,(284441/1000000)⟩, ⟨areaIndex (1,2,5),true,(28323/250000)⟩, ⟨areaIndex (3,5,9),true,(174877/500000)⟩,
   ⟨areaIndex (2,5,9),true,(14981/40000)⟩, ⟨areaIndex (2,4,5),true,(171787/500000)⟩, ⟨areaIndex (2,3,4),true,(45409/125000)⟩,
   ⟨areaIndex (1,5,8),true,(193299/500000)⟩, ⟨areaIndex (1,5,8),false,(185871/250000)⟩, ⟨areaIndex (0,3,4),true,(10781/31250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[167, 18, 206, 42, 209, 24, 172],⟨areaIndex (3,7,8),true,(20151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[168, 19, 207, 43, 16, 32, 171],⟨areaIndex (4,7,8),true,(16249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[167, 50, 208, 214, 34, 38, 7],⟨areaIndex (3,5,7),true,(401509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[168, 51, 209, 215, 53, 31, 15],⟨areaIndex (5,7,8),true,(48881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[167, 180, 54, 213, 37, 193, 10],⟨areaIndex (2,8,9),true,(73289/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[167, 5, 200, 22, 222, 37, 213],⟨areaIndex (0,5,7),true,(30297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[168, 185, 37, 30, 223, 38, 214],⟨areaIndex (0,5,8),true,(93927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[168, 183, 16, 31, 11, 138],⟨areaIndex (2,5,8),false,(83799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 4, 201, 29, 34, 44, 31],⟨areaIndex (2,3,7),true,(19257/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 5, 202, 30, 210, 15, 4],⟨areaIndex (2,7,9),true,(136611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[141, 7, 196, 1, 141],⟨areaIndex (2,3,7),false,(412491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[142, 8, 197, 2, 142],⟨areaIndex (3,5,7),false,(62143/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(62143/100000)⟩, ⟨areaIndex (2,3,7),false,(412491/1000000)⟩, ⟨areaIndex (2,7,9),true,(136611/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(19257/100000)⟩, ⟨areaIndex (2,5,8),false,(83799/125000)⟩, ⟨areaIndex (0,5,8),true,(93927/500000)⟩,
   ⟨areaIndex (0,5,7),true,(30297/250000)⟩, ⟨areaIndex (2,8,9),true,(73289/500000)⟩, ⟨areaIndex (5,7,8),true,(48881/250000)⟩,
   ⟨areaIndex (3,5,7),true,(401509/1000000)⟩, ⟨areaIndex (4,7,8),true,(16249/125000)⟩, ⟨areaIndex (3,7,8),true,(20151/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[143, 9, 198, 3, 19, 192],⟨areaIndex (4,5,7),true,(40407/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 0, 199, 200, 14, 16],⟨areaIndex (3,4,7),false,(253109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 1, 200, 201, 203, 192, 19],⟨areaIndex (3,7,9),true,(39417/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 11, 56, 201, 235, 232, 49],⟨areaIndex (0,1,7),true,(3101/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[173, 186, 188, 195, 7, 203, 6],⟨areaIndex (2,7,8),true,(112187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 13, 16, 193, 53, 8],⟨areaIndex (2,3,8),true,(28967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[174, 30, 190, 194, 37, 12, 224],⟨areaIndex (0,7,8),true,(103157/1000000)⟩⟩, .regular ⟨.polynomial 26,[212, 18],⟨areaIndex (1,3,4),true,(140121/200000)⟩⟩,
   .regular ⟨.polynomial 27,[213, 19],⟨areaIndex (1,3,5),true,(140121/200000)⟩⟩, .regular ⟨.polynomial 28,[4, 20],⟨areaIndex (2,3,5),true,(44987/62500)⟩⟩,
   .regular ⟨.polynomial 29,[6, 41, 39],⟨areaIndex (0,1,3),true,(96813/250000)⟩⟩, .regular ⟨.polynomial 30,[7, 4, 216],⟨areaIndex (0,1,8),true,(320197/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(320197/1000000)⟩, ⟨areaIndex (0,1,3),true,(96813/250000)⟩, ⟨areaIndex (2,3,5),true,(44987/62500)⟩,
   ⟨areaIndex (1,3,5),true,(140121/200000)⟩, ⟨areaIndex (1,3,4),true,(140121/200000)⟩, ⟨areaIndex (0,7,8),true,(103157/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(28967/200000)⟩, ⟨areaIndex (2,7,8),true,(112187/1000000)⟩, ⟨areaIndex (0,1,7),true,(3101/25000)⟩,
   ⟨areaIndex (3,7,9),true,(39417/250000)⟩, ⟨areaIndex (3,4,7),false,(253109/500000)⟩, ⟨areaIndex (4,5,7),true,(40407/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[236, 230, 14],⟨areaIndex (0,2,9),true,(322611/1000000)⟩⟩, .regular ⟨.polynomial 32,[234, 18, 201],⟨areaIndex (0,3,5),true,(186927/500000)⟩⟩,
   .regular ⟨.polynomial 34,[221, 219, 24],⟨areaIndex (1,4,8),true,(39499/125000)⟩⟩, .regular ⟨.polynomial 1,[158, 9, 203],⟨areaIndex (2,5,8),false,(133833/200000)⟩⟩,
   .regular ⟨.polynomial 35,[215, 214, 15],⟨areaIndex (2,4,5),true,(86907/250000)⟩⟩, .regular ⟨.polynomial 36,[215, 12, 25],⟨areaIndex (2,5,8),true,(400711/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[216, 20, 43],⟨areaIndex (2,5,9),true,(378569/1000000)⟩⟩, .regular ⟨.polynomial 2,[236, 56, 232, 11, 191],⟨areaIndex (1,2,3),true,(117329/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 210, 12, 221, 33],⟨areaIndex (1,3,9),true,(149127/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 32, 50, 212, 19],⟨areaIndex (1,3,8),true,(164217/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 33, 25, 210, 22],⟨areaIndex (2,3,8),true,(145521/1000000)⟩⟩, .regular ⟨.polynomial 41,[252, 13, 9, 39, 196],⟨areaIndex (0,2,5),true,(110379/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(110379/1000000)⟩, ⟨areaIndex (2,3,8),true,(145521/1000000)⟩, ⟨areaIndex (1,3,8),true,(164217/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(149127/1000000)⟩, ⟨areaIndex (1,2,3),true,(117329/1000000)⟩, ⟨areaIndex (2,5,9),true,(378569/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(400711/1000000)⟩, ⟨areaIndex (2,4,5),true,(86907/250000)⟩, ⟨areaIndex (2,5,8),false,(133833/200000)⟩,
   ⟨areaIndex (1,4,8),true,(39499/125000)⟩, ⟨areaIndex (0,3,5),true,(186927/500000)⟩, ⟨areaIndex (0,2,9),true,(322611/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[40, 33, 15, 222, 167],⟨areaIndex (1,5,7),true,(30497/250000)⟩⟩, .regular ⟨.polynomial 42,[224, 34, 223, 37, 26],⟨areaIndex (4,5,7),true,(41877/250000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 244, 216, 22, 5, 54, 198],⟨areaIndex (0,3,7),true,(53/400)⟩⟩, .regular ⟨.polynomial 50,[44, 242, 8, 56, 228, 2, 170],⟨areaIndex (1,7,9),true,(104651/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[39, 44, 233, 18, 6, 226, 12],⟨areaIndex (1,3,7),true,(139917/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 3, 15, 236, 258, 41, 202],⟨areaIndex (0,4,7),true,(26539/200000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 213, 16, 15, 259, 221, 203],⟨areaIndex (0,4,8),true,(164413/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 213, 12, 222, 232, 214, 199],⟨areaIndex (2,4,8),true,(133757/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 250, 18, 34, 8, 29, 210],⟨areaIndex (5,7,9),true,(153787/1000000)⟩⟩, .regular ⟨.polynomial 15,[225, 40, 16, 217, 23, 215, 46],⟨areaIndex (5,8,9),true,(85997/500000)⟩⟩,
   .regular ⟨.polynomial 18,[255, 3, 225],⟨areaIndex (0,3,4),true,(350413/1000000)⟩⟩, .regular ⟨.polynomial 47,[208, 13, 223],⟨areaIndex (1,5,8),false,(732957/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(732957/1000000)⟩, ⟨areaIndex (0,3,4),true,(350413/1000000)⟩, ⟨areaIndex (5,8,9),true,(85997/500000)⟩,
   ⟨areaIndex (5,7,9),true,(153787/1000000)⟩, ⟨areaIndex (2,4,8),true,(133757/1000000)⟩, ⟨areaIndex (0,4,8),true,(164413/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(26539/200000)⟩, ⟨areaIndex (1,3,7),true,(139917/1000000)⟩, ⟨areaIndex (1,7,9),true,(104651/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(53/400)⟩, ⟨areaIndex (4,5,7),true,(41877/250000)⟩, ⟨areaIndex (1,5,7),true,(30497/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[11, 241, 44],⟨areaIndex (1,5,8),true,(25657/62500)⟩⟩, .regular ⟨.polynomial 20,[14, 5, 228],⟨areaIndex (2,3,4),true,(186139/500000)⟩⟩,
   .regular ⟨.polynomial 49,[237, 236, 12],⟨areaIndex (2,4,5),true,(88377/250000)⟩⟩, .regular ⟨.polynomial 21,[237, 41, 6],⟨areaIndex (2,5,9),true,(191699/500000)⟩⟩,
   .regular ⟨.polynomial 22,[228, 224, 6],⟨areaIndex (3,5,9),true,(178997/500000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(117329/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (3,4,5),false,(17513/62500)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(313861/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(161623/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[224, 17, 263, 41, 10, 37, 235],⟨areaIndex (3,4,7),true,(171571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[225, 18, 264, 42, 267, 24, 230],⟨areaIndex (3,7,8),true,(1021/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[226, 19, 265, 43, 16, 32, 229],⟨areaIndex (4,7,8),true,(65881/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(65881/500000)⟩, ⟨areaIndex (3,7,8),true,(1021/10000)⟩, ⟨areaIndex (3,4,7),true,(171571/500000)⟩,
   ⟨areaIndex (2,3,4),false,(161623/250000)⟩, ⟨areaIndex (2,4,5),false,(313861/500000)⟩, ⟨areaIndex (3,4,5),false,(17513/62500)⟩,
   ⟨areaIndex (1,2,5),true,(117329/1000000)⟩, ⟨areaIndex (3,5,9),true,(178997/500000)⟩, ⟨areaIndex (2,5,9),true,(191699/500000)⟩,
   ⟨areaIndex (2,4,5),true,(88377/250000)⟩, ⟨areaIndex (2,3,4),true,(186139/500000)⟩, ⟨areaIndex (1,5,8),true,(25657/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[225, 50, 266, 272, 34, 38, 7],⟨areaIndex (3,5,7),true,(204799/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[226, 51, 267, 273, 54, 31, 15],⟨areaIndex (5,7,8),true,(41153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[225, 238, 55, 271, 37, 251, 10],⟨areaIndex (2,8,9),true,(147943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[225, 5, 258, 22, 280, 37, 271],⟨areaIndex (0,5,7),true,(24441/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[226, 243, 37, 30, 281, 38, 272],⟨areaIndex (0,5,8),true,(24029/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[226, 241, 16, 31, 11, 196],⟨areaIndex (2,5,8),false,(66037/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 4, 259, 29, 34, 44, 31],⟨areaIndex (2,3,7),true,(198463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 5, 260, 30, 268, 15, 4],⟨areaIndex (2,7,9),true,(13899/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[199, 7, 254, 1, 199],⟨areaIndex (2,3,7),false,(202201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[200, 8, 255, 2, 200],⟨areaIndex (3,5,7),false,(615537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[201, 9, 256, 3, 19, 250],⟨areaIndex (4,5,7),true,(84589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 0, 257, 258, 14, 16],⟨areaIndex (3,4,7),false,(99289/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(99289/200000)⟩, ⟨areaIndex (4,5,7),true,(84589/500000)⟩, ⟨areaIndex (3,5,7),false,(615537/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(202201/500000)⟩, ⟨areaIndex (2,7,9),true,(13899/100000)⟩, ⟨areaIndex (2,3,7),true,(198463/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(66037/100000)⟩, ⟨areaIndex (0,5,8),true,(24029/125000)⟩, ⟨areaIndex (0,5,7),true,(24441/200000)⟩,
   ⟨areaIndex (2,8,9),true,(147943/1000000)⟩, ⟨areaIndex (5,7,8),true,(41153/200000)⟩, ⟨areaIndex (3,5,7),true,(204799/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 1, 258, 259, 261, 250, 19],⟨areaIndex (3,7,9),true,(19977/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 11, 56, 259, 293, 290, 49],⟨areaIndex (0,1,7),true,(31249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[231, 244, 246, 253, 7, 261, 6],⟨areaIndex (2,7,8),true,(22659/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[5, 13, 16, 251, 18, 24, 262],⟨areaIndex (2,4,8),false,(368893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 14, 17, 252, 265, 24, 8],⟨areaIndex (2,8,9),true,(148117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[233, 31, 249, 253, 38, 13, 283],⟨areaIndex (0,7,8),true,(653/6250)⟩⟩,
   .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [26, 22] ⟨areaIndex (2,4,9),true,(39381/200000)⟩, .regular ⟨.polynomial 26,[272, 20],⟨areaIndex (1,3,4),true,(14039/20000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 21],⟨areaIndex (2,3,5),true,(144449/200000)⟩⟩, .regular ⟨.polynomial 29,[7, 42, 40],⟨areaIndex (0,1,3),true,(397413/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 4, 275],⟨areaIndex (0,1,8),true,(80619/250000)⟩⟩, .regular ⟨.polynomial 31,[295, 289, 15],⟨areaIndex (0,2,9),true,(32499/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(32499/100000)⟩, ⟨areaIndex (0,1,8),true,(80619/250000)⟩, ⟨areaIndex (0,1,3),true,(397413/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(144449/200000)⟩, ⟨areaIndex (1,3,4),true,(14039/20000)⟩, ⟨areaIndex (2,4,9),true,(39381/200000)⟩,
   ⟨areaIndex (0,7,8),true,(653/6250)⟩, ⟨areaIndex (2,8,9),true,(148117/1000000)⟩, ⟨areaIndex (2,4,8),false,(368893/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(22659/200000)⟩, ⟨areaIndex (0,1,7),true,(31249/250000)⟩, ⟨areaIndex (3,7,9),true,(19977/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[293, 19, 260],⟨areaIndex (0,3,5),true,(47279/125000)⟩⟩, .regular ⟨.polynomial 34,[280, 278, 25],⟨areaIndex (1,4,8),true,(158881/500000)⟩⟩,
   .regular ⟨.polynomial 35,[273, 272, 15],⟨areaIndex (2,4,5),true,(177589/500000)⟩⟩, .regular ⟨.polynomial 36,[273, 12, 25],⟨areaIndex (2,5,8),true,(20603/50000)⟩⟩,
   .regular ⟨.polynomial 37,[274, 20, 43],⟨areaIndex (2,5,9),true,(385777/1000000)⟩⟩, .regular ⟨.polynomial 2,[294, 56, 290, 9, 249],⟨areaIndex (1,2,3),true,(23903/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 268, 10, 279, 33],⟨areaIndex (1,3,9),true,(30511/200000)⟩⟩, .regular ⟨.polynomial 39,[11, 32, 50, 270, 19],⟨areaIndex (1,3,8),true,(6823/40000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 33, 25, 268, 22],⟨areaIndex (2,3,8),true,(29957/200000)⟩⟩, .regular ⟨.polynomial 41,[310, 12, 8, 39, 254],⟨areaIndex (0,2,5),true,(112653/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[297, 33, 53, 280, 25],⟨areaIndex (1,5,7),true,(126371/1000000)⟩⟩, .regular ⟨.polynomial 42,[282, 34, 281, 37, 26],⟨areaIndex (4,5,7),true,(173107/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(173107/1000000)⟩, ⟨areaIndex (1,5,7),true,(126371/1000000)⟩, ⟨areaIndex (0,2,5),true,(112653/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(29957/200000)⟩, ⟨areaIndex (1,3,8),true,(6823/40000)⟩, ⟨areaIndex (1,3,9),true,(30511/200000)⟩,
   ⟨areaIndex (1,2,3),true,(23903/200000)⟩, ⟨areaIndex (2,5,9),true,(385777/1000000)⟩, ⟨areaIndex (2,5,8),true,(20603/50000)⟩,
   ⟨areaIndex (2,4,5),true,(177589/500000)⟩, ⟨areaIndex (1,4,8),true,(158881/500000)⟩, ⟨areaIndex (0,3,5),true,(47279/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[16, 302, 274, 22, 5, 54, 256],⟨areaIndex (0,3,7),true,(67311/500000)⟩⟩, .regular ⟨.polynomial 54,[267, 300, 20, 292, 18, 290, 21],⟨areaIndex (1,7,9),true,(110427/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[39, 44, 291, 17, 6, 284, 32],⟨areaIndex (1,3,7),true,(35969/250000)⟩⟩, .regular ⟨.polynomial 44,[17, 3, 14, 294, 316, 41, 260],⟨areaIndex (0,4,7),true,(137231/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 271, 15, 14, 317, 279, 261],⟨areaIndex (0,4,8),true,(167441/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 271, 12, 280, 290, 272, 257],⟨areaIndex (2,4,8),true,(67421/500000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 308, 17, 34, 8, 29, 268],⟨areaIndex (5,7,9),true,(156429/1000000)⟩⟩, .regular ⟨.polynomial 15,[283, 26, 16, 275, 22, 273, 46],⟨areaIndex (5,8,9),true,(176297/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[313, 3, 283],⟨areaIndex (0,3,4),true,(353441/1000000)⟩⟩, .regular ⟨.polynomial 47,[266, 13, 281],⟨areaIndex (1,5,8),false,(726599/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 299, 44],⟨areaIndex (1,5,8),true,(26571/62500)⟩⟩, .regular ⟨.polynomial 20,[14, 5, 286],⟨areaIndex (2,3,4),true,(377627/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(377627/1000000)⟩, ⟨areaIndex (1,5,8),true,(26571/62500)⟩, ⟨areaIndex (1,5,8),false,(726599/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(353441/1000000)⟩, ⟨areaIndex (5,8,9),true,(176297/1000000)⟩, ⟨areaIndex (5,7,9),true,(156429/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(67421/500000)⟩, ⟨areaIndex (0,4,8),true,(167441/1000000)⟩, ⟨areaIndex (0,4,7),true,(137231/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(35969/250000)⟩, ⟨areaIndex (1,7,9),true,(110427/1000000)⟩, ⟨areaIndex (0,3,7),true,(67311/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 49,[295, 294, 12],⟨areaIndex (2,4,5),true,(359107/1000000)⟩⟩, .regular ⟨.polynomial 21,[295, 41, 6],⟨areaIndex (2,5,9),true,(388419/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[286, 282, 6],⟨areaIndex (3,5,9),true,(362297/1000000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(23903/200000)⟩⟩,
   .regular ⟨.polynomial 24,[31],⟨areaIndex (3,4,5),false,(55551/200000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(622373/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(640893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[282, 17, 321, 41, 10, 35, 293],⟨areaIndex (3,4,7),true,(17217/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[283, 18, 322, 42, 325, 24, 288],⟨areaIndex (3,7,8),true,(1608/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[284, 19, 323, 43, 16, 31, 287],⟨areaIndex (4,7,8),true,(26603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[283, 50, 324, 330, 33, 37, 7],⟨areaIndex (3,5,7),true,(413723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[284, 51, 325, 331, 54, 31, 15],⟨areaIndex (5,7,8),true,(211081/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(211081/1000000)⟩, ⟨areaIndex (3,5,7),true,(413723/1000000)⟩, ⟨areaIndex (4,7,8),true,(26603/200000)⟩,
   ⟨areaIndex (3,7,8),true,(1608/15625)⟩, ⟨areaIndex (3,4,7),true,(17217/50000)⟩, ⟨areaIndex (2,3,4),false,(640893/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(622373/1000000)⟩, ⟨areaIndex (3,4,5),false,(55551/200000)⟩, ⟨areaIndex (1,2,5),true,(23903/200000)⟩,
   ⟨areaIndex (3,5,9),true,(362297/1000000)⟩, ⟨areaIndex (2,5,9),true,(388419/1000000)⟩, ⟨areaIndex (2,4,5),true,(359107/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[283, 296, 55, 329, 36, 309, 10],⟨areaIndex (2,8,9),true,(5949/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[283, 5, 316, 22, 338, 36, 329],⟨areaIndex (0,5,7),true,(6133/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[284, 301, 36, 30, 339, 37, 330],⟨areaIndex (0,5,8),true,(194343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[284, 299, 16, 31, 11, 254],⟨areaIndex (2,5,8),false,(32717/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 4, 317, 29, 34, 43, 31],⟨areaIndex (2,3,7),true,(8077/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 5, 318, 30, 326, 15, 4],⟨areaIndex (2,7,9),true,(140503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[257, 7, 312, 1, 257],⟨areaIndex (2,3,7),false,(400277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[258, 8, 313, 2, 258],⟨areaIndex (3,5,7),false,(24483/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[259, 9, 314, 3, 19, 308],⟨areaIndex (4,5,7),true,(8667/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 0, 315, 316, 14, 16],⟨areaIndex (3,4,7),false,(490863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 1, 316, 317, 319, 308, 19],⟨areaIndex (3,7,9),true,(80517/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 11, 56, 317, 351, 348, 48],⟨areaIndex (0,1,7),true,(62807/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(62807/500000)⟩, ⟨areaIndex (3,7,9),true,(80517/500000)⟩, ⟨areaIndex (3,4,7),false,(490863/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(8667/50000)⟩, ⟨areaIndex (3,5,7),false,(24483/40000)⟩, ⟨areaIndex (2,3,7),false,(400277/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(140503/1000000)⟩, ⟨areaIndex (2,3,7),true,(8077/40000)⟩, ⟨areaIndex (2,5,8),false,(32717/50000)⟩,
   ⟨areaIndex (0,5,8),true,(194343/1000000)⟩, ⟨areaIndex (0,5,7),true,(6133/50000)⟩, ⟨areaIndex (2,8,9),true,(5949/40000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[289, 302, 304, 311, 7, 319, 6],⟨areaIndex (2,7,8),true,(56981/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[5, 13, 16, 309, 18, 24, 320],⟨areaIndex (2,4,8),false,(11289/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 14, 17, 310, 323, 24, 8],⟨areaIndex (2,8,9),true,(2342/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[291, 31, 307, 311, 38, 13, 341],⟨areaIndex (0,7,8),true,(26297/250000)⟩⟩,
   .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [26, 22] ⟨areaIndex (2,4,9),true,(100547/500000)⟩, .regular ⟨.polynomial 26,[330, 20],⟨areaIndex (1,3,4),true,(351381/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 21],⟨areaIndex (2,3,5),true,(180931/250000)⟩⟩, .regular ⟨.polynomial 29,[7, 42, 40],⟨areaIndex (0,1,3),true,(25257/62500)⟩⟩,
   .regular ⟨.polynomial 30,[8, 4, 333],⟨areaIndex (0,1,8),true,(161901/500000)⟩⟩, .regular ⟨.polynomial 32,[350, 18, 317],⟨areaIndex (0,3,5),true,(380343/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[337, 335, 24],⟨areaIndex (1,4,8),true,(63803/200000)⟩⟩, .regular ⟨.polynomial 35,[330, 329, 14],⟨areaIndex (2,4,5),true,(17967/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(17967/50000)⟩, ⟨areaIndex (1,4,8),true,(63803/200000)⟩, ⟨areaIndex (0,3,5),true,(380343/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(161901/500000)⟩, ⟨areaIndex (0,1,3),true,(25257/62500)⟩, ⟨areaIndex (2,3,5),true,(180931/250000)⟩,
   ⟨areaIndex (1,3,4),true,(351381/500000)⟩, ⟨areaIndex (2,4,9),true,(100547/500000)⟩, ⟨areaIndex (0,7,8),true,(26297/250000)⟩,
   ⟨areaIndex (2,8,9),true,(2342/15625)⟩, ⟨areaIndex (2,4,8),false,(11289/31250)⟩, ⟨areaIndex (2,7,8),true,(56981/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[330, 11, 24],⟨areaIndex (2,5,8),true,(418043/1000000)⟩⟩, .regular ⟨.polynomial 37,[331, 19, 42],⟨areaIndex (2,5,9),true,(97483/250000)⟩⟩,
   .regular ⟨.polynomial 2,[351, 55, 347, 8, 306],⟨areaIndex (1,2,3),true,(120669/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 325, 9, 336, 32],⟨areaIndex (1,3,9),true,(38627/250000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 31, 49, 327, 18],⟨areaIndex (1,3,8),true,(43649/250000)⟩⟩, .regular ⟨.polynomial 40,[10, 32, 24, 325, 21],⟨areaIndex (2,3,8),true,(30473/200000)⟩⟩,
   .regular ⟨.polynomial 41,[367, 11, 8, 38, 311],⟨areaIndex (0,2,5),true,(56941/500000)⟩⟩, .regular ⟨.polynomial 53,[354, 32, 52, 337, 24],⟨areaIndex (1,5,7),true,(8097/62500)⟩⟩,
   .regular ⟨.polynomial 42,[339, 33, 338, 36, 25],⟨areaIndex (4,5,7),true,(176127/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 359, 331, 21, 5, 53, 313],⟨areaIndex (0,3,7),true,(135973/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[324, 357, 19, 349, 17, 347, 20],⟨areaIndex (1,7,9),true,(114299/1000000)⟩⟩, .regular ⟨.polynomial 11,[38, 43, 348, 16, 6, 341, 31],⟨areaIndex (1,3,7),true,(146473/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(146473/1000000)⟩, ⟨areaIndex (1,7,9),true,(114299/1000000)⟩, ⟨areaIndex (0,3,7),true,(135973/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(176127/1000000)⟩, ⟨areaIndex (1,5,7),true,(8097/62500)⟩, ⟨areaIndex (0,2,5),true,(56941/500000)⟩,
   ⟨areaIndex (2,3,8),true,(30473/200000)⟩, ⟨areaIndex (1,3,8),true,(43649/250000)⟩, ⟨areaIndex (1,3,9),true,(38627/250000)⟩,
   ⟨areaIndex (1,2,3),true,(120669/1000000)⟩, ⟨areaIndex (2,5,9),true,(97483/250000)⟩, ⟨areaIndex (2,5,8),true,(418043/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[16, 3, 14, 351, 373, 40, 317],⟨areaIndex (0,4,7),true,(27989/200000)⟩⟩, .regular ⟨.polynomial 45,[17, 328, 15, 14, 374, 336, 318],⟨areaIndex (0,4,8),true,(169229/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 328, 12, 337, 347, 329, 314],⟨areaIndex (2,4,8),true,(67737/500000)⟩⟩, .regular ⟨.polynomial 46,[20, 365, 17, 33, 8, 28, 325],⟨areaIndex (5,7,9),true,(2468/15625)⟩⟩,
   .regular ⟨.polynomial 15,[340, 25, 16, 332, 21, 330, 45],⟨areaIndex (5,8,9),true,(178913/1000000)⟩⟩, .regular ⟨.polynomial 18,[370, 3, 340],⟨areaIndex (0,3,4),true,(355229/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[323, 13, 338],⟨areaIndex (1,5,8),false,(361289/500000)⟩⟩, .regular ⟨.polynomial 51,[11, 356, 43],⟨areaIndex (1,5,8),true,(433633/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 5, 343],⟨areaIndex (2,3,4),true,(380839/1000000)⟩⟩, .regular ⟨.polynomial 49,[352, 351, 12],⟨areaIndex (2,4,5),true,(362127/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[352, 40, 6],⟨areaIndex (2,5,9),true,(78291/200000)⟩⟩, .regular ⟨.polynomial 22,[343, 339, 6],⟨areaIndex (3,5,9),true,(364913/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(364913/1000000)⟩, ⟨areaIndex (2,5,9),true,(78291/200000)⟩, ⟨areaIndex (2,4,5),true,(362127/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(380839/1000000)⟩, ⟨areaIndex (1,5,8),true,(433633/1000000)⟩, ⟨areaIndex (1,5,8),false,(361289/500000)⟩,
   ⟨areaIndex (0,3,4),true,(355229/1000000)⟩, ⟨areaIndex (5,8,9),true,(178913/1000000)⟩, ⟨areaIndex (5,7,9),true,(2468/15625)⟩,
   ⟨areaIndex (2,4,8),true,(67737/500000)⟩, ⟨areaIndex (0,4,8),true,(169229/1000000)⟩, ⟨areaIndex (0,4,7),true,(27989/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(120669/1000000)⟩⟩, .regular ⟨.polynomial 24,[30],⟨areaIndex (3,4,5),false,(69069/250000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(619161/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(637873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[339, 17, 378, 40, 10, 34, 350],⟨areaIndex (3,4,7),true,(2157/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[340, 18, 379, 41, 382, 24, 345],⟨areaIndex (3,7,8),true,(51713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[341, 19, 380, 42, 16, 31, 344],⟨areaIndex (4,7,8),true,(33463/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[340, 49, 381, 387, 33, 36, 7],⟨areaIndex (3,5,7),true,(416119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[341, 50, 382, 388, 53, 31, 15],⟨areaIndex (5,7,8),true,(214081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[339, 4, 372, 21, 394, 35, 385],⟨areaIndex (0,5,7),true,(122879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[340, 357, 35, 29, 395, 36, 386],⟨areaIndex (0,5,8),true,(24437/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[340, 355, 15, 30, 10, 310],⟨areaIndex (2,5,8),false,(650549/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(650549/1000000)⟩, ⟨areaIndex (0,5,8),true,(24437/125000)⟩, ⟨areaIndex (0,5,7),true,(122879/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(214081/1000000)⟩, ⟨areaIndex (3,5,7),true,(416119/1000000)⟩, ⟨areaIndex (4,7,8),true,(33463/250000)⟩,
   ⟨areaIndex (3,7,8),true,(51713/500000)⟩, ⟨areaIndex (3,4,7),true,(2157/6250)⟩, ⟨areaIndex (2,3,4),false,(637873/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(619161/1000000)⟩, ⟨areaIndex (3,4,5),false,(69069/250000)⟩, ⟨areaIndex (1,2,5),true,(120669/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 3, 373, 28, 33, 41, 30],⟨areaIndex (2,3,7),true,(3187/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 4, 374, 29, 382, 14, 46],⟨areaIndex (2,7,9),true,(35403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[313, 6, 368, 1, 313],⟨areaIndex (2,3,7),false,(397881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[314, 7, 369, 2, 314],⟨areaIndex (3,5,7),false,(38127/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 31, 370, 371, 12, 14],⟨areaIndex (3,4,7),false,(1951/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 32, 371, 372, 374, 363, 17],⟨areaIndex (3,7,9),true,(8089/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 9, 53, 372, 406, 403, 45],⟨areaIndex (0,1,7),true,(62997/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[344, 357, 359, 366, 6, 374, 5],⟨areaIndex (2,7,8),true,(7149/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[4, 11, 14, 364, 16, 22, 375],⟨areaIndex (2,4,8),false,(356909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 12, 15, 365, 378, 22, 7],⟨areaIndex (2,8,9),true,(151011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[346, 29, 362, 366, 36, 12, 396],⟨areaIndex (0,7,8),true,(26409/250000)⟩⟩, .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [24, 20] ⟨areaIndex (2,4,9),true,(5091/25000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(5091/25000)⟩, ⟨areaIndex (0,7,8),true,(26409/250000)⟩, ⟨areaIndex (2,8,9),true,(151011/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(356909/1000000)⟩, ⟨areaIndex (2,7,8),true,(7149/62500)⟩, ⟨areaIndex (0,1,7),true,(62997/500000)⟩,
   ⟨areaIndex (3,7,9),true,(8089/50000)⟩, ⟨areaIndex (3,4,7),false,(1951/4000)⟩, ⟨areaIndex (3,5,7),false,(38127/62500)⟩,
   ⟨areaIndex (2,3,7),false,(397881/1000000)⟩, ⟨areaIndex (2,7,9),true,(35403/250000)⟩, ⟨areaIndex (2,3,7),true,(3187/15625)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[385, 18],⟨areaIndex (1,3,4),true,(175819/250000)⟩⟩, .regular ⟨.polynomial 28,[5, 19],⟨areaIndex (2,3,5),true,(36233/50000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 40, 38],⟨areaIndex (0,1,3),true,(10211/25000)⟩⟩, .regular ⟨.polynomial 30,[8, 4, 388],⟨areaIndex (0,1,8),true,(32463/100000)⟩⟩,
   .regular ⟨.polynomial 32,[405, 17, 372],⟨areaIndex (0,3,5),true,(47687/125000)⟩⟩, .regular ⟨.polynomial 34,[392, 390, 22],⟨areaIndex (1,4,8),true,(79963/250000)⟩⟩,
   .regular ⟨.polynomial 37,[384, 16, 38],⟨areaIndex (2,5,9),true,(98141/250000)⟩⟩, .regular ⟨.polynomial 2,[404, 51, 400, 6, 359],⟨areaIndex (1,2,3),true,(30333/250000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 378, 7, 389, 28],⟨areaIndex (1,3,9),true,(31121/200000)⟩⟩, .regular ⟨.polynomial 39,[8, 27, 45, 380, 16],⟨areaIndex (1,3,8),true,(35411/200000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 28, 21, 378, 18],⟨areaIndex (2,3,8),true,(30791/200000)⟩⟩, .regular ⟨.polynomial 41,[420, 9, 6, 34, 364],⟨areaIndex (0,2,5),true,(114553/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(114553/1000000)⟩, ⟨areaIndex (2,3,8),true,(30791/200000)⟩, ⟨areaIndex (1,3,8),true,(35411/200000)⟩,
   ⟨areaIndex (1,3,9),true,(31121/200000)⟩, ⟨areaIndex (1,2,3),true,(30333/250000)⟩, ⟨areaIndex (2,5,9),true,(98141/250000)⟩,
   ⟨areaIndex (1,4,8),true,(79963/250000)⟩, ⟨areaIndex (0,3,5),true,(47687/125000)⟩, ⟨areaIndex (0,1,8),true,(32463/100000)⟩,
   ⟨areaIndex (0,1,3),true,(10211/25000)⟩, ⟨areaIndex (2,3,5),true,(36233/50000)⟩, ⟨areaIndex (1,3,4),true,(175819/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[48, 51, 399, 28, 19],⟨areaIndex (1,5,7),true,(132233/1000000)⟩⟩, .regular ⟨.polynomial 42,[392, 29, 391, 32, 22],⟨areaIndex (4,5,7),true,(17793/100000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 412, 384, 19, 5, 49, 366],⟨areaIndex (0,3,7),true,(27357/200000)⟩⟩, .regular ⟨.polynomial 54,[377, 410, 17, 402, 15, 400, 18],⟨areaIndex (1,7,9),true,(29161/250000)⟩⟩,
   .regular ⟨.polynomial 11,[34, 39, 401, 14, 6, 394, 28],⟨areaIndex (1,3,7),true,(14809/100000)⟩⟩, .regular ⟨.polynomial 56,[14, 395, 12, 412, 426, 28, 370],⟨areaIndex (0,2,7),true,(1867/20000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 4, 13, 405, 427, 37, 371],⟨areaIndex (0,4,7),true,(3541/25000)⟩⟩, .regular ⟨.polynomial 45,[16, 382, 14, 13, 428, 390, 372],⟨areaIndex (0,4,8),true,(170329/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 382, 13, 391, 401, 383, 368],⟨areaIndex (2,4,8),true,(1087/8000)⟩⟩, .regular ⟨.polynomial 46,[19, 419, 16, 31, 9, 27, 379],⟨areaIndex (5,7,9),true,(31787/200000)⟩⟩,
   .regular ⟨.polynomial 15,[394, 24, 48, 386, 20, 384, 42],⟨areaIndex (5,8,9),true,(180467/1000000)⟩⟩, .regular ⟨.polynomial 18,[424, 3, 394],⟨areaIndex (0,3,4),true,(356329/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(356329/1000000)⟩, ⟨areaIndex (5,8,9),true,(180467/1000000)⟩, ⟨areaIndex (5,7,9),true,(31787/200000)⟩,
   ⟨areaIndex (2,4,8),true,(1087/8000)⟩, ⟨areaIndex (0,4,8),true,(170329/1000000)⟩, ⟨areaIndex (0,4,7),true,(3541/25000)⟩,
   ⟨areaIndex (0,2,7),true,(1867/20000)⟩, ⟨areaIndex (1,3,7),true,(14809/100000)⟩, ⟨areaIndex (1,7,9),true,(29161/250000)⟩,
   ⟨areaIndex (0,3,7),true,(27357/200000)⟩, ⟨areaIndex (4,5,7),true,(17793/100000)⟩, ⟨areaIndex (1,5,7),true,(132233/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 47,[377, 14, 392],⟨areaIndex (1,5,8),false,(720119/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 410, 40],⟨areaIndex (1,5,8),true,(219657/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 5, 397],⟨areaIndex (2,3,4),true,(38283/100000)⟩⟩, .regular ⟨.polynomial 49,[406, 405, 13],⟨areaIndex (2,4,5),true,(36393/100000)⟩⟩,
   .regular ⟨.polynomial 21,[406, 38, 6],⟨areaIndex (2,5,9),true,(393547/1000000)⟩⟩, .regular ⟨.polynomial 22,[397, 393, 6],⟨areaIndex (3,5,9),true,(366467/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22],⟨areaIndex (1,2,5),true,(30333/250000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (3,4,5),false,(13767/50000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(61717/100000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(63607/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[393, 18, 432, 39, 10, 33, 404],⟨areaIndex (3,4,7),true,(43201/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[394, 19, 433, 40, 436, 25, 399],⟨areaIndex (3,7,8),true,(5187/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(5187/50000)⟩, ⟨areaIndex (3,4,7),true,(43201/125000)⟩, ⟨areaIndex (2,3,4),false,(63607/100000)⟩,
   ⟨areaIndex (2,4,5),false,(61717/100000)⟩, ⟨areaIndex (3,4,5),false,(13767/50000)⟩, ⟨areaIndex (1,2,5),true,(30333/250000)⟩,
   ⟨areaIndex (3,5,9),true,(366467/1000000)⟩, ⟨areaIndex (2,5,9),true,(393547/1000000)⟩, ⟨areaIndex (2,4,5),true,(36393/100000)⟩,
   ⟨areaIndex (2,3,4),true,(38283/100000)⟩, ⟨areaIndex (1,5,8),true,(219657/500000)⟩, ⟨areaIndex (1,5,8),false,(720119/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[395, 20, 434, 41, 16, 30, 398],⟨areaIndex (4,7,8),true,(134381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[396, 21, 435, 42, 50, 11, 14],⟨areaIndex (5,7,8),true,(215951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[395, 48, 436, 20, 33, 36, 8],⟨areaIndex (3,5,7),true,(417533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[393, 4, 426, 22, 448, 34, 439],⟨areaIndex (0,5,7),true,(122999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[394, 411, 34, 30, 449, 35, 440],⟨areaIndex (0,5,8),true,(196177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[394, 409, 15, 31, 10, 364],⟨areaIndex (2,5,8),false,(324117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 4, 427, 29, 34, 40, 31],⟨areaIndex (2,3,7),true,(205239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 5, 428, 30, 436, 14, 45],⟨areaIndex (2,7,9),true,(71233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[367, 5, 422, 1, 367],⟨areaIndex (2,3,7),false,(396467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[368, 6, 423, 2, 368],⟨areaIndex (3,5,7),false,(608761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 32, 424, 425, 12, 14],⟨areaIndex (3,4,7),false,(97173/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 33, 425, 426, 428, 417, 17],⟨areaIndex (3,7,9),true,(40559/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(40559/250000)⟩, ⟨areaIndex (3,4,7),false,(97173/200000)⟩, ⟨areaIndex (3,5,7),false,(608761/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(396467/1000000)⟩, ⟨areaIndex (2,7,9),true,(71233/500000)⟩, ⟨areaIndex (2,3,7),true,(205239/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(324117/500000)⟩, ⟨areaIndex (0,5,8),true,(196177/1000000)⟩, ⟨areaIndex (0,5,7),true,(122999/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(417533/1000000)⟩, ⟨areaIndex (5,7,8),true,(215951/1000000)⟩, ⟨areaIndex (4,7,8),true,(134381/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 10, 52, 426, 460, 457, 44],⟨areaIndex (0,1,7),true,(126231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[398, 411, 413, 420, 6, 428, 5],⟨areaIndex (2,7,8),true,(114669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[4, 12, 14, 418, 16, 22, 429],⟨areaIndex (2,4,8),false,(354279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 13, 15, 419, 432, 22, 7],⟨areaIndex (2,8,9),true,(151773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[400, 29, 416, 420, 37, 12, 450],⟨areaIndex (0,7,8),true,(105907/1000000)⟩⟩, .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [24, 20] ⟨areaIndex (2,4,9),true,(25667/125000)⟩,
   .regular ⟨.polynomial 26,[439, 18],⟨areaIndex (1,3,4),true,(70359/100000)⟩⟩, .regular ⟨.polynomial 28,[5, 19],⟨areaIndex (2,3,5),true,(725259/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 41, 39],⟨areaIndex (0,1,3),true,(205553/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 4, 442],⟨areaIndex (0,1,8),true,(162569/500000)⟩⟩,
   .regular ⟨.polynomial 32,[459, 17, 426],⟨areaIndex (0,3,5),true,(382177/1000000)⟩⟩, .regular ⟨.polynomial 34,[446, 444, 22],⟨areaIndex (1,4,8),true,(320381/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(320381/1000000)⟩, ⟨areaIndex (0,3,5),true,(382177/1000000)⟩, ⟨areaIndex (0,1,8),true,(162569/500000)⟩,
   ⟨areaIndex (0,1,3),true,(205553/500000)⟩, ⟨areaIndex (2,3,5),true,(725259/1000000)⟩, ⟨areaIndex (1,3,4),true,(70359/100000)⟩,
   ⟨areaIndex (2,4,9),true,(25667/125000)⟩, ⟨areaIndex (0,7,8),true,(105907/1000000)⟩, ⟨areaIndex (2,8,9),true,(151773/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(354279/1000000)⟩, ⟨areaIndex (2,7,8),true,(114669/1000000)⟩, ⟨areaIndex (0,1,7),true,(126231/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 37,[438, 16, 38],⟨areaIndex (2,5,9),true,(394401/1000000)⟩⟩, .regular ⟨.polynomial 2,[458, 52, 454, 6, 413],⟨areaIndex (1,2,3),true,(121707/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 432, 7, 443, 28],⟨areaIndex (1,3,9),true,(4883/31250)⟩⟩, .regular ⟨.polynomial 39,[8, 27, 46, 434, 16],⟨areaIndex (1,3,8),true,(178573/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 28, 21, 432, 18],⟨areaIndex (2,3,8),true,(77473/500000)⟩⟩, .regular ⟨.polynomial 41,[474, 9, 6, 34, 418],⟨areaIndex (0,2,5),true,(28737/250000)⟩⟩,
   .regular ⟨.polynomial 55,[49, 52, 453, 27, 19],⟨areaIndex (1,5,7),true,(16769/125000)⟩⟩, .regular ⟨.polynomial 42,[446, 28, 445, 32, 22],⟨areaIndex (4,5,7),true,(179011/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 466, 438, 19, 5, 49, 420],⟨areaIndex (0,3,7),true,(13729/100000)⟩⟩, .regular ⟨.polynomial 54,[431, 464, 17, 456, 15, 454, 18],⟨areaIndex (1,7,9),true,(23631/200000)⟩⟩,
   .regular ⟨.polynomial 11,[34, 39, 455, 14, 6, 448, 28],⟨areaIndex (1,3,7),true,(149087/1000000)⟩⟩, .regular ⟨.polynomial 56,[14, 449, 12, 466, 480, 28, 424],⟨areaIndex (0,2,7),true,(11723/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(11723/125000)⟩, ⟨areaIndex (1,3,7),true,(149087/1000000)⟩, ⟨areaIndex (1,7,9),true,(23631/200000)⟩,
   ⟨areaIndex (0,3,7),true,(13729/100000)⟩, ⟨areaIndex (4,5,7),true,(179011/1000000)⟩, ⟨areaIndex (1,5,7),true,(16769/125000)⟩,
   ⟨areaIndex (0,2,5),true,(28737/250000)⟩, ⟨areaIndex (2,3,8),true,(77473/500000)⟩, ⟨areaIndex (1,3,8),true,(178573/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(4883/31250)⟩, ⟨areaIndex (1,2,3),true,(121707/1000000)⟩, ⟨areaIndex (2,5,9),true,(394401/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 44,[15, 4, 13, 459, 481, 37, 425],⟨areaIndex (0,4,7),true,(71339/500000)⟩⟩, .regular ⟨.polynomial 45,[16, 436, 14, 13, 482, 444, 426],⟨areaIndex (0,4,8),true,(42751/250000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 436, 13, 445, 455, 437, 422],⟨areaIndex (2,4,8),true,(34037/250000)⟩⟩, .regular ⟨.polynomial 46,[19, 473, 16, 31, 9, 27, 433],⟨areaIndex (5,7,9),true,(159611/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[448, 24, 48, 440, 20, 438, 42],⟨areaIndex (5,8,9),true,(181441/1000000)⟩⟩, .regular ⟨.polynomial 18,[478, 3, 448],⟨areaIndex (0,3,4),true,(89251/250000)⟩⟩,
   .regular ⟨.polynomial 47,[431, 14, 446],⟨areaIndex (1,5,8),false,(718601/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 464, 41],⟨areaIndex (1,5,8),true,(443103/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 5, 451],⟨areaIndex (2,3,4),true,(192047/500000)⟩⟩, .regular ⟨.polynomial 49,[460, 459, 13],⟨areaIndex (2,4,5),true,(365011/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[460, 38, 6],⟨areaIndex (2,5,9),true,(395077/1000000)⟩⟩, .regular ⟨.polynomial 22,[451, 447, 6],⟨areaIndex (3,5,9),true,(367441/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(367441/1000000)⟩, ⟨areaIndex (2,5,9),true,(395077/1000000)⟩, ⟨areaIndex (2,4,5),true,(365011/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(192047/500000)⟩, ⟨areaIndex (1,5,8),true,(443103/1000000)⟩, ⟨areaIndex (1,5,8),false,(718601/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(89251/250000)⟩, ⟨areaIndex (5,8,9),true,(181441/1000000)⟩, ⟨areaIndex (5,7,9),true,(159611/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(34037/250000)⟩, ⟨areaIndex (0,4,8),true,(42751/250000)⟩, ⟨areaIndex (0,4,7),true,(71339/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 23,[22],⟨areaIndex (1,2,5),true,(121707/1000000)⟩⟩, .regular ⟨.polynomial 24,[29],⟨areaIndex (3,4,5),false,(274741/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(307953/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(634989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[447, 18, 486, 39, 10, 33, 458],⟨areaIndex (3,4,7),true,(172959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[448, 19, 487, 40, 490, 25, 453],⟨areaIndex (3,7,8),true,(51967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[449, 20, 488, 41, 16, 30, 452],⟨areaIndex (4,7,8),true,(67359/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[450, 21, 489, 42, 50, 11, 14],⟨areaIndex (5,7,8),true,(217269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[449, 48, 490, 20, 33, 36, 8],⟨areaIndex (3,5,7),true,(83683/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[447, 4, 480, 22, 502, 34, 493],⟨areaIndex (0,5,7),true,(12307/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[448, 465, 34, 30, 503, 35, 494],⟨areaIndex (0,5,8),true,(12287/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[448, 463, 15, 31, 10, 418],⟨areaIndex (2,5,8),false,(80851/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(80851/125000)⟩, ⟨areaIndex (0,5,8),true,(12287/62500)⟩, ⟨areaIndex (0,5,7),true,(12307/100000)⟩,
   ⟨areaIndex (3,5,7),true,(83683/200000)⟩, ⟨areaIndex (5,7,8),true,(217269/1000000)⟩, ⟨areaIndex (4,7,8),true,(67359/500000)⟩,
   ⟨areaIndex (3,7,8),true,(51967/500000)⟩, ⟨areaIndex (3,4,7),true,(172959/500000)⟩, ⟨areaIndex (2,3,4),false,(634989/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(307953/500000)⟩, ⟨areaIndex (3,4,5),false,(274741/1000000)⟩, ⟨areaIndex (1,2,5),true,(121707/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 4, 481, 29, 34, 40, 31],⟨areaIndex (2,3,7),true,(103011/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 5, 482, 30, 490, 14, 45],⟨areaIndex (2,7,9),true,(71533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[421, 5, 476, 1, 421],⟨areaIndex (2,3,7),false,(79117/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[422, 6, 477, 2, 422],⟨areaIndex (3,5,7),false,(303989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 32, 478, 479, 12, 14],⟨areaIndex (3,4,7),false,(60589/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 33, 479, 480, 482, 471, 17],⟨areaIndex (3,7,9),true,(6501/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 10, 52, 480, 514, 511, 44],⟨areaIndex (0,1,7),true,(126377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[452, 465, 467, 474, 6, 482, 5],⟨areaIndex (2,7,8),true,(57427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[4, 12, 14, 472, 16, 22, 483],⟨areaIndex (2,4,8),false,(176341/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 13, 15, 473, 486, 22, 7],⟨areaIndex (2,8,9),true,(76149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[454, 29, 470, 474, 37, 12, 504],⟨areaIndex (0,7,8),true,(106077/1000000)⟩⟩, .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [24, 20] ⟨areaIndex (2,4,9),true,(206521/1000000)⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(206521/1000000)⟩, ⟨areaIndex (0,7,8),true,(106077/1000000)⟩, ⟨areaIndex (2,8,9),true,(76149/500000)⟩,
   ⟨areaIndex (2,4,8),false,(176341/500000)⟩, ⟨areaIndex (2,7,8),true,(57427/500000)⟩, ⟨areaIndex (0,1,7),true,(126377/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6501/40000)⟩, ⟨areaIndex (3,4,7),false,(60589/125000)⟩, ⟨areaIndex (3,5,7),false,(303989/500000)⟩,
   ⟨areaIndex (2,3,7),false,(79117/200000)⟩, ⟨areaIndex (2,7,9),true,(71533/500000)⟩, ⟨areaIndex (2,3,7),true,(103011/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 26,[493, 18],⟨areaIndex (1,3,4),true,(87973/125000)⟩⟩, .regular ⟨.polynomial 28,[5, 19],⟨areaIndex (2,3,5),true,(362819/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 41, 39],⟨areaIndex (0,1,3),true,(206377/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 4, 496],⟨areaIndex (0,1,8),true,(162727/500000)⟩⟩,
   .regular ⟨.polynomial 32,[513, 17, 480],⟨areaIndex (0,3,5),true,(5978/15625)⟩⟩, .regular ⟨.polynomial 34,[500, 498, 22],⟨areaIndex (1,4,8),true,(160359/500000)⟩⟩,
   .regular ⟨.polynomial 37,[492, 16, 38],⟨areaIndex (2,5,9),true,(395677/1000000)⟩⟩, .regular ⟨.polynomial 2,[512, 52, 508, 6, 467],⟨areaIndex (1,2,3),true,(12193/100000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 486, 7, 497, 28],⟨areaIndex (1,3,9),true,(19581/125000)⟩⟩, .regular ⟨.polynomial 39,[8, 27, 46, 488, 16],⟨areaIndex (1,3,8),true,(179513/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 28, 21, 486, 18],⟨areaIndex (2,3,8),true,(77781/500000)⟩⟩, .regular ⟨.polynomial 41,[528, 9, 6, 34, 472],⟨areaIndex (0,2,5),true,(5759/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(5759/50000)⟩, ⟨areaIndex (2,3,8),true,(77781/500000)⟩, ⟨areaIndex (1,3,8),true,(179513/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(19581/125000)⟩, ⟨areaIndex (1,2,3),true,(12193/100000)⟩, ⟨areaIndex (2,5,9),true,(395677/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(160359/500000)⟩, ⟨areaIndex (0,3,5),true,(5978/15625)⟩, ⟨areaIndex (0,1,8),true,(162727/500000)⟩,
   ⟨areaIndex (0,1,3),true,(206377/500000)⟩, ⟨areaIndex (2,3,5),true,(362819/500000)⟩, ⟨areaIndex (1,3,4),true,(87973/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 55,[49, 52, 507, 27, 19],⟨areaIndex (1,5,7),true,(135339/1000000)⟩⟩, .regular ⟨.polynomial 42,[500, 28, 499, 32, 22],⟨areaIndex (4,5,7),true,(17969/100000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 520, 492, 19, 5, 49, 474],⟨areaIndex (0,3,7),true,(137599/1000000)⟩⟩, .regular ⟨.polynomial 54,[485, 518, 17, 510, 15, 508, 18],⟨areaIndex (1,7,9),true,(119141/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[34, 39, 509, 14, 6, 502, 28],⟨areaIndex (1,3,7),true,(74851/500000)⟩⟩, .regular ⟨.polynomial 56,[14, 503, 12, 520, 534, 28, 478],⟨areaIndex (0,2,7),true,(94051/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 4, 13, 513, 535, 37, 479],⟨areaIndex (0,4,7),true,(143327/1000000)⟩⟩, .regular ⟨.polynomial 45,[16, 490, 14, 13, 536, 498, 480],⟨areaIndex (0,4,8),true,(171423/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 490, 13, 499, 509, 491, 476],⟨areaIndex (2,4,8),true,(68167/500000)⟩⟩, .regular ⟨.polynomial 46,[19, 527, 16, 31, 9, 27, 487],⟨areaIndex (5,7,9),true,(160059/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[502, 24, 48, 494, 20, 492, 42],⟨areaIndex (5,8,9),true,(182041/1000000)⟩⟩, .regular ⟨.polynomial 47,[484, 13, 499],⟨areaIndex (1,5,8),false,(717661/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(717661/1000000)⟩, ⟨areaIndex (5,8,9),true,(182041/1000000)⟩, ⟨areaIndex (5,7,9),true,(160059/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68167/500000)⟩, ⟨areaIndex (0,4,8),true,(171423/1000000)⟩, ⟨areaIndex (0,4,7),true,(143327/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(94051/1000000)⟩, ⟨areaIndex (1,3,7),true,(74851/500000)⟩, ⟨areaIndex (1,7,9),true,(119141/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(137599/1000000)⟩, ⟨areaIndex (4,5,7),true,(17969/100000)⟩, ⟨areaIndex (1,5,7),true,(135339/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 51,[11, 517, 40],⟨areaIndex (1,5,8),true,(55701/125000)⟩⟩, .regular ⟨.polynomial 20,[14, 4, 504],⟨areaIndex (2,3,4),true,(6014/15625)⟩⟩,
   .regular ⟨.polynomial 49,[513, 512, 12],⟨areaIndex (2,4,5),true,(36569/100000)⟩⟩, .regular ⟨.polynomial 21,[513, 37, 5],⟨areaIndex (2,5,9),true,(3169/8000)⟩⟩,
   .regular ⟨.polynomial 22,[504, 500, 5],⟨areaIndex (3,5,9),true,(368041/1000000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(12193/100000)⟩⟩,
   .regular ⟨.polynomial 24,[28],⟨areaIndex (3,4,5),false,(137181/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(9611/15625)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(63431/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[500, 17, 539, 38, 542, 23, 505],⟨areaIndex (3,7,8),true,(52027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[501, 18, 540, 39, 14, 28, 504],⟨areaIndex (4,7,8),true,(16867/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[502, 19, 541, 40, 48, 10, 12],⟨areaIndex (5,7,8),true,(109051/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(109051/500000)⟩, ⟨areaIndex (4,7,8),true,(16867/125000)⟩, ⟨areaIndex (3,7,8),true,(52027/500000)⟩,
   ⟨areaIndex (2,3,4),false,(63431/100000)⟩, ⟨areaIndex (2,4,5),false,(9611/15625)⟩, ⟨areaIndex (3,4,5),false,(137181/500000)⟩,
   ⟨areaIndex (1,2,5),true,(12193/100000)⟩, ⟨areaIndex (3,5,9),true,(368041/1000000)⟩, ⟨areaIndex (2,5,9),true,(3169/8000)⟩,
   ⟨areaIndex (2,4,5),true,(36569/100000)⟩, ⟨areaIndex (2,3,4),true,(6014/15625)⟩, ⟨areaIndex (1,5,8),true,(55701/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[501, 46, 542, 18, 31, 34, 7],⟨areaIndex (3,5,7),true,(5237/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[499, 516, 31, 27, 554, 32, 545],⟨areaIndex (0,5,8),true,(3937/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[499, 514, 13, 28, 8, 469],⟨areaIndex (2,5,8),false,(322963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 3, 532, 26, 31, 37, 28],⟨areaIndex (2,3,7),true,(41301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[16, 4, 533, 27, 541, 12, 42],⟨areaIndex (2,7,9),true,(143463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[472, 4, 527, 1, 472],⟨areaIndex (3,5,7),false,(121499/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 28, 528, 529, 9, 11],⟨areaIndex (3,4,7),false,(96797/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 7, 47, 529, 563, 560, 39],⟨areaIndex (0,1,7),true,(31617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[501, 514, 516, 523, 4, 531, 3],⟨areaIndex (2,7,8),true,(28743/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[3, 9, 11, 521, 12, 18, 532],⟨areaIndex (2,4,8),false,(70337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 10, 12, 522, 535, 18, 5],⟨areaIndex (2,8,9),true,(30529/200000)⟩⟩, .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [19, 15] ⟨areaIndex (2,4,9),true,(41463/200000)⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(41463/200000)⟩, ⟨areaIndex (2,8,9),true,(30529/200000)⟩, ⟨areaIndex (2,4,8),false,(70337/200000)⟩,
   ⟨areaIndex (2,7,8),true,(28743/250000)⟩, ⟨areaIndex (0,1,7),true,(31617/250000)⟩, ⟨areaIndex (3,4,7),false,(96797/200000)⟩,
   ⟨areaIndex (3,5,7),false,(121499/200000)⟩, ⟨areaIndex (2,7,9),true,(143463/1000000)⟩, ⟨areaIndex (2,3,7),true,(41301/200000)⟩,
   ⟨areaIndex (2,5,8),false,(322963/500000)⟩, ⟨areaIndex (0,5,8),true,(3937/20000)⟩, ⟨areaIndex (3,5,7),true,(5237/12500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 26,[541, 14],⟨areaIndex (1,3,4),true,(21997/31250)⟩⟩, .regular ⟨.polynomial 28,[4, 15],⟨areaIndex (2,3,5),true,(181469/250000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 35, 33],⟨areaIndex (0,1,3),true,(413769/1000000)⟩⟩, .regular ⟨.polynomial 57,[33, 36, 11],⟨areaIndex (0,2,3),true,(87631/200000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 558, 11],⟨areaIndex (0,2,9),true,(165257/500000)⟩⟩, .regular ⟨.polynomial 32,[562, 15, 529],⟨areaIndex (0,3,5),true,(7657/20000)⟩⟩,
   .regular ⟨.polynomial 34,[549, 547, 19],⟨areaIndex (1,4,8),true,(40117/125000)⟩⟩, .regular ⟨.polynomial 37,[541, 14, 33],⟨areaIndex (2,5,9),true,(198261/500000)⟩⟩,
   .regular ⟨.polynomial 2,[561, 47, 557, 7, 516],⟨areaIndex (1,2,3),true,(24413/200000)⟩⟩, .regular ⟨.polynomial 5,[0, 535, 8, 546, 24],⟨areaIndex (1,3,9),true,(156893/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 24, 41, 537, 15],⟨areaIndex (1,3,8),true,(180101/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 25, 19, 535, 17],⟨areaIndex (2,3,8),true,(19493/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(19493/125000)⟩, ⟨areaIndex (1,3,8),true,(180101/1000000)⟩, ⟨areaIndex (1,3,9),true,(156893/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(24413/200000)⟩, ⟨areaIndex (2,5,9),true,(198261/500000)⟩, ⟨areaIndex (1,4,8),true,(40117/125000)⟩,
   ⟨areaIndex (0,3,5),true,(7657/20000)⟩, ⟨areaIndex (0,2,9),true,(165257/500000)⟩, ⟨areaIndex (0,2,3),true,(87631/200000)⟩,
   ⟨areaIndex (0,1,3),true,(413769/1000000)⟩, ⟨areaIndex (2,3,5),true,(181469/250000)⟩, ⟨areaIndex (1,3,4),true,(21997/31250)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 55,[43, 46, 555, 23, 17],⟨areaIndex (1,5,7),true,(27217/200000)⟩⟩, .regular ⟨.polynomial 8,[12, 567, 539, 17, 3, 42, 521],⟨areaIndex (0,3,7),true,(137793/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[532, 565, 15, 557, 14, 555, 16],⟨areaIndex (1,7,9),true,(119781/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 33, 556, 13, 4, 549, 24],⟨areaIndex (1,3,7),true,(37521/250000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 550, 10, 567, 581, 24, 525],⟨areaIndex (0,2,7),true,(11777/125000)⟩⟩, .regular ⟨.polynomial 45,[14, 536, 11, 10, 582, 544, 526],⟨areaIndex (0,4,8),true,(85843/500000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 536, 555, 0, 13, 545, 20],⟨areaIndex (0,3,9),true,(62167/250000)⟩⟩, .regular ⟨.polynomial 13,[17, 537, 11, 546, 556, 538, 523],⟨areaIndex (2,4,8),true,(17057/125000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 538, 19, 21, 573, 540, 35],⟨areaIndex (1,8,9),true,(45639/200000)⟩⟩, .regular ⟨.polynomial 15,[549, 22, 42, 541, 19, 539, 36],⟨areaIndex (5,8,9),true,(182421/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[579, 4, 549],⟨areaIndex (0,3,4),true,(178843/500000)⟩⟩, .regular ⟨.polynomial 47,[532, 12, 547],⟨areaIndex (1,5,8),false,(717073/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(717073/1000000)⟩, ⟨areaIndex (0,3,4),true,(178843/500000)⟩, ⟨areaIndex (5,8,9),true,(182421/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(45639/200000)⟩, ⟨areaIndex (2,4,8),true,(17057/125000)⟩, ⟨areaIndex (0,3,9),true,(62167/250000)⟩,
   ⟨areaIndex (0,4,8),true,(85843/500000)⟩, ⟨areaIndex (0,2,7),true,(11777/125000)⟩, ⟨areaIndex (1,3,7),true,(37521/250000)⟩,
   ⟨areaIndex (1,7,9),true,(119781/1000000)⟩, ⟨areaIndex (0,3,7),true,(137793/1000000)⟩, ⟨areaIndex (1,5,7),true,(27217/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 51,[11, 565, 36],⟨areaIndex (1,5,8),true,(447187/1000000)⟩⟩, .regular ⟨.polynomial 22,[549, 545, 3],⟨areaIndex (3,5,9),true,(368421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[541, 11, 580, 30, 3, 25, 552],⟨areaIndex (3,4,7),true,(69249/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[542, 12, 581, 31, 37, 2, 5],⟨areaIndex (5,7,8),true,(54657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[541, 35, 582, 11, 22, 26, 2],⟨areaIndex (3,5,7),true,(52413/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[539, 2, 572, 13, 594, 23, 585],⟨areaIndex (0,5,7),true,(6157/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 2, 571, 17, 21, 28, 18],⟨areaIndex (2,3,7),true,(41361/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(41361/200000)⟩, ⟨areaIndex (0,5,7),true,(6157/50000)⟩, ⟨areaIndex (3,5,7),true,(52413/125000)⟩,
   ⟨areaIndex (5,7,8),true,(54657/250000)⟩, ⟨areaIndex (3,4,7),true,(69249/200000)⟩, ⟨areaIndex (3,5,9),true,(368421/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(447187/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(7657/20000)⟩, ⟨areaIndex (0,3,7),true,(137793/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(62167/250000)⟩, ⟨areaIndex (0,5,7),true,(6157/50000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(21997/31250)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(40117/125000)⟩, ⟨areaIndex (1,5,8),true,(447187/1000000)⟩, ⟨areaIndex (1,8,9),true,(45639/200000)⟩,
   ⟨areaIndex (2,3,7),true,(41361/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(17057/125000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(52413/125000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(368421/1000000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmmStage0
