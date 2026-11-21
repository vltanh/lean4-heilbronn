module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpppmStage0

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(828340151/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩,
   ⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(153000701191/157000000000)⟩, ⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(44027264799/50000000000)⟩,
   ⟨areaIndex (0,1,9),false,(5713238963653/7850000000000)⟩, ⟨areaIndex (0,1,4),false,(3946586753/5000000000)⟩, ⟨areaIndex (0,1,3),false,(40757628829/50000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (153000701191/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (3946586753/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 0 3 1 4 5 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 7 2 3 5 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 4 2 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 1 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 7 1 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 1 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 8 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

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

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,2,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,3,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 7 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 7 2 3 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 0 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 5 0 2 4 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 3 5 1 2 4 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 9 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,1,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,3,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,4,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,3,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 7 1 3 5 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,1,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 7 0 1 3 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,3,5) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,4,9) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,5,9) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨3,4,7,8,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,1,4,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,3,5,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,5,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,4,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def terms69 : SignedPoly := [((1),[(2,3,4),(3,4,7)]), ((-1023/1000),[(2,3,4)]), ((1023/1000),[(2,3,7)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 2) (c := 1) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation70 : Relation := .fan (1,4,5) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 7 2 4 5 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 7 3 4 5 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 8 1 4 5 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (1,3,4,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (2,3,5,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (2,3,5) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 20, 53, 33, 9],⟨areaIndex (2,3,8),true,(51403/500000)⟩⟩, .regular ⟨.polynomial 1,[47, 20, 40, 33, 5],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 23, 41, 32, 6],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[34, 22, 31, 28, 7],⟨areaIndex (4,5,9),true,(107507/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 58, 1, 60, 41, 59, 18],⟨areaIndex (4,5,7),true,(47871/500000)⟩⟩, .regular ⟨.polynomial 5,[38, 52, 24, 64, 37, 54, 7],⟨areaIndex (0,3,7),true,(21781/200000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 43, 27, 51, 36, 46, 13],⟨areaIndex (2,3,7),true,(132033/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 37, 31, 51, 44, 40, 10],⟨areaIndex (1,3,7),true,(132033/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 3, 41, 45, 52, 32, 16],⟨areaIndex (2,4,7),true,(100379/1000000)⟩⟩, .regular ⟨.polynomial 9,[48, 24, 45, 32, 7, 25, 9],⟨areaIndex (1,4,8),true,(29941/250000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 25, 38, 33, 42, 26, 10],⟨areaIndex (2,4,8),true,(59841/500000)⟩⟩, .regular ⟨.polynomial 11,[50, 58, 66, 45, 73, 29, 25],⟨areaIndex (5,7,9),true,(60809/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(60809/500000)⟩, ⟨areaIndex (2,4,8),true,(59841/500000)⟩, ⟨areaIndex (1,4,8),true,(29941/250000)⟩,
   ⟨areaIndex (2,4,7),true,(100379/1000000)⟩, ⟨areaIndex (1,3,7),true,(132033/1000000)⟩, ⟨areaIndex (2,3,7),true,(132033/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(21781/200000)⟩, ⟨areaIndex (4,5,7),true,(47871/500000)⟩, ⟨areaIndex (4,5,9),true,(107507/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(93731/1000000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (2,3,8),true,(51403/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 38, 43, 29, 45, 27, 17],⟨areaIndex (5,8,9),true,(114007/1000000)⟩⟩, .regular ⟨.polynomial 13,[72, 7, 6],⟨areaIndex (0,2,3),true,(166969/500000)⟩⟩,
   .regular ⟨.polynomial 14,[73, 65, 5],⟨areaIndex (0,2,4),true,(286379/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 4, 38],⟨areaIndex (2,3,4),true,(9859/31250)⟩⟩,
   .regular ⟨.polynomial 16,[7, 46, 11],⟨areaIndex (2,4,5),true,(289121/1000000)⟩⟩, .regular ⟨.polynomial 17,[47, 44, 5],⟨areaIndex (2,5,9),true,(153809/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 35, 5],⟨areaIndex (3,5,9),true,(300007/1000000)⟩⟩, .regular ⟨.polynomial 19,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(21391/31250)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(710879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[37, 15, 17, 84, 80, 64, 55],⟨areaIndex (2,7,9),true,(123127/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(123127/1000000)⟩, ⟨areaIndex (2,3,4),false,(710879/1000000)⟩, ⟨areaIndex (2,4,5),false,(21391/31250)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(300007/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(153809/500000)⟩, ⟨areaIndex (2,4,5),true,(289121/1000000)⟩, ⟨areaIndex (2,3,4),true,(9859/31250)⟩,
   ⟨areaIndex (0,2,4),true,(286379/1000000)⟩, ⟨areaIndex (0,2,3),true,(166969/500000)⟩, ⟨areaIndex (5,8,9),true,(114007/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[37, 61, 75, 85, 82, 66, 13],⟨areaIndex (2,7,8),true,(59029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[35, 1, 72, 84, 81, 9, 47],⟨areaIndex (3,4,7),true,(283889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[36, 2, 73, 85, 81, 59, 7],⟨areaIndex (3,5,7),true,(337427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[37, 3, 74, 86, 80, 26, 44],⟨areaIndex (3,7,8),true,(47157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[38, 4, 75, 87, 80, 11, 24],⟨areaIndex (4,5,7),true,(4849/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[39, 5, 76, 88, 79, 18, 44],⟨areaIndex (4,7,8),true,(3863/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[40, 6, 77, 89, 78, 59, 17],⟨areaIndex (5,7,8),true,(6037/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[40, 51, 79, 84, 93, 39],⟨areaIndex (1,5,8),false,(385553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[41, 52, 80, 85, 18, 65],⟨areaIndex (2,3,8),true,(108611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[42, 53, 81, 86, 90, 65, 15],⟨areaIndex (2,8,9),true,(4229/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[41, 5, 31, 71, 80, 18, 67],⟨areaIndex (2,3,7),true,(180027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[3, 4, 70, 32, 76, 17, 1],⟨areaIndex (2,7,9),true,(124029/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(124029/1000000)⟩, ⟨areaIndex (2,3,7),true,(180027/1000000)⟩, ⟨areaIndex (2,8,9),true,(4229/31250)⟩,
   ⟨areaIndex (2,3,8),true,(108611/1000000)⟩, ⟨areaIndex (1,5,8),false,(385553/500000)⟩, ⟨areaIndex (5,7,8),true,(6037/50000)⟩,
   ⟨areaIndex (4,7,8),true,(3863/40000)⟩, ⟨areaIndex (4,5,7),true,(4849/40000)⟩, ⟨areaIndex (3,7,8),true,(47157/500000)⟩,
   ⟨areaIndex (3,5,7),true,(337427/1000000)⟩, ⟨areaIndex (3,4,7),true,(283889/1000000)⟩, ⟨areaIndex (2,7,8),true,(59029/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[13, 59, 25, 3, 79, 28, 73],⟨areaIndex (1,7,8),true,(99571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[17, 10, 67, 2, 83, 45],⟨areaIndex (1,3,7),false,(242839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[18, 11, 68, 3, 82, 77],⟨areaIndex (1,5,7),true,(52879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[19, 12, 69, 4, 19],⟨areaIndex (3,5,7),false,(633973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[18, 11, 70, 31, 104, 103, 102],⟨areaIndex (0,1,7),true,(11827/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 71, 32, 18, 20],⟨areaIndex (3,4,7),false,(138731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 13, 72, 33, 74, 64, 23],⟨areaIndex (3,7,9),true,(74313/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 13, 15, 66, 98, 95, 92],⟨areaIndex (0,5,8),true,(12537/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[45, 59, 61, 67, 17, 15, 32],⟨areaIndex (5,7,8),true,(150249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 17, 65, 84, 37],⟨areaIndex (1,3,8),true,(30653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 1, 18, 66, 79, 11],⟨areaIndex (2,3,8),true,(32413/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[47, 34, 64, 67, 41, 96, 94],⟨areaIndex (0,7,8),true,(95189/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(95189/1000000)⟩, ⟨areaIndex (2,3,8),true,(32413/250000)⟩, ⟨areaIndex (1,3,8),true,(30653/250000)⟩,
   ⟨areaIndex (5,7,8),true,(150249/1000000)⟩, ⟨areaIndex (0,5,8),true,(12537/100000)⟩, ⟨areaIndex (3,7,9),true,(74313/500000)⟩,
   ⟨areaIndex (3,4,7),false,(138731/250000)⟩, ⟨areaIndex (0,1,7),true,(11827/100000)⟩, ⟨areaIndex (3,5,7),false,(633973/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(52879/500000)⟩, ⟨areaIndex (1,3,7),false,(242839/500000)⟩, ⟨areaIndex (1,7,8),true,(99571/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 21,[11, 20],⟨areaIndex (1,3,5),true,(140147/200000)⟩⟩, .regular ⟨.polynomial 22,[24, 21],⟨areaIndex (2,3,5),true,(359611/500000)⟩⟩,
   .regular ⟨.polynomial 23,[109, 2, 25],⟨areaIndex (0,2,8),true,(306247/1000000)⟩⟩, .regular ⟨.polynomial 24,[110, 98, 15],⟨areaIndex (0,2,9),true,(310029/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[105, 8, 72],⟨areaIndex (0,3,5),true,(31137/100000)⟩⟩, .regular ⟨.polynomial 26,[7, 43, 76],⟨areaIndex (1,3,4),true,(20961/62500)⟩⟩,
   .regular ⟨.polynomial 27,[15, 88, 42],⟨areaIndex (1,5,9),true,(40047/125000)⟩⟩, .regular ⟨.polynomial 28,[8, 44, 78],⟨areaIndex (2,3,4),true,(171167/500000)⟩⟩,
   .regular ⟨.polynomial 29,[47, 86, 27],⟨areaIndex (2,4,5),true,(78651/250000)⟩⟩, .regular ⟨.polynomial 30,[87, 32, 12],⟨areaIndex (2,5,8),true,(361307/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[88, 22, 46],⟨areaIndex (2,5,9),true,(338647/1000000)⟩⟩, .regular ⟨.polynomial 32,[79, 31, 14],⟨areaIndex (3,5,7),true,(337563/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(337563/1000000)⟩, ⟨areaIndex (2,5,9),true,(338647/1000000)⟩, ⟨areaIndex (2,5,8),true,(361307/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(78651/250000)⟩, ⟨areaIndex (2,3,4),true,(171167/500000)⟩, ⟨areaIndex (1,5,9),true,(40047/125000)⟩,
   ⟨areaIndex (1,3,4),true,(20961/62500)⟩, ⟨areaIndex (0,3,5),true,(31137/100000)⟩, ⟨areaIndex (0,2,9),true,(310029/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(306247/1000000)⟩, ⟨areaIndex (2,3,5),true,(359611/500000)⟩, ⟨areaIndex (1,3,5),true,(140147/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[106, 41, 11, 92, 40],⟨areaIndex (1,3,9),true,(102611/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 33, 26, 81, 21],⟨areaIndex (2,3,8),true,(26681/200000)⟩⟩,
   .regular ⟨.polynomial 34,[124, 12, 9, 106, 70],⟨areaIndex (0,2,5),true,(24199/250000)⟩⟩, .regular ⟨.polynomial 35,[0, 83, 10, 5, 43],⟨areaIndex (0,5,8),true,(3349/25000)⟩⟩,
   .regular ⟨.polynomial 2,[108, 4, 15, 94, 44],⟨areaIndex (1,5,7),true,(53231/500000)⟩⟩, .regular ⟨.polynomial 36,[102, 5, 0, 39, 27],⟨areaIndex (4,5,7),true,(126867/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 113, 47, 125, 98, 115, 68],⟨areaIndex (0,3,7),true,(28407/250000)⟩⟩, .regular ⟨.polynomial 37,[11, 2, 92, 110, 17, 104, 45],⟨areaIndex (1,3,7),true,(81797/500000)⟩⟩,
   .regular ⟨.polynomial 38,[49, 111, 9, 0, 100, 3, 48],⟨areaIndex (1,7,9),true,(51379/500000)⟩⟩, .regular ⟨.polynomial 39,[125, 99, 43, 6, 2, 12, 49],⟨areaIndex (0,4,7),true,(98317/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 100, 44, 114, 107, 20, 48],⟨areaIndex (1,3,7),true,(181851/1000000)⟩⟩, .regular ⟨.polynomial 40,[56, 91, 60, 18, 20, 96, 51],⟨areaIndex (0,4,8),true,(101851/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(101851/1000000)⟩, ⟨areaIndex (1,3,7),true,(181851/1000000)⟩, ⟨areaIndex (0,4,7),true,(98317/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(51379/500000)⟩, ⟨areaIndex (1,3,7),true,(81797/500000)⟩, ⟨areaIndex (0,3,7),true,(28407/250000)⟩,
   ⟨areaIndex (4,5,7),true,(126867/1000000)⟩, ⟨areaIndex (1,5,7),true,(53231/500000)⟩, ⟨areaIndex (0,5,8),true,(3349/25000)⟩,
   ⟨areaIndex (0,2,5),true,(24199/250000)⟩, ⟨areaIndex (2,3,8),true,(26681/200000)⟩, ⟨areaIndex (1,3,9),true,(102611/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[117, 12, 109, 22, 115, 97, 80],⟨areaIndex (2,4,7),true,(107991/1000000)⟩⟩, .regular ⟨.polynomial 9,[24, 88, 18, 96, 12, 89, 73],⟨areaIndex (1,4,8),true,(126163/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 89, 15, 97, 106, 90, 74],⟨areaIndex (2,4,8),true,(129211/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 122, 22, 39, 12, 32, 86],⟨areaIndex (5,7,9),true,(136157/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[101, 42, 19, 93, 26, 91, 53],⟨areaIndex (5,8,9),true,(152953/1000000)⟩⟩, .regular ⟨.polynomial 43,[36, 10, 6],⟨areaIndex (0,1,3),true,(413749/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[137, 8, 5],⟨areaIndex (0,2,4),true,(74827/250000)⟩⟩, .regular ⟨.polynomial 44,[132, 7, 102],⟨areaIndex (0,3,4),true,(287851/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[133, 16, 100],⟨areaIndex (0,3,5),true,(7999/25000)⟩⟩, .regular ⟨.polynomial 46,[118, 16, 15],⟨areaIndex (1,4,5),true,(326329/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 7, 105],⟨areaIndex (2,3,4),true,(11113/31250)⟩⟩, .regular ⟨.polynomial 16,[10, 113, 17],⟨areaIndex (2,4,5),true,(163929/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(163929/500000)⟩, ⟨areaIndex (2,3,4),true,(11113/31250)⟩, ⟨areaIndex (1,4,5),true,(326329/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(7999/25000)⟩, ⟨areaIndex (0,3,4),true,(287851/1000000)⟩, ⟨areaIndex (0,2,4),true,(74827/250000)⟩,
   ⟨areaIndex (0,1,3),true,(413749/1000000)⟩, ⟨areaIndex (5,8,9),true,(152953/1000000)⟩, ⟨areaIndex (5,7,9),true,(136157/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(129211/1000000)⟩, ⟨areaIndex (1,4,8),true,(126163/1000000)⟩, ⟨areaIndex (2,4,7),true,(107991/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[114, 48, 8],⟨areaIndex (2,5,9),true,(176593/500000)⟩⟩, .regular ⟨.polynomial 18,[105, 102, 8],⟨areaIndex (3,5,9),true,(338953/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[36],⟨areaIndex (3,4,5),false,(140389/500000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(20137/31250)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(336071/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[103, 18, 22, 48, 37, 130, 121],⟨areaIndex (2,7,9),true,(17677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[100, 0, 137, 149, 10, 7, 112],⟨areaIndex (3,4,7),true,(29107/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[101, 1, 138, 150, 10, 41, 5],⟨areaIndex (3,5,7),true,(47001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[102, 2, 139, 151, 145, 30, 109],⟨areaIndex (3,7,8),true,(49207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[103, 3, 140, 152, 21, 18, 108],⟨areaIndex (4,7,8),true,(12457/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[103, 114, 30, 147, 42, 126, 9],⟨areaIndex (2,8,9),true,(71711/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,4,5, false⟩,[103, 3, 30, 24, 13, 120],⟨areaIndex (4,5,7),true,(133919/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(133919/1000000)⟩, ⟨areaIndex (2,8,9),true,(71711/500000)⟩, ⟨areaIndex (4,7,8),true,(12457/125000)⟩,
   ⟨areaIndex (3,7,8),true,(49207/500000)⟩, ⟨areaIndex (3,5,7),true,(47001/125000)⟩, ⟨areaIndex (3,4,7),true,(29107/100000)⟩,
   ⟨areaIndex (2,7,9),true,(17677/125000)⟩, ⟨areaIndex (2,3,4),false,(336071/500000)⟩, ⟨areaIndex (2,4,5),false,(20137/31250)⟩,
   ⟨areaIndex (3,4,5),false,(140389/500000)⟩, ⟨areaIndex (3,5,9),true,(338953/1000000)⟩, ⟨areaIndex (2,5,9),true,(176593/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[103, 0, 31, 133, 142, 13, 46],⟨areaIndex (2,3,7),true,(23843/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[104, 1, 32, 134, 139, 22, 39],⟨areaIndex (2,7,8),true,(62833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 121, 23, 36, 141, 27, 135],⟨areaIndex (1,7,8),true,(344/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[79, 7, 129, 2, 163, 21, 161],⟨areaIndex (0,1,7),true,(1967/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[80, 8, 130, 3, 146, 108],⟨areaIndex (1,3,7),false,(439603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[81, 9, 131, 4, 145, 52],⟨areaIndex (1,5,7),true,(27601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[82, 10, 132, 5, 82],⟨areaIndex (2,3,7),false,(54749/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[83, 11, 133, 6, 19, 128],⟨areaIndex (4,5,7),true,(145453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 0, 134, 31, 15, 17],⟨areaIndex (3,4,7),false,(127387/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[17, 1, 135, 32, 85, 130],⟨areaIndex (3,5,7),false,(305337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 2, 136, 33, 138, 128, 20],⟨areaIndex (3,7,9),true,(161063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 13, 14, 130, 26, 159, 156],⟨areaIndex (0,5,8),true,(34347/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34347/250000)⟩, ⟨areaIndex (3,7,9),true,(161063/1000000)⟩, ⟨areaIndex (3,5,7),false,(305337/500000)⟩,
   ⟨areaIndex (3,4,7),false,(127387/250000)⟩, ⟨areaIndex (4,5,7),true,(145453/1000000)⟩, ⟨areaIndex (2,3,7),false,(54749/125000)⟩,
   ⟨areaIndex (1,5,7),true,(27601/250000)⟩, ⟨areaIndex (1,3,7),false,(439603/1000000)⟩, ⟨areaIndex (0,1,7),true,(1967/15625)⟩,
   ⟨areaIndex (1,7,8),true,(344/3125)⟩, ⟨areaIndex (2,7,8),true,(62833/500000)⟩, ⟨areaIndex (2,3,7),true,(23843/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[109, 123, 125, 131, 58, 24, 23],⟨areaIndex (2,5,8),true,(383697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[110, 124, 126, 132, 17, 5, 33],⟨areaIndex (5,7,8),true,(21193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 0, 17, 130, 61, 39],⟨areaIndex (1,3,8),true,(70311/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 1, 18, 131, 61, 14],⟨areaIndex (2,3,8),true,(28991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[112, 35, 129, 132, 45, 161, 159],⟨areaIndex (0,7,8),true,(12101/125000)⟩⟩, .regular ⟨.polynomial 21,[14, 20],⟨areaIndex (1,3,5),true,(44709/62500)⟩⟩,
   .regular ⟨.polynomial 22,[16, 21],⟨areaIndex (2,3,5),true,(73093/100000)⟩⟩, .regular ⟨.polynomial 23,[174, 2, 17],⟨areaIndex (0,2,8),true,(157737/500000)⟩⟩,
   .regular ⟨.polynomial 24,[175, 163, 26],⟨areaIndex (0,2,9),true,(40927/125000)⟩⟩, .regular ⟨.polynomial 25,[170, 9, 137],⟨areaIndex (0,3,5),true,(80847/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 44, 141],⟨areaIndex (1,3,4),true,(71957/200000)⟩⟩, .regular ⟨.polynomial 27,[17, 50, 43],⟨areaIndex (1,5,9),true,(349319/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(349319/1000000)⟩, ⟨areaIndex (1,3,4),true,(71957/200000)⟩, ⟨areaIndex (0,3,5),true,(80847/250000)⟩,
   ⟨areaIndex (0,2,9),true,(40927/125000)⟩, ⟨areaIndex (0,2,8),true,(157737/500000)⟩, ⟨areaIndex (2,3,5),true,(73093/100000)⟩,
   ⟨areaIndex (1,3,5),true,(44709/62500)⟩, ⟨areaIndex (0,7,8),true,(12101/125000)⟩, ⟨areaIndex (2,3,8),true,(28991/200000)⟩,
   ⟨areaIndex (1,3,8),true,(70311/500000)⟩, ⟨areaIndex (5,7,8),true,(21193/125000)⟩, ⟨areaIndex (2,5,8),true,(383697/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[8, 45, 143],⟨areaIndex (2,3,4),true,(183583/500000)⟩⟩, .regular ⟨.polynomial 47,[101, 12, 141],⟨areaIndex (2,3,8),false,(430303/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[49, 152, 18],⟨areaIndex (2,4,5),true,(86611/250000)⟩⟩, .regular ⟨.polynomial 30,[153, 25, 13],⟨areaIndex (2,5,8),true,(38821/100000)⟩⟩,
   .regular ⟨.polynomial 31,[154, 34, 48],⟨areaIndex (2,5,9),true,(370573/1000000)⟩⟩, .regular ⟨.polynomial 48,[171, 52, 168, 4, 22],⟨areaIndex (1,2,4),true,(100891/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[172, 40, 12, 158, 106],⟨areaIndex (1,3,9),true,(108103/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 34, 30, 147, 21],⟨areaIndex (2,3,8),true,(73421/500000)⟩⟩,
   .regular ⟨.polynomial 34,[190, 13, 10, 172, 136],⟨areaIndex (0,2,5),true,(6189/62500)⟩⟩, .regular ⟨.polynomial 49,[137, 41, 173, 154, 14],⟨areaIndex (1,4,5),false,(8611/10000)⟩⟩,
   .regular ⟨.polynomial 50,[173, 38, 59, 160, 27],⟨areaIndex (1,5,7),true,(118451/1000000)⟩⟩, .regular ⟨.polynomial 36,[168, 39, 0, 40, 30],⟨areaIndex (4,5,7),true,(78987/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(78987/500000)⟩, ⟨areaIndex (1,5,7),true,(118451/1000000)⟩, ⟨areaIndex (1,4,5),false,(8611/10000)⟩,
   ⟨areaIndex (0,2,5),true,(6189/62500)⟩, ⟨areaIndex (2,3,8),true,(73421/500000)⟩, ⟨areaIndex (1,3,9),true,(108103/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(100891/1000000)⟩, ⟨areaIndex (2,5,9),true,(370573/1000000)⟩, ⟨areaIndex (2,5,8),true,(38821/100000)⟩,
   ⟨areaIndex (2,4,5),true,(86611/250000)⟩, ⟨areaIndex (2,3,8),false,(430303/1000000)⟩, ⟨areaIndex (2,3,4),true,(183583/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[16, 152, 185, 8, 10],⟨areaIndex (0,5,8),true,(38021/250000)⟩⟩, .regular ⟨.polynomial 52,[19, 180, 47, 33, 6, 182, 139],⟨areaIndex (0,3,7),true,(122367/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 3, 159, 177, 19, 171, 46],⟨areaIndex (1,3,7),true,(37281/200000)⟩⟩, .regular ⟨.polynomial 38,[49, 178, 10, 0, 167, 4, 115],⟨areaIndex (1,7,9),true,(123059/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[56, 166, 45, 7, 2, 13, 116],⟨areaIndex (0,4,7),true,(108033/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 167, 46, 181, 174, 22, 49],⟨areaIndex (1,3,7),true,(3116/15625)⟩⟩,
   .regular ⟨.polynomial 40,[59, 158, 63, 20, 22, 163, 118],⟨areaIndex (0,4,8),true,(54553/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 47, 176, 24, 182, 164, 147],⟨areaIndex (2,4,7),true,(57849/500000)⟩⟩,
   .regular ⟨.polynomial 9,[26, 155, 20, 163, 13, 156, 140],⟨areaIndex (1,4,8),true,(131669/1000000)⟩⟩, .regular ⟨.polynomial 10,[26, 156, 16, 164, 173, 157, 141],⟨areaIndex (2,4,8),true,(13411/100000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 189, 24, 6, 204, 35, 156],⟨areaIndex (5,7,9),true,(18601/125000)⟩⟩, .regular ⟨.polynomial 12,[168, 48, 20, 160, 28, 158, 54],⟨areaIndex (5,8,9),true,(168913/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(168913/1000000)⟩, ⟨areaIndex (5,7,9),true,(18601/125000)⟩, ⟨areaIndex (2,4,8),true,(13411/100000)⟩,
   ⟨areaIndex (1,4,8),true,(131669/1000000)⟩, ⟨areaIndex (2,4,7),true,(57849/500000)⟩, ⟨areaIndex (0,4,8),true,(54553/500000)⟩,
   ⟨areaIndex (1,3,7),true,(3116/15625)⟩, ⟨areaIndex (0,4,7),true,(108033/1000000)⟩, ⟨areaIndex (1,7,9),true,(123059/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(37281/200000)⟩, ⟨areaIndex (0,3,7),true,(122367/1000000)⟩, ⟨areaIndex (0,5,8),true,(38021/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[44, 10, 6],⟨areaIndex (0,1,3),true,(447679/1000000)⟩⟩, .regular ⟨.polynomial 13,[204, 11, 48],⟨areaIndex (0,2,3),true,(406111/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[205, 9, 6],⟨areaIndex (0,2,4),true,(316731/1000000)⟩⟩, .regular ⟨.polynomial 44,[200, 8, 170],⟨areaIndex (0,3,4),true,(147553/500000)⟩⟩,
   .regular ⟨.polynomial 45,[201, 15, 168],⟨areaIndex (0,3,5),true,(84521/250000)⟩⟩, .regular ⟨.polynomial 53,[18, 50, 39],⟨areaIndex (1,5,8),true,(15923/40000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 8, 173],⟨areaIndex (2,3,4),true,(5843/15625)⟩⟩, .regular ⟨.polynomial 16,[11, 181, 19],⟨areaIndex (2,4,5),true,(22917/62500)⟩⟩,
   .regular ⟨.polynomial 17,[182, 62, 9],⟨areaIndex (2,5,9),true,(47903/125000)⟩⟩, .regular ⟨.polynomial 18,[173, 170, 9],⟨areaIndex (3,5,9),true,(354913/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(9782/15625)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(39583/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(39583/62500)⟩, ⟨areaIndex (2,4,5),false,(9782/15625)⟩, ⟨areaIndex (3,5,9),true,(354913/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(47903/125000)⟩, ⟨areaIndex (2,4,5),true,(22917/62500)⟩, ⟨areaIndex (2,3,4),true,(5843/15625)⟩,
   ⟨areaIndex (1,5,8),true,(15923/40000)⟩, ⟨areaIndex (0,3,5),true,(84521/250000)⟩, ⟨areaIndex (0,3,4),true,(147553/500000)⟩,
   ⟨areaIndex (0,2,4),true,(316731/1000000)⟩, ⟨areaIndex (0,2,3),true,(406111/1000000)⟩, ⟨areaIndex (0,1,3),true,(447679/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[170, 18, 22, 56, 39, 197, 188],⟨areaIndex (2,7,9),true,(37587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[169, 21, 204, 57, 24, 7, 13],⟨areaIndex (5,7,8),true,(46607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[168, 1, 205, 217, 10, 7, 180],⟨areaIndex (3,4,7),true,(295213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[169, 2, 206, 218, 10, 44, 5],⟨areaIndex (3,5,7),true,(196491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[170, 3, 207, 219, 213, 32, 177],⟨areaIndex (3,7,8),true,(20043/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[169, 1, 30, 23, 202, 193, 8],⟨areaIndex (2,7,9),true,(151451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[32, 30, 31, 199, 208, 11, 47],⟨areaIndex (2,3,7),true,(6267/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 186, 21, 35, 206, 25, 200],⟨areaIndex (1,7,8),true,(23107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[144, 4, 194, 1, 228, 19, 226],⟨areaIndex (0,1,7),true,(129367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[145, 5, 195, 2, 211, 173],⟨areaIndex (1,3,7),false,(104833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[146, 6, 196, 3, 146],⟨areaIndex (2,3,7),false,(210509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[147, 7, 197, 4, 15, 192],⟨areaIndex (4,5,7),true,(84203/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(84203/500000)⟩, ⟨areaIndex (2,3,7),false,(210509/500000)⟩, ⟨areaIndex (1,3,7),false,(104833/250000)⟩,
   ⟨areaIndex (0,1,7),true,(129367/1000000)⟩, ⟨areaIndex (1,7,8),true,(23107/200000)⟩, ⟨areaIndex (2,3,7),true,(6267/31250)⟩,
   ⟨areaIndex (2,7,9),true,(151451/1000000)⟩, ⟨areaIndex (3,7,8),true,(20043/200000)⟩, ⟨areaIndex (3,5,7),true,(196491/500000)⟩,
   ⟨areaIndex (3,4,7),true,(295213/1000000)⟩, ⟨areaIndex (5,7,8),true,(46607/250000)⟩, ⟨areaIndex (2,7,9),true,(37587/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[148, 188, 44, 40, 39, 19],⟨areaIndex (0,5,8),true,(77429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 1, 199, 29, 149, 194],⟨areaIndex (3,5,7),false,(59083/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 2, 200, 30, 202, 192, 16],⟨areaIndex (3,7,9),true,(169033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[172, 186, 188, 194, 25, 24, 54],⟨areaIndex (0,2,8),true,(16507/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[173, 187, 189, 195, 57, 20, 19],⟨areaIndex (2,5,8),true,(208851/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[174, 188, 190, 196, 10, 33, 11],⟨areaIndex (2,7,8),true,(65929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 16, 13, 194, 60, 36],⟨areaIndex (1,3,8),true,(6109/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 17, 14, 195, 60, 12],⟨areaIndex (2,3,8),true,(31109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 18, 15, 196, 208, 23, 14],⟨areaIndex (2,8,9),true,(151427/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 16],⟨areaIndex (1,3,5),true,(3613/5000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 17],⟨areaIndex (2,3,5),true,(738923/1000000)⟩⟩, .regular ⟨.polynomial 54,[14, 45, 41],⟨areaIndex (0,1,3),true,(225579/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(225579/500000)⟩, ⟨areaIndex (2,3,5),true,(738923/1000000)⟩, ⟨areaIndex (1,3,5),true,(3613/5000)⟩,
   ⟨areaIndex (2,8,9),true,(151427/1000000)⟩, ⟨areaIndex (2,3,8),true,(31109/200000)⟩, ⟨areaIndex (1,3,8),true,(6109/40000)⟩,
   ⟨areaIndex (2,7,8),true,(65929/500000)⟩, ⟨areaIndex (2,5,8),true,(208851/500000)⟩, ⟨areaIndex (0,2,8),true,(16507/50000)⟩,
   ⟨areaIndex (3,7,9),true,(169033/1000000)⟩, ⟨areaIndex (3,5,7),false,(59083/100000)⟩, ⟨areaIndex (0,5,8),true,(77429/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[233, 11, 200],⟨areaIndex (0,3,5),true,(170429/500000)⟩⟩, .regular ⟨.polynomial 26,[6, 40, 204],⟨areaIndex (1,3,4),true,(188697/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 40, 205],⟨areaIndex (2,3,4),true,(76531/200000)⟩⟩, .regular ⟨.polynomial 47,[163, 10, 203],⟨areaIndex (2,3,8),false,(198149/500000)⟩⟩,
   .regular ⟨.polynomial 29,[44, 214, 16],⟨areaIndex (2,4,5),true,(23569/62500)⟩⟩, .regular ⟨.polynomial 31,[215, 23, 42],⟨areaIndex (2,5,9),true,(393259/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[250, 8, 248, 232, 200],⟨areaIndex (1,2,5),true,(93051/1000000)⟩⟩, .regular ⟨.polynomial 48,[233, 47, 230, 4, 20],⟨areaIndex (1,2,4),true,(55041/500000)⟩⟩,
   .regular ⟨.polynomial 1,[234, 34, 10, 220, 168],⟨areaIndex (1,3,9),true,(110483/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 28, 26, 209, 19],⟨areaIndex (2,3,8),true,(1569/10000)⟩⟩,
   .regular ⟨.polynomial 34,[252, 11, 9, 3, 198],⟨areaIndex (0,2,5),true,(101433/1000000)⟩⟩, .regular ⟨.polynomial 49,[199, 36, 4, 216, 12],⟨areaIndex (1,4,5),false,(103401/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(103401/125000)⟩, ⟨areaIndex (0,2,5),true,(101433/1000000)⟩, ⟨areaIndex (2,3,8),true,(1569/10000)⟩,
   ⟨areaIndex (1,3,9),true,(110483/1000000)⟩, ⟨areaIndex (1,2,4),true,(55041/500000)⟩, ⟨areaIndex (1,2,5),true,(93051/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(393259/1000000)⟩, ⟨areaIndex (2,4,5),true,(23569/62500)⟩, ⟨areaIndex (2,3,8),false,(198149/500000)⟩,
   ⟨areaIndex (2,3,4),true,(76531/200000)⟩, ⟨areaIndex (1,3,4),true,(188697/500000)⟩, ⟨areaIndex (0,3,5),true,(170429/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 56,[27, 33, 58, 229, 26],⟨areaIndex (0,4,7),true,(59107/500000)⟩⟩, .regular ⟨.polynomial 50,[236, 33, 55, 223, 26],⟨areaIndex (1,5,7),true,(65429/500000)⟩⟩,
   .regular ⟨.polynomial 36,[231, 34, 0, 35, 28],⟨areaIndex (4,5,7),true,(179281/1000000)⟩⟩, .regular ⟨.polynomial 51,[23, 215, 248, 22, 11],⟨areaIndex (0,5,8),true,(175497/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 243, 42, 31, 7, 245, 202],⟨areaIndex (0,3,7),true,(15827/125000)⟩⟩, .regular ⟨.polynomial 37,[14, 3, 222, 240, 18, 234, 42],⟨areaIndex (1,3,7),true,(101783/500000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 241, 12, 0, 230, 4, 178],⟨areaIndex (1,7,9),true,(138071/1000000)⟩⟩, .regular ⟨.polynomial 7,[17, 229, 40, 12, 236, 20, 44],⟨areaIndex (1,3,7),true,(52427/250000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 230, 19, 243, 262, 37, 208],⟨areaIndex (0,2,7),true,(11653/125000)⟩⟩, .regular ⟨.polynomial 40,[54, 221, 59, 20, 29, 226, 181],⟨areaIndex (0,4,8),true,(116727/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 42, 239, 23, 245, 227, 210],⟨areaIndex (2,4,7),true,(60913/500000)⟩⟩, .regular ⟨.polynomial 10,[24, 218, 17, 226, 235, 219, 203],⟨areaIndex (2,4,8),true,(68777/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(68777/500000)⟩, ⟨areaIndex (2,4,7),true,(60913/500000)⟩, ⟨areaIndex (0,4,8),true,(116727/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(11653/125000)⟩, ⟨areaIndex (1,3,7),true,(52427/250000)⟩, ⟨areaIndex (1,7,9),true,(138071/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(101783/500000)⟩, ⟨areaIndex (0,3,7),true,(15827/125000)⟩, ⟨areaIndex (0,5,8),true,(175497/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(179281/1000000)⟩, ⟨areaIndex (1,5,7),true,(65429/500000)⟩, ⟨areaIndex (0,4,7),true,(59107/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 11,[26, 251, 23, 5, 266, 33, 218],⟨areaIndex (5,7,9),true,(7973/50000)⟩⟩, .regular ⟨.polynomial 12,[230, 28, 20, 222, 26, 220, 49],⟨areaIndex (5,8,9),true,(186117/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 9, 6],⟨areaIndex (0,1,3),true,(465691/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 10, 44],⟨areaIndex (0,2,3),true,(13137/31250)⟩⟩,
   .regular ⟨.polynomial 14,[7, 15, 5],⟨areaIndex (0,2,4),true,(20829/62500)⟩⟩, .regular ⟨.polynomial 58,[8, 256, 47],⟨areaIndex (0,2,9),true,(13507/40000)⟩⟩,
   .regular ⟨.polynomial 44,[263, 8, 233],⟨areaIndex (0,3,4),true,(302727/1000000)⟩⟩, .regular ⟨.polynomial 45,[264, 15, 231],⟨areaIndex (0,3,5),true,(361497/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[249, 18, 17],⟨areaIndex (1,4,5),true,(403139/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 49, 55],⟨areaIndex (1,5,8),true,(432821/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 10, 237],⟨areaIndex (2,3,4),true,(193727/500000)⟩⟩, .regular ⟨.polynomial 16,[12, 245, 20],⟨areaIndex (2,4,5),true,(394107/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(394107/1000000)⟩, ⟨areaIndex (2,3,4),true,(193727/500000)⟩, ⟨areaIndex (1,5,8),true,(432821/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(403139/1000000)⟩, ⟨areaIndex (0,3,5),true,(361497/1000000)⟩, ⟨areaIndex (0,3,4),true,(302727/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(13507/40000)⟩, ⟨areaIndex (0,2,4),true,(20829/62500)⟩, ⟨areaIndex (0,2,3),true,(13137/31250)⟩,
   ⟨areaIndex (0,1,3),true,(465691/1000000)⟩, ⟨areaIndex (5,8,9),true,(186117/1000000)⟩, ⟨areaIndex (5,7,9),true,(7973/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[246, 54, 11],⟨areaIndex (2,5,9),true,(403911/1000000)⟩⟩, .regular ⟨.polynomial 18,[237, 234, 11],⟨areaIndex (3,5,9),true,(372117/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[39],⟨areaIndex (3,4,5),false,(261077/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(306273/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(605893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[235, 21, 24, 56, 11, 262, 253],⟨areaIndex (2,7,9),true,(31189/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[234, 23, 269, 57, 26, 8, 16],⟨areaIndex (5,7,8),true,(105133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[233, 1, 270, 22, 12, 8, 245],⟨areaIndex (3,4,7),true,(59773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[234, 2, 271, 23, 12, 45, 6],⟨areaIndex (3,5,7),true,(827/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[235, 3, 272, 24, 278, 35, 242],⟨areaIndex (3,7,8),true,(50781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[236, 4, 273, 25, 24, 22, 241],⟨areaIndex (4,7,8),true,(52151/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[235, 2, 33, 27, 268, 259, 10],⟨areaIndex (2,7,9),true,(158847/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(158847/1000000)⟩, ⟨areaIndex (4,7,8),true,(52151/500000)⟩, ⟨areaIndex (3,7,8),true,(50781/500000)⟩,
   ⟨areaIndex (3,5,7),true,(827/2000)⟩, ⟨areaIndex (3,4,7),true,(59773/200000)⟩, ⟨areaIndex (5,7,8),true,(105133/500000)⟩,
   ⟨areaIndex (2,7,9),true,(31189/200000)⟩, ⟨areaIndex (2,3,4),false,(605893/1000000)⟩, ⟨areaIndex (2,4,5),false,(306273/500000)⟩,
   ⟨areaIndex (3,4,5),false,(261077/1000000)⟩, ⟨areaIndex (3,5,9),true,(372117/1000000)⟩, ⟨areaIndex (2,5,9),true,(403911/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,4,5, false⟩,[236, 3, 34, 28, 15, 253],⟨areaIndex (4,5,7),true,(90321/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[37, 0, 35, 266, 275, 14, 50],⟨areaIndex (2,3,7),true,(212199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 253, 26, 40, 273, 30, 267],⟨areaIndex (1,7,8),true,(23899/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[211, 6, 261, 1, 295, 24, 293],⟨areaIndex (0,1,7),true,(65607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[212, 7, 262, 2, 278, 240],⟨areaIndex (1,3,7),false,(394829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[213, 8, 263, 3, 213],⟨areaIndex (2,3,7),false,(801/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[214, 9, 264, 4, 18, 259],⟨areaIndex (4,5,7),true,(23651/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[215, 255, 62, 45, 44, 23],⟨areaIndex (0,5,8),true,(176881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 1, 266, 33, 15, 17],⟨areaIndex (3,4,7),false,(17813/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[17, 2, 267, 34, 217, 262],⟨areaIndex (3,5,7),false,(574787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 3, 268, 35, 270, 260, 20],⟨areaIndex (3,7,9),true,(176751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[2, 12, 13, 262, 261, 0],⟨areaIndex (3,8,9),true,(100541/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(100541/1000000)⟩, ⟨areaIndex (3,7,9),true,(176751/1000000)⟩, ⟨areaIndex (3,5,7),false,(574787/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(17813/40000)⟩, ⟨areaIndex (0,5,8),true,(176881/1000000)⟩, ⟨areaIndex (4,5,7),true,(23651/125000)⟩,
   ⟨areaIndex (2,3,7),false,(801/2000)⟩, ⟨areaIndex (1,3,7),false,(394829/1000000)⟩, ⟨areaIndex (0,1,7),true,(65607/500000)⟩,
   ⟨areaIndex (1,7,8),true,(23899/200000)⟩, ⟨areaIndex (2,3,7),true,(212199/1000000)⟩, ⟨areaIndex (4,5,7),true,(90321/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[241, 255, 0, 263, 32, 31, 30],⟨areaIndex (0,2,8),true,(345529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[242, 256, 1, 264, 62, 25, 24],⟨areaIndex (2,5,8),true,(110407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[243, 257, 2, 265, 12, 39, 14],⟨areaIndex (2,7,8),true,(138897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 20, 17, 263, 64, 13],⟨areaIndex (2,3,8),true,(164897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 21, 18, 264, 276, 27, 16],⟨areaIndex (2,8,9),true,(15859/100000)⟩⟩, .regular ⟨.polynomial 22,[2, 19],⟨areaIndex (2,3,5),true,(747309/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 49, 46],⟨areaIndex (0,1,3),true,(233769/500000)⟩⟩, .regular ⟨.polynomial 25,[300, 11, 267],⟨areaIndex (0,3,5),true,(362881/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[48, 54, 23],⟨areaIndex (1,3,5),true,(377033/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 45, 272],⟨areaIndex (2,3,4),true,(395451/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[230, 8, 270],⟨areaIndex (2,3,8),false,(93093/250000)⟩⟩, .regular ⟨.polynomial 29,[48, 281, 16],⟨areaIndex (2,4,5),true,(202017/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(202017/500000)⟩, ⟨areaIndex (2,3,8),false,(93093/250000)⟩, ⟨areaIndex (2,3,4),true,(395451/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(377033/500000)⟩, ⟨areaIndex (0,3,5),true,(362881/1000000)⟩, ⟨areaIndex (0,1,3),true,(233769/500000)⟩,
   ⟨areaIndex (2,3,5),true,(747309/1000000)⟩, ⟨areaIndex (2,8,9),true,(15859/100000)⟩, ⟨areaIndex (2,3,8),true,(164897/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(138897/1000000)⟩, ⟨areaIndex (2,5,8),true,(110407/250000)⟩, ⟨areaIndex (0,2,8),true,(345529/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[282, 9, 29],⟨areaIndex (2,5,8),true,(442163/1000000)⟩⟩, .regular ⟨.polynomial 31,[283, 25, 48],⟨areaIndex (2,5,9),true,(411307/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[277, 14, 269],⟨areaIndex (3,4,9),true,(286541/1000000)⟩⟩, .regular ⟨.polynomial 61,[275, 15, 49],⟨areaIndex (3,5,9),true,(189829/500000)⟩⟩,
   .regular ⟨.polynomial 48,[302, 53, 299, 6, 22],⟨areaIndex (1,2,4),true,(30029/250000)⟩⟩, .regular ⟨.polynomial 1,[303, 1, 8, 289, 237],⟨areaIndex (1,3,9),true,(116247/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 32, 58, 278, 20],⟨areaIndex (1,3,8),true,(16717/100000)⟩⟩, .regular ⟨.polynomial 63,[38, 259, 291, 284, 13],⟨areaIndex (3,4,9),false,(660017/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 34, 30, 280, 22],⟨areaIndex (2,3,8),true,(166379/1000000)⟩⟩, .regular ⟨.polynomial 64,[284, 22, 6, 35, 24],⟨areaIndex (3,8,9),true,(102261/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 38, 65, 299, 29],⟨areaIndex (0,4,7),true,(25829/200000)⟩⟩, .regular ⟨.polynomial 50,[306, 38, 63, 293, 29],⟨areaIndex (1,5,7),true,(72357/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(72357/500000)⟩, ⟨areaIndex (0,4,7),true,(25829/200000)⟩, ⟨areaIndex (3,8,9),true,(102261/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(166379/1000000)⟩, ⟨areaIndex (3,4,9),false,(660017/1000000)⟩, ⟨areaIndex (1,3,8),true,(16717/100000)⟩,
   ⟨areaIndex (1,3,9),true,(116247/1000000)⟩, ⟨areaIndex (1,2,4),true,(30029/250000)⟩, ⟨areaIndex (3,5,9),true,(189829/500000)⟩,
   ⟨areaIndex (3,4,9),true,(286541/1000000)⟩, ⟨areaIndex (2,5,9),true,(411307/1000000)⟩, ⟨areaIndex (2,5,8),true,(442163/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[301, 39, 0, 40, 31],⟨areaIndex (4,5,7),true,(103469/500000)⟩⟩, .regular ⟨.polynomial 51,[24, 285, 318, 12, 14],⟨areaIndex (0,5,8),true,(98363/500000)⟩⟩,
   .regular ⟨.polynomial 52,[17, 313, 10, 34, 8, 315, 272],⟨areaIndex (0,3,7),true,(134173/1000000)⟩⟩, .regular ⟨.polynomial 37,[17, 3, 292, 310, 21, 304, 47],⟨areaIndex (1,3,7),true,(44201/200000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 311, 14, 0, 300, 4, 248],⟨areaIndex (1,7,9),true,(38497/250000)⟩⟩, .regular ⟨.polynomial 57,[22, 299, 21, 312, 331, 39, 277],⟨areaIndex (0,2,7),true,(3917/40000)⟩⟩,
   .regular ⟨.polynomial 40,[61, 290, 66, 22, 29, 295, 250],⟨areaIndex (0,4,8),true,(62317/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 46, 308, 25, 314, 296, 279],⟨areaIndex (2,4,7),true,(25817/200000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 287, 18, 295, 304, 288, 272],⟨areaIndex (2,4,8),true,(70261/500000)⟩⟩, .regular ⟨.polynomial 11,[24, 320, 25, 4, 335, 34, 287],⟨areaIndex (5,7,9),true,(87373/500000)⟩⟩,
   .regular ⟨.polynomial 12,[299, 29, 22, 12, 28, 289, 53],⟨areaIndex (5,8,9),true,(5181/25000)⟩⟩, .regular ⟨.polynomial 65,[43, 12, 312],⟨areaIndex (0,1,4),true,(353359/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(353359/1000000)⟩, ⟨areaIndex (5,8,9),true,(5181/25000)⟩, ⟨areaIndex (5,7,9),true,(87373/500000)⟩,
   ⟨areaIndex (2,4,8),true,(70261/500000)⟩, ⟨areaIndex (2,4,7),true,(25817/200000)⟩, ⟨areaIndex (0,4,8),true,(62317/500000)⟩,
   ⟨areaIndex (0,2,7),true,(3917/40000)⟩, ⟨areaIndex (1,7,9),true,(38497/250000)⟩, ⟨areaIndex (1,3,7),true,(44201/200000)⟩,
   ⟨areaIndex (0,3,7),true,(134173/1000000)⟩, ⟨areaIndex (0,5,8),true,(98363/500000)⟩, ⟨areaIndex (4,5,7),true,(103469/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 13,[6, 9, 46],⟨areaIndex (0,2,3),true,(444297/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 14, 5],⟨areaIndex (0,2,4),true,(71231/200000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 325, 50],⟨areaIndex (0,2,9),true,(87443/250000)⟩⟩, .regular ⟨.polynomial 44,[332, 8, 302],⟨areaIndex (0,3,4),true,(155317/500000)⟩⟩,
   .regular ⟨.polynomial 45,[333, 14, 300],⟨areaIndex (0,3,5),true,(191363/500000)⟩⟩, .regular ⟨.polynomial 66,[13, 17, 56],⟨areaIndex (1,3,5),true,(779219/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 51, 59],⟨areaIndex (1,5,8),true,(18979/40000)⟩⟩, .regular ⟨.polynomial 67,[19, 14, 9],⟨areaIndex (1,5,9),true,(59181/125000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 11, 307],⟨areaIndex (2,3,4),true,(399901/1000000)⟩⟩, .regular ⟨.polynomial 16,[13, 315, 20],⟨areaIndex (2,4,5),true,(429023/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[316, 58, 12],⟨areaIndex (2,5,9),true,(426593/1000000)⟩⟩, .regular ⟨.polynomial 68,[310, 25, 302],⟨areaIndex (3,4,9),true,(288261/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(288261/1000000)⟩, ⟨areaIndex (2,5,9),true,(426593/1000000)⟩, ⟨areaIndex (2,4,5),true,(429023/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(399901/1000000)⟩, ⟨areaIndex (1,5,9),true,(59181/125000)⟩, ⟨areaIndex (1,5,8),true,(18979/40000)⟩,
   ⟨areaIndex (1,3,5),true,(779219/1000000)⟩, ⟨areaIndex (0,3,5),true,(191363/500000)⟩, ⟨areaIndex (0,3,4),true,(155317/500000)⟩,
   ⟨areaIndex (0,2,9),true,(87443/250000)⟩, ⟨areaIndex (0,2,4),true,(71231/200000)⟩, ⟨areaIndex (0,2,3),true,(444297/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 18,[308, 26, 13],⟨areaIndex (3,5,9),true,(402501/1000000)⟩⟩, .support 69 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [4, 52] ⟨areaIndex (2,3,7),true,(112909/500000)⟩,
   .regular ⟨.polynomial 19,[44],⟨areaIndex (3,4,5),false,(252691/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(600099/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (2,3,4),false,(570977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[307, 25, 26, 61, 14, 334, 325],⟨areaIndex (2,7,9),true,(20327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[306, 25, 341, 62, 13, 12, 5],⟨areaIndex (3,5,7),true,(87391/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[307, 26, 342, 63, 348, 36, 33],⟨areaIndex (3,7,8),true,(104147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[308, 27, 343, 64, 30, 13, 21],⟨areaIndex (5,7,8),true,(3658/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[307, 3, 344, 27, 17, 12, 9],⟨areaIndex (3,4,7),true,(308463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[308, 4, 345, 28, 27, 25, 313],⟨areaIndex (4,7,8),true,(5339/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[307, 4, 35, 31, 340, 331, 12],⟨areaIndex (2,7,9),true,(167457/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(167457/1000000)⟩, ⟨areaIndex (4,7,8),true,(5339/50000)⟩, ⟨areaIndex (3,4,7),true,(308463/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(3658/15625)⟩, ⟨areaIndex (3,7,8),true,(104147/1000000)⟩, ⟨areaIndex (3,5,7),true,(87391/200000)⟩,
   ⟨areaIndex (2,7,9),true,(20327/125000)⟩, ⟨areaIndex (2,3,4),false,(570977/1000000)⟩, ⟨areaIndex (2,4,5),false,(600099/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(252691/1000000)⟩, ⟨areaIndex (2,3,7),true,(112909/500000)⟩, ⟨areaIndex (3,5,9),true,(402501/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 323, 27, 39, 7],⟨areaIndex (2,3,8),false,(67491/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[281, 6, 331, 11, 347, 309],⟨areaIndex (1,3,7),false,(183409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[282, 7, 332, 12, 282],⟨areaIndex (2,3,7),false,(75409/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[283, 8, 333, 13, 18, 11],⟨areaIndex (2,4,7),false,(208461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[284, 9, 334, 14, 18, 329],⟨areaIndex (4,5,7),true,(216221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 0, 335, 33, 369, 29, 367],⟨areaIndex (0,1,7),true,(33337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 1, 336, 34, 13, 15],⟨areaIndex (3,4,7),false,(16561/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 2, 337, 35, 287, 332],⟨areaIndex (3,5,7),false,(22277/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 3, 338, 36, 340, 20, 19],⟨areaIndex (3,7,9),true,(47459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[17, 4, 339, 37, 17],⟨areaIndex (4,5,7),false,(189007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 11, 14, 333, 22, 1],⟨areaIndex (3,8,9),true,(115153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[51, 326, 0, 334, 34, 33, 32],⟨areaIndex (0,2,8),true,(91051/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(91051/250000)⟩, ⟨areaIndex (3,8,9),true,(115153/1000000)⟩, ⟨areaIndex (4,5,7),false,(189007/500000)⟩,
   ⟨areaIndex (3,7,9),true,(47459/250000)⟩, ⟨areaIndex (3,5,7),false,(22277/40000)⟩, ⟨areaIndex (3,4,7),false,(16561/40000)⟩,
   ⟨areaIndex (0,1,7),true,(33337/250000)⟩, ⟨areaIndex (4,5,7),true,(216221/1000000)⟩, ⟨areaIndex (2,4,7),false,(208461/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(75409/200000)⟩, ⟨areaIndex (1,3,7),false,(183409/500000)⟩, ⟨areaIndex (2,3,8),false,(67491/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[52, 327, 1, 335, 22, 40, 12],⟨areaIndex (2,7,8),true,(74061/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 16, 17, 333, 67, 23],⟨areaIndex (2,3,8),true,(88729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[6, 17, 18, 334, 21, 28, 42],⟨areaIndex (2,4,8),false,(4173/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 18, 19, 335, 347, 28, 15],⟨areaIndex (2,8,9),true,(20977/125000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 20],⟨areaIndex (2,3,5),true,(759119/1000000)⟩⟩, .regular ⟨.polynomial 59,[49, 53, 22],⟨areaIndex (1,3,5),true,(401337/500000)⟩⟩,
   .regular ⟨.polynomial 70,[355, 54, 13],⟨areaIndex (1,4,5),true,(90787/200000)⟩⟩, .regular ⟨.polynomial 28,[5, 46, 342],⟨areaIndex (2,3,4),true,(20549/50000)⟩⟩,
   .regular ⟨.polynomial 29,[48, 350, 15],⟨areaIndex (2,4,5),true,(219153/500000)⟩⟩, .regular ⟨.polynomial 30,[351, 8, 24],⟨areaIndex (2,5,8),true,(237617/500000)⟩⟩,
   .regular ⟨.polynomial 31,[352, 22, 48],⟨areaIndex (2,5,9),true,(435203/1000000)⟩⟩, .regular ⟨.polynomial 60,[346, 12, 338],⟨areaIndex (3,4,9),true,(301153/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(301153/1000000)⟩, ⟨areaIndex (2,5,9),true,(435203/1000000)⟩, ⟨areaIndex (2,5,8),true,(237617/500000)⟩,
   ⟨areaIndex (2,4,5),true,(219153/500000)⟩, ⟨areaIndex (2,3,4),true,(20549/50000)⟩, ⟨areaIndex (1,4,5),true,(90787/200000)⟩,
   ⟨areaIndex (1,3,5),true,(401337/500000)⟩, ⟨areaIndex (2,3,5),true,(759119/1000000)⟩, ⟨areaIndex (2,8,9),true,(20977/125000)⟩,
   ⟨areaIndex (2,4,8),false,(4173/15625)⟩, ⟨areaIndex (2,3,8),true,(88729/500000)⟩, ⟨areaIndex (2,7,8),true,(74061/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 61,[344, 13, 49],⟨areaIndex (3,5,9),true,(415393/1000000)⟩⟩, .regular ⟨.polynomial 48,[371, 53, 368, 5, 22],⟨areaIndex (1,2,4),true,(133209/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[6, 356, 9, 54, 34],⟨areaIndex (2,3,7),true,(113491/500000)⟩⟩, .regular ⟨.polynomial 1,[373, 2, 9, 359, 307],⟨areaIndex (1,3,9),true,(24979/200000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 4, 360, 353, 35],⟨areaIndex (3,5,9),true,(415533/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 33, 2, 349, 21],⟨areaIndex (2,3,8),true,(179861/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[9, 353, 57, 355, 37],⟨areaIndex (4,5,8),true,(47139/500000)⟩⟩, .regular ⟨.polynomial 73,[374, 33, 368, 4, 27],⟨areaIndex (1,3,7),true,(59719/250000)⟩⟩,
   .regular ⟨.polynomial 73,[375, 34, 369, 5, 30],⟨areaIndex (2,4,7),true,(16969/125000)⟩⟩, .regular ⟨.polynomial 50,[376, 38, 1, 363, 30],⟨areaIndex (1,5,7),true,(166697/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[371, 39, 0, 36, 32],⟨areaIndex (4,5,7),true,(3137/12500)⟩⟩, .regular ⟨.polynomial 74,[2, 40, 365, 37, 25],⟨areaIndex (2,3,7),true,(232807/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(232807/1000000)⟩, ⟨areaIndex (4,5,7),true,(3137/12500)⟩, ⟨areaIndex (1,5,7),true,(166697/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(16969/125000)⟩, ⟨areaIndex (1,3,7),true,(59719/250000)⟩, ⟨areaIndex (4,5,8),true,(47139/500000)⟩,
   ⟨areaIndex (2,3,8),true,(179861/1000000)⟩, ⟨areaIndex (3,5,9),true,(415533/1000000)⟩, ⟨areaIndex (1,3,9),true,(24979/200000)⟩,
   ⟨areaIndex (2,3,7),true,(113491/500000)⟩, ⟨areaIndex (1,2,4),true,(133209/1000000)⟩, ⟨areaIndex (3,5,9),true,(415393/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 75,[24, 359, 389, 63, 35],⟨areaIndex (0,4,8),true,(69549/500000)⟩⟩, .regular ⟨.polynomial 51,[25, 357, 390, 15, 36],⟨areaIndex (0,5,8),true,(115671/500000)⟩⟩,
   .regular ⟨.polynomial 76,[8, 353, 22, 361, 23],⟨areaIndex (3,8,9),true,(30267/250000)⟩⟩, .regular ⟨.polynomial 37,[19, 5, 364, 382, 22, 376, 47],⟨areaIndex (1,3,7),true,(246219/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 383, 17, 0, 372, 6, 320],⟨areaIndex (1,7,9),true,(177841/1000000)⟩⟩, .regular ⟨.polynomial 77,[10, 384, 19, 378, 68, 7, 49],⟨areaIndex (1,7,8),true,(63647/500000)⟩⟩,
   .regular ⟨.polynomial 78,[367, 0, 362, 379, 365, 8, 40],⟨areaIndex (4,5,8),true,(49057/500000)⟩⟩, .regular ⟨.polynomial 41,[17, 48, 380, 26, 386, 368, 351],⟨areaIndex (2,4,7),true,(138817/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[25, 48, 10, 367, 381, 364, 34],⟨areaIndex (1,3,8),true,(37791/200000)⟩⟩, .regular ⟨.polynomial 9,[27, 360, 61, 368, 17, 2, 345],⟨areaIndex (1,4,8),true,(158067/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 361, 23, 369, 378, 3, 346],⟨areaIndex (2,4,8),true,(29021/200000)⟩⟩, .regular ⟨.polynomial 12,[372, 31, 26, 8, 30, 362, 54],⟨areaIndex (5,8,9),true,(121957/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(121957/500000)⟩, ⟨areaIndex (2,4,8),true,(29021/200000)⟩, ⟨areaIndex (1,4,8),true,(158067/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(37791/200000)⟩, ⟨areaIndex (2,4,7),true,(138817/1000000)⟩, ⟨areaIndex (4,5,8),true,(49057/500000)⟩,
   ⟨areaIndex (1,7,8),true,(63647/500000)⟩, ⟨areaIndex (1,7,9),true,(177841/1000000)⟩, ⟨areaIndex (1,3,7),true,(246219/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(30267/250000)⟩, ⟨areaIndex (0,5,8),true,(115671/500000)⟩, ⟨areaIndex (0,4,8),true,(69549/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 44,[401, 11, 371],⟨areaIndex (0,3,4),true,(162549/500000)⟩⟩, .regular ⟨.polynomial 45,[402, 11, 369],⟨areaIndex (0,3,5),true,(208671/500000)⟩⟩,
   .regular ⟨.polynomial 80,[5, 4, 373],⟨areaIndex (1,3,4),true,(220011/500000)⟩⟩, .regular ⟨.polynomial 66,[11, 17, 56],⟨areaIndex (1,3,5),true,(849871/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 10, 55],⟨areaIndex (1,5,8),true,(528103/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 6, 376],⟨areaIndex (2,3,4),true,(208983/500000)⟩⟩,
   .regular ⟨.polynomial 81,[18, 384, 59],⟨areaIndex (2,3,5),true,(381381/500000)⟩⟩, .regular ⟨.polynomial 16,[11, 385, 20],⟨areaIndex (2,4,5),true,(482777/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[379, 17, 371],⟨areaIndex (3,4,9),true,(76767/250000)⟩⟩, .regular ⟨.polynomial 18,[377, 18, 9],⟨areaIndex (3,5,9),true,(228991/500000)⟩⟩,
   .support 69 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [4, 51] ⟨areaIndex (2,3,7),true,(31101/125000)⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(291017/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(291017/500000)⟩, ⟨areaIndex (2,3,7),true,(31101/125000)⟩, ⟨areaIndex (3,5,9),true,(228991/500000)⟩,
   ⟨areaIndex (3,4,9),true,(76767/250000)⟩, ⟨areaIndex (2,4,5),true,(482777/1000000)⟩, ⟨areaIndex (2,3,5),true,(381381/500000)⟩,
   ⟨areaIndex (2,3,4),true,(208983/500000)⟩, ⟨areaIndex (1,5,8),true,(528103/1000000)⟩, ⟨areaIndex (1,3,5),true,(849871/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(220011/500000)⟩, ⟨areaIndex (0,3,5),true,(208671/500000)⟩, ⟨areaIndex (0,3,4),true,(162549/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[372, 19, 407, 54, 11, 9, 3],⟨areaIndex (3,4,7),true,(164231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[373, 20, 408, 55, 11, 9, 3],⟨areaIndex (3,5,7),true,(480057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[374, 21, 409, 56, 415, 17, 23],⟨areaIndex (3,7,8),true,(110403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[375, 22, 410, 57, 25, 10, 15],⟨areaIndex (5,7,8),true,(135783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[344, 2, 394, 5, 410, 372],⟨areaIndex (1,3,7),false,(19709/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[345, 3, 395, 6, 11, 5],⟨areaIndex (2,4,7),false,(2143/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[346, 4, 396, 7, 10, 391],⟨areaIndex (4,5,7),true,(13253/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 0, 397, 23, 347, 392],⟨areaIndex (3,5,7),false,(265447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 4, 5, 388, 13, 9],⟨areaIndex (2,3,8),true,(101103/500000)⟩⟩, .regular ⟨.polynomial 28,[0, 22, 392],⟨areaIndex (2,3,4),true,(440311/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[11, 400, 8],⟨areaIndex (2,3,5),true,(164373/200000)⟩⟩, .regular ⟨.polynomial 71,[1, 401, 0, 27, 11],⟨areaIndex (2,3,7),true,(66593/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(66593/250000)⟩, ⟨areaIndex (2,3,5),true,(164373/200000)⟩, ⟨areaIndex (2,3,4),true,(440311/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(101103/500000)⟩, ⟨areaIndex (3,5,7),false,(265447/500000)⟩, ⟨areaIndex (4,5,7),true,(13253/50000)⟩,
   ⟨areaIndex (2,4,7),false,(2143/12500)⟩, ⟨areaIndex (1,3,7),false,(19709/62500)⟩, ⟨areaIndex (5,7,8),true,(135783/500000)⟩,
   ⟨areaIndex (3,7,8),true,(110403/1000000)⟩, ⟨areaIndex (3,5,7),true,(480057/1000000)⟩, ⟨areaIndex (3,4,7),true,(164231/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 73,[415, 11, 409, 0, 6],⟨areaIndex (1,3,7),true,(12907/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(12907/40000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 8)
    (index := areaIndex (1,3,7)) (low := (12907/40000))
    (high := (19709/62500)) hb32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpppmStage0
