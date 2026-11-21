module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpStage0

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(153000701191/157000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880189/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(5713238963653/7850000000000)⟩, ⟨areaIndex (0,1,4),false,(3946586753/5000000000)⟩, ⟨areaIndex (0,1,3),false,(40757628829/50000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (153000701191/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 8 2 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 1 3 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 5 0 1 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 7 1 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 9 0 1 3 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 0 1 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,1,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,4,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,7,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 7 1 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 7 1 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 1 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 8 0 1 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,4,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 7 1 4 5 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 9 1 4 7 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 4 3 5 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,5,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (4,7,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 43, 39],⟨areaIndex (3,4,7),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 43, 25],⟨areaIndex (1,4,8),false,(708341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 44, 23],⟨areaIndex (1,5,8),false,(402087/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 37, 24],⟨areaIndex (2,5,8),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 45, 50, 49, 6],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 42, 46, 43, 9],⟨areaIndex (1,8,9),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 0, 43, 42, 4],⟨areaIndex (1,7,9),true,(104401/1000000)⟩⟩, .regular ⟨.polynomial 7,[71, 31, 62, 52, 14],⟨areaIndex (1,3,8),true,(21319/200000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 21, 46, 31, 10],⟨areaIndex (3,4,8),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 31, 53, 37, 9],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 48, 31, 73, 65, 50, 14],⟨areaIndex (0,5,8),true,(109011/1000000)⟩⟩, .regular ⟨.polynomial 11,[46, 47, 33, 58, 39, 3, 8],⟨areaIndex (2,3,7),true,(124851/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(124851/1000000)⟩, ⟨areaIndex (0,5,8),true,(109011/1000000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101179/1000000)⟩, ⟨areaIndex (1,3,8),true,(21319/200000)⟩, ⟨areaIndex (1,7,9),true,(104401/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(101179/1000000)⟩, ⟨areaIndex (1,2,3),true,(101179/1000000)⟩, ⟨areaIndex (2,5,8),false,(194851/250000)⟩,
   ⟨areaIndex (1,5,8),false,(402087/500000)⟩, ⟨areaIndex (1,4,8),false,(708341/1000000)⟩, ⟨areaIndex (3,4,7),false,(708341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 61, 48, 47, 4, 40, 8],⟨areaIndex (1,3,7),true,(853/8000)⟩⟩, .regular ⟨.polynomial 13,[76, 34, 51, 70, 73, 38, 16],⟨areaIndex (0,4,8),true,(114741/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 33, 27, 1, 51, 34, 13],⟨areaIndex (1,8,9),true,(70873/500000)⟩⟩, .regular ⟨.polynomial 15,[79, 28, 70, 52, 75, 38, 20],⟨areaIndex (1,3,8),true,(26457/200000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 67, 73, 9, 78, 35, 27],⟨areaIndex (5,7,9),true,(125521/1000000)⟩⟩, .regular ⟨.polynomial 17,[78, 68, 10],⟨areaIndex (0,1,9),true,(290401/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[77, 74, 6],⟨areaIndex (0,2,3),true,(310851/1000000)⟩⟩, .regular ⟨.polynomial 19,[74, 8, 40],⟨areaIndex (0,3,5),true,(295011/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 4, 41],⟨areaIndex (1,5,8),false,(764889/1000000)⟩⟩, .regular ⟨.polynomial 21,[23, 6, 34],⟨areaIndex (1,4,8),false,(131919/200000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 58, 34],⟨areaIndex (1,5,8),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 23,[51, 49, 6],⟨areaIndex (2,5,9),true,(311521/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(311521/1000000)⟩, ⟨areaIndex (1,5,8),true,(279731/1000000)⟩, ⟨areaIndex (1,4,8),false,(131919/200000)⟩,
   ⟨areaIndex (1,5,8),false,(764889/1000000)⟩, ⟨areaIndex (0,3,5),true,(295011/1000000)⟩, ⟨areaIndex (0,2,3),true,(310851/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(290401/1000000)⟩, ⟨areaIndex (5,7,9),true,(125521/1000000)⟩, ⟨areaIndex (1,3,8),true,(26457/200000)⟩,
   ⟨areaIndex (1,8,9),true,(70873/500000)⟩, ⟨areaIndex (0,4,8),true,(114741/1000000)⟩, ⟨areaIndex (1,3,7),true,(853/8000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 44, 39],⟨areaIndex (3,4,7),true,(287179/1000000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (1,2,5),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 26,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 27,[60],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[40, 16, 85, 90, 87, 75, 62],⟨areaIndex (2,7,9),true,(117329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[39, 23, 81, 91, 85, 14, 48],⟨areaIndex (3,7,8),true,(98019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[39, 1, 82, 90, 84, 63, 47],⟨areaIndex (4,5,7),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[39, 23, 18, 87, 14, 73, 69],⟨areaIndex (1,8,9),true,(182369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[40, 24, 19, 88, 84, 52, 47],⟨areaIndex (7,8,9),true,(3543/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[40, 55, 23, 89, 15, 69],⟨areaIndex (2,3,8),true,(106171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[41, 56, 24, 90, 93, 68, 11],⟨areaIndex (2,8,9),true,(135741/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(135741/1000000)⟩, ⟨areaIndex (2,3,8),true,(106171/1000000)⟩, ⟨areaIndex (7,8,9),true,(3543/31250)⟩,
   ⟨areaIndex (1,8,9),true,(182369/1000000)⟩, ⟨areaIndex (4,5,7),true,(4717/40000)⟩, ⟨areaIndex (3,7,8),true,(98019/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(117329/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101179/1000000)⟩, ⟨areaIndex (3,4,7),true,(287179/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[40, 11, 75, 23, 98, 16, 89],⟨areaIndex (0,5,7),true,(57003/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[41, 28, 75, 21, 99, 17, 90],⟨areaIndex (0,5,8),true,(156019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[41, 59, 15, 22, 12, 11],⟨areaIndex (2,5,8),false,(10799/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[17, 54, 75, 78, 84, 23],⟨areaIndex (1,3,7),true,(58251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[18, 55, 76, 79, 77, 7],⟨areaIndex (1,7,9),true,(30891/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[19, 56, 77, 80, 87, 70, 5],⟨areaIndex (2,7,9),true,(125251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[44, 55, 9, 80, 52, 51],⟨areaIndex (0,1,8),false,(43003/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[45, 56, 10, 81, 47, 84],⟨areaIndex (1,3,8),false,(493329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[23, 56, 80, 34, 39, 79, 9],⟨areaIndex (2,3,7),true,(173869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[18, 67, 73, 0, 16, 17],⟨areaIndex (3,4,7),false,(283759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[19, 68, 74, 1, 19],⟨areaIndex (3,5,7),false,(640131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 59, 74, 75, 112, 109, 107],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(29507/250000)⟩, ⟨areaIndex (3,5,7),false,(640131/1000000)⟩, ⟨areaIndex (3,4,7),false,(283759/500000)⟩,
   ⟨areaIndex (2,3,7),true,(173869/1000000)⟩, ⟨areaIndex (1,3,8),false,(493329/1000000)⟩, ⟨areaIndex (0,1,8),false,(43003/62500)⟩,
   ⟨areaIndex (2,7,9),true,(125251/1000000)⟩, ⟨areaIndex (1,7,9),true,(30891/250000)⟩, ⟨areaIndex (1,3,7),true,(58251/500000)⟩,
   ⟨areaIndex (2,5,8),false,(10799/15625)⟩, ⟨areaIndex (0,5,8),true,(156019/1000000)⟩, ⟨areaIndex (0,5,7),true,(57003/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 63, 17, 39, 93, 8],⟨areaIndex (1,3,8),true,(70317/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 64, 18, 40, 90, 86, 8],⟨areaIndex (1,8,9),true,(809/4000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 19],⟨areaIndex (1,3,4),true,(697869/1000000)⟩⟩, .regular ⟨.polynomial 29,[87, 20],⟨areaIndex (1,3,5),true,(697869/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 18],⟨areaIndex (1,4,9),true,(356613/500000)⟩⟩, .regular ⟨.polynomial 31,[80, 22],⟨areaIndex (2,3,5),true,(697869/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 110, 14],⟨areaIndex (0,1,3),true,(32753/100000)⟩⟩, .regular ⟨.polynomial 33,[7, 107, 91],⟨areaIndex (0,1,8),true,(76007/250000)⟩⟩,
   .regular ⟨.polynomial 34,[115, 107, 14],⟨areaIndex (0,2,9),true,(311251/1000000)⟩⟩, .regular ⟨.polynomial 35,[112, 19, 78],⟨areaIndex (0,3,5),true,(342019/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[60, 8, 71],⟨areaIndex (1,4,8),false,(599091/1000000)⟩⟩, .regular ⟨.polynomial 37,[90, 87, 27],⟨areaIndex (2,4,5),true,(12157/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(12157/40000)⟩, ⟨areaIndex (1,4,8),false,(599091/1000000)⟩, ⟨areaIndex (0,3,5),true,(342019/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(311251/1000000)⟩, ⟨areaIndex (0,1,8),true,(76007/250000)⟩, ⟨areaIndex (0,1,3),true,(32753/100000)⟩,
   ⟨areaIndex (2,3,5),true,(697869/1000000)⟩, ⟨areaIndex (1,4,9),true,(356613/500000)⟩, ⟨areaIndex (1,3,5),true,(697869/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(697869/1000000)⟩, ⟨areaIndex (1,8,9),true,(809/4000)⟩, ⟨areaIndex (1,3,8),true,(70317/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[90, 24, 73],⟨areaIndex (2,4,9),true,(321741/1000000)⟩⟩, .regular ⟨.polynomial 39,[82, 30, 73],⟨areaIndex (3,5,7),true,(284019/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[77, 75, 28],⟨areaIndex (4,7,9),true,(18711/62500)⟩⟩, .regular ⟨.polynomial 4,[113, 104, 109, 12, 65],⟨areaIndex (1,2,3),true,(101581/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 100, 15, 103, 5],⟨areaIndex (1,3,7),true,(26033/200000)⟩⟩, .regular ⟨.polynomial 6,[104, 15, 12, 101, 6],⟨areaIndex (1,7,9),true,(71057/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 89, 15, 99, 37],⟨areaIndex (1,3,9),true,(103119/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 36, 2, 58, 21],⟨areaIndex (1,3,8),true,(71869/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 91, 101, 93, 39],⟨areaIndex (3,5,9),true,(25503/250000)⟩⟩, .regular ⟨.polynomial 45,[15, 38, 24, 90, 22],⟨areaIndex (2,3,8),true,(3303/25000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 83, 108, 93, 72],⟨areaIndex (3,4,8),true,(101581/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 9, 19, 99, 44],⟨areaIndex (1,5,7),true,(103239/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(103239/1000000)⟩, ⟨areaIndex (3,4,8),true,(101581/1000000)⟩, ⟨areaIndex (2,3,8),true,(3303/25000)⟩,
   ⟨areaIndex (3,5,9),true,(25503/250000)⟩, ⟨areaIndex (1,3,8),true,(71869/500000)⟩, ⟨areaIndex (1,3,9),true,(103119/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(71057/500000)⟩, ⟨areaIndex (1,3,7),true,(26033/200000)⟩, ⟨areaIndex (1,2,3),true,(101581/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(18711/62500)⟩, ⟨areaIndex (3,5,7),true,(284019/1000000)⟩, ⟨areaIndex (2,4,9),true,(321741/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[16, 1, 127, 110, 28],⟨areaIndex (0,4,8),true,(115197/1000000)⟩⟩, .regular ⟨.polynomial 47,[22, 36, 98, 25, 113, 129, 76],⟨areaIndex (0,4,7),true,(1267/12500)⟩⟩,
   .regular ⟨.polynomial 48,[23, 125, 97, 26, 7, 0, 76],⟨areaIndex (0,3,7),true,(96529/1000000)⟩⟩, .regular ⟨.polynomial 49,[98, 19, 22, 130, 8, 2, 79],⟨areaIndex (0,8,9),true,(119063/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 93, 18, 114, 138, 5, 79],⟨areaIndex (0,4,8),true,(136673/1000000)⟩⟩, .regular ⟨.polynomial 16,[25, 128, 19, 11, 139, 96, 88],⟨areaIndex (5,7,9),true,(149857/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 2, 91],⟨areaIndex (0,4,9),true,(5449/15625)⟩⟩, .regular ⟨.polynomial 20,[82, 11, 100],⟨areaIndex (1,5,8),false,(188359/250000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 116, 92],⟨areaIndex (1,5,8),true,(289239/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 111, 10],⟨areaIndex (2,3,4),true,(326701/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[110, 40, 4],⟨areaIndex (2,5,9),true,(92027/250000)⟩⟩, .regular ⟨.polynomial 24,[12, 52, 98],⟨areaIndex (3,4,7),true,(1463/5000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(1463/5000)⟩, ⟨areaIndex (2,5,9),true,(92027/250000)⟩, ⟨areaIndex (2,3,4),true,(326701/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(289239/1000000)⟩, ⟨areaIndex (1,5,8),false,(188359/250000)⟩, ⟨areaIndex (0,4,9),true,(5449/15625)⟩,
   ⟨areaIndex (5,7,9),true,(149857/1000000)⟩, ⟨areaIndex (0,4,8),true,(136673/1000000)⟩, ⟨areaIndex (0,8,9),true,(119063/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(96529/1000000)⟩, ⟨areaIndex (0,4,7),true,(1267/12500)⟩, ⟨areaIndex (0,4,8),true,(115197/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[20],⟨areaIndex (1,2,5),true,(101581/1000000)⟩⟩, .regular ⟨.polynomial 26,[31],⟨areaIndex (3,4,5),false,(302131/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(673299/1000000)⟩⟩, .regular ⟨.polynomial 27,[27],⟨areaIndex (2,3,4),false,(27843/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[45, 124, 140, 40, 31, 134, 52],⟨areaIndex (2,7,9),true,(129831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[46, 125, 141, 41, 143, 22, 107],⟨areaIndex (3,7,9),true,(94367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[99, 24, 141, 42, 145, 22, 108],⟨areaIndex (3,7,8),true,(99483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[99, 2, 142, 150, 144, 31, 107],⟨areaIndex (4,5,7),true,(24253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[99, 21, 15, 147, 143, 2, 29],⟨areaIndex (7,8,9),true,(115829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[99, 114, 55, 148, 36, 126, 10],⟨areaIndex (2,8,9),true,(145127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[98, 10, 133, 29, 156, 36, 147],⟨areaIndex (0,5,7),true,(59447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[99, 24, 133, 27, 157, 37, 148],⟨areaIndex (0,5,8),true,(42671/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(42671/250000)⟩, ⟨areaIndex (0,5,7),true,(59447/500000)⟩, ⟨areaIndex (2,8,9),true,(145127/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(115829/1000000)⟩, ⟨areaIndex (4,5,7),true,(24253/200000)⟩, ⟨areaIndex (3,7,8),true,(99483/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94367/1000000)⟩, ⟨areaIndex (2,7,9),true,(129831/1000000)⟩, ⟨areaIndex (2,3,4),false,(27843/40000)⟩,
   ⟨areaIndex (2,4,5),false,(673299/1000000)⟩, ⟨areaIndex (3,4,5),false,(302131/1000000)⟩, ⟨areaIndex (1,2,5),true,(101581/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[99, 117, 15, 28, 11, 69],⟨areaIndex (2,5,8),false,(680607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[38, 112, 133, 136, 46, 29],⟨areaIndex (1,3,7),true,(130647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[39, 113, 134, 137, 144, 37, 4],⟨areaIndex (2,7,9),true,(683/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[19, 111, 135, 27, 35, 45, 29],⟨areaIndex (2,3,7),true,(22421/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[20, 112, 136, 28, 33, 31, 118],⟨areaIndex (3,7,9),true,(95361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[74, 39, 129, 1, 74],⟨areaIndex (3,5,7),false,(79329/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 10, 130, 133, 14, 16],⟨areaIndex (3,4,7),false,(136379/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 115, 130, 131, 168, 165, 47],⟨areaIndex (0,1,7),true,(24367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 119, 13, 33, 53, 6],⟨areaIndex (1,3,8),true,(75797/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 120, 14, 34, 38, 52, 39],⟨areaIndex (1,8,9),true,(110821/500000)⟩⟩,
   .regular ⟨.polynomial 28,[142, 15],⟨areaIndex (1,3,4),true,(699333/1000000)⟩⟩, .regular ⟨.polynomial 29,[143, 16],⟨areaIndex (1,3,5),true,(699333/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(699333/1000000)⟩, ⟨areaIndex (1,3,4),true,(699333/1000000)⟩, ⟨areaIndex (1,8,9),true,(110821/500000)⟩,
   ⟨areaIndex (1,3,8),true,(75797/500000)⟩, ⟨areaIndex (0,1,7),true,(24367/200000)⟩, ⟨areaIndex (3,4,7),false,(136379/250000)⟩,
   ⟨areaIndex (3,5,7),false,(79329/125000)⟩, ⟨areaIndex (3,7,9),true,(95361/1000000)⟩, ⟨areaIndex (2,3,7),true,(22421/125000)⟩,
   ⟨areaIndex (2,7,9),true,(683/5000)⟩, ⟨areaIndex (1,3,7),true,(130647/1000000)⟩, ⟨areaIndex (2,5,8),false,(680607/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[144, 15],⟨areaIndex (1,4,9),true,(715679/1000000)⟩⟩, .regular ⟨.polynomial 31,[136, 18],⟨areaIndex (2,3,5),true,(699333/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 35, 12],⟨areaIndex (0,1,3),true,(349011/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 163, 147],⟨areaIndex (0,1,8),true,(61567/200000)⟩⟩,
   .regular ⟨.polynomial 34,[171, 163, 13],⟨areaIndex (0,2,9),true,(1613/5000)⟩⟩, .regular ⟨.polynomial 35,[168, 17, 134],⟨areaIndex (0,3,5),true,(89171/250000)⟩⟩,
   .regular ⟨.polynomial 36,[116, 8, 127],⟨areaIndex (1,4,8),false,(579699/1000000)⟩⟩, .regular ⟨.polynomial 37,[146, 143, 23],⟨areaIndex (2,4,5),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 38,[146, 22, 129],⟨areaIndex (2,4,9),true,(331127/1000000)⟩⟩, .regular ⟨.polynomial 39,[138, 26, 129],⟨areaIndex (3,5,7),true,(285483/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[168, 51, 164, 11, 120],⟨areaIndex (1,2,3),true,(10489/100000)⟩⟩, .regular ⟨.polynomial 41,[12, 155, 14, 158, 4],⟨areaIndex (1,3,7),true,(2133/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(2133/15625)⟩, ⟨areaIndex (1,2,3),true,(10489/100000)⟩, ⟨areaIndex (3,5,7),true,(285483/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(331127/1000000)⟩, ⟨areaIndex (2,4,5),true,(61453/200000)⟩, ⟨areaIndex (1,4,8),false,(579699/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(89171/250000)⟩, ⟨areaIndex (0,2,9),true,(1613/5000)⟩, ⟨areaIndex (0,1,8),true,(61567/200000)⟩,
   ⟨areaIndex (0,1,3),true,(349011/1000000)⟩, ⟨areaIndex (2,3,5),true,(699333/1000000)⟩, ⟨areaIndex (1,4,9),true,(715679/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[159, 14, 11, 156, 5],⟨areaIndex (1,7,9),true,(37593/250000)⟩⟩, .regular ⟨.polynomial 42,[2, 144, 14, 154, 33],⟨areaIndex (1,3,9),true,(107449/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 31, 2, 51, 19],⟨areaIndex (1,3,8),true,(152953/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 146, 156, 148, 35],⟨areaIndex (3,5,9),true,(5293/50000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 33, 24, 145, 22],⟨areaIndex (2,3,8),true,(13591/100000)⟩⟩, .regular ⟨.polynomial 8,[18, 138, 163, 148, 127],⟨areaIndex (3,4,8),true,(50867/500000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 8, 18, 154, 99],⟨areaIndex (1,5,7),true,(103679/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 32, 152, 23, 167, 52, 130],⟨areaIndex (0,4,7),true,(21143/200000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 179, 151, 24, 6, 0, 130],⟨areaIndex (0,3,7),true,(98091/1000000)⟩⟩, .regular ⟨.polynomial 53,[169, 180, 145, 25, 20, 34, 130],⟨areaIndex (0,4,7),true,(3407/31250)⟩⟩,
   .regular ⟨.polynomial 49,[153, 18, 21, 185, 8, 53, 134],⟨areaIndex (0,8,9),true,(30713/250000)⟩⟩, .regular ⟨.polynomial 54,[170, 0, 167, 52, 169, 182, 140],⟨areaIndex (4,7,8),true,(95911/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(95911/1000000)⟩, ⟨areaIndex (0,8,9),true,(30713/250000)⟩, ⟨areaIndex (0,4,7),true,(3407/31250)⟩,
   ⟨areaIndex (0,3,7),true,(98091/1000000)⟩, ⟨areaIndex (0,4,7),true,(21143/200000)⟩, ⟨areaIndex (1,5,7),true,(103679/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(50867/500000)⟩, ⟨areaIndex (2,3,8),true,(13591/100000)⟩, ⟨areaIndex (3,5,9),true,(5293/50000)⟩,
   ⟨areaIndex (1,3,8),true,(152953/1000000)⟩, ⟨areaIndex (1,3,9),true,(107449/1000000)⟩, ⟨areaIndex (1,7,9),true,(37593/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 55,[14, 162, 41, 16, 153, 163, 44],⟨areaIndex (5,7,8),true,(47241/500000)⟩⟩, .regular ⟨.polynomial 50,[22, 150, 19, 171, 195, 7, 136],⟨areaIndex (0,4,8),true,(142837/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[26, 185, 20, 13, 196, 33, 145],⟨areaIndex (5,7,9),true,(156463/1000000)⟩⟩, .regular ⟨.polynomial 51,[1, 4, 148],⟨areaIndex (0,4,9),true,(358689/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[139, 13, 157],⟨areaIndex (1,5,8),false,(744221/1000000)⟩⟩, .regular ⟨.polynomial 56,[176, 173, 5],⟨areaIndex (1,4,8),true,(281911/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 174, 5],⟨areaIndex (1,5,8),true,(291161/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 169, 13],⟨areaIndex (2,3,4),true,(82661/250000)⟩⟩,
   .regular ⟨.polynomial 23,[168, 41, 5],⟨areaIndex (2,5,9),true,(386063/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 50, 9],⟨areaIndex (3,4,7),true,(37141/125000)⟩⟩,
   .regular ⟨.polynomial 57,[163, 51, 9],⟨areaIndex (3,5,7),true,(57393/200000)⟩⟩, .regular ⟨.polynomial 58,[11, 156, 50],⟨areaIndex (4,7,9),true,(15237/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(15237/50000)⟩, ⟨areaIndex (3,5,7),true,(57393/200000)⟩, ⟨areaIndex (3,4,7),true,(37141/125000)⟩,
   ⟨areaIndex (2,5,9),true,(386063/1000000)⟩, ⟨areaIndex (2,3,4),true,(82661/250000)⟩, ⟨areaIndex (1,5,8),true,(291161/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(281911/1000000)⟩, ⟨areaIndex (1,5,8),false,(744221/1000000)⟩, ⟨areaIndex (0,4,9),true,(358689/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(156463/1000000)⟩, ⟨areaIndex (0,4,8),true,(142837/1000000)⟩, ⟨areaIndex (5,7,8),true,(47241/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[25],⟨areaIndex (1,2,5),true,(10489/100000)⟩⟩, .regular ⟨.polynomial 26,[35],⟨areaIndex (3,4,5),false,(300667/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(167339/250000)⟩⟩, .regular ⟨.polynomial 27,[31],⟨areaIndex (2,3,4),false,(138547/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[157, 27, 199, 44, 203, 25, 166],⟨areaIndex (3,7,8),true,(5033/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[157, 50, 200, 208, 202, 33, 165],⟨areaIndex (4,5,7),true,(7607/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[157, 24, 16, 205, 201, 49, 6],⟨areaIndex (7,8,9),true,(58297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[157, 172, 55, 206, 38, 184, 10],⟨areaIndex (2,8,9),true,(2316/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[156, 10, 191, 32, 214, 38, 205],⟨areaIndex (0,5,7),true,(120419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[157, 27, 15, 30, 215, 39, 206],⟨areaIndex (0,5,8),true,(176117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[157, 175, 15, 31, 9, 127],⟨areaIndex (2,5,8),false,(41991/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[40, 23, 191, 194, 48, 32],⟨areaIndex (1,3,7),true,(13673/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(13673/100000)⟩, ⟨areaIndex (2,5,8),false,(41991/62500)⟩, ⟨areaIndex (0,5,8),true,(176117/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(120419/1000000)⟩, ⟨areaIndex (2,8,9),true,(2316/15625)⟩, ⟨areaIndex (7,8,9),true,(58297/500000)⟩,
   ⟨areaIndex (4,5,7),true,(7607/62500)⟩, ⟨areaIndex (3,7,8),true,(5033/50000)⟩, ⟨areaIndex (2,3,4),false,(138547/200000)⟩,
   ⟨areaIndex (2,4,5),false,(167339/250000)⟩, ⟨areaIndex (3,4,5),false,(300667/1000000)⟩, ⟨areaIndex (1,2,5),true,(10489/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[41, 24, 192, 195, 202, 39, 4],⟨areaIndex (2,7,9),true,(140061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[159, 170, 51, 19, 50, 180],⟨areaIndex (3,4,8),true,(25509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[21, 25, 194, 31, 39, 48, 33],⟨areaIndex (2,3,7),true,(91747/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[22, 26, 195, 32, 37, 35, 177],⟨areaIndex (3,7,9),true,(96441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[133, 17, 188, 1, 133],⟨areaIndex (3,5,7),false,(315253/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 11, 189, 192, 13, 15],⟨areaIndex (3,4,7),false,(542013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 29, 189, 190, 227, 224, 50],⟨areaIndex (0,1,7),true,(61369/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 31, 14, 5, 56, 7],⟨areaIndex (1,3,8),true,(4863/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 32, 15, 6, 42, 55, 43],⟨areaIndex (1,8,9),true,(114243/500000)⟩⟩, .regular ⟨.polynomial 28,[201, 16],⟨areaIndex (1,3,4),true,(70051/100000)⟩⟩,
   .regular ⟨.polynomial 29,[202, 17],⟨areaIndex (1,3,5),true,(70051/100000)⟩⟩, .regular ⟨.polynomial 30,[203, 16],⟨areaIndex (1,4,9),true,(179111/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(179111/250000)⟩, ⟨areaIndex (1,3,5),true,(70051/100000)⟩, ⟨areaIndex (1,3,4),true,(70051/100000)⟩,
   ⟨areaIndex (1,8,9),true,(114243/500000)⟩, ⟨areaIndex (1,3,8),true,(4863/31250)⟩, ⟨areaIndex (0,1,7),true,(61369/500000)⟩,
   ⟨areaIndex (3,4,7),false,(542013/1000000)⟩, ⟨areaIndex (3,5,7),false,(315253/500000)⟩, ⟨areaIndex (3,7,9),true,(96441/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(91747/500000)⟩, ⟨areaIndex (3,4,8),true,(25509/250000)⟩, ⟨areaIndex (2,7,9),true,(140061/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[195, 19],⟨areaIndex (2,3,5),true,(70051/100000)⟩⟩, .regular ⟨.polynomial 32,[6, 40, 13],⟨areaIndex (0,1,3),true,(357559/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 222, 206],⟨areaIndex (0,1,8),true,(154369/500000)⟩⟩, .regular ⟨.polynomial 34,[230, 222, 14],⟨areaIndex (0,2,9),true,(326061/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[227, 18, 193],⟨areaIndex (0,3,5),true,(362117/1000000)⟩⟩, .regular ⟨.polynomial 36,[175, 8, 186],⟨areaIndex (1,4,8),false,(114571/200000)⟩⟩,
   .regular ⟨.polynomial 37,[205, 202, 24],⟨areaIndex (2,4,5),true,(4808/15625)⟩⟩, .regular ⟨.polynomial 38,[205, 23, 188],⟨areaIndex (2,4,9),true,(20889/62500)⟩⟩,
   .regular ⟨.polynomial 39,[197, 27, 43],⟨areaIndex (3,5,7),true,(144071/500000)⟩⟩, .regular ⟨.polynomial 4,[227, 55, 223, 11, 179],⟨areaIndex (1,2,3),true,(26591/250000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 214, 14, 217, 4],⟨areaIndex (1,3,7),true,(138987/1000000)⟩⟩, .regular ⟨.polynomial 6,[218, 14, 11, 215, 5],⟨areaIndex (1,7,9),true,(38351/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(38351/250000)⟩, ⟨areaIndex (1,3,7),true,(138987/1000000)⟩, ⟨areaIndex (1,2,3),true,(26591/250000)⟩,
   ⟨areaIndex (3,5,7),true,(144071/500000)⟩, ⟨areaIndex (2,4,9),true,(20889/62500)⟩, ⟨areaIndex (2,4,5),true,(4808/15625)⟩,
   ⟨areaIndex (1,4,8),false,(114571/200000)⟩, ⟨areaIndex (0,3,5),true,(362117/1000000)⟩, ⟨areaIndex (0,2,9),true,(326061/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(154369/500000)⟩, ⟨areaIndex (0,1,3),true,(357559/1000000)⟩, ⟨areaIndex (2,3,5),true,(70051/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[2, 203, 14, 213, 32],⟨areaIndex (1,3,9),true,(108323/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 32, 2, 23, 19],⟨areaIndex (1,3,8),true,(7813/50000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 205, 215, 207, 34],⟨areaIndex (3,5,9),true,(106529/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 34, 24, 204, 22],⟨areaIndex (2,3,8),true,(138901/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 197, 46, 207, 186],⟨areaIndex (3,4,8),true,(102159/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 8, 18, 213, 158],⟨areaIndex (1,5,7),true,(105149/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 237, 209, 23, 5, 56, 188],⟨areaIndex (0,3,7),true,(24703/250000)⟩⟩, .regular ⟨.polynomial 53,[227, 238, 203, 24, 19, 34, 188],⟨areaIndex (0,4,7),true,(27581/250000)⟩⟩,
   .regular ⟨.polynomial 49,[211, 17, 20, 243, 7, 54, 192],⟨areaIndex (0,8,9),true,(61953/500000)⟩⟩, .regular ⟨.polynomial 54,[228, 0, 225, 53, 51, 240, 198],⟨areaIndex (4,7,8),true,(9769/100000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 220, 41, 15, 211, 221, 42],⟨areaIndex (5,7,8),true,(95881/1000000)⟩⟩, .regular ⟨.polynomial 50,[21, 208, 18, 53, 253, 6, 194],⟨areaIndex (0,4,8),true,(5851/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(5851/40000)⟩, ⟨areaIndex (5,7,8),true,(95881/1000000)⟩, ⟨areaIndex (4,7,8),true,(9769/100000)⟩,
   ⟨areaIndex (0,8,9),true,(61953/500000)⟩, ⟨areaIndex (0,4,7),true,(27581/250000)⟩, ⟨areaIndex (0,3,7),true,(24703/250000)⟩,
   ⟨areaIndex (1,5,7),true,(105149/1000000)⟩, ⟨areaIndex (3,4,8),true,(102159/1000000)⟩, ⟨areaIndex (2,3,8),true,(138901/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(106529/1000000)⟩, ⟨areaIndex (1,3,8),true,(7813/50000)⟩, ⟨areaIndex (1,3,9),true,(108323/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[25, 243, 19, 12, 254, 32, 203],⟨areaIndex (5,7,9),true,(15907/100000)⟩⟩, .regular ⟨.polynomial 51,[1, 4, 206],⟨areaIndex (0,4,9),true,(363181/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[197, 12, 215],⟨areaIndex (1,5,8),false,(370457/500000)⟩⟩, .regular ⟨.polynomial 56,[234, 231, 5],⟨areaIndex (1,4,8),true,(28369/100000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 232, 5],⟨areaIndex (1,5,8),true,(29403/100000)⟩⟩, .regular ⟨.polynomial 52,[13, 227, 12],⟨areaIndex (2,3,4),true,(16703/50000)⟩⟩,
   .regular ⟨.polynomial 23,[226, 41, 5],⟨areaIndex (2,5,9),true,(392131/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 50, 9],⟨areaIndex (3,4,7),true,(300509/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[221, 51, 9],⟨areaIndex (3,5,7),true,(289541/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 214, 50],⟨areaIndex (4,7,9),true,(76821/250000)⟩⟩,
   .regular ⟨.polynomial 25,[24],⟨areaIndex (1,2,5),true,(26591/250000)⟩⟩, .regular ⟨.polynomial 26,[34],⟨areaIndex (3,4,5),false,(29949/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(29949/100000)⟩, ⟨areaIndex (1,2,5),true,(26591/250000)⟩, ⟨areaIndex (4,7,9),true,(76821/250000)⟩,
   ⟨areaIndex (3,5,7),true,(289541/1000000)⟩, ⟨areaIndex (3,4,7),true,(300509/1000000)⟩, ⟨areaIndex (2,5,9),true,(392131/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(16703/50000)⟩, ⟨areaIndex (1,5,8),true,(29403/100000)⟩, ⟨areaIndex (1,4,8),true,(28369/100000)⟩,
   ⟨areaIndex (1,5,8),false,(370457/500000)⟩, ⟨areaIndex (0,4,9),true,(363181/1000000)⟩, ⟨areaIndex (5,7,9),true,(15907/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(33297/50000)⟩⟩, .regular ⟨.polynomial 27,[30],⟨areaIndex (2,3,4),false,(10817/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[215, 26, 257, 43, 261, 24, 224],⟨areaIndex (3,7,8),true,(101083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[215, 50, 258, 266, 260, 32, 223],⟨areaIndex (4,5,7),true,(30443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[215, 23, 16, 263, 259, 48, 6],⟨areaIndex (7,8,9),true,(29267/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[215, 230, 55, 264, 37, 242, 10],⟨areaIndex (2,8,9),true,(14923/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[214, 10, 249, 31, 272, 37, 263],⟨areaIndex (0,5,7),true,(15123/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[215, 26, 15, 29, 273, 38, 264],⟨areaIndex (0,5,8),true,(35673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[215, 233, 15, 30, 9, 185],⟨areaIndex (2,5,8),false,(41793/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[39, 23, 249, 252, 47, 31],⟨areaIndex (1,3,7),true,(34773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 24, 250, 253, 260, 38, 4],⟨areaIndex (2,7,9),true,(14129/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[217, 228, 50, 19, 49, 238],⟨areaIndex (3,4,8),true,(12793/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(12793/125000)⟩, ⟨areaIndex (2,7,9),true,(14129/100000)⟩, ⟨areaIndex (1,3,7),true,(34773/250000)⟩,
   ⟨areaIndex (2,5,8),false,(41793/62500)⟩, ⟨areaIndex (0,5,8),true,(35673/200000)⟩, ⟨areaIndex (0,5,7),true,(15123/125000)⟩,
   ⟨areaIndex (2,8,9),true,(14923/100000)⟩, ⟨areaIndex (7,8,9),true,(29267/250000)⟩, ⟨areaIndex (4,5,7),true,(30443/250000)⟩,
   ⟨areaIndex (3,7,8),true,(101083/1000000)⟩, ⟨areaIndex (2,3,4),false,(10817/15625)⟩, ⟨areaIndex (2,4,5),false,(33297/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[21, 25, 252, 30, 38, 47, 32],⟨areaIndex (2,3,7),true,(185559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[22, 26, 253, 31, 36, 34, 235],⟨areaIndex (3,7,9),true,(96681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[191, 17, 246, 1, 191],⟨areaIndex (3,5,7),false,(628441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 11, 247, 250, 13, 15],⟨areaIndex (3,4,7),false,(270377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 29, 247, 248, 285, 282, 49],⟨areaIndex (0,1,7),true,(30751/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 31, 14, 5, 55, 7],⟨areaIndex (1,3,8),true,(15727/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 32, 15, 6, 41, 54, 42],⟨areaIndex (1,8,9),true,(230531/1000000)⟩⟩, .regular ⟨.polynomial 28,[259, 16],⟨areaIndex (1,3,4),true,(700933/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[260, 17],⟨areaIndex (1,3,5),true,(700933/1000000)⟩⟩, .regular ⟨.polynomial 30,[261, 16],⟨areaIndex (1,4,9),true,(358459/500000)⟩⟩,
   .regular ⟨.polynomial 31,[253, 19],⟨areaIndex (2,3,5),true,(700933/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 40, 13],⟨areaIndex (0,1,3),true,(90227/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(90227/250000)⟩, ⟨areaIndex (2,3,5),true,(700933/1000000)⟩, ⟨areaIndex (1,4,9),true,(358459/500000)⟩,
   ⟨areaIndex (1,3,5),true,(700933/1000000)⟩, ⟨areaIndex (1,3,4),true,(700933/1000000)⟩, ⟨areaIndex (1,8,9),true,(230531/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(15727/100000)⟩, ⟨areaIndex (0,1,7),true,(30751/250000)⟩, ⟨areaIndex (3,4,7),false,(270377/500000)⟩,
   ⟨areaIndex (3,5,7),false,(628441/1000000)⟩, ⟨areaIndex (3,7,9),true,(96681/1000000)⟩, ⟨areaIndex (2,3,7),true,(185559/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[7, 280, 264],⟨areaIndex (0,1,8),true,(77251/250000)⟩⟩, .regular ⟨.polynomial 34,[288, 280, 14],⟨areaIndex (0,2,9),true,(32729/100000)⟩⟩,
   .regular ⟨.polynomial 35,[285, 18, 251],⟨areaIndex (0,3,5),true,(72873/200000)⟩⟩, .regular ⟨.polynomial 36,[233, 8, 244],⟨areaIndex (1,4,8),false,(57081/100000)⟩⟩,
   .regular ⟨.polynomial 37,[263, 260, 24],⟨areaIndex (2,4,5),true,(76943/250000)⟩⟩, .regular ⟨.polynomial 38,[263, 23, 246],⟨areaIndex (2,4,9),true,(33523/100000)⟩⟩,
   .regular ⟨.polynomial 39,[255, 27, 43],⟨areaIndex (3,5,7),true,(72491/250000)⟩⟩, .regular ⟨.polynomial 4,[285, 54, 281, 11, 237],⟨areaIndex (1,2,3),true,(2667/25000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 272, 14, 275, 4],⟨areaIndex (1,3,7),true,(139823/1000000)⟩⟩, .regular ⟨.polynomial 6,[276, 14, 11, 273, 5],⟨areaIndex (1,7,9),true,(38591/250000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 261, 14, 271, 32],⟨areaIndex (1,3,9),true,(27123/250000)⟩⟩, .regular ⟨.polynomial 43,[15, 32, 2, 23, 19],⟨areaIndex (1,3,8),true,(9843/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(9843/62500)⟩, ⟨areaIndex (1,3,9),true,(27123/250000)⟩, ⟨areaIndex (1,7,9),true,(38591/250000)⟩,
   ⟨areaIndex (1,3,7),true,(139823/1000000)⟩, ⟨areaIndex (1,2,3),true,(2667/25000)⟩, ⟨areaIndex (3,5,7),true,(72491/250000)⟩,
   ⟨areaIndex (2,4,9),true,(33523/100000)⟩, ⟨areaIndex (2,4,5),true,(76943/250000)⟩, ⟨areaIndex (1,4,8),false,(57081/100000)⟩,
   ⟨areaIndex (0,3,5),true,(72873/200000)⟩, ⟨areaIndex (0,2,9),true,(32729/100000)⟩, ⟨areaIndex (0,1,8),true,(77251/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[13, 263, 273, 265, 34],⟨areaIndex (3,5,9),true,(53327/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 34, 24, 262, 22],⟨areaIndex (2,3,8),true,(140203/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 255, 46, 265, 244],⟨areaIndex (3,4,8),true,(25597/250000)⟩⟩, .regular ⟨.polynomial 9,[40, 8, 18, 271, 216],⟨areaIndex (1,5,7),true,(52937/500000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 295, 267, 23, 5, 56, 246],⟨areaIndex (0,3,7),true,(49531/500000)⟩⟩, .regular ⟨.polynomial 53,[285, 296, 261, 24, 19, 34, 246],⟨areaIndex (0,4,7),true,(13853/125000)⟩⟩,
   .regular ⟨.polynomial 49,[269, 17, 20, 301, 7, 54, 250],⟨areaIndex (0,8,9),true,(124427/1000000)⟩⟩, .regular ⟨.polynomial 54,[286, 0, 283, 53, 51, 298, 256],⟨areaIndex (4,7,8),true,(49279/500000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 278, 41, 15, 269, 279, 42],⟨areaIndex (5,7,8),true,(1506/15625)⟩⟩, .regular ⟨.polynomial 50,[21, 266, 18, 53, 311, 6, 252],⟨areaIndex (0,4,8),true,(73953/500000)⟩⟩,
   .regular ⟨.polynomial 16,[25, 301, 19, 12, 312, 32, 261],⟨areaIndex (5,7,9),true,(79999/500000)⟩⟩, .regular ⟨.polynomial 51,[1, 4, 264],⟨areaIndex (0,4,9),true,(365333/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(365333/1000000)⟩, ⟨areaIndex (5,7,9),true,(79999/500000)⟩, ⟨areaIndex (0,4,8),true,(73953/500000)⟩,
   ⟨areaIndex (5,7,8),true,(1506/15625)⟩, ⟨areaIndex (4,7,8),true,(49279/500000)⟩, ⟨areaIndex (0,8,9),true,(124427/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(13853/125000)⟩, ⟨areaIndex (0,3,7),true,(49531/500000)⟩, ⟨areaIndex (1,5,7),true,(52937/500000)⟩,
   ⟨areaIndex (3,4,8),true,(25597/250000)⟩, ⟨areaIndex (2,3,8),true,(140203/1000000)⟩, ⟨areaIndex (3,5,9),true,(53327/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[255, 12, 273],⟨areaIndex (1,5,8),false,(369843/500000)⟩⟩, .regular ⟨.polynomial 56,[292, 289, 5],⟨areaIndex (1,4,8),true,(142279/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 290, 5],⟨areaIndex (1,5,8),true,(147629/500000)⟩⟩, .regular ⟨.polynomial 52,[13, 285, 12],⟨areaIndex (2,3,4),true,(335591/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[284, 41, 5],⟨areaIndex (2,5,9),true,(24643/62500)⟩⟩, .regular ⟨.polynomial 24,[14, 50, 9],⟨areaIndex (3,4,7),true,(302029/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[279, 51, 9],⟨areaIndex (3,5,7),true,(290467/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 272, 50],⟨areaIndex (4,7,9),true,(154313/500000)⟩⟩,
   .regular ⟨.polynomial 25,[24],⟨areaIndex (1,2,5),true,(2667/25000)⟩⟩, .regular ⟨.polynomial 26,[34],⟨areaIndex (3,4,5),false,(299067/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(664409/1000000)⟩⟩, .regular ⟨.polynomial 27,[30],⟨areaIndex (2,3,4),false,(173057/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(173057/250000)⟩, ⟨areaIndex (2,4,5),false,(664409/1000000)⟩, ⟨areaIndex (3,4,5),false,(299067/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(2667/25000)⟩, ⟨areaIndex (4,7,9),true,(154313/500000)⟩, ⟨areaIndex (3,5,7),true,(290467/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(302029/1000000)⟩, ⟨areaIndex (2,5,9),true,(24643/62500)⟩, ⟨areaIndex (2,3,4),true,(335591/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(147629/500000)⟩, ⟨areaIndex (1,4,8),true,(142279/500000)⟩, ⟨areaIndex (1,5,8),false,(369843/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[273, 26, 315, 43, 319, 24, 282],⟨areaIndex (3,7,8),true,(2531/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[273, 50, 316, 324, 318, 32, 281],⟨areaIndex (4,5,7),true,(6089/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[273, 23, 16, 321, 317, 48, 6],⟨areaIndex (7,8,9),true,(117263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[273, 288, 55, 322, 37, 300, 10],⟨areaIndex (2,8,9),true,(37397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[272, 10, 307, 31, 330, 37, 321],⟨areaIndex (0,5,7),true,(60609/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[273, 26, 15, 29, 331, 38, 322],⟨areaIndex (0,5,8),true,(179341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[273, 291, 15, 30, 9, 243],⟨areaIndex (2,5,8),false,(333767/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[39, 23, 307, 310, 47, 31],⟨areaIndex (1,3,7),true,(139859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 24, 308, 311, 318, 38, 4],⟨areaIndex (2,7,9),true,(28337/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[275, 286, 50, 19, 49, 296],⟨areaIndex (3,4,8),true,(51239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[21, 25, 310, 30, 38, 47, 32],⟨areaIndex (2,3,7),true,(186193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[22, 26, 311, 31, 36, 34, 293],⟨areaIndex (3,7,9),true,(19347/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(19347/200000)⟩, ⟨areaIndex (2,3,7),true,(186193/1000000)⟩, ⟨areaIndex (3,4,8),true,(51239/500000)⟩,
   ⟨areaIndex (2,7,9),true,(28337/200000)⟩, ⟨areaIndex (1,3,7),true,(139859/1000000)⟩, ⟨areaIndex (2,5,8),false,(333767/500000)⟩,
   ⟨areaIndex (0,5,8),true,(179341/1000000)⟩, ⟨areaIndex (0,5,7),true,(60609/500000)⟩, ⟨areaIndex (2,8,9),true,(37397/250000)⟩,
   ⟨areaIndex (7,8,9),true,(117263/1000000)⟩, ⟨areaIndex (4,5,7),true,(6089/50000)⟩, ⟨areaIndex (3,7,8),true,(2531/25000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[249, 17, 304, 1, 249],⟨areaIndex (3,5,7),false,(627807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 11, 305, 308, 13, 15],⟨areaIndex (3,4,7),false,(270151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 29, 305, 306, 343, 340, 49],⟨areaIndex (0,1,7),true,(123093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 31, 14, 5, 55, 7],⟨areaIndex (1,3,8),true,(31573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 32, 15, 6, 41, 54, 42],⟨areaIndex (1,8,9),true,(231197/1000000)⟩⟩, .regular ⟨.polynomial 28,[317, 16],⟨areaIndex (1,3,4),true,(70109/100000)⟩⟩,
   .regular ⟨.polynomial 29,[318, 17],⟨areaIndex (1,3,5),true,(70109/100000)⟩⟩, .regular ⟨.polynomial 30,[319, 16],⟨areaIndex (1,4,9),true,(717113/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[311, 19],⟨areaIndex (2,3,5),true,(70109/100000)⟩⟩, .regular ⟨.polynomial 32,[6, 40, 13],⟨areaIndex (0,1,3),true,(181007/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 338, 322],⟨areaIndex (0,1,8),true,(309093/1000000)⟩⟩, .regular ⟨.polynomial 35,[342, 17, 308],⟨areaIndex (0,3,5),true,(365341/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(365341/1000000)⟩, ⟨areaIndex (0,1,8),true,(309093/1000000)⟩, ⟨areaIndex (0,1,3),true,(181007/500000)⟩,
   ⟨areaIndex (2,3,5),true,(70109/100000)⟩, ⟨areaIndex (1,4,9),true,(717113/1000000)⟩, ⟨areaIndex (1,3,5),true,(70109/100000)⟩,
   ⟨areaIndex (1,3,4),true,(70109/100000)⟩, ⟨areaIndex (1,8,9),true,(231197/1000000)⟩, ⟨areaIndex (1,3,8),true,(31573/200000)⟩,
   ⟨areaIndex (0,1,7),true,(123093/1000000)⟩, ⟨areaIndex (3,4,7),false,(270151/500000)⟩, ⟨areaIndex (3,5,7),false,(627807/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[290, 7, 301],⟨areaIndex (1,4,8),false,(17817/31250)⟩⟩, .regular ⟨.polynomial 37,[320, 317, 23],⟨areaIndex (2,4,5),true,(15389/50000)⟩⟩,
   .regular ⟨.polynomial 39,[311, 25, 41],⟨areaIndex (3,5,7),true,(4541/15625)⟩⟩, .regular ⟨.polynomial 4,[341, 52, 337, 9, 293],⟨areaIndex (1,2,3),true,(106749/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 328, 12, 331, 3],⟨areaIndex (1,3,7),true,(140109/1000000)⟩⟩, .regular ⟨.polynomial 6,[332, 12, 9, 329, 4],⟨areaIndex (1,7,9),true,(30937/200000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 317, 12, 327, 30],⟨areaIndex (1,3,9),true,(27133/250000)⟩⟩, .regular ⟨.polynomial 43,[13, 30, 2, 21, 17],⟨areaIndex (1,3,8),true,(78971/500000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 319, 329, 321, 32],⟨areaIndex (3,5,9),true,(21337/200000)⟩⟩, .regular ⟨.polynomial 45,[12, 32, 22, 318, 20],⟨areaIndex (2,3,8),true,(140639/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 311, 44, 321, 300],⟨areaIndex (3,4,8),true,(51247/500000)⟩⟩, .regular ⟨.polynomial 9,[38, 8, 16, 327, 272],⟨areaIndex (1,5,7),true,(106069/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(106069/1000000)⟩, ⟨areaIndex (3,4,8),true,(51247/500000)⟩, ⟨areaIndex (2,3,8),true,(140639/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(21337/200000)⟩, ⟨areaIndex (1,3,8),true,(78971/500000)⟩, ⟨areaIndex (1,3,9),true,(27133/250000)⟩,
   ⟨areaIndex (1,7,9),true,(30937/200000)⟩, ⟨areaIndex (1,3,7),true,(140109/1000000)⟩, ⟨areaIndex (1,2,3),true,(106749/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4541/15625)⟩, ⟨areaIndex (2,4,5),true,(15389/50000)⟩, ⟨areaIndex (1,4,8),false,(17817/31250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 48,[18, 351, 323, 21, 5, 54, 302],⟨areaIndex (0,3,7),true,(99153/1000000)⟩⟩, .regular ⟨.polynomial 53,[341, 352, 317, 22, 17, 32, 302],⟨areaIndex (0,4,7),true,(111029/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[325, 15, 18, 357, 7, 52, 306],⟨areaIndex (0,8,9),true,(124661/1000000)⟩⟩, .regular ⟨.polynomial 54,[342, 0, 339, 51, 49, 354, 312],⟨areaIndex (4,7,8),true,(98973/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 334, 39, 14, 325, 335, 40],⟨areaIndex (5,7,8),true,(12069/125000)⟩⟩, .regular ⟨.polynomial 50,[19, 322, 17, 51, 367, 6, 308],⟨areaIndex (0,4,8),true,(7431/50000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 3, 319],⟨areaIndex (0,4,9),true,(366281/1000000)⟩⟩, .regular ⟨.polynomial 20,[310, 11, 328],⟨areaIndex (1,5,8),false,(23101/31250)⟩⟩,
   .regular ⟨.polynomial 56,[347, 344, 4],⟨areaIndex (1,4,8),true,(284973/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 345, 4],⟨areaIndex (1,5,8),true,(295621/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 340, 11],⟨areaIndex (2,3,4),true,(336133/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 46, 7],⟨areaIndex (3,4,7),true,(302707/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(302707/1000000)⟩, ⟨areaIndex (2,3,4),true,(336133/1000000)⟩, ⟨areaIndex (1,5,8),true,(295621/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(284973/1000000)⟩, ⟨areaIndex (1,5,8),false,(23101/31250)⟩, ⟨areaIndex (0,4,9),true,(366281/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(7431/50000)⟩, ⟨areaIndex (5,7,8),true,(12069/125000)⟩, ⟨areaIndex (4,7,8),true,(98973/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(124661/1000000)⟩, ⟨areaIndex (0,4,7),true,(111029/1000000)⟩, ⟨areaIndex (0,3,7),true,(99153/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[333, 47, 7],⟨areaIndex (3,5,7),true,(36349/125000)⟩⟩, .regular ⟨.polynomial 58,[9, 326, 46],⟨areaIndex (4,7,9),true,(77309/250000)⟩⟩,
   .regular ⟨.polynomial 25,[22],⟨areaIndex (1,2,5),true,(106749/1000000)⟩⟩, .regular ⟨.polynomial 26,[30],⟨areaIndex (3,4,5),false,(29891/100000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(663867/1000000)⟩⟩, .regular ⟨.polynomial 27,[27],⟨areaIndex (2,3,4),false,(34611/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[327, 24, 369, 39, 373, 22, 336],⟨areaIndex (3,7,8),true,(50649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[327, 46, 370, 378, 372, 29, 335],⟨areaIndex (4,5,7),true,(121781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[327, 21, 14, 375, 371, 44, 6],⟨areaIndex (7,8,9),true,(117343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[325, 9, 360, 28, 383, 33, 374],⟨areaIndex (0,5,7),true,(121319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[326, 23, 13, 26, 384, 34, 375],⟨areaIndex (0,5,8),true,(89889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[326, 344, 13, 27, 8, 296],⟨areaIndex (2,5,8),false,(667111/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(667111/1000000)⟩, ⟨areaIndex (0,5,8),true,(89889/500000)⟩, ⟨areaIndex (0,5,7),true,(121319/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(117343/1000000)⟩, ⟨areaIndex (4,5,7),true,(121781/1000000)⟩, ⟨areaIndex (3,7,8),true,(50649/500000)⟩,
   ⟨areaIndex (2,3,4),false,(34611/50000)⟩, ⟨areaIndex (2,4,5),false,(663867/1000000)⟩, ⟨areaIndex (3,4,5),false,(29891/100000)⟩,
   ⟨areaIndex (1,2,5),true,(106749/1000000)⟩, ⟨areaIndex (4,7,9),true,(77309/250000)⟩, ⟨areaIndex (3,5,7),true,(36349/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[35, 20, 360, 363, 42, 28],⟨areaIndex (1,3,7),true,(70061/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[327, 338, 44, 16, 43, 348],⟨areaIndex (3,4,8),true,(102537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 21, 362, 26, 34, 41, 28],⟨areaIndex (2,3,7),true,(186383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[19, 22, 363, 27, 32, 30, 345],⟨areaIndex (3,7,9),true,(387/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[301, 15, 356, 1, 301],⟨areaIndex (3,5,7),false,(627617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 357, 360, 11, 13],⟨areaIndex (3,4,7),false,(10803/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 25, 357, 358, 395, 392, 43],⟨areaIndex (0,1,7),true,(30781/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 27, 12, 5, 49, 6],⟨areaIndex (1,3,8),true,(158079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 28, 13, 6, 37, 48, 38],⟨areaIndex (1,8,9),true,(3616/15625)⟩⟩, .regular ⟨.polynomial 28,[369, 14],⟨areaIndex (1,3,4),true,(175287/250000)⟩⟩,
   .regular ⟨.polynomial 29,[370, 15],⟨areaIndex (1,3,5),true,(175287/250000)⟩⟩, .regular ⟨.polynomial 30,[371, 14],⟨areaIndex (1,4,9),true,(717193/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(717193/1000000)⟩, ⟨areaIndex (1,3,5),true,(175287/250000)⟩, ⟨areaIndex (1,3,4),true,(175287/250000)⟩,
   ⟨areaIndex (1,8,9),true,(3616/15625)⟩, ⟨areaIndex (1,3,8),true,(158079/1000000)⟩, ⟨areaIndex (0,1,7),true,(30781/250000)⟩,
   ⟨areaIndex (3,4,7),false,(10803/20000)⟩, ⟨areaIndex (3,5,7),false,(627617/1000000)⟩, ⟨areaIndex (3,7,9),true,(387/4000)⟩,
   ⟨areaIndex (2,3,7),true,(186383/1000000)⟩, ⟨areaIndex (3,4,8),true,(102537/1000000)⟩, ⟨areaIndex (1,3,7),true,(70061/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 31,[363, 17],⟨areaIndex (2,3,5),true,(175287/250000)⟩⟩, .regular ⟨.polynomial 32,[6, 36, 12],⟨areaIndex (0,1,3),true,(362399/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 390, 374],⟨areaIndex (0,1,8),true,(77281/250000)⟩⟩, .regular ⟨.polynomial 35,[394, 16, 360],⟨areaIndex (0,3,5),true,(182889/500000)⟩⟩,
   .regular ⟨.polynomial 36,[342, 7, 353],⟨areaIndex (1,4,8),false,(569917/1000000)⟩⟩, .regular ⟨.polynomial 37,[372, 369, 21],⟨areaIndex (2,4,5),true,(307781/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[363, 23, 37],⟨areaIndex (3,5,7),true,(5817/20000)⟩⟩, .regular ⟨.polynomial 4,[393, 48, 389, 9, 345],⟨areaIndex (1,2,3),true,(6673/62500)⟩⟩,
   .regular ⟨.polynomial 41,[10, 380, 12, 383, 3],⟨areaIndex (1,3,7),true,(14021/100000)⟩⟩, .regular ⟨.polynomial 6,[384, 12, 9, 381, 4],⟨areaIndex (1,7,9),true,(38699/250000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 369, 12, 379, 28],⟨areaIndex (1,3,9),true,(108543/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 28, 2, 21, 17],⟨areaIndex (1,3,8),true,(158107/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(158107/1000000)⟩, ⟨areaIndex (1,3,9),true,(108543/1000000)⟩, ⟨areaIndex (1,7,9),true,(38699/250000)⟩,
   ⟨areaIndex (1,3,7),true,(14021/100000)⟩, ⟨areaIndex (1,2,3),true,(6673/62500)⟩, ⟨areaIndex (3,5,7),true,(5817/20000)⟩,
   ⟨areaIndex (2,4,5),true,(307781/1000000)⟩, ⟨areaIndex (1,4,8),false,(569917/1000000)⟩, ⟨areaIndex (0,3,5),true,(182889/500000)⟩,
   ⟨areaIndex (0,1,8),true,(77281/250000)⟩, ⟨areaIndex (0,1,3),true,(362399/1000000)⟩, ⟨areaIndex (2,3,5),true,(175287/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 44,[11, 371, 381, 373, 30],⟨areaIndex (3,5,9),true,(53347/500000)⟩⟩, .regular ⟨.polynomial 45,[12, 30, 22, 370, 20],⟨areaIndex (2,3,8),true,(8799/62500)⟩⟩,
   .regular ⟨.polynomial 8,[16, 363, 41, 373, 352],⟨areaIndex (3,4,8),true,(102543/1000000)⟩⟩, .regular ⟨.polynomial 9,[36, 8, 16, 379, 324],⟨areaIndex (1,5,7),true,(26531/250000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 403, 375, 21, 5, 50, 354],⟨areaIndex (0,3,7),true,(24797/250000)⟩⟩, .regular ⟨.polynomial 53,[393, 404, 369, 22, 17, 31, 354],⟨areaIndex (0,4,7),true,(27779/250000)⟩⟩,
   .regular ⟨.polynomial 49,[377, 15, 18, 409, 7, 48, 358],⟨areaIndex (0,8,9),true,(124761/1000000)⟩⟩, .regular ⟨.polynomial 54,[394, 0, 391, 48, 46, 406, 364],⟨areaIndex (4,7,8),true,(2479/25000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 386, 37, 14, 377, 387, 38],⟨areaIndex (5,7,8),true,(9661/100000)⟩⟩, .regular ⟨.polynomial 50,[19, 374, 17, 48, 419, 6, 360],⟨areaIndex (0,4,8),true,(148939/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 3, 371],⟨areaIndex (0,4,9),true,(3667/10000)⟩⟩, .regular ⟨.polynomial 20,[362, 11, 380],⟨areaIndex (1,5,8),false,(739067/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(739067/1000000)⟩, ⟨areaIndex (0,4,9),true,(3667/10000)⟩, ⟨areaIndex (0,4,8),true,(148939/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(9661/100000)⟩, ⟨areaIndex (4,7,8),true,(2479/25000)⟩, ⟨areaIndex (0,8,9),true,(124761/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(27779/250000)⟩, ⟨areaIndex (0,3,7),true,(24797/250000)⟩, ⟨areaIndex (1,5,7),true,(26531/250000)⟩,
   ⟨areaIndex (3,4,8),true,(102543/1000000)⟩, ⟨areaIndex (2,3,8),true,(8799/62500)⟩, ⟨areaIndex (3,5,9),true,(53347/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 56,[399, 396, 4],⟨areaIndex (1,4,8),true,(7129/25000)⟩⟩, .regular ⟨.polynomial 22,[9, 397, 4],⟨areaIndex (1,5,8),true,(147867/500000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 392, 11],⟨areaIndex (2,3,4),true,(336327/1000000)⟩⟩, .regular ⟨.polynomial 57,[384, 44, 6],⟨areaIndex (3,5,7),true,(72727/250000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 377, 43],⟨areaIndex (4,7,9),true,(309503/1000000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (1,2,5),true,(6673/62500)⟩⟩,
   .regular ⟨.polynomial 26,[29],⟨areaIndex (3,4,5),false,(74713/250000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(663673/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[26],⟨areaIndex (2,3,4),false,(692219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[378, 23, 420, 38, 424, 21, 387],⟨areaIndex (3,7,8),true,(101319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[377, 19, 12, 425, 421, 42, 5],⟨areaIndex (7,8,9),true,(1834/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[375, 20, 10, 23, 433, 31, 424],⟨areaIndex (0,5,8),true,(7199/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(7199/40000)⟩, ⟨areaIndex (7,8,9),true,(1834/15625)⟩, ⟨areaIndex (3,7,8),true,(101319/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(692219/1000000)⟩, ⟨areaIndex (2,4,5),false,(663673/1000000)⟩, ⟨areaIndex (3,4,5),false,(74713/250000)⟩,
   ⟨areaIndex (1,2,5),true,(6673/62500)⟩, ⟨areaIndex (4,7,9),true,(309503/1000000)⟩, ⟨areaIndex (3,5,7),true,(72727/250000)⟩,
   ⟨areaIndex (2,3,4),true,(336327/1000000)⟩, ⟨areaIndex (1,5,8),true,(147867/500000)⟩, ⟨areaIndex (1,4,8),true,(7129/25000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[375, 393, 10, 24, 6, 345],⟨areaIndex (2,5,8),false,(333479/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[32, 17, 409, 412, 39, 25],⟨areaIndex (1,3,7),true,(70107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[376, 387, 41, 13, 40, 397],⟨areaIndex (3,4,8),true,(102563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 18, 411, 23, 31, 38, 25],⟨areaIndex (2,3,7),true,(37289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[16, 19, 412, 24, 29, 27, 394],⟨areaIndex (3,7,9),true,(48377/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[350, 13, 405, 1, 350],⟨areaIndex (3,5,7),false,(125511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 58, 406, 409, 9, 11],⟨areaIndex (3,4,7),false,(540097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 22, 406, 407, 444, 441, 40],⟨areaIndex (0,1,7),true,(1924/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 24, 10, 5, 46, 6],⟨areaIndex (1,3,8),true,(158157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 25, 11, 6, 34, 45, 35],⟨areaIndex (1,8,9),true,(46301/200000)⟩⟩,
   .regular ⟨.polynomial 28,[418, 12],⟨areaIndex (1,3,4),true,(701169/1000000)⟩⟩, .regular ⟨.polynomial 29,[419, 13],⟨areaIndex (1,3,5),true,(701169/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(701169/1000000)⟩, ⟨areaIndex (1,3,4),true,(701169/1000000)⟩, ⟨areaIndex (1,8,9),true,(46301/200000)⟩,
   ⟨areaIndex (1,3,8),true,(158157/1000000)⟩, ⟨areaIndex (0,1,7),true,(1924/15625)⟩, ⟨areaIndex (3,4,7),false,(540097/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(125511/200000)⟩, ⟨areaIndex (3,7,9),true,(48377/500000)⟩, ⟨areaIndex (2,3,7),true,(37289/200000)⟩,
   ⟨areaIndex (3,4,8),true,(102563/1000000)⟩, ⟨areaIndex (1,3,7),true,(70107/500000)⟩, ⟨areaIndex (2,5,8),false,(333479/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 30,[420, 13],⟨areaIndex (1,4,9),true,(358613/500000)⟩⟩, .regular ⟨.polynomial 31,[412, 15],⟨areaIndex (2,3,5),true,(701169/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 33, 12],⟨areaIndex (0,1,3),true,(181269/500000)⟩⟩, .regular ⟨.polynomial 33,[7, 439, 423],⟨areaIndex (0,1,8),true,(19321/62500)⟩⟩,
   .regular ⟨.polynomial 35,[443, 16, 409],⟨areaIndex (0,3,5),true,(14639/40000)⟩⟩, .regular ⟨.polynomial 36,[391, 7, 402],⟨areaIndex (1,4,8),false,(142459/250000)⟩⟩,
   .regular ⟨.polynomial 39,[411, 20, 33],⟨areaIndex (3,5,7),true,(290929/1000000)⟩⟩, .regular ⟨.polynomial 4,[441, 44, 437, 8, 393],⟨areaIndex (1,2,3),true,(106773/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 428, 11, 431, 2],⟨areaIndex (1,3,7),true,(70123/500000)⟩⟩, .regular ⟨.polynomial 6,[432, 11, 8, 429, 3],⟨areaIndex (1,7,9),true,(154837/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 417, 11, 427, 25],⟨areaIndex (1,3,9),true,(108547/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 25, 2, 20, 16],⟨areaIndex (1,3,8),true,(158167/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(158167/1000000)⟩, ⟨areaIndex (1,3,9),true,(108547/1000000)⟩, ⟨areaIndex (1,7,9),true,(154837/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(70123/500000)⟩, ⟨areaIndex (1,2,3),true,(106773/1000000)⟩, ⟨areaIndex (3,5,7),true,(290929/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(142459/250000)⟩, ⟨areaIndex (0,3,5),true,(14639/40000)⟩, ⟨areaIndex (0,1,8),true,(19321/62500)⟩,
   ⟨areaIndex (0,1,3),true,(181269/500000)⟩, ⟨areaIndex (2,3,5),true,(701169/1000000)⟩, ⟨areaIndex (1,4,9),true,(358613/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 44,[10, 419, 429, 421, 27],⟨areaIndex (3,5,9),true,(106697/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 27, 21, 418, 19],⟨areaIndex (2,3,8),true,(70417/500000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 411, 37, 421, 400],⟨areaIndex (3,4,8),true,(20513/200000)⟩⟩, .regular ⟨.polynomial 9,[33, 8, 15, 427, 372],⟨areaIndex (1,5,7),true,(106141/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 451, 423, 20, 5, 46, 402],⟨areaIndex (0,3,7),true,(99203/1000000)⟩⟩, .regular ⟨.polynomial 49,[424, 13, 16, 456, 6, 43, 405],⟨areaIndex (0,8,9),true,(24961/200000)⟩⟩,
   .regular ⟨.polynomial 54,[441, 0, 438, 43, 41, 453, 411],⟨areaIndex (4,7,8),true,(99243/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 433, 33, 61, 424, 434, 34],⟨areaIndex (5,7,8),true,(9663/100000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 421, 15, 43, 466, 5, 407],⟨areaIndex (0,4,8),true,(3727/25000)⟩⟩, .regular ⟨.polynomial 51,[0, 3, 418],⟨areaIndex (0,4,9),true,(73377/200000)⟩⟩,
   .regular ⟨.polynomial 20,[409, 10, 427],⟨areaIndex (1,5,8),false,(739007/1000000)⟩⟩, .regular ⟨.polynomial 56,[446, 443, 4],⟨areaIndex (1,4,8),true,(285243/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(285243/1000000)⟩, ⟨areaIndex (1,5,8),false,(739007/1000000)⟩, ⟨areaIndex (0,4,9),true,(73377/200000)⟩,
   ⟨areaIndex (0,4,8),true,(3727/25000)⟩, ⟨areaIndex (5,7,8),true,(9663/100000)⟩, ⟨areaIndex (4,7,8),true,(99243/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(24961/200000)⟩, ⟨areaIndex (0,3,7),true,(99203/1000000)⟩, ⟨areaIndex (1,5,7),true,(106141/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(20513/200000)⟩, ⟨areaIndex (2,3,8),true,(70417/500000)⟩, ⟨areaIndex (3,5,9),true,(106697/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 22,[8, 444, 4],⟨areaIndex (1,5,8),true,(295771/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 439, 10],⟨areaIndex (2,3,4),true,(336399/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[431, 40, 6],⟨areaIndex (3,5,7),true,(290949/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 424, 40],⟨areaIndex (4,7,9),true,(309619/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20],⟨areaIndex (1,2,5),true,(106773/1000000)⟩⟩, .regular ⟨.polynomial 26,[27],⟨areaIndex (3,4,5),false,(298831/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(663601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[424, 21, 466, 35, 470, 19, 433],⟨areaIndex (3,7,8),true,(101327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[423, 17, 11, 471, 467, 39, 4],⟨areaIndex (7,8,9),true,(11739/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[421, 18, 9, 21, 479, 28, 470],⟨areaIndex (0,5,8),true,(180063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[421, 439, 9, 22, 5, 391],⟨areaIndex (2,5,8),false,(666903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[29, 16, 455, 458, 36, 23],⟨areaIndex (1,3,7),true,(140247/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(140247/1000000)⟩, ⟨areaIndex (2,5,8),false,(666903/1000000)⟩, ⟨areaIndex (0,5,8),true,(180063/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(11739/100000)⟩, ⟨areaIndex (3,7,8),true,(101327/1000000)⟩, ⟨areaIndex (2,4,5),false,(663601/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(298831/1000000)⟩, ⟨areaIndex (1,2,5),true,(106773/1000000)⟩, ⟨areaIndex (4,7,9),true,(309619/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(290949/1000000)⟩, ⟨areaIndex (2,3,4),true,(336399/1000000)⟩, ⟨areaIndex (1,5,8),true,(295771/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[422, 433, 38, 12, 37, 443],⟨areaIndex (3,4,8),true,(51287/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[14, 17, 457, 21, 29, 35, 23],⟨areaIndex (2,3,7),true,(93233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[15, 18, 458, 22, 27, 25, 440],⟨areaIndex (3,7,9),true,(24189/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[396, 12, 451, 1, 396],⟨areaIndex (3,5,7),false,(313767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 104, 452, 455, 55, 10],⟨areaIndex (3,4,7),false,(270039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 21, 452, 453, 490, 487, 37],⟨areaIndex (0,1,7),true,(6157/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 23, 10, 5, 43, 6],⟨areaIndex (1,3,8),true,(79093/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 24, 11, 6, 32, 42, 33],⟨areaIndex (1,8,9),true,(14471/62500)⟩⟩,
   .regular ⟨.polynomial 28,[464, 12],⟨areaIndex (1,3,4),true,(701177/1000000)⟩⟩, .regular ⟨.polynomial 29,[465, 13],⟨areaIndex (1,3,5),true,(701177/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[466, 13],⟨areaIndex (1,4,9),true,(17931/25000)⟩⟩, .regular ⟨.polynomial 31,[458, 15],⟨areaIndex (2,3,5),true,(701177/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(701177/1000000)⟩, ⟨areaIndex (1,4,9),true,(17931/25000)⟩, ⟨areaIndex (1,3,5),true,(701177/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(701177/1000000)⟩, ⟨areaIndex (1,8,9),true,(14471/62500)⟩, ⟨areaIndex (1,3,8),true,(79093/500000)⟩,
   ⟨areaIndex (0,1,7),true,(6157/50000)⟩, ⟨areaIndex (3,4,7),false,(270039/500000)⟩, ⟨areaIndex (3,5,7),false,(313767/500000)⟩,
   ⟨areaIndex (3,7,9),true,(24189/250000)⟩, ⟨areaIndex (2,3,7),true,(93233/500000)⟩, ⟨areaIndex (3,4,8),true,(51287/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 32,[6, 31, 12],⟨areaIndex (0,1,3),true,(36259/100000)⟩⟩, .regular ⟨.polynomial 33,[7, 485, 469],⟨areaIndex (0,1,8),true,(15457/50000)⟩⟩,
   .regular ⟨.polynomial 35,[489, 16, 455],⟨areaIndex (0,3,5),true,(366063/1000000)⟩⟩, .regular ⟨.polynomial 36,[437, 7, 448],⟨areaIndex (1,4,8),false,(113961/200000)⟩⟩,
   .regular ⟨.polynomial 39,[457, 20, 32],⟨areaIndex (3,5,7),true,(290957/1000000)⟩⟩, .regular ⟨.polynomial 4,[487, 42, 483, 8, 439],⟨areaIndex (1,2,3),true,(4271/40000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 474, 11, 477, 2],⟨areaIndex (1,3,7),true,(140259/1000000)⟩⟩, .regular ⟨.polynomial 6,[478, 11, 8, 475, 3],⟨areaIndex (1,7,9),true,(154853/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 463, 11, 473, 71],⟨areaIndex (1,3,9),true,(27137/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 25, 2, 20, 16],⟨areaIndex (1,3,8),true,(15819/100000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 26, 20, 463, 18],⟨areaIndex (2,3,8),true,(35213/250000)⟩⟩, .regular ⟨.polynomial 8,[14, 456, 35, 466, 445],⟨areaIndex (3,4,8),true,(4103/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(4103/40000)⟩, ⟨areaIndex (2,3,8),true,(35213/250000)⟩, ⟨areaIndex (1,3,8),true,(15819/100000)⟩,
   ⟨areaIndex (1,3,9),true,(27137/250000)⟩, ⟨areaIndex (1,7,9),true,(154853/1000000)⟩, ⟨areaIndex (1,3,7),true,(140259/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4271/40000)⟩, ⟨areaIndex (3,5,7),true,(290957/1000000)⟩, ⟨areaIndex (1,4,8),false,(113961/200000)⟩,
   ⟨areaIndex (0,3,5),true,(366063/1000000)⟩, ⟨areaIndex (0,1,8),true,(15457/50000)⟩, ⟨areaIndex (0,1,3),true,(36259/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 9,[31, 7, 14, 472, 417],⟨areaIndex (1,5,7),true,(106147/1000000)⟩⟩, .regular ⟨.polynomial 49,[468, 11, 14, 500, 4, 40, 449],⟨areaIndex (0,8,9),true,(15603/125000)⟩⟩,
   .regular ⟨.polynomial 54,[485, 0, 482, 40, 38, 497, 455],⟨areaIndex (4,7,8),true,(1241/12500)⟩⟩, .regular ⟨.polynomial 55,[10, 477, 31, 105, 468, 478, 78],⟨areaIndex (5,7,8),true,(96637/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 465, 13, 40, 510, 4, 451],⟨areaIndex (0,4,8),true,(74571/500000)⟩⟩, .regular ⟨.polynomial 51,[0, 3, 462],⟨areaIndex (0,4,9),true,(183483/500000)⟩⟩,
   .regular ⟨.polynomial 56,[489, 486, 3],⟨areaIndex (1,4,8),true,(1783/6250)⟩⟩, .regular ⟨.polynomial 22,[6, 487, 3],⟨areaIndex (1,5,8),true,(36973/125000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 482, 8],⟨areaIndex (2,3,4),true,(336427/1000000)⟩⟩, .regular ⟨.polynomial 58,[6, 466, 36],⟨areaIndex (4,7,9),true,(30967/100000)⟩⟩,
   .regular ⟨.polynomial 25,[16],⟨areaIndex (1,2,5),true,(4271/40000)⟩⟩, .regular ⟨.polynomial 26,[23],⟨areaIndex (3,4,5),false,(298823/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(298823/1000000)⟩, ⟨areaIndex (1,2,5),true,(4271/40000)⟩, ⟨areaIndex (4,7,9),true,(30967/100000)⟩,
   ⟨areaIndex (2,3,4),true,(336427/1000000)⟩, ⟨areaIndex (1,5,8),true,(36973/125000)⟩, ⟨areaIndex (1,4,8),true,(1783/6250)⟩,
   ⟨areaIndex (0,4,9),true,(183483/500000)⟩, ⟨areaIndex (0,4,8),true,(74571/500000)⟩, ⟨areaIndex (5,7,8),true,(96637/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1241/12500)⟩, ⟨areaIndex (0,8,9),true,(15603/125000)⟩, ⟨areaIndex (1,5,7),true,(106147/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(663573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[466, 17, 508, 31, 512, 15, 475],⟨areaIndex (3,7,8),true,(10133/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[465, 14, 9, 513, 509, 35, 4],⟨areaIndex (7,8,9),true,(29349/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[463, 15, 8, 17, 521, 24, 512],⟨areaIndex (0,5,8),true,(90051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[463, 481, 8, 18, 5, 433],⟨areaIndex (2,5,8),false,(333441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[25, 14, 497, 500, 32, 19],⟨areaIndex (1,3,7),true,(7013/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[464, 475, 34, 11, 33, 485],⟨areaIndex (3,4,8),true,(51289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 143, 491, 494, 94, 7],⟨areaIndex (3,4,7),false,(54007/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 16, 491, 492, 529, 526, 30],⟨areaIndex (0,1,7),true,(123141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 18, 7, 2, 36, 3],⟨areaIndex (1,3,8),true,(158197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 19, 8, 3, 25, 35, 26],⟨areaIndex (1,8,9),true,(57887/250000)⟩⟩, .regular ⟨.polynomial 28,[503, 9],⟨areaIndex (1,3,4),true,(35059/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(35059/50000)⟩, ⟨areaIndex (1,8,9),true,(57887/250000)⟩, ⟨areaIndex (1,3,8),true,(158197/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(123141/1000000)⟩, ⟨areaIndex (3,4,7),false,(54007/100000)⟩, ⟨areaIndex (3,4,8),true,(51289/500000)⟩,
   ⟨areaIndex (1,3,7),true,(7013/50000)⟩, ⟨areaIndex (2,5,8),false,(333441/500000)⟩, ⟨areaIndex (0,5,8),true,(90051/500000)⟩,
   ⟨areaIndex (7,8,9),true,(29349/250000)⟩, ⟨areaIndex (3,7,8),true,(10133/100000)⟩, ⟨areaIndex (2,4,5),false,(663573/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 30,[504, 9],⟨areaIndex (1,4,9),true,(358623/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 521, 505],⟨areaIndex (0,1,8),true,(309141/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[525, 10, 491],⟨areaIndex (0,3,5),true,(183051/500000)⟩⟩, .regular ⟨.polynomial 36,[473, 4, 484],⟨areaIndex (1,4,8),false,(569793/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[522, 31, 518, 4, 474],⟨areaIndex (1,2,3),true,(13347/125000)⟩⟩, .regular ⟨.polynomial 41,[5, 509, 7, 512, 1],⟨areaIndex (1,3,7),true,(28053/200000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 497, 6, 507, 105],⟨areaIndex (1,3,9),true,(108549/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 488, 24, 498, 477],⟨areaIndex (3,4,8),true,(102579/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[499, 6, 7, 531, 1, 27, 480],⟨areaIndex (0,8,9),true,(3901/31250)⟩⟩, .regular ⟨.polynomial 54,[516, 0, 513, 27, 26, 528, 486],⟨areaIndex (4,7,8),true,(3103/31250)⟩⟩,
   .regular ⟨.polynomial 56,[517, 514, 0],⟨areaIndex (1,4,8),true,(17831/62500)⟩⟩, .regular ⟨.polynomial 24,[3, 21, 1],⟨areaIndex (3,4,7),true,(60641/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(60641/200000)⟩, ⟨areaIndex (1,4,8),true,(17831/62500)⟩, ⟨areaIndex (4,7,8),true,(3103/31250)⟩,
   ⟨areaIndex (0,8,9),true,(3901/31250)⟩, ⟨areaIndex (3,4,8),true,(102579/1000000)⟩, ⟨areaIndex (1,3,9),true,(108549/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(28053/200000)⟩, ⟨areaIndex (1,2,3),true,(13347/125000)⟩, ⟨areaIndex (1,4,8),false,(569793/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(183051/500000)⟩, ⟨areaIndex (0,1,8),true,(309141/1000000)⟩, ⟨areaIndex (1,4,9),true,(358623/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[484, 0, 519, 6, 542, 9, 533],⟨areaIndex (0,5,7),true,(121399/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(121399/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(183051/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(121399/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(35059/50000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(17831/62500)⟩, ⟨areaIndex (1,4,9),true,(358623/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpStage0
