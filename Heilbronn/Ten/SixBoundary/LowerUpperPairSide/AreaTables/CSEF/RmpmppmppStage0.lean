module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(33361/50000)), ((105659/1000000),(147501/500000)), ((206633/500000),(881867/1000000)), ((606037/1000000),(907/1000)), ((105659/1000000),(147501/500000)), ((24549/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35631/100000),(107493/125000)), ((119811/1000000),(618927/1000000)), ((68421/250000),(93181/125000)), ((345877/1000000),(216919/250000)), ((308151/500000),(1)), ((119813/1000000),(46781/62500))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(76696447357/125000000000)⟩, ⟨areaIndex (2,5,9),false,(28001935873/31250000000)⟩, ⟨areaIndex (2,4,9),false,(51061038067/62500000000)⟩,
   ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,5,9),false,(60839146179/62500000000)⟩,
   ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,4,5),false,(147501/500000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(414407423533/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(43933703463/50000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(352499/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(10401222873/50000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (76696447357/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (28001935873/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (51061038067/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (60839146179/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (147501/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (414407423533/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43933703463/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (352499/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10401222873/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,4,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 3 4 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 3 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 4 7 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 4 2 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 7 1 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 7 2 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 8 1 3 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 1 2 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 4 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 8 9 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (4,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-1),[(1,5,7),(1,4,5)]), ((20164/15625),[(1,5,7)]), ((-20164/15625),[(1,4,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 7)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 7) (W 3) := by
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
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,5,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,4,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,4,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,7,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 8 1 3 5 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 7 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 9 2 4 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 3 0 1 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 7 0 1 4 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 8 0 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 9 1 4 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 9 2 4 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,3,4,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,4,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,3,4,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 9 2 5 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 7 8 1 4 5 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (5,7,8,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (5,7,9) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 3 7 0 1 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,2,3,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (1,5,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 7 0 1 3 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,4,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 7 8 1 2 3 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (2,3,7,8)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (0,3,4) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 1 7 0 3 4 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 2 8 1 4 7 9

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (1,2,4,7)

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (3,4,7,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (3,5,7,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 41, 18],⟨areaIndex (1,4,7),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 35, 30],⟨areaIndex (4,7,9),false,(630977/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 43, 48, 45, 10],⟨areaIndex (1,4,7),true,(184807/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 42, 61, 53, 17],⟨areaIndex (1,2,4),true,(69753/500000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 32, 37, 35, 6],⟨areaIndex (2,5,8),true,(115083/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 34, 37, 35, 5],⟨areaIndex (2,4,7),true,(59643/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 35, 37, 36, 6],⟨areaIndex (2,5,7),true,(122633/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 24, 50, 26, 5],⟨areaIndex (1,4,8),true,(129527/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 25, 40, 27, 6],⟨areaIndex (2,4,8),true,(11987/100000)⟩⟩, .regular ⟨.polynomial 9,[55, 27, 50, 35, 8],⟨areaIndex (3,7,9),true,(24837/250000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 35, 63, 55, 16],⟨areaIndex (0,3,9),true,(116049/1000000)⟩⟩, .regular ⟨.polynomial 11,[59, 29, 52, 43, 17],⟨areaIndex (2,7,9),true,(101179/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(101179/1000000)⟩, ⟨areaIndex (0,3,9),true,(116049/1000000)⟩, ⟨areaIndex (3,7,9),true,(24837/250000)⟩,
   ⟨areaIndex (2,4,8),true,(11987/100000)⟩, ⟨areaIndex (1,4,8),true,(129527/1000000)⟩, ⟨areaIndex (2,5,7),true,(122633/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(59643/500000)⟩, ⟨areaIndex (2,5,8),true,(115083/1000000)⟩, ⟨areaIndex (1,2,4),true,(69753/500000)⟩,
   ⟨areaIndex (1,4,7),true,(184807/1000000)⟩, ⟨areaIndex (4,7,9),false,(630977/1000000)⟩, ⟨areaIndex (1,4,7),false,(522341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 48, 28, 51, 32, 49, 15],⟨areaIndex (4,8,9),true,(1031/10000)⟩⟩, .regular ⟨.polynomial 13,[69, 45, 36, 71, 2, 4, 17],⟨areaIndex (0,8,9),true,(56483/500000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 45, 29, 49, 1, 7, 12],⟨areaIndex (2,5,8),true,(1379/10000)⟩⟩, .regular ⟨.polynomial 15,[0, 40, 31, 54, 43, 42, 16],⟨areaIndex (3,4,8),true,(115297/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 13, 56, 38, 58, 35, 14],⟨areaIndex (1,5,8),true,(170649/1000000)⟩⟩, .regular ⟨.polynomial 17,[33, 11, 45, 39, 48, 36, 15],⟨areaIndex (2,5,8),true,(5031/31250)⟩⟩,
   .regular ⟨.polynomial 18,[65, 34, 43, 1, 63, 39, 24],⟨areaIndex (3,5,8),true,(30017/250000)⟩⟩, .regular ⟨.polynomial 19,[69, 38, 66, 49, 15, 43, 23],⟨areaIndex (1,7,8),true,(12069/100000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 35, 40, 50, 51, 39, 22],⟨areaIndex (5,7,8),true,(20323/200000)⟩⟩, .regular ⟨.polynomial 21,[60, 37, 48, 49, 56, 44, 24],⟨areaIndex (4,8,9),true,(26081/250000)⟩⟩,
   .regular ⟨.polynomial 22,[78, 74, 3],⟨areaIndex (0,3,5),true,(76517/250000)⟩⟩, .regular ⟨.polynomial 23,[77, 9, 1],⟨areaIndex (0,4,9),true,(31029/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(31029/100000)⟩, ⟨areaIndex (0,3,5),true,(76517/250000)⟩, ⟨areaIndex (4,8,9),true,(26081/250000)⟩,
   ⟨areaIndex (5,7,8),true,(20323/200000)⟩, ⟨areaIndex (1,7,8),true,(12069/100000)⟩, ⟨areaIndex (3,5,8),true,(30017/250000)⟩,
   ⟨areaIndex (2,5,8),true,(5031/31250)⟩, ⟨areaIndex (1,5,8),true,(170649/1000000)⟩, ⟨areaIndex (3,4,8),true,(115297/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1379/10000)⟩, ⟨areaIndex (0,8,9),true,(56483/500000)⟩, ⟨areaIndex (4,8,9),true,(1031/10000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[76, 10, 40],⟨areaIndex (0,5,9),true,(149483/500000)⟩⟩, .regular ⟨.polynomial 25,[71, 66, 15],⟨areaIndex (1,3,9),true,(71337/250000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 64, 20],⟨areaIndex (3,4,7),false,(81681/125000)⟩⟩, .regular ⟨.polynomial 27,[18, 29, 5],⟨areaIndex (2,8,9),false,(592783/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[58, 16, 43],⟨areaIndex (2,8,9),true,(287179/1000000)⟩⟩, .regular ⟨.polynomial 29,[48, 7, 44],⟨areaIndex (4,7,9),true,(72581/250000)⟩⟩,
   .regular ⟨.polynomial 30,[80],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 31,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[45, 20, 83, 89, 88, 69, 55],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[45, 17, 87, 89, 92, 7, 76],⟨areaIndex (1,8,9),true,(163139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[46, 18, 88, 90, 85, 24, 4],⟨areaIndex (7,8,9),true,(115853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[43, 25, 76, 81, 95, 12, 10],⟨areaIndex (0,5,7),true,(74177/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(74177/500000)⟩, ⟨areaIndex (7,8,9),true,(115853/1000000)⟩, ⟨areaIndex (1,8,9),true,(163139/500000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(72581/250000)⟩, ⟨areaIndex (2,8,9),true,(287179/1000000)⟩, ⟨areaIndex (2,8,9),false,(592783/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(81681/125000)⟩, ⟨areaIndex (1,3,9),true,(71337/250000)⟩, ⟨areaIndex (0,5,9),true,(149483/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[42, 6, 77, 33, 42],⟨areaIndex (1,4,7),false,(511017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[43, 7, 78, 34, 85, 69],⟨areaIndex (2,7,9),true,(102357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, true⟩,[44, 8, 79, 35, 12, 63],⟨areaIndex (3,7,9),true,(102301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[44, 55, 5, 22, 86, 66, 64],⟨areaIndex (3,4,8),true,(151469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[44, 0, 31, 77, 44],⟨areaIndex (2,3,8),false,(118879/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[0, 8, 71, 79, 37, 88, 33],⟨areaIndex (1,4,7),true,(44309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 9, 72, 80, 81, 33],⟨areaIndex (2,4,7),true,(127339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[45, 13, 5, 0, 45],⟨areaIndex (4,7,9),false,(587281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[46, 22, 15, 35, 13, 88, 86],⟨areaIndex (1,5,8),true,(214117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[46, 61, 16, 27, 107, 105, 104],⟨areaIndex (0,1,8),true,(126417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[47, 62, 17, 28, 85, 73, 71],⟨areaIndex (3,4,8),true,(9711/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[19, 12, 9, 77, 109, 1, 106],⟨areaIndex (0,1,7),true,(127951/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127951/1000000)⟩, ⟨areaIndex (3,4,8),true,(9711/62500)⟩, ⟨areaIndex (0,1,8),true,(126417/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(214117/1000000)⟩, ⟨areaIndex (4,7,9),false,(587281/1000000)⟩, ⟨areaIndex (2,4,7),true,(127339/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(44309/200000)⟩, ⟨areaIndex (2,3,8),false,(118879/200000)⟩, ⟨areaIndex (3,4,8),true,(151469/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(102301/1000000)⟩, ⟨areaIndex (2,7,9),true,(102357/1000000)⟩, ⟨areaIndex (1,4,7),false,(511017/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[20, 13, 10, 78, 17, 3, 90],⟨areaIndex (1,5,7),true,(60417/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[21, 14, 11, 79, 40, 81],⟨areaIndex (2,4,7),true,(129577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[22, 15, 12, 80, 32, 81],⟨areaIndex (2,5,7),true,(68339/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[24, 70, 18, 4, 28, 106, 15],⟨areaIndex (0,5,8),true,(68243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[25, 71, 19, 5, 99, 10],⟨areaIndex (1,4,8),true,(30603/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[9, 18, 31, 72, 114, 5, 112],⟨areaIndex (0,1,8),true,(34267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[10, 19, 32, 73, 98, 5, 96],⟨areaIndex (1,5,8),true,(233719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[11, 20, 33, 74, 5, 87],⟨areaIndex (2,4,8),true,(132917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[12, 21, 34, 75, 91, 5, 87],⟨areaIndex (2,5,8),true,(204337/1000000)⟩⟩, .support 32 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [26, 64] ⟨areaIndex (1,2,4),true,(24931/100000)⟩,
   .support 33 ⟨areaIndex (1,5,7), areaIndex (1,4,5), areaIndex (1,4,7), (20164/15625)⟩ [9, 65] ⟨areaIndex (1,4,7),true,(233029/1000000)⟩, .regular ⟨.polynomial 34,[39, 78],⟨areaIndex (1,4,9),true,(36027/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(36027/50000)⟩, ⟨areaIndex (1,4,7),true,(233029/1000000)⟩, ⟨areaIndex (1,2,4),true,(24931/100000)⟩,
   ⟨areaIndex (2,5,8),true,(204337/1000000)⟩, ⟨areaIndex (2,4,8),true,(132917/1000000)⟩, ⟨areaIndex (1,5,8),true,(233719/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(34267/250000)⟩, ⟨areaIndex (1,4,8),true,(30603/200000)⟩, ⟨areaIndex (0,5,8),true,(68243/500000)⟩,
   ⟨areaIndex (2,5,7),true,(68339/500000)⟩, ⟨areaIndex (2,4,7),true,(129577/1000000)⟩, ⟨areaIndex (1,5,7),true,(60417/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[40, 39],⟨areaIndex (1,5,9),true,(145831/200000)⟩⟩, .regular ⟨.polynomial 36,[91, 40],⟨areaIndex (2,5,9),true,(140293/200000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 113, 103],⟨areaIndex (0,1,9),true,(313951/1000000)⟩⟩, .regular ⟨.polynomial 38,[119, 11, 44],⟨areaIndex (0,3,5),true,(174777/500000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 50, 80],⟨areaIndex (0,5,9),true,(85613/250000)⟩⟩, .regular ⟨.polynomial 40,[111, 106, 26],⟨areaIndex (1,3,9),true,(288301/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[72, 7, 107],⟨areaIndex (4,7,9),false,(71039/125000)⟩⟩, .regular ⟨.polynomial 41,[73, 14, 45],⟨areaIndex (1,8,9),false,(318501/500000)⟩⟩,
   .regular ⟨.polynomial 42,[73, 19, 109],⟨areaIndex (5,7,9),false,(289171/500000)⟩⟩, .regular ⟨.polynomial 43,[107, 99, 36],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 44,[72, 14, 48],⟨areaIndex (2,8,9),false,(72467/125000)⟩⟩, .regular ⟨.polynomial 45,[101, 33, 36],⟨areaIndex (2,8,9),true,(31121/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(31121/100000)⟩, ⟨areaIndex (2,8,9),false,(72467/125000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩,
   ⟨areaIndex (5,7,9),false,(289171/500000)⟩, ⟨areaIndex (1,8,9),false,(318501/500000)⟩, ⟨areaIndex (4,7,9),false,(71039/125000)⟩,
   ⟨areaIndex (1,3,9),true,(288301/1000000)⟩, ⟨areaIndex (0,5,9),true,(85613/250000)⟩, ⟨areaIndex (0,3,5),true,(174777/500000)⟩,
   ⟨areaIndex (0,1,9),true,(313951/1000000)⟩, ⟨areaIndex (2,5,9),true,(140293/200000)⟩, ⟨areaIndex (1,5,9),true,(145831/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[25, 39, 91],⟨areaIndex (3,4,7),true,(366301/1000000)⟩⟩, .regular ⟨.polynomial 47,[92, 51, 38],⟨areaIndex (4,7,9),true,(313177/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 36, 106, 104, 3],⟨areaIndex (2,4,7),true,(134797/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 102, 119, 114, 85],⟨areaIndex (2,4,5),true,(21583/200000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 54, 108, 95, 9],⟨areaIndex (2,4,8),true,(17289/125000)⟩⟩, .regular ⟨.polynomial 49,[137, 15, 12, 46, 82],⟨areaIndex (0,2,5),true,(165169/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[124, 4, 119, 5, 41],⟨areaIndex (3,7,9),true,(61829/500000)⟩⟩, .regular ⟨.polynomial 11,[127, 5, 120, 111, 85],⟨areaIndex (2,7,9),true,(104733/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 100, 19, 105, 86],⟨areaIndex (3,5,9),true,(52901/500000)⟩⟩, .regular ⟨.polynomial 51,[0, 27, 20, 137, 15, 29, 90],⟨areaIndex (0,8,9),true,(122869/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[121, 33, 109, 131, 6, 128, 50],⟨areaIndex (1,4,7),true,(7867/31250)⟩⟩, .regular ⟨.polynomial 53,[102, 131, 113, 23, 6, 124, 15],⟨areaIndex (2,4,7),true,(69483/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(69483/500000)⟩, ⟨areaIndex (1,4,7),true,(7867/31250)⟩, ⟨areaIndex (0,8,9),true,(122869/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(52901/500000)⟩, ⟨areaIndex (2,7,9),true,(104733/1000000)⟩, ⟨areaIndex (3,7,9),true,(61829/500000)⟩,
   ⟨areaIndex (0,2,5),true,(165169/1000000)⟩, ⟨areaIndex (2,4,8),true,(17289/125000)⟩, ⟨areaIndex (2,4,5),true,(21583/200000)⟩,
   ⟨areaIndex (2,4,7),true,(134797/1000000)⟩, ⟨areaIndex (4,7,9),true,(313177/1000000)⟩, ⟨areaIndex (3,4,7),true,(366301/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[145, 120, 60, 134, 21, 123, 90],⟨areaIndex (0,2,3),true,(21963/62500)⟩⟩, .regular ⟨.polynomial 55,[146, 5, 61, 134, 22, 1, 91],⟨areaIndex (0,2,7),true,(46711/500000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 107, 22, 9, 8, 39, 54],⟨areaIndex (0,4,8),true,(117631/1000000)⟩⟩, .regular ⟨.polynomial 18,[134, 103, 112, 32, 21, 108, 93],⟨areaIndex (3,5,8),true,(63797/500000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 104, 107, 27, 68, 108, 19],⟨areaIndex (1,4,8),true,(8857/50000)⟩⟩, .regular ⟨.polynomial 58,[5, 105, 108, 27, 119, 109, 20],⟨areaIndex (2,4,8),true,(150099/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[140, 109, 137, 120, 32, 57, 94],⟨areaIndex (1,7,8),true,(139663/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 56, 111, 121, 29, 110, 93],⟨areaIndex (5,7,8),true,(5287/50000)⟩⟩,
   .regular ⟨.polynomial 21,[131, 108, 119, 20, 16, 115, 60],⟨areaIndex (4,8,9),true,(22827/200000)⟩⟩, .regular ⟨.polynomial 22,[149, 41, 5],⟨areaIndex (0,3,5),true,(8927/25000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 12, 1],⟨areaIndex (0,4,9),true,(70927/200000)⟩⟩, .regular ⟨.polynomial 24,[43, 13, 111],⟨areaIndex (0,5,9),true,(70471/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(70471/200000)⟩, ⟨areaIndex (0,4,9),true,(70927/200000)⟩, ⟨areaIndex (0,3,5),true,(8927/25000)⟩,
   ⟨areaIndex (4,8,9),true,(22827/200000)⟩, ⟨areaIndex (5,7,8),true,(5287/50000)⟩, ⟨areaIndex (1,7,8),true,(139663/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(150099/1000000)⟩, ⟨areaIndex (1,4,8),true,(8857/50000)⟩, ⟨areaIndex (3,5,8),true,(63797/500000)⟩,
   ⟨areaIndex (0,4,8),true,(117631/1000000)⟩, ⟨areaIndex (0,2,7),true,(46711/500000)⟩, ⟨areaIndex (0,2,3),true,(21963/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[143, 30, 102],⟨areaIndex (3,4,9),true,(49479/500000)⟩⟩, .regular ⟨.polynomial 25,[143, 138, 18],⟨areaIndex (1,3,9),true,(154829/500000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 104, 139],⟨areaIndex (4,7,9),false,(549597/1000000)⟩⟩, .regular ⟨.polynomial 61,[103, 9, 52],⟨areaIndex (2,3,8),false,(560259/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 102, 7],⟨areaIndex (2,8,9),false,(552743/1000000)⟩⟩, .regular ⟨.polynomial 28,[131, 21, 66],⟨areaIndex (2,8,9),true,(156793/500000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 9, 67],⟨areaIndex (4,7,9),true,(80747/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[116, 23, 154, 17, 159, 33, 126],⟨areaIndex (3,7,8),true,(24253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[116, 57, 17, 160, 155, 25, 1],⟨areaIndex (7,8,9),true,(123157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[111, 2, 146, 22, 111],⟨areaIndex (1,4,7),false,(478353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[112, 3, 147, 23, 48, 108],⟨areaIndex (2,4,7),false,(43367/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[113, 4, 148, 24, 155, 139],⟨areaIndex (2,7,9),true,(105753/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(105753/1000000)⟩, ⟨areaIndex (2,4,7),false,(43367/125000)⟩, ⟨areaIndex (1,4,7),false,(478353/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(123157/1000000)⟩, ⟨areaIndex (3,7,8),true,(24253/200000)⟩, ⟨areaIndex (4,7,9),true,(80747/250000)⟩,
   ⟨areaIndex (2,8,9),true,(156793/500000)⟩, ⟨areaIndex (2,8,9),false,(552743/1000000)⟩, ⟨areaIndex (2,3,8),false,(560259/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(549597/1000000)⟩, ⟨areaIndex (1,3,9),true,(154829/500000)⟩, ⟨areaIndex (3,4,9),true,(49479/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[112, 61, 18, 38, 30, 14, 163],⟨areaIndex (0,5,8),true,(75869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[9, 5, 139, 147, 31, 15, 0],⟨areaIndex (0,5,7),true,(18873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[112, 17, 8, 20, 79, 154, 49],⟨areaIndex (1,5,8),true,(244427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[113, 18, 9, 21, 159, 117],⟨areaIndex (1,8,9),false,(592093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[113, 128, 10, 55, 174, 172, 49],⟨areaIndex (0,1,8),true,(28677/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[114, 129, 11, 56, 152, 140, 16],⟨areaIndex (3,4,8),true,(78367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[13, 9, 6, 144, 176, 1, 51],⟨areaIndex (0,1,7),true,(27963/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[14, 10, 7, 145, 57, 26, 55],⟨areaIndex (1,4,7),true,(35581/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[15, 11, 8, 146, 85, 5, 55],⟨areaIndex (1,5,7),true,(166843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[16, 12, 9, 147, 27, 149],⟨areaIndex (2,4,7),true,(36371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[17, 13, 10, 148, 61, 56],⟨areaIndex (2,5,7),true,(157117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[20, 14, 26, 138, 180, 4, 56],⟨areaIndex (0,1,8),true,(73999/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(73999/500000)⟩, ⟨areaIndex (2,5,7),true,(157117/1000000)⟩, ⟨areaIndex (2,4,7),true,(36371/250000)⟩,
   ⟨areaIndex (1,5,7),true,(166843/500000)⟩, ⟨areaIndex (1,4,7),true,(35581/125000)⟩, ⟨areaIndex (0,1,7),true,(27963/200000)⟩,
   ⟨areaIndex (3,4,8),true,(78367/500000)⟩, ⟨areaIndex (0,1,8),true,(28677/200000)⟩, ⟨areaIndex (1,8,9),false,(592093/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(244427/1000000)⟩, ⟨areaIndex (0,5,7),true,(18873/100000)⟩, ⟨areaIndex (0,5,8),true,(75869/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[21, 15, 27, 139, 175, 10, 24],⟨areaIndex (0,5,8),true,(156767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[22, 16, 28, 140, 165, 4, 60],⟨areaIndex (1,5,8),true,(129259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[23, 17, 29, 141, 46, 3, 60],⟨areaIndex (2,5,8),true,(21857/100000)⟩⟩, .regular ⟨.polynomial 34,[32, 142],⟨areaIndex (1,4,9),true,(739513/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[33, 32],⟨areaIndex (1,5,9),true,(752253/1000000)⟩⟩, .regular ⟨.polynomial 36,[155, 33],⟨areaIndex (2,5,9),true,(70559/100000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 177, 167],⟨areaIndex (0,1,9),true,(65163/200000)⟩⟩, .regular ⟨.polynomial 38,[183, 6, 39],⟨areaIndex (0,3,5),true,(377361/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 46, 144],⟨areaIndex (0,5,9),true,(93159/250000)⟩⟩, .regular ⟨.polynomial 0,[135, 13, 170],⟨areaIndex (4,7,9),false,(516693/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[135, 13, 171],⟨areaIndex (5,7,9),false,(546741/1000000)⟩⟩, .regular ⟨.polynomial 45,[161, 23, 26],⟨areaIndex (2,8,9),true,(32191/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(32191/100000)⟩, ⟨areaIndex (5,7,9),false,(546741/1000000)⟩, ⟨areaIndex (4,7,9),false,(516693/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(93159/250000)⟩, ⟨areaIndex (0,3,5),true,(377361/1000000)⟩, ⟨areaIndex (0,1,9),true,(65163/200000)⟩,
   ⟨areaIndex (2,5,9),true,(70559/100000)⟩, ⟨areaIndex (1,5,9),true,(752253/1000000)⟩, ⟨areaIndex (1,4,9),true,(739513/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(21857/100000)⟩, ⟨areaIndex (1,5,8),true,(129259/500000)⟩, ⟨areaIndex (0,5,8),true,(156767/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[18, 28, 151],⟨areaIndex (3,4,7),true,(370999/1000000)⟩⟩, .regular ⟨.polynomial 47,[152, 40, 28],⟨areaIndex (4,7,9),true,(82573/250000)⟩⟩,
   .regular ⟨.polynomial 62,[194, 10, 7, 178, 139],⟨areaIndex (0,1,4),true,(106017/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 42, 167, 154, 5],⟨areaIndex (2,4,8),true,(3141/20000)⟩⟩,
   .regular ⟨.polynomial 49,[196, 10, 7, 105, 141],⟨areaIndex (0,2,5),true,(87107/500000)⟩⟩, .regular ⟨.polynomial 9,[183, 3, 178, 4, 31],⟨areaIndex (3,7,9),true,(68171/500000)⟩⟩,
   .regular ⟨.polynomial 63,[176, 157, 168, 5, 31],⟨areaIndex (3,7,8),true,(6219/50000)⟩⟩, .regular ⟨.polynomial 11,[187, 5, 180, 171, 145],⟨areaIndex (2,7,9),true,(106513/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[42, 160, 15, 43, 146],⟨areaIndex (3,5,9),true,(28859/250000)⟩⟩, .regular ⟨.polynomial 51,[0, 21, 16, 197, 43, 20, 150],⟨areaIndex (0,8,9),true,(136933/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[161, 190, 172, 18, 6, 183, 30],⟨areaIndex (2,4,7),true,(15543/100000)⟩⟩, .regular ⟨.polynomial 64,[51, 191, 173, 18, 20, 184, 31],⟨areaIndex (2,5,7),true,(33819/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(33819/200000)⟩, ⟨areaIndex (2,4,7),true,(15543/100000)⟩, ⟨areaIndex (0,8,9),true,(136933/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(28859/250000)⟩, ⟨areaIndex (2,7,9),true,(106513/1000000)⟩, ⟨areaIndex (3,7,8),true,(6219/50000)⟩,
   ⟨areaIndex (3,7,9),true,(68171/500000)⟩, ⟨areaIndex (0,2,5),true,(87107/500000)⟩, ⟨areaIndex (2,4,8),true,(3141/20000)⟩,
   ⟨areaIndex (0,1,4),true,(106017/1000000)⟩, ⟨areaIndex (4,7,9),true,(82573/250000)⟩, ⟨areaIndex (3,4,7),true,(370999/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 54,[9, 180, 49, 194, 17, 183, 150],⟨areaIndex (0,2,3),true,(187243/500000)⟩⟩, .regular ⟨.polynomial 56,[0, 166, 17, 9, 8, 31, 113],⟨areaIndex (0,4,8),true,(33461/250000)⟩⟩,
   .regular ⟨.polynomial 18,[193, 162, 49, 24, 48, 167, 152],⟨areaIndex (3,5,8),true,(26823/200000)⟩⟩, .regular ⟨.polynomial 57,[31, 163, 166, 22, 56, 167, 16],⟨areaIndex (1,4,8),true,(50033/250000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 164, 167, 22, 178, 168, 17],⟨areaIndex (2,4,8),true,(162277/1000000)⟩⟩, .regular ⟨.polynomial 19,[199, 168, 196, 179, 91, 10, 153],⟨areaIndex (1,7,8),true,(70761/500000)⟩⟩,
   .regular ⟨.polynomial 65,[194, 45, 170, 0, 25, 169, 156],⟨areaIndex (5,7,8),true,(107491/1000000)⟩⟩, .regular ⟨.polynomial 21,[190, 167, 178, 19, 75, 174, 119],⟨areaIndex (4,8,9),true,(3601/31250)⟩⟩,
   .regular ⟨.polynomial 23,[6, 10, 0],⟨areaIndex (0,4,9),true,(386009/1000000)⟩⟩, .regular ⟨.polynomial 24,[32, 11, 169],⟨areaIndex (0,5,9),true,(3867/10000)⟩⟩,
   .regular ⟨.polynomial 59,[201, 56, 160],⟨areaIndex (3,4,9),true,(24063/200000)⟩⟩, .regular ⟨.polynomial 25,[201, 196, 17],⟨areaIndex (1,3,9),true,(161171/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(161171/500000)⟩, ⟨areaIndex (3,4,9),true,(24063/200000)⟩, ⟨areaIndex (0,5,9),true,(3867/10000)⟩,
   ⟨areaIndex (0,4,9),true,(386009/1000000)⟩, ⟨areaIndex (4,8,9),true,(3601/31250)⟩, ⟨areaIndex (5,7,8),true,(107491/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(70761/500000)⟩, ⟨areaIndex (2,4,8),true,(162277/1000000)⟩, ⟨areaIndex (1,4,8),true,(50033/250000)⟩,
   ⟨areaIndex (3,5,8),true,(26823/200000)⟩, ⟨areaIndex (0,4,8),true,(33461/250000)⟩, ⟨areaIndex (0,2,3),true,(187243/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[7, 158, 4],⟨areaIndex (2,8,9),false,(134867/250000)⟩⟩, .regular ⟨.polynomial 28,[187, 17, 52],⟨areaIndex (2,8,9),true,(32267/100000)⟩⟩,
   .regular ⟨.polynomial 29,[177, 6, 53],⟨areaIndex (4,7,9),true,(331389/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 175, 54],⟨areaIndex (5,7,9),true,(5057/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[172, 46, 14, 216, 211, 22, 1],⟨areaIndex (7,8,9),true,(31687/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[167, 2, 202, 45, 167],⟨areaIndex (1,4,7),false,(7343/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[168, 3, 203, 46, 104, 164],⟨areaIndex (2,4,7),false,(8423/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[169, 4, 204, 47, 211, 195],⟨areaIndex (2,7,9),true,(106627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[166, 12, 6, 15, 27, 219, 10],⟨areaIndex (0,5,8),true,(20349/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[167, 13, 7, 16, 134, 209, 40],⟨areaIndex (1,5,8),true,(258541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[168, 14, 8, 17, 214, 172],⟨areaIndex (1,8,9),false,(144359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[168, 183, 9, 44, 229, 227, 40],⟨areaIndex (0,1,8),true,(37447/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(37447/250000)⟩, ⟨areaIndex (1,8,9),false,(144359/250000)⟩, ⟨areaIndex (1,5,8),true,(258541/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(20349/125000)⟩, ⟨areaIndex (2,7,9),true,(106627/1000000)⟩, ⟨areaIndex (2,4,7),false,(8423/25000)⟩,
   ⟨areaIndex (1,4,7),false,(7343/15625)⟩, ⟨areaIndex (7,8,9),true,(31687/250000)⟩, ⟨areaIndex (5,7,9),true,(5057/15625)⟩,
   ⟨areaIndex (4,7,9),true,(331389/1000000)⟩, ⟨areaIndex (2,8,9),true,(32267/100000)⟩, ⟨areaIndex (2,8,9),false,(134867/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[169, 184, 10, 45, 207, 195, 13],⟨areaIndex (3,4,8),true,(162039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[12, 8, 5, 199, 231, 1, 42],⟨areaIndex (0,1,7),true,(144359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[13, 9, 6, 200, 33, 5, 16],⟨areaIndex (0,5,7),true,(8163/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[14, 10, 7, 201, 113, 23, 47],⟨areaIndex (1,4,7),true,(304671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[15, 11, 8, 202, 141, 6, 47],⟨areaIndex (1,5,7),true,(348459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[43, 12, 21, 192, 38, 3, 46],⟨areaIndex (0,1,8),true,(154129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[44, 13, 22, 193, 229, 3, 20],⟨areaIndex (0,5,8),true,(34127/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[45, 14, 23, 194, 219, 2, 50],⟨areaIndex (1,5,8),true,(69047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[46, 15, 24, 195, 100, 32, 50],⟨areaIndex (2,5,8),true,(45827/200000)⟩⟩, .regular ⟨.polynomial 34,[27, 196],⟨areaIndex (1,4,9),true,(185343/250000)⟩⟩,
   .regular ⟨.polynomial 36,[208, 27],⟨areaIndex (2,5,9),true,(707341/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 230, 220],⟨areaIndex (0,1,9),true,(330359/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(330359/1000000)⟩, ⟨areaIndex (2,5,9),true,(707341/1000000)⟩, ⟨areaIndex (1,4,9),true,(185343/250000)⟩,
   ⟨areaIndex (2,5,8),true,(45827/200000)⟩, ⟨areaIndex (1,5,8),true,(69047/250000)⟩, ⟨areaIndex (0,5,8),true,(34127/200000)⟩,
   ⟨areaIndex (0,1,8),true,(154129/1000000)⟩, ⟨areaIndex (1,5,7),true,(348459/1000000)⟩, ⟨areaIndex (1,4,7),true,(304671/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(8163/40000)⟩, ⟨areaIndex (0,1,7),true,(144359/1000000)⟩, ⟨areaIndex (3,4,8),true,(162039/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[236, 5, 33],⟨areaIndex (0,3,5),true,(1591/4000)⟩⟩, .regular ⟨.polynomial 39,[6, 39, 197],⟨areaIndex (0,5,9),true,(50071/125000)⟩⟩,
   .regular ⟨.polynomial 0,[188, 10, 223],⟨areaIndex (4,7,9),false,(49667/100000)⟩⟩, .regular ⟨.polynomial 42,[10, 224, 23],⟨areaIndex (1,5,9),true,(765107/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[189, 11, 225],⟨areaIndex (5,7,9),false,(8312/15625)⟩⟩, .regular ⟨.polynomial 45,[215, 21, 24],⟨areaIndex (2,8,9),true,(2611/8000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 47, 205],⟨areaIndex (3,4,7),true,(379419/1000000)⟩⟩, .regular ⟨.polynomial 47,[206, 35, 26],⟨areaIndex (4,7,9),true,(16749/50000)⟩⟩,
   .regular ⟨.polynomial 67,[37, 204, 27],⟨areaIndex (5,7,9),true,(327239/1000000)⟩⟩, .regular ⟨.polynomial 62,[249, 11, 9, 233, 194],⟨areaIndex (0,1,4),true,(1667/15625)⟩⟩,
   .regular ⟨.polynomial 8,[47, 38, 222, 209, 7],⟨areaIndex (2,4,8),true,(16601/100000)⟩⟩, .regular ⟨.polynomial 49,[251, 12, 9, 160, 196],⟨areaIndex (0,2,5),true,(182387/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(182387/1000000)⟩, ⟨areaIndex (2,4,8),true,(16601/100000)⟩, ⟨areaIndex (0,1,4),true,(1667/15625)⟩,
   ⟨areaIndex (5,7,9),true,(327239/1000000)⟩, ⟨areaIndex (4,7,9),true,(16749/50000)⟩, ⟨areaIndex (3,4,7),true,(379419/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(2611/8000)⟩, ⟨areaIndex (5,7,9),false,(8312/15625)⟩, ⟨areaIndex (1,5,9),true,(765107/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(49667/100000)⟩, ⟨areaIndex (0,5,9),true,(50071/125000)⟩, ⟨areaIndex (0,3,5),true,(1591/4000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 9,[238, 4, 233, 5, 30],⟨areaIndex (3,7,9),true,(70687/500000)⟩⟩, .regular ⟨.polynomial 63,[231, 212, 223, 6, 30],⟨areaIndex (3,7,8),true,(130401/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[242, 6, 235, 226, 200],⟨areaIndex (2,7,9),true,(107/1000)⟩⟩, .regular ⟨.polynomial 50,[39, 215, 11, 40, 201],⟨areaIndex (3,5,9),true,(2132/15625)⟩⟩,
   .regular ⟨.polynomial 51,[0, 22, 12, 252, 40, 21, 205],⟨areaIndex (0,8,9),true,(148649/1000000)⟩⟩, .regular ⟨.polynomial 53,[216, 245, 227, 19, 6, 238, 30],⟨areaIndex (2,4,7),true,(80559/500000)⟩⟩,
   .regular ⟨.polynomial 64,[47, 246, 228, 14, 21, 239, 31],⟨areaIndex (2,5,7),true,(177441/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 235, 46, 249, 19, 238, 205],⟨areaIndex (0,2,3),true,(387869/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 5, 47, 249, 20, 2, 206],⟨areaIndex (0,2,7),true,(112419/1000000)⟩⟩, .regular ⟨.polynomial 68,[11, 8, 48, 247, 21, 14, 207],⟨areaIndex (0,3,7),true,(197157/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 223, 21, 11, 10, 33, 170],⟨areaIndex (0,4,8),true,(29031/200000)⟩⟩, .regular ⟨.polynomial 18,[250, 219, 48, 27, 47, 224, 209],⟨areaIndex (3,5,8),true,(28797/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(28797/200000)⟩, ⟨areaIndex (0,4,8),true,(29031/200000)⟩, ⟨areaIndex (0,3,7),true,(197157/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(112419/1000000)⟩, ⟨areaIndex (0,2,3),true,(387869/1000000)⟩, ⟨areaIndex (2,5,7),true,(177441/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(80559/500000)⟩, ⟨areaIndex (0,8,9),true,(148649/1000000)⟩, ⟨areaIndex (3,5,9),true,(2132/15625)⟩,
   ⟨areaIndex (2,7,9),true,(107/1000)⟩, ⟨areaIndex (3,7,8),true,(130401/1000000)⟩, ⟨areaIndex (3,7,9),true,(70687/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 57,[32, 220, 223, 20, 54, 224, 19],⟨areaIndex (1,4,8),true,(105881/500000)⟩⟩, .regular ⟨.polynomial 58,[7, 221, 224, 26, 235, 225, 20],⟨areaIndex (2,4,8),true,(42021/250000)⟩⟩,
   .regular ⟨.polynomial 19,[256, 225, 253, 236, 148, 12, 210],⟨areaIndex (1,7,8),true,(17907/125000)⟩⟩, .regular ⟨.polynomial 65,[251, 46, 227, 0, 23, 226, 213],⟨areaIndex (5,7,8),true,(13679/125000)⟩⟩,
   .regular ⟨.polynomial 21,[247, 224, 235, 22, 132, 231, 176],⟨areaIndex (4,8,9),true,(11569/100000)⟩⟩, .regular ⟨.polynomial 69,[8, 7, 247],⟨areaIndex (0,2,3),true,(25161/62500)⟩⟩,
   .regular ⟨.polynomial 23,[7, 13, 1],⟨areaIndex (0,4,9),true,(204747/500000)⟩⟩, .regular ⟨.polynomial 24,[36, 14, 227],⟨areaIndex (0,5,9),true,(103071/250000)⟩⟩,
   .regular ⟨.polynomial 59,[259, 56, 218],⟨areaIndex (3,4,9),true,(132999/1000000)⟩⟩, .regular ⟨.polynomial 25,[259, 254, 20],⟨areaIndex (1,3,9),true,(163687/500000)⟩⟩,
   .regular ⟨.polynomial 70,[41, 255, 25],⟨areaIndex (1,5,9),true,(384349/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 217, 6],⟨areaIndex (2,8,9),false,(533203/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(533203/1000000)⟩, ⟨areaIndex (1,5,9),true,(384349/500000)⟩, ⟨areaIndex (1,3,9),true,(163687/500000)⟩,
   ⟨areaIndex (3,4,9),true,(132999/1000000)⟩, ⟨areaIndex (0,5,9),true,(103071/250000)⟩, ⟨areaIndex (0,4,9),true,(204747/500000)⟩,
   ⟨areaIndex (0,2,3),true,(25161/62500)⟩, ⟨areaIndex (4,8,9),true,(11569/100000)⟩, ⟨areaIndex (5,7,8),true,(13679/125000)⟩,
   ⟨areaIndex (1,7,8),true,(17907/125000)⟩, ⟨areaIndex (2,4,8),true,(42021/250000)⟩, ⟨areaIndex (1,4,8),true,(105881/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[246, 21, 55],⟨areaIndex (2,8,9),true,(81687/250000)⟩⟩, .regular ⟨.polynomial 29,[236, 8, 56],⟨areaIndex (4,7,9),true,(167719/500000)⟩⟩,
   .regular ⟨.polynomial 66,[10, 234, 57],⟨areaIndex (5,7,9),true,(16459/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[231, 50, 16, 275, 270, 26, 1],⟨areaIndex (7,8,9),true,(5147/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[231, 16, 45, 276, 40, 6, 5],⟨areaIndex (1,8,9),true,(93623/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[227, 3, 262, 49, 227],⟨areaIndex (1,4,7),false,(465903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[228, 4, 263, 50, 164, 224],⟨areaIndex (2,4,7),false,(332093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[229, 5, 264, 51, 271, 255],⟨areaIndex (2,7,9),true,(13381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, true⟩,[230, 15, 3, 19, 10, 11],⟨areaIndex (3,8,9),true,(98039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[227, 16, 8, 19, 33, 280, 13],⟨areaIndex (0,5,8),true,(171347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[227, 242, 9, 49, 265, 253, 13],⟨areaIndex (3,4,8),true,(41401/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 7, 3, 257, 289, 53, 47],⟨areaIndex (0,1,7),true,(9167/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(9167/62500)⟩, ⟨areaIndex (3,4,8),true,(41401/250000)⟩, ⟨areaIndex (0,5,8),true,(171347/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(98039/1000000)⟩, ⟨areaIndex (2,7,9),true,(13381/125000)⟩, ⟨areaIndex (2,4,7),false,(332093/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(465903/1000000)⟩, ⟨areaIndex (1,8,9),true,(93623/250000)⟩, ⟨areaIndex (7,8,9),true,(5147/40000)⟩,
   ⟨areaIndex (5,7,9),true,(16459/50000)⟩, ⟨areaIndex (4,7,9),true,(167719/500000)⟩, ⟨areaIndex (2,8,9),true,(81687/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[12, 8, 4, 258, 36, 2, 16],⟨areaIndex (0,5,7),true,(108017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 9, 5, 259, 171, 24, 51],⟨areaIndex (1,4,7),true,(78299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[14, 10, 6, 260, 199, 54, 15],⟨areaIndex (1,5,7),true,(362769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[48, 11, 22, 250, 41, 3, 51],⟨areaIndex (0,1,8),true,(157883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[49, 12, 23, 251, 287, 3, 20],⟨areaIndex (0,5,8),true,(181443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,3, true⟩,[50, 13, 24, 252, 243, 279, 19],⟨areaIndex (1,3,8),false,(108899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[51, 14, 25, 253, 4, 56],⟨areaIndex (1,4,8),true,(52943/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[52, 15, 26, 254, 279, 4, 20],⟨areaIndex (1,5,8),true,(2897/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[53, 16, 27, 255, 160, 37, 57],⟨areaIndex (2,5,8),true,(4727/20000)⟩⟩, .regular ⟨.polynomial 34,[30, 256],⟨areaIndex (1,4,9),true,(371553/500000)⟩⟩,
   .regular ⟨.polynomial 36,[268, 30],⟨areaIndex (2,5,9),true,(354641/500000)⟩⟩, .regular ⟨.polynomial 37,[11, 290, 280],⟨areaIndex (0,1,9),true,(5198/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(5198/15625)⟩, ⟨areaIndex (2,5,9),true,(354641/500000)⟩, ⟨areaIndex (1,4,9),true,(371553/500000)⟩,
   ⟨areaIndex (2,5,8),true,(4727/20000)⟩, ⟨areaIndex (1,5,8),true,(2897/10000)⟩, ⟨areaIndex (1,4,8),true,(52943/250000)⟩,
   ⟨areaIndex (1,3,8),false,(108899/250000)⟩, ⟨areaIndex (0,5,8),true,(181443/1000000)⟩, ⟨areaIndex (0,1,8),true,(157883/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(362769/1000000)⟩, ⟨areaIndex (1,4,7),true,(78299/250000)⟩, ⟨areaIndex (0,5,7),true,(108017/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[296, 7, 36],⟨areaIndex (0,3,5),true,(104607/250000)⟩⟩, .regular ⟨.polynomial 39,[8, 44, 257],⟨areaIndex (0,5,9),true,(105773/250000)⟩⟩,
   .regular ⟨.polynomial 0,[248, 12, 283],⟨areaIndex (4,7,9),false,(97629/200000)⟩⟩, .regular ⟨.polynomial 41,[249, 8, 34],⟨areaIndex (1,8,9),false,(566879/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 285, 25],⟨areaIndex (1,5,9),true,(784949/1000000)⟩⟩, .regular ⟨.polynomial 42,[250, 14, 286],⟨areaIndex (5,7,9),false,(258829/500000)⟩⟩,
   .regular ⟨.polynomial 45,[276, 22, 26],⟨areaIndex (2,8,9),true,(328723/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 53, 266],⟨areaIndex (3,4,7),true,(77801/200000)⟩⟩,
   .regular ⟨.polynomial 47,[267, 39, 28],⟨areaIndex (4,7,9),true,(67473/200000)⟩⟩, .regular ⟨.polynomial 67,[41, 265, 29],⟨areaIndex (5,7,9),true,(331107/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[60, 36, 10, 297, 256],⟨areaIndex (0,1,3),true,(150647/500000)⟩⟩, .regular ⟨.polynomial 62,[311, 13, 11, 295, 256],⟨areaIndex (0,1,4),true,(3347/31250)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(3347/31250)⟩, ⟨areaIndex (0,1,3),true,(150647/500000)⟩, ⟨areaIndex (5,7,9),true,(331107/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(67473/200000)⟩, ⟨areaIndex (3,4,7),true,(77801/200000)⟩, ⟨areaIndex (2,8,9),true,(328723/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(258829/500000)⟩, ⟨areaIndex (1,5,9),true,(784949/1000000)⟩, ⟨areaIndex (1,8,9),false,(566879/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(97629/200000)⟩, ⟨areaIndex (0,5,9),true,(105773/250000)⟩, ⟨areaIndex (0,3,5),true,(104607/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[54, 43, 284, 271, 9],⟨areaIndex (2,4,8),true,(170403/1000000)⟩⟩, .regular ⟨.polynomial 49,[313, 14, 11, 222, 258],⟨areaIndex (0,2,5),true,(189029/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[300, 5, 295, 6, 32],⟨areaIndex (3,7,9),true,(4531/31250)⟩⟩, .regular ⟨.polynomial 63,[293, 274, 285, 7, 32],⟨areaIndex (3,7,8),true,(134981/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[304, 7, 297, 288, 262],⟨areaIndex (2,7,9),true,(6703/62500)⟩⟩, .regular ⟨.polynomial 50,[43, 277, 12, 44, 263],⟨areaIndex (3,5,9),true,(150773/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 26, 13, 314, 44, 25, 267],⟨areaIndex (0,8,9),true,(78877/500000)⟩⟩, .regular ⟨.polynomial 53,[278, 307, 289, 21, 6, 300, 15],⟨areaIndex (2,4,7),true,(41281/250000)⟩⟩,
   .regular ⟨.polynomial 64,[52, 308, 290, 15, 23, 301, 16],⟨areaIndex (2,5,7),true,(185503/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 291, 317, 310, 29, 299, 27],⟨areaIndex (0,2,7),true,(11789/100000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 7, 51, 308, 22, 14, 268],⟨areaIndex (0,3,7),true,(40929/200000)⟩⟩, .regular ⟨.polynomial 56,[53, 284, 22, 10, 9, 36, 231],⟨areaIndex (0,4,8),true,(38601/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(38601/250000)⟩, ⟨areaIndex (0,3,7),true,(40929/200000)⟩, ⟨areaIndex (0,2,7),true,(11789/100000)⟩,
   ⟨areaIndex (2,5,7),true,(185503/1000000)⟩, ⟨areaIndex (2,4,7),true,(41281/250000)⟩, ⟨areaIndex (0,8,9),true,(78877/500000)⟩,
   ⟨areaIndex (3,5,9),true,(150773/1000000)⟩, ⟨areaIndex (2,7,9),true,(6703/62500)⟩, ⟨areaIndex (3,7,8),true,(134981/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(4531/31250)⟩, ⟨areaIndex (0,2,5),true,(189029/1000000)⟩, ⟨areaIndex (2,4,8),true,(170403/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[311, 280, 51, 28, 50, 285, 270],⟨areaIndex (3,5,8),true,(30087/200000)⟩⟩, .regular ⟨.polynomial 57,[35, 281, 284, 20, 58, 285, 19],⟨areaIndex (1,4,8),true,(13939/62500)⟩⟩,
   .regular ⟨.polynomial 58,[6, 282, 285, 27, 296, 286, 20],⟨areaIndex (2,4,8),true,(173799/1000000)⟩⟩, .regular ⟨.polynomial 19,[317, 286, 314, 297, 209, 11, 271],⟨areaIndex (1,7,8),true,(5783/40000)⟩⟩,
   .regular ⟨.polynomial 65,[312, 48, 288, 0, 23, 287, 274],⟨areaIndex (5,7,8),true,(5593/50000)⟩⟩, .regular ⟨.polynomial 21,[308, 285, 296, 22, 193, 44, 237],⟨areaIndex (4,8,9),true,(11653/100000)⟩⟩,
   .regular ⟨.polynomial 69,[8, 7, 308],⟨areaIndex (0,2,3),true,(83107/200000)⟩⟩, .regular ⟨.polynomial 23,[7, 12, 1],⟨areaIndex (0,4,9),true,(26793/62500)⟩⟩,
   .regular ⟨.polynomial 24,[39, 13, 288],⟨areaIndex (0,5,9),true,(432197/1000000)⟩⟩, .regular ⟨.polynomial 59,[320, 59, 279],⟨areaIndex (3,4,9),true,(138031/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[320, 315, 19],⟨areaIndex (1,3,9),true,(20687/62500)⟩⟩, .regular ⟨.polynomial 60,[45, 316, 26],⟨areaIndex (1,4,9),true,(743561/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(743561/1000000)⟩, ⟨areaIndex (1,3,9),true,(20687/62500)⟩, ⟨areaIndex (3,4,9),true,(138031/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(432197/1000000)⟩, ⟨areaIndex (0,4,9),true,(26793/62500)⟩, ⟨areaIndex (0,2,3),true,(83107/200000)⟩,
   ⟨areaIndex (4,8,9),true,(11653/100000)⟩, ⟨areaIndex (5,7,8),true,(5593/50000)⟩, ⟨areaIndex (1,7,8),true,(5783/40000)⟩,
   ⟨areaIndex (2,4,8),true,(173799/1000000)⟩, ⟨areaIndex (1,4,8),true,(13939/62500)⟩, ⟨areaIndex (3,5,8),true,(30087/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 73,[10, 282, 6],⟨areaIndex (1,8,9),false,(554787/1000000)⟩⟩, .regular ⟨.polynomial 70,[46, 318, 27],⟨areaIndex (1,5,9),true,(196719/250000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 280, 8],⟨areaIndex (2,8,9),false,(65831/125000)⟩⟩, .regular ⟨.polynomial 28,[309, 22, 59],⟨areaIndex (2,8,9),true,(328923/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[299, 10, 60],⟨areaIndex (4,7,9),true,(67641/200000)⟩⟩, .regular ⟨.polynomial 66,[12, 297, 61],⟨areaIndex (5,7,9),true,(66707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[294, 55, 18, 338, 333, 27, 1],⟨areaIndex (7,8,9),true,(130199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[294, 18, 50, 339, 43, 8, 5],⟨areaIndex (1,8,9),true,(379447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[290, 3, 325, 54, 290],⟨areaIndex (1,4,7),false,(14473/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[291, 4, 326, 55, 227, 287],⟨areaIndex (2,4,7),false,(164397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[292, 5, 327, 56, 334, 318],⟨areaIndex (2,7,9),true,(13417/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[293, 17, 3, 21, 293],⟨areaIndex (1,4,8),false,(99591/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(99591/250000)⟩, ⟨areaIndex (2,7,9),true,(13417/125000)⟩, ⟨areaIndex (2,4,7),false,(164397/500000)⟩,
   ⟨areaIndex (1,4,7),false,(14473/31250)⟩, ⟨areaIndex (1,8,9),true,(379447/1000000)⟩, ⟨areaIndex (7,8,9),true,(130199/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(66707/200000)⟩, ⟨areaIndex (4,7,9),true,(67641/200000)⟩, ⟨areaIndex (2,8,9),true,(328923/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(65831/125000)⟩, ⟨areaIndex (1,5,9),true,(196719/250000)⟩, ⟨areaIndex (1,8,9),false,(554787/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,9, true⟩,[294, 18, 4, 22, 13, 14],⟨areaIndex (3,8,9),true,(10169/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[290, 305, 9, 52, 328, 316, 15],⟨areaIndex (3,4,8),true,(167253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 7, 3, 320, 352, 58, 50],⟨areaIndex (0,1,7),true,(148547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[12, 8, 4, 321, 37, 58, 18],⟨areaIndex (0,5,7),true,(113799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 9, 5, 322, 234, 26, 16],⟨areaIndex (1,4,7),true,(321443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[14, 10, 6, 323, 262, 57, 15],⟨areaIndex (1,5,7),true,(74173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[51, 11, 24, 313, 42, 3, 54],⟨areaIndex (0,1,8),true,(159971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[52, 12, 25, 314, 350, 3, 22],⟨areaIndex (0,5,8),true,(94877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,3, true⟩,[53, 13, 26, 315, 306, 342, 21],⟨areaIndex (1,3,8),false,(106299/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[54, 14, 27, 316, 341, 3, 19],⟨areaIndex (1,5,8),true,(4668/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[55, 15, 28, 317, 222, 37, 59],⟨areaIndex (2,5,8),true,(241007/1000000)⟩⟩, .regular ⟨.polynomial 36,[329, 30],⟨areaIndex (2,5,9),true,(71171/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(71171/100000)⟩, ⟨areaIndex (2,5,8),true,(241007/1000000)⟩, ⟨areaIndex (1,5,8),true,(4668/15625)⟩,
   ⟨areaIndex (1,3,8),false,(106299/250000)⟩, ⟨areaIndex (0,5,8),true,(94877/500000)⟩, ⟨areaIndex (0,1,8),true,(159971/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(74173/200000)⟩, ⟨areaIndex (1,4,7),true,(321443/1000000)⟩, ⟨areaIndex (0,5,7),true,(113799/500000)⟩,
   ⟨areaIndex (0,1,7),true,(148547/1000000)⟩, ⟨areaIndex (3,4,8),true,(167253/1000000)⟩, ⟨areaIndex (3,8,9),true,(10169/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[9, 351, 341],⟨areaIndex (0,1,9),true,(334547/1000000)⟩⟩, .regular ⟨.polynomial 38,[357, 5, 36],⟨areaIndex (0,3,5),true,(433189/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 43, 318],⟨areaIndex (0,5,9),true,(110127/250000)⟩⟩, .regular ⟨.polynomial 0,[10, 344, 22],⟨areaIndex (1,4,9),true,(94081/125000)⟩⟩,
   .regular ⟨.polynomial 0,[310, 11, 345],⟨areaIndex (4,7,9),false,(239949/500000)⟩⟩, .regular ⟨.polynomial 42,[11, 346, 23],⟨areaIndex (1,5,9),true,(3987/5000)⟩⟩,
   .regular ⟨.polynomial 42,[311, 12, 347],⟨areaIndex (5,7,9),false,(254781/500000)⟩⟩, .regular ⟨.polynomial 45,[337, 20, 24],⟨areaIndex (2,8,9),true,(66107/200000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 52, 327],⟨areaIndex (3,4,7),true,(197617/500000)⟩⟩, .regular ⟨.polynomial 47,[328, 39, 26],⟨areaIndex (4,7,9),true,(339729/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[41, 326, 27],⟨areaIndex (5,7,9),true,(335059/1000000)⟩⟩, .regular ⟨.polynomial 71,[59, 36, 10, 358, 317],⟨areaIndex (0,1,3),true,(151679/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(151679/500000)⟩, ⟨areaIndex (5,7,9),true,(335059/1000000)⟩, ⟨areaIndex (4,7,9),true,(339729/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(197617/500000)⟩, ⟨areaIndex (2,8,9),true,(66107/200000)⟩, ⟨areaIndex (5,7,9),false,(254781/500000)⟩,
   ⟨areaIndex (1,5,9),true,(3987/5000)⟩, ⟨areaIndex (4,7,9),false,(239949/500000)⟩, ⟨areaIndex (1,4,9),true,(94081/125000)⟩,
   ⟨areaIndex (0,5,9),true,(110127/250000)⟩, ⟨areaIndex (0,3,5),true,(433189/1000000)⟩, ⟨areaIndex (0,1,9),true,(334547/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 62,[372, 8, 11, 356, 317],⟨areaIndex (0,1,4),true,(108219/1000000)⟩⟩, .regular ⟨.polynomial 74,[357, 39, 9, 340, 323],⟨areaIndex (4,5,9),true,(23643/250000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 44, 346, 333, 9],⟨areaIndex (2,4,8),true,(87293/500000)⟩⟩, .regular ⟨.polynomial 49,[375, 15, 12, 284, 320],⟨areaIndex (0,2,5),true,(48563/250000)⟩⟩,
   .regular ⟨.polynomial 9,[362, 6, 357, 7, 31],⟨areaIndex (3,7,9),true,(2306/15625)⟩⟩, .regular ⟨.polynomial 63,[355, 336, 347, 8, 31],⟨areaIndex (3,7,8),true,(138097/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[50, 48, 34, 337, 30],⟨areaIndex (7,8,9),true,(1047/8000)⟩⟩, .regular ⟨.polynomial 11,[367, 9, 360, 351, 325],⟨areaIndex (2,7,9),true,(53747/500000)⟩⟩,
   .regular ⟨.polynomial 50,[45, 6, 14, 46, 326],⟨areaIndex (3,5,9),true,(15807/100000)⟩⟩, .regular ⟨.polynomial 51,[0, 26, 15, 377, 46, 25, 330],⟨areaIndex (0,8,9),true,(81931/500000)⟩⟩,
   .regular ⟨.polynomial 53,[341, 370, 352, 18, 7, 363, 45],⟨areaIndex (2,4,7),true,(171023/1000000)⟩⟩, .regular ⟨.polynomial 72,[11, 353, 379, 372, 28, 361, 26],⟨areaIndex (0,2,7),true,(121681/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(121681/1000000)⟩, ⟨areaIndex (2,4,7),true,(171023/1000000)⟩, ⟨areaIndex (0,8,9),true,(81931/500000)⟩,
   ⟨areaIndex (3,5,9),true,(15807/100000)⟩, ⟨areaIndex (2,7,9),true,(53747/500000)⟩, ⟨areaIndex (7,8,9),true,(1047/8000)⟩,
   ⟨areaIndex (3,7,8),true,(138097/1000000)⟩, ⟨areaIndex (3,7,9),true,(2306/15625)⟩, ⟨areaIndex (0,2,5),true,(48563/250000)⟩,
   ⟨areaIndex (2,4,8),true,(87293/500000)⟩, ⟨areaIndex (4,5,9),true,(23643/250000)⟩, ⟨areaIndex (0,1,4),true,(108219/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 68,[11, 7, 52, 370, 23, 15, 330],⟨areaIndex (0,3,7),true,(210281/1000000)⟩⟩, .regular ⟨.polynomial 56,[54, 346, 23, 10, 9, 35, 293],⟨areaIndex (0,4,8),true,(161811/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[373, 342, 52, 28, 51, 347, 332],⟨areaIndex (3,5,8),true,(76919/500000)⟩⟩, .regular ⟨.polynomial 57,[34, 343, 346, 21, 59, 13, 20],⟨areaIndex (1,4,8),true,(28879/125000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 344, 347, 28, 358, 14, 21],⟨areaIndex (2,4,8),true,(178367/1000000)⟩⟩, .regular ⟨.polynomial 19,[379, 348, 376, 359, 271, 11, 333],⟨areaIndex (1,7,8),true,(2273/15625)⟩⟩,
   .regular ⟨.polynomial 65,[374, 11, 16, 0, 24, 349, 336],⟨areaIndex (5,7,8),true,(28441/250000)⟩⟩, .regular ⟨.polynomial 21,[370, 347, 358, 23, 255, 42, 299],⟨areaIndex (4,8,9),true,(2343/20000)⟩⟩,
   .regular ⟨.polynomial 69,[8, 7, 370],⟨areaIndex (0,2,3),true,(212481/500000)⟩⟩, .regular ⟨.polynomial 24,[37, 11, 349],⟨areaIndex (0,5,9),true,(55827/125000)⟩⟩,
   .regular ⟨.polynomial 59,[381, 59, 340],⟨areaIndex (3,4,9),true,(141649/1000000)⟩⟩, .regular ⟨.polynomial 25,[381, 376, 18],⟨areaIndex (1,3,9),true,(20849/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(20849/62500)⟩, ⟨areaIndex (3,4,9),true,(141649/1000000)⟩, ⟨areaIndex (0,5,9),true,(55827/125000)⟩,
   ⟨areaIndex (0,2,3),true,(212481/500000)⟩, ⟨areaIndex (4,8,9),true,(2343/20000)⟩, ⟨areaIndex (5,7,8),true,(28441/250000)⟩,
   ⟨areaIndex (1,7,8),true,(2273/15625)⟩, ⟨areaIndex (2,4,8),true,(178367/1000000)⟩, ⟨areaIndex (1,4,8),true,(28879/125000)⟩,
   ⟨areaIndex (3,5,8),true,(76919/500000)⟩, ⟨areaIndex (0,4,8),true,(161811/1000000)⟩, ⟨areaIndex (0,3,7),true,(210281/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 60,[43, 377, 26],⟨areaIndex (1,4,9),true,(188543/250000)⟩⟩, .regular ⟨.polynomial 73,[9, 343, 5],⟨areaIndex (1,8,9),false,(546159/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[44, 379, 27],⟨areaIndex (1,5,9),true,(199731/250000)⟩⟩, .regular ⟨.polynomial 27,[10, 341, 7],⟨areaIndex (2,8,9),false,(26073/50000)⟩⟩,
   .regular ⟨.polynomial 28,[370, 20, 21],⟨areaIndex (2,8,9),true,(331369/1000000)⟩⟩, .regular ⟨.polynomial 29,[360, 9, 22],⟨areaIndex (4,7,9),true,(13641/40000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 358, 23],⟨areaIndex (5,7,9),true,(337639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[355, 53, 17, 399, 394, 26, 1],⟨areaIndex (7,8,9),true,(131487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[355, 17, 48, 400, 43, 8, 5],⟨areaIndex (1,8,9),true,(382919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[351, 3, 386, 52, 351],⟨areaIndex (1,4,7),false,(115079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[352, 4, 387, 53, 288, 348],⟨areaIndex (2,4,7),false,(40679/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[353, 5, 388, 54, 395, 379],⟨areaIndex (2,7,9),true,(107629/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(107629/1000000)⟩, ⟨areaIndex (2,4,7),false,(40679/125000)⟩, ⟨areaIndex (1,4,7),false,(115079/250000)⟩,
   ⟨areaIndex (1,8,9),true,(382919/1000000)⟩, ⟨areaIndex (7,8,9),true,(131487/1000000)⟩, ⟨areaIndex (5,7,9),true,(337639/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(13641/40000)⟩, ⟨areaIndex (2,8,9),true,(331369/1000000)⟩, ⟨areaIndex (2,8,9),false,(26073/50000)⟩,
   ⟨areaIndex (1,5,9),true,(199731/250000)⟩, ⟨areaIndex (1,8,9),false,(546159/1000000)⟩, ⟨areaIndex (1,4,9),true,(188543/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[354, 16, 3, 20, 354],⟨areaIndex (1,4,8),false,(12321/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, true⟩,[355, 17, 4, 21, 13, 14],⟨areaIndex (3,8,9),true,(13043/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[351, 366, 9, 51, 389, 377, 15],⟨areaIndex (3,4,8),true,(168461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[11, 7, 3, 381, 413, 56, 50],⟨areaIndex (0,1,7),true,(149901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[12, 8, 4, 382, 36, 56, 18],⟨areaIndex (0,5,7),true,(118349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[13, 9, 5, 383, 295, 25, 16],⟨areaIndex (1,4,7),true,(16447/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[14, 10, 6, 384, 323, 56, 15],⟨areaIndex (1,5,7),true,(187901/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[50, 11, 23, 374, 42, 3, 54],⟨areaIndex (0,1,8),true,(81127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[51, 12, 24, 375, 411, 3, 22],⟨areaIndex (0,5,8),true,(98303/500000)⟩⟩, .regular ⟨.polynomial 36,[387, 26],⟨areaIndex (2,5,9),true,(356807/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 409, 399],⟨areaIndex (0,1,9),true,(335901/1000000)⟩⟩, .regular ⟨.polynomial 38,[415, 2, 32],⟨areaIndex (0,3,5),true,(110861/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(110861/250000)⟩, ⟨areaIndex (0,1,9),true,(335901/1000000)⟩, ⟨areaIndex (2,5,9),true,(356807/500000)⟩,
   ⟨areaIndex (0,5,8),true,(98303/500000)⟩, ⟨areaIndex (0,1,8),true,(81127/500000)⟩, ⟨areaIndex (1,5,7),true,(187901/500000)⟩,
   ⟨areaIndex (1,4,7),true,(16447/50000)⟩, ⟨areaIndex (0,5,7),true,(118349/500000)⟩, ⟨areaIndex (0,1,7),true,(149901/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(168461/1000000)⟩, ⟨areaIndex (3,8,9),true,(13043/125000)⟩, ⟨areaIndex (1,4,8),false,(12321/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 39,[3, 38, 376],⟨areaIndex (0,5,9),true,(113367/250000)⟩⟩, .regular ⟨.polynomial 0,[7, 402, 19],⟨areaIndex (1,4,9),true,(152593/200000)⟩⟩,
   .regular ⟨.polynomial 0,[368, 8, 403],⟨areaIndex (4,7,9),false,(472401/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 404, 20],⟨areaIndex (1,5,9),true,(806441/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[369, 9, 405],⟨areaIndex (5,7,9),false,(4037/8000)⟩⟩, .regular ⟨.polynomial 45,[395, 17, 21],⟨areaIndex (2,8,9),true,(83029/250000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 48, 385],⟨areaIndex (3,4,7),true,(199779/500000)⟩⟩, .regular ⟨.polynomial 47,[386, 35, 23],⟨areaIndex (4,7,9),true,(341637/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[37, 384, 24],⟨areaIndex (5,7,9),true,(338251/1000000)⟩⟩, .regular ⟨.polynomial 62,[429, 7, 10, 413, 374],⟨areaIndex (0,1,4),true,(13669/125000)⟩⟩,
   .regular ⟨.polynomial 76,[417, 6, 34, 414, 376],⟨areaIndex (1,3,5),true,(675117/1000000)⟩⟩, .regular ⟨.polynomial 77,[313, 57, 415, 403, 377],⟨areaIndex (2,4,5),true,(108353/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(108353/1000000)⟩, ⟨areaIndex (1,3,5),true,(675117/1000000)⟩, ⟨areaIndex (0,1,4),true,(13669/125000)⟩,
   ⟨areaIndex (5,7,9),true,(338251/1000000)⟩, ⟨areaIndex (4,7,9),true,(341637/1000000)⟩, ⟨areaIndex (3,4,7),true,(199779/500000)⟩,
   ⟨areaIndex (2,8,9),true,(83029/250000)⟩, ⟨areaIndex (5,7,9),false,(4037/8000)⟩, ⟨areaIndex (1,5,9),true,(806441/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(472401/1000000)⟩, ⟨areaIndex (1,4,9),true,(152593/200000)⟩, ⟨areaIndex (0,5,9),true,(113367/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 74,[416, 37, 10, 399, 382],⟨areaIndex (4,5,9),true,(96073/1000000)⟩⟩, .regular ⟨.polynomial 78,[417, 392, 19, 394, 24],⟨areaIndex (4,5,7),true,(6407/62500)⟩⟩,
   .regular ⟨.polynomial 8,[51, 42, 406, 393, 11],⟨areaIndex (2,4,8),true,(179037/1000000)⟩⟩, .regular ⟨.polynomial 49,[435, 17, 14, 344, 380],⟨areaIndex (0,2,5),true,(198149/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[422, 8, 417, 9, 30],⟨areaIndex (3,7,9),true,(149747/1000000)⟩⟩, .regular ⟨.polynomial 63,[415, 396, 407, 10, 30],⟨areaIndex (3,7,8),true,(3519/25000)⟩⟩,
   .regular ⟨.polynomial 75,[48, 46, 33, 397, 29],⟨areaIndex (7,8,9),true,(66773/500000)⟩⟩, .regular ⟨.polynomial 11,[427, 11, 420, 411, 385],⟨areaIndex (2,7,9),true,(26923/250000)⟩⟩,
   .regular ⟨.polynomial 50,[44, 7, 16, 45, 386],⟨areaIndex (3,5,9),true,(163561/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 25, 17, 437, 45, 24, 390],⟨areaIndex (0,8,9),true,(8439/50000)⟩⟩,
   .regular ⟨.polynomial 53,[401, 430, 412, 20, 7, 423, 44],⟨areaIndex (2,4,7),true,(2203/12500)⟩⟩, .regular ⟨.polynomial 16,[399, 29, 38, 9, 19, 402, 20],⟨areaIndex (1,5,8),true,(76653/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(76653/250000)⟩, ⟨areaIndex (2,4,7),true,(2203/12500)⟩, ⟨areaIndex (0,8,9),true,(8439/50000)⟩,
   ⟨areaIndex (3,5,9),true,(163561/1000000)⟩, ⟨areaIndex (2,7,9),true,(26923/250000)⟩, ⟨areaIndex (7,8,9),true,(66773/500000)⟩,
   ⟨areaIndex (3,7,8),true,(3519/25000)⟩, ⟨areaIndex (3,7,9),true,(149747/1000000)⟩, ⟨areaIndex (0,2,5),true,(198149/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(179037/1000000)⟩, ⟨areaIndex (4,5,7),true,(6407/62500)⟩, ⟨areaIndex (4,5,9),true,(96073/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 17,[400, 1, 18, 10, 26, 403, 21],⟨areaIndex (2,5,8),true,(61813/250000)⟩⟩, .regular ⟨.polynomial 56,[52, 406, 25, 10, 9, 34, 353],⟨areaIndex (0,4,8),true,(16791/100000)⟩⟩,
   .regular ⟨.polynomial 18,[433, 402, 51, 2, 50, 407, 392],⟨areaIndex (3,5,8),true,(156561/1000000)⟩⟩, .regular ⟨.polynomial 57,[33, 403, 406, 23, 57, 14, 22],⟨areaIndex (1,4,8),true,(236941/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 404, 407, 30, 418, 15, 23],⟨areaIndex (2,4,8),true,(181701/1000000)⟩⟩, .regular ⟨.polynomial 79,[439, 58, 18, 419, 358, 11, 357],⟨areaIndex (1,7,8),true,(147517/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[434, 11, 17, 0, 26, 409, 396],⟨areaIndex (5,7,8),true,(115483/1000000)⟩⟩, .regular ⟨.polynomial 21,[430, 407, 418, 25, 19, 41, 359],⟨areaIndex (4,8,9),true,(58839/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 10, 0],⟨areaIndex (0,4,9),true,(14199/31250)⟩⟩, .regular ⟨.polynomial 24,[36, 11, 409],⟨areaIndex (0,5,9),true,(229193/500000)⟩⟩,
   .regular ⟨.polynomial 59,[441, 58, 400],⟨areaIndex (3,4,9),true,(144241/1000000)⟩⟩, .regular ⟨.polynomial 25,[441, 436, 18],⟨areaIndex (1,3,9),true,(335747/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(335747/1000000)⟩, ⟨areaIndex (3,4,9),true,(144241/1000000)⟩, ⟨areaIndex (0,5,9),true,(229193/500000)⟩,
   ⟨areaIndex (0,4,9),true,(14199/31250)⟩, ⟨areaIndex (4,8,9),true,(58839/500000)⟩, ⟨areaIndex (5,7,8),true,(115483/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(147517/1000000)⟩, ⟨areaIndex (2,4,8),true,(181701/1000000)⟩, ⟨areaIndex (1,4,8),true,(236941/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(156561/1000000)⟩, ⟨areaIndex (0,4,8),true,(16791/100000)⟩, ⟨areaIndex (2,5,8),true,(61813/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 60,[42, 437, 28],⟨areaIndex (1,4,9),true,(763577/1000000)⟩⟩, .regular ⟨.polynomial 73,[9, 403, 5],⟨areaIndex (1,8,9),false,(269861/500000)⟩⟩,
   .regular ⟨.polynomial 70,[43, 439, 29],⟨areaIndex (1,5,9),true,(807053/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 401, 7],⟨areaIndex (2,8,9),false,(258799/500000)⟩⟩,
   .regular ⟨.polynomial 28,[430, 20, 21],⟨areaIndex (2,8,9),true,(167119/500000)⟩⟩, .regular ⟨.polynomial 29,[420, 9, 22],⟨areaIndex (4,7,9),true,(10757/31250)⟩⟩,
   .regular ⟨.polynomial 66,[11, 418, 23],⟨areaIndex (5,7,9),true,(342029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[414, 16, 46, 459, 44, 7, 4],⟨areaIndex (1,8,9),true,(96393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[410, 2, 445, 50, 410],⟨areaIndex (1,4,7),false,(457117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[411, 3, 446, 51, 347, 407],⟨areaIndex (2,4,7),false,(160809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[412, 4, 447, 52, 454, 438],⟨areaIndex (2,7,9),true,(107961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[413, 15, 3, 19, 413],⟨areaIndex (1,4,8),false,(391091/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(391091/1000000)⟩, ⟨areaIndex (2,7,9),true,(107961/1000000)⟩, ⟨areaIndex (2,4,7),false,(160809/500000)⟩,
   ⟨areaIndex (1,4,7),false,(457117/1000000)⟩, ⟨areaIndex (1,8,9),true,(96393/250000)⟩, ⟨areaIndex (5,7,9),true,(342029/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(10757/31250)⟩, ⟨areaIndex (2,8,9),true,(167119/500000)⟩, ⟨areaIndex (2,8,9),false,(258799/500000)⟩,
   ⟨areaIndex (1,5,9),true,(807053/1000000)⟩, ⟨areaIndex (1,8,9),false,(269861/500000)⟩, ⟨areaIndex (1,4,9),true,(763577/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,9, true⟩,[414, 16, 4, 20, 12, 13],⟨areaIndex (3,8,9),true,(106363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[410, 425, 8, 24, 448, 436, 14],⟨areaIndex (3,4,8),true,(33903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 31, 3, 440, 472, 54, 51],⟨areaIndex (0,1,7),true,(9443/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[11, 32, 4, 441, 35, 54, 17],⟨areaIndex (0,5,7),true,(244039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[12, 33, 5, 442, 354, 24, 15],⟨areaIndex (1,4,7),true,(83689/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[13, 34, 6, 443, 382, 29, 14],⟨areaIndex (1,5,7),true,(379637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[51, 35, 22, 433, 44, 3, 55],⟨areaIndex (0,1,8),true,(41087/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[52, 36, 23, 434, 470, 3, 21],⟨areaIndex (0,5,8),true,(202557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,3, true⟩,[53, 37, 24, 435, 426, 462, 20],⟨areaIndex (1,3,8),false,(16249/40000)⟩⟩, .regular ⟨.polynomial 36,[447, 26],⟨areaIndex (2,5,9),true,(715333/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 469, 459],⟨areaIndex (0,1,9),true,(5267/15625)⟩⟩, .regular ⟨.polynomial 39,[3, 37, 435],⟨areaIndex (0,5,9),true,(464337/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(464337/1000000)⟩, ⟨areaIndex (0,1,9),true,(5267/15625)⟩, ⟨areaIndex (2,5,9),true,(715333/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(16249/40000)⟩, ⟨areaIndex (0,5,8),true,(202557/1000000)⟩, ⟨areaIndex (0,1,8),true,(41087/250000)⟩,
   ⟨areaIndex (1,5,7),true,(379637/1000000)⟩, ⟨areaIndex (1,4,7),true,(83689/250000)⟩, ⟨areaIndex (0,5,7),true,(244039/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(9443/62500)⟩, ⟨areaIndex (3,4,8),true,(33903/200000)⟩, ⟨areaIndex (3,8,9),true,(106363/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 0,[7, 461, 18],⟨areaIndex (1,4,9),true,(38599/50000)⟩⟩, .regular ⟨.polynomial 0,[427, 8, 462],⟨areaIndex (4,7,9),false,(93317/200000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 463, 19],⟨areaIndex (1,5,9),true,(407333/500000)⟩⟩, .regular ⟨.polynomial 42,[428, 9, 464],⟨areaIndex (5,7,9),false,(50079/100000)⟩⟩,
   .regular ⟨.polynomial 45,[454, 17, 45],⟨areaIndex (2,8,9),true,(334507/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 47, 444],⟨areaIndex (3,4,7),true,(16131/40000)⟩⟩,
   .regular ⟨.polynomial 71,[56, 30, 7, 473, 432],⟨areaIndex (0,1,3),true,(153387/500000)⟩⟩, .regular ⟨.polynomial 62,[487, 6, 8, 471, 432],⟨areaIndex (0,1,4),true,(55171/500000)⟩⟩,
   .regular ⟨.polynomial 76,[475, 5, 32, 472, 434],⟨areaIndex (1,3,5),true,(10654/15625)⟩⟩, .regular ⟨.polynomial 77,[371, 56, 473, 461, 435],⟨areaIndex (2,4,5),true,(27193/250000)⟩⟩,
   .regular ⟨.polynomial 74,[474, 35, 9, 457, 440],⟨areaIndex (4,5,9),true,(24329/250000)⟩⟩, .regular ⟨.polynomial 78,[475, 450, 18, 452, 23],⟨areaIndex (4,5,7),true,(104729/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(104729/1000000)⟩, ⟨areaIndex (4,5,9),true,(24329/250000)⟩, ⟨areaIndex (2,4,5),true,(27193/250000)⟩,
   ⟨areaIndex (1,3,5),true,(10654/15625)⟩, ⟨areaIndex (0,1,4),true,(55171/500000)⟩, ⟨areaIndex (0,1,3),true,(153387/500000)⟩,
   ⟨areaIndex (3,4,7),true,(16131/40000)⟩, ⟨areaIndex (2,8,9),true,(334507/1000000)⟩, ⟨areaIndex (5,7,9),false,(50079/100000)⟩,
   ⟨areaIndex (1,5,9),true,(407333/500000)⟩, ⟨areaIndex (4,7,9),false,(93317/200000)⟩, ⟨areaIndex (1,4,9),true,(38599/50000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 8,[49, 40, 464, 451, 10],⟨areaIndex (2,4,8),true,(91389/500000)⟩⟩, .regular ⟨.polynomial 49,[493, 15, 13, 402, 438],⟨areaIndex (0,2,5),true,(50357/250000)⟩⟩,
   .regular ⟨.polynomial 9,[480, 32, 475, 8, 29],⟨areaIndex (3,7,9),true,(152077/1000000)⟩⟩, .regular ⟨.polynomial 63,[473, 454, 465, 9, 29],⟨areaIndex (3,7,8),true,(8969/62500)⟩⟩,
   .regular ⟨.polynomial 75,[46, 44, 32, 455, 28],⟨areaIndex (7,8,9),true,(68037/500000)⟩⟩, .regular ⟨.polynomial 50,[41, 6, 14, 42, 443],⟨areaIndex (3,5,9),true,(41981/250000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 23, 15, 494, 42, 22, 447],⟨areaIndex (0,8,9),true,(17307/100000)⟩⟩, .regular ⟨.polynomial 53,[458, 487, 469, 18, 6, 480, 41],⟨areaIndex (2,4,7),true,(9027/50000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 470, 496, 489, 25, 478, 23],⟨areaIndex (0,2,7),true,(32287/250000)⟩⟩, .regular ⟨.polynomial 68,[13, 6, 48, 487, 22, 15, 447],⟨areaIndex (0,3,7),true,(21801/100000)⟩⟩,
   .regular ⟨.polynomial 16,[458, 29, 38, 10, 19, 461, 20],⟨areaIndex (1,5,8),true,(4932/15625)⟩⟩, .regular ⟨.polynomial 17,[459, 3, 18, 11, 25, 462, 21],⟨areaIndex (2,5,8),true,(15853/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(15853/62500)⟩, ⟨areaIndex (1,5,8),true,(4932/15625)⟩, ⟨areaIndex (0,3,7),true,(21801/100000)⟩,
   ⟨areaIndex (0,2,7),true,(32287/250000)⟩, ⟨areaIndex (2,4,7),true,(9027/50000)⟩, ⟨areaIndex (0,8,9),true,(17307/100000)⟩,
   ⟨areaIndex (3,5,9),true,(41981/250000)⟩, ⟨areaIndex (7,8,9),true,(68037/500000)⟩, ⟨areaIndex (3,7,8),true,(8969/62500)⟩,
   ⟨areaIndex (3,7,9),true,(152077/1000000)⟩, ⟨areaIndex (0,2,5),true,(50357/250000)⟩, ⟨areaIndex (2,4,8),true,(91389/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 18,[491, 460, 49, 1, 48, 465, 450],⟨areaIndex (3,5,8),true,(39783/250000)⟩⟩, .regular ⟨.polynomial 57,[32, 461, 464, 22, 55, 14, 21],⟨areaIndex (1,4,8),true,(242121/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 462, 465, 28, 476, 15, 22],⟨areaIndex (2,4,8),true,(184441/1000000)⟩⟩, .regular ⟨.polynomial 79,[497, 56, 18, 477, 416, 11, 415],⟨areaIndex (1,7,8),true,(149581/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[492, 11, 17, 0, 25, 467, 454],⟨areaIndex (5,7,8),true,(117067/1000000)⟩⟩, .regular ⟨.polynomial 21,[488, 465, 476, 24, 19, 40, 417],⟨areaIndex (4,8,9),true,(59107/500000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 8, 488],⟨areaIndex (0,2,3),true,(220079/500000)⟩⟩, .regular ⟨.polynomial 24,[35, 12, 467],⟨areaIndex (0,5,9),true,(468627/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[499, 56, 458],⟨areaIndex (3,4,9),true,(36601/250000)⟩⟩, .regular ⟨.polynomial 25,[499, 494, 18],⟨areaIndex (1,3,9),true,(338077/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[8, 460, 4],⟨areaIndex (1,8,9),false,(267003/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 457, 5],⟨areaIndex (2,8,9),false,(257161/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(257161/500000)⟩, ⟨areaIndex (1,8,9),false,(267003/500000)⟩, ⟨areaIndex (1,3,9),true,(338077/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(36601/250000)⟩, ⟨areaIndex (0,5,9),true,(468627/1000000)⟩, ⟨areaIndex (0,2,3),true,(220079/500000)⟩,
   ⟨areaIndex (4,8,9),true,(59107/500000)⟩, ⟨areaIndex (5,7,8),true,(117067/1000000)⟩, ⟨areaIndex (1,7,8),true,(149581/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(184441/1000000)⟩, ⟨areaIndex (1,4,8),true,(242121/1000000)⟩, ⟨areaIndex (3,5,8),true,(39783/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 28,[486, 49, 19],⟨areaIndex (2,8,9),true,(67407/200000)⟩⟩, .regular ⟨.polynomial 29,[476, 7, 20],⟨areaIndex (4,7,9),true,(43411/125000)⟩⟩,
   .regular ⟨.polynomial 66,[9, 474, 21],⟨areaIndex (5,7,9),true,(346141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[470, 14, 43, 515, 40, 5, 36],⟨areaIndex (1,8,9),true,(6059/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[466, 2, 501, 47, 466],⟨areaIndex (1,4,7),false,(454053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[467, 3, 502, 48, 403, 463],⟨areaIndex (2,4,7),false,(63593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[468, 4, 503, 49, 510, 494],⟨areaIndex (2,7,9),true,(2707/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[469, 13, 3, 17, 469],⟨areaIndex (1,4,8),false,(388351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[469, 480, 4, 21, 469],⟨areaIndex (1,5,8),false,(492651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[466, 481, 8, 21, 504, 492, 12],⟨areaIndex (3,4,8),true,(170493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[10, 29, 3, 496, 528, 51, 47],⟨areaIndex (0,1,7),true,(38039/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[11, 30, 4, 497, 33, 51, 15],⟨areaIndex (0,5,7),true,(12499/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(12499/50000)⟩, ⟨areaIndex (0,1,7),true,(38039/250000)⟩, ⟨areaIndex (3,4,8),true,(170493/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(492651/1000000)⟩, ⟨areaIndex (1,4,8),false,(388351/1000000)⟩, ⟨areaIndex (2,7,9),true,(2707/25000)⟩,
   ⟨areaIndex (2,4,7),false,(63593/200000)⟩, ⟨areaIndex (1,4,7),false,(454053/1000000)⟩, ⟨areaIndex (1,8,9),true,(6059/15625)⟩,
   ⟨areaIndex (5,7,9),true,(346141/1000000)⟩, ⟨areaIndex (4,7,9),true,(43411/125000)⟩, ⟨areaIndex (2,8,9),true,(67407/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[12, 31, 5, 498, 410, 22, 47],⟨areaIndex (1,4,7),true,(42479/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[13, 32, 6, 499, 438, 26, 46],⟨areaIndex (1,5,7),true,(191787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[48, 33, 20, 489, 42, 3, 51],⟨areaIndex (0,1,8),true,(166131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[49, 34, 21, 490, 526, 3, 19],⟨areaIndex (0,5,8),true,(103821/500000)⟩⟩,
   .regular ⟨.polynomial 36,[502, 23],⟨areaIndex (2,5,9),true,(716917/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 524, 514],⟨areaIndex (0,1,9),true,(84539/250000)⟩⟩,
   .regular ⟨.polynomial 38,[530, 2, 29],⟨areaIndex (0,3,5),true,(229887/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 36, 491],⟨areaIndex (0,5,9),true,(29607/62500)⟩⟩,
   .regular ⟨.polynomial 0,[7, 517, 18],⟨areaIndex (1,4,9),true,(19503/25000)⟩⟩, .regular ⟨.polynomial 0,[483, 8, 518],⟨areaIndex (4,7,9),false,(461509/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 519, 19],⟨areaIndex (1,5,9),true,(164543/200000)⟩⟩, .regular ⟨.polynomial 42,[484, 9, 520],⟨areaIndex (5,7,9),false,(496853/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(496853/1000000)⟩, ⟨areaIndex (1,5,9),true,(164543/200000)⟩, ⟨areaIndex (4,7,9),false,(461509/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(19503/25000)⟩, ⟨areaIndex (0,5,9),true,(29607/62500)⟩, ⟨areaIndex (0,3,5),true,(229887/500000)⟩,
   ⟨areaIndex (0,1,9),true,(84539/250000)⟩, ⟨areaIndex (2,5,9),true,(716917/1000000)⟩, ⟨areaIndex (0,5,8),true,(103821/500000)⟩,
   ⟨areaIndex (0,1,8),true,(166131/1000000)⟩, ⟨areaIndex (1,5,7),true,(191787/500000)⟩, ⟨areaIndex (1,4,7),true,(42479/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 45,[510, 17, 43],⟨areaIndex (2,8,9),true,(168677/500000)⟩⟩, .regular ⟨.polynomial 46,[15, 45, 500],⟨areaIndex (3,4,7),true,(406997/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[542, 5, 8, 526, 487],⟨areaIndex (0,1,4),true,(27809/250000)⟩⟩, .regular ⟨.polynomial 76,[530, 4, 29, 527, 489],⟨areaIndex (1,3,5),true,(688477/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[528, 31, 7, 511, 494],⟨areaIndex (4,5,9),true,(49209/500000)⟩⟩, .regular ⟨.polynomial 78,[529, 504, 16, 506, 21],⟨areaIndex (4,5,7),true,(106683/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 36, 9, 505, 8],⟨areaIndex (1,4,8),true,(244251/1000000)⟩⟩, .regular ⟨.polynomial 8,[47, 37, 519, 506, 9],⟨areaIndex (2,4,8),true,(93047/500000)⟩⟩,
   .regular ⟨.polynomial 49,[548, 15, 12, 457, 493],⟨areaIndex (0,2,5),true,(204267/1000000)⟩⟩, .regular ⟨.polynomial 9,[535, 31, 530, 7, 28],⟨areaIndex (3,7,9),true,(77247/500000)⟩⟩,
   .regular ⟨.polynomial 63,[528, 509, 520, 8, 28],⟨areaIndex (3,7,8),true,(146241/1000000)⟩⟩, .regular ⟨.polynomial 80,[4, 507, 31, 512, 26],⟨areaIndex (4,8,9),true,(11931/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(11931/100000)⟩, ⟨areaIndex (3,7,8),true,(146241/1000000)⟩, ⟨areaIndex (3,7,9),true,(77247/500000)⟩,
   ⟨areaIndex (0,2,5),true,(204267/1000000)⟩, ⟨areaIndex (2,4,8),true,(93047/500000)⟩, ⟨areaIndex (1,4,8),true,(244251/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(106683/1000000)⟩, ⟨areaIndex (4,5,9),true,(49209/500000)⟩, ⟨areaIndex (1,3,5),true,(688477/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(27809/250000)⟩, ⟨areaIndex (3,4,7),true,(406997/1000000)⟩, ⟨areaIndex (2,8,9),true,(168677/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 75,[44, 0, 32, 511, 28],⟨areaIndex (7,8,9),true,(2169/15625)⟩⟩, .regular ⟨.polynomial 50,[39, 8, 14, 40, 499],⟨areaIndex (3,5,9),true,(85941/500000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 23, 15, 550, 40, 22, 503],⟨areaIndex (0,8,9),true,(35401/200000)⟩⟩, .regular ⟨.polynomial 53,[514, 543, 525, 18, 7, 536, 40],⟨areaIndex (2,4,7),true,(184467/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[512, 27, 36, 10, 17, 515, 18],⟨areaIndex (1,5,8),true,(161953/500000)⟩⟩, .regular ⟨.polynomial 17,[513, 1, 16, 11, 24, 516, 19],⟨areaIndex (2,5,8),true,(259623/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[47, 519, 23, 10, 9, 32, 466],⟨areaIndex (0,4,8),true,(177863/1000000)⟩⟩, .regular ⟨.polynomial 18,[546, 515, 46, 2, 45, 520, 505],⟨areaIndex (3,5,8),true,(161489/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[31, 516, 519, 21, 52, 15, 20],⟨areaIndex (1,4,8),true,(3863/15625)⟩⟩, .regular ⟨.polynomial 58,[5, 517, 520, 28, 531, 16, 21],⟨areaIndex (2,4,8),true,(187141/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[552, 53, 18, 532, 471, 11, 470],⟨areaIndex (1,7,8),true,(151589/1000000)⟩⟩, .regular ⟨.polynomial 65,[547, 10, 18, 0, 24, 522, 509],⟨areaIndex (5,7,8),true,(118633/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(118633/1000000)⟩, ⟨areaIndex (1,7,8),true,(151589/1000000)⟩, ⟨areaIndex (2,4,8),true,(187141/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(3863/15625)⟩, ⟨areaIndex (3,5,8),true,(161489/1000000)⟩, ⟨areaIndex (0,4,8),true,(177863/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(259623/1000000)⟩, ⟨areaIndex (1,5,8),true,(161953/500000)⟩, ⟨areaIndex (2,4,7),true,(184467/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(35401/200000)⟩, ⟨areaIndex (3,5,9),true,(85941/500000)⟩, ⟨areaIndex (7,8,9),true,(2169/15625)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 23,[5, 9, 12],⟨areaIndex (0,4,9),true,(237089/500000)⟩⟩, .regular ⟨.polynomial 24,[33, 10, 521],⟨areaIndex (0,5,9),true,(477647/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[553, 52, 512],⟨areaIndex (3,4,9),true,(74367/500000)⟩⟩, .regular ⟨.polynomial 25,[553, 548, 17],⟨areaIndex (1,3,9),true,(170247/500000)⟩⟩,
   .regular ⟨.polynomial 73,[7, 514, 16],⟨areaIndex (1,8,9),false,(527799/1000000)⟩⟩, .regular ⟨.polynomial 81,[547, 539, 18],⟨areaIndex (2,3,8),true,(332241/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 512, 18],⟨areaIndex (2,8,9),false,(255263/500000)⟩⟩, .regular ⟨.polynomial 28,[541, 48, 18],⟨areaIndex (2,8,9),true,(5314/15625)⟩⟩,
   .regular ⟨.polynomial 29,[531, 20, 19],⟨areaIndex (4,7,9),true,(175563/500000)⟩⟩, .regular ⟨.polynomial 66,[9, 529, 20],⟨areaIndex (5,7,9),true,(350449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[525, 14, 42, 570, 40, 6, 35],⟨areaIndex (1,8,9),true,(77981/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[521, 2, 556, 46, 521],⟨areaIndex (1,4,7),false,(90043/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(90043/200000)⟩, ⟨areaIndex (1,8,9),true,(77981/200000)⟩, ⟨areaIndex (5,7,9),true,(350449/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(175563/500000)⟩, ⟨areaIndex (2,8,9),true,(5314/15625)⟩, ⟨areaIndex (2,8,9),false,(255263/500000)⟩,
   ⟨areaIndex (2,3,8),true,(332241/1000000)⟩, ⟨areaIndex (1,8,9),false,(527799/1000000)⟩, ⟨areaIndex (1,3,9),true,(170247/500000)⟩,
   ⟨areaIndex (3,4,9),true,(74367/500000)⟩, ⟨areaIndex (0,5,9),true,(477647/1000000)⟩, ⟨areaIndex (0,4,9),true,(237089/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[522, 3, 557, 47, 458, 518],⟨areaIndex (2,4,7),false,(313389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[523, 4, 558, 48, 565, 549],⟨areaIndex (2,7,9),true,(108679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[524, 5, 559, 49, 523, 33],⟨areaIndex (5,7,9),false,(246043/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[525, 27, 4, 18, 525],⟨areaIndex (1,4,8),false,(192563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[525, 536, 5, 23, 525],⟨areaIndex (1,5,8),false,(245261/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[489, 21, 23, 11, 571, 490],⟨areaIndex (1,2,8),true,(182061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[523, 538, 10, 24, 561, 549, 15],⟨areaIndex (3,4,8),true,(42881/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[12, 30, 5, 553, 585, 52, 49],⟨areaIndex (0,1,7),true,(76613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[13, 31, 6, 554, 35, 52, 18],⟨areaIndex (0,5,7),true,(50957/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[14, 32, 7, 555, 467, 24, 48],⟨areaIndex (1,4,7),true,(34487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[15, 33, 8, 556, 495, 29, 47],⟨areaIndex (1,5,7),true,(77521/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[49, 34, 35, 546, 44, 3, 53],⟨areaIndex (0,1,8),true,(83909/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(83909/500000)⟩, ⟨areaIndex (1,5,7),true,(77521/200000)⟩, ⟨areaIndex (1,4,7),true,(34487/100000)⟩,
   ⟨areaIndex (0,5,7),true,(50957/200000)⟩, ⟨areaIndex (0,1,7),true,(76613/500000)⟩, ⟨areaIndex (3,4,8),true,(42881/250000)⟩,
   ⟨areaIndex (1,2,8),true,(182061/1000000)⟩, ⟨areaIndex (1,5,8),false,(245261/500000)⟩, ⟨areaIndex (1,4,8),false,(192563/500000)⟩,
   ⟨areaIndex (5,7,9),false,(246043/500000)⟩, ⟨areaIndex (2,7,9),true,(108679/1000000)⟩, ⟨areaIndex (2,4,7),false,(313389/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[50, 35, 36, 547, 583, 3, 22],⟨areaIndex (0,5,8),true,(13271/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[51, 36, 37, 548, 33, 561],⟨areaIndex (2,4,8),true,(93769/500000)⟩⟩,
   .regular ⟨.polynomial 36,[560, 26],⟨areaIndex (2,5,9),true,(718483/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 582, 572],⟨areaIndex (0,1,9),true,(169613/500000)⟩⟩,
   .regular ⟨.polynomial 82,[588, 33, 9],⟨areaIndex (0,3,4),true,(442387/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 574, 20],⟨areaIndex (1,4,9),true,(197249/250000)⟩⟩,
   .regular ⟨.polynomial 0,[540, 8, 575],⟨areaIndex (4,7,9),false,(456471/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 576, 21],⟨areaIndex (1,5,9),true,(415527/500000)⟩⟩,
   .regular ⟨.polynomial 44,[538, 6, 44],⟨areaIndex (2,8,9),false,(510129/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 567, 44],⟨areaIndex (2,7,9),false,(278313/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 47, 557],⟨areaIndex (3,4,7),true,(82153/200000)⟩⟩, .regular ⟨.polynomial 76,[586, 3, 31, 583, 545],⟨areaIndex (1,3,5),true,(86917/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(86917/125000)⟩, ⟨areaIndex (3,4,7),true,(82153/200000)⟩, ⟨areaIndex (2,7,9),false,(278313/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(510129/1000000)⟩, ⟨areaIndex (1,5,9),true,(415527/500000)⟩, ⟨areaIndex (4,7,9),false,(456471/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(197249/250000)⟩, ⟨areaIndex (0,3,4),true,(442387/1000000)⟩, ⟨areaIndex (0,1,9),true,(169613/500000)⟩,
   ⟨areaIndex (2,5,9),true,(718483/1000000)⟩, ⟨areaIndex (2,4,8),true,(93769/500000)⟩, ⟨areaIndex (0,5,8),true,(13271/62500)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 74,[584, 33, 6, 567, 550],⟨areaIndex (4,5,9),true,(99617/1000000)⟩⟩, .regular ⟨.polynomial 78,[585, 560, 15, 562, 21],⟨areaIndex (4,5,7),true,(108793/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 50, 8, 561, 7],⟨areaIndex (1,4,8),true,(250887/1000000)⟩⟩, .regular ⟨.polynomial 8,[47, 51, 575, 562, 8],⟨areaIndex (2,4,8),true,(23701/125000)⟩⟩,
   .regular ⟨.polynomial 83,[593, 31, 585, 48, 28],⟨areaIndex (2,7,9),true,(27659/250000)⟩⟩, .regular ⟨.polynomial 83,[29, 7, 586, 49, 32],⟨areaIndex (1,2,7),false,(76999/250000)⟩⟩,
   .regular ⟨.polynomial 9,[592, 33, 587, 7, 30],⟨areaIndex (3,7,9),true,(78691/500000)⟩⟩, .regular ⟨.polynomial 63,[585, 566, 577, 8, 30],⟨areaIndex (3,7,8),true,(29899/200000)⟩⟩,
   .regular ⟨.polynomial 80,[5, 564, 33, 569, 27],⟨areaIndex (4,8,9),true,(12149/100000)⟩⟩, .regular ⟨.polynomial 75,[46, 0, 34, 568, 29],⟨areaIndex (7,8,9),true,(141973/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[42, 9, 14, 43, 556],⟨areaIndex (3,5,9),true,(35227/200000)⟩⟩, .regular ⟨.polynomial 51,[0, 23, 15, 607, 43, 22, 560],⟨areaIndex (0,8,9),true,(180923/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(180923/1000000)⟩, ⟨areaIndex (3,5,9),true,(35227/200000)⟩, ⟨areaIndex (7,8,9),true,(141973/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(12149/100000)⟩, ⟨areaIndex (3,7,8),true,(29899/200000)⟩, ⟨areaIndex (3,7,9),true,(78691/500000)⟩,
   ⟨areaIndex (1,2,7),false,(76999/250000)⟩, ⟨areaIndex (2,7,9),true,(27659/250000)⟩, ⟨areaIndex (2,4,8),true,(23701/125000)⟩,
   ⟨areaIndex (1,4,8),true,(250887/1000000)⟩, ⟨areaIndex (4,5,7),true,(108793/1000000)⟩, ⟨areaIndex (4,5,9),true,(99617/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 84,[19, 593, 45, 28, 47, 598, 36],⟨areaIndex (0,3,9),true,(239953/1000000)⟩⟩, .regular ⟨.polynomial 53,[572, 601, 583, 19, 9, 594, 44],⟨areaIndex (2,4,7),true,(9441/50000)⟩⟩,
   .regular ⟨.polynomial 64,[50, 602, 584, 18, 56, 595, 45],⟨areaIndex (2,5,7),true,(53271/250000)⟩⟩, .regular ⟨.polynomial 85,[42, 33, 596, 11, 21, 585, 39],⟨areaIndex (2,8,9),true,(172069/500000)⟩⟩,
   .regular ⟨.polynomial 16,[572, 30, 41, 14, 20, 575, 21],⟨areaIndex (1,5,8),true,(332507/1000000)⟩⟩, .regular ⟨.polynomial 17,[573, 3, 1, 15, 26, 576, 22],⟨areaIndex (2,5,8),true,(266871/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[605, 574, 51, 1, 50, 579, 564],⟨areaIndex (3,5,8),true,(32803/200000)⟩⟩, .regular ⟨.polynomial 58,[5, 575, 578, 28, 589, 18, 40],⟨areaIndex (2,4,8),true,(190299/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[610, 56, 20, 590, 529, 12, 528],⟨areaIndex (1,7,8),true,(6151/40000)⟩⟩, .regular ⟨.polynomial 65,[605, 11, 20, 0, 25, 580, 567],⟨areaIndex (5,7,8),true,(376/3125)⟩⟩,
   .regular ⟨.polynomial 24,[33, 10, 578],⟨areaIndex (0,5,9),true,(486259/1000000)⟩⟩, .regular ⟨.polynomial 86,[17, 47, 9],⟨areaIndex (1,2,4),false,(569391/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(569391/1000000)⟩, ⟨areaIndex (0,5,9),true,(486259/1000000)⟩, ⟨areaIndex (5,7,8),true,(376/3125)⟩,
   ⟨areaIndex (1,7,8),true,(6151/40000)⟩, ⟨areaIndex (2,4,8),true,(190299/1000000)⟩, ⟨areaIndex (3,5,8),true,(32803/200000)⟩,
   ⟨areaIndex (2,5,8),true,(266871/1000000)⟩, ⟨areaIndex (1,5,8),true,(332507/1000000)⟩, ⟨areaIndex (2,8,9),true,(172069/500000)⟩,
   ⟨areaIndex (2,5,7),true,(53271/250000)⟩, ⟨areaIndex (2,4,7),true,(9441/50000)⟩, ⟨areaIndex (0,3,9),true,(239953/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 59,[611, 56, 570],⟨areaIndex (3,4,9),true,(151151/1000000)⟩⟩, .regular ⟨.polynomial 25,[611, 606, 18],⟨areaIndex (1,3,9),true,(171691/500000)⟩⟩,
   .regular ⟨.polynomial 61,[56, 6, 43],⟨areaIndex (2,3,4),true,(43379/62500)⟩⟩, .regular ⟨.polynomial 81,[605, 597, 19],⟨areaIndex (2,3,8),true,(67099/200000)⟩⟩,
   .regular ⟨.polynomial 28,[598, 23, 18],⟨areaIndex (2,8,9),true,(345609/1000000)⟩⟩, .regular ⟨.polynomial 87,[46, 21, 588],⟨areaIndex (3,4,7),true,(414019/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[11, 22, 8],⟨areaIndex (3,5,7),true,(43383/100000)⟩⟩, .regular ⟨.polynomial 29,[590, 22, 21],⟨areaIndex (4,7,9),true,(356463/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[10, 588, 22],⟨areaIndex (5,7,9),true,(355293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[584, 14, 44, 629, 41, 7, 37],⟨areaIndex (1,8,9),true,(196097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[542, 3, 19, 612, 624, 543],⟨areaIndex (1,2,7),true,(94153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[543, 16, 17, 7, 625, 544],⟨areaIndex (1,2,8),true,(46323/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(46323/250000)⟩, ⟨areaIndex (1,2,7),true,(94153/1000000)⟩, ⟨areaIndex (1,8,9),true,(196097/500000)⟩,
   ⟨areaIndex (5,7,9),true,(355293/1000000)⟩, ⟨areaIndex (4,7,9),true,(356463/1000000)⟩, ⟨areaIndex (3,5,7),true,(43383/100000)⟩,
   ⟨areaIndex (3,4,7),true,(414019/1000000)⟩, ⟨areaIndex (2,8,9),true,(345609/1000000)⟩, ⟨areaIndex (2,3,8),true,(67099/200000)⟩,
   ⟨areaIndex (2,3,4),true,(43379/62500)⟩, ⟨areaIndex (1,3,9),true,(171691/500000)⟩, ⟨areaIndex (3,4,9),true,(151151/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[544, 17, 18, 8, 544],⟨areaIndex (2,5,8),false,(40749/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[578, 593, 8, 19, 10, 604, 12],⟨areaIndex (3,4,8),true,(172701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[43, 28, 29, 597, 24, 610],⟨areaIndex (2,4,8),true,(191647/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(191647/1000000)⟩, ⟨areaIndex (3,4,8),true,(172701/1000000)⟩, ⟨areaIndex (2,5,8),false,(40749/100000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(169613/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(239953/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(486259/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),false,(569391/1000000)⟩, ⟨areaIndex (1,2,7),true,(94153/1000000)⟩, ⟨areaIndex (1,2,8),true,(46323/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(171691/500000)⟩,
   ⟨areaIndex (1,4,9),true,(197249/250000)⟩, ⟨areaIndex (1,5,9),true,(415527/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(196097/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(67099/200000)⟩,
   ⟨areaIndex (2,4,8),true,(191647/1000000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(53271/250000)⟩,
   ⟨areaIndex (2,5,8),true,(266871/1000000)⟩, ⟨areaIndex (2,5,8),false,(40749/100000)⟩, ⟨areaIndex (2,5,9),true,(718483/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(27659/250000)⟩, ⟨areaIndex (2,8,9),true,(345609/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(414019/1000000)⟩, ⟨areaIndex (3,4,8),true,(172701/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(78691/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(356463/1000000)⟩, ⟨areaIndex (4,8,9),true,(12149/100000)⟩, ⟨areaIndex (5,7,9),true,(355293/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppmppStage0
