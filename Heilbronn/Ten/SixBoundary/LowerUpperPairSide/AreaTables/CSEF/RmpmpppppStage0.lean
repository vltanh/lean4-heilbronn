module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppppStage0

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
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(76696447357/125000000000)⟩, ⟨areaIndex (2,5,9),false,(28001935873/31250000000)⟩, ⟨areaIndex (2,4,9),false,(51061038067/62500000000)⟩,
   ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,5,9),false,(60839146179/62500000000)⟩,
   ⟨areaIndex (1,4,5),false,(147501/500000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (1,2,9),false,(2269486653/3906250000)⟩, ⟨areaIndex (0,3,4),false,(414407423533/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,4),false,(147501/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(38216064039/62500000000)⟩, ⟨areaIndex (1,3,4),true,(352499/500000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(10401222873/50000000000)⟩, ⟨areaIndex (0,2,3),true,(80187918529/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(85592576467/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (147501/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (2269486653/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (147501/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38216064039/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (352499/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10401222873/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (80187918529/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85592576467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 5 2 3 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 3 4 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 3 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 1 3 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 4 7 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 4 2 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 2 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 8 1 2 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 8 2 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 4 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 8 9 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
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
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,5,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 8 0 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 5 9 2 4 7 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,3,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,3,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,4,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (2,4,9) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 4 1 2 3 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 5 0 3 8 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 3 5 2 4 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 1 3 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 35, 31],⟨areaIndex (3,4,7),false,(339867/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 32, 27],⟨areaIndex (4,7,9),false,(630977/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 50, 57, 54, 14],⟨areaIndex (0,2,5),true,(47449/500000)⟩⟩, .regular ⟨.polynomial 3,[61, 32, 55, 45, 14],⟨areaIndex (1,2,4),true,(176629/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 32, 1, 46, 15],⟨areaIndex (1,2,5),true,(2623/20000)⟩⟩, .regular ⟨.polynomial 5,[37, 30, 35, 33, 7],⟨areaIndex (2,5,8),true,(115083/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 32, 35, 33, 6],⟨areaIndex (2,4,7),true,(59643/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 33, 35, 34, 7],⟨areaIndex (2,5,7),true,(122633/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 29, 47, 31, 7],⟨areaIndex (1,3,9),true,(5459/50000)⟩⟩, .regular ⟨.polynomial 9,[45, 31, 43, 33, 12],⟨areaIndex (3,4,8),true,(18821/200000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 33, 51, 39, 14],⟨areaIndex (1,4,9),true,(584123/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 26, 40, 27, 9],⟨areaIndex (2,4,8),true,(11987/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(11987/100000)⟩, ⟨areaIndex (1,4,9),true,(584123/1000000)⟩, ⟨areaIndex (3,4,8),true,(18821/200000)⟩,
   ⟨areaIndex (1,3,9),true,(5459/50000)⟩, ⟨areaIndex (2,5,7),true,(122633/1000000)⟩, ⟨areaIndex (2,4,7),true,(59643/500000)⟩,
   ⟨areaIndex (2,5,8),true,(115083/1000000)⟩, ⟨areaIndex (1,2,5),true,(2623/20000)⟩, ⟨areaIndex (1,2,4),true,(176629/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(47449/500000)⟩, ⟨areaIndex (4,7,9),false,(630977/1000000)⟩, ⟨areaIndex (3,4,7),false,(339867/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 40, 57, 7, 17],⟨areaIndex (0,2,5),true,(103893/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 8, 1, 53, 47, 51, 17],⟨areaIndex (1,5,8),true,(132969/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 47, 28, 50, 31, 48, 17],⟨areaIndex (4,8,9),true,(1031/10000)⟩⟩, .regular ⟨.polynomial 15,[65, 44, 35, 67, 64, 3, 19],⟨areaIndex (0,8,9),true,(4391/40000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 12, 53, 52, 7, 9, 18],⟨areaIndex (1,3,7),true,(14381/125000)⟩⟩, .regular ⟨.polynomial 17,[33, 45, 30, 49, 2, 9, 15],⟨areaIndex (2,5,8),true,(1379/10000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 41, 32, 54, 43, 42, 19],⟨areaIndex (3,4,8),true,(115297/1000000)⟩⟩, .regular ⟨.polynomial 19,[33, 12, 44, 38, 47, 35, 17],⟨areaIndex (2,5,8),true,(5031/31250)⟩⟩,
   .regular ⟨.polynomial 20,[64, 38, 60, 8, 15, 1, 23],⟨areaIndex (1,4,8),true,(59467/500000)⟩⟩, .regular ⟨.polynomial 21,[57, 35, 44, 1, 54, 39, 23],⟨areaIndex (3,5,8),true,(53957/500000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 35, 39, 49, 50, 38, 24],⟨areaIndex (5,7,8),true,(20323/200000)⟩⟩, .regular ⟨.polynomial 23,[59, 37, 47, 48, 55, 43, 26],⟨areaIndex (4,8,9),true,(26081/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(26081/250000)⟩, ⟨areaIndex (5,7,8),true,(20323/200000)⟩, ⟨areaIndex (3,5,8),true,(53957/500000)⟩,
   ⟨areaIndex (1,4,8),true,(59467/500000)⟩, ⟨areaIndex (2,5,8),true,(5031/31250)⟩, ⟨areaIndex (3,4,8),true,(115297/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1379/10000)⟩, ⟨areaIndex (1,3,7),true,(14381/125000)⟩, ⟨areaIndex (0,8,9),true,(4391/40000)⟩,
   ⟨areaIndex (4,8,9),true,(1031/10000)⟩, ⟨areaIndex (1,5,8),true,(132969/1000000)⟩, ⟨areaIndex (0,2,5),true,(103893/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[70, 8, 38],⟨areaIndex (0,5,9),true,(11831/40000)⟩⟩, .regular ⟨.polynomial 25,[68, 8, 60],⟨areaIndex (1,2,3),true,(37631/125000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 28, 2],⟨areaIndex (2,8,9),false,(592783/1000000)⟩⟩, .regular ⟨.polynomial 27,[43, 3, 40],⟨areaIndex (4,7,9),true,(72581/250000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (1,2,5),true,(37631/125000)⟩⟩, .regular ⟨.polynomial 29,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[40, 11, 77, 80, 87, 71],⟨areaIndex (1,3,8),true,(2573/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[41, 12, 78, 81, 85, 22, 20],⟨areaIndex (1,8,9),true,(149923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[41, 58, 69, 75, 89, 85, 81],⟨areaIndex (0,3,7),true,(141971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[42, 59, 70, 76, 2, 67, 53],⟨areaIndex (3,7,8),true,(124361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[42, 15, 13, 3, 71, 55, 6],⟨areaIndex (7,8,9),true,(115707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[40, 49, 3, 21, 76, 59, 58],⟨areaIndex (3,4,8),true,(151469/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(151469/1000000)⟩, ⟨areaIndex (7,8,9),true,(115707/1000000)⟩, ⟨areaIndex (3,7,8),true,(124361/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(141971/1000000)⟩, ⟨areaIndex (1,8,9),true,(149923/1000000)⟩, ⟨areaIndex (1,3,8),true,(2573/25000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(37631/125000)⟩, ⟨areaIndex (4,7,9),true,(72581/250000)⟩,
   ⟨areaIndex (2,8,9),false,(592783/1000000)⟩, ⟨areaIndex (1,2,3),true,(37631/125000)⟩, ⟨areaIndex (0,5,9),true,(11831/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[40, 0, 24, 70, 40],⟨areaIndex (2,3,8),false,(118879/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[0, 3, 64, 72, 73, 25],⟨areaIndex (2,4,7),true,(127339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[40, 10, 64, 0, 40],⟨areaIndex (4,7,9),false,(298319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[41, 11, 65, 1, 40, 56],⟨areaIndex (5,7,9),false,(643807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[42, 16, 65, 28, 27, 88, 15],⟨areaIndex (0,5,8),true,(62071/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[42, 55, 66, 21, 77, 65, 64],⟨areaIndex (3,4,8),true,(9711/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[15, 7, 68, 69, 29, 1, 17],⟨areaIndex (0,5,7),true,(137173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[16, 8, 69, 70, 31, 72],⟨areaIndex (2,4,7),true,(25537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[17, 9, 70, 71, 24, 72],⟨areaIndex (2,5,7),true,(134137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[6, 10, 21, 61, 93, 2, 20],⟨areaIndex (0,5,8),true,(132331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[7, 11, 22, 62, 2, 75],⟨areaIndex (2,4,8),true,(65251/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[8, 12, 23, 63, 79, 2, 75],⟨areaIndex (2,5,8),true,(40469/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(40469/200000)⟩, ⟨areaIndex (2,4,8),true,(65251/500000)⟩, ⟨areaIndex (0,5,8),true,(132331/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(134137/1000000)⟩, ⟨areaIndex (2,4,7),true,(25537/200000)⟩, ⟨areaIndex (0,5,7),true,(137173/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(9711/62500)⟩, ⟨areaIndex (0,5,8),true,(62071/500000)⟩, ⟨areaIndex (5,7,9),false,(643807/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(298319/500000)⟩, ⟨areaIndex (2,4,7),true,(127339/1000000)⟩, ⟨areaIndex (2,3,8),false,(118879/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [19, 54] ⟨areaIndex (1,2,4),true,(67253/250000)⟩, .regular ⟨.polynomial 31,[76, 26],⟨areaIndex (2,5,9),true,(140293/200000)⟩⟩,
   .regular ⟨.polynomial 32,[101, 17, 85],⟨areaIndex (0,2,3),true,(327971/1000000)⟩⟩, .regular ⟨.polynomial 33,[101, 5, 29],⟨areaIndex (0,3,5),true,(66649/200000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 36, 66],⟨areaIndex (0,5,9),true,(167553/500000)⟩⟩, .regular ⟨.polynomial 0,[57, 88, 9],⟨areaIndex (3,4,7),false,(645049/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[58, 7, 12],⟨areaIndex (2,3,8),false,(36241/62500)⟩⟩, .regular ⟨.polynomial 36,[90, 82, 21],⟨areaIndex (2,3,8),true,(310361/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[83, 82, 21],⟨areaIndex (2,8,9),true,(301707/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 23, 73],⟨areaIndex (3,4,7),true,(372737/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[94, 85, 93, 11, 3],⟨areaIndex (2,4,7),true,(132237/1000000)⟩⟩, .regular ⟨.polynomial 40,[116, 17, 109, 100, 69],⟨areaIndex (1,3,8),true,(55599/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(55599/500000)⟩, ⟨areaIndex (2,4,7),true,(132237/1000000)⟩, ⟨areaIndex (3,4,7),true,(372737/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(301707/1000000)⟩, ⟨areaIndex (2,3,8),true,(310361/1000000)⟩, ⟨areaIndex (2,3,8),false,(36241/62500)⟩,
   ⟨areaIndex (3,4,7),false,(645049/1000000)⟩, ⟨areaIndex (0,5,9),true,(167553/500000)⟩, ⟨areaIndex (0,3,5),true,(66649/200000)⟩,
   ⟨areaIndex (0,2,3),true,(327971/1000000)⟩, ⟨areaIndex (2,5,9),true,(140293/200000)⟩, ⟨areaIndex (1,2,4),true,(67253/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[101, 81, 43, 83, 6],⟨areaIndex (1,3,9),true,(11823/100000)⟩⟩, .regular ⟨.polynomial 41,[12, 85, 99, 97, 69],⟨areaIndex (2,4,5),true,(27491/250000)⟩⟩,
   .regular ⟨.polynomial 42,[98, 78, 3, 20, 8],⟨areaIndex (2,4,8),true,(13191/100000)⟩⟩, .regular ⟨.polynomial 12,[118, 13, 10, 34, 68],⟨areaIndex (0,2,5),true,(85327/500000)⟩⟩,
   .regular ⟨.polynomial 15,[114, 93, 84, 116, 113, 1, 68],⟨areaIndex (0,8,9),true,(27767/250000)⟩⟩, .regular ⟨.polynomial 16,[86, 16, 102, 101, 4, 6, 67],⟨areaIndex (1,3,7),true,(3219/25000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 84, 14, 3, 2, 24, 36],⟨areaIndex (0,4,8),true,(3479/31250)⟩⟩, .regular ⟨.polynomial 20,[41, 85, 107, 4, 38, 25, 37],⟨areaIndex (1,4,8),true,(171367/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[104, 82, 91, 20, 101, 86, 70],⟨areaIndex (3,5,8),true,(112621/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 83, 85, 19, 96, 86, 29],⟨areaIndex (2,4,8),true,(26773/200000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 35, 87, 97, 20, 86, 72],⟨areaIndex (5,7,8),true,(106011/1000000)⟩⟩, .regular ⟨.polynomial 23,[107, 85, 95, 14, 9, 91, 41],⟨areaIndex (4,8,9),true,(11337/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(11337/100000)⟩, ⟨areaIndex (5,7,8),true,(106011/1000000)⟩, ⟨areaIndex (2,4,8),true,(26773/200000)⟩,
   ⟨areaIndex (3,5,8),true,(112621/1000000)⟩, ⟨areaIndex (1,4,8),true,(171367/1000000)⟩, ⟨areaIndex (0,4,8),true,(3479/31250)⟩,
   ⟨areaIndex (1,3,7),true,(3219/25000)⟩, ⟨areaIndex (0,8,9),true,(27767/250000)⟩, ⟨areaIndex (0,2,5),true,(85327/500000)⟩,
   ⟨areaIndex (2,4,8),true,(13191/100000)⟩, ⟨areaIndex (2,4,5),true,(27491/250000)⟩, ⟨areaIndex (1,3,9),true,(11823/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[122, 5, 30],⟨areaIndex (0,3,4),true,(44963/125000)⟩⟩, .regular ⟨.polynomial 46,[123, 27, 4],⟨areaIndex (0,3,5),true,(10561/31250)⟩⟩,
   .regular ⟨.polynomial 25,[117, 8, 109],⟨areaIndex (1,2,3),true,(7869/25000)⟩⟩, .regular ⟨.polynomial 47,[79, 110, 16],⟨areaIndex (3,4,7),false,(640497/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[80, 6, 34],⟨areaIndex (2,3,8),false,(576493/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 79, 5],⟨areaIndex (2,8,9),false,(284871/500000)⟩⟩,
   .regular ⟨.polynomial 27,[94, 6, 43],⟨areaIndex (4,7,9),true,(322077/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(7869/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[89, 106, 117, 123, 20, 24, 100],⟨areaIndex (3,7,8),true,(65353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[89, 39, 13, 21, 118, 102, 2],⟨areaIndex (7,8,9),true,(60741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[86, 24, 23, 117, 84, 105],⟨areaIndex (4,7,9),false,(29511/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[87, 41, 13, 27, 19, 9, 131],⟨areaIndex (0,5,8),true,(36203/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(36203/250000)⟩, ⟨areaIndex (4,7,9),false,(29511/50000)⟩, ⟨areaIndex (7,8,9),true,(60741/500000)⟩,
   ⟨areaIndex (3,7,8),true,(65353/500000)⟩, ⟨areaIndex (1,2,5),true,(7869/25000)⟩, ⟨areaIndex (4,7,9),true,(322077/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(284871/500000)⟩, ⟨areaIndex (2,3,8),false,(576493/1000000)⟩, ⟨areaIndex (3,4,7),false,(640497/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(7869/25000)⟩, ⟨areaIndex (0,3,5),true,(10561/31250)⟩, ⟨areaIndex (0,3,4),true,(44963/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[7, 3, 111, 119, 20, 10, 0],⟨areaIndex (0,5,7),true,(45457/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[8, 4, 112, 120, 121, 15],⟨areaIndex (2,4,7),true,(133551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[88, 7, 112, 0, 87, 103],⟨areaIndex (5,7,9),false,(318497/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[9, 5, 113, 114, 17, 116],⟨areaIndex (2,4,7),true,(135133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[10, 6, 114, 115, 40, 38],⟨areaIndex (2,5,7),true,(14753/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[13, 105, 8, 47, 15, 137, 4],⟨areaIndex (0,5,8),true,(30023/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[7, 8, 18, 106, 2, 119],⟨areaIndex (2,4,8),true,(33827/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[8, 9, 19, 107, 29, 2, 41],⟨areaIndex (2,5,8),true,(210381/1000000)⟩⟩,
   .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [12, 98] ⟨areaIndex (1,2,4),true,(56253/200000)⟩, .regular ⟨.polynomial 49,[120, 22],⟨areaIndex (2,3,5),true,(705861/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[121, 23],⟨areaIndex (2,5,9),true,(705861/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 30, 109],⟨areaIndex (0,5,9),true,(354183/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(354183/1000000)⟩, ⟨areaIndex (2,5,9),true,(705861/1000000)⟩, ⟨areaIndex (2,3,5),true,(705861/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(56253/200000)⟩, ⟨areaIndex (2,5,8),true,(210381/1000000)⟩, ⟨areaIndex (2,4,8),true,(33827/250000)⟩,
   ⟨areaIndex (0,5,8),true,(30023/200000)⟩, ⟨areaIndex (2,5,7),true,(14753/100000)⟩, ⟨areaIndex (2,4,7),true,(135133/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(318497/500000)⟩, ⟨areaIndex (2,4,7),true,(133551/1000000)⟩, ⟨areaIndex (0,5,7),true,(45457/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[100, 131, 8],⟨areaIndex (3,4,7),false,(637601/1000000)⟩⟩, .regular ⟨.polynomial 36,[132, 124, 16],⟨areaIndex (2,3,8),true,(158353/500000)⟩⟩,
   .regular ⟨.polynomial 1,[100, 10, 124],⟨areaIndex (4,7,9),false,(147211/250000)⟩⟩, .regular ⟨.polynomial 50,[101, 8, 27],⟨areaIndex (2,8,9),false,(568299/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[127, 126, 18],⟨areaIndex (2,8,9),true,(153741/500000)⟩⟩, .regular ⟨.polynomial 38,[59, 20, 117],⟨areaIndex (3,4,7),true,(189541/500000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 128, 131, 129, 2],⟨areaIndex (2,4,7),true,(135713/1000000)⟩⟩, .regular ⟨.polynomial 8,[144, 124, 37, 126, 6],⟨areaIndex (1,3,9),true,(121611/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 128, 142, 140, 112],⟨areaIndex (2,4,5),true,(55619/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 33, 134, 121, 6],⟨areaIndex (2,4,8),true,(16967/125000)⟩⟩,
   .regular ⟨.polynomial 12,[161, 11, 10, 26, 111],⟨areaIndex (0,2,5),true,(181963/1000000)⟩⟩, .regular ⟨.polynomial 51,[32, 155, 13, 163, 27, 34, 114],⟨areaIndex (0,2,4),true,(219227/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(219227/1000000)⟩, ⟨areaIndex (0,2,5),true,(181963/1000000)⟩, ⟨areaIndex (2,4,8),true,(16967/125000)⟩,
   ⟨areaIndex (2,4,5),true,(55619/500000)⟩, ⟨areaIndex (1,3,9),true,(121611/1000000)⟩, ⟨areaIndex (2,4,7),true,(135713/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(189541/500000)⟩, ⟨areaIndex (2,8,9),true,(153741/500000)⟩, ⟨areaIndex (2,8,9),false,(568299/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(147211/250000)⟩, ⟨areaIndex (2,3,8),true,(158353/500000)⟩, ⟨areaIndex (3,4,7),false,(637601/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[158, 137, 128, 0, 157, 2, 112],⟨areaIndex (0,8,9),true,(112683/1000000)⟩⟩, .regular ⟨.polynomial 16,[130, 16, 146, 145, 5, 6, 111],⟨areaIndex (1,3,7),true,(6561/50000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 128, 150, 4, 30, 68, 80],⟨areaIndex (1,4,8),true,(177701/1000000)⟩⟩, .regular ⟨.polynomial 21,[147, 125, 134, 19, 144, 129, 113],⟨areaIndex (3,5,8),true,(1774/15625)⟩⟩,
   .regular ⟨.polynomial 44,[9, 126, 128, 17, 139, 129, 25],⟨areaIndex (2,4,8),true,(68223/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 31, 130, 140, 18, 129, 115],⟨areaIndex (5,7,8),true,(53739/500000)⟩⟩,
   .regular ⟨.polynomial 23,[150, 128, 138, 13, 9, 134, 84],⟨areaIndex (4,8,9),true,(114093/1000000)⟩⟩, .regular ⟨.polynomial 46,[165, 25, 3],⟨areaIndex (0,3,5),true,(356651/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[159, 6, 151],⟨areaIndex (1,2,3),true,(15861/50000)⟩⟩, .regular ⟨.polynomial 47,[121, 152, 14],⟨areaIndex (3,4,7),false,(637021/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[122, 5, 76],⟨areaIndex (2,3,8),false,(71739/125000)⟩⟩, .regular ⟨.polynomial 26,[6, 121, 4],⟨areaIndex (2,8,9),false,(283219/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(283219/500000)⟩, ⟨areaIndex (2,3,8),false,(71739/125000)⟩, ⟨areaIndex (3,4,7),false,(637021/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(15861/50000)⟩, ⟨areaIndex (0,3,5),true,(356651/1000000)⟩, ⟨areaIndex (4,8,9),true,(114093/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(53739/500000)⟩, ⟨areaIndex (2,4,8),true,(68223/500000)⟩, ⟨areaIndex (3,5,8),true,(1774/15625)⟩,
   ⟨areaIndex (1,4,8),true,(177701/1000000)⟩, ⟨areaIndex (1,3,7),true,(6561/50000)⟩, ⟨areaIndex (0,8,9),true,(112683/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[136, 5, 38],⟨areaIndex (4,7,9),true,(13143/40000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(15861/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[131, 148, 159, 165, 62, 24, 142],⟨areaIndex (3,7,8),true,(65861/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[131, 81, 12, 63, 160, 144, 2],⟨areaIndex (7,8,9),true,(12229/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[128, 22, 21, 159, 94, 148],⟨areaIndex (3,5,7),false,(131479/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[129, 23, 22, 160, 127, 148],⟨areaIndex (4,7,9),false,(293283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[130, 84, 13, 28, 19, 10, 174],⟨areaIndex (0,5,8),true,(150519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[8, 4, 154, 162, 20, 11, 0],⟨areaIndex (0,5,7),true,(95569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[130, 7, 154, 25, 129, 145],⟨areaIndex (5,7,9),false,(634623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[9, 5, 155, 156, 16, 158],⟨areaIndex (2,4,7),true,(27269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[10, 6, 156, 157, 38, 35],⟨areaIndex (2,5,7),true,(4701/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[13, 147, 8, 89, 15, 179, 3],⟨areaIndex (0,5,8),true,(155427/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(155427/1000000)⟩, ⟨areaIndex (2,5,7),true,(4701/31250)⟩, ⟨areaIndex (2,4,7),true,(27269/200000)⟩,
   ⟨areaIndex (5,7,9),false,(634623/1000000)⟩, ⟨areaIndex (0,5,7),true,(95569/500000)⟩, ⟨areaIndex (0,5,8),true,(150519/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(293283/500000)⟩, ⟨areaIndex (3,5,7),false,(131479/200000)⟩, ⟨areaIndex (7,8,9),true,(12229/100000)⟩,
   ⟨areaIndex (3,7,8),true,(65861/500000)⟩, ⟨areaIndex (1,2,5),true,(15861/50000)⟩, ⟨areaIndex (4,7,9),true,(13143/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[6, 8, 17, 148, 2, 161],⟨areaIndex (2,4,8),true,(68277/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[7, 9, 18, 149, 28, 2, 38],⟨areaIndex (2,5,8),true,(213139/1000000)⟩⟩,
   .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [12, 140] ⟨areaIndex (1,2,4),true,(283463/1000000)⟩, .regular ⟨.polynomial 49,[162, 21],⟨areaIndex (2,3,5),true,(11052/15625)⟩⟩,
   .regular ⟨.polynomial 31,[163, 22],⟨areaIndex (2,5,9),true,(11052/15625)⟩⟩, .regular ⟨.polynomial 34,[5, 28, 151],⟨areaIndex (0,5,9),true,(36111/100000)⟩⟩,
   .regular ⟨.polynomial 0,[142, 173, 8],⟨areaIndex (3,4,7),false,(636389/1000000)⟩⟩, .regular ⟨.polynomial 36,[174, 166, 16],⟨areaIndex (2,3,8),true,(158861/500000)⟩⟩,
   .regular ⟨.polynomial 50,[142, 7, 25],⟨areaIndex (2,8,9),false,(56633/100000)⟩⟩, .regular ⟨.polynomial 37,[168, 167, 17],⟨areaIndex (2,8,9),true,(30829/100000)⟩⟩,
   .regular ⟨.polynomial 38,[100, 19, 158],⟨areaIndex (3,4,7),true,(190049/500000)⟩⟩, .regular ⟨.polynomial 6,[10, 169, 172, 170, 2],⟨areaIndex (2,4,7),true,(136389/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(136389/1000000)⟩, ⟨areaIndex (3,4,7),true,(190049/500000)⟩, ⟨areaIndex (2,8,9),true,(30829/100000)⟩,
   ⟨areaIndex (2,8,9),false,(56633/100000)⟩, ⟨areaIndex (2,3,8),true,(158861/500000)⟩, ⟨areaIndex (3,4,7),false,(636389/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(36111/100000)⟩, ⟨areaIndex (2,5,9),true,(11052/15625)⟩, ⟨areaIndex (2,3,5),true,(11052/15625)⟩,
   ⟨areaIndex (1,2,4),true,(283463/1000000)⟩, ⟨areaIndex (2,5,8),true,(213139/1000000)⟩, ⟨areaIndex (2,4,8),true,(68277/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[185, 165, 34, 167, 5],⟨areaIndex (1,3,9),true,(61101/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 169, 183, 181, 153],⟨areaIndex (2,4,5),true,(55733/500000)⟩⟩,
   .regular ⟨.polynomial 12,[201, 9, 8, 24, 151],⟨areaIndex (0,2,5),true,(37051/200000)⟩⟩, .regular ⟨.polynomial 16,[168, 12, 184, 183, 2, 3, 149],⟨areaIndex (1,3,7),true,(131669/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[198, 11, 168, 1, 197, 14, 118],⟨areaIndex (0,8,9),true,(3543/31250)⟩⟩, .regular ⟨.polynomial 53,[5, 37, 165, 13, 176, 173, 24],⟨areaIndex (2,4,8),true,(5471/40000)⟩⟩,
   .regular ⟨.polynomial 20,[33, 168, 190, 0, 28, 108, 120],⟨areaIndex (1,4,8),true,(7163/40000)⟩⟩, .regular ⟨.polynomial 21,[187, 165, 174, 17, 184, 169, 153],⟨areaIndex (3,5,8),true,(2277/20000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 166, 168, 15, 179, 169, 23],⟨areaIndex (2,4,8),true,(137269/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 29, 170, 180, 16, 169, 155],⟨areaIndex (5,7,8),true,(107789/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[190, 168, 178, 12, 8, 174, 124],⟨areaIndex (4,8,9),true,(114199/1000000)⟩⟩, .regular ⟨.polynomial 46,[205, 23, 3],⟨areaIndex (0,3,5),true,(362277/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(362277/1000000)⟩, ⟨areaIndex (4,8,9),true,(114199/1000000)⟩, ⟨areaIndex (5,7,8),true,(107789/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(137269/1000000)⟩, ⟨areaIndex (3,5,8),true,(2277/20000)⟩, ⟨areaIndex (1,4,8),true,(7163/40000)⟩,
   ⟨areaIndex (2,4,8),true,(5471/40000)⟩, ⟨areaIndex (0,8,9),true,(3543/31250)⟩, ⟨areaIndex (1,3,7),true,(131669/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(37051/200000)⟩, ⟨areaIndex (2,4,5),true,(55733/500000)⟩, ⟨areaIndex (1,3,9),true,(61101/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[199, 8, 191],⟨areaIndex (1,2,3),true,(317669/1000000)⟩⟩, .regular ⟨.polynomial 47,[161, 192, 13],⟨areaIndex (3,4,7),false,(127269/200000)⟩⟩,
   .regular ⟨.polynomial 48,[162, 5, 116],⟨areaIndex (2,3,8),false,(573089/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 161, 4],⟨areaIndex (2,8,9),false,(565509/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[176, 5, 36],⟨areaIndex (4,7,9),true,(329489/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(317669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[171, 188, 199, 205, 102, 22, 182],⟨areaIndex (3,7,8),true,(32971/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[171, 121, 12, 103, 200, 184, 2],⟨areaIndex (7,8,9),true,(122403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[168, 21, 20, 199, 166, 187],⟨areaIndex (4,7,9),false,(9154/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 2, 192, 200, 18, 9, 33],⟨areaIndex (0,5,7),true,(97929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[168, 5, 192, 22, 167, 183],⟨areaIndex (5,7,9),false,(633881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[7, 3, 193, 194, 14, 196],⟨areaIndex (2,4,7),true,(27341/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(27341/200000)⟩, ⟨areaIndex (5,7,9),false,(633881/1000000)⟩, ⟨areaIndex (0,5,7),true,(97929/500000)⟩,
   ⟨areaIndex (4,7,9),false,(9154/15625)⟩, ⟨areaIndex (7,8,9),true,(122403/1000000)⟩, ⟨areaIndex (3,7,8),true,(32971/250000)⟩,
   ⟨areaIndex (1,2,5),true,(317669/1000000)⟩, ⟨areaIndex (4,7,9),true,(329489/1000000)⟩, ⟨areaIndex (2,8,9),false,(565509/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(573089/1000000)⟩, ⟨areaIndex (3,4,7),false,(127269/200000)⟩, ⟨areaIndex (1,2,3),true,(317669/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[8, 4, 194, 195, 34, 31],⟨areaIndex (2,5,7),true,(75687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 185, 6, 127, 13, 217, 3],⟨areaIndex (0,5,8),true,(39367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[5, 6, 15, 186, 24, 1, 33],⟨areaIndex (2,5,8),true,(213833/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [9, 177] ⟨areaIndex (1,2,4),true,(35483/125000)⟩,
   .regular ⟨.polynomial 31,[199, 18],⟨areaIndex (2,5,9),true,(707639/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 24, 187],⟨areaIndex (0,5,9),true,(90961/250000)⟩⟩,
   .regular ⟨.polynomial 0,[178, 209, 6],⟨areaIndex (3,4,7),false,(636029/1000000)⟩⟩, .regular ⟨.polynomial 36,[210, 202, 12],⟨areaIndex (2,3,8),true,(79471/250000)⟩⟩,
   .regular ⟨.polynomial 37,[203, 202, 12],⟨areaIndex (2,8,9),true,(308403/1000000)⟩⟩, .regular ⟨.polynomial 38,[135, 14, 193],⟨areaIndex (3,4,7),true,(19013/50000)⟩⟩,
   .regular ⟨.polynomial 8,[219, 199, 30, 201, 3],⟨areaIndex (1,3,9),true,(122337/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 203, 217, 215, 187],⟨areaIndex (2,4,5),true,(27877/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(27877/250000)⟩, ⟨areaIndex (1,3,9),true,(122337/1000000)⟩, ⟨areaIndex (3,4,7),true,(19013/50000)⟩,
   ⟨areaIndex (2,8,9),true,(308403/1000000)⟩, ⟨areaIndex (2,3,8),true,(79471/250000)⟩, ⟨areaIndex (3,4,7),false,(636029/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(90961/250000)⟩, ⟨areaIndex (2,5,9),true,(707639/1000000)⟩, ⟨areaIndex (1,2,4),true,(35483/125000)⟩,
   ⟨areaIndex (2,5,8),true,(213833/1000000)⟩, ⟨areaIndex (0,5,8),true,(39367/250000)⟩, ⟨areaIndex (2,5,7),true,(75687/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[235, 7, 6, 18, 185],⟨areaIndex (0,2,5),true,(23293/125000)⟩⟩, .regular ⟨.polynomial 16,[202, 9, 218, 217, 2, 13, 183],⟨areaIndex (1,3,7),true,(26357/200000)⟩⟩,
   .regular ⟨.polynomial 52,[232, 9, 202, 1, 231, 11, 152],⟨areaIndex (0,8,9),true,(11359/100000)⟩⟩, .regular ⟨.polynomial 20,[26, 201, 223, 30, 21, 141, 153],⟨areaIndex (1,4,8),true,(179531/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[220, 198, 207, 13, 217, 202, 186],⟨areaIndex (3,5,8),true,(113929/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 199, 201, 12, 212, 202, 18],⟨areaIndex (2,4,8),true,(68761/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 22, 203, 213, 13, 202, 188],⟨areaIndex (5,7,8),true,(53923/500000)⟩⟩, .regular ⟨.polynomial 23,[223, 201, 211, 10, 7, 207, 157],⟨areaIndex (4,8,9),true,(22843/200000)⟩⟩,
   .regular ⟨.polynomial 46,[238, 18, 3],⟨areaIndex (0,3,5),true,(364397/1000000)⟩⟩, .regular ⟨.polynomial 25,[232, 7, 224],⟨areaIndex (1,2,3),true,(63557/200000)⟩⟩,
   .regular ⟨.polynomial 48,[194, 4, 148],⟨areaIndex (2,3,8),false,(143209/250000)⟩⟩, .regular ⟨.polynomial 26,[5, 193, 3],⟨areaIndex (2,8,9),false,(14131/25000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(14131/25000)⟩, ⟨areaIndex (2,3,8),false,(143209/250000)⟩, ⟨areaIndex (1,2,3),true,(63557/200000)⟩,
   ⟨areaIndex (0,3,5),true,(364397/1000000)⟩, ⟨areaIndex (4,8,9),true,(22843/200000)⟩, ⟨areaIndex (5,7,8),true,(53923/500000)⟩,
   ⟨areaIndex (2,4,8),true,(68761/500000)⟩, ⟨areaIndex (3,5,8),true,(113929/1000000)⟩, ⟨areaIndex (1,4,8),true,(179531/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(11359/100000)⟩, ⟨areaIndex (1,3,7),true,(26357/200000)⟩, ⟨areaIndex (0,2,5),true,(23293/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[208, 4, 28],⟨areaIndex (4,7,9),true,(164809/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (1,2,5),true,(63557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[203, 220, 231, 237, 134, 18, 214],⟨areaIndex (3,7,8),true,(13191/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[203, 153, 11, 135, 232, 216, 2],⟨areaIndex (7,8,9),true,(122419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[200, 18, 28, 231, 198, 219],⟨areaIndex (4,7,9),false,(585523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 2, 224, 232, 16, 8, 27],⟨areaIndex (0,5,7),true,(12357/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[200, 5, 224, 30, 199, 215],⟨areaIndex (5,7,9),false,(126707/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[7, 3, 225, 226, 13, 228],⟨areaIndex (2,4,7),true,(136811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[8, 4, 226, 227, 29, 27],⟨areaIndex (2,5,7),true,(151611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[26, 217, 6, 159, 12, 249, 3],⟨areaIndex (0,5,8),true,(158263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[5, 6, 14, 218, 22, 1, 29],⟨areaIndex (2,5,8),true,(42803/200000)⟩⟩, .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [9, 209] ⟨areaIndex (1,2,4),true,(4437/15625)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(4437/15625)⟩, ⟨areaIndex (2,5,8),true,(42803/200000)⟩, ⟨areaIndex (0,5,8),true,(158263/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(151611/1000000)⟩, ⟨areaIndex (2,4,7),true,(136811/1000000)⟩, ⟨areaIndex (5,7,9),false,(126707/200000)⟩,
   ⟨areaIndex (0,5,7),true,(12357/62500)⟩, ⟨areaIndex (4,7,9),false,(585523/1000000)⟩, ⟨areaIndex (7,8,9),true,(122419/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(13191/100000)⟩, ⟨areaIndex (1,2,5),true,(63557/200000)⟩, ⟨areaIndex (4,7,9),true,(164809/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[231, 17],⟨areaIndex (2,5,9),true,(44231/62500)⟩⟩, .regular ⟨.polynomial 34,[3, 22, 219],⟨areaIndex (0,5,9),true,(364853/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[210, 241, 6],⟨areaIndex (3,4,7),false,(635923/1000000)⟩⟩, .regular ⟨.polynomial 36,[242, 234, 12],⟨areaIndex (2,3,8),true,(31791/100000)⟩⟩,
   .regular ⟨.polynomial 37,[235, 234, 12],⟨areaIndex (2,8,9),true,(308419/1000000)⟩⟩, .regular ⟨.polynomial 38,[167, 14, 225],⟨areaIndex (3,4,7),true,(190143/500000)⟩⟩,
   .regular ⟨.polynomial 8,[251, 231, 28, 233, 3],⟨areaIndex (1,3,9),true,(61187/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 235, 249, 247, 219],⟨areaIndex (2,4,5),true,(111519/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[267, 7, 6, 18, 217],⟨areaIndex (0,2,5),true,(93361/500000)⟩⟩, .regular ⟨.polynomial 16,[234, 9, 250, 249, 2, 13, 215],⟨areaIndex (1,3,7),true,(131819/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[264, 9, 234, 1, 263, 11, 184],⟨areaIndex (0,8,9),true,(56827/500000)⟩⟩, .regular ⟨.polynomial 20,[25, 233, 255, 29, 21, 173, 185],⟨areaIndex (1,4,8),true,(89867/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(89867/500000)⟩, ⟨areaIndex (0,8,9),true,(56827/500000)⟩, ⟨areaIndex (1,3,7),true,(131819/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(93361/500000)⟩, ⟨areaIndex (2,4,5),true,(111519/1000000)⟩, ⟨areaIndex (1,3,9),true,(61187/500000)⟩,
   ⟨areaIndex (3,4,7),true,(190143/500000)⟩, ⟨areaIndex (2,8,9),true,(308419/1000000)⟩, ⟨areaIndex (2,3,8),true,(31791/100000)⟩,
   ⟨areaIndex (3,4,7),false,(635923/1000000)⟩, ⟨areaIndex (0,5,9),true,(364853/1000000)⟩, ⟨areaIndex (2,5,9),true,(44231/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[252, 230, 239, 13, 249, 234, 218],⟨areaIndex (3,5,8),true,(113949/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 231, 233, 12, 244, 234, 18],⟨areaIndex (2,4,8),true,(137621/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 22, 235, 245, 13, 234, 220],⟨areaIndex (5,7,8),true,(107857/1000000)⟩⟩, .regular ⟨.polynomial 23,[255, 233, 243, 10, 7, 239, 189],⟨areaIndex (4,8,9),true,(57109/500000)⟩⟩,
   .regular ⟨.polynomial 46,[270, 18, 3],⟨areaIndex (0,3,5),true,(91303/250000)⟩⟩, .regular ⟨.polynomial 24,[19, 6, 235],⟨areaIndex (0,5,9),true,(364917/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[265, 8, 257],⟨areaIndex (1,2,3),true,(317819/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 225, 3],⟨areaIndex (2,8,9),false,(282569/500000)⟩⟩,
   .regular ⟨.polynomial 27,[240, 4, 28],⟨areaIndex (4,7,9),true,(329637/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (1,2,5),true,(317819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[235, 252, 263, 269, 166, 18, 246],⟨areaIndex (3,7,8),true,(65957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[235, 185, 11, 167, 264, 248, 2],⟨areaIndex (7,8,9),true,(61211/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(61211/500000)⟩, ⟨areaIndex (3,7,8),true,(65957/500000)⟩, ⟨areaIndex (1,2,5),true,(317819/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(329637/1000000)⟩, ⟨areaIndex (2,8,9),false,(282569/500000)⟩, ⟨areaIndex (1,2,3),true,(317819/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(364917/1000000)⟩, ⟨areaIndex (0,3,5),true,(91303/250000)⟩, ⟨areaIndex (4,8,9),true,(57109/500000)⟩,
   ⟨areaIndex (5,7,8),true,(107857/1000000)⟩, ⟨areaIndex (2,4,8),true,(137621/1000000)⟩, ⟨areaIndex (3,5,8),true,(113949/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[232, 18, 28, 263, 230, 251],⟨areaIndex (4,7,9),false,(146353/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[231, 4, 255, 29, 230, 246],⟨areaIndex (5,7,9),false,(633419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[6, 2, 256, 257, 17, 28, 8],⟨areaIndex (0,5,7),true,(39687/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[7, 3, 257, 258, 13, 260],⟨areaIndex (2,4,7),true,(34213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[8, 4, 258, 259, 29, 27],⟨areaIndex (2,5,7),true,(75839/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[26, 249, 6, 191, 12, 281, 2],⟨areaIndex (0,5,8),true,(15857/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[5, 6, 14, 250, 22, 1, 29],⟨areaIndex (2,5,8),true,(13379/62500)⟩⟩, .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [9, 241] ⟨areaIndex (1,2,4),true,(141999/500000)⟩,
   .regular ⟨.polynomial 31,[263, 17],⟨areaIndex (2,5,9),true,(707707/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 22, 251],⟨areaIndex (0,5,9),true,(45653/125000)⟩⟩,
   .regular ⟨.polynomial 0,[242, 273, 6],⟨areaIndex (3,4,7),false,(317941/500000)⟩⟩, .regular ⟨.polynomial 36,[274, 266, 12],⟨areaIndex (2,3,8),true,(158957/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(158957/500000)⟩, ⟨areaIndex (3,4,7),false,(317941/500000)⟩, ⟨areaIndex (0,5,9),true,(45653/125000)⟩,
   ⟨areaIndex (2,5,9),true,(707707/1000000)⟩, ⟨areaIndex (1,2,4),true,(141999/500000)⟩, ⟨areaIndex (2,5,8),true,(13379/62500)⟩,
   ⟨areaIndex (0,5,8),true,(15857/100000)⟩, ⟨areaIndex (2,5,7),true,(75839/500000)⟩, ⟨areaIndex (2,4,7),true,(34213/250000)⟩,
   ⟨areaIndex (0,5,7),true,(39687/200000)⟩, ⟨areaIndex (5,7,9),false,(633419/1000000)⟩, ⟨areaIndex (4,7,9),false,(146353/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[267, 266, 12],⟨areaIndex (2,8,9),true,(154211/500000)⟩⟩, .regular ⟨.polynomial 38,[199, 14, 257],⟨areaIndex (3,4,7),true,(38029/100000)⟩⟩,
   .regular ⟨.polynomial 8,[283, 263, 28, 265, 3],⟨areaIndex (1,3,9),true,(122387/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 267, 281, 279, 251],⟨areaIndex (2,4,5),true,(55761/500000)⟩⟩,
   .regular ⟨.polynomial 12,[299, 7, 6, 18, 249],⟨areaIndex (0,2,5),true,(186857/1000000)⟩⟩, .regular ⟨.polynomial 16,[266, 9, 282, 281, 2, 13, 247],⟨areaIndex (1,3,7),true,(13183/100000)⟩⟩,
   .regular ⟨.polynomial 52,[296, 9, 266, 1, 295, 11, 216],⟨areaIndex (0,8,9),true,(56837/500000)⟩⟩, .regular ⟨.polynomial 21,[283, 261, 270, 12, 280, 265, 249],⟨areaIndex (3,5,8),true,(22791/200000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 262, 264, 11, 275, 265, 18],⟨areaIndex (2,4,8),true,(68827/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 21, 266, 276, 12, 265, 251],⟨areaIndex (5,7,8),true,(107859/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[286, 264, 274, 9, 6, 270, 220],⟨areaIndex (4,8,9),true,(114219/1000000)⟩⟩, .regular ⟨.polynomial 46,[301, 17, 3],⟨areaIndex (0,3,5),true,(14621/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(14621/40000)⟩, ⟨areaIndex (4,8,9),true,(114219/1000000)⟩, ⟨areaIndex (5,7,8),true,(107859/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68827/500000)⟩, ⟨areaIndex (3,5,8),true,(22791/200000)⟩, ⟨areaIndex (0,8,9),true,(56837/500000)⟩,
   ⟨areaIndex (1,3,7),true,(13183/100000)⟩, ⟨areaIndex (0,2,5),true,(186857/1000000)⟩, ⟨areaIndex (2,4,5),true,(55761/500000)⟩,
   ⟨areaIndex (1,3,9),true,(122387/1000000)⟩, ⟨areaIndex (3,4,7),true,(38029/100000)⟩, ⟨areaIndex (2,8,9),true,(154211/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 24,[18, 5, 266],⟨areaIndex (0,5,9),true,(91311/250000)⟩⟩, .regular ⟨.polynomial 25,[296, 7, 288],⟨areaIndex (1,2,3),true,(31783/100000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 256, 3],⟨areaIndex (2,8,9),false,(35319/62500)⟩⟩, .regular ⟨.polynomial 27,[271, 4, 27],⟨areaIndex (4,7,9),true,(329641/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (1,2,5),true,(31783/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[266, 283, 294, 300, 197, 17, 277],⟨areaIndex (3,7,8),true,(26383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[262, 16, 26, 293, 260, 281],⟨areaIndex (4,7,9),false,(585369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[261, 3, 285, 27, 260, 276],⟨areaIndex (5,7,9),false,(316687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 32, 286, 287, 15, 26, 7],⟨areaIndex (0,5,7),true,(19871/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[6, 33, 287, 288, 12, 290],⟨areaIndex (2,4,7),true,(68433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[7, 34, 288, 289, 27, 25],⟨areaIndex (2,5,7),true,(151697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[24, 279, 5, 221, 11, 311, 2],⟨areaIndex (0,5,8),true,(158687/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(158687/1000000)⟩, ⟨areaIndex (2,5,7),true,(151697/1000000)⟩, ⟨areaIndex (2,4,7),true,(68433/500000)⟩,
   ⟨areaIndex (0,5,7),true,(19871/100000)⟩, ⟨areaIndex (5,7,9),false,(316687/500000)⟩, ⟨areaIndex (4,7,9),false,(585369/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(26383/200000)⟩, ⟨areaIndex (1,2,5),true,(31783/100000)⟩, ⟨areaIndex (4,7,9),true,(329641/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(35319/62500)⟩, ⟨areaIndex (1,2,3),true,(31783/100000)⟩, ⟨areaIndex (0,5,9),true,(91311/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[5, 36, 13, 280, 20, 1, 27],⟨areaIndex (2,5,8),true,(214079/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [8, 271] ⟨areaIndex (1,2,4),true,(35501/125000)⟩,
   .regular ⟨.polynomial 49,[293, 16],⟨areaIndex (2,3,5),true,(707709/1000000)⟩⟩, .regular ⟨.polynomial 31,[294, 17],⟨areaIndex (2,5,9),true,(707709/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 21, 282],⟨areaIndex (0,5,9),true,(365361/1000000)⟩⟩, .regular ⟨.polynomial 0,[273, 304, 7],⟨areaIndex (3,4,7),false,(158967/250000)⟩⟩,
   .regular ⟨.polynomial 36,[305, 297, 12],⟨areaIndex (2,3,8),true,(63583/200000)⟩⟩, .regular ⟨.polynomial 38,[229, 13, 287],⟨areaIndex (3,4,7),true,(380291/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[313, 293, 26, 295, 2],⟨areaIndex (1,3,9),true,(122391/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 297, 311, 309, 281],⟨areaIndex (2,4,5),true,(111523/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[329, 6, 5, 17, 279],⟨areaIndex (0,2,5),true,(93453/500000)⟩⟩, .regular ⟨.polynomial 16,[296, 9, 312, 311, 2, 13, 277],⟨areaIndex (1,3,7),true,(65917/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(65917/500000)⟩, ⟨areaIndex (0,2,5),true,(93453/500000)⟩, ⟨areaIndex (2,4,5),true,(111523/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(122391/1000000)⟩, ⟨areaIndex (3,4,7),true,(380291/1000000)⟩, ⟨areaIndex (2,3,8),true,(63583/200000)⟩,
   ⟨areaIndex (3,4,7),false,(158967/250000)⟩, ⟨areaIndex (0,5,9),true,(365361/1000000)⟩, ⟨areaIndex (2,5,9),true,(707709/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(707709/1000000)⟩, ⟨areaIndex (1,2,4),true,(35501/125000)⟩, ⟨areaIndex (2,5,8),true,(214079/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 52,[326, 8, 296, 1, 325, 11, 246],⟨areaIndex (0,8,9),true,(1421/12500)⟩⟩, .regular ⟨.polynomial 21,[313, 291, 300, 12, 310, 295, 279],⟨areaIndex (3,5,8),true,(113957/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 292, 294, 10, 305, 295, 18],⟨areaIndex (2,4,8),true,(68833/500000)⟩⟩, .regular ⟨.polynomial 46,[329, 15, 1],⟨areaIndex (0,3,5),true,(91411/250000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 3, 294],⟨areaIndex (0,5,9),true,(365367/1000000)⟩⟩, .regular ⟨.polynomial 25,[324, 5, 316],⟨areaIndex (1,2,3),true,(158917/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 284, 31],⟨areaIndex (2,8,9),false,(141273/250000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (1,2,5),true,(158917/500000)⟩⟩,
   .regular ⟨.polynomial 29,[17],⟨areaIndex (3,4,5),false,(292291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[289, 13, 23, 320, 287, 308],⟨areaIndex (4,7,9),false,(292677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[288, 30, 312, 24, 287, 303],⟨areaIndex (5,7,9),false,(316679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 59, 313, 314, 12, 23, 6],⟨areaIndex (0,5,7),true,(99407/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(99407/500000)⟩, ⟨areaIndex (5,7,9),false,(316679/500000)⟩, ⟨areaIndex (4,7,9),false,(292677/500000)⟩,
   ⟨areaIndex (3,4,5),false,(292291/1000000)⟩, ⟨areaIndex (1,2,5),true,(158917/500000)⟩, ⟨areaIndex (2,8,9),false,(141273/250000)⟩,
   ⟨areaIndex (1,2,3),true,(158917/500000)⟩, ⟨areaIndex (0,5,9),true,(365367/1000000)⟩, ⟨areaIndex (0,3,5),true,(91411/250000)⟩,
   ⟨areaIndex (2,4,8),true,(68833/500000)⟩, ⟨areaIndex (3,5,8),true,(113957/1000000)⟩, ⟨areaIndex (0,8,9),true,(1421/12500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[5, 60, 314, 315, 9, 317],⟨areaIndex (2,4,7),true,(136871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[6, 61, 315, 316, 24, 21],⟨areaIndex (2,5,7),true,(151703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[20, 306, 32, 248, 10, 338, 2],⟨areaIndex (0,5,8),true,(158731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[5, 63, 40, 307, 17, 1, 23],⟨areaIndex (2,5,8),true,(53521/250000)⟩⟩,
   .support 30 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [8, 298] ⟨areaIndex (1,2,4),true,(71003/250000)⟩, .regular ⟨.polynomial 33,[343, 2, 15],⟨areaIndex (0,3,5),true,(45711/125000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 17, 308],⟨areaIndex (0,5,9),true,(365411/1000000)⟩⟩, .regular ⟨.polynomial 0,[299, 330, 6],⟨areaIndex (3,4,7),false,(635863/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[337, 317, 20, 319, 0],⟨areaIndex (1,3,9),true,(122393/1000000)⟩⟩, .regular ⟨.polynomial 12,[352, 29, 2, 13, 302],⟨areaIndex (0,2,5),true,(46731/250000)⟩⟩,
   .regular ⟨.polynomial 16,[319, 5, 335, 334, 1, 9, 300],⟨areaIndex (1,3,7),true,(32959/250000)⟩⟩, .regular ⟨.polynomial 52,[349, 31, 319, 1, 348, 7, 269],⟨areaIndex (0,8,9),true,(113683/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(113683/1000000)⟩, ⟨areaIndex (1,3,7),true,(32959/250000)⟩, ⟨areaIndex (0,2,5),true,(46731/250000)⟩,
   ⟨areaIndex (1,3,9),true,(122393/1000000)⟩, ⟨areaIndex (3,4,7),false,(635863/1000000)⟩, ⟨areaIndex (0,5,9),true,(365411/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(45711/125000)⟩, ⟨areaIndex (1,2,4),true,(71003/250000)⟩, ⟨areaIndex (2,5,8),true,(53521/250000)⟩,
   ⟨areaIndex (0,5,8),true,(158731/1000000)⟩, ⟨areaIndex (2,5,7),true,(151703/1000000)⟩, ⟨areaIndex (2,4,7),true,(136871/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 54,[341, 32, 323, 16, 3, 26, 270],⟨areaIndex (1,4,9),true,(59773/100000)⟩⟩, .regular ⟨.polynomial 44,[12, 315, 317, 33, 328, 318, 14],⟨areaIndex (2,4,8),true,(13767/100000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 2, 316],⟨areaIndex (0,5,9),true,(182707/500000)⟩⟩, .regular ⟨.polynomial 25,[346, 4, 338],⟨areaIndex (1,2,3),true,(79459/250000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 306, 53],⟨areaIndex (2,8,9),false,(17659/31250)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (1,2,5),true,(79459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[310, 34, 17, 341, 308, 329],⟨areaIndex (4,7,9),false,(585349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[309, 51, 333, 18, 308, 324],⟨areaIndex (5,7,9),false,(633353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 80, 334, 335, 10, 17, 5],⟨areaIndex (0,5,7),true,(198853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[4, 81, 335, 336, 7, 338],⟨areaIndex (2,4,7),true,(136873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[5, 82, 336, 337, 18, 42],⟨areaIndex (2,5,7),true,(30341/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[15, 327, 53, 269, 17, 359, 2],⟨areaIndex (0,5,8),true,(39687/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(39687/250000)⟩, ⟨areaIndex (2,5,7),true,(30341/200000)⟩, ⟨areaIndex (2,4,7),true,(136873/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(198853/1000000)⟩, ⟨areaIndex (5,7,9),false,(633353/1000000)⟩, ⟨areaIndex (4,7,9),false,(585349/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(79459/250000)⟩, ⟨areaIndex (2,8,9),false,(17659/31250)⟩, ⟨areaIndex (1,2,3),true,(79459/250000)⟩,
   ⟨areaIndex (0,5,9),true,(182707/500000)⟩, ⟨areaIndex (2,4,8),true,(13767/100000)⟩, ⟨areaIndex (1,4,9),true,(59773/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[5, 84, 61, 328, 38, 1, 44],⟨areaIndex (2,5,8),true,(42817/200000)⟩⟩, .regular ⟨.polynomial 33,[363, 1, 35],⟨areaIndex (0,3,5),true,(73141/200000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 14, 328],⟨areaIndex (0,5,9),true,(365431/1000000)⟩⟩, .regular ⟨.polynomial 12,[370, 47, 0, 9, 320],⟨areaIndex (0,2,5),true,(186931/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[366, 48, 336, 0, 365, 3, 286],⟨areaIndex (0,8,9),true,(28421/250000)⟩⟩, .regular ⟨.polynomial 44,[7, 331, 333, 49, 344, 334, 9],⟨areaIndex (2,4,8),true,(17209/125000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 1, 332],⟨areaIndex (0,5,9),true,(45679/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(45679/125000)⟩, ⟨areaIndex (2,4,8),true,(17209/125000)⟩, ⟨areaIndex (0,8,9),true,(28421/250000)⟩,
   ⟨areaIndex (0,2,5),true,(186931/1000000)⟩, ⟨areaIndex (0,5,9),true,(365431/1000000)⟩, ⟨areaIndex (0,3,5),true,(73141/200000)⟩,
   ⟨areaIndex (2,5,8),true,(42817/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(73141/200000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(45679/125000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(32959/250000)⟩,
   ⟨areaIndex (1,4,9),true,(59773/100000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(63583/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(136873/1000000)⟩, ⟨areaIndex (2,4,8),true,(17209/125000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,5,9),true,(707709/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(292291/1000000)⟩, ⟨areaIndex (3,4,7),true,(380291/1000000)⟩, ⟨areaIndex (3,4,8),true,(9711/62500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppppStage0
