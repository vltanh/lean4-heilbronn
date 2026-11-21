module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(680637/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((219613/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(34999/62500)), ((212863/1000000),(701737/1000000)), ((4592/15625),(907/1000)), ((78869/200000),(439901/500000)), ((71/100),(1)), ((119863/1000000),(557897/1000000))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,5),false,(198239470947/250000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(880193414451/1000000000000)⟩,
   ⟨areaIndex (0,1,8),false,(146963325681/200000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(325542871623/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(814158800091/1000000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (198239470947/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (880193414451/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (146963325681/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (325542871623/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (814158800091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 2 1 3 4 9

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 3 1 4 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 4 0 3 7 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 4 2 3 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 5 1 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 7 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 8 9 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,5,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-105741/100000),[(1,3,5)]), ((-105741/100000),[(1,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,4,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 4 3 5 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 1 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 4 0 3 5 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 5 0 4 8 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 0 1 2 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,4,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,3,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 0 3 4 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,4,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,3,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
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
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[42, 30, 39, 31, 6],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 1,[63, 22, 55, 32, 8],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 22, 39, 32, 4],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 25, 40, 31, 5],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 62, 27, 69, 1, 65, 12],⟨areaIndex (1,4,9),true,(93903/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 60, 1, 62, 40, 61, 17],⟨areaIndex (4,5,7),true,(95859/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 1, 52, 44, 59, 41, 17],⟨areaIndex (3,7,9),true,(50097/500000)⟩⟩, .regular ⟨.polynomial 7,[38, 42, 29, 50, 35, 45, 11],⟨areaIndex (2,3,7),true,(89027/500000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 36, 33, 50, 43, 39, 9],⟨areaIndex (1,3,7),true,(152649/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 3, 40, 44, 51, 34, 14],⟨areaIndex (2,4,7),true,(10039/100000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 24, 9, 34, 40, 27, 10],⟨areaIndex (2,4,8),true,(2039/20000)⟩⟩, .regular ⟨.polynomial 11,[37, 38, 40, 29, 42, 25, 14],⟨areaIndex (5,8,9),true,(28503/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(28503/250000)⟩, ⟨areaIndex (2,4,8),true,(2039/20000)⟩, ⟨areaIndex (2,4,7),true,(10039/100000)⟩,
   ⟨areaIndex (1,3,7),true,(152649/1000000)⟩, ⟨areaIndex (2,3,7),true,(89027/500000)⟩, ⟨areaIndex (3,7,9),true,(50097/500000)⟩,
   ⟨areaIndex (4,5,7),true,(95859/1000000)⟩, ⟨areaIndex (1,4,9),true,(93903/1000000)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[75, 67, 3],⟨areaIndex (0,1,3),true,(338649/1000000)⟩⟩, .regular ⟨.polynomial 13,[73, 68, 5],⟨areaIndex (0,2,3),true,(182027/500000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 60, 7],⟨areaIndex (0,3,9),true,(143097/500000)⟩⟩, .regular ⟨.polynomial 15,[50, 11, 9],⟨areaIndex (1,4,5),true,(28259/100000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 5, 40],⟨areaIndex (2,3,4),true,(148881/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 45, 11],⟨areaIndex (2,4,5),true,(289249/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 36, 6],⟨areaIndex (3,5,9),true,(75003/250000)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [56, 19] ⟨areaIndex (1,5,9),true,(39921/250000)⟩,
   .regular ⟨.polynomial 20,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 20,[52],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(351119/500000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(710751/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(710751/1000000)⟩, ⟨areaIndex (2,4,5),false,(351119/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,5,9),true,(39921/250000)⟩, ⟨areaIndex (3,5,9),true,(75003/250000)⟩,
   ⟨areaIndex (2,4,5),true,(289249/1000000)⟩, ⟨areaIndex (2,3,4),true,(148881/500000)⟩, ⟨areaIndex (1,4,5),true,(28259/100000)⟩,
   ⟨areaIndex (0,3,9),true,(143097/500000)⟩, ⟨areaIndex (0,2,3),true,(182027/500000)⟩, ⟨areaIndex (0,1,3),true,(338649/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[35, 59, 75, 87, 83, 64, 13],⟨areaIndex (2,7,8),true,(60423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[36, 60, 76, 88, 10, 22, 48],⟨areaIndex (3,7,9),true,(29537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[37, 61, 77, 89, 71, 58, 40],⟨areaIndex (7,8,9),true,(119567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[36, 61, 74, 90, 79, 11, 44],⟨areaIndex (4,5,7),true,(58497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[35, 49, 76, 82, 40, 38],⟨areaIndex (0,1,8),false,(696959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[36, 50, 77, 83, 15, 60],⟨areaIndex (2,3,8),true,(111799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[35, 52, 26, 21, 69, 60, 29],⟨areaIndex (2,7,9),true,(94921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[35, 3, 27, 66, 75, 14, 62],⟨areaIndex (2,3,7),true,(203449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 56, 21, 2, 73, 23, 67],⟨areaIndex (1,7,8),true,(25389/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 55, 61, 1, 98, 20, 97],⟨areaIndex (0,1,7),true,(118187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[13, 56, 62, 2, 10, 12],⟨areaIndex (3,4,7),false,(136771/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 57, 63, 3, 14],⟨areaIndex (3,5,7),false,(610551/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(610551/1000000)⟩, ⟨areaIndex (3,4,7),false,(136771/250000)⟩, ⟨areaIndex (0,1,7),true,(118187/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(25389/250000)⟩, ⟨areaIndex (2,3,7),true,(203449/1000000)⟩, ⟨areaIndex (2,7,9),true,(94921/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(111799/1000000)⟩, ⟨areaIndex (0,1,8),false,(696959/1000000)⟩, ⟨areaIndex (4,5,7),true,(58497/500000)⟩,
   ⟨areaIndex (7,8,9),true,(119567/1000000)⟩, ⟨areaIndex (3,7,9),true,(29537/200000)⟩, ⟨areaIndex (2,7,8),true,(60423/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 52, 55, 60, 92, 88, 85],⟨areaIndex (0,5,8),true,(62309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[1, 50, 56, 58, 34, 17, 70],⟨areaIndex (1,8,9),true,(25817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 51, 57, 59, 68, 37, 7],⟨areaIndex (2,8,9),true,(9519/100000)⟩⟩, .regular ⟨.polynomial 22,[6, 58],⟨areaIndex (1,3,5),true,(350703/500000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 59],⟨areaIndex (2,3,5),true,(90087/125000)⟩⟩, .regular ⟨.polynomial 23,[20, 60],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 89, 9],⟨areaIndex (0,1,8),true,(312743/1000000)⟩⟩, .regular ⟨.polynomial 25,[103, 90, 18],⟨areaIndex (0,2,8),true,(153423/500000)⟩⟩,
   .regular ⟨.polynomial 26,[98, 7, 65],⟨areaIndex (0,3,5),true,(155309/500000)⟩⟩, .regular ⟨.polynomial 27,[100, 91, 19],⟨areaIndex (0,3,9),true,(66737/200000)⟩⟩,
   .regular ⟨.polynomial 28,[93, 92, 19],⟨areaIndex (0,8,9),true,(305567/1000000)⟩⟩, .regular ⟨.polynomial 29,[37, 75, 19],⟨areaIndex (2,4,5),true,(19399/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(19399/62500)⟩, ⟨areaIndex (0,8,9),true,(305567/1000000)⟩, ⟨areaIndex (0,3,9),true,(66737/200000)⟩,
   ⟨areaIndex (0,3,5),true,(155309/500000)⟩, ⟨areaIndex (0,2,8),true,(153423/500000)⟩, ⟨areaIndex (0,1,8),true,(312743/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(90087/125000)⟩, ⟨areaIndex (1,3,5),true,(350703/500000)⟩,
   ⟨areaIndex (2,8,9),true,(9519/100000)⟩, ⟨areaIndex (1,8,9),true,(25817/250000)⟩, ⟨areaIndex (0,5,8),true,(62309/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[90, 78, 87, 7, 54],⟨areaIndex (2,5,9),true,(109039/1000000)⟩⟩, .regular ⟨.polynomial 2,[93, 30, 9, 79, 28],⟨areaIndex (1,3,9),true,(102681/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 69, 18, 71, 14],⟨areaIndex (2,3,8),true,(140767/1000000)⟩⟩, .regular ⟨.polynomial 3,[93, 73, 11, 79, 30],⟨areaIndex (1,5,7),true,(50263/500000)⟩⟩,
   .regular ⟨.polynomial 31,[74, 41, 71, 4, 73, 42, 28],⟨areaIndex (5,7,8),true,(11721/125000)⟩⟩, .regular ⟨.polynomial 8,[91, 81, 78, 95, 88, 12, 30],⟨areaIndex (1,3,7),true,(5497/31250)⟩⟩,
   .regular ⟨.polynomial 9,[98, 26, 13, 89, 96, 79, 59],⟨areaIndex (2,4,7),true,(104883/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 69, 35, 79, 5, 72, 55],⟨areaIndex (1,4,8),true,(6881/62500)⟩⟩,
   .regular ⟨.polynomial 10,[15, 70, 7, 80, 86, 73, 56],⟨areaIndex (2,4,8),true,(105409/1000000)⟩⟩, .regular ⟨.polynomial 11,[83, 18, 9, 75, 16, 71, 33],⟨areaIndex (5,8,9),true,(147369/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[93, 6, 30],⟨areaIndex (1,4,5),true,(7763/25000)⟩⟩, .regular ⟨.polynomial 16,[8, 2, 83],⟨areaIndex (2,3,4),true,(42397/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(42397/125000)⟩, ⟨areaIndex (1,4,5),true,(7763/25000)⟩, ⟨areaIndex (5,8,9),true,(147369/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(105409/1000000)⟩, ⟨areaIndex (1,4,8),true,(6881/62500)⟩, ⟨areaIndex (2,4,7),true,(104883/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(5497/31250)⟩, ⟨areaIndex (5,7,8),true,(11721/125000)⟩, ⟨areaIndex (1,5,7),true,(50263/500000)⟩,
   ⟨areaIndex (2,3,8),true,(140767/1000000)⟩, ⟨areaIndex (1,3,9),true,(102681/1000000)⟩, ⟨areaIndex (2,5,9),true,(109039/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[39, 9, 81],⟨areaIndex (2,5,8),false,(673233/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 89, 33],⟨areaIndex (2,4,5),true,(314877/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[83, 81, 9],⟨areaIndex (3,5,7),true,(34971/125000)⟩⟩, .regular ⟨.polynomial 18,[84, 81, 5],⟨areaIndex (3,5,9),true,(333369/1000000)⟩⟩,
   .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [24, 64] ⟨areaIndex (1,5,9),true,(40347/250000)⟩, .regular ⟨.polynomial 20,[24],⟨areaIndex (3,4,5),false,(34913/125000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(82603/125000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(685123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[79, 103, 119, 34, 24, 108, 11],⟨areaIndex (2,7,8),true,(125797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[80, 104, 120, 35, 23, 19, 92],⟨areaIndex (3,7,9),true,(167683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[81, 105, 121, 36, 23, 32, 84],⟨areaIndex (7,8,9),true,(124829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[42, 38, 118, 37, 123, 12, 88],⟨areaIndex (4,5,7),true,(4881/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4881/40000)⟩, ⟨areaIndex (7,8,9),true,(124829/1000000)⟩, ⟨areaIndex (3,7,9),true,(167683/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(125797/1000000)⟩, ⟨areaIndex (2,3,4),false,(685123/1000000)⟩, ⟨areaIndex (2,4,5),false,(82603/125000)⟩,
   ⟨areaIndex (3,4,5),false,(34913/125000)⟩, ⟨areaIndex (1,5,9),true,(40347/250000)⟩, ⟨areaIndex (3,5,9),true,(333369/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(34971/125000)⟩, ⟨areaIndex (2,4,5),true,(314877/1000000)⟩, ⟨areaIndex (2,5,8),false,(673233/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[77, 9, 20, 18, 111, 102, 23],⟨areaIndex (2,7,9),true,(95849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[77, 1, 21, 108, 117, 13, 32],⟨areaIndex (2,3,7),true,(26909/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 98, 17, 23, 115, 20, 109],⟨areaIndex (1,7,8),true,(21151/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[54, 12, 103, 1, 7, 9],⟨areaIndex (3,4,7),false,(103711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[55, 13, 104, 2, 55],⟨areaIndex (3,5,7),false,(74841/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 24, 8, 105, 142, 141, 34],⟨areaIndex (0,1,7),true,(24671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 94, 97, 102, 33, 130, 127],⟨areaIndex (0,5,8),true,(33007/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 26, 98, 100, 39, 25],⟨areaIndex (1,3,8),true,(136271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[3, 27, 99, 101, 30, 15, 113],⟨areaIndex (1,8,9),true,(52569/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 28, 100, 102, 111, 32, 8],⟨areaIndex (2,8,9),true,(95933/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 101],⟨areaIndex (1,3,5),true,(141121/200000)⟩⟩, .regular ⟨.polynomial 23,[14, 102],⟨areaIndex (2,3,5),true,(725647/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(725647/1000000)⟩, ⟨areaIndex (1,3,5),true,(141121/200000)⟩, ⟨areaIndex (2,8,9),true,(95933/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(52569/500000)⟩, ⟨areaIndex (1,3,8),true,(136271/1000000)⟩, ⟨areaIndex (0,5,8),true,(33007/250000)⟩,
   ⟨areaIndex (0,1,7),true,(24671/200000)⟩, ⟨areaIndex (3,5,7),false,(74841/125000)⟩, ⟨areaIndex (3,4,7),false,(103711/200000)⟩,
   ⟨areaIndex (1,7,8),true,(21151/200000)⟩, ⟨areaIndex (2,3,7),true,(26909/125000)⟩, ⟨areaIndex (2,7,9),true,(95849/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[144, 131, 15],⟨areaIndex (0,2,8),true,(311797/1000000)⟩⟩, .regular ⟨.polynomial 26,[139, 6, 106],⟨areaIndex (0,3,5),true,(79507/250000)⟩⟩,
   .regular ⟨.polynomial 27,[141, 132, 16],⟨areaIndex (0,3,9),true,(353683/1000000)⟩⟩, .regular ⟨.polynomial 28,[134, 133, 16],⟨areaIndex (0,8,9),true,(310829/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 32, 112],⟨areaIndex (1,3,4),true,(339367/1000000)⟩⟩, .regular ⟨.polynomial 29,[34, 117, 17],⟨areaIndex (2,4,5),true,(79977/250000)⟩⟩,
   .regular ⟨.polynomial 0,[132, 120, 129, 6, 96],⟨areaIndex (2,5,9),true,(109703/1000000)⟩⟩, .regular ⟨.polynomial 2,[135, 27, 8, 121, 70],⟨areaIndex (1,3,9),true,(26633/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 111, 38, 113, 15],⟨areaIndex (1,3,8),true,(34231/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 112, 19, 114, 16],⟨areaIndex (2,3,8),true,(18269/125000)⟩⟩,
   .regular ⟨.polynomial 3,[136, 31, 11, 122, 73],⟨areaIndex (1,5,7),true,(25259/250000)⟩⟩, .regular ⟨.polynomial 31,[32, 38, 114, 5, 116, 40, 27],⟨areaIndex (5,7,8),true,(20141/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20141/200000)⟩, ⟨areaIndex (1,5,7),true,(25259/250000)⟩, ⟨areaIndex (2,3,8),true,(18269/125000)⟩,
   ⟨areaIndex (1,3,8),true,(34231/250000)⟩, ⟨areaIndex (1,3,9),true,(26633/250000)⟩, ⟨areaIndex (2,5,9),true,(109703/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(79977/250000)⟩, ⟨areaIndex (1,3,4),true,(339367/1000000)⟩, ⟨areaIndex (0,8,9),true,(310829/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(353683/1000000)⟩, ⟨areaIndex (0,3,5),true,(79507/250000)⟩, ⟨areaIndex (0,2,8),true,(311797/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[7, 124, 121, 138, 131, 12, 29],⟨areaIndex (1,3,7),true,(189147/1000000)⟩⟩, .regular ⟨.polynomial 9,[141, 25, 13, 132, 139, 122, 102],⟨areaIndex (2,4,7),true,(5291/50000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 112, 33, 122, 6, 115, 98],⟨areaIndex (1,4,8),true,(111211/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 113, 8, 123, 129, 116, 99],⟨areaIndex (2,4,8),true,(2121/20000)⟩⟩,
   .regular ⟨.polynomial 11,[126, 18, 10, 118, 16, 114, 32],⟨areaIndex (5,8,9),true,(154947/1000000)⟩⟩, .regular ⟨.polynomial 12,[23, 156, 4],⟨areaIndex (0,1,3),true,(202751/500000)⟩⟩,
   .regular ⟨.polynomial 37,[162, 153, 4],⟨areaIndex (0,2,4),true,(14591/50000)⟩⟩, .regular ⟨.polynomial 15,[138, 8, 31],⟨areaIndex (1,4,5),true,(316061/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 29, 8],⟨areaIndex (1,5,8),true,(38437/125000)⟩⟩, .regular ⟨.polynomial 16,[11, 5, 129],⟨areaIndex (2,3,4),true,(172601/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 134, 34],⟨areaIndex (2,4,5),true,(64169/200000)⟩⟩, .regular ⟨.polynomial 34,[128, 126, 11],⟨areaIndex (3,5,7),true,(57341/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(57341/200000)⟩, ⟨areaIndex (2,4,5),true,(64169/200000)⟩, ⟨areaIndex (2,3,4),true,(172601/500000)⟩,
   ⟨areaIndex (1,5,8),true,(38437/125000)⟩, ⟨areaIndex (1,4,5),true,(316061/1000000)⟩, ⟨areaIndex (0,2,4),true,(14591/50000)⟩,
   ⟨areaIndex (0,1,3),true,(202751/500000)⟩, ⟨areaIndex (5,8,9),true,(154947/1000000)⟩, ⟨areaIndex (2,4,8),true,(2121/20000)⟩,
   ⟨areaIndex (1,4,8),true,(111211/1000000)⟩, ⟨areaIndex (2,4,7),true,(5291/50000)⟩, ⟨areaIndex (1,3,7),true,(189147/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 18,[129, 126, 7],⟨areaIndex (3,5,9),true,(340947/1000000)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [26, 109] ⟨areaIndex (1,5,9),true,(32471/200000)⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (3,4,5),false,(274353/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(327399/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(135831/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[124, 148, 164, 35, 28, 153, 13],⟨areaIndex (2,7,8),true,(5069/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[125, 149, 165, 36, 27, 22, 137],⟨areaIndex (3,7,9),true,(17451/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[126, 150, 166, 37, 27, 34, 129],⟨areaIndex (7,8,9),true,(15731/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[87, 41, 163, 38, 168, 12, 133],⟨areaIndex (4,5,7),true,(30691/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[122, 9, 22, 20, 156, 147, 26],⟨areaIndex (2,7,9),true,(9619/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[123, 139, 13, 25, 130, 128],⟨areaIndex (0,1,8),false,(696897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[123, 2, 24, 154, 163, 13, 35],⟨areaIndex (2,3,7),true,(21703/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(21703/100000)⟩, ⟨areaIndex (0,1,8),false,(696897/1000000)⟩, ⟨areaIndex (2,7,9),true,(9619/100000)⟩,
   ⟨areaIndex (4,5,7),true,(30691/250000)⟩, ⟨areaIndex (7,8,9),true,(15731/125000)⟩, ⟨areaIndex (3,7,9),true,(17451/100000)⟩,
   ⟨areaIndex (2,7,8),true,(5069/40000)⟩, ⟨areaIndex (2,3,4),false,(135831/200000)⟩, ⟨areaIndex (2,4,5),false,(327399/500000)⟩,
   ⟨areaIndex (3,4,5),false,(274353/1000000)⟩, ⟨areaIndex (1,5,9),true,(32471/200000)⟩, ⟨areaIndex (3,5,9),true,(340947/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 144, 20, 26, 161, 23, 155],⟨areaIndex (1,7,8),true,(108013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[100, 13, 149, 1, 186, 19, 185],⟨areaIndex (0,1,7),true,(62521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[101, 14, 150, 2, 9, 11],⟨areaIndex (3,4,7),false,(102531/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[102, 15, 151, 3, 102],⟨areaIndex (3,5,7),false,(59697/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 140, 143, 148, 38, 176, 173],⟨areaIndex (0,5,8),true,(66911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 29, 144, 146, 42, 28],⟨areaIndex (1,3,8),true,(13939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[2, 30, 145, 147, 34, 16, 159],⟨areaIndex (1,8,9),true,(106087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 31, 146, 148, 157, 36, 9],⟨areaIndex (2,8,9),true,(96099/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 147],⟨areaIndex (1,3,5),true,(707863/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 148],⟨areaIndex (2,3,5),true,(29063/40000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 177, 9],⟨areaIndex (0,1,8),true,(65211/200000)⟩⟩, .regular ⟨.polynomial 25,[191, 178, 17],⟨areaIndex (0,2,8),true,(12509/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(12509/40000)⟩, ⟨areaIndex (0,1,8),true,(65211/200000)⟩, ⟨areaIndex (2,3,5),true,(29063/40000)⟩,
   ⟨areaIndex (1,3,5),true,(707863/1000000)⟩, ⟨areaIndex (2,8,9),true,(96099/1000000)⟩, ⟨areaIndex (1,8,9),true,(106087/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(13939/100000)⟩, ⟨areaIndex (0,5,8),true,(66911/500000)⟩, ⟨areaIndex (3,5,7),false,(59697/100000)⟩,
   ⟨areaIndex (3,4,7),false,(102531/200000)⟩, ⟨areaIndex (0,1,7),true,(62521/500000)⟩, ⟨areaIndex (1,7,8),true,(108013/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[186, 7, 153],⟨areaIndex (0,3,5),true,(159911/500000)⟩⟩, .regular ⟨.polynomial 27,[188, 179, 18],⟨areaIndex (0,3,9),true,(36051/100000)⟩⟩,
   .regular ⟨.polynomial 28,[181, 180, 18],⟨areaIndex (0,8,9),true,(38981/125000)⟩⟩, .regular ⟨.polynomial 35,[9, 36, 159],⟨areaIndex (1,3,4),true,(343601/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[38, 164, 19],⟨areaIndex (2,4,5),true,(20099/62500)⟩⟩, .regular ⟨.polynomial 0,[179, 167, 176, 7, 143],⟨areaIndex (2,5,9),true,(109827/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[182, 29, 9, 168, 117],⟨areaIndex (1,3,9),true,(5377/50000)⟩⟩, .regular ⟨.polynomial 36,[10, 158, 42, 160, 15],⟨areaIndex (1,3,8),true,(69871/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 159, 20, 161, 16],⟨areaIndex (2,3,8),true,(147001/1000000)⟩⟩, .regular ⟨.polynomial 3,[183, 33, 12, 169, 120],⟨areaIndex (1,5,7),true,(50989/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 42, 163, 39, 196, 5, 29],⟨areaIndex (0,5,8),true,(8371/62500)⟩⟩, .regular ⟨.polynomial 31,[35, 43, 162, 6, 164, 45, 30],⟨areaIndex (5,7,8),true,(20659/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20659/200000)⟩, ⟨areaIndex (0,5,8),true,(8371/62500)⟩, ⟨areaIndex (1,5,7),true,(50989/500000)⟩,
   ⟨areaIndex (2,3,8),true,(147001/1000000)⟩, ⟨areaIndex (1,3,8),true,(69871/500000)⟩, ⟨areaIndex (1,3,9),true,(5377/50000)⟩,
   ⟨areaIndex (2,5,9),true,(109827/1000000)⟩, ⟨areaIndex (2,4,5),true,(20099/62500)⟩, ⟨areaIndex (1,3,4),true,(343601/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(38981/125000)⟩, ⟨areaIndex (0,3,9),true,(36051/100000)⟩, ⟨areaIndex (0,3,5),true,(159911/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[8, 172, 169, 186, 179, 14, 32],⟨areaIndex (1,3,7),true,(191621/1000000)⟩⟩, .regular ⟨.polynomial 40,[159, 12, 10, 171, 195, 166, 145],⟨areaIndex (0,4,8),true,(10403/100000)⟩⟩,
   .regular ⟨.polynomial 9,[190, 29, 16, 181, 188, 171, 151],⟨areaIndex (2,4,7),true,(105977/1000000)⟩⟩, .regular ⟨.polynomial 32,[18, 161, 37, 171, 8, 164, 147],⟨areaIndex (1,4,8),true,(55847/500000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 162, 10, 172, 178, 165, 148],⟨areaIndex (2,4,8),true,(10617/100000)⟩⟩, .regular ⟨.polynomial 41,[214, 33, 188, 196, 207, 28, 107],⟨areaIndex (0,1,9),true,(12371/125000)⟩⟩,
   .regular ⟨.polynomial 11,[176, 22, 13, 168, 20, 164, 37],⟨areaIndex (5,8,9),true,(9793/62500)⟩⟩, .regular ⟨.polynomial 37,[211, 202, 4],⟨areaIndex (0,2,4),true,(291977/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[206, 6, 176],⟨areaIndex (0,3,4),true,(29003/100000)⟩⟩, .regular ⟨.polynomial 43,[207, 10, 174],⟨areaIndex (0,3,5),true,(4999/15625)⟩⟩,
   .regular ⟨.polynomial 15,[189, 12, 37],⟨areaIndex (1,4,5),true,(158871/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 34, 11],⟨areaIndex (1,5,8),true,(156643/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(156643/500000)⟩, ⟨areaIndex (1,4,5),true,(158871/500000)⟩, ⟨areaIndex (0,3,5),true,(4999/15625)⟩,
   ⟨areaIndex (0,3,4),true,(29003/100000)⟩, ⟨areaIndex (0,2,4),true,(291977/1000000)⟩, ⟨areaIndex (5,8,9),true,(9793/62500)⟩,
   ⟨areaIndex (0,1,9),true,(12371/125000)⟩, ⟨areaIndex (2,4,8),true,(10617/100000)⟩, ⟨areaIndex (1,4,8),true,(55847/500000)⟩,
   ⟨areaIndex (2,4,7),true,(105977/1000000)⟩, ⟨areaIndex (0,4,8),true,(10403/100000)⟩, ⟨areaIndex (1,3,7),true,(191621/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[15, 7, 180],⟨areaIndex (2,3,4),true,(346171/1000000)⟩⟩, .regular ⟨.polynomial 33,[136, 16, 178],⟨areaIndex (2,5,8),false,(666999/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 186, 41],⟨areaIndex (2,4,5),true,(321741/1000000)⟩⟩, .regular ⟨.polynomial 34,[180, 178, 15],⟨areaIndex (3,5,7),true,(57859/200000)⟩⟩,
   .regular ⟨.polynomial 18,[181, 178, 9],⟨areaIndex (3,5,9),true,(10709/31250)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [32, 161] ⟨areaIndex (1,5,9),true,(81437/500000)⟩,
   .regular ⟨.polynomial 20,[32],⟨areaIndex (3,4,5),false,(10937/40000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(653829/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(678259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[176, 200, 216, 43, 33, 205, 16],⟨areaIndex (2,7,8),true,(63457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[177, 201, 217, 44, 32, 27, 189],⟨areaIndex (3,7,9),true,(88301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[178, 202, 218, 45, 32, 40, 181],⟨areaIndex (7,8,9),true,(126129/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(126129/1000000)⟩, ⟨areaIndex (3,7,9),true,(88301/500000)⟩, ⟨areaIndex (2,7,8),true,(63457/500000)⟩,
   ⟨areaIndex (2,3,4),false,(678259/1000000)⟩, ⟨areaIndex (2,4,5),false,(653829/1000000)⟩, ⟨areaIndex (3,4,5),false,(10937/40000)⟩,
   ⟨areaIndex (1,5,9),true,(81437/500000)⟩, ⟨areaIndex (3,5,9),true,(10709/31250)⟩, ⟨areaIndex (3,5,7),true,(57859/200000)⟩,
   ⟨areaIndex (2,4,5),true,(321741/1000000)⟩, ⟨areaIndex (2,5,8),false,(666999/1000000)⟩, ⟨areaIndex (2,3,4),true,(346171/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[49, 47, 215, 46, 220, 13, 185],⟨areaIndex (4,5,7),true,(122991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[176, 190, 26, 223, 19, 30, 7],⟨areaIndex (1,8,9),true,(4281/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[175, 10, 28, 25, 209, 200, 32],⟨areaIndex (2,7,9),true,(1504/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[176, 192, 15, 31, 183, 181],⟨areaIndex (0,1,8),false,(696057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[176, 3, 30, 207, 216, 15, 42],⟨areaIndex (2,3,7),true,(54413/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 197, 24, 32, 214, 28, 208],⟨areaIndex (1,7,8),true,(108437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[153, 14, 202, 1, 9, 11],⟨areaIndex (3,4,7),false,(255783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[154, 15, 203, 2, 154],⟨areaIndex (3,5,7),false,(149087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[18, 32, 10, 204, 241, 240, 45],⟨areaIndex (0,1,7),true,(62747/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 193, 196, 201, 23, 229, 226],⟨areaIndex (0,5,8),true,(26851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 34, 197, 199, 49, 33],⟨areaIndex (1,3,8),true,(140273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 35, 198, 200, 209, 41, 8],⟨areaIndex (2,8,9),true,(96131/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(96131/1000000)⟩, ⟨areaIndex (1,3,8),true,(140273/1000000)⟩, ⟨areaIndex (0,5,8),true,(26851/200000)⟩,
   ⟨areaIndex (0,1,7),true,(62747/500000)⟩, ⟨areaIndex (3,5,7),false,(149087/250000)⟩, ⟨areaIndex (3,4,7),false,(255783/500000)⟩,
   ⟨areaIndex (1,7,8),true,(108437/1000000)⟩, ⟨areaIndex (2,3,7),true,(54413/250000)⟩, ⟨areaIndex (0,1,8),false,(696057/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1504/15625)⟩, ⟨areaIndex (1,8,9),true,(4281/40000)⟩, ⟨areaIndex (4,5,7),true,(122991/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[6, 199],⟨areaIndex (1,3,5),true,(708287/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 200],⟨areaIndex (2,3,5),true,(181691/250000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 229, 8],⟨areaIndex (0,1,8),true,(326931/1000000)⟩⟩, .regular ⟨.polynomial 25,[243, 230, 17],⟨areaIndex (0,2,8),true,(156457/500000)⟩⟩,
   .regular ⟨.polynomial 26,[238, 6, 205],⟨areaIndex (0,3,5),true,(64051/200000)⟩⟩, .regular ⟨.polynomial 27,[240, 231, 18],⟨areaIndex (0,3,9),true,(181301/500000)⟩⟩,
   .regular ⟨.polynomial 28,[233, 232, 18],⟨areaIndex (0,8,9),true,(312129/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 39, 211],⟨areaIndex (1,3,4),true,(344967/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[41, 216, 19],⟨areaIndex (2,4,5),true,(20123/62500)⟩⟩, .regular ⟨.polynomial 0,[231, 219, 228, 7, 195],⟨areaIndex (2,5,9),true,(109853/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[234, 29, 9, 220, 169],⟨areaIndex (1,3,9),true,(53881/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 210, 46, 212, 15],⟨areaIndex (1,3,8),true,(140339/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(140339/1000000)⟩, ⟨areaIndex (1,3,9),true,(53881/500000)⟩, ⟨areaIndex (2,5,9),true,(109853/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(20123/62500)⟩, ⟨areaIndex (1,3,4),true,(344967/1000000)⟩, ⟨areaIndex (0,8,9),true,(312129/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(181301/500000)⟩, ⟨areaIndex (0,3,5),true,(64051/200000)⟩, ⟨areaIndex (0,2,8),true,(156457/500000)⟩,
   ⟨areaIndex (0,1,8),true,(326931/1000000)⟩, ⟨areaIndex (2,3,5),true,(181691/250000)⟩, ⟨areaIndex (1,3,5),true,(708287/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[10, 211, 19, 213, 16],⟨areaIndex (2,3,8),true,(1841/12500)⟩⟩, .regular ⟨.polynomial 44,[257, 11, 8, 235, 198],⟨areaIndex (0,2,5),true,(98339/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[236, 34, 13, 222, 173],⟨areaIndex (1,5,7),true,(102287/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 46, 216, 43, 249, 6, 30],⟨areaIndex (0,5,8),true,(16789/125000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 47, 215, 7, 217, 49, 31],⟨areaIndex (5,7,8),true,(51981/500000)⟩⟩, .regular ⟨.polynomial 45,[44, 225, 222, 3, 252, 8, 176],⟨areaIndex (0,4,7),true,(93001/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 226, 223, 240, 233, 16, 34],⟨areaIndex (1,3,7),true,(96063/500000)⟩⟩, .regular ⟨.polynomial 40,[213, 14, 12, 225, 249, 220, 199],⟨areaIndex (0,4,8),true,(6507/62500)⟩⟩,
   .regular ⟨.polynomial 9,[244, 31, 18, 235, 242, 225, 205],⟨areaIndex (2,4,7),true,(3313/31250)⟩⟩, .regular ⟨.polynomial 32,[20, 215, 39, 225, 10, 218, 201],⟨areaIndex (1,4,8),true,(111827/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 216, 12, 226, 232, 219, 202],⟨areaIndex (2,4,8),true,(21239/200000)⟩⟩, .regular ⟨.polynomial 41,[268, 35, 242, 250, 261, 29, 161],⟨areaIndex (0,1,9),true,(99181/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(99181/1000000)⟩, ⟨areaIndex (2,4,8),true,(21239/200000)⟩, ⟨areaIndex (1,4,8),true,(111827/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(3313/31250)⟩, ⟨areaIndex (0,4,8),true,(6507/62500)⟩, ⟨areaIndex (1,3,7),true,(96063/500000)⟩,
   ⟨areaIndex (0,4,7),true,(93001/1000000)⟩, ⟨areaIndex (5,7,8),true,(51981/500000)⟩, ⟨areaIndex (0,5,8),true,(16789/125000)⟩,
   ⟨areaIndex (1,5,7),true,(102287/1000000)⟩, ⟨areaIndex (0,2,5),true,(98339/1000000)⟩, ⟨areaIndex (2,3,8),true,(1841/12500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 11,[230, 24, 15, 222, 22, 218, 39],⟨areaIndex (5,8,9),true,(78489/500000)⟩⟩, .regular ⟨.polynomial 37,[265, 7, 4],⟨areaIndex (0,2,4),true,(292017/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[260, 6, 230],⟨areaIndex (0,3,4),true,(4533/15625)⟩⟩, .regular ⟨.polynomial 43,[261, 11, 228],⟨areaIndex (0,3,5),true,(40039/125000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 254, 223],⟨areaIndex (0,4,9),true,(279001/1000000)⟩⟩, .regular ⟨.polynomial 15,[244, 14, 40],⟨areaIndex (1,4,5),true,(159139/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 36, 13],⟨areaIndex (1,5,8),true,(157343/500000)⟩⟩, .regular ⟨.polynomial 16,[18, 8, 235],⟨areaIndex (2,3,4),true,(13859/40000)⟩⟩,
   .regular ⟨.polynomial 33,[191, 19, 233],⟨areaIndex (2,5,8),false,(4167/6250)⟩⟩, .regular ⟨.polynomial 17,[12, 241, 44],⟨areaIndex (2,4,5),true,(322007/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[235, 233, 17],⟨areaIndex (3,5,7),true,(144981/500000)⟩⟩, .regular ⟨.polynomial 18,[236, 233, 10],⟨areaIndex (3,5,9),true,(171489/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(171489/500000)⟩, ⟨areaIndex (3,5,7),true,(144981/500000)⟩, ⟨areaIndex (2,4,5),true,(322007/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(4167/6250)⟩, ⟨areaIndex (2,3,4),true,(13859/40000)⟩, ⟨areaIndex (1,5,8),true,(157343/500000)⟩,
   ⟨areaIndex (1,4,5),true,(159139/500000)⟩, ⟨areaIndex (0,4,9),true,(279001/1000000)⟩, ⟨areaIndex (0,3,5),true,(40039/125000)⟩,
   ⟨areaIndex (0,3,4),true,(4533/15625)⟩, ⟨areaIndex (0,2,4),true,(292017/1000000)⟩, ⟨areaIndex (5,8,9),true,(78489/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [35, 216] ⟨areaIndex (1,5,9),true,(40743/250000)⟩, .regular ⟨.polynomial 20,[35],⟨areaIndex (3,4,5),false,(68309/250000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(26141/40000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(677993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[231, 255, 22, 43, 36, 260, 17],⟨areaIndex (2,7,8),true,(25391/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[232, 256, 23, 44, 35, 30, 244],⟨areaIndex (3,7,9),true,(11073/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[233, 257, 24, 45, 35, 52, 236],⟨areaIndex (7,8,9),true,(126303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[51, 49, 270, 46, 275, 13, 240],⟨areaIndex (4,5,7),true,(123099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[231, 245, 28, 278, 20, 33, 7],⟨areaIndex (1,8,9),true,(10723/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[230, 10, 30, 26, 264, 255, 35],⟨areaIndex (2,7,9),true,(9627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[231, 247, 15, 34, 238, 236],⟨areaIndex (0,1,8),false,(695879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[231, 3, 32, 262, 271, 15, 45],⟨areaIndex (2,3,7),true,(108919/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(108919/500000)⟩, ⟨areaIndex (0,1,8),false,(695879/1000000)⟩, ⟨areaIndex (2,7,9),true,(9627/100000)⟩,
   ⟨areaIndex (1,8,9),true,(10723/100000)⟩, ⟨areaIndex (4,5,7),true,(123099/1000000)⟩, ⟨areaIndex (7,8,9),true,(126303/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(11073/62500)⟩, ⟨areaIndex (2,7,8),true,(25391/200000)⟩, ⟨areaIndex (2,3,4),false,(677993/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(26141/40000)⟩, ⟨areaIndex (3,4,5),false,(68309/250000)⟩, ⟨areaIndex (1,5,9),true,(40743/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 252, 25, 35, 269, 29, 263],⟨areaIndex (1,7,8),true,(54263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[208, 14, 257, 1, 9, 11],⟨areaIndex (3,4,7),false,(511263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[209, 15, 258, 2, 209],⟨areaIndex (3,5,7),false,(298081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[18, 34, 10, 259, 296, 295, 48],⟨areaIndex (0,1,7),true,(12563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 248, 251, 256, 24, 284, 281],⟨areaIndex (0,5,8),true,(33587/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 36, 252, 254, 52, 34],⟨areaIndex (1,3,8),true,(70231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 37, 253, 255, 264, 44, 8],⟨areaIndex (2,8,9),true,(96139/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 254],⟨areaIndex (1,3,5),true,(88547/125000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 255],⟨areaIndex (2,3,5),true,(145361/200000)⟩⟩, .regular ⟨.polynomial 24,[5, 284, 8],⟨areaIndex (0,1,8),true,(81789/250000)⟩⟩,
   .regular ⟨.polynomial 25,[298, 285, 17],⟨areaIndex (0,2,8),true,(62591/200000)⟩⟩, .regular ⟨.polynomial 26,[293, 6, 260],⟨areaIndex (0,3,5),true,(80087/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(80087/250000)⟩, ⟨areaIndex (0,2,8),true,(62591/200000)⟩, ⟨areaIndex (0,1,8),true,(81789/250000)⟩,
   ⟨areaIndex (2,3,5),true,(145361/200000)⟩, ⟨areaIndex (1,3,5),true,(88547/125000)⟩, ⟨areaIndex (2,8,9),true,(96139/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(70231/500000)⟩, ⟨areaIndex (0,5,8),true,(33587/250000)⟩, ⟨areaIndex (0,1,7),true,(12563/100000)⟩,
   ⟨areaIndex (3,5,7),false,(298081/500000)⟩, ⟨areaIndex (3,4,7),false,(511263/1000000)⟩, ⟨areaIndex (1,7,8),true,(54263/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[295, 286, 18],⟨areaIndex (0,3,9),true,(11349/31250)⟩⟩, .regular ⟨.polynomial 28,[288, 287, 18],⟨areaIndex (0,8,9),true,(312303/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 40, 266],⟨areaIndex (1,3,4),true,(345289/1000000)⟩⟩, .regular ⟨.polynomial 29,[42, 271, 19],⟨areaIndex (2,4,5),true,(64423/200000)⟩⟩,
   .regular ⟨.polynomial 0,[286, 274, 283, 7, 250],⟨areaIndex (2,5,9),true,(54929/500000)⟩⟩, .regular ⟨.polynomial 2,[289, 29, 9, 275, 224],⟨areaIndex (1,3,9),true,(107801/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 265, 47, 267, 15],⟨areaIndex (1,3,8),true,(35119/250000)⟩⟩, .regular ⟨.polynomial 30,[10, 266, 19, 268, 16],⟨areaIndex (2,3,8),true,(73681/500000)⟩⟩,
   .regular ⟨.polynomial 44,[312, 11, 8, 290, 253],⟨areaIndex (0,2,5),true,(98351/1000000)⟩⟩, .regular ⟨.polynomial 3,[291, 34, 13, 277, 228],⟨areaIndex (1,5,7),true,(20473/200000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 47, 271, 44, 304, 6, 30],⟨areaIndex (0,5,8),true,(8401/62500)⟩⟩, .regular ⟨.polynomial 31,[36, 48, 270, 7, 272, 50, 31],⟨areaIndex (5,7,8),true,(104143/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(104143/1000000)⟩, ⟨areaIndex (0,5,8),true,(8401/62500)⟩, ⟨areaIndex (1,5,7),true,(20473/200000)⟩,
   ⟨areaIndex (0,2,5),true,(98351/1000000)⟩, ⟨areaIndex (2,3,8),true,(73681/500000)⟩, ⟨areaIndex (1,3,8),true,(35119/250000)⟩,
   ⟨areaIndex (1,3,9),true,(107801/1000000)⟩, ⟨areaIndex (2,5,9),true,(54929/500000)⟩, ⟨areaIndex (2,4,5),true,(64423/200000)⟩,
   ⟨areaIndex (1,3,4),true,(345289/1000000)⟩, ⟨areaIndex (0,8,9),true,(312303/1000000)⟩, ⟨areaIndex (0,3,9),true,(11349/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[45, 280, 277, 3, 307, 8, 231],⟨areaIndex (0,4,7),true,(23257/250000)⟩⟩, .regular ⟨.polynomial 8,[10, 281, 278, 295, 288, 16, 34],⟨areaIndex (1,3,7),true,(192267/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[268, 14, 12, 280, 45, 275, 254],⟨areaIndex (0,4,8),true,(104143/1000000)⟩⟩, .regular ⟨.polynomial 9,[299, 31, 18, 290, 297, 280, 260],⟨areaIndex (2,4,7),true,(10603/100000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 270, 39, 280, 10, 273, 256],⟨areaIndex (1,4,8),true,(111853/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 271, 12, 281, 287, 274, 257],⟨areaIndex (2,4,8),true,(531/5000)⟩⟩,
   .regular ⟨.polynomial 41,[323, 35, 297, 305, 316, 29, 216],⟨areaIndex (0,1,9),true,(99261/1000000)⟩⟩, .regular ⟨.polynomial 11,[285, 24, 15, 277, 22, 273, 39],⟨areaIndex (5,8,9),true,(157067/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[320, 7, 4],⟨areaIndex (0,2,4),true,(146029/500000)⟩⟩, .regular ⟨.polynomial 42,[315, 6, 285],⟨areaIndex (0,3,4),true,(290143/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[316, 11, 283],⟨areaIndex (0,3,5),true,(10013/31250)⟩⟩, .regular ⟨.polynomial 46,[10, 309, 278],⟨areaIndex (0,4,9),true,(69757/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(69757/250000)⟩, ⟨areaIndex (0,3,5),true,(10013/31250)⟩, ⟨areaIndex (0,3,4),true,(290143/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(146029/500000)⟩, ⟨areaIndex (5,8,9),true,(157067/1000000)⟩, ⟨areaIndex (0,1,9),true,(99261/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(531/5000)⟩, ⟨areaIndex (1,4,8),true,(111853/1000000)⟩, ⟨areaIndex (2,4,7),true,(10603/100000)⟩,
   ⟨areaIndex (0,4,8),true,(104143/1000000)⟩, ⟨areaIndex (1,3,7),true,(192267/1000000)⟩, ⟨areaIndex (0,4,7),true,(23257/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[299, 14, 40],⟨areaIndex (1,4,5),true,(4976/15625)⟩⟩, .regular ⟨.polynomial 38,[15, 36, 13],⟨areaIndex (1,5,8),true,(157517/500000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 8, 290],⟨areaIndex (2,3,4),true,(173281/500000)⟩⟩, .regular ⟨.polynomial 33,[246, 19, 288],⟨areaIndex (2,5,8),false,(333319/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 296, 44],⟨areaIndex (2,4,5),true,(322129/1000000)⟩⟩, .regular ⟨.polynomial 34,[290, 288, 17],⟨areaIndex (3,5,7),true,(290143/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[291, 288, 10],⟨areaIndex (3,5,9),true,(343067/1000000)⟩⟩, .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [35, 271] ⟨areaIndex (1,5,9),true,(10187/62500)⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(326719/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(677871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[285, 309, 21, 42, 35, 314, 16],⟨areaIndex (2,7,8),true,(25393/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[286, 310, 22, 43, 34, 29, 298],⟨areaIndex (3,7,9),true,(17731/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(17731/100000)⟩, ⟨areaIndex (2,7,8),true,(25393/200000)⟩, ⟨areaIndex (2,3,4),false,(677871/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(326719/500000)⟩, ⟨areaIndex (1,5,9),true,(10187/62500)⟩, ⟨areaIndex (3,5,9),true,(343067/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(290143/1000000)⟩, ⟨areaIndex (2,4,5),true,(322129/1000000)⟩, ⟨areaIndex (2,5,8),false,(333319/500000)⟩,
   ⟨areaIndex (2,3,4),true,(173281/500000)⟩, ⟨areaIndex (1,5,8),true,(157517/500000)⟩, ⟨areaIndex (1,4,5),true,(4976/15625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[287, 311, 23, 44, 34, 51, 290],⟨areaIndex (7,8,9),true,(63179/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[50, 48, 324, 45, 329, 12, 294],⟨areaIndex (4,5,7),true,(123131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[285, 299, 27, 332, 19, 32, 6],⟨areaIndex (1,8,9),true,(107299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[284, 9, 29, 25, 318, 309, 34],⟨areaIndex (2,7,9),true,(96273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[285, 301, 14, 33, 292, 290],⟨areaIndex (0,1,8),false,(695839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[285, 3, 31, 316, 325, 14, 44],⟨areaIndex (2,3,7),true,(108943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 306, 24, 34, 323, 28, 317],⟨areaIndex (1,7,8),true,(108551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[262, 13, 311, 1, 262],⟨areaIndex (3,5,7),false,(298057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 32, 9, 312, 349, 348, 46],⟨areaIndex (0,1,7),true,(62833/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 33, 304, 306, 49, 31],⟨areaIndex (1,3,8),true,(140509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 34, 305, 307, 316, 41, 6],⟨areaIndex (2,8,9),true,(4807/50000)⟩⟩, .regular ⟨.polynomial 22,[4, 306],⟨areaIndex (1,3,5),true,(708401/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(708401/1000000)⟩, ⟨areaIndex (2,8,9),true,(4807/50000)⟩, ⟨areaIndex (1,3,8),true,(140509/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(62833/500000)⟩, ⟨areaIndex (3,5,7),false,(298057/500000)⟩, ⟨areaIndex (1,7,8),true,(108551/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(108943/500000)⟩, ⟨areaIndex (0,1,8),false,(695839/1000000)⟩, ⟨areaIndex (2,7,9),true,(96273/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(107299/1000000)⟩, ⟨areaIndex (4,5,7),true,(123131/1000000)⟩, ⟨areaIndex (7,8,9),true,(63179/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 23,[13, 307],⟨areaIndex (2,3,5),true,(145363/200000)⟩⟩, .regular ⟨.polynomial 24,[4, 336, 6],⟨areaIndex (0,1,8),true,(327217/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[350, 337, 15],⟨areaIndex (0,2,8),true,(62593/200000)⟩⟩, .regular ⟨.polynomial 27,[346, 337, 15],⟨areaIndex (0,3,9),true,(36331/100000)⟩⟩,
   .regular ⟨.polynomial 28,[339, 338, 15],⟨areaIndex (0,8,9),true,(156179/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 36, 317],⟨areaIndex (1,3,4),true,(172681/500000)⟩⟩,
   .regular ⟨.polynomial 29,[38, 322, 16],⟨areaIndex (2,4,5),true,(322161/1000000)⟩⟩, .regular ⟨.polynomial 0,[337, 325, 334, 6, 301],⟨areaIndex (2,5,9),true,(109859/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[340, 25, 8, 326, 275],⟨areaIndex (1,3,9),true,(107813/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 316, 43, 318, 13],⟨areaIndex (1,3,8),true,(140513/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 317, 16, 319, 14],⟨areaIndex (2,3,8),true,(147383/1000000)⟩⟩, .regular ⟨.polynomial 44,[363, 10, 36, 341, 304],⟨areaIndex (0,2,5),true,(98359/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(98359/1000000)⟩, ⟨areaIndex (2,3,8),true,(147383/1000000)⟩, ⟨areaIndex (1,3,8),true,(140513/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(107813/1000000)⟩, ⟨areaIndex (2,5,9),true,(109859/1000000)⟩, ⟨areaIndex (2,4,5),true,(322161/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(172681/500000)⟩, ⟨areaIndex (0,8,9),true,(156179/500000)⟩, ⟨areaIndex (0,3,9),true,(36331/100000)⟩,
   ⟨areaIndex (0,2,8),true,(62593/200000)⟩, ⟨areaIndex (0,1,8),true,(327217/1000000)⟩, ⟨areaIndex (2,3,5),true,(145363/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 3,[342, 30, 12, 328, 279],⟨areaIndex (1,5,7),true,(51193/500000)⟩⟩, .regular ⟨.polynomial 39,[38, 43, 322, 40, 355, 6, 27],⟨areaIndex (0,5,8),true,(26893/200000)⟩⟩,
   .regular ⟨.polynomial 31,[32, 44, 321, 7, 323, 46, 28],⟨areaIndex (5,7,8),true,(104201/1000000)⟩⟩, .regular ⟨.polynomial 45,[41, 331, 328, 3, 358, 8, 282],⟨areaIndex (0,4,7),true,(93039/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 332, 329, 346, 339, 15, 31],⟨areaIndex (1,3,7),true,(38461/200000)⟩⟩, .regular ⟨.polynomial 40,[319, 42, 12, 331, 41, 326, 305],⟨areaIndex (0,4,8),true,(651/6250)⟩⟩,
   .regular ⟨.polynomial 9,[350, 28, 17, 341, 348, 331, 311],⟨areaIndex (2,4,7),true,(53017/500000)⟩⟩, .regular ⟨.polynomial 32,[19, 321, 35, 331, 10, 324, 307],⟨areaIndex (1,4,8),true,(5593/50000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 322, 12, 332, 338, 325, 308],⟨areaIndex (2,4,8),true,(106201/1000000)⟩⟩, .regular ⟨.polynomial 41,[374, 32, 348, 356, 367, 26, 267],⟨areaIndex (0,1,9),true,(19857/200000)⟩⟩,
   .regular ⟨.polynomial 11,[336, 23, 15, 328, 21, 324, 36],⟨areaIndex (5,8,9),true,(157103/1000000)⟩⟩, .regular ⟨.polynomial 37,[371, 7, 4],⟨areaIndex (0,2,4),true,(292073/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(292073/1000000)⟩, ⟨areaIndex (5,8,9),true,(157103/1000000)⟩, ⟨areaIndex (0,1,9),true,(19857/200000)⟩,
   ⟨areaIndex (2,4,8),true,(106201/1000000)⟩, ⟨areaIndex (1,4,8),true,(5593/50000)⟩, ⟨areaIndex (2,4,7),true,(53017/500000)⟩,
   ⟨areaIndex (0,4,8),true,(651/6250)⟩, ⟨areaIndex (1,3,7),true,(38461/200000)⟩, ⟨areaIndex (0,4,7),true,(93039/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(104201/1000000)⟩, ⟨areaIndex (0,5,8),true,(26893/200000)⟩, ⟨areaIndex (1,5,7),true,(51193/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[366, 6, 336],⟨areaIndex (0,3,4),true,(3627/12500)⟩⟩, .regular ⟨.polynomial 43,[367, 11, 334],⟨areaIndex (0,3,5),true,(64093/200000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 360, 329],⟨areaIndex (0,4,9),true,(279039/1000000)⟩⟩, .regular ⟨.polynomial 15,[350, 14, 37],⟨areaIndex (1,4,5),true,(318517/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 33, 13],⟨areaIndex (1,5,8),true,(157569/500000)⟩⟩, .regular ⟨.polynomial 16,[18, 8, 341],⟨areaIndex (2,3,4),true,(43323/125000)⟩⟩,
   .regular ⟨.polynomial 33,[297, 19, 339],⟨areaIndex (2,5,8),false,(666617/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 347, 41],⟨areaIndex (2,4,5),true,(64433/200000)⟩⟩,
   .regular ⟨.polynomial 34,[341, 339, 17],⟨areaIndex (3,5,7),true,(290201/1000000)⟩⟩, .regular ⟨.polynomial 18,[342, 339, 10],⟨areaIndex (3,5,9),true,(343103/1000000)⟩⟩,
   .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [34, 322] ⟨areaIndex (1,5,9),true,(81499/500000)⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(81677/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(81677/125000)⟩, ⟨areaIndex (1,5,9),true,(81499/500000)⟩, ⟨areaIndex (3,5,9),true,(343103/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(290201/1000000)⟩, ⟨areaIndex (2,4,5),true,(64433/200000)⟩, ⟨areaIndex (2,5,8),false,(666617/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(43323/125000)⟩, ⟨areaIndex (1,5,8),true,(157569/500000)⟩, ⟨areaIndex (1,4,5),true,(318517/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(279039/1000000)⟩, ⟨areaIndex (0,3,5),true,(64093/200000)⟩, ⟨areaIndex (0,3,4),true,(3627/12500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(135567/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[336, 360, 21, 40, 34, 365, 16],⟨areaIndex (2,7,8),true,(126967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[337, 361, 22, 41, 34, 29, 349],⟨areaIndex (3,7,9),true,(44337/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[338, 362, 23, 42, 34, 48, 341],⟨areaIndex (7,8,9),true,(15797/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[47, 45, 375, 43, 380, 12, 345],⟨areaIndex (4,5,7),true,(6157/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[336, 350, 27, 383, 19, 32, 6],⟨areaIndex (1,8,9),true,(2683/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[335, 9, 29, 25, 369, 360, 34],⟨areaIndex (2,7,9),true,(48137/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[336, 352, 14, 33, 343, 341],⟨areaIndex (0,1,8),false,(173957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[336, 3, 31, 367, 376, 14, 43],⟨areaIndex (2,3,7),true,(217899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 357, 24, 34, 374, 28, 368],⟨areaIndex (1,7,8),true,(54279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[313, 13, 362, 1, 313],⟨areaIndex (3,5,7),false,(596101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 32, 9, 363, 400, 399, 45],⟨areaIndex (0,1,7),true,(5027/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5027/40000)⟩, ⟨areaIndex (3,5,7),false,(596101/1000000)⟩, ⟨areaIndex (1,7,8),true,(54279/500000)⟩,
   ⟨areaIndex (2,3,7),true,(217899/1000000)⟩, ⟨areaIndex (0,1,8),false,(173957/250000)⟩, ⟨areaIndex (2,7,9),true,(48137/500000)⟩,
   ⟨areaIndex (1,8,9),true,(2683/25000)⟩, ⟨areaIndex (4,5,7),true,(6157/50000)⟩, ⟨areaIndex (7,8,9),true,(15797/125000)⟩,
   ⟨areaIndex (3,7,9),true,(44337/250000)⟩, ⟨areaIndex (2,7,8),true,(126967/1000000)⟩, ⟨areaIndex (2,3,4),false,(135567/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 33, 355, 357, 48, 31],⟨areaIndex (1,3,8),true,(70261/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 34, 356, 358, 48, 4],⟨areaIndex (2,3,8),true,(36847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 35, 357, 359, 368, 42, 7],⟨areaIndex (2,8,9),true,(96141/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 358],⟨areaIndex (1,3,5),true,(88551/125000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 359],⟨areaIndex (2,3,5),true,(726817/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 388, 7],⟨areaIndex (0,1,8),true,(327233/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[402, 389, 16],⟨areaIndex (0,2,8),true,(312967/1000000)⟩⟩, .regular ⟨.polynomial 27,[398, 389, 16],⟨areaIndex (0,3,9),true,(90837/250000)⟩⟩,
   .regular ⟨.polynomial 28,[391, 390, 16],⟨areaIndex (0,8,9),true,(39047/125000)⟩⟩, .regular ⟨.polynomial 35,[8, 37, 369],⟨areaIndex (1,3,4),true,(172691/500000)⟩⟩,
   .regular ⟨.polynomial 47,[325, 8, 367],⟨areaIndex (2,5,8),false,(166653/250000)⟩⟩, .regular ⟨.polynomial 29,[40, 375, 18],⟨areaIndex (2,4,5),true,(161087/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(161087/500000)⟩, ⟨areaIndex (2,5,8),false,(166653/250000)⟩, ⟨areaIndex (1,3,4),true,(172691/500000)⟩,
   ⟨areaIndex (0,8,9),true,(39047/125000)⟩, ⟨areaIndex (0,3,9),true,(90837/250000)⟩, ⟨areaIndex (0,2,8),true,(312967/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(327233/1000000)⟩, ⟨areaIndex (2,3,5),true,(726817/1000000)⟩, ⟨areaIndex (1,3,5),true,(88551/125000)⟩,
   ⟨areaIndex (2,8,9),true,(96141/1000000)⟩, ⟨areaIndex (2,3,8),true,(36847/250000)⟩, ⟨areaIndex (1,3,8),true,(70261/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 0,[390, 378, 387, 7, 354],⟨areaIndex (2,5,9),true,(5493/50000)⟩⟩, .regular ⟨.polynomial 2,[393, 27, 9, 379, 328],⟨areaIndex (1,3,9),true,(107817/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 369, 45, 371, 15],⟨areaIndex (1,3,8),true,(140523/1000000)⟩⟩, .regular ⟨.polynomial 44,[415, 10, 37, 393, 356],⟨areaIndex (0,2,5),true,(24591/250000)⟩⟩,
   .regular ⟨.polynomial 3,[394, 31, 12, 380, 331],⟨areaIndex (1,5,7),true,(102393/1000000)⟩⟩, .regular ⟨.polynomial 39,[39, 44, 374, 41, 407, 5, 28],⟨areaIndex (0,5,8),true,(26897/200000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 45, 373, 6, 375, 47, 29],⟨areaIndex (5,7,8),true,(52109/500000)⟩⟩, .regular ⟨.polynomial 45,[42, 383, 380, 3, 410, 7, 334],⟨areaIndex (0,4,7),true,(93043/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 384, 381, 398, 391, 15, 32],⟨areaIndex (1,3,7),true,(96157/500000)⟩⟩, .regular ⟨.polynomial 40,[371, 43, 12, 383, 42, 378, 357],⟨areaIndex (0,4,8),true,(104169/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[402, 29, 17, 393, 400, 383, 363],⟨areaIndex (2,4,7),true,(21207/200000)⟩⟩, .regular ⟨.polynomial 10,[18, 373, 10, 383, 389, 376, 359],⟨areaIndex (2,4,8),true,(53101/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(53101/500000)⟩, ⟨areaIndex (2,4,7),true,(21207/200000)⟩, ⟨areaIndex (0,4,8),true,(104169/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(96157/500000)⟩, ⟨areaIndex (0,4,7),true,(93043/1000000)⟩, ⟨areaIndex (5,7,8),true,(52109/500000)⟩,
   ⟨areaIndex (0,5,8),true,(26897/200000)⟩, ⟨areaIndex (1,5,7),true,(102393/1000000)⟩, ⟨areaIndex (0,2,5),true,(24591/250000)⟩,
   ⟨areaIndex (1,3,8),true,(140523/1000000)⟩, ⟨areaIndex (1,3,9),true,(107817/1000000)⟩, ⟨areaIndex (2,5,9),true,(5493/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 41,[425, 32, 399, 407, 418, 26, 318],⟨areaIndex (0,1,9),true,(99293/1000000)⟩⟩, .regular ⟨.polynomial 11,[387, 22, 13, 379, 20, 375, 36],⟨areaIndex (5,8,9),true,(157113/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[422, 6, 3],⟨areaIndex (0,2,4),true,(146039/500000)⟩⟩, .regular ⟨.polynomial 42,[417, 5, 387],⟨areaIndex (0,3,4),true,(290169/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[418, 10, 385],⟨areaIndex (0,3,5),true,(64097/200000)⟩⟩, .regular ⟨.polynomial 15,[400, 12, 36],⟨areaIndex (1,4,5),true,(318533/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 32, 11],⟨areaIndex (1,5,8),true,(315169/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 395, 38],⟨areaIndex (2,4,5),true,(12887/40000)⟩⟩,
   .regular ⟨.polynomial 34,[389, 387, 13],⟨areaIndex (3,5,7),true,(145109/500000)⟩⟩, .regular ⟨.polynomial 18,[390, 387, 7],⟨areaIndex (3,5,9),true,(343113/1000000)⟩⟩,
   .support 19 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (105741/100000)⟩ [30, 370] ⟨areaIndex (1,5,9),true,(162999/1000000)⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,4),false,(27113/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(27113/40000)⟩, ⟨areaIndex (1,5,9),true,(162999/1000000)⟩, ⟨areaIndex (3,5,9),true,(343113/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(145109/500000)⟩, ⟨areaIndex (2,4,5),true,(12887/40000)⟩, ⟨areaIndex (1,5,8),true,(315169/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(318533/1000000)⟩, ⟨areaIndex (0,3,5),true,(64097/200000)⟩, ⟨areaIndex (0,3,4),true,(290169/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(146039/500000)⟩, ⟨areaIndex (5,8,9),true,(157113/1000000)⟩, ⟨areaIndex (0,1,9),true,(99293/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[383, 407, 16, 36, 29, 412, 12],⟨areaIndex (2,7,8),true,(15871/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[384, 408, 17, 37, 29, 23, 396],⟨areaIndex (3,7,9),true,(177359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[385, 409, 18, 38, 29, 44, 388],⟨areaIndex (7,8,9),true,(126381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[43, 41, 422, 39, 427, 9, 392],⟨areaIndex (4,5,7),true,(123143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[383, 397, 22, 430, 15, 26, 5],⟨areaIndex (1,8,9),true,(53663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[382, 398, 10, 26, 389, 387],⟨areaIndex (0,1,8),false,(27833/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 402, 18, 40, 419, 21, 413],⟨areaIndex (1,7,8),true,(1357/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[32, 24, 6, 407, 444, 443, 37],⟨areaIndex (0,1,7),true,(62839/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 399],⟨areaIndex (1,3,5),true,(70841/100000)⟩⟩, .regular ⟨.polynomial 23,[8, 400],⟨areaIndex (2,3,5),true,(363409/500000)⟩⟩,
   .regular ⟨.polynomial 27,[437, 428, 8],⟨areaIndex (0,3,9),true,(363359/1000000)⟩⟩, .regular ⟨.polynomial 28,[430, 429, 8],⟨areaIndex (0,8,9),true,(312381/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(312381/1000000)⟩, ⟨areaIndex (0,3,9),true,(363359/1000000)⟩, ⟨areaIndex (2,3,5),true,(363409/500000)⟩,
   ⟨areaIndex (1,3,5),true,(70841/100000)⟩, ⟨areaIndex (0,1,7),true,(62839/500000)⟩, ⟨areaIndex (1,7,8),true,(1357/12500)⟩,
   ⟨areaIndex (0,1,8),false,(27833/40000)⟩, ⟨areaIndex (1,8,9),true,(53663/500000)⟩, ⟨areaIndex (4,5,7),true,(123143/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(126381/1000000)⟩, ⟨areaIndex (3,7,9),true,(177359/1000000)⟩, ⟨areaIndex (2,7,8),true,(15871/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 29,[25, 412, 8],⟨areaIndex (2,4,5),true,(161089/500000)⟩⟩, .regular ⟨.polynomial 2,[429, 15, 4, 415, 364],⟨areaIndex (1,3,9),true,(53909/500000)⟩⟩,
   .regular ⟨.polynomial 44,[450, 4, 21, 428, 391],⟨areaIndex (0,2,5),true,(49183/500000)⟩⟩, .regular ⟨.polynomial 3,[429, 18, 6, 415, 366],⟨areaIndex (1,5,7),true,(20479/200000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 28, 409, 25, 442, 3, 16],⟨areaIndex (0,5,8),true,(134491/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 29, 408, 4, 410, 30, 17],⟨areaIndex (5,7,8),true,(104223/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 418, 415, 3, 445, 5, 369],⟨areaIndex (0,4,7),true,(18609/200000)⟩⟩, .regular ⟨.polynomial 37,[451, 0, 32],⟨areaIndex (0,2,4),true,(3651/12500)⟩⟩,
   .regular ⟨.polynomial 43,[446, 3, 413],⟨areaIndex (0,3,5),true,(320491/1000000)⟩⟩, .regular ⟨.polynomial 15,[428, 5, 17],⟨areaIndex (1,4,5),true,(159269/500000)⟩⟩,
   .regular ⟨.polynomial 34,[415, 413, 4],⟨areaIndex (3,5,7),true,(290223/1000000)⟩⟩, .regular ⟨.polynomial 21,[10],⟨areaIndex (2,3,4),false,(338911/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(338911/500000)⟩, ⟨areaIndex (3,5,7),true,(290223/1000000)⟩, ⟨areaIndex (1,4,5),true,(159269/500000)⟩,
   ⟨areaIndex (0,3,5),true,(320491/1000000)⟩, ⟨areaIndex (0,2,4),true,(3651/12500)⟩, ⟨areaIndex (0,4,7),true,(18609/200000)⟩,
   ⟨areaIndex (5,7,8),true,(104223/1000000)⟩, ⟨areaIndex (0,5,8),true,(134491/1000000)⟩, ⟨areaIndex (1,5,7),true,(20479/200000)⟩,
   ⟨areaIndex (0,2,5),true,(49183/500000)⟩, ⟨areaIndex (1,3,9),true,(53909/500000)⟩, ⟨areaIndex (2,4,5),true,(161089/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[407, 431, 5, 16, 13, 10, 419],⟨areaIndex (3,7,9),true,(88681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[408, 432, 6, 17, 13, 20, 411],⟨areaIndex (7,8,9),true,(126383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[20, 19, 445, 18, 450, 4, 415],⟨areaIndex (4,5,7),true,(15393/125000)⟩⟩, .regular ⟨.polynomial 27,[454, 445, 2],⟨areaIndex (0,3,9),true,(181681/500000)⟩⟩,
   .regular ⟨.polynomial 28,[447, 446, 2],⟨areaIndex (0,8,9),true,(312383/1000000)⟩⟩, .regular ⟨.polynomial 29,[42, 429, 2],⟨areaIndex (2,4,5),true,(322179/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 42, 423, 10, 456, 0, 6],⟨areaIndex (0,5,8),true,(134493/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 43, 422, 1, 424, 44, 7],⟨areaIndex (5,7,8),true,(4169/40000)⟩⟩,
   .regular ⟨.polynomial 43,[458, 1, 425],⟨areaIndex (0,3,5),true,(320493/1000000)⟩⟩, .regular ⟨.polynomial 34,[426, 424, 1],⟨areaIndex (3,5,7),true,(11609/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(11609/40000)⟩, ⟨areaIndex (0,3,5),true,(320493/1000000)⟩, ⟨areaIndex (5,7,8),true,(4169/40000)⟩,
   ⟨areaIndex (0,5,8),true,(134493/1000000)⟩, ⟨areaIndex (2,4,5),true,(322179/1000000)⟩, ⟨areaIndex (0,8,9),true,(312383/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(181681/500000)⟩, ⟨areaIndex (4,5,7),true,(15393/125000)⟩, ⟨areaIndex (7,8,9),true,(126383/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(88681/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(320493/1000000)⟩, ⟨areaIndex (0,3,9),true,(181681/500000)⟩, ⟨areaIndex (0,8,9),true,(312383/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(11609/40000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmStage1
