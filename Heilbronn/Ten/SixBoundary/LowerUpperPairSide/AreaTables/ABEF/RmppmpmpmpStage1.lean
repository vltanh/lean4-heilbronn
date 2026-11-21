module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(41363/62500)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((91611/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(557817/1000000)), ((212863/1000000),(16941/25000)), ((14699/50000),(907/1000)), ((104653/250000),(879669/1000000)), ((71/100),(1)), ((119863/1000000),(135467/250000))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(51848431/62500000)⟩,
   ⟨areaIndex (2,4,5),false,(78915890709/100000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,8),false,(728766691877/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(20293497627/31250000000)⟩, ⟨areaIndex (0,1,3),false,(100804527193/125000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (51848431/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (78915890709/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (728766691877/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (20293497627/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (100804527193/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation3 : Relation := .six 0 3 1 4 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 4 2 3 5 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 5 1 3 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 4 7 1 2 3 5

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 4 8 1 3 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 8 9 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,4,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (0,8,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,8) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,4,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 7 2 3 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 5 1 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 4 7 2 3 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 8 0 3 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 3 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 5 0 4 8 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,3,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[61, 21, 55, 32, 10],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 1,[47, 21, 40, 32, 5],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 24, 41, 31, 6],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 59, 0, 61, 40, 60, 17],⟨areaIndex (4,5,7),true,(96777/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 41, 26, 49, 33, 44, 10],⟨areaIndex (2,3,7),true,(89027/500000)⟩⟩, .regular ⟨.polynomial 5,[45, 34, 30, 49, 42, 37, 8],⟨areaIndex (1,3,7),true,(153383/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 2, 38, 43, 50, 31, 13],⟨areaIndex (2,4,7),true,(25119/250000)⟩⟩, .regular ⟨.polynomial 7,[46, 23, 43, 31, 5, 24, 7],⟨areaIndex (1,4,8),true,(60929/500000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 24, 36, 32, 39, 25, 8],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 9,[35, 36, 39, 27, 41, 25, 14],⟨areaIndex (5,8,9),true,(28503/250000)⟩⟩,
   .regular ⟨.polynomial 10,[70, 66, 5],⟨areaIndex (0,2,3),true,(182027/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 8, 7],⟨areaIndex (1,4,5),true,(70877/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(70877/250000)⟩, ⟨areaIndex (0,2,3),true,(182027/500000)⟩, ⟨areaIndex (5,8,9),true,(28503/250000)⟩,
   ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(60929/500000)⟩, ⟨areaIndex (2,4,7),true,(25119/250000)⟩,
   ⟨areaIndex (1,3,7),true,(153383/1000000)⟩, ⟨areaIndex (2,3,7),true,(89027/500000)⟩, ⟨areaIndex (4,5,7),true,(96777/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(93731/1000000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 46, 27],⟨areaIndex (1,5,9),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 4, 37],⟨areaIndex (2,3,4),true,(317587/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 43, 10],⟨areaIndex (2,4,5),true,(290253/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 33, 5],⟨areaIndex (3,5,9),true,(75003/250000)⟩⟩,
   .regular ⟨.polynomial 16,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(682413/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(709747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[32, 56, 72, 81, 78, 61, 10],⟨areaIndex (2,7,8),true,(61879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[33, 57, 73, 82, 67, 53, 36],⟨areaIndex (7,8,9),true,(119637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[32, 56, 70, 83, 75, 9, 38],⟨areaIndex (4,5,7),true,(117311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[32, 43, 73, 77, 36, 34],⟨areaIndex (0,1,8),false,(690869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[33, 44, 74, 78, 12, 55],⟨areaIndex (2,3,8),true,(111799/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(111799/1000000)⟩, ⟨areaIndex (0,1,8),false,(690869/1000000)⟩, ⟨areaIndex (4,5,7),true,(117311/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(119637/1000000)⟩, ⟨areaIndex (2,7,8),true,(61879/500000)⟩, ⟨areaIndex (2,3,4),false,(709747/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(682413/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(75003/250000)⟩,
   ⟨areaIndex (2,4,5),true,(290253/1000000)⟩, ⟨areaIndex (2,3,4),true,(317587/1000000)⟩, ⟨areaIndex (1,5,9),true,(279731/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[31, 46, 21, 18, 65, 55, 52],⟨areaIndex (2,7,9),true,(30453/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[31, 3, 22, 62, 71, 11, 57],⟨areaIndex (2,3,7),true,(206183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 50, 17, 2, 69, 20, 63],⟨areaIndex (1,7,8),true,(323/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[10, 49, 56, 1, 71, 66],⟨areaIndex (1,5,7),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[11, 50, 57, 2, 11],⟨areaIndex (3,5,7),false,(607817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 7, 58, 22, 94, 93, 92],⟨areaIndex (0,1,7),true,(29587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 8, 59, 23, 61, 53, 14],⟨areaIndex (3,7,9),true,(148827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[33, 46, 6, 60, 22, 48, 47],⟨areaIndex (4,7,8),true,(3849/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[33, 48, 50, 56, 89, 86, 82],⟨areaIndex (0,5,8),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[34, 49, 51, 57, 55, 11, 48],⟨areaIndex (5,7,8),true,(60591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 53, 55, 73, 28],⟨areaIndex (1,3,8),true,(25931/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 54, 56, 33, 22, 69],⟨areaIndex (1,8,9),true,(30429/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(30429/250000)⟩, ⟨areaIndex (1,3,8),true,(25931/200000)⟩, ⟨areaIndex (5,7,8),true,(60591/500000)⟩,
   ⟨areaIndex (0,5,8),true,(2857/20000)⟩, ⟨areaIndex (4,7,8),true,(3849/40000)⟩, ⟨areaIndex (3,7,9),true,(148827/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29587/250000)⟩, ⟨areaIndex (3,5,7),false,(607817/1000000)⟩, ⟨areaIndex (1,5,7),true,(99767/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(323/3125)⟩, ⟨areaIndex (2,3,7),true,(206183/1000000)⟩, ⟨areaIndex (2,7,9),true,(30453/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 2, 55, 57, 68, 10],⟨areaIndex (2,3,8),true,(137733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 56, 58, 68, 65, 12],⟨areaIndex (2,8,9),true,(125867/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 57],⟨areaIndex (1,3,5),true,(70321/100000)⟩⟩, .regular ⟨.polynomial 19,[19, 58],⟨areaIndex (2,3,5),true,(90451/125000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 7, 61],⟨areaIndex (0,3,5),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 21,[97, 89, 10],⟨areaIndex (0,3,9),true,(334827/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[91, 90, 21],⟨areaIndex (0,8,9),true,(305637/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 35, 67],⟨areaIndex (1,3,4),true,(344513/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 78, 59],⟨areaIndex (1,5,9),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 36, 69],⟨areaIndex (2,3,4),true,(88127/250000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 75, 24],⟨areaIndex (2,4,5),true,(310787/1000000)⟩⟩, .regular ⟨.polynomial 27,[76, 27, 13],⟨areaIndex (2,5,8),true,(16897/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(16897/50000)⟩, ⟨areaIndex (2,4,5),true,(310787/1000000)⟩, ⟨areaIndex (2,3,4),true,(88127/250000)⟩,
   ⟨areaIndex (1,5,9),true,(285767/1000000)⟩, ⟨areaIndex (1,3,4),true,(344513/1000000)⟩, ⟨areaIndex (0,8,9),true,(305637/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(334827/1000000)⟩, ⟨areaIndex (0,3,5),true,(6577/20000)⟩, ⟨areaIndex (2,3,5),true,(90451/125000)⟩,
   ⟨areaIndex (1,3,5),true,(70321/100000)⟩, ⟨areaIndex (2,8,9),true,(125867/1000000)⟩, ⟨areaIndex (2,3,8),true,(137733/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[77, 23, 63],⟨areaIndex (2,5,9),true,(76953/250000)⟩⟩, .regular ⟨.polynomial 29,[73, 68, 17],⟨areaIndex (3,4,7),true,(11289/40000)⟩⟩,
   .regular ⟨.polynomial 30,[71, 69, 16],⟨areaIndex (3,5,7),true,(153591/500000)⟩⟩, .regular ⟨.polynomial 1,[97, 35, 12, 82, 34],⟨areaIndex (1,3,9),true,(51433/500000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 71, 26, 73, 23],⟨areaIndex (2,3,8),true,(17783/125000)⟩⟩, .regular ⟨.polynomial 2,[97, 2, 14, 82, 36],⟨areaIndex (1,5,7),true,(103601/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 0, 80, 97, 14, 91, 36],⟨areaIndex (1,3,7),true,(41201/250000)⟩⟩, .regular ⟨.polynomial 33,[39, 98, 6, 0, 86, 1, 38],⟨areaIndex (1,7,9),true,(48657/500000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 85, 6, 100, 93, 16, 38],⟨areaIndex (1,3,7),true,(92013/500000)⟩⟩, .regular ⟨.polynomial 34,[102, 6, 94, 17, 100, 83, 64],⟨areaIndex (2,4,7),true,(105549/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[42, 0, 9, 8, 89, 36, 41],⟨areaIndex (4,7,9),true,(142721/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 75, 109, 83, 17, 76, 59],⟨areaIndex (0,4,8),true,(107687/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(107687/1000000)⟩, ⟨areaIndex (4,7,9),true,(142721/1000000)⟩, ⟨areaIndex (2,4,7),true,(105549/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(92013/500000)⟩, ⟨areaIndex (1,7,9),true,(48657/500000)⟩, ⟨areaIndex (1,3,7),true,(41201/250000)⟩,
   ⟨areaIndex (1,5,7),true,(103601/1000000)⟩, ⟨areaIndex (2,3,8),true,(17783/125000)⟩, ⟨areaIndex (1,3,9),true,(51433/500000)⟩,
   ⟨areaIndex (3,5,7),true,(153591/500000)⟩, ⟨areaIndex (3,4,7),true,(11289/40000)⟩, ⟨areaIndex (2,5,9),true,(76953/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[21, 76, 15, 84, 8, 77, 60],⟨areaIndex (1,4,8),true,(124727/1000000)⟩⟩, .regular ⟨.polynomial 8,[21, 77, 12, 85, 92, 78, 61],⟨areaIndex (2,4,8),true,(2007/15625)⟩⟩,
   .regular ⟨.polynomial 9,[88, 24, 15, 80, 22, 78, 43],⟨areaIndex (5,8,9),true,(4751/31250)⟩⟩, .regular ⟨.polynomial 37,[33, 119, 6],⟨areaIndex (0,1,3),true,(197687/500000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 4, 88],⟨areaIndex (0,3,4),true,(293687/1000000)⟩⟩, .regular ⟨.polynomial 39,[118, 113, 6],⟨areaIndex (0,4,9),true,(328721/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[103, 12, 44],⟨areaIndex (1,4,5),true,(39239/125000)⟩⟩, .regular ⟨.polynomial 12,[13, 11, 82],⟨areaIndex (1,5,9),true,(58783/200000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 6, 92],⟨areaIndex (2,3,4),true,(5683/15625)⟩⟩, .regular ⟨.polynomial 14,[11, 98, 47],⟨areaIndex (2,4,5),true,(15793/50000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 88, 7],⟨areaIndex (3,5,9),true,(21127/62500)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(9942/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(9942/15625)⟩, ⟨areaIndex (3,5,9),true,(21127/62500)⟩, ⟨areaIndex (2,4,5),true,(15793/50000)⟩,
   ⟨areaIndex (2,3,4),true,(5683/15625)⟩, ⟨areaIndex (1,5,9),true,(58783/200000)⟩, ⟨areaIndex (1,4,5),true,(39239/125000)⟩,
   ⟨areaIndex (0,4,9),true,(328721/1000000)⟩, ⟨areaIndex (0,3,4),true,(293687/1000000)⟩, ⟨areaIndex (0,1,3),true,(197687/500000)⟩,
   ⟨areaIndex (5,8,9),true,(4751/31250)⟩, ⟨areaIndex (2,4,8),true,(2007/15625)⟩, ⟨areaIndex (1,4,8),true,(124727/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(34207/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[86, 110, 126, 43, 31, 21, 96],⟨areaIndex (3,7,9),true,(21023/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[87, 111, 127, 44, 31, 38, 90],⟨areaIndex (7,8,9),true,(31891/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[52, 48, 124, 45, 129, 8, 92],⟨areaIndex (4,5,7),true,(122737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[83, 25, 22, 19, 117, 107, 27],⟨areaIndex (2,7,9),true,(132923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[83, 1, 23, 114, 123, 8, 37],⟨areaIndex (2,3,7),true,(220523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[84, 2, 24, 115, 120, 16, 30],⟨areaIndex (2,7,8),true,(13191/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 103, 17, 26, 122, 22, 116],⟨areaIndex (1,7,8),true,(11009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[63, 29, 109, 2, 145, 16, 143],⟨areaIndex (0,1,7),true,(31001/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[64, 30, 110, 3, 64],⟨areaIndex (3,5,7),false,(593477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[84, 97, 5, 111, 20, 99, 98],⟨areaIndex (4,7,8),true,(96973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[84, 99, 101, 107, 42, 137, 133],⟨areaIndex (0,5,8),true,(14953/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(14953/100000)⟩, ⟨areaIndex (4,7,8),true,(96973/1000000)⟩, ⟨areaIndex (3,5,7),false,(593477/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31001/250000)⟩, ⟨areaIndex (1,7,8),true,(11009/100000)⟩, ⟨areaIndex (2,7,8),true,(13191/100000)⟩,
   ⟨areaIndex (2,3,7),true,(220523/1000000)⟩, ⟨areaIndex (2,7,9),true,(132923/1000000)⟩, ⟨areaIndex (4,5,7),true,(122737/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(31891/250000)⟩, ⟨areaIndex (3,7,9),true,(21023/125000)⟩, ⟨areaIndex (2,3,4),false,(34207/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[85, 100, 102, 108, 45, 17, 16],⟨areaIndex (1,5,8),true,(175721/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[86, 101, 103, 109, 45, 15, 36],⟨areaIndex (2,5,8),true,(364609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[87, 102, 104, 110, 35, 10, 101],⟨areaIndex (5,7,8),true,(62843/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 106, 108, 48, 30],⟨areaIndex (1,3,8),true,(139033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 107, 109, 36, 20, 32],⟨areaIndex (1,8,9),true,(129297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 108, 110, 120, 40, 12],⟨areaIndex (2,8,9),true,(132917/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 109],⟨areaIndex (1,3,5),true,(35497/50000)⟩⟩, .regular ⟨.polynomial 19,[12, 110],⟨areaIndex (2,3,5),true,(9147/12500)⟩⟩,
   .regular ⟨.polynomial 20,[147, 8, 113],⟨areaIndex (0,3,5),true,(33553/100000)⟩⟩, .regular ⟨.polynomial 21,[149, 141, 19],⟨areaIndex (0,3,9),true,(44273/125000)⟩⟩,
   .regular ⟨.polynomial 22,[143, 142, 19],⟨areaIndex (0,8,9),true,(78391/250000)⟩⟩, .regular ⟨.polynomial 23,[7, 34, 119],⟨areaIndex (1,3,4),true,(8919/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(8919/25000)⟩, ⟨areaIndex (0,8,9),true,(78391/250000)⟩, ⟨areaIndex (0,3,9),true,(44273/125000)⟩,
   ⟨areaIndex (0,3,5),true,(33553/100000)⟩, ⟨areaIndex (2,3,5),true,(9147/12500)⟩, ⟨areaIndex (1,3,5),true,(35497/50000)⟩,
   ⟨areaIndex (2,8,9),true,(132917/1000000)⟩, ⟨areaIndex (1,8,9),true,(129297/1000000)⟩, ⟨areaIndex (1,3,8),true,(139033/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(62843/500000)⟩, ⟨areaIndex (2,5,8),true,(364609/1000000)⟩, ⟨areaIndex (1,5,8),true,(175721/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[38, 125, 20],⟨areaIndex (2,4,5),true,(160643/500000)⟩⟩, .regular ⟨.polynomial 28,[126, 20, 112],⟨areaIndex (2,5,9),true,(318923/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[122, 117, 15],⟨areaIndex (3,4,7),true,(282973/1000000)⟩⟩, .regular ⟨.polynomial 30,[120, 118, 12],⟨areaIndex (3,5,7),true,(155843/500000)⟩⟩,
   .regular ⟨.polynomial 1,[146, 29, 9, 131, 83],⟨areaIndex (1,3,9),true,(53727/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 120, 44, 122, 19],⟨areaIndex (1,3,8),true,(140087/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 121, 24, 123, 20],⟨areaIndex (2,3,8),true,(74613/500000)⟩⟩, .regular ⟨.polynomial 41,[166, 11, 10, 147, 110],⟨areaIndex (0,2,5),true,(100243/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[148, 4, 13, 133, 87],⟨areaIndex (1,5,7),true,(104753/1000000)⟩⟩, .regular ⟨.polynomial 33,[34, 148, 7, 48, 136, 0, 88],⟨areaIndex (1,7,9),true,(110109/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[41, 135, 7, 2, 162, 9, 89],⟨areaIndex (0,4,7),true,(94331/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 136, 8, 151, 144, 15, 35],⟨areaIndex (1,3,7),true,(200457/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(200457/1000000)⟩, ⟨areaIndex (0,4,7),true,(94331/1000000)⟩, ⟨areaIndex (1,7,9),true,(110109/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(104753/1000000)⟩, ⟨areaIndex (0,2,5),true,(100243/1000000)⟩, ⟨areaIndex (2,3,8),true,(74613/500000)⟩,
   ⟨areaIndex (1,3,8),true,(140087/1000000)⟩, ⟨areaIndex (1,3,9),true,(53727/500000)⟩, ⟨areaIndex (3,5,7),true,(155843/500000)⟩,
   ⟨areaIndex (3,4,7),true,(282973/1000000)⟩, ⟨areaIndex (2,5,9),true,(318923/1000000)⟩, ⟨areaIndex (2,4,5),true,(160643/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[124, 15, 13, 134, 42, 129, 108],⟨areaIndex (0,4,8),true,(111701/1000000)⟩⟩, .regular ⟨.polynomial 6,[155, 33, 17, 146, 153, 10, 116],⟨areaIndex (2,4,7),true,(53417/500000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 0, 12, 11, 141, 34, 93],⟨areaIndex (4,7,9),true,(151901/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 127, 43, 135, 10, 128, 111],⟨areaIndex (1,4,8),true,(126951/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 128, 14, 136, 143, 129, 112],⟨areaIndex (2,4,8),true,(130649/1000000)⟩⟩, .regular ⟨.polynomial 9,[139, 23, 16, 131, 21, 129, 40],⟨areaIndex (5,8,9),true,(2519/15625)⟩⟩,
   .regular ⟨.polynomial 37,[33, 170, 6],⟨areaIndex (0,1,3),true,(417461/1000000)⟩⟩, .regular ⟨.polynomial 38,[170, 6, 139],⟨areaIndex (0,3,4),true,(297701/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 164, 5],⟨areaIndex (0,4,9),true,(10601/31250)⟩⟩, .regular ⟨.polynomial 11,[154, 12, 41],⟨areaIndex (1,4,5),true,(32049/100000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 12, 133],⟨areaIndex (1,5,9),true,(153931/500000)⟩⟩, .regular ⟨.polynomial 13,[16, 6, 143],⟨areaIndex (2,3,4),true,(2983/8000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(2983/8000)⟩, ⟨areaIndex (1,5,9),true,(153931/500000)⟩, ⟨areaIndex (1,4,5),true,(32049/100000)⟩,
   ⟨areaIndex (0,4,9),true,(10601/31250)⟩, ⟨areaIndex (0,3,4),true,(297701/1000000)⟩, ⟨areaIndex (0,1,3),true,(417461/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(2519/15625)⟩, ⟨areaIndex (2,4,8),true,(130649/1000000)⟩, ⟨areaIndex (1,4,8),true,(126951/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(151901/1000000)⟩, ⟨areaIndex (2,4,7),true,(53417/500000)⟩, ⟨areaIndex (0,4,8),true,(111701/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[10, 149, 44],⟨areaIndex (2,4,5),true,(322571/1000000)⟩⟩, .regular ⟨.polynomial 15,[142, 139, 7],⟨areaIndex (3,5,9),true,(21701/62500)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(5017/8000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(677429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[137, 161, 17, 43, 30, 23, 147],⟨areaIndex (3,7,9),true,(35109/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[138, 162, 18, 44, 30, 36, 141],⟨areaIndex (7,8,9),true,(129859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[103, 46, 175, 45, 180, 8, 143],⟨areaIndex (4,5,7),true,(123623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[134, 27, 22, 19, 168, 158, 29],⟨areaIndex (2,7,9),true,(138737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[135, 149, 43, 26, 142, 140],⟨areaIndex (0,1,8),false,(13801/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[135, 2, 24, 166, 175, 9, 37],⟨areaIndex (2,3,7),true,(223509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[136, 3, 25, 167, 172, 17, 44],⟨areaIndex (2,7,8),true,(135957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 155, 18, 28, 174, 23, 168],⟨areaIndex (1,7,8),true,(28431/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28431/250000)⟩, ⟨areaIndex (2,7,8),true,(135957/1000000)⟩, ⟨areaIndex (2,3,7),true,(223509/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(13801/20000)⟩, ⟨areaIndex (2,7,9),true,(138737/1000000)⟩, ⟨areaIndex (4,5,7),true,(123623/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(129859/1000000)⟩, ⟨areaIndex (3,7,9),true,(35109/200000)⟩, ⟨areaIndex (2,3,4),false,(677429/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(5017/8000)⟩, ⟨areaIndex (3,5,9),true,(21701/62500)⟩, ⟨areaIndex (2,4,5),true,(322571/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 32, 161, 2, 197, 17, 195],⟨areaIndex (0,1,7),true,(31567/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[116, 33, 162, 3, 116],⟨areaIndex (3,5,7),false,(590491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[136, 149, 6, 163, 21, 151, 150],⟨areaIndex (4,7,8),true,(4861/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[136, 151, 153, 159, 42, 189, 185],⟨areaIndex (0,5,8),true,(6017/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[137, 152, 154, 160, 45, 18, 17],⟨areaIndex (1,5,8),true,(181717/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[138, 153, 155, 161, 45, 16, 39],⟨areaIndex (2,5,8),true,(187367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[139, 154, 156, 162, 38, 11, 153],⟨areaIndex (5,7,8),true,(15801/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 158, 160, 48, 31],⟨areaIndex (1,3,8),true,(143383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 159, 161, 39, 21, 34],⟨areaIndex (1,8,9),true,(27887/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 160, 162, 172, 43, 13],⟨areaIndex (2,8,9),true,(27157/200000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 161],⟨areaIndex (1,3,5),true,(356787/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 162],⟨areaIndex (2,3,5),true,(735807/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(735807/1000000)⟩, ⟨areaIndex (1,3,5),true,(356787/500000)⟩, ⟨areaIndex (2,8,9),true,(27157/200000)⟩,
   ⟨areaIndex (1,8,9),true,(27887/200000)⟩, ⟨areaIndex (1,3,8),true,(143383/1000000)⟩, ⟨areaIndex (5,7,8),true,(15801/125000)⟩,
   ⟨areaIndex (2,5,8),true,(187367/500000)⟩, ⟨areaIndex (1,5,8),true,(181717/500000)⟩, ⟨areaIndex (0,5,8),true,(6017/40000)⟩,
   ⟨areaIndex (4,7,8),true,(4861/50000)⟩, ⟨areaIndex (3,5,7),false,(590491/1000000)⟩, ⟨areaIndex (0,1,7),true,(31567/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[199, 8, 165],⟨areaIndex (0,3,5),true,(13457/40000)⟩⟩, .regular ⟨.polynomial 21,[201, 193, 20],⟨areaIndex (0,3,9),true,(72309/200000)⟩⟩,
   .regular ⟨.polynomial 22,[195, 194, 20],⟨areaIndex (0,8,9),true,(315859/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 35, 171],⟨areaIndex (1,3,4),true,(181667/500000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 177, 21],⟨areaIndex (2,4,5),true,(323457/1000000)⟩⟩, .regular ⟨.polynomial 28,[178, 21, 164],⟨areaIndex (2,5,9),true,(324737/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[174, 169, 15],⟨areaIndex (3,4,7),true,(14161/50000)⟩⟩, .regular ⟨.polynomial 30,[172, 170, 12],⟨areaIndex (3,5,7),true,(39051/125000)⟩⟩,
   .regular ⟨.polynomial 44,[217, 9, 215, 198, 166],⟨areaIndex (1,2,5),true,(18603/200000)⟩⟩, .regular ⟨.polynomial 1,[199, 31, 10, 184, 136],⟨areaIndex (1,3,9),true,(3399/31250)⟩⟩,
   .regular ⟨.polynomial 40,[11, 173, 46, 175, 20],⟨areaIndex (1,3,8),true,(35989/250000)⟩⟩, .regular ⟨.polynomial 31,[11, 174, 25, 176, 21],⟨areaIndex (2,3,8),true,(9443/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(9443/62500)⟩, ⟨areaIndex (1,3,8),true,(35989/250000)⟩, ⟨areaIndex (1,3,9),true,(3399/31250)⟩,
   ⟨areaIndex (1,2,5),true,(18603/200000)⟩, ⟨areaIndex (3,5,7),true,(39051/125000)⟩, ⟨areaIndex (3,4,7),true,(14161/50000)⟩,
   ⟨areaIndex (2,5,9),true,(324737/1000000)⟩, ⟨areaIndex (2,4,5),true,(323457/1000000)⟩, ⟨areaIndex (1,3,4),true,(181667/500000)⟩,
   ⟨areaIndex (0,8,9),true,(315859/1000000)⟩, ⟨areaIndex (0,3,9),true,(72309/200000)⟩, ⟨areaIndex (0,3,5),true,(13457/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[219, 12, 11, 3, 163],⟨areaIndex (0,2,5),true,(12589/125000)⟩⟩, .regular ⟨.polynomial 2,[4, 5, 14, 186, 140],⟨areaIndex (1,5,7),true,(21041/200000)⟩⟩,
   .regular ⟨.polynomial 33,[36, 201, 8, 50, 189, 0, 141],⟨areaIndex (1,7,9),true,(118159/1000000)⟩⟩, .regular ⟨.polynomial 42,[43, 188, 8, 2, 215, 10, 142],⟨areaIndex (0,4,7),true,(95139/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 189, 9, 7, 197, 16, 37],⟨areaIndex (1,3,7),true,(41001/200000)⟩⟩, .regular ⟨.polynomial 43,[177, 16, 14, 187, 44, 182, 161],⟨areaIndex (0,4,8),true,(56633/500000)⟩⟩,
   .regular ⟨.polynomial 6,[208, 35, 18, 199, 9, 11, 169],⟨areaIndex (2,4,7),true,(4293/40000)⟩⟩, .regular ⟨.polynomial 35,[41, 0, 13, 12, 194, 36, 146],⟨areaIndex (4,7,9),true,(38791/250000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 180, 45, 188, 10, 181, 164],⟨areaIndex (1,4,8),true,(129109/1000000)⟩⟩, .regular ⟨.polynomial 8,[21, 181, 15, 189, 196, 182, 165],⟨areaIndex (2,4,8),true,(5271/40000)⟩⟩,
   .regular ⟨.polynomial 9,[192, 24, 17, 184, 22, 182, 42],⟨areaIndex (5,8,9),true,(8203/50000)⟩⟩, .regular ⟨.polynomial 37,[34, 223, 6],⟨areaIndex (0,1,3),true,(424273/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(424273/1000000)⟩, ⟨areaIndex (5,8,9),true,(8203/50000)⟩, ⟨areaIndex (2,4,8),true,(5271/40000)⟩,
   ⟨areaIndex (1,4,8),true,(129109/1000000)⟩, ⟨areaIndex (4,7,9),true,(38791/250000)⟩, ⟨areaIndex (2,4,7),true,(4293/40000)⟩,
   ⟨areaIndex (0,4,8),true,(56633/500000)⟩, ⟨areaIndex (1,3,7),true,(41001/200000)⟩, ⟨areaIndex (0,4,7),true,(95139/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(118159/1000000)⟩, ⟨areaIndex (1,5,7),true,(21041/200000)⟩, ⟨areaIndex (0,2,5),true,(12589/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[223, 6, 192],⟨areaIndex (0,3,4),true,(149633/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 217, 5],⟨areaIndex (0,4,9),true,(343303/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[207, 12, 43],⟨areaIndex (1,4,5),true,(80457/250000)⟩⟩, .regular ⟨.polynomial 12,[13, 12, 186],⟨areaIndex (1,5,9),true,(79091/250000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 6, 196],⟨areaIndex (2,3,4),true,(375863/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 202, 46],⟨areaIndex (2,4,5),true,(80987/250000)⟩⟩,
   .regular ⟨.polynomial 15,[195, 192, 7],⟨areaIndex (3,5,9),true,(17503/50000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(624137/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(169013/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[190, 214, 17, 44, 31, 23, 200],⟨areaIndex (3,7,9),true,(44517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[191, 215, 18, 45, 31, 37, 194],⟨areaIndex (7,8,9),true,(65859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[50, 47, 228, 46, 233, 8, 196],⟨areaIndex (4,5,7),true,(123839/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(123839/1000000)⟩, ⟨areaIndex (7,8,9),true,(65859/500000)⟩, ⟨areaIndex (3,7,9),true,(44517/250000)⟩,
   ⟨areaIndex (2,3,4),false,(169013/250000)⟩, ⟨areaIndex (2,4,5),false,(624137/1000000)⟩, ⟨areaIndex (3,5,9),true,(17503/50000)⟩,
   ⟨areaIndex (2,4,5),true,(80987/250000)⟩, ⟨areaIndex (2,3,4),true,(375863/1000000)⟩, ⟨areaIndex (1,5,9),true,(79091/250000)⟩,
   ⟨areaIndex (1,4,5),true,(80457/250000)⟩, ⟨areaIndex (0,4,9),true,(343303/1000000)⟩, ⟨areaIndex (0,3,4),true,(149633/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[190, 201, 44, 235, 245, 226, 27],⟨areaIndex (1,2,8),true,(93001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[189, 196, 229, 233, 246, 28, 222],⟨areaIndex (1,2,7),true,(93001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[189, 30, 24, 21, 223, 213, 32],⟨areaIndex (2,7,9),true,(70489/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[190, 204, 46, 28, 197, 195],⟨areaIndex (0,1,8),false,(688927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[190, 4, 26, 221, 230, 11, 40],⟨areaIndex (2,3,7),true,(224711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[191, 5, 27, 222, 4, 19, 47],⟨areaIndex (2,7,8),true,(137543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 210, 20, 30, 4, 25, 223],⟨areaIndex (1,7,8),true,(114831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[170, 35, 216, 2, 252, 19, 250],⟨areaIndex (0,1,7),true,(126967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[171, 36, 217, 3, 171],⟨areaIndex (3,5,7),false,(589289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[191, 204, 6, 218, 23, 206, 205],⟨areaIndex (4,7,8),true,(48673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[191, 206, 208, 214, 45, 244, 240],⟨areaIndex (0,5,8),true,(30109/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[192, 207, 209, 215, 48, 20, 19],⟨areaIndex (1,5,8),true,(92581/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(92581/250000)⟩, ⟨areaIndex (0,5,8),true,(30109/200000)⟩, ⟨areaIndex (4,7,8),true,(48673/500000)⟩,
   ⟨areaIndex (3,5,7),false,(589289/1000000)⟩, ⟨areaIndex (0,1,7),true,(126967/1000000)⟩, ⟨areaIndex (1,7,8),true,(114831/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(137543/1000000)⟩, ⟨areaIndex (2,3,7),true,(224711/1000000)⟩, ⟨areaIndex (0,1,8),false,(688927/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(70489/500000)⟩, ⟨areaIndex (1,2,7),true,(93001/1000000)⟩, ⟨areaIndex (1,2,8),true,(93001/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[193, 208, 210, 216, 48, 18, 42],⟨areaIndex (2,5,8),true,(75849/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[194, 209, 211, 217, 41, 13, 208],⟨areaIndex (5,7,8),true,(63267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 213, 215, 51, 33],⟨areaIndex (1,3,8),true,(144967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 214, 216, 41, 23, 36],⟨areaIndex (1,8,9),true,(35753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 215, 217, 227, 46, 13],⟨areaIndex (2,8,9),true,(137143/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 216],⟨areaIndex (1,3,5),true,(714681/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 217],⟨areaIndex (2,3,5),true,(737393/1000000)⟩⟩, .regular ⟨.polynomial 20,[254, 8, 220],⟨areaIndex (0,3,5),true,(67309/200000)⟩⟩,
   .regular ⟨.polynomial 21,[256, 248, 22],⟨areaIndex (0,3,9),true,(91017/250000)⟩⟩, .regular ⟨.polynomial 22,[250, 249, 22],⟨areaIndex (0,8,9),true,(158859/500000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 37, 226],⟨areaIndex (1,3,4),true,(91769/250000)⟩⟩, .regular ⟨.polynomial 26,[40, 232, 23],⟨areaIndex (2,4,5),true,(81041/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(81041/250000)⟩, ⟨areaIndex (1,3,4),true,(91769/250000)⟩, ⟨areaIndex (0,8,9),true,(158859/500000)⟩,
   ⟨areaIndex (0,3,9),true,(91017/250000)⟩, ⟨areaIndex (0,3,5),true,(67309/200000)⟩, ⟨areaIndex (2,3,5),true,(737393/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(714681/1000000)⟩, ⟨areaIndex (2,8,9),true,(137143/1000000)⟩, ⟨areaIndex (1,8,9),true,(35753/250000)⟩,
   ⟨areaIndex (1,3,8),true,(144967/1000000)⟩, ⟨areaIndex (5,7,8),true,(63267/500000)⟩, ⟨areaIndex (2,5,8),true,(75849/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[233, 21, 219],⟨areaIndex (2,5,9),true,(163489/500000)⟩⟩, .regular ⟨.polynomial 29,[229, 224, 15],⟨areaIndex (3,4,7),true,(141673/500000)⟩⟩,
   .regular ⟨.polynomial 30,[227, 225, 12],⟨areaIndex (3,5,7),true,(156267/500000)⟩⟩, .regular ⟨.polynomial 44,[272, 9, 270, 253, 221],⟨areaIndex (1,2,5),true,(93143/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 239, 249, 9, 210],⟨areaIndex (1,2,3),true,(93107/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 34, 11, 240, 192],⟨areaIndex (1,3,9),true,(21843/200000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 229, 49, 231, 21],⟨areaIndex (1,3,8),true,(72571/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 230, 26, 232, 22],⟨areaIndex (2,3,8),true,(37959/250000)⟩⟩,
   .regular ⟨.polynomial 41,[275, 13, 12, 4, 219],⟨areaIndex (0,2,5),true,(25229/250000)⟩⟩, .regular ⟨.polynomial 46,[0, 234, 13, 20, 196],⟨areaIndex (0,5,8),true,(151067/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 7, 16, 243, 197],⟨areaIndex (1,5,7),true,(843/8000)⟩⟩, .regular ⟨.polynomial 33,[40, 33, 10, 54, 246, 0, 198],⟨areaIndex (1,7,9),true,(30151/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(30151/250000)⟩, ⟨areaIndex (1,5,7),true,(843/8000)⟩, ⟨areaIndex (0,5,8),true,(151067/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(25229/250000)⟩, ⟨areaIndex (2,3,8),true,(37959/250000)⟩, ⟨areaIndex (1,3,8),true,(72571/500000)⟩,
   ⟨areaIndex (1,3,9),true,(21843/200000)⟩, ⟨areaIndex (1,2,3),true,(93107/1000000)⟩, ⟨areaIndex (1,2,5),true,(93143/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(156267/500000)⟩, ⟨areaIndex (3,4,7),true,(141673/500000)⟩, ⟨areaIndex (2,5,9),true,(163489/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[47, 245, 10, 3, 272, 12, 199],⟨areaIndex (0,4,7),true,(95449/1000000)⟩⟩, .regular ⟨.polynomial 5,[14, 246, 11, 9, 254, 18, 41],⟨areaIndex (1,3,7),true,(206857/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[234, 18, 16, 244, 48, 239, 218],⟨areaIndex (0,4,8),true,(113957/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 39, 20, 256, 11, 13, 226],⟨areaIndex (2,4,7),true,(26889/250000)⟩⟩,
   .regular ⟨.polynomial 35,[45, 0, 15, 14, 251, 40, 203],⟨areaIndex (4,7,9),true,(156357/1000000)⟩⟩, .regular ⟨.polynomial 7,[23, 237, 49, 245, 11, 238, 221],⟨areaIndex (1,4,8),true,(65129/500000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 238, 17, 246, 253, 239, 222],⟨areaIndex (2,4,8),true,(33053/250000)⟩⟩, .regular ⟨.polynomial 9,[249, 26, 19, 241, 24, 239, 46],⟨areaIndex (5,8,9),true,(164897/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 280, 6],⟨areaIndex (0,1,3),true,(53353/125000)⟩⟩, .regular ⟨.polynomial 38,[280, 6, 249],⟨areaIndex (0,3,4),true,(299957/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[281, 12, 247],⟨areaIndex (0,3,5),true,(337067/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 275, 6],⟨areaIndex (0,4,9),true,(172403/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(172403/500000)⟩, ⟨areaIndex (0,3,5),true,(337067/1000000)⟩, ⟨areaIndex (0,3,4),true,(299957/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(53353/125000)⟩, ⟨areaIndex (5,8,9),true,(164897/1000000)⟩, ⟨areaIndex (2,4,8),true,(33053/250000)⟩,
   ⟨areaIndex (1,4,8),true,(65129/500000)⟩, ⟨areaIndex (4,7,9),true,(156357/1000000)⟩, ⟨areaIndex (2,4,7),true,(26889/250000)⟩,
   ⟨areaIndex (0,4,8),true,(113957/1000000)⟩, ⟨areaIndex (1,3,7),true,(206857/1000000)⟩, ⟨areaIndex (0,4,7),true,(95449/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[265, 13, 48],⟨areaIndex (1,4,5),true,(161107/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 13, 244],⟨areaIndex (1,5,9),true,(318979/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 7, 254],⟨areaIndex (2,3,4),true,(47131/125000)⟩⟩, .regular ⟨.polynomial 14,[11, 260, 51],⟨areaIndex (2,4,5),true,(64879/200000)⟩⟩,
   .regular ⟨.polynomial 15,[253, 250, 8],⟨areaIndex (3,5,9),true,(350897/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(77869/125000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(135121/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[248, 272, 18, 47, 34, 25, 258],⟨areaIndex (3,7,9),true,(44727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[249, 273, 19, 48, 34, 40, 252],⟨areaIndex (7,8,9),true,(33133/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[53, 50, 286, 49, 291, 8, 254],⟨areaIndex (4,5,7),true,(61971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[248, 259, 24, 293, 303, 29, 30],⟨areaIndex (1,2,8),true,(93033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[247, 254, 287, 291, 304, 31, 280],⟨areaIndex (1,2,7),true,(18603/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18603/200000)⟩, ⟨areaIndex (1,2,8),true,(93033/1000000)⟩, ⟨areaIndex (4,5,7),true,(61971/500000)⟩,
   ⟨areaIndex (7,8,9),true,(33133/250000)⟩, ⟨areaIndex (3,7,9),true,(44727/250000)⟩, ⟨areaIndex (2,3,4),false,(135121/200000)⟩,
   ⟨areaIndex (2,4,5),false,(77869/125000)⟩, ⟨areaIndex (3,5,9),true,(350897/1000000)⟩, ⟨areaIndex (2,4,5),true,(64879/200000)⟩,
   ⟨areaIndex (2,3,4),true,(47131/125000)⟩, ⟨areaIndex (1,5,9),true,(318979/1000000)⟩, ⟨areaIndex (1,4,5),true,(161107/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[247, 33, 25, 22, 281, 271, 35],⟨areaIndex (2,7,9),true,(3547/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[248, 262, 49, 30, 255, 253],⟨areaIndex (0,1,8),false,(688583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[248, 4, 27, 279, 33, 11, 43],⟨areaIndex (2,3,7),true,(112629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[249, 5, 28, 280, 4, 20, 50],⟨areaIndex (2,7,8),true,(6913/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 268, 21, 32, 4, 26, 281],⟨areaIndex (1,7,8),true,(115283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[228, 38, 274, 2, 310, 20, 308],⟨areaIndex (0,1,7),true,(31807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[229, 39, 275, 3, 229],⟨areaIndex (3,5,7),false,(294371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[230, 268, 54, 35, 34, 20],⟨areaIndex (0,5,8),true,(30257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[250, 263, 7, 277, 25, 265, 264],⟨areaIndex (4,7,8),true,(19479/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[250, 265, 267, 273, 51, 20, 19],⟨areaIndex (1,5,8),true,(186219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[251, 266, 268, 274, 51, 18, 45],⟨areaIndex (2,5,8),true,(76017/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[252, 267, 269, 275, 44, 13, 266],⟨areaIndex (5,7,8),true,(25313/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25313/200000)⟩, ⟨areaIndex (2,5,8),true,(76017/200000)⟩, ⟨areaIndex (1,5,8),true,(186219/500000)⟩,
   ⟨areaIndex (4,7,8),true,(19479/200000)⟩, ⟨areaIndex (0,5,8),true,(30257/200000)⟩, ⟨areaIndex (3,5,7),false,(294371/500000)⟩,
   ⟨areaIndex (0,1,7),true,(31807/250000)⟩, ⟨areaIndex (1,7,8),true,(115283/1000000)⟩, ⟨areaIndex (2,7,8),true,(6913/50000)⟩,
   ⟨areaIndex (2,3,7),true,(112629/500000)⟩, ⟨areaIndex (0,1,8),false,(688583/1000000)⟩, ⟨areaIndex (2,7,9),true,(3547/25000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 271, 273, 54, 34],⟨areaIndex (1,3,8),true,(145569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 272, 274, 43, 23, 37],⟨areaIndex (1,8,9),true,(144149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 273, 275, 285, 49, 13],⟨areaIndex (2,8,9),true,(137681/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 274],⟨areaIndex (1,3,5),true,(715133/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 275],⟨areaIndex (2,3,5),true,(73811/100000)⟩⟩, .regular ⟨.polynomial 20,[312, 9, 278],⟨areaIndex (0,3,5),true,(67457/200000)⟩⟩,
   .regular ⟨.polynomial 21,[314, 306, 22],⟨areaIndex (0,3,9),true,(91227/250000)⟩⟩, .regular ⟨.polynomial 22,[308, 307, 22],⟨areaIndex (0,8,9),true,(79633/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 38, 284],⟨areaIndex (1,3,4),true,(368827/1000000)⟩⟩, .regular ⟨.polynomial 26,[41, 290, 23],⟨areaIndex (2,4,5),true,(162249/500000)⟩⟩,
   .regular ⟨.polynomial 28,[291, 21, 277],⟨areaIndex (2,5,9),true,(8197/25000)⟩⟩, .regular ⟨.polynomial 29,[287, 282, 14],⟨areaIndex (3,4,7),true,(56679/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(56679/200000)⟩, ⟨areaIndex (2,5,9),true,(8197/25000)⟩, ⟨areaIndex (2,4,5),true,(162249/500000)⟩,
   ⟨areaIndex (1,3,4),true,(368827/1000000)⟩, ⟨areaIndex (0,8,9),true,(79633/250000)⟩, ⟨areaIndex (0,3,9),true,(91227/250000)⟩,
   ⟨areaIndex (0,3,5),true,(67457/200000)⟩, ⟨areaIndex (2,3,5),true,(73811/100000)⟩, ⟨areaIndex (1,3,5),true,(715133/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(137681/1000000)⟩, ⟨areaIndex (1,8,9),true,(144149/1000000)⟩, ⟨areaIndex (1,3,8),true,(145569/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[285, 283, 12],⟨areaIndex (3,5,7),true,(62513/200000)⟩⟩, .regular ⟨.polynomial 44,[330, 9, 328, 56, 279],⟨areaIndex (1,2,5),true,(11651/125000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 297, 307, 9, 268],⟨areaIndex (1,2,3),true,(18639/200000)⟩⟩, .regular ⟨.polynomial 1,[0, 34, 11, 298, 250],⟨areaIndex (1,3,9),true,(109381/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 287, 50, 289, 21],⟨areaIndex (1,3,8),true,(145641/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 288, 26, 290, 22],⟨areaIndex (2,3,8),true,(152177/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[333, 13, 12, 4, 277],⟨areaIndex (0,2,5),true,(4043/40000)⟩⟩, .regular ⟨.polynomial 46,[0, 292, 13, 20, 254],⟨areaIndex (0,5,8),true,(30341/200000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 7, 16, 301, 255],⟨areaIndex (1,5,7),true,(105447/1000000)⟩⟩, .regular ⟨.polynomial 33,[40, 33, 10, 55, 304, 0, 256],⟨areaIndex (1,7,9),true,(15197/125000)⟩⟩,
   .regular ⟨.polynomial 42,[48, 303, 10, 3, 330, 12, 257],⟨areaIndex (0,4,7),true,(9561/100000)⟩⟩, .regular ⟨.polynomial 5,[14, 304, 11, 9, 312, 18, 41],⟨areaIndex (1,3,7),true,(25957/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(25957/125000)⟩, ⟨areaIndex (0,4,7),true,(9561/100000)⟩, ⟨areaIndex (1,7,9),true,(15197/125000)⟩,
   ⟨areaIndex (1,5,7),true,(105447/1000000)⟩, ⟨areaIndex (0,5,8),true,(30341/200000)⟩, ⟨areaIndex (0,2,5),true,(4043/40000)⟩,
   ⟨areaIndex (2,3,8),true,(152177/1000000)⟩, ⟨areaIndex (1,3,8),true,(145641/1000000)⟩, ⟨areaIndex (1,3,9),true,(109381/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(18639/200000)⟩, ⟨areaIndex (1,2,5),true,(11651/125000)⟩, ⟨areaIndex (3,5,7),true,(62513/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[292, 18, 16, 302, 48, 297, 276],⟨areaIndex (0,4,8),true,(57153/500000)⟩⟩, .regular ⟨.polynomial 6,[10, 39, 20, 314, 11, 13, 284],⟨areaIndex (2,4,7),true,(26917/250000)⟩⟩,
   .regular ⟨.polynomial 35,[45, 0, 15, 14, 309, 40, 261],⟨areaIndex (4,7,9),true,(156809/1000000)⟩⟩, .regular ⟨.polynomial 7,[23, 295, 49, 303, 11, 296, 279],⟨areaIndex (1,4,8),true,(130627/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 296, 17, 304, 311, 297, 280],⟨areaIndex (2,4,8),true,(132397/1000000)⟩⟩, .regular ⟨.polynomial 9,[307, 26, 19, 299, 24, 297, 46],⟨areaIndex (5,8,9),true,(6609/40000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 338, 6],⟨areaIndex (0,1,3),true,(106971/250000)⟩⟩, .regular ⟨.polynomial 38,[338, 6, 307],⟨areaIndex (0,3,4),true,(150153/500000)⟩⟩,
   .regular ⟨.polynomial 47,[339, 12, 305],⟨areaIndex (0,3,5),true,(67541/200000)⟩⟩, .regular ⟨.polynomial 39,[10, 333, 6],⟨areaIndex (0,4,9),true,(345419/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[323, 13, 48],⟨areaIndex (1,4,5),true,(322389/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 13, 302],⟨areaIndex (1,5,9),true,(320023/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(320023/1000000)⟩, ⟨areaIndex (1,4,5),true,(322389/1000000)⟩, ⟨areaIndex (0,4,9),true,(345419/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(67541/200000)⟩, ⟨areaIndex (0,3,4),true,(150153/500000)⟩, ⟨areaIndex (0,1,3),true,(106971/250000)⟩,
   ⟨areaIndex (5,8,9),true,(6609/40000)⟩, ⟨areaIndex (2,4,8),true,(132397/1000000)⟩, ⟨areaIndex (1,4,8),true,(130627/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(156809/1000000)⟩, ⟨areaIndex (2,4,7),true,(26917/250000)⟩, ⟨areaIndex (0,4,8),true,(57153/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[18, 7, 312],⟨areaIndex (2,3,4),true,(188787/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 318, 51],⟨areaIndex (2,4,5),true,(32461/100000)⟩⟩,
   .regular ⟨.polynomial 15,[311, 308, 8],⟨areaIndex (3,5,9),true,(14049/40000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(311213/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(67539/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[306, 330, 18, 47, 34, 25, 316],⟨areaIndex (3,7,9),true,(89603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[307, 331, 19, 48, 34, 40, 310],⟨areaIndex (7,8,9),true,(132829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[53, 50, 344, 49, 349, 8, 312],⟨areaIndex (4,5,7),true,(123981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[306, 317, 24, 351, 361, 29, 30],⟨areaIndex (1,2,8),true,(18611/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[306, 3, 345, 353, 362, 30, 338],⟨areaIndex (1,2,7),true,(93023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[305, 33, 25, 22, 339, 329, 35],⟨areaIndex (2,7,9),true,(71129/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[306, 320, 49, 30, 313, 311],⟨areaIndex (0,1,8),false,(344219/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(344219/500000)⟩, ⟨areaIndex (2,7,9),true,(71129/500000)⟩, ⟨areaIndex (1,2,7),true,(93023/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(18611/200000)⟩, ⟨areaIndex (4,5,7),true,(123981/1000000)⟩, ⟨areaIndex (7,8,9),true,(132829/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(89603/500000)⟩, ⟨areaIndex (2,3,4),false,(67539/100000)⟩, ⟨areaIndex (2,4,5),false,(311213/500000)⟩,
   ⟨areaIndex (3,5,9),true,(14049/40000)⟩, ⟨areaIndex (2,4,5),true,(32461/100000)⟩, ⟨areaIndex (2,3,4),true,(188787/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[306, 4, 27, 337, 33, 11, 43],⟨areaIndex (2,3,7),true,(225531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[307, 5, 28, 338, 4, 20, 50],⟨areaIndex (2,7,8),true,(138423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 326, 21, 32, 4, 26, 339],⟨areaIndex (1,7,8),true,(115479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[286, 38, 332, 2, 368, 20, 366],⟨areaIndex (0,1,7),true,(127337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[287, 39, 333, 3, 287],⟨areaIndex (3,5,7),false,(588469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[288, 326, 54, 35, 34, 20],⟨areaIndex (0,5,8),true,(151881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[308, 321, 7, 335, 25, 323, 322],⟨areaIndex (4,7,8),true,(12177/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[308, 323, 325, 331, 51, 20, 19],⟨areaIndex (1,5,8),true,(373287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[309, 324, 326, 332, 51, 18, 45],⟨areaIndex (2,5,8),true,(380459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[310, 325, 327, 333, 44, 13, 324],⟨areaIndex (5,7,8),true,(63287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 0, 329, 331, 43, 44, 12],⟨areaIndex (1,2,8),true,(93089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 1, 330, 332, 55, 35],⟨areaIndex (1,3,8),true,(29167/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(29167/200000)⟩, ⟨areaIndex (1,2,8),true,(93089/1000000)⟩, ⟨areaIndex (5,7,8),true,(63287/500000)⟩,
   ⟨areaIndex (2,5,8),true,(380459/1000000)⟩, ⟨areaIndex (1,5,8),true,(373287/1000000)⟩, ⟨areaIndex (4,7,8),true,(12177/125000)⟩,
   ⟨areaIndex (0,5,8),true,(151881/1000000)⟩, ⟨areaIndex (3,5,7),false,(588469/1000000)⟩, ⟨areaIndex (0,1,7),true,(127337/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(115479/1000000)⟩, ⟨areaIndex (2,7,8),true,(138423/1000000)⟩, ⟨areaIndex (2,3,7),true,(225531/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[7, 2, 331, 333, 44, 24, 38],⟨areaIndex (1,8,9),true,(144597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 332, 334, 344, 50, 14],⟨areaIndex (2,8,9),true,(8619/62500)⟩⟩,
   .regular ⟨.polynomial 18,[11, 333],⟨areaIndex (1,3,5),true,(715329/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 334],⟨areaIndex (2,3,5),true,(738273/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[371, 10, 337],⟨areaIndex (0,3,5),true,(337881/1000000)⟩⟩, .regular ⟨.polynomial 21,[373, 365, 23],⟨areaIndex (0,3,9),true,(182603/500000)⟩⟩,
   .regular ⟨.polynomial 22,[367, 366, 23],⟨areaIndex (0,8,9),true,(318829/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 39, 343],⟨areaIndex (1,3,4),true,(184731/500000)⟩⟩,
   .regular ⟨.polynomial 26,[42, 349, 24],⟨areaIndex (2,4,5),true,(324649/1000000)⟩⟩, .regular ⟨.polynomial 28,[350, 22, 336],⟨areaIndex (2,5,9),true,(164129/500000)⟩⟩,
   .regular ⟨.polynomial 29,[346, 341, 15],⟨areaIndex (3,4,7),true,(35427/125000)⟩⟩, .regular ⟨.polynomial 30,[344, 342, 13],⟨areaIndex (3,5,7),true,(156287/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(156287/500000)⟩, ⟨areaIndex (3,4,7),true,(35427/125000)⟩, ⟨areaIndex (2,5,9),true,(164129/500000)⟩,
   ⟨areaIndex (2,4,5),true,(324649/1000000)⟩, ⟨areaIndex (1,3,4),true,(184731/500000)⟩, ⟨areaIndex (0,8,9),true,(318829/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(182603/500000)⟩, ⟨areaIndex (0,3,5),true,(337881/1000000)⟩, ⟨areaIndex (2,3,5),true,(738273/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(715329/1000000)⟩, ⟨areaIndex (2,8,9),true,(8619/62500)⟩, ⟨areaIndex (1,8,9),true,(144597/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 44,[389, 9, 387, 57, 338],⟨areaIndex (1,2,5),true,(2331/25000)⟩⟩, .regular ⟨.polynomial 45,[0, 356, 366, 9, 327],⟨areaIndex (1,2,3),true,(93217/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 35, 11, 357, 309],⟨areaIndex (1,3,9),true,(27361/250000)⟩⟩, .regular ⟨.polynomial 40,[12, 346, 51, 348, 22],⟨areaIndex (1,3,8),true,(29173/200000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 347, 27, 349, 23],⟨areaIndex (2,3,8),true,(38079/250000)⟩⟩, .regular ⟨.polynomial 41,[392, 13, 12, 4, 336],⟨areaIndex (0,2,5),true,(101157/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 351, 13, 21, 313],⟨areaIndex (0,5,8),true,(152103/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 7, 16, 360, 314],⟨areaIndex (1,5,7),true,(105479/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[41, 34, 10, 56, 363, 0, 315],⟨areaIndex (1,7,9),true,(121991/1000000)⟩⟩, .regular ⟨.polynomial 42,[49, 362, 10, 3, 389, 12, 316],⟨areaIndex (0,4,7),true,(95689/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 363, 11, 9, 371, 18, 42],⟨areaIndex (1,3,7),true,(6499/31250)⟩⟩, .regular ⟨.polynomial 43,[351, 18, 16, 361, 49, 356, 335],⟨areaIndex (0,4,8),true,(57239/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(57239/500000)⟩, ⟨areaIndex (1,3,7),true,(6499/31250)⟩, ⟨areaIndex (0,4,7),true,(95689/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(121991/1000000)⟩, ⟨areaIndex (1,5,7),true,(105479/1000000)⟩, ⟨areaIndex (0,5,8),true,(152103/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(101157/1000000)⟩, ⟨areaIndex (2,3,8),true,(38079/250000)⟩, ⟨areaIndex (1,3,8),true,(29173/200000)⟩,
   ⟨areaIndex (1,3,9),true,(27361/250000)⟩, ⟨areaIndex (1,2,3),true,(93217/1000000)⟩, ⟨areaIndex (1,2,5),true,(2331/25000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 6,[10, 40, 20, 373, 11, 13, 343],⟨areaIndex (2,4,7),true,(1077/10000)⟩⟩, .regular ⟨.polynomial 35,[46, 0, 15, 14, 368, 41, 320],⟨areaIndex (4,7,9),true,(15699/100000)⟩⟩,
   .regular ⟨.polynomial 7,[23, 354, 50, 362, 11, 355, 338],⟨areaIndex (1,4,8),true,(16347/125000)⟩⟩, .regular ⟨.polynomial 8,[23, 355, 17, 363, 370, 356, 339],⟨areaIndex (2,4,8),true,(132459/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[366, 26, 19, 358, 24, 356, 47],⟨areaIndex (5,8,9),true,(165351/1000000)⟩⟩, .regular ⟨.polynomial 37,[37, 397, 6],⟨areaIndex (0,1,3),true,(85661/200000)⟩⟩,
   .regular ⟨.polynomial 38,[397, 6, 366],⟨areaIndex (0,3,4),true,(150239/500000)⟩⟩, .regular ⟨.polynomial 47,[398, 12, 364],⟨areaIndex (0,3,5),true,(338103/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 392, 6],⟨areaIndex (0,4,9),true,(345679/1000000)⟩⟩, .regular ⟨.polynomial 11,[382, 13, 49],⟨areaIndex (1,4,5),true,(16123/50000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 13, 361],⟨areaIndex (1,5,9),true,(32047/100000)⟩⟩, .regular ⟨.polynomial 13,[18, 7, 371],⟨areaIndex (2,3,4),true,(15111/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15111/40000)⟩, ⟨areaIndex (1,5,9),true,(32047/100000)⟩, ⟨areaIndex (1,4,5),true,(16123/50000)⟩,
   ⟨areaIndex (0,4,9),true,(345679/1000000)⟩, ⟨areaIndex (0,3,5),true,(338103/1000000)⟩, ⟨areaIndex (0,3,4),true,(150239/500000)⟩,
   ⟨areaIndex (0,1,3),true,(85661/200000)⟩, ⟨areaIndex (5,8,9),true,(165351/1000000)⟩, ⟨areaIndex (2,4,8),true,(132459/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(16347/125000)⟩, ⟨areaIndex (4,7,9),true,(15699/100000)⟩, ⟨areaIndex (2,4,7),true,(1077/10000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[11, 377, 52],⟨areaIndex (2,4,5),true,(324681/1000000)⟩⟩, .regular ⟨.polynomial 15,[370, 367, 8],⟨areaIndex (3,5,9),true,(351351/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(24889/40000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(675319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[365, 389, 18, 48, 34, 25, 375],⟨areaIndex (3,7,9),true,(179319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[366, 390, 19, 49, 34, 40, 369],⟨areaIndex (7,8,9),true,(8309/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[54, 51, 403, 50, 408, 8, 371],⟨areaIndex (4,5,7),true,(123997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[364, 2, 403, 411, 420, 29, 396],⟨areaIndex (1,2,7),true,(3721/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[363, 32, 24, 21, 397, 387, 34],⟨areaIndex (2,7,9),true,(142411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[364, 378, 49, 29, 371, 369],⟨areaIndex (0,1,8),false,(688373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[364, 3, 26, 395, 32, 10, 42],⟨areaIndex (2,3,7),true,(225613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[365, 4, 27, 396, 48, 19, 50],⟨areaIndex (2,7,8),true,(13851/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13851/100000)⟩, ⟨areaIndex (2,3,7),true,(225613/1000000)⟩, ⟨areaIndex (0,1,8),false,(688373/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(142411/1000000)⟩, ⟨areaIndex (1,2,7),true,(3721/40000)⟩, ⟨areaIndex (4,5,7),true,(123997/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(8309/62500)⟩, ⟨areaIndex (3,7,9),true,(179319/1000000)⟩, ⟨areaIndex (2,3,4),false,(675319/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(24889/40000)⟩, ⟨areaIndex (3,5,9),true,(351351/1000000)⟩, ⟨areaIndex (2,4,5),true,(324681/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 384, 20, 31, 4, 25, 397],⟨areaIndex (1,7,8),true,(115553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[344, 37, 390, 2, 426, 19, 424],⟨areaIndex (0,1,7),true,(6369/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[345, 38, 391, 3, 345],⟨areaIndex (3,5,7),false,(588387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[346, 384, 54, 34, 33, 19],⟨areaIndex (0,5,8),true,(38049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[366, 379, 7, 393, 24, 381, 380],⟨areaIndex (4,7,8),true,(97423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[366, 381, 383, 389, 50, 19, 18],⟨areaIndex (1,5,8),true,(7473/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[367, 382, 384, 390, 50, 17, 44],⟨areaIndex (2,5,8),true,(47573/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[368, 383, 385, 391, 43, 12, 382],⟨areaIndex (5,7,8),true,(126577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 0, 387, 389, 42, 43, 12],⟨areaIndex (1,2,8),true,(931/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 1, 388, 390, 54, 34],⟨areaIndex (1,3,8),true,(29187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[7, 2, 389, 391, 43, 23, 37],⟨areaIndex (1,8,9),true,(144781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 390, 392, 402, 49, 14],⟨areaIndex (2,8,9),true,(68997/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(68997/500000)⟩, ⟨areaIndex (1,8,9),true,(144781/1000000)⟩, ⟨areaIndex (1,3,8),true,(29187/200000)⟩,
   ⟨areaIndex (1,2,8),true,(931/10000)⟩, ⟨areaIndex (5,7,8),true,(126577/1000000)⟩, ⟨areaIndex (2,5,8),true,(47573/125000)⟩,
   ⟨areaIndex (1,5,8),true,(7473/20000)⟩, ⟨areaIndex (4,7,8),true,(97423/1000000)⟩, ⟨areaIndex (0,5,8),true,(38049/250000)⟩,
   ⟨areaIndex (3,5,7),false,(588387/1000000)⟩, ⟨areaIndex (0,1,7),true,(6369/50000)⟩, ⟨areaIndex (1,7,8),true,(115553/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 18,[11, 391],⟨areaIndex (1,3,5),true,(715403/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 392],⟨areaIndex (2,3,5),true,(18459/25000)⟩⟩,
   .regular ⟨.polynomial 20,[429, 10, 395],⟨areaIndex (0,3,5),true,(84549/250000)⟩⟩, .regular ⟨.polynomial 21,[431, 423, 22],⟨areaIndex (0,3,9),true,(365319/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[425, 424, 22],⟨areaIndex (0,8,9),true,(9967/31250)⟩⟩, .regular ⟨.polynomial 23,[7, 38, 401],⟨areaIndex (1,3,4),true,(369711/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[41, 407, 23],⟨areaIndex (2,4,5),true,(324697/1000000)⟩⟩, .regular ⟨.polynomial 28,[408, 22, 394],⟨areaIndex (2,5,9),true,(328411/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[404, 399, 15],⟨areaIndex (3,4,7),true,(283423/1000000)⟩⟩, .regular ⟨.polynomial 30,[402, 400, 13],⟨areaIndex (3,5,7),true,(312577/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[447, 9, 445, 56, 396],⟨areaIndex (1,2,5),true,(93251/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 414, 424, 9, 385],⟨areaIndex (1,2,3),true,(23307/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(23307/250000)⟩, ⟨areaIndex (1,2,5),true,(93251/1000000)⟩, ⟨areaIndex (3,5,7),true,(312577/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(283423/1000000)⟩, ⟨areaIndex (2,5,9),true,(328411/1000000)⟩, ⟨areaIndex (2,4,5),true,(324697/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(369711/1000000)⟩, ⟨areaIndex (0,8,9),true,(9967/31250)⟩, ⟨areaIndex (0,3,9),true,(365319/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(84549/250000)⟩, ⟨areaIndex (2,3,5),true,(18459/25000)⟩, ⟨areaIndex (1,3,5),true,(715403/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 1,[0, 34, 11, 415, 367],⟨areaIndex (1,3,9),true,(27367/250000)⟩⟩, .regular ⟨.polynomial 40,[12, 404, 50, 406, 22],⟨areaIndex (1,3,8),true,(145947/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 405, 27, 407, 23],⟨areaIndex (2,3,8),true,(38091/250000)⟩⟩, .regular ⟨.polynomial 41,[450, 13, 12, 4, 394],⟨areaIndex (0,2,5),true,(101199/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 409, 13, 21, 371],⟨areaIndex (0,5,8),true,(76143/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 7, 16, 418, 372],⟨areaIndex (1,5,7),true,(105491/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[40, 34, 10, 55, 421, 0, 373],⟨areaIndex (1,7,9),true,(61077/500000)⟩⟩, .regular ⟨.polynomial 42,[48, 420, 10, 3, 447, 12, 374],⟨areaIndex (0,4,7),true,(3829/40000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 421, 11, 9, 429, 18, 41],⟨areaIndex (1,3,7),true,(52023/250000)⟩⟩, .regular ⟨.polynomial 43,[409, 18, 16, 419, 48, 414, 393],⟨areaIndex (0,4,8),true,(114557/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 39, 20, 431, 11, 13, 401],⟨areaIndex (2,4,7),true,(21543/200000)⟩⟩, .regular ⟨.polynomial 7,[22, 411, 48, 419, 10, 412, 395],⟨areaIndex (1,4,8),true,(65419/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(65419/500000)⟩, ⟨areaIndex (2,4,7),true,(21543/200000)⟩, ⟨areaIndex (0,4,8),true,(114557/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(52023/250000)⟩, ⟨areaIndex (0,4,7),true,(3829/40000)⟩, ⟨areaIndex (1,7,9),true,(61077/500000)⟩,
   ⟨areaIndex (1,5,7),true,(105491/1000000)⟩, ⟨areaIndex (0,5,8),true,(76143/500000)⟩, ⟨areaIndex (0,2,5),true,(101199/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(38091/250000)⟩, ⟨areaIndex (1,3,8),true,(145947/1000000)⟩, ⟨areaIndex (1,3,9),true,(27367/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 8,[22, 412, 16, 420, 427, 413, 396],⟨areaIndex (2,4,8),true,(132487/1000000)⟩⟩, .regular ⟨.polynomial 9,[423, 25, 18, 415, 23, 413, 45],⟨areaIndex (5,8,9),true,(165399/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 454, 5],⟨areaIndex (0,1,3),true,(53559/125000)⟩⟩, .regular ⟨.polynomial 38,[454, 5, 423],⟨areaIndex (0,3,4),true,(300557/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[455, 11, 421],⟨areaIndex (0,3,5),true,(169143/500000)⟩⟩, .regular ⟨.polynomial 11,[438, 11, 46],⟨areaIndex (1,4,5),true,(40311/125000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 11, 417],⟨areaIndex (1,5,9),true,(64129/200000)⟩⟩, .regular ⟨.polynomial 13,[16, 6, 427],⟨areaIndex (2,3,4),true,(377851/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 433, 49],⟨areaIndex (2,4,5),true,(40589/125000)⟩⟩, .regular ⟨.polynomial 15,[426, 423, 7],⟨areaIndex (3,5,9),true,(351399/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(622149/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(84411/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(84411/125000)⟩, ⟨areaIndex (2,4,5),false,(622149/1000000)⟩, ⟨areaIndex (3,5,9),true,(351399/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(40589/125000)⟩, ⟨areaIndex (2,3,4),true,(377851/1000000)⟩, ⟨areaIndex (1,5,9),true,(64129/200000)⟩,
   ⟨areaIndex (1,4,5),true,(40311/125000)⟩, ⟨areaIndex (0,3,5),true,(169143/500000)⟩, ⟨areaIndex (0,3,4),true,(300557/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(53559/125000)⟩, ⟨areaIndex (5,8,9),true,(165399/1000000)⟩, ⟨areaIndex (2,4,8),true,(132487/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[421, 445, 16, 46, 32, 23, 431],⟨areaIndex (3,7,9),true,(89681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[422, 446, 17, 47, 32, 38, 425],⟨areaIndex (7,8,9),true,(13299/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[52, 49, 459, 48, 464, 8, 427],⟨areaIndex (4,5,7),true,(31001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[420, 2, 459, 467, 476, 27, 452],⟨areaIndex (1,2,7),true,(46513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[419, 30, 22, 19, 453, 443, 32],⟨areaIndex (2,7,9),true,(142473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[420, 434, 47, 27, 427, 425],⟨areaIndex (0,1,8),false,(13767/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[420, 3, 24, 451, 30, 10, 40],⟨areaIndex (2,3,7),true,(225649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[421, 4, 25, 452, 46, 18, 48],⟨areaIndex (2,7,8),true,(6927/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 440, 19, 29, 4, 23, 453],⟨areaIndex (1,7,8),true,(115583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[400, 35, 446, 2, 482, 18, 480],⟨areaIndex (0,1,7),true,(127397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[401, 36, 447, 3, 401],⟨areaIndex (3,5,7),false,(588351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[402, 440, 52, 32, 31, 18],⟨areaIndex (0,5,8),true,(152323/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(152323/1000000)⟩, ⟨areaIndex (3,5,7),false,(588351/1000000)⟩, ⟨areaIndex (0,1,7),true,(127397/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(115583/1000000)⟩, ⟨areaIndex (2,7,8),true,(6927/50000)⟩, ⟨areaIndex (2,3,7),true,(225649/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(13767/20000)⟩, ⟨areaIndex (2,7,9),true,(142473/1000000)⟩, ⟨areaIndex (1,2,7),true,(46513/500000)⟩,
   ⟨areaIndex (4,5,7),true,(31001/250000)⟩, ⟨areaIndex (7,8,9),true,(13299/100000)⟩, ⟨areaIndex (3,7,9),true,(89681/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[422, 435, 7, 449, 23, 437, 436],⟨areaIndex (4,7,8),true,(48713/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[422, 437, 439, 445, 47, 16, 41],⟨areaIndex (2,5,8),true,(190319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[423, 438, 440, 446, 40, 11, 437],⟨areaIndex (5,7,8),true,(126579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 0, 442, 444, 39, 40, 11],⟨areaIndex (1,2,8),true,(18621/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 1, 443, 445, 51, 31],⟨areaIndex (1,3,8),true,(5839/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 2, 444, 446, 40, 22, 34],⟨areaIndex (1,8,9),true,(144853/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 445],⟨areaIndex (1,3,5),true,(715433/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 446],⟨areaIndex (2,3,5),true,(73839/100000)⟩⟩,
   .regular ⟨.polynomial 20,[483, 8, 449],⟨areaIndex (0,3,5),true,(338323/1000000)⟩⟩, .regular ⟨.polynomial 21,[485, 477, 20],⟨areaIndex (0,3,9),true,(182681/500000)⟩⟩,
   .regular ⟨.polynomial 22,[479, 478, 20],⟨areaIndex (0,8,9),true,(31899/100000)⟩⟩, .regular ⟨.polynomial 23,[6, 35, 455],⟨areaIndex (1,3,4),true,(369813/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(369813/1000000)⟩, ⟨areaIndex (0,8,9),true,(31899/100000)⟩, ⟨areaIndex (0,3,9),true,(182681/500000)⟩,
   ⟨areaIndex (0,3,5),true,(338323/1000000)⟩, ⟨areaIndex (2,3,5),true,(73839/100000)⟩, ⟨areaIndex (1,3,5),true,(715433/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(144853/1000000)⟩, ⟨areaIndex (1,3,8),true,(5839/40000)⟩, ⟨areaIndex (1,2,8),true,(18621/200000)⟩,
   ⟨areaIndex (5,7,8),true,(126579/1000000)⟩, ⟨areaIndex (2,5,8),true,(190319/500000)⟩, ⟨areaIndex (4,7,8),true,(48713/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 26,[37, 461, 21],⟨areaIndex (2,4,5),true,(324719/1000000)⟩⟩, .regular ⟨.polynomial 28,[462, 20, 448],⟨areaIndex (2,5,9),true,(328473/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[458, 453, 13],⟨areaIndex (3,4,7),true,(141713/500000)⟩⟩, .regular ⟨.polynomial 30,[456, 454, 12],⟨areaIndex (3,5,7),true,(312579/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[501, 9, 499, 52, 450],⟨areaIndex (1,2,5),true,(11657/125000)⟩⟩, .regular ⟨.polynomial 45,[0, 468, 478, 9, 439],⟨areaIndex (1,2,3),true,(5827/62500)⟩⟩,
   .regular ⟨.polynomial 1,[0, 32, 11, 469, 421],⟨areaIndex (1,3,9),true,(54739/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 458, 24, 460, 20],⟨areaIndex (2,3,8),true,(2381/15625)⟩⟩,
   .regular ⟨.polynomial 41,[503, 12, 11, 3, 447],⟨areaIndex (0,2,5),true,(20243/200000)⟩⟩, .regular ⟨.polynomial 46,[0, 462, 12, 19, 424],⟨areaIndex (0,5,8),true,(152361/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 6, 15, 471, 425],⟨areaIndex (1,5,7),true,(13187/125000)⟩⟩, .regular ⟨.polynomial 42,[43, 472, 8, 2, 499, 10, 426],⟨areaIndex (0,4,7),true,(95741/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(95741/1000000)⟩, ⟨areaIndex (1,5,7),true,(13187/125000)⟩, ⟨areaIndex (0,5,8),true,(152361/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(20243/200000)⟩, ⟨areaIndex (2,3,8),true,(2381/15625)⟩, ⟨areaIndex (1,3,9),true,(54739/500000)⟩,
   ⟨areaIndex (1,2,3),true,(5827/62500)⟩, ⟨areaIndex (1,2,5),true,(11657/125000)⟩, ⟨areaIndex (3,5,7),true,(312579/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(141713/500000)⟩, ⟨areaIndex (2,5,9),true,(328473/1000000)⟩, ⟨areaIndex (2,4,5),true,(324719/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 5,[12, 473, 9, 7, 481, 16, 37],⟨areaIndex (1,3,7),true,(208139/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 34, 17, 482, 8, 10, 452],⟨areaIndex (2,4,7),true,(107721/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 462, 12, 470, 477, 463, 446],⟨areaIndex (2,4,8),true,(132497/1000000)⟩⟩, .regular ⟨.polynomial 47,[502, 5, 468],⟨areaIndex (0,3,5),true,(338361/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[485, 5, 37],⟨areaIndex (1,4,5),true,(129/400)⟩⟩, .regular ⟨.polynomial 14,[3, 478, 38],⟨areaIndex (2,4,5),true,(12989/40000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (2,3,4),false,(27011/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[464, 488, 7, 33, 21, 12, 474],⟨areaIndex (3,7,9),true,(8969/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[465, 489, 8, 34, 21, 26, 468],⟨areaIndex (7,8,9),true,(133009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[39, 36, 502, 35, 507, 4, 470],⟨areaIndex (4,5,7),true,(62003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[463, 2, 502, 510, 519, 16, 495],⟨areaIndex (1,2,7),true,(93027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[461, 1, 12, 492, 31, 8, 33],⟨areaIndex (2,7,8),true,(138553/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(138553/1000000)⟩, ⟨areaIndex (1,2,7),true,(93027/1000000)⟩, ⟨areaIndex (4,5,7),true,(62003/500000)⟩,
   ⟨areaIndex (7,8,9),true,(133009/1000000)⟩, ⟨areaIndex (3,7,9),true,(8969/50000)⟩, ⟨areaIndex (2,3,4),false,(27011/40000)⟩,
   ⟨areaIndex (2,4,5),true,(12989/40000)⟩, ⟨areaIndex (1,4,5),true,(129/400)⟩, ⟨areaIndex (0,3,5),true,(338361/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(132497/1000000)⟩, ⟨areaIndex (2,4,7),true,(107721/1000000)⟩, ⟨areaIndex (1,3,7),true,(208139/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 480, 9, 16, 1, 11, 493],⟨areaIndex (1,7,8),true,(23119/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[440, 478, 35, 17, 16, 9],⟨areaIndex (0,5,8),true,(152377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[459, 474, 476, 482, 30, 8, 24],⟨areaIndex (2,5,8),true,(19033/50000)⟩⟩, .regular ⟨.polynomial 18,[2, 478],⟨areaIndex (1,3,5),true,(143089/200000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 479],⟨areaIndex (2,3,5),true,(738403/1000000)⟩⟩, .regular ⟨.polynomial 20,[516, 3, 482],⟨areaIndex (0,3,5),true,(338377/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[518, 510, 10],⟨areaIndex (0,3,9),true,(18269/50000)⟩⟩, .regular ⟨.polynomial 22,[512, 511, 10],⟨areaIndex (0,8,9),true,(319009/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[529, 4, 527, 26, 478],⟨areaIndex (1,2,5),true,(46629/500000)⟩⟩, .regular ⟨.polynomial 41,[528, 4, 3, 0, 472],⟨areaIndex (0,2,5),true,(50611/500000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 487, 4, 7, 449],⟨areaIndex (0,5,8),true,(19049/125000)⟩⟩, .regular ⟨.polynomial 47,[522, 0, 488],⟨areaIndex (0,3,5),true,(42299/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(42299/125000)⟩, ⟨areaIndex (0,5,8),true,(19049/125000)⟩, ⟨areaIndex (0,2,5),true,(50611/500000)⟩,
   ⟨areaIndex (1,2,5),true,(46629/500000)⟩, ⟨areaIndex (0,8,9),true,(319009/1000000)⟩, ⟨areaIndex (0,3,9),true,(18269/50000)⟩,
   ⟨areaIndex (0,3,5),true,(338377/1000000)⟩, ⟨areaIndex (2,3,5),true,(738403/1000000)⟩, ⟨areaIndex (1,3,5),true,(143089/200000)⟩,
   ⟨areaIndex (2,5,8),true,(19033/50000)⟩, ⟨areaIndex (0,5,8),true,(152377/1000000)⟩, ⟨areaIndex (1,7,8),true,(23119/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(42299/125000)⟩, ⟨areaIndex (0,3,9),true,(18269/50000)⟩, ⟨areaIndex (0,8,9),true,(319009/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(312579/1000000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmpStage1
