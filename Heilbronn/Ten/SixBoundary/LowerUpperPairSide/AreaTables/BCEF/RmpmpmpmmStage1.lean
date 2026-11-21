module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(4071/6250)), ((21139/200000),(201211/500000)), ((101043/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(549463/1000000)), ((73489/250000),(907/1000)), ((475161/1000000),(109963/125000)), ((71/100),(1)), ((119863/1000000),(131667/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,5),false,(379648460259/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(21428741/25000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(9427939501/12500000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(36549752257/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (379648460259/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (21428741/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428696600697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (9427939501/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36549752257/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 9 1 3 4 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 9 1 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 4 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 0 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,4,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (0,8,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,3,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,8) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 4 0 1 3 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 4 0 3 5 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 7 1 2 3 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[66, 40, 63, 44, 12],⟨areaIndex (1,2,5),true,(109131/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 33, 43, 34, 8],⟨areaIndex (2,5,9),true,(13453/125000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 30, 35, 32, 4],⟨areaIndex (2,3,7),true,(59587/500000)⟩⟩, .regular ⟨.polynomial 3,[62, 21, 55, 36, 13],⟨areaIndex (2,3,8),true,(6997/62500)⟩⟩,
   .regular ⟨.polynomial 4,[67, 37, 58, 3, 9],⟨areaIndex (0,2,5),true,(23983/250000)⟩⟩, .regular ⟨.polynomial 5,[46, 51, 27, 65, 44, 54, 14],⟨areaIndex (1,4,7),true,(21361/200000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 52, 25, 66, 45, 53, 15],⟨areaIndex (1,5,7),true,(115557/1000000)⟩⟩, .regular ⟨.polynomial 7,[65, 46, 37, 72, 64, 48, 14],⟨areaIndex (0,4,7),true,(106699/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 47, 36, 49, 38, 48, 15],⟨areaIndex (4,5,7),true,(82483/500000)⟩⟩, .regular ⟨.polynomial 9,[39, 46, 34, 50, 38, 48, 16],⟨areaIndex (4,7,9),true,(96213/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 48, 36, 50, 37, 49, 17],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 11,[24, 65, 56, 34, 60, 29, 11],⟨areaIndex (0,4,8),true,(19123/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(19123/200000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (4,7,9),true,(96213/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(82483/500000)⟩, ⟨areaIndex (0,4,7),true,(106699/1000000)⟩, ⟨areaIndex (1,5,7),true,(115557/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(21361/200000)⟩, ⟨areaIndex (0,2,5),true,(23983/250000)⟩, ⟨areaIndex (2,3,8),true,(6997/62500)⟩,
   ⟨areaIndex (2,3,7),true,(59587/500000)⟩, ⟨areaIndex (2,5,9),true,(13453/125000)⟩, ⟨areaIndex (1,2,5),true,(109131/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 25, 10, 33, 44, 27, 12],⟨areaIndex (2,4,8),true,(102197/1000000)⟩⟩, .regular ⟨.polynomial 13,[36, 37, 44, 29, 46, 26, 16],⟨areaIndex (5,8,9),true,(5783/50000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 6, 44],⟨areaIndex (0,2,4),true,(292699/1000000)⟩⟩, .regular ⟨.polynomial 15,[67, 3, 36],⟨areaIndex (0,3,4),true,(56323/200000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 55, 13],⟨areaIndex (1,2,3),true,(152587/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 4, 38],⟨areaIndex (2,3,4),true,(307149/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 46, 9],⟨areaIndex (2,4,5),true,(175483/500000)⟩⟩, .regular ⟨.polynomial 19,[47, 45, 8],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 37, 9],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 21,[39, 37, 7],⟨areaIndex (3,5,9),true,(15083/50000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(152587/500000)⟩⟩, .regular ⟨.polynomial 23,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(152587/500000)⟩, ⟨areaIndex (3,5,9),true,(15083/50000)⟩,
   ⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,5),true,(175483/500000)⟩,
   ⟨areaIndex (2,3,4),true,(307149/1000000)⟩, ⟨areaIndex (1,2,3),true,(152587/500000)⟩, ⟨areaIndex (0,3,4),true,(56323/200000)⟩,
   ⟨areaIndex (0,2,4),true,(292699/1000000)⟩, ⟨areaIndex (5,8,9),true,(5783/50000)⟩, ⟨areaIndex (2,4,8),true,(102197/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(692851/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,3,4),false,(324517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[38, 57, 19, 84, 78, 59, 47],⟨areaIndex (3,7,9),true,(2667/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[38, 46, 76, 80, 90, 67, 21],⟨areaIndex (1,7,8),true,(95383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[39, 47, 77, 81, 84, 61, 27],⟨areaIndex (2,8,9),true,(18909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[39, 2, 76, 83, 96, 13, 72],⟨areaIndex (1,2,7),true,(29517/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[38, 28, 70, 0, 95, 16, 15],⟨areaIndex (0,4,7),true,(160683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[39, 29, 71, 1, 95, 27, 86],⟨areaIndex (0,5,7),true,(31259/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[40, 30, 72, 2, 94, 89, 85],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[40, 64, 28, 3, 69, 4, 47],⟨areaIndex (7,8,9),true,(115507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 14, 63, 32, 101, 100, 98],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (7,8,9),true,(115507/1000000)⟩, ⟨areaIndex (0,7,8),true,(4717/40000)⟩,
   ⟨areaIndex (0,5,7),true,(31259/250000)⟩, ⟨areaIndex (0,4,7),true,(160683/1000000)⟩, ⟨areaIndex (1,2,7),true,(29517/250000)⟩,
   ⟨areaIndex (2,8,9),true,(18909/200000)⟩, ⟨areaIndex (1,7,8),true,(95383/1000000)⟩, ⟨areaIndex (3,7,9),true,(2667/20000)⟩,
   ⟨areaIndex (2,3,4),false,(324517/500000)⟩, ⟨areaIndex (2,4,5),false,(692851/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 54, 16, 32, 102, 101, 99],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 28, 65, 67, 19, 70],⟨areaIndex (2,3,7),true,(67191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 29, 66, 68, 11, 13],⟨areaIndex (3,4,7),false,(515871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 30, 67, 69, 15, 62],⟨areaIndex (3,5,7),false,(162757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 31, 68, 70, 72, 60, 18],⟨areaIndex (3,7,9),true,(72987/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 55, 58, 62, 95, 91, 8],⟨areaIndex (0,5,8),true,(132307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[43, 55, 58, 63, 4, 72, 67],⟨areaIndex (2,7,8),true,(19709/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 32, 60, 61, 76, 5],⟨areaIndex (2,3,8),true,(23667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 33, 61, 62, 76, 42, 69],⟨areaIndex (2,8,9),true,(95089/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 62],⟨areaIndex (2,3,5),true,(139679/200000)⟩⟩,
   .regular ⟨.polynomial 26,[103, 14, 76],⟨areaIndex (0,2,4),true,(346683/1000000)⟩⟩, .regular ⟨.polynomial 27,[99, 5, 65],⟨areaIndex (0,3,5),true,(318307/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(318307/1000000)⟩, ⟨areaIndex (0,2,4),true,(346683/1000000)⟩, ⟨areaIndex (2,3,5),true,(139679/200000)⟩,
   ⟨areaIndex (2,8,9),true,(95089/1000000)⟩, ⟨areaIndex (2,3,8),true,(23667/200000)⟩, ⟨areaIndex (2,7,8),true,(19709/200000)⟩,
   ⟨areaIndex (0,5,8),true,(132307/1000000)⟩, ⟨areaIndex (3,7,9),true,(72987/500000)⟩, ⟨areaIndex (3,5,7),false,(162757/250000)⟩,
   ⟨areaIndex (3,4,7),false,(515871/1000000)⟩, ⟨areaIndex (2,3,7),true,(67191/500000)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[16, 94, 38],⟨areaIndex (0,4,9),true,(43737/125000)⟩⟩, .regular ⟨.polynomial 29,[15, 95, 14],⟨areaIndex (0,8,9),true,(10201/31250)⟩⟩,
   .regular ⟨.polynomial 30,[89, 86, 9],⟨areaIndex (1,3,9),true,(165987/500000)⟩⟩, .regular ⟨.polynomial 31,[22, 87, 16],⟨areaIndex (1,8,9),true,(30389/100000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 39, 73],⟨areaIndex (2,3,4),true,(78383/250000)⟩⟩, .regular ⟨.polynomial 33,[81, 10, 42],⟨areaIndex (2,5,8),true,(32261/100000)⟩⟩,
   .regular ⟨.polynomial 1,[31, 86, 96, 8, 61],⟨areaIndex (2,5,9),true,(33621/250000)⟩⟩, .regular ⟨.polynomial 2,[2, 83, 9, 85, 29],⟨areaIndex (2,3,7),true,(33957/250000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 73, 0, 74, 16],⟨areaIndex (2,3,8),true,(119169/1000000)⟩⟩, .regular ⟨.polynomial 8,[38, 96, 85, 98, 87, 97, 64],⟨areaIndex (4,5,7),true,(17461/100000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 96, 15, 98, 4, 97, 65],⟨areaIndex (5,7,8),true,(17719/125000)⟩⟩, .regular ⟨.polynomial 35,[124, 89, 98, 12, 23, 6, 65],⟨areaIndex (0,3,7),true,(12863/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(12863/125000)⟩, ⟨areaIndex (5,7,8),true,(17719/125000)⟩, ⟨areaIndex (4,5,7),true,(17461/100000)⟩,
   ⟨areaIndex (2,3,8),true,(119169/1000000)⟩, ⟨areaIndex (2,3,7),true,(33957/250000)⟩, ⟨areaIndex (2,5,9),true,(33621/250000)⟩,
   ⟨areaIndex (2,5,8),true,(32261/100000)⟩, ⟨areaIndex (2,3,4),true,(78383/250000)⟩, ⟨areaIndex (1,8,9),true,(30389/100000)⟩,
   ⟨areaIndex (1,3,9),true,(165987/500000)⟩, ⟨areaIndex (0,8,9),true,(10201/31250)⟩, ⟨areaIndex (0,4,9),true,(43737/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[12, 47, 78, 13, 112, 41, 33],⟨areaIndex (0,5,8),true,(75043/500000)⟩⟩, .regular ⟨.polynomial 37,[102, 89, 83, 38, 100, 42, 37],⟨areaIndex (1,4,7),true,(20667/125000)⟩⟩,
   .regular ⟨.polynomial 11,[75, 14, 12, 85, 13, 80, 62],⟨areaIndex (0,4,8),true,(56811/500000)⟩⟩, .regular ⟨.polynomial 38,[95, 1, 12, 93, 105, 85, 70],⟨areaIndex (4,7,9),true,(10403/100000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 77, 9, 85, 96, 79, 64],⟨areaIndex (2,4,8),true,(13221/125000)⟩⟩, .regular ⟨.polynomial 13,[88, 20, 46, 81, 19, 78, 38],⟨areaIndex (5,8,9),true,(40997/250000)⟩⟩,
   .regular ⟨.polynomial 15,[118, 3, 87],⟨areaIndex (0,3,4),true,(149811/500000)⟩⟩, .regular ⟨.polynomial 39,[119, 6, 85],⟨areaIndex (0,3,5),true,(168043/500000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 107, 12],⟨areaIndex (1,2,3),true,(21681/62500)⟩⟩, .regular ⟨.polynomial 17,[12, 4, 90],⟨areaIndex (2,3,4),true,(317937/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[100, 98, 12],⟨areaIndex (2,4,5),true,(36061/100000)⟩⟩, .regular ⟨.polynomial 19,[99, 28, 12],⟨areaIndex (2,5,8),true,(333297/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(333297/1000000)⟩, ⟨areaIndex (2,4,5),true,(36061/100000)⟩, ⟨areaIndex (2,3,4),true,(317937/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21681/62500)⟩, ⟨areaIndex (0,3,5),true,(168043/500000)⟩, ⟨areaIndex (0,3,4),true,(149811/500000)⟩,
   ⟨areaIndex (5,8,9),true,(40997/250000)⟩, ⟨areaIndex (2,4,8),true,(13221/125000)⟩, ⟨areaIndex (4,7,9),true,(10403/100000)⟩,
   ⟨areaIndex (0,4,8),true,(56811/500000)⟩, ⟨areaIndex (1,4,7),true,(20667/125000)⟩, ⟨areaIndex (0,5,8),true,(75043/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[90, 88, 6],⟨areaIndex (3,5,9),true,(87497/250000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(21681/62500)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(682063/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(63939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[86, 94, 15, 128, 131, 108, 21],⟨areaIndex (2,8,9),true,(97383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[86, 36, 123, 17, 143, 8, 119],⟨areaIndex (1,2,7),true,(122997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[85, 22, 117, 0, 142, 31, 11],⟨areaIndex (0,4,7),true,(86179/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[85, 109, 17, 1, 28, 111, 99],⟨areaIndex (3,7,9),true,(15113/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[86, 110, 18, 2, 28, 3, 93],⟨areaIndex (7,8,9),true,(29803/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[85, 1, 117, 120, 44, 133, 31],⟨areaIndex (0,7,8),true,(8107/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[58, 100, 10, 25, 148, 147, 145],⟨areaIndex (0,1,8),true,(24351/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 25, 111, 113, 13, 37],⟨areaIndex (2,3,7),true,(138577/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(138577/1000000)⟩, ⟨areaIndex (0,1,8),true,(24351/200000)⟩, ⟨areaIndex (0,7,8),true,(8107/62500)⟩,
   ⟨areaIndex (7,8,9),true,(29803/250000)⟩, ⟨areaIndex (3,7,9),true,(15113/100000)⟩, ⟨areaIndex (0,4,7),true,(86179/500000)⟩,
   ⟨areaIndex (1,2,7),true,(122997/1000000)⟩, ⟨areaIndex (2,8,9),true,(97383/1000000)⟩, ⟨areaIndex (2,3,4),false,(63939/100000)⟩,
   ⟨areaIndex (2,4,5),false,(682063/1000000)⟩, ⟨areaIndex (1,2,5),true,(21681/62500)⟩, ⟨areaIndex (3,5,9),true,(87497/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 26, 112, 114, 60, 107],⟨areaIndex (3,5,7),false,(646979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 27, 113, 115, 117, 105, 12],⟨areaIndex (3,7,9),true,(153401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[87, 99, 102, 107, 2, 116, 111],⟨areaIndex (2,7,8),true,(99107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 28, 104, 105, 41, 3],⟨areaIndex (2,3,8),true,(12031/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 29, 105, 106, 120, 33, 113],⟨areaIndex (2,8,9),true,(98963/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 106],⟨areaIndex (2,3,5),true,(698957/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[147, 11, 120],⟨areaIndex (0,2,4),true,(179179/500000)⟩⟩, .regular ⟨.polynomial 28,[12, 137, 27],⟨areaIndex (0,4,9),true,(92347/250000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 138, 11],⟨areaIndex (0,8,9),true,(85481/250000)⟩⟩, .regular ⟨.polynomial 30,[132, 129, 7],⟨areaIndex (1,3,9),true,(339401/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 29, 115],⟨areaIndex (2,3,4),true,(159539/500000)⟩⟩, .regular ⟨.polynomial 33,[123, 8, 36],⟨areaIndex (2,5,8),true,(333859/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(333859/1000000)⟩, ⟨areaIndex (2,3,4),true,(159539/500000)⟩, ⟨areaIndex (1,3,9),true,(339401/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(85481/250000)⟩, ⟨areaIndex (0,4,9),true,(92347/250000)⟩, ⟨areaIndex (0,2,4),true,(179179/500000)⟩,
   ⟨areaIndex (2,3,5),true,(698957/1000000)⟩, ⟨areaIndex (2,8,9),true,(98963/1000000)⟩, ⟨areaIndex (2,3,8),true,(12031/100000)⟩,
   ⟨areaIndex (2,7,8),true,(99107/1000000)⟩, ⟨areaIndex (3,7,9),true,(153401/1000000)⟩, ⟨areaIndex (3,5,7),false,(646979/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 1,[22, 128, 138, 6, 103],⟨areaIndex (2,5,9),true,(2803/20000)⟩⟩, .regular ⟨.polynomial 2,[2, 125, 7, 127, 22],⟨areaIndex (2,3,7),true,(13881/100000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 115, 0, 116, 13],⟨areaIndex (2,3,8),true,(15053/125000)⟩⟩, .regular ⟨.polynomial 8,[28, 138, 127, 140, 129, 139, 106],⟨areaIndex (4,5,7),true,(175903/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[128, 138, 13, 140, 4, 139, 107],⟨areaIndex (5,7,8),true,(23/160)⟩⟩, .regular ⟨.polynomial 36,[33, 36, 119, 10, 153, 30, 25],⟨areaIndex (0,5,8),true,(16017/100000)⟩⟩,
   .regular ⟨.polynomial 37,[143, 130, 124, 28, 141, 31, 78],⟨areaIndex (1,4,7),true,(89579/500000)⟩⟩, .regular ⟨.polynomial 11,[116, 35, 10, 126, 11, 121, 103],⟨areaIndex (0,4,8),true,(2393/20000)⟩⟩,
   .regular ⟨.polynomial 38,[136, 1, 10, 134, 146, 126, 111],⟨areaIndex (4,7,9),true,(106877/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 118, 8, 126, 137, 120, 105],⟨areaIndex (2,4,8),true,(106479/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[129, 17, 35, 122, 16, 119, 30],⟨areaIndex (5,8,9),true,(168509/1000000)⟩⟩, .regular ⟨.polynomial 15,[159, 3, 128],⟨areaIndex (0,3,4),true,(6113/20000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(6113/20000)⟩, ⟨areaIndex (5,8,9),true,(168509/1000000)⟩, ⟨areaIndex (2,4,8),true,(106479/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(106877/1000000)⟩, ⟨areaIndex (0,4,8),true,(2393/20000)⟩, ⟨areaIndex (1,4,7),true,(89579/500000)⟩,
   ⟨areaIndex (0,5,8),true,(16017/100000)⟩, ⟨areaIndex (5,7,8),true,(23/160)⟩, ⟨areaIndex (4,5,7),true,(175903/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(15053/125000)⟩, ⟨areaIndex (2,3,7),true,(13881/100000)⟩, ⟨areaIndex (2,5,9),true,(2803/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[160, 6, 126],⟨areaIndex (0,3,5),true,(34617/100000)⟩⟩, .regular ⟨.polynomial 16,[31, 148, 11],⟨areaIndex (1,2,3),true,(354807/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[32, 7, 140],⟨areaIndex (1,2,4),true,(79031/200000)⟩⟩, .regular ⟨.polynomial 17,[12, 5, 132],⟨areaIndex (2,3,4),true,(319903/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[142, 140, 12],⟨areaIndex (2,4,5),true,(361903/1000000)⟩⟩, .regular ⟨.polynomial 19,[141, 26, 12],⟨areaIndex (2,5,8),true,(335857/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[132, 130, 7],⟨areaIndex (3,5,9),true,(354509/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(354807/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(680097/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(638097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[129, 148, 39, 175, 25, 29, 131],⟨areaIndex (7,8,9),true,(121199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[127, 14, 165, 40, 185, 8, 161],⟨areaIndex (1,2,7),true,(124927/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124927/1000000)⟩, ⟨areaIndex (7,8,9),true,(121199/1000000)⟩, ⟨areaIndex (2,3,4),false,(638097/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(680097/1000000)⟩, ⟨areaIndex (1,2,5),true,(354807/1000000)⟩, ⟨areaIndex (3,5,9),true,(354509/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(335857/1000000)⟩, ⟨areaIndex (2,4,5),true,(361903/1000000)⟩, ⟨areaIndex (2,3,4),true,(319903/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(79031/200000)⟩, ⟨areaIndex (1,2,3),true,(354807/1000000)⟩, ⟨areaIndex (0,3,5),true,(34617/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[127, 22, 159, 0, 184, 29, 12],⟨areaIndex (0,4,7),true,(175547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[125, 35, 157, 160, 38, 173, 28],⟨areaIndex (0,7,8),true,(16519/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[98, 140, 8, 23, 188, 187, 185],⟨areaIndex (0,1,8),true,(15247/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 23, 151, 153, 11, 33],⟨areaIndex (2,3,7),true,(34831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 24, 152, 154, 100, 147],⟨areaIndex (3,5,7),false,(646227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 25, 153, 155, 157, 145, 10],⟨areaIndex (3,7,9),true,(77097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[127, 139, 142, 147, 2, 156, 151],⟨areaIndex (2,7,8),true,(99207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 26, 144, 145, 37, 3],⟨areaIndex (2,3,8),true,(60319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 27, 145, 146, 160, 31, 153],⟨areaIndex (2,8,9),true,(19957/200000)⟩⟩, .regular ⟨.polynomial 25,[2, 146],⟨areaIndex (2,3,5),true,(699057/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[187, 9, 160],⟨areaIndex (0,2,4),true,(361547/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 177, 26],⟨areaIndex (0,4,9),true,(5866/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(5866/15625)⟩, ⟨areaIndex (0,2,4),true,(361547/1000000)⟩, ⟨areaIndex (2,3,5),true,(699057/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(19957/200000)⟩, ⟨areaIndex (2,3,8),true,(60319/500000)⟩, ⟨areaIndex (2,7,8),true,(99207/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(77097/500000)⟩, ⟨areaIndex (3,5,7),false,(646227/1000000)⟩, ⟨areaIndex (2,3,7),true,(34831/250000)⟩,
   ⟨areaIndex (0,1,8),true,(15247/125000)⟩, ⟨areaIndex (0,7,8),true,(16519/125000)⟩, ⟨areaIndex (0,4,7),true,(175547/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[10, 178, 13],⟨areaIndex (0,8,9),true,(346351/1000000)⟩⟩, .regular ⟨.polynomial 30,[172, 169, 7],⟨areaIndex (1,3,9),true,(170097/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 28, 155],⟨areaIndex (2,3,4),true,(320117/1000000)⟩⟩, .regular ⟨.polynomial 33,[163, 8, 34],⟨areaIndex (2,5,8),true,(335957/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 168, 178, 6, 143],⟨areaIndex (2,5,9),true,(141223/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 165, 7, 167, 20],⟨areaIndex (2,3,7),true,(139367/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 155, 0, 156, 13],⟨areaIndex (2,3,8),true,(120659/1000000)⟩⟩, .regular ⟨.polynomial 8,[26, 178, 167, 180, 169, 179, 146],⟨areaIndex (4,5,7),true,(44019/250000)⟩⟩,
   .regular ⟨.polynomial 10,[168, 178, 13, 180, 4, 179, 147],⟨areaIndex (5,7,8),true,(72059/500000)⟩⟩, .regular ⟨.polynomial 36,[32, 35, 159, 10, 193, 28, 23],⟨areaIndex (0,5,8),true,(32641/200000)⟩⟩,
   .regular ⟨.polynomial 37,[183, 170, 164, 26, 181, 29, 118],⟨areaIndex (1,4,7),true,(45431/250000)⟩⟩, .regular ⟨.polynomial 11,[156, 34, 10, 166, 11, 161, 143],⟨areaIndex (0,4,8),true,(121997/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(121997/1000000)⟩, ⟨areaIndex (1,4,7),true,(45431/250000)⟩, ⟨areaIndex (0,5,8),true,(32641/200000)⟩,
   ⟨areaIndex (5,7,8),true,(72059/500000)⟩, ⟨areaIndex (4,5,7),true,(44019/250000)⟩, ⟨areaIndex (2,3,8),true,(120659/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(139367/1000000)⟩, ⟨areaIndex (2,5,9),true,(141223/1000000)⟩, ⟨areaIndex (2,5,8),true,(335957/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(320117/1000000)⟩, ⟨areaIndex (1,3,9),true,(170097/500000)⟩, ⟨areaIndex (0,8,9),true,(346351/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[176, 1, 10, 174, 186, 166, 151],⟨areaIndex (4,7,9),true,(107327/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 158, 8, 166, 177, 160, 145],⟨areaIndex (2,4,8),true,(106613/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[169, 17, 33, 162, 16, 159, 28],⟨areaIndex (5,8,9),true,(169173/1000000)⟩⟩, .regular ⟨.polynomial 15,[199, 3, 168],⟨areaIndex (0,3,4),true,(307997/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[200, 6, 166],⟨areaIndex (0,3,5),true,(69841/200000)⟩⟩, .regular ⟨.polynomial 16,[29, 188, 11],⟨areaIndex (1,2,3),true,(178647/500000)⟩⟩,
   .regular ⟨.polynomial 40,[30, 7, 180],⟨areaIndex (1,2,4),true,(399651/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 5, 172],⟨areaIndex (2,3,4),true,(20017/62500)⟩⟩,
   .regular ⟨.polynomial 18,[182, 180, 12],⟨areaIndex (2,4,5),true,(90519/250000)⟩⟩, .regular ⟨.polynomial 19,[181, 26, 12],⟨areaIndex (2,5,8),true,(13453/40000)⟩⟩,
   .regular ⟨.polynomial 21,[172, 170, 7],⟨areaIndex (3,5,9),true,(355173/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(178647/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(178647/500000)⟩, ⟨areaIndex (3,5,9),true,(355173/1000000)⟩, ⟨areaIndex (2,5,8),true,(13453/40000)⟩,
   ⟨areaIndex (2,4,5),true,(90519/250000)⟩, ⟨areaIndex (2,3,4),true,(20017/62500)⟩, ⟨areaIndex (1,2,4),true,(399651/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(178647/500000)⟩, ⟨areaIndex (0,3,5),true,(69841/200000)⟩, ⟨areaIndex (0,3,4),true,(307997/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(169173/1000000)⟩, ⟨areaIndex (2,4,8),true,(106613/1000000)⟩, ⟨areaIndex (4,7,9),true,(107327/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(42483/62500)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(159481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[169, 188, 37, 215, 25, 29, 171],⟨areaIndex (7,8,9),true,(121869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[167, 14, 205, 38, 225, 8, 201],⟨areaIndex (1,2,7),true,(62701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[167, 22, 199, 0, 224, 29, 12],⟨areaIndex (0,4,7),true,(35307/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[165, 35, 197, 200, 38, 213, 28],⟨areaIndex (0,7,8),true,(66409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[138, 180, 8, 23, 228, 227, 225],⟨areaIndex (0,1,8),true,(3813/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 23, 191, 193, 11, 33],⟨areaIndex (2,3,7),true,(17433/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 24, 192, 194, 140, 187],⟨areaIndex (3,5,7),false,(323043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 25, 193, 195, 197, 185, 10],⟨areaIndex (3,7,9),true,(77159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[167, 179, 182, 187, 2, 196, 191],⟨areaIndex (2,7,8),true,(49613/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 26, 184, 185, 37, 3],⟨areaIndex (2,3,8),true,(120699/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(120699/1000000)⟩, ⟨areaIndex (2,7,8),true,(49613/500000)⟩, ⟨areaIndex (3,7,9),true,(77159/500000)⟩,
   ⟨areaIndex (3,5,7),false,(323043/500000)⟩, ⟨areaIndex (2,3,7),true,(17433/125000)⟩, ⟨areaIndex (0,1,8),true,(3813/31250)⟩,
   ⟨areaIndex (0,7,8),true,(66409/500000)⟩, ⟨areaIndex (0,4,7),true,(35307/200000)⟩, ⟨areaIndex (1,2,7),true,(62701/500000)⟩,
   ⟨areaIndex (7,8,9),true,(121869/1000000)⟩, ⟨areaIndex (2,3,4),false,(159481/250000)⟩, ⟨areaIndex (2,4,5),false,(42483/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 27, 185, 186, 200, 31, 193],⟨areaIndex (2,8,9),true,(99941/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 186],⟨areaIndex (2,3,5),true,(174769/250000)⟩⟩,
   .regular ⟨.polynomial 26,[227, 9, 200],⟨areaIndex (0,2,4),true,(72507/200000)⟩⟩, .regular ⟨.polynomial 28,[10, 217, 26],⟨areaIndex (0,4,9),true,(188431/500000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 218, 13],⟨areaIndex (0,8,9),true,(347687/1000000)⟩⟩, .regular ⟨.polynomial 30,[212, 209, 7],⟨areaIndex (1,3,9),true,(170159/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 28, 195],⟨areaIndex (2,3,4),true,(40039/125000)⟩⟩, .regular ⟨.polynomial 33,[203, 8, 34],⟨areaIndex (2,5,8),true,(42043/125000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 208, 218, 6, 183],⟨areaIndex (2,5,9),true,(141559/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 205, 7, 207, 20],⟨areaIndex (2,3,7),true,(8717/62500)⟩⟩,
   .regular ⟨.polynomial 34,[8, 195, 0, 196, 13],⟨areaIndex (2,3,8),true,(120703/1000000)⟩⟩, .regular ⟨.polynomial 8,[26, 218, 207, 220, 209, 219, 186],⟨areaIndex (4,5,7),true,(176099/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(176099/1000000)⟩, ⟨areaIndex (2,3,8),true,(120703/1000000)⟩, ⟨areaIndex (2,3,7),true,(8717/62500)⟩,
   ⟨areaIndex (2,5,9),true,(141559/1000000)⟩, ⟨areaIndex (2,5,8),true,(42043/125000)⟩, ⟨areaIndex (2,3,4),true,(40039/125000)⟩,
   ⟨areaIndex (1,3,9),true,(170159/500000)⟩, ⟨areaIndex (0,8,9),true,(347687/1000000)⟩, ⟨areaIndex (0,4,9),true,(188431/500000)⟩,
   ⟨areaIndex (0,2,4),true,(72507/200000)⟩, ⟨areaIndex (2,3,5),true,(174769/250000)⟩, ⟨areaIndex (2,8,9),true,(99941/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 10,[208, 218, 13, 220, 4, 219, 187],⟨areaIndex (5,7,8),true,(144187/1000000)⟩⟩, .regular ⟨.polynomial 36,[32, 35, 199, 10, 233, 28, 23],⟨areaIndex (0,5,8),true,(81999/500000)⟩⟩,
   .regular ⟨.polynomial 37,[223, 210, 204, 26, 221, 29, 158],⟨areaIndex (1,4,7),true,(182507/1000000)⟩⟩, .regular ⟨.polynomial 11,[196, 34, 10, 206, 11, 201, 183],⟨areaIndex (0,4,8),true,(6133/50000)⟩⟩,
   .regular ⟨.polynomial 38,[216, 1, 10, 214, 226, 206, 191],⟨areaIndex (4,7,9),true,(107449/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 198, 8, 206, 217, 200, 185],⟨areaIndex (2,4,8),true,(53327/500000)⟩⟩,
   .regular ⟨.polynomial 13,[209, 17, 33, 202, 16, 199, 28],⟨areaIndex (5,8,9),true,(16927/100000)⟩⟩, .regular ⟨.polynomial 15,[239, 3, 208],⟨areaIndex (0,3,4),true,(15433/50000)⟩⟩,
   .regular ⟨.polynomial 39,[240, 6, 206],⟨areaIndex (0,3,5),true,(174999/500000)⟩⟩, .regular ⟨.polynomial 16,[29, 228, 11],⟨areaIndex (1,2,3),true,(178937/500000)⟩⟩,
   .regular ⟨.polynomial 40,[30, 7, 220],⟨areaIndex (1,2,4),true,(400909/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 5, 212],⟨areaIndex (2,3,4),true,(320357/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(320357/1000000)⟩, ⟨areaIndex (1,2,4),true,(400909/1000000)⟩, ⟨areaIndex (1,2,3),true,(178937/500000)⟩,
   ⟨areaIndex (0,3,5),true,(174999/500000)⟩, ⟨areaIndex (0,3,4),true,(15433/50000)⟩, ⟨areaIndex (5,8,9),true,(16927/100000)⟩,
   ⟨areaIndex (2,4,8),true,(53327/500000)⟩, ⟨areaIndex (4,7,9),true,(107449/1000000)⟩, ⟨areaIndex (0,4,8),true,(6133/50000)⟩,
   ⟨areaIndex (1,4,7),true,(182507/1000000)⟩, ⟨areaIndex (0,5,8),true,(81999/500000)⟩, ⟨areaIndex (5,7,8),true,(144187/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 18,[222, 220, 12],⟨areaIndex (2,4,5),true,(362099/1000000)⟩⟩, .regular ⟨.polynomial 19,[221, 26, 12],⟨areaIndex (2,5,8),true,(336413/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[212, 210, 7],⟨areaIndex (3,5,9),true,(35527/100000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(178937/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(679643/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(637901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[209, 228, 37, 255, 25, 29, 211],⟨areaIndex (7,8,9),true,(61027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[207, 14, 245, 38, 265, 8, 241],⟨areaIndex (1,2,7),true,(25107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[207, 22, 239, 0, 264, 29, 12],⟨areaIndex (0,4,7),true,(88413/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[205, 35, 237, 240, 38, 253, 28],⟨areaIndex (0,7,8),true,(8313/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[178, 220, 8, 23, 268, 267, 265],⟨areaIndex (0,1,8),true,(15253/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 23, 231, 233, 11, 33],⟨areaIndex (2,3,7),true,(27899/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(27899/200000)⟩, ⟨areaIndex (0,1,8),true,(15253/125000)⟩, ⟨areaIndex (0,7,8),true,(8313/62500)⟩,
   ⟨areaIndex (0,4,7),true,(88413/500000)⟩, ⟨areaIndex (1,2,7),true,(25107/200000)⟩, ⟨areaIndex (7,8,9),true,(61027/500000)⟩,
   ⟨areaIndex (2,3,4),false,(637901/1000000)⟩, ⟨areaIndex (2,4,5),false,(679643/1000000)⟩, ⟨areaIndex (1,2,5),true,(178937/500000)⟩,
   ⟨areaIndex (3,5,9),true,(35527/100000)⟩, ⟨areaIndex (2,5,8),true,(336413/1000000)⟩, ⟨areaIndex (2,4,5),true,(362099/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 24, 232, 234, 180, 227],⟨areaIndex (3,5,7),false,(646053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 25, 233, 235, 237, 225, 10],⟨areaIndex (3,7,9),true,(154339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[207, 219, 222, 227, 2, 236, 231],⟨areaIndex (2,7,8),true,(9923/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 26, 224, 225, 37, 3],⟨areaIndex (2,3,8),true,(120713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 27, 225, 226, 240, 31, 233],⟨areaIndex (2,8,9),true,(9999/100000)⟩⟩, .regular ⟨.polynomial 25,[2, 226],⟨areaIndex (2,3,5),true,(17477/25000)⟩⟩,
   .regular ⟨.polynomial 26,[267, 9, 240],⟨areaIndex (0,2,4),true,(181413/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 257, 26],⟨areaIndex (0,4,9),true,(15091/40000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 258, 13],⟨areaIndex (0,8,9),true,(174031/500000)⟩⟩, .regular ⟨.polynomial 30,[252, 249, 7],⟨areaIndex (1,3,9),true,(340339/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 28, 235],⟨areaIndex (2,3,4),true,(320367/1000000)⟩⟩, .regular ⟨.polynomial 33,[243, 8, 34],⟨areaIndex (2,5,8),true,(336417/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(336417/1000000)⟩, ⟨areaIndex (2,3,4),true,(320367/1000000)⟩, ⟨areaIndex (1,3,9),true,(340339/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(174031/500000)⟩, ⟨areaIndex (0,4,9),true,(15091/40000)⟩, ⟨areaIndex (0,2,4),true,(181413/500000)⟩,
   ⟨areaIndex (2,3,5),true,(17477/25000)⟩, ⟨areaIndex (2,8,9),true,(9999/100000)⟩, ⟨areaIndex (2,3,8),true,(120713/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(9923/100000)⟩, ⟨areaIndex (3,7,9),true,(154339/1000000)⟩, ⟨areaIndex (3,5,7),false,(646053/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 1,[20, 248, 258, 6, 223],⟨areaIndex (2,5,9),true,(141637/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 245, 7, 247, 20],⟨areaIndex (2,3,7),true,(139497/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 235, 0, 236, 13],⟨areaIndex (2,3,8),true,(60357/500000)⟩⟩, .regular ⟨.polynomial 8,[26, 258, 247, 260, 249, 259, 226],⟨areaIndex (4,5,7),true,(88051/500000)⟩⟩,
   .regular ⟨.polynomial 10,[248, 258, 13, 260, 4, 259, 227],⟨areaIndex (5,7,8),true,(721/5000)⟩⟩, .regular ⟨.polynomial 36,[32, 35, 239, 10, 273, 28, 23],⟨areaIndex (0,5,8),true,(32841/200000)⟩⟩,
   .regular ⟨.polynomial 37,[263, 250, 244, 26, 261, 29, 198],⟨areaIndex (1,4,7),true,(5709/31250)⟩⟩, .regular ⟨.polynomial 11,[236, 34, 10, 246, 11, 241, 223],⟨areaIndex (0,4,8),true,(122841/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[256, 1, 10, 254, 266, 246, 231],⟨areaIndex (4,7,9),true,(26869/250000)⟩⟩, .regular ⟨.polynomial 12,[15, 238, 8, 246, 257, 240, 225],⟨areaIndex (2,4,8),true,(106663/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[249, 17, 33, 242, 16, 239, 28],⟨areaIndex (5,8,9),true,(169287/1000000)⟩⟩, .regular ⟨.polynomial 15,[279, 3, 248],⟨areaIndex (0,3,4),true,(308841/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(308841/1000000)⟩, ⟨areaIndex (5,8,9),true,(169287/1000000)⟩, ⟨areaIndex (2,4,8),true,(106663/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(26869/250000)⟩, ⟨areaIndex (0,4,8),true,(122841/1000000)⟩, ⟨areaIndex (1,4,7),true,(5709/31250)⟩,
   ⟨areaIndex (0,5,8),true,(32841/200000)⟩, ⟨areaIndex (5,7,8),true,(721/5000)⟩, ⟨areaIndex (4,5,7),true,(88051/500000)⟩,
   ⟨areaIndex (2,3,8),true,(60357/500000)⟩, ⟨areaIndex (2,3,7),true,(139497/1000000)⟩, ⟨areaIndex (2,5,9),true,(141637/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[280, 6, 246],⟨areaIndex (0,3,5),true,(70041/200000)⟩⟩, .regular ⟨.polynomial 16,[29, 268, 11],⟨areaIndex (1,2,3),true,(22377/62500)⟩⟩,
   .regular ⟨.polynomial 40,[30, 7, 260],⟨areaIndex (1,2,4),true,(401223/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 5, 252],⟨areaIndex (2,3,4),true,(320377/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[262, 260, 12],⟨areaIndex (2,4,5),true,(181051/500000)⟩⟩, .regular ⟨.polynomial 19,[261, 26, 12],⟨areaIndex (2,5,8),true,(33643/100000)⟩⟩,
   .regular ⟨.polynomial 21,[252, 250, 7],⟨areaIndex (3,5,9),true,(355287/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(22377/62500)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(679623/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(318949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[249, 268, 37, 295, 25, 29, 251],⟨areaIndex (7,8,9),true,(122107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[247, 14, 285, 38, 305, 8, 281],⟨areaIndex (1,2,7),true,(1962/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(1962/15625)⟩, ⟨areaIndex (7,8,9),true,(122107/1000000)⟩, ⟨areaIndex (2,3,4),false,(318949/500000)⟩,
   ⟨areaIndex (2,4,5),false,(679623/1000000)⟩, ⟨areaIndex (1,2,5),true,(22377/62500)⟩, ⟨areaIndex (3,5,9),true,(355287/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(33643/100000)⟩, ⟨areaIndex (2,4,5),true,(181051/500000)⟩, ⟨areaIndex (2,3,4),true,(320377/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(401223/1000000)⟩, ⟨areaIndex (1,2,3),true,(22377/62500)⟩, ⟨areaIndex (0,3,5),true,(70041/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[247, 22, 279, 0, 304, 29, 12],⟨areaIndex (0,4,7),true,(176907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[245, 35, 277, 280, 38, 293, 28],⟨areaIndex (0,7,8),true,(6653/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[218, 260, 8, 23, 308, 307, 305],⟨areaIndex (0,1,8),true,(4881/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 23, 271, 273, 11, 33],⟨areaIndex (2,3,7),true,(139503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 24, 272, 274, 220, 267],⟨areaIndex (3,5,7),false,(323023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 25, 273, 275, 277, 265, 10],⟨areaIndex (3,7,9),true,(154343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[247, 259, 262, 267, 2, 276, 271],⟨areaIndex (2,7,8),true,(99231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 26, 264, 265, 37, 3],⟨areaIndex (2,3,8),true,(30179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 27, 265, 266, 280, 31, 273],⟨areaIndex (2,8,9),true,(100001/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 266],⟨areaIndex (2,3,5),true,(699081/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[307, 9, 280],⟨areaIndex (0,2,4),true,(362907/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 297, 26],⟨areaIndex (0,4,9),true,(377383/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(377383/1000000)⟩, ⟨areaIndex (0,2,4),true,(362907/1000000)⟩, ⟨areaIndex (2,3,5),true,(699081/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(100001/1000000)⟩, ⟨areaIndex (2,3,8),true,(30179/250000)⟩, ⟨areaIndex (2,7,8),true,(99231/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(154343/1000000)⟩, ⟨areaIndex (3,5,7),false,(323023/500000)⟩, ⟨areaIndex (2,3,7),true,(139503/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4881/40000)⟩, ⟨areaIndex (0,7,8),true,(6653/50000)⟩, ⟨areaIndex (0,4,7),true,(176907/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[10, 298, 13],⟨areaIndex (0,8,9),true,(348167/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 292, 9],⟨areaIndex (1,2,3),true,(358071/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[293, 290, 8],⟨areaIndex (1,3,9),true,(340343/1000000)⟩⟩, .regular ⟨.polynomial 33,[283, 8, 34],⟨areaIndex (2,5,8),true,(336431/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 288, 298, 6, 263],⟨areaIndex (2,5,9),true,(141659/1000000)⟩⟩, .regular ⟨.polynomial 8,[24, 296, 285, 298, 287, 297, 264],⟨areaIndex (4,5,7),true,(176103/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[286, 296, 11, 298, 2, 297, 265],⟨areaIndex (5,7,8),true,(144203/1000000)⟩⟩, .regular ⟨.polynomial 36,[30, 33, 277, 8, 311, 26, 21],⟨areaIndex (0,5,8),true,(164257/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[301, 288, 282, 24, 299, 27, 236],⟨areaIndex (1,4,7),true,(182737/1000000)⟩⟩, .regular ⟨.polynomial 11,[274, 32, 8, 284, 9, 279, 261],⟨areaIndex (0,4,8),true,(122889/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[294, 1, 7, 292, 304, 284, 269],⟨areaIndex (4,7,9),true,(107483/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 276, 6, 284, 295, 278, 263],⟨areaIndex (2,4,8),true,(53333/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(53333/500000)⟩, ⟨areaIndex (4,7,9),true,(107483/1000000)⟩, ⟨areaIndex (0,4,8),true,(122889/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(182737/1000000)⟩, ⟨areaIndex (0,5,8),true,(164257/1000000)⟩, ⟨areaIndex (5,7,8),true,(144203/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(176103/1000000)⟩, ⟨areaIndex (2,5,9),true,(141659/1000000)⟩, ⟨areaIndex (2,5,8),true,(336431/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(340343/1000000)⟩, ⟨areaIndex (1,2,3),true,(358071/1000000)⟩, ⟨areaIndex (0,8,9),true,(348167/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[287, 15, 31, 280, 14, 277, 26],⟨areaIndex (5,8,9),true,(16929/100000)⟩⟩, .regular ⟨.polynomial 15,[317, 3, 286],⟨areaIndex (0,3,4),true,(308889/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[318, 6, 284],⟨areaIndex (0,3,5),true,(350257/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 6, 297],⟨areaIndex (1,2,4),true,(80261/200000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 4, 289],⟨areaIndex (2,3,4),true,(160191/500000)⟩⟩, .regular ⟨.polynomial 18,[299, 297, 11],⟨areaIndex (2,4,5),true,(362103/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[288, 287, 11],⟨areaIndex (3,5,7),true,(330203/1000000)⟩⟩, .regular ⟨.polynomial 21,[289, 287, 6],⟨areaIndex (3,5,9),true,(35529/100000)⟩⟩,
   .regular ⟨.polynomial 22,[18],⟨areaIndex (1,2,5),true,(358071/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(339809/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(637897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[286, 305, 34, 332, 22, 26, 288],⟨areaIndex (7,8,9),true,(61061/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(61061/500000)⟩, ⟨areaIndex (2,3,4),false,(637897/1000000)⟩, ⟨areaIndex (2,4,5),false,(339809/500000)⟩,
   ⟨areaIndex (1,2,5),true,(358071/1000000)⟩, ⟨areaIndex (3,5,9),true,(35529/100000)⟩, ⟨areaIndex (3,5,7),true,(330203/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(362103/1000000)⟩, ⟨areaIndex (2,3,4),true,(160191/500000)⟩, ⟨areaIndex (1,2,4),true,(80261/200000)⟩,
   ⟨areaIndex (0,3,5),true,(350257/1000000)⟩, ⟨areaIndex (0,3,4),true,(308889/1000000)⟩, ⟨areaIndex (5,8,9),true,(16929/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[284, 13, 322, 35, 342, 8, 318],⟨areaIndex (1,2,7),true,(125577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[284, 33, 316, 0, 341, 26, 11],⟨areaIndex (0,4,7),true,(17693/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[282, 32, 314, 317, 35, 330, 25],⟨areaIndex (0,7,8),true,(66537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 21, 307, 309, 10, 29],⟨areaIndex (2,3,7),true,(8719/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 22, 308, 310, 256, 303],⟨areaIndex (3,5,7),false,(161511/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 23, 309, 311, 313, 301, 9],⟨areaIndex (3,7,9),true,(19293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 23, 299, 300, 314, 25, 307],⟨areaIndex (2,8,9),true,(25001/250000)⟩⟩, .regular ⟨.polynomial 26,[340, 5, 313],⟨areaIndex (0,2,4),true,(36293/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 330, 21],⟨areaIndex (0,4,9),true,(377413/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 331, 9],⟨areaIndex (0,8,9),true,(87049/250000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 325, 6],⟨areaIndex (1,2,3),true,(358081/1000000)⟩⟩, .regular ⟨.polynomial 30,[326, 323, 5],⟨areaIndex (1,3,9),true,(42543/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(42543/125000)⟩, ⟨areaIndex (1,2,3),true,(358081/1000000)⟩, ⟨areaIndex (0,8,9),true,(87049/250000)⟩,
   ⟨areaIndex (0,4,9),true,(377413/1000000)⟩, ⟨areaIndex (0,2,4),true,(36293/100000)⟩, ⟨areaIndex (2,8,9),true,(25001/250000)⟩,
   ⟨areaIndex (3,7,9),true,(19293/125000)⟩, ⟨areaIndex (3,5,7),false,(161511/250000)⟩, ⟨areaIndex (2,3,7),true,(8719/62500)⟩,
   ⟨areaIndex (0,7,8),true,(66537/500000)⟩, ⟨areaIndex (0,4,7),true,(17693/100000)⟩, ⟨areaIndex (1,2,7),true,(125577/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[21, 24, 306, 4, 340, 18, 13],⟨areaIndex (0,5,8),true,(164271/1000000)⟩⟩, .regular ⟨.polynomial 37,[330, 317, 311, 16, 328, 19, 265],⟨areaIndex (1,4,7),true,(182749/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[303, 23, 4, 313, 5, 308, 290],⟨areaIndex (0,4,8),true,(61451/500000)⟩⟩, .regular ⟨.polynomial 38,[323, 1, 3, 321, 333, 313, 298],⟨areaIndex (4,7,9),true,(21497/200000)⟩⟩,
   .regular ⟨.polynomial 15,[344, 1, 313],⟨areaIndex (0,3,4),true,(154451/500000)⟩⟩, .regular ⟨.polynomial 39,[345, 4, 311],⟨areaIndex (0,3,5),true,(350271/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 4, 324],⟨areaIndex (1,2,4),true,(200663/500000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (1,2,5),true,(358081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[307, 326, 18, 353, 10, 13, 309],⟨areaIndex (7,8,9),true,(61063/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[305, 5, 343, 19, 363, 2, 339],⟨areaIndex (1,2,7),true,(125579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[305, 18, 337, 0, 362, 14, 5],⟨areaIndex (0,4,7),true,(22117/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[303, 17, 335, 338, 56, 351, 13],⟨areaIndex (0,7,8),true,(66539/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(66539/500000)⟩, ⟨areaIndex (0,4,7),true,(22117/125000)⟩, ⟨areaIndex (1,2,7),true,(125579/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(61063/500000)⟩, ⟨areaIndex (1,2,5),true,(358081/1000000)⟩, ⟨areaIndex (1,2,4),true,(200663/500000)⟩,
   ⟨areaIndex (0,3,5),true,(350271/1000000)⟩, ⟨areaIndex (0,3,4),true,(154451/500000)⟩, ⟨areaIndex (4,7,9),true,(21497/200000)⟩,
   ⟨areaIndex (0,4,8),true,(61451/500000)⟩, ⟨areaIndex (1,4,7),true,(182749/1000000)⟩, ⟨areaIndex (0,5,8),true,(164271/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[276, 29, 328, 20, 4, 340],⟨areaIndex (1,5,7),true,(96253/500000)⟩⟩, .regular ⟨.polynomial 26,[358, 2, 331],⟨areaIndex (0,2,4),true,(45367/125000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 348, 10],⟨areaIndex (0,4,9),true,(377421/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 349, 6],⟨areaIndex (0,8,9),true,(87051/250000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 343, 24],⟨areaIndex (1,2,3),true,(358083/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 337, 347, 55, 312],⟨areaIndex (2,5,9),true,(28333/200000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 42, 324, 4, 358, 36, 31],⟨areaIndex (0,5,8),true,(6571/40000)⟩⟩, .regular ⟨.polynomial 11,[320, 13, 3, 330, 4, 325, 307],⟨areaIndex (0,4,8),true,(24581/200000)⟩⟩,
   .regular ⟨.polynomial 12,[58, 321, 2, 329, 340, 323, 308],⟨areaIndex (2,4,8),true,(106667/1000000)⟩⟩, .regular ⟨.polynomial 15,[361, 1, 330],⟨areaIndex (0,3,4),true,(61781/200000)⟩⟩,
   .regular ⟨.polynomial 39,[362, 3, 328],⟨areaIndex (0,3,5),true,(14011/40000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(358083/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(358083/1000000)⟩, ⟨areaIndex (0,3,5),true,(14011/40000)⟩, ⟨areaIndex (0,3,4),true,(61781/200000)⟩,
   ⟨areaIndex (2,4,8),true,(106667/1000000)⟩, ⟨areaIndex (0,4,8),true,(24581/200000)⟩, ⟨areaIndex (0,5,8),true,(6571/40000)⟩,
   ⟨areaIndex (2,5,9),true,(28333/200000)⟩, ⟨areaIndex (1,2,3),true,(358083/1000000)⟩, ⟨areaIndex (0,8,9),true,(87051/250000)⟩,
   ⟨areaIndex (0,4,9),true,(377421/1000000)⟩, ⟨areaIndex (0,2,4),true,(45367/125000)⟩, ⟨areaIndex (1,5,7),true,(96253/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[322, 330, 5, 364, 276, 351, 11],⟨areaIndex (1,7,8),true,(52181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[320, 33, 352, 15, 377, 11, 3],⟨areaIndex (0,4,7),true,(176937/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[371, 0, 344],⟨areaIndex (0,2,4),true,(362937/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 6, 333, 0, 367, 45, 40],⟨areaIndex (0,5,8),true,(41069/250000)⟩⟩,
   .regular ⟨.polynomial 37,[357, 344, 338, 4, 355, 46, 292],⟨areaIndex (1,4,7),true,(182753/1000000)⟩⟩, .regular ⟨.polynomial 39,[369, 1, 335],⟨areaIndex (0,3,5),true,(87569/250000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 1, 348],⟨areaIndex (1,2,4),true,(100333/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(100333/250000)⟩, ⟨areaIndex (0,3,5),true,(87569/250000)⟩, ⟨areaIndex (1,4,7),true,(182753/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(41069/250000)⟩, ⟨areaIndex (0,2,4),true,(362937/1000000)⟩, ⟨areaIndex (0,4,7),true,(176937/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(52181/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(87569/250000)⟩, ⟨areaIndex (1,2,4),true,(100333/250000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(42543/125000)⟩, ⟨areaIndex (1,7,8),true,(52181/500000)⟩,
   ⟨areaIndex (2,7,8),true,(99231/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmStage1
