module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(289139/500000)), ((21139/200000),(201211/500000)), ((47841/100000),(881577/1000000)), ((606061/1000000),(907/1000)), ((42181/125000),(219671/250000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((475107/1000000),(881851/1000000)), ((196513/1000000),(683183/1000000)), ((58119/500000),(75511/125000)), ((43291/125000),(209429/250000)), ((71/100),(1)), ((119863/1000000),(34501/62500))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(4910499841/6250000000)⟩, ⟨areaIndex (2,4,9),false,(18731352481/31250000000)⟩,
   ⟨areaIndex (2,3,5),false,(95550787/100000000)⟩, ⟨areaIndex (2,3,4),false,(324721267/500000000)⟩, ⟨areaIndex (1,4,9),false,(866526390161/1000000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(193340574927/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(434035877297/500000000000)⟩, ⟨areaIndex (0,1,3),false,(177640741171/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(13363657877/125000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(16609904769/125000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(99223694141/250000000000)⟩, ⟨areaIndex (0,2,3),true,(17623249259/50000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(133473609839/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (4910499841/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (18731352481/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95550787/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (324721267/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (866526390161/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (193340574927/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (434035877297/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (177640741171/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (13363657877/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (16609904769/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (99223694141/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (17623249259/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (133473609839/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (4,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 4 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 2 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 4 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 5 9 1 2 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,5,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (4,5,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,4,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,5,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (4,8,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 7 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 0 4 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 5 0 1 4 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 9 0 2 4 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,5,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,5,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 1 2 3 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 5 1 4 8 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 9 0 2 4 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,5,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 5 9 0 1 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[24, 22, 19],⟨areaIndex (4,5,9),true,(292909/1000000)⟩⟩, .regular ⟨.polynomial 1,[63, 45, 60, 47, 17],⟨areaIndex (1,2,5),true,(57919/500000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 34, 58, 38, 5],⟨areaIndex (0,2,7),true,(3499/31250)⟩⟩, .regular ⟨.polynomial 3,[49, 31, 47, 41, 6],⟨areaIndex (1,3,4),true,(204119/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 40, 47, 41, 12],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[62, 27, 55, 39, 7],⟨areaIndex (0,4,7),true,(104867/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 27, 57, 39, 16],⟨areaIndex (2,4,8),true,(77647/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 25, 38, 33, 8],⟨areaIndex (3,5,8),true,(28793/250000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 59, 28, 65, 39, 2, 19],⟨areaIndex (2,7,8),true,(93889/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 59, 27, 66, 39, 60, 20],⟨areaIndex (2,8,9),true,(11483/100000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 6, 32, 54, 9, 53, 16],⟨areaIndex (4,5,7),true,(36433/250000)⟩⟩, .regular ⟨.polynomial 11,[57, 30, 47, 50, 54, 41, 11],⟨areaIndex (1,2,7),true,(19123/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(19123/200000)⟩, ⟨areaIndex (4,5,7),true,(36433/250000)⟩, ⟨areaIndex (2,8,9),true,(11483/100000)⟩,
   ⟨areaIndex (2,7,8),true,(93889/1000000)⟩, ⟨areaIndex (3,5,8),true,(28793/250000)⟩, ⟨areaIndex (2,4,8),true,(77647/500000)⟩,
   ⟨areaIndex (0,4,7),true,(104867/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,3,4),true,(204119/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3499/31250)⟩, ⟨areaIndex (1,2,5),true,(57919/500000)⟩, ⟨areaIndex (4,5,9),true,(292909/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 31, 56, 41, 10, 37, 15],⟨areaIndex (1,7,9),true,(97417/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 56, 49],⟨areaIndex (1,2,3),true,(56323/200000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 45, 37],⟨areaIndex (2,4,5),true,(170647/500000)⟩⟩, .regular ⟨.polynomial 15,[46, 6, 35],⟨areaIndex (2,5,7),true,(279889/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 6, 34],⟨areaIndex (2,5,9),true,(30083/100000)⟩⟩, .regular ⟨.polynomial 17,[12, 42, 36],⟨areaIndex (3,5,9),true,(72043/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 40, 37],⟨areaIndex (4,5,9),true,(82933/250000)⟩⟩, .regular ⟨.polynomial 19,[52],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(167067/250000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (4,5,9),false,(69917/100000)⟩⟩,
   .regular ⟨.polynomial 21,[50],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (1,2,5),true,(56323/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(56323/200000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(69917/100000)⟩,
   ⟨areaIndex (2,5,9),false,(167067/250000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),true,(82933/250000)⟩,
   ⟨areaIndex (3,5,9),true,(72043/200000)⟩, ⟨areaIndex (2,5,9),true,(30083/100000)⟩, ⟨areaIndex (2,5,7),true,(279889/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(170647/500000)⟩, ⟨areaIndex (1,2,3),true,(56323/200000)⟩, ⟨areaIndex (1,7,9),true,(97417/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[76],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 24,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[41, 62, 79, 23, 40, 39],⟨areaIndex (0,5,7),false,(387339/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[39, 52, 74, 80, 89, 13, 72],⟨areaIndex (1,2,7),true,(28821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[39, 51, 77, 79, 89, 24, 72],⟨areaIndex (1,3,8),true,(227491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[40, 52, 78, 80, 87, 67, 66],⟨areaIndex (2,3,8),true,(337739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[41, 53, 79, 81, 27, 64, 14],⟨areaIndex (2,7,8),true,(23551/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 54, 80, 82, 84, 58, 26],⟨areaIndex (3,7,8),true,(51383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 52, 80, 81, 86, 60, 59],⟨areaIndex (3,4,8),true,(97787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[41, 69, 76, 5, 93, 90, 87],⟨areaIndex (0,4,7),true,(84169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[42, 70, 77, 6, 76, 19, 62],⟨areaIndex (4,5,7),true,(151197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[42, 27, 75, 6, 80, 70, 18],⟨areaIndex (2,8,9),true,(35187/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(35187/250000)⟩, ⟨areaIndex (4,5,7),true,(151197/1000000)⟩, ⟨areaIndex (0,4,7),true,(84169/500000)⟩,
   ⟨areaIndex (3,4,8),true,(97787/1000000)⟩, ⟨areaIndex (3,7,8),true,(51383/500000)⟩, ⟨areaIndex (2,7,8),true,(23551/200000)⟩,
   ⟨areaIndex (2,3,8),true,(337739/1000000)⟩, ⟨areaIndex (1,3,8),true,(227491/1000000)⟩, ⟨areaIndex (1,2,7),true,(28821/250000)⟩,
   ⟨areaIndex (0,5,7),false,(387339/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[42, 61, 23, 79, 77, 3, 57],⟨areaIndex (4,7,8),true,(23647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[41, 64, 71, 73, 13, 81, 79],⟨areaIndex (1,5,7),true,(326209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 33, 22, 74, 100, 99, 97],⟨areaIndex (0,1,7),true,(117147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 31, 70, 9, 101, 100, 98],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[42, 62, 69, 74, 20, 19],⟨areaIndex (2,5,7),false,(600953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 61, 10, 72, 79, 69, 68],⟨areaIndex (3,4,8),true,(15223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[21, 60, 6, 73, 79, 24],⟨areaIndex (3,5,8),true,(14671/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[22, 61, 7, 74, 28, 24],⟨areaIndex (4,5,8),true,(46831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[21, 63, 69, 39, 30, 20, 89],⟨areaIndex (1,2,7),true,(137569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[23, 64, 67, 10, 102, 20, 100],⟨areaIndex (0,2,7),true,(158163/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 66],⟨areaIndex (2,3,5),true,(87827/125000)⟩⟩, .regular ⟨.polynomial 26,[98, 96, 3],⟨areaIndex (0,4,5),true,(139831/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(139831/500000)⟩, ⟨areaIndex (2,3,5),true,(87827/125000)⟩, ⟨areaIndex (0,2,7),true,(158163/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(137569/1000000)⟩, ⟨areaIndex (4,5,8),true,(46831/500000)⟩, ⟨areaIndex (3,5,8),true,(14671/100000)⟩,
   ⟨areaIndex (3,4,8),true,(15223/125000)⟩, ⟨areaIndex (2,5,7),false,(600953/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(117147/1000000)⟩, ⟨areaIndex (1,5,7),true,(326209/1000000)⟩, ⟨areaIndex (4,7,8),true,(23647/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[14, 95, 70],⟨areaIndex (0,4,9),true,(177169/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 92, 85],⟨areaIndex (1,2,3),true,(323569/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[43, 81, 6],⟨areaIndex (2,4,5),true,(85489/250000)⟩⟩, .regular ⟨.polynomial 30,[82, 20, 71],⟨areaIndex (2,5,7),true,(60751/200000)⟩⟩,
   .regular ⟨.polynomial 31,[83, 16, 70],⟨areaIndex (2,5,9),true,(81687/250000)⟩⟩, .regular ⟨.polynomial 0,[18, 75, 72],⟨areaIndex (4,5,9),true,(337197/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 76, 71],⟨areaIndex (4,8,9),true,(60847/200000)⟩⟩, .regular ⟨.polynomial 3,[5, 83, 99, 93, 29],⟨areaIndex (1,3,4),true,(109803/500000)⟩⟩,
   .regular ⟨.polynomial 4,[100, 92, 99, 9, 64],⟨areaIndex (3,5,7),true,(17537/100000)⟩⟩, .regular ⟨.polynomial 33,[114, 85, 9, 95, 37],⟨areaIndex (0,3,4),true,(159413/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[115, 3, 109, 91, 68],⟨areaIndex (2,4,8),true,(83337/500000)⟩⟩, .regular ⟨.polynomial 34,[35, 16, 103, 90, 33],⟨areaIndex (1,5,8),true,(21539/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(21539/200000)⟩, ⟨areaIndex (2,4,8),true,(83337/500000)⟩, ⟨areaIndex (0,3,4),true,(159413/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(17537/100000)⟩, ⟨areaIndex (1,3,4),true,(109803/500000)⟩, ⟨areaIndex (4,8,9),true,(60847/200000)⟩,
   ⟨areaIndex (4,5,9),true,(337197/1000000)⟩, ⟨areaIndex (2,5,9),true,(81687/250000)⟩, ⟨areaIndex (2,5,7),true,(60751/200000)⟩,
   ⟨areaIndex (2,4,5),true,(85489/250000)⟩, ⟨areaIndex (1,2,3),true,(323569/1000000)⟩, ⟨areaIndex (0,4,9),true,(177169/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[13, 78, 91, 42, 39],⟨areaIndex (3,5,8),true,(147909/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 79, 92, 7, 40],⟨areaIndex (4,5,8),true,(47257/500000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 6, 84, 106, 8, 105, 68],⟨areaIndex (4,5,7),true,(153629/1000000)⟩⟩, .regular ⟨.polynomial 36,[101, 25, 91, 18, 12, 106, 37],⟨areaIndex (1,4,7),true,(18689/125000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 95, 22, 39, 115, 17, 44],⟨areaIndex (0,3,8),true,(39579/250000)⟩⟩, .regular ⟨.polynomial 38,[116, 12, 10, 40, 16, 96, 45],⟨areaIndex (0,8,9),true,(205579/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[126, 5, 117, 110, 26, 94, 79],⟨areaIndex (1,4,8),true,(12143/125000)⟩⟩, .regular ⟨.polynomial 40,[124, 86, 19, 96, 42, 89, 47],⟨areaIndex (0,7,9),true,(61627/500000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 87, 112, 97, 44, 93, 42],⟨areaIndex (1,7,9),true,(31049/250000)⟩⟩, .regular ⟨.polynomial 41,[120, 118, 7],⟨areaIndex (0,4,5),true,(140257/500000)⟩⟩,
   .regular ⟨.polynomial 42,[119, 4, 88],⟨areaIndex (0,5,9),true,(391579/1000000)⟩⟩, .regular ⟨.polynomial 43,[4, 11, 9],⟨areaIndex (1,4,5),true,(299353/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(299353/1000000)⟩, ⟨areaIndex (0,5,9),true,(391579/1000000)⟩, ⟨areaIndex (0,4,5),true,(140257/500000)⟩,
   ⟨areaIndex (1,7,9),true,(31049/250000)⟩, ⟨areaIndex (0,7,9),true,(61627/500000)⟩, ⟨areaIndex (1,4,8),true,(12143/125000)⟩,
   ⟨areaIndex (0,8,9),true,(205579/1000000)⟩, ⟨areaIndex (0,3,8),true,(39579/250000)⟩, ⟨areaIndex (1,4,7),true,(18689/125000)⟩,
   ⟨areaIndex (4,5,7),true,(153629/1000000)⟩, ⟨areaIndex (4,5,8),true,(47257/500000)⟩, ⟨areaIndex (3,5,8),true,(147909/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[8, 3, 94],⟨areaIndex (1,4,9),true,(91677/250000)⟩⟩, .regular ⟨.polynomial 14,[14, 104, 11],⟨areaIndex (2,4,5),true,(88547/250000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 99, 93],⟨areaIndex (3,5,9),true,(36137/100000)⟩⟩, .regular ⟨.polynomial 18,[12, 97, 94],⟨areaIndex (4,5,9),true,(339629/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (2,5,9),false,(660371/1000000)⟩⟩, .regular ⟨.polynomial 20,[24],⟨areaIndex (4,5,9),false,(168313/250000)⟩⟩,
   .regular ⟨.polynomial 22,[28],⟨areaIndex (1,2,5),true,(323569/1000000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(140257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[91, 18, 129, 131, 141, 24, 124],⟨areaIndex (1,3,8),true,(114677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[92, 19, 130, 132, 42, 17, 43],⟨areaIndex (1,7,8),true,(146179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[93, 20, 131, 133, 140, 120, 35],⟨areaIndex (2,3,8),true,(338919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[94, 21, 132, 134, 37, 117, 31],⟨areaIndex (2,7,8),true,(126307/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(126307/1000000)⟩, ⟨areaIndex (2,3,8),true,(338919/1000000)⟩, ⟨areaIndex (1,7,8),true,(146179/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(114677/500000)⟩, ⟨areaIndex (0,2,5),true,(140257/500000)⟩, ⟨areaIndex (1,2,5),true,(323569/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(168313/250000)⟩, ⟨areaIndex (2,5,9),false,(660371/1000000)⟩, ⟨areaIndex (4,5,9),true,(339629/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(36137/100000)⟩, ⟨areaIndex (2,4,5),true,(88547/250000)⟩, ⟨areaIndex (1,4,9),true,(91677/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[95, 22, 133, 135, 137, 111, 27],⟨areaIndex (3,7,8),true,(20581/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[93, 121, 128, 40, 145, 142, 27],⟨areaIndex (0,4,7),true,(34783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[94, 122, 129, 41, 14, 12, 114],⟨areaIndex (4,5,7),true,(155653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[94, 26, 27, 6, 132, 122, 34],⟨areaIndex (2,8,9),true,(147143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[94, 113, 19, 131, 21, 46, 33],⟨areaIndex (4,7,8),true,(2577/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[94, 111, 20, 25, 10, 69, 12],⟨areaIndex (2,5,7),false,(598431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[64, 33, 38, 126, 152, 151, 149],⟨areaIndex (0,1,7),true,(59603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[65, 30, 122, 8, 12, 135],⟨areaIndex (1,5,8),true,(28727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 112, 8, 123, 130, 120, 119],⟨areaIndex (3,4,8),true,(24381/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 111, 5, 124, 13, 22],⟨areaIndex (0,5,8),true,(1893/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 112, 6, 125, 74, 127],⟨areaIndex (2,4,8),false,(59829/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 113, 7, 126, 48, 20],⟨areaIndex (3,5,8),true,(149841/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(149841/1000000)⟩, ⟨areaIndex (2,4,8),false,(59829/125000)⟩, ⟨areaIndex (0,5,8),true,(1893/20000)⟩,
   ⟨areaIndex (3,4,8),true,(24381/200000)⟩, ⟨areaIndex (1,5,8),true,(28727/250000)⟩, ⟨areaIndex (0,1,7),true,(59603/500000)⟩,
   ⟨areaIndex (2,5,7),false,(598431/1000000)⟩, ⟨areaIndex (4,7,8),true,(2577/20000)⟩, ⟨areaIndex (2,8,9),true,(147143/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(155653/1000000)⟩, ⟨areaIndex (0,4,7),true,(34783/200000)⟩, ⟨areaIndex (3,7,8),true,(20581/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 114, 8, 127, 22, 20],⟨areaIndex (4,5,8),true,(9771/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[74, 116, 122, 40, 47, 18, 142],⟨areaIndex (1,2,7),true,(147483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[20, 117, 120, 11, 155, 18, 153],⟨areaIndex (0,2,7),true,(2011/12500)⟩⟩, .regular ⟨.polynomial 25,[14, 119],⟨areaIndex (2,3,5),true,(140551/200000)⟩⟩,
   .regular ⟨.polynomial 26,[151, 6, 3],⟨areaIndex (0,4,5),true,(3567/12500)⟩⟩, .regular ⟨.polynomial 27,[15, 33, 123],⟨areaIndex (0,4,9),true,(390169/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 36, 120],⟨areaIndex (0,5,9),true,(393229/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 146, 139],⟨areaIndex (1,2,3),true,(333483/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 22, 124],⟨areaIndex (1,5,7),true,(354087/1000000)⟩⟩, .regular ⟨.polynomial 29,[46, 136, 8],⟨areaIndex (2,4,5),true,(44673/125000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 22, 126],⟨areaIndex (2,5,7),true,(312307/1000000)⟩⟩, .regular ⟨.polynomial 31,[138, 19, 125],⟨areaIndex (2,5,9),true,(333143/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(333143/1000000)⟩, ⟨areaIndex (2,5,7),true,(312307/1000000)⟩, ⟨areaIndex (2,4,5),true,(44673/125000)⟩,
   ⟨areaIndex (1,5,7),true,(354087/1000000)⟩, ⟨areaIndex (1,2,3),true,(333483/1000000)⟩, ⟨areaIndex (0,5,9),true,(393229/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(390169/1000000)⟩, ⟨areaIndex (0,4,5),true,(3567/12500)⟩, ⟨areaIndex (2,3,5),true,(140551/200000)⟩,
   ⟨areaIndex (0,2,7),true,(2011/12500)⟩, ⟨areaIndex (1,2,7),true,(147483/1000000)⟩, ⟨areaIndex (4,5,8),true,(9771/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[21, 130, 127],⟨areaIndex (4,5,9),true,(341653/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 131, 126],⟨areaIndex (4,8,9),true,(6297/20000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 3, 31, 146, 84],⟨areaIndex (1,2,7),true,(29601/200000)⟩⟩, .regular ⟨.polynomial 3,[7, 139, 155, 149, 85],⟨areaIndex (1,3,4),true,(110311/500000)⟩⟩,
   .regular ⟨.polynomial 4,[156, 148, 155, 12, 120],⟨areaIndex (3,5,7),true,(43847/250000)⟩⟩, .regular ⟨.polynomial 33,[170, 141, 12, 151, 93],⟨areaIndex (0,3,4),true,(80809/500000)⟩⟩,
   .regular ⟨.polynomial 6,[171, 4, 165, 147, 124],⟨areaIndex (2,4,8),true,(171461/1000000)⟩⟩, .regular ⟨.polynomial 48,[35, 133, 12, 146, 38],⟨areaIndex (0,5,8),true,(94883/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 20, 160, 147, 90],⟨areaIndex (1,5,8),true,(57799/500000)⟩⟩, .regular ⟨.polynomial 7,[17, 135, 148, 42, 40],⟨areaIndex (3,5,8),true,(7493/50000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 136, 149, 9, 41],⟨areaIndex (4,5,8),true,(19689/200000)⟩⟩, .regular ⟨.polynomial 49,[15, 3, 19, 79, 40, 54, 126],⟨areaIndex (0,2,8),true,(155389/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(155389/1000000)⟩, ⟨areaIndex (4,5,8),true,(19689/200000)⟩, ⟨areaIndex (3,5,8),true,(7493/50000)⟩,
   ⟨areaIndex (1,5,8),true,(57799/500000)⟩, ⟨areaIndex (0,5,8),true,(94883/1000000)⟩, ⟨areaIndex (2,4,8),true,(171461/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(80809/500000)⟩, ⟨areaIndex (3,5,7),true,(43847/250000)⟩, ⟨areaIndex (1,3,4),true,(110311/500000)⟩,
   ⟨areaIndex (1,2,7),true,(29601/200000)⟩, ⟨areaIndex (4,8,9),true,(6297/20000)⟩, ⟨areaIndex (4,5,9),true,(341653/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[158, 15, 148, 9, 14, 163, 94],⟨areaIndex (1,4,7),true,(8037/50000)⟩⟩, .regular ⟨.polynomial 37,[7, 152, 28, 41, 172, 21, 101],⟨areaIndex (0,3,8),true,(158921/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[173, 14, 12, 42, 20, 153, 102],⟨areaIndex (0,8,9),true,(107897/500000)⟩⟩, .regular ⟨.polynomial 50,[56, 15, 13, 44, 50, 154, 103],⟨areaIndex (1,8,9),true,(58371/250000)⟩⟩,
   .regular ⟨.polynomial 39,[184, 6, 175, 168, 84, 152, 137],⟨areaIndex (1,4,8),true,(609/6250)⟩⟩, .regular ⟨.polynomial 51,[182, 142, 176, 154, 5, 147, 30],⟨areaIndex (0,7,9),true,(125381/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 145, 170, 155, 47, 151, 100],⟨areaIndex (1,7,9),true,(64757/500000)⟩⟩, .regular ⟨.polynomial 41,[178, 11, 8],⟨areaIndex (0,4,5),true,(35791/125000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 5, 146],⟨areaIndex (0,5,9),true,(403677/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 172, 165],⟨areaIndex (1,2,3),true,(66801/200000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 13, 11],⟨areaIndex (1,4,5),true,(311483/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 4, 153],⟨areaIndex (1,4,9),true,(191627/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(191627/500000)⟩, ⟨areaIndex (1,4,5),true,(311483/1000000)⟩, ⟨areaIndex (1,2,3),true,(66801/200000)⟩,
   ⟨areaIndex (0,5,9),true,(403677/1000000)⟩, ⟨areaIndex (0,4,5),true,(35791/125000)⟩, ⟨areaIndex (1,7,9),true,(64757/500000)⟩,
   ⟨areaIndex (0,7,9),true,(125381/1000000)⟩, ⟨areaIndex (1,4,8),true,(609/6250)⟩, ⟨areaIndex (1,8,9),true,(58371/250000)⟩,
   ⟨areaIndex (0,8,9),true,(107897/500000)⟩, ⟨areaIndex (0,3,8),true,(158921/1000000)⟩, ⟨areaIndex (1,4,7),true,(8037/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 52,[15, 50, 152],⟨areaIndex (1,5,7),true,(354777/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 164, 14],⟨areaIndex (2,4,5),true,(181453/500000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 159, 153],⟨areaIndex (3,5,9),true,(90347/250000)⟩⟩, .regular ⟨.polynomial 20,[26],⟨areaIndex (2,5,9),false,(658347/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[28],⟨areaIndex (4,5,9),false,(666857/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(66801/200000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (0,2,5),true,(35791/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[150, 20, 23, 190, 200, 27, 183],⟨areaIndex (1,3,8),true,(57399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[151, 21, 24, 191, 49, 19, 7],⟨areaIndex (1,7,8),true,(15263/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[152, 22, 25, 192, 199, 179, 41],⟨areaIndex (2,3,8),true,(339309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[153, 23, 26, 193, 43, 176, 35],⟨areaIndex (2,7,8),true,(128013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[154, 24, 27, 194, 196, 170, 30],⟨areaIndex (3,7,8),true,(102907/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(102907/1000000)⟩, ⟨areaIndex (2,7,8),true,(128013/1000000)⟩, ⟨areaIndex (2,3,8),true,(339309/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(15263/100000)⟩, ⟨areaIndex (1,3,8),true,(57399/250000)⟩, ⟨areaIndex (0,2,5),true,(35791/125000)⟩,
   ⟨areaIndex (1,2,5),true,(66801/200000)⟩, ⟨areaIndex (4,5,9),false,(666857/1000000)⟩, ⟨areaIndex (2,5,9),false,(658347/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(90347/250000)⟩, ⟨areaIndex (2,4,5),true,(181453/500000)⟩, ⟨areaIndex (1,5,7),true,(354777/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[152, 180, 187, 33, 204, 201, 30],⟨areaIndex (0,4,7),true,(6991/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[153, 181, 188, 34, 14, 11, 173],⟨areaIndex (4,5,7),true,(79223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[153, 28, 29, 6, 191, 181, 38],⟨areaIndex (2,8,9),true,(148683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[153, 172, 20, 190, 22, 54, 37],⟨areaIndex (4,7,8),true,(130663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[153, 170, 21, 27, 10, 128, 12],⟨areaIndex (2,5,7),false,(11923/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[123, 36, 42, 185, 211, 210, 208],⟨areaIndex (0,1,7),true,(14993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[124, 32, 181, 8, 12, 194],⟨areaIndex (1,5,8),true,(117329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 171, 8, 182, 189, 179, 178],⟨areaIndex (3,4,8),true,(3813/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 170, 5, 183, 13, 23],⟨areaIndex (0,5,8),true,(1523/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 171, 6, 184, 133, 186],⟨areaIndex (2,4,8),false,(477887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 172, 7, 185, 54, 19],⟨areaIndex (3,5,8),true,(150323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 173, 8, 186, 21, 46],⟨areaIndex (4,5,8),true,(12441/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12441/125000)⟩, ⟨areaIndex (3,5,8),true,(150323/1000000)⟩, ⟨areaIndex (2,4,8),false,(477887/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1523/15625)⟩, ⟨areaIndex (3,4,8),true,(3813/31250)⟩, ⟨areaIndex (1,5,8),true,(117329/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(14993/125000)⟩, ⟨areaIndex (2,5,7),false,(11923/20000)⟩, ⟨areaIndex (4,7,8),true,(130663/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(148683/1000000)⟩, ⟨areaIndex (4,5,7),true,(79223/500000)⟩, ⟨areaIndex (0,4,7),true,(6991/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[133, 175, 181, 43, 26, 18, 201],⟨areaIndex (1,2,7),true,(149949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[20, 176, 179, 11, 214, 18, 212],⟨areaIndex (0,2,7),true,(81171/500000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 178],⟨areaIndex (2,3,5),true,(702757/1000000)⟩⟩, .regular ⟨.polynomial 26,[210, 6, 3],⟨areaIndex (0,4,5),true,(29/100)⟩⟩,
   .regular ⟨.polynomial 27,[15, 34, 182],⟨areaIndex (0,4,9),true,(98289/250000)⟩⟩, .regular ⟨.polynomial 45,[8, 38, 179],⟨areaIndex (0,5,9),true,(203133/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 205, 198],⟨areaIndex (1,2,3),true,(335949/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 22, 183],⟨areaIndex (1,5,7),true,(362959/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 40, 182],⟨areaIndex (1,5,9),true,(443813/1000000)⟩⟩, .regular ⟨.polynomial 29,[50, 196, 9],⟨areaIndex (2,4,5),true,(363989/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[197, 23, 186],⟨areaIndex (2,5,7),true,(314013/1000000)⟩⟩, .regular ⟨.polynomial 31,[198, 20, 185],⟨areaIndex (2,5,9),true,(334683/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(334683/1000000)⟩, ⟨areaIndex (2,5,7),true,(314013/1000000)⟩, ⟨areaIndex (2,4,5),true,(363989/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(443813/1000000)⟩, ⟨areaIndex (1,5,7),true,(362959/1000000)⟩, ⟨areaIndex (1,2,3),true,(335949/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(203133/500000)⟩, ⟨areaIndex (0,4,9),true,(98289/250000)⟩, ⟨areaIndex (0,4,5),true,(29/100)⟩,
   ⟨areaIndex (2,3,5),true,(702757/1000000)⟩, ⟨areaIndex (0,2,7),true,(81171/500000)⟩, ⟨areaIndex (1,2,7),true,(149949/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[22, 190, 187],⟨areaIndex (4,5,9),true,(172223/500000)⟩⟩, .regular ⟨.polynomial 32,[21, 191, 186],⟨areaIndex (4,8,9),true,(316663/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 3, 32, 206, 144],⟨areaIndex (1,2,7),true,(37639/250000)⟩⟩, .regular ⟨.polynomial 3,[8, 199, 215, 209, 145],⟨areaIndex (1,3,4),true,(1767/8000)⟩⟩,
   .regular ⟨.polynomial 4,[216, 208, 215, 13, 180],⟨areaIndex (3,5,7),true,(175389/1000000)⟩⟩, .regular ⟨.polynomial 33,[230, 201, 13, 211, 153],⟨areaIndex (0,3,4),true,(163413/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[231, 4, 225, 207, 184],⟨areaIndex (2,4,8),true,(86139/500000)⟩⟩, .regular ⟨.polynomial 48,[36, 193, 13, 206, 39],⟨areaIndex (0,5,8),true,(97837/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[38, 21, 220, 207, 150],⟨areaIndex (1,5,8),true,(117499/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 195, 208, 42, 41],⟨areaIndex (3,5,8),true,(37581/250000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 196, 209, 9, 42],⟨areaIndex (4,5,8),true,(4003/40000)⟩⟩, .regular ⟨.polynomial 49,[16, 3, 20, 139, 41, 57, 186],⟨areaIndex (0,2,8),true,(158501/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(158501/1000000)⟩, ⟨areaIndex (4,5,8),true,(4003/40000)⟩, ⟨areaIndex (3,5,8),true,(37581/250000)⟩,
   ⟨areaIndex (1,5,8),true,(117499/1000000)⟩, ⟨areaIndex (0,5,8),true,(97837/1000000)⟩, ⟨areaIndex (2,4,8),true,(86139/500000)⟩,
   ⟨areaIndex (0,3,4),true,(163413/1000000)⟩, ⟨areaIndex (3,5,7),true,(175389/1000000)⟩, ⟨areaIndex (1,3,4),true,(1767/8000)⟩,
   ⟨areaIndex (1,2,7),true,(37639/250000)⟩, ⟨areaIndex (4,8,9),true,(316663/1000000)⟩, ⟨areaIndex (4,5,9),true,(172223/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[218, 16, 208, 9, 14, 223, 154],⟨areaIndex (1,4,7),true,(20551/125000)⟩⟩, .regular ⟨.polynomial 37,[7, 212, 29, 42, 232, 22, 161],⟨areaIndex (0,3,8),true,(8009/50000)⟩⟩,
   .regular ⟨.polynomial 38,[233, 14, 12, 43, 21, 213, 162],⟨areaIndex (0,8,9),true,(219637/1000000)⟩⟩, .regular ⟨.polynomial 50,[58, 15, 13, 45, 51, 214, 163],⟨areaIndex (1,8,9),true,(3017/12500)⟩⟩,
   .regular ⟨.polynomial 54,[244, 202, 235, 19, 144, 15, 193],⟨areaIndex (1,4,8),true,(20107/200000)⟩⟩, .regular ⟨.polynomial 51,[242, 202, 236, 214, 5, 207, 31],⟨areaIndex (0,7,9),true,(63091/500000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 205, 230, 215, 48, 211, 160],⟨areaIndex (1,7,9),true,(130837/1000000)⟩⟩, .regular ⟨.polynomial 41,[238, 11, 8],⟨areaIndex (0,4,5),true,(9091/31250)⟩⟩,
   .regular ⟨.polynomial 42,[12, 5, 206],⟨areaIndex (0,5,9),true,(205237/500000)⟩⟩, .regular ⟨.polynomial 13,[18, 232, 225],⟨areaIndex (1,2,3),true,(84139/250000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 13, 11],⟨areaIndex (1,4,5),true,(318109/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 4, 213],⟨areaIndex (1,4,9),true,(77649/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(77649/200000)⟩, ⟨areaIndex (1,4,5),true,(318109/1000000)⟩, ⟨areaIndex (1,2,3),true,(84139/250000)⟩,
   ⟨areaIndex (0,5,9),true,(205237/500000)⟩, ⟨areaIndex (0,4,5),true,(9091/31250)⟩, ⟨areaIndex (1,7,9),true,(130837/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(63091/500000)⟩, ⟨areaIndex (1,4,8),true,(20107/200000)⟩, ⟨areaIndex (1,8,9),true,(3017/12500)⟩,
   ⟨areaIndex (0,8,9),true,(219637/1000000)⟩, ⟨areaIndex (0,3,8),true,(8009/50000)⟩, ⟨areaIndex (1,4,7),true,(20551/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 52,[15, 51, 212],⟨areaIndex (1,5,7),true,(363129/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 224, 14],⟨areaIndex (2,4,5),true,(365353/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 219, 213],⟨areaIndex (3,5,9),true,(361389/1000000)⟩⟩, .regular ⟨.polynomial 20,[26],⟨areaIndex (2,5,9),false,(327777/500000)⟩⟩,
   .regular ⟨.polynomial 20,[28],⟨areaIndex (4,5,9),false,(665317/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(84139/250000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (0,2,5),true,(9091/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[210, 20, 23, 250, 260, 27, 243],⟨areaIndex (1,3,8),true,(229817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[211, 21, 24, 251, 50, 19, 7],⟨areaIndex (1,7,8),true,(154813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[212, 22, 25, 252, 259, 239, 42],⟨areaIndex (2,3,8),true,(67893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[213, 23, 26, 253, 44, 236, 35],⟨areaIndex (2,7,8),true,(2571/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[211, 239, 246, 32, 263, 260, 29],⟨areaIndex (0,4,7),true,(43817/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(43817/250000)⟩, ⟨areaIndex (2,7,8),true,(2571/20000)⟩, ⟨areaIndex (2,3,8),true,(67893/200000)⟩,
   ⟨areaIndex (1,7,8),true,(154813/1000000)⟩, ⟨areaIndex (1,3,8),true,(229817/1000000)⟩, ⟨areaIndex (0,2,5),true,(9091/31250)⟩,
   ⟨areaIndex (1,2,5),true,(84139/250000)⟩, ⟨areaIndex (4,5,9),false,(665317/1000000)⟩, ⟨areaIndex (2,5,9),false,(327777/500000)⟩,
   ⟨areaIndex (3,5,9),true,(361389/1000000)⟩, ⟨areaIndex (2,4,5),true,(365353/1000000)⟩, ⟨areaIndex (1,5,7),true,(363129/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[212, 240, 247, 33, 13, 10, 232],⟨areaIndex (4,5,7),true,(79831/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[212, 27, 28, 5, 250, 240, 37],⟨areaIndex (2,8,9),true,(74547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[212, 231, 19, 249, 21, 54, 36],⟨areaIndex (4,7,8),true,(3327/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[212, 229, 20, 26, 9, 187, 11],⟨areaIndex (2,5,7),false,(595081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[182, 35, 41, 244, 270, 269, 267],⟨areaIndex (0,1,7),true,(120091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[183, 36, 42, 245, 19, 11],⟨areaIndex (1,2,7),true,(37757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[184, 32, 241, 8, 12, 254],⟨areaIndex (1,5,8),true,(58961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 231, 8, 242, 249, 239, 238],⟨areaIndex (3,4,8),true,(30517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 230, 6, 243, 13, 23],⟨areaIndex (0,5,8),true,(99501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 231, 7, 244, 193, 246],⟨areaIndex (2,4,8),false,(476851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 232, 8, 245, 55, 19],⟨areaIndex (3,5,8),true,(37741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 233, 9, 246, 21, 46],⟨areaIndex (4,5,8),true,(20139/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(20139/200000)⟩, ⟨areaIndex (3,5,8),true,(37741/250000)⟩, ⟨areaIndex (2,4,8),false,(476851/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(99501/1000000)⟩, ⟨areaIndex (3,4,8),true,(30517/250000)⟩, ⟨areaIndex (1,5,8),true,(58961/500000)⟩,
   ⟨areaIndex (1,2,7),true,(37757/250000)⟩, ⟨areaIndex (0,1,7),true,(120091/1000000)⟩, ⟨areaIndex (2,5,7),false,(595081/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(3327/25000)⟩, ⟨areaIndex (2,8,9),true,(74547/500000)⟩, ⟨areaIndex (4,5,7),true,(79831/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[19, 235, 238, 11, 273, 17, 271],⟨areaIndex (0,2,7),true,(20393/125000)⟩⟩, .regular ⟨.polynomial 26,[268, 4, 1],⟨areaIndex (0,4,5),true,(73299/250000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 32, 240],⟨areaIndex (0,4,9),true,(7889/20000)⟩⟩, .regular ⟨.polynomial 45,[6, 36, 237],⟨areaIndex (0,5,9),true,(206069/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 263, 256],⟨areaIndex (1,2,3),true,(84257/250000)⟩⟩, .regular ⟨.polynomial 46,[10, 20, 241],⟨areaIndex (1,5,7),true,(73147/200000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 38, 240],⟨areaIndex (1,5,9),true,(226141/500000)⟩⟩, .regular ⟨.polynomial 29,[48, 254, 7],⟨areaIndex (2,4,5),true,(365973/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[255, 21, 244],⟨areaIndex (2,5,7),true,(6291/20000)⟩⟩, .regular ⟨.polynomial 31,[256, 19, 243],⟨areaIndex (2,5,9),true,(167547/500000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 248, 245],⟨areaIndex (4,5,9),true,(172831/500000)⟩⟩, .regular ⟨.polynomial 32,[20, 249, 244],⟨areaIndex (4,8,9),true,(7977/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(7977/25000)⟩, ⟨areaIndex (4,5,9),true,(172831/500000)⟩, ⟨areaIndex (2,5,9),true,(167547/500000)⟩,
   ⟨areaIndex (2,5,7),true,(6291/20000)⟩, ⟨areaIndex (2,4,5),true,(365973/1000000)⟩, ⟨areaIndex (1,5,9),true,(226141/500000)⟩,
   ⟨areaIndex (1,5,7),true,(73147/200000)⟩, ⟨areaIndex (1,2,3),true,(84257/250000)⟩, ⟨areaIndex (0,5,9),true,(206069/500000)⟩,
   ⟨areaIndex (0,4,9),true,(7889/20000)⟩, ⟨areaIndex (0,4,5),true,(73299/250000)⟩, ⟨areaIndex (0,2,7),true,(20393/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 47,[7, 3, 30, 264, 202],⟨areaIndex (1,2,7),true,(151391/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 257, 273, 267, 203],⟨areaIndex (1,3,4),true,(110493/500000)⟩⟩,
   .regular ⟨.polynomial 33,[287, 258, 12, 268, 210],⟨areaIndex (0,3,4),true,(3293/20000)⟩⟩, .regular ⟨.polynomial 6,[288, 3, 282, 264, 241],⟨areaIndex (2,4,8),true,(21671/125000)⟩⟩,
   .regular ⟨.polynomial 48,[33, 250, 12, 263, 36],⟨areaIndex (0,5,8),true,(49869/500000)⟩⟩, .regular ⟨.polynomial 34,[35, 18, 277, 264, 207],⟨areaIndex (1,5,8),true,(1477/12500)⟩⟩,
   .regular ⟨.polynomial 35,[10, 252, 265, 7, 38],⟨areaIndex (4,5,8),true,(20191/200000)⟩⟩, .regular ⟨.polynomial 49,[14, 2, 76, 195, 37, 53, 242],⟨areaIndex (0,2,8),true,(40023/250000)⟩⟩,
   .regular ⟨.polynomial 36,[274, 14, 264, 7, 12, 279, 210],⟨areaIndex (1,4,7),true,(165551/1000000)⟩⟩, .regular ⟨.polynomial 38,[288, 11, 9, 38, 18, 268, 217],⟨areaIndex (0,8,9),true,(44569/200000)⟩⟩,
   .regular ⟨.polynomial 50,[53, 12, 10, 40, 46, 269, 218],⟨areaIndex (1,8,9),true,(245747/1000000)⟩⟩, .regular ⟨.polynomial 54,[299, 257, 290, 16, 199, 12, 248],⟨areaIndex (1,4,8),true,(101569/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(101569/1000000)⟩, ⟨areaIndex (1,8,9),true,(245747/1000000)⟩, ⟨areaIndex (0,8,9),true,(44569/200000)⟩,
   ⟨areaIndex (1,4,7),true,(165551/1000000)⟩, ⟨areaIndex (0,2,8),true,(40023/250000)⟩, ⟨areaIndex (4,5,8),true,(20191/200000)⟩,
   ⟨areaIndex (1,5,8),true,(1477/12500)⟩, ⟨areaIndex (0,5,8),true,(49869/500000)⟩, ⟨areaIndex (2,4,8),true,(21671/125000)⟩,
   ⟨areaIndex (0,3,4),true,(3293/20000)⟩, ⟨areaIndex (1,3,4),true,(110493/500000)⟩, ⟨areaIndex (1,2,7),true,(151391/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 51,[297, 257, 291, 269, 4, 262, 26],⟨areaIndex (0,7,9),true,(63383/500000)⟩⟩, .regular ⟨.polynomial 12,[20, 260, 285, 270, 43, 266, 215],⟨areaIndex (1,7,9),true,(131209/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[293, 9, 7],⟨areaIndex (0,4,5),true,(293693/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 5, 261],⟨areaIndex (0,5,9),true,(415583/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 287, 280],⟨areaIndex (1,2,3),true,(337391/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 11, 10],⟨areaIndex (1,4,5),true,(80171/250000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 4, 268],⟨areaIndex (1,4,9),true,(1218/3125)⟩⟩, .regular ⟨.polynomial 52,[13, 46, 267],⟨areaIndex (1,5,7),true,(365973/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 279, 13],⟨areaIndex (2,4,5),true,(367323/1000000)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (2,5,9),false,(327169/500000)⟩⟩,
   .regular ⟨.polynomial 20,[24],⟨areaIndex (4,5,9),false,(332453/500000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(337391/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(337391/1000000)⟩, ⟨areaIndex (4,5,9),false,(332453/500000)⟩, ⟨areaIndex (2,5,9),false,(327169/500000)⟩,
   ⟨areaIndex (2,4,5),true,(367323/1000000)⟩, ⟨areaIndex (1,5,7),true,(365973/1000000)⟩, ⟨areaIndex (1,4,9),true,(1218/3125)⟩,
   ⟨areaIndex (1,4,5),true,(80171/250000)⟩, ⟨areaIndex (1,2,3),true,(337391/1000000)⟩, ⟨areaIndex (0,5,9),true,(415583/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(293693/1000000)⟩, ⟨areaIndex (1,7,9),true,(131209/1000000)⟩, ⟨areaIndex (0,7,9),true,(63383/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(293693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[264, 18, 20, 304, 314, 23, 297],⟨areaIndex (1,3,8),true,(229953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[265, 19, 21, 305, 45, 17, 6],⟨areaIndex (1,7,8),true,(77761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[266, 20, 22, 306, 313, 293, 96],⟨areaIndex (2,3,8),true,(84887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[267, 21, 23, 307, 39, 290, 31],⟨areaIndex (2,7,8),true,(64399/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[265, 293, 300, 28, 317, 314, 26],⟨areaIndex (0,4,7),true,(87787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[266, 294, 301, 29, 12, 9, 286],⟨areaIndex (4,5,7),true,(160271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[266, 44, 25, 5, 304, 294, 33],⟨areaIndex (2,8,9),true,(74611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[266, 285, 18, 303, 20, 48, 32],⟨areaIndex (4,7,8),true,(1073/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[266, 283, 19, 24, 9, 241, 11],⟨areaIndex (2,5,7),false,(594673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[236, 89, 37, 298, 324, 323, 321],⟨areaIndex (0,1,7),true,(120137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[237, 90, 38, 299, 18, 11],⟨areaIndex (1,2,7),true,(75801/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(75801/500000)⟩, ⟨areaIndex (0,1,7),true,(120137/1000000)⟩, ⟨areaIndex (2,5,7),false,(594673/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1073/8000)⟩, ⟨areaIndex (2,8,9),true,(74611/500000)⟩, ⟨areaIndex (4,5,7),true,(160271/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(87787/500000)⟩, ⟨areaIndex (2,7,8),true,(64399/500000)⟩, ⟨areaIndex (2,3,8),true,(84887/250000)⟩,
   ⟨areaIndex (1,7,8),true,(77761/500000)⟩, ⟨areaIndex (1,3,8),true,(229953/1000000)⟩, ⟨areaIndex (0,2,5),true,(293693/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[238, 49, 295, 8, 12, 308],⟨areaIndex (1,5,8),true,(118299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 285, 8, 296, 303, 293, 292],⟨areaIndex (3,4,8),true,(15261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 284, 6, 297, 13, 22],⟨areaIndex (0,5,8),true,(12601/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 285, 7, 298, 108, 72],⟨areaIndex (3,5,8),true,(30249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 286, 8, 299, 19, 41],⟨areaIndex (4,5,8),true,(20267/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 288, 291, 10, 326, 16, 324],⟨areaIndex (0,2,7),true,(20447/125000)⟩⟩,
   .regular ⟨.polynomial 26,[321, 3, 1],⟨areaIndex (0,4,5),true,(295143/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 30, 293],⟨areaIndex (0,4,9),true,(19767/50000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 34, 290],⟨areaIndex (0,5,9),true,(416653/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 316, 309],⟨areaIndex (1,2,3),true,(168801/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 19, 294],⟨areaIndex (1,5,7),true,(366821/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 36, 293],⟨areaIndex (1,5,9),true,(228523/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(228523/500000)⟩, ⟨areaIndex (1,5,7),true,(366821/1000000)⟩, ⟨areaIndex (1,2,3),true,(168801/500000)⟩,
   ⟨areaIndex (0,5,9),true,(416653/1000000)⟩, ⟨areaIndex (0,4,9),true,(19767/50000)⟩, ⟨areaIndex (0,4,5),true,(295143/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(20447/125000)⟩, ⟨areaIndex (4,5,8),true,(20267/200000)⟩, ⟨areaIndex (3,5,8),true,(30249/200000)⟩,
   ⟨areaIndex (0,5,8),true,(12601/125000)⟩, ⟨areaIndex (3,4,8),true,(15261/125000)⟩, ⟨areaIndex (1,5,8),true,(118299/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 29,[44, 307, 7],⟨areaIndex (2,4,5),true,(367703/1000000)⟩⟩, .regular ⟨.polynomial 30,[308, 20, 297],⟨areaIndex (2,5,7),true,(157399/500000)⟩⟩,
   .regular ⟨.polynomial 31,[309, 18, 296],⟨areaIndex (2,5,9),true,(167611/500000)⟩⟩, .regular ⟨.polynomial 0,[20, 301, 298],⟨areaIndex (4,5,9),true,(346271/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 302, 297],⟨areaIndex (4,8,9),true,(2561/8000)⟩⟩, .regular ⟨.polynomial 47,[7, 3, 29, 317, 255],⟨areaIndex (1,2,7),true,(18971/125000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 310, 326, 320, 256],⟨areaIndex (1,3,4),true,(44209/200000)⟩⟩, .regular ⟨.polynomial 33,[340, 311, 12, 321, 263],⟨areaIndex (0,3,4),true,(165403/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[341, 3, 335, 317, 294],⟨areaIndex (2,4,8),true,(173839/1000000)⟩⟩, .regular ⟨.polynomial 48,[32, 303, 12, 316, 35],⟨areaIndex (0,5,8),true,(631/6250)⟩⟩,
   .regular ⟨.polynomial 34,[34, 18, 330, 317, 260],⟨areaIndex (1,5,8),true,(118403/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 305, 318, 7, 37],⟨areaIndex (4,5,8),true,(4059/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(4059/40000)⟩, ⟨areaIndex (1,5,8),true,(118403/1000000)⟩, ⟨areaIndex (0,5,8),true,(631/6250)⟩,
   ⟨areaIndex (2,4,8),true,(173839/1000000)⟩, ⟨areaIndex (0,3,4),true,(165403/1000000)⟩, ⟨areaIndex (1,3,4),true,(44209/200000)⟩,
   ⟨areaIndex (1,2,7),true,(18971/125000)⟩, ⟨areaIndex (4,8,9),true,(2561/8000)⟩, ⟨areaIndex (4,5,9),true,(346271/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(167611/500000)⟩, ⟨areaIndex (2,5,7),true,(157399/500000)⟩, ⟨areaIndex (2,4,5),true,(367703/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[326, 13, 316, 6, 11, 331, 262],⟨areaIndex (1,4,7),true,(166101/1000000)⟩⟩, .regular ⟨.polynomial 38,[340, 10, 8, 36, 17, 320, 269],⟨areaIndex (0,8,9),true,(224633/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[50, 11, 9, 38, 43, 321, 270],⟨areaIndex (1,8,9),true,(247299/1000000)⟩⟩, .regular ⟨.polynomial 54,[351, 309, 342, 15, 251, 11, 300],⟨areaIndex (1,4,8),true,(51071/500000)⟩⟩,
   .regular ⟨.polynomial 40,[349, 311, 21, 321, 39, 314, 272],⟨areaIndex (0,7,9),true,(63573/500000)⟩⟩, .regular ⟨.polynomial 12,[19, 312, 337, 322, 41, 318, 267],⟨areaIndex (1,7,9),true,(131353/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[345, 8, 6],⟨areaIndex (0,4,5),true,(59087/200000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 313],⟨areaIndex (0,5,9),true,(418593/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 339, 332],⟨areaIndex (1,2,3),true,(42221/125000)⟩⟩, .regular ⟨.polynomial 43,[5, 10, 9],⟨areaIndex (1,4,5),true,(16101/50000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 4, 320],⟨areaIndex (1,4,9),true,(195227/500000)⟩⟩, .regular ⟨.polynomial 52,[12, 44, 319],⟨areaIndex (1,5,7),true,(14677/40000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(14677/40000)⟩, ⟨areaIndex (1,4,9),true,(195227/500000)⟩, ⟨areaIndex (1,4,5),true,(16101/50000)⟩,
   ⟨areaIndex (1,2,3),true,(42221/125000)⟩, ⟨areaIndex (0,5,9),true,(418593/1000000)⟩, ⟨areaIndex (0,4,5),true,(59087/200000)⟩,
   ⟨areaIndex (1,7,9),true,(131353/1000000)⟩, ⟨areaIndex (0,7,9),true,(63573/500000)⟩, ⟨areaIndex (1,4,8),true,(51071/500000)⟩,
   ⟨areaIndex (1,8,9),true,(247299/1000000)⟩, ⟨areaIndex (0,8,9),true,(224633/1000000)⟩, ⟨areaIndex (1,4,7),true,(166101/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 14,[15, 331, 12],⟨areaIndex (2,4,5),true,(184157/500000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (2,5,9),false,(653729/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (4,5,9),false,(332389/500000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(42221/125000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(59087/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[316, 17, 19, 356, 366, 22, 349],⟨areaIndex (1,3,8),true,(230039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[317, 18, 20, 357, 43, 17, 6],⟨areaIndex (1,7,8),true,(77907/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[318, 19, 21, 358, 365, 345, 148],⟨areaIndex (2,3,8),true,(169799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[319, 20, 22, 359, 38, 342, 30],⟨areaIndex (2,7,8),true,(32233/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[317, 345, 352, 27, 369, 366, 25],⟨areaIndex (0,4,7),true,(43939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[318, 346, 353, 28, 12, 9, 338],⟨areaIndex (4,5,7),true,(160583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[318, 43, 24, 5, 356, 346, 32],⟨areaIndex (2,8,9),true,(149273/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(149273/1000000)⟩, ⟨areaIndex (4,5,7),true,(160583/1000000)⟩, ⟨areaIndex (0,4,7),true,(43939/250000)⟩,
   ⟨areaIndex (2,7,8),true,(32233/250000)⟩, ⟨areaIndex (2,3,8),true,(169799/500000)⟩, ⟨areaIndex (1,7,8),true,(77907/500000)⟩,
   ⟨areaIndex (1,3,8),true,(230039/1000000)⟩, ⟨areaIndex (0,2,5),true,(59087/200000)⟩, ⟨areaIndex (1,2,5),true,(42221/125000)⟩,
   ⟨areaIndex (4,5,9),false,(332389/500000)⟩, ⟨areaIndex (2,5,9),false,(653729/1000000)⟩, ⟨areaIndex (2,4,5),true,(184157/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[318, 337, 18, 355, 20, 46, 31],⟨areaIndex (4,7,8),true,(67331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[318, 335, 19, 24, 9, 293, 11],⟨areaIndex (2,5,7),false,(594473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[288, 141, 36, 350, 376, 375, 373],⟨areaIndex (0,1,7),true,(120159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[289, 142, 37, 351, 18, 11],⟨areaIndex (1,2,7),true,(18983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[290, 48, 347, 8, 12, 360],⟨areaIndex (1,5,8),true,(59233/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 337, 8, 348, 355, 345, 344],⟨areaIndex (3,4,8),true,(61049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 336, 6, 349, 13, 22],⟨areaIndex (0,5,8),true,(50789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 337, 7, 350, 160, 124],⟨areaIndex (3,5,8),true,(75693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 338, 8, 351, 19, 40],⟨areaIndex (4,5,8),true,(101657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 340, 343, 10, 378, 16, 376],⟨areaIndex (0,2,7),true,(163833/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[373, 3, 1],⟨areaIndex (0,4,5),true,(59247/200000)⟩⟩, .regular ⟨.polynomial 27,[13, 30, 345],⟨areaIndex (0,4,9),true,(197951/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(197951/500000)⟩, ⟨areaIndex (0,4,5),true,(59247/200000)⟩, ⟨areaIndex (0,2,7),true,(163833/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(101657/1000000)⟩, ⟨areaIndex (3,5,8),true,(75693/500000)⟩, ⟨areaIndex (0,5,8),true,(50789/500000)⟩,
   ⟨areaIndex (3,4,8),true,(61049/500000)⟩, ⟨areaIndex (1,5,8),true,(59233/500000)⟩, ⟨areaIndex (1,2,7),true,(18983/125000)⟩,
   ⟨areaIndex (0,1,7),true,(120159/1000000)⟩, ⟨areaIndex (2,5,7),false,(594473/1000000)⟩, ⟨areaIndex (4,7,8),true,(67331/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[5, 34, 342],⟨areaIndex (0,5,9),true,(419211/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 368, 361],⟨areaIndex (1,2,3),true,(42233/125000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 19, 346],⟨areaIndex (1,5,7),true,(4591/12500)⟩⟩, .regular ⟨.polynomial 53,[10, 36, 345],⟨areaIndex (1,5,9),true,(91753/200000)⟩⟩,
   .regular ⟨.polynomial 29,[43, 359, 7],⟨areaIndex (2,4,5),true,(23031/62500)⟩⟩, .regular ⟨.polynomial 30,[360, 20, 349],⟨areaIndex (2,5,7),true,(78733/250000)⟩⟩,
   .regular ⟨.polynomial 31,[361, 18, 348],⟨areaIndex (2,5,9),true,(335273/1000000)⟩⟩, .regular ⟨.polynomial 0,[20, 353, 350],⟨areaIndex (4,5,9),true,(346583/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 354, 349],⟨areaIndex (4,8,9),true,(160331/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 3, 29, 369, 307],⟨areaIndex (1,2,7),true,(151947/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 362, 378, 372, 308],⟨areaIndex (1,3,4),true,(13817/62500)⟩⟩, .regular ⟨.polynomial 33,[392, 363, 12, 373, 315],⟨areaIndex (0,3,4),true,(82913/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(82913/500000)⟩, ⟨areaIndex (1,3,4),true,(13817/62500)⟩, ⟨areaIndex (1,2,7),true,(151947/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(160331/500000)⟩, ⟨areaIndex (4,5,9),true,(346583/1000000)⟩, ⟨areaIndex (2,5,9),true,(335273/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(78733/250000)⟩, ⟨areaIndex (2,4,5),true,(23031/62500)⟩, ⟨areaIndex (1,5,9),true,(91753/200000)⟩,
   ⟨areaIndex (1,5,7),true,(4591/12500)⟩, ⟨areaIndex (1,2,3),true,(42233/125000)⟩, ⟨areaIndex (0,5,9),true,(419211/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 6,[393, 3, 387, 369, 346],⟨areaIndex (2,4,8),true,(87041/500000)⟩⟩, .regular ⟨.polynomial 48,[32, 355, 12, 368, 35],⟨areaIndex (0,5,8),true,(50833/500000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 18, 382, 369, 312],⟨areaIndex (1,5,8),true,(118519/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 357, 370, 7, 37],⟨areaIndex (4,5,8),true,(101727/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[378, 13, 368, 6, 11, 383, 314],⟨areaIndex (1,4,7),true,(83171/500000)⟩⟩, .regular ⟨.polynomial 38,[392, 10, 8, 36, 17, 372, 321],⟨areaIndex (0,8,9),true,(112853/500000)⟩⟩,
   .regular ⟨.polynomial 50,[50, 11, 9, 38, 43, 373, 322],⟨areaIndex (1,8,9),true,(248081/1000000)⟩⟩, .regular ⟨.polynomial 54,[403, 361, 394, 15, 303, 11, 352],⟨areaIndex (1,4,8),true,(2559/25000)⟩⟩,
   .regular ⟨.polynomial 40,[401, 363, 21, 373, 39, 366, 324],⟨areaIndex (0,7,9),true,(15939/125000)⟩⟩, .regular ⟨.polynomial 12,[19, 364, 389, 374, 41, 370, 319],⟨areaIndex (1,7,9),true,(131419/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[397, 8, 6],⟨areaIndex (0,4,5),true,(296393/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 365],⟨areaIndex (0,5,9),true,(105093/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(105093/250000)⟩, ⟨areaIndex (0,4,5),true,(296393/1000000)⟩, ⟨areaIndex (1,7,9),true,(131419/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(15939/125000)⟩, ⟨areaIndex (1,4,8),true,(2559/25000)⟩, ⟨areaIndex (1,8,9),true,(248081/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(112853/500000)⟩, ⟨areaIndex (1,4,7),true,(83171/500000)⟩, ⟨areaIndex (4,5,8),true,(101727/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(118519/1000000)⟩, ⟨areaIndex (0,5,8),true,(50833/500000)⟩, ⟨areaIndex (2,4,8),true,(87041/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 13,[14, 391, 384],⟨areaIndex (1,2,3),true,(337947/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 10, 9],⟨areaIndex (1,4,5),true,(161303/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 4, 372],⟨areaIndex (1,4,9),true,(390761/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 44, 371],⟨areaIndex (1,5,7),true,(367333/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 383, 12],⟨areaIndex (2,4,5),true,(368809/1000000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (2,5,9),false,(653417/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (4,5,9),false,(664727/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(337947/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(296393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[368, 17, 19, 408, 418, 22, 401],⟨areaIndex (1,3,8),true,(28761/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[369, 18, 20, 409, 43, 17, 6],⟨areaIndex (1,7,8),true,(155953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[370, 19, 21, 410, 417, 397, 200],⟨areaIndex (2,3,8),true,(169811/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(169811/500000)⟩, ⟨areaIndex (1,7,8),true,(155953/1000000)⟩, ⟨areaIndex (1,3,8),true,(28761/125000)⟩,
   ⟨areaIndex (0,2,5),true,(296393/1000000)⟩, ⟨areaIndex (1,2,5),true,(337947/1000000)⟩, ⟨areaIndex (4,5,9),false,(664727/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(653417/1000000)⟩, ⟨areaIndex (2,4,5),true,(368809/1000000)⟩, ⟨areaIndex (1,5,7),true,(367333/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(390761/1000000)⟩, ⟨areaIndex (1,4,5),true,(161303/500000)⟩, ⟨areaIndex (1,2,3),true,(337947/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[371, 20, 22, 411, 38, 394, 30],⟨areaIndex (2,7,8),true,(25801/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[369, 397, 404, 27, 421, 418, 25],⟨areaIndex (0,4,7),true,(10991/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[370, 398, 405, 28, 12, 9, 390],⟨areaIndex (4,5,7),true,(20091/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[370, 43, 24, 5, 408, 398, 32],⟨areaIndex (2,8,9),true,(149297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[370, 389, 18, 407, 20, 46, 31],⟨areaIndex (4,7,8),true,(26977/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[370, 387, 19, 24, 9, 345, 11],⟨areaIndex (2,5,7),false,(951/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[340, 193, 36, 402, 428, 427, 425],⟨areaIndex (0,1,7),true,(12017/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[341, 194, 37, 403, 18, 11],⟨areaIndex (1,2,7),true,(75997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[342, 48, 399, 8, 12, 412],⟨areaIndex (1,5,8),true,(118549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 389, 8, 400, 407, 397, 396],⟨areaIndex (3,4,8),true,(61051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 388, 6, 401, 13, 22],⟨areaIndex (0,5,8),true,(1594/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 389, 7, 402, 212, 176],⟨areaIndex (3,5,8),true,(75729/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(75729/500000)⟩, ⟨areaIndex (0,5,8),true,(1594/15625)⟩, ⟨areaIndex (3,4,8),true,(61051/500000)⟩,
   ⟨areaIndex (1,5,8),true,(118549/1000000)⟩, ⟨areaIndex (1,2,7),true,(75997/500000)⟩, ⟨areaIndex (0,1,7),true,(12017/100000)⟩,
   ⟨areaIndex (2,5,7),false,(951/1600)⟩, ⟨areaIndex (4,7,8),true,(26977/200000)⟩, ⟨areaIndex (2,8,9),true,(149297/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(20091/125000)⟩, ⟨areaIndex (0,4,7),true,(10991/62500)⟩, ⟨areaIndex (2,7,8),true,(25801/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 390, 8, 403, 19, 40],⟨areaIndex (4,5,8),true,(5091/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[18, 392, 395, 10, 430, 16, 428],⟨areaIndex (0,2,7),true,(163973/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[425, 3, 1],⟨areaIndex (0,4,5),true,(74209/250000)⟩⟩, .regular ⟨.polynomial 27,[13, 30, 397],⟨areaIndex (0,4,9),true,(24773/62500)⟩⟩,
   .regular ⟨.polynomial 45,[5, 34, 394],⟨areaIndex (0,5,9),true,(210361/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 420, 413],⟨areaIndex (1,2,3),true,(168997/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 19, 398],⟨areaIndex (1,5,7),true,(183751/500000)⟩⟩, .regular ⟨.polynomial 53,[10, 36, 397],⟨areaIndex (1,5,9),true,(45963/100000)⟩⟩,
   .regular ⟨.polynomial 29,[43, 411, 7],⟨areaIndex (2,4,5),true,(184451/500000)⟩⟩, .regular ⟨.polynomial 30,[412, 20, 401],⟨areaIndex (2,5,7),true,(63001/200000)⟩⟩,
   .regular ⟨.polynomial 31,[413, 18, 400],⟨areaIndex (2,5,9),true,(335297/1000000)⟩⟩, .regular ⟨.polynomial 0,[20, 405, 402],⟨areaIndex (4,5,9),true,(43341/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(43341/125000)⟩, ⟨areaIndex (2,5,9),true,(335297/1000000)⟩, ⟨areaIndex (2,5,7),true,(63001/200000)⟩,
   ⟨areaIndex (2,4,5),true,(184451/500000)⟩, ⟨areaIndex (1,5,9),true,(45963/100000)⟩, ⟨areaIndex (1,5,7),true,(183751/500000)⟩,
   ⟨areaIndex (1,2,3),true,(168997/500000)⟩, ⟨areaIndex (0,5,9),true,(210361/500000)⟩, ⟨areaIndex (0,4,9),true,(24773/62500)⟩,
   ⟨areaIndex (0,4,5),true,(74209/250000)⟩, ⟨areaIndex (0,2,7),true,(163973/1000000)⟩, ⟨areaIndex (4,5,8),true,(5091/50000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[19, 406, 401],⟨areaIndex (4,8,9),true,(64177/200000)⟩⟩, .regular ⟨.polynomial 47,[7, 3, 29, 421, 359],⟨areaIndex (1,2,7),true,(76019/500000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 414, 430, 424, 360],⟨areaIndex (1,3,4),true,(44217/200000)⟩⟩, .regular ⟨.polynomial 33,[444, 415, 12, 425, 367],⟨areaIndex (0,3,4),true,(83029/500000)⟩⟩,
   .regular ⟨.polynomial 6,[445, 3, 439, 421, 398],⟨areaIndex (2,4,8),true,(87091/500000)⟩⟩, .regular ⟨.polynomial 48,[32, 407, 12, 420, 35],⟨areaIndex (0,5,8),true,(51033/500000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 18, 434, 421, 364],⟨areaIndex (1,5,8),true,(7411/62500)⟩⟩, .regular ⟨.polynomial 35,[10, 409, 422, 7, 37],⟨areaIndex (4,5,8),true,(50927/500000)⟩⟩,
   .regular ⟨.polynomial 36,[430, 13, 420, 6, 11, 435, 366],⟨areaIndex (1,4,7),true,(166461/1000000)⟩⟩, .regular ⟨.polynomial 38,[444, 10, 8, 36, 17, 424, 373],⟨areaIndex (0,8,9),true,(113143/500000)⟩⟩,
   .regular ⟨.polynomial 50,[50, 11, 9, 38, 43, 425, 374],⟨areaIndex (1,8,9),true,(24841/100000)⟩⟩, .regular ⟨.polynomial 54,[455, 413, 446, 15, 355, 11, 404],⟨areaIndex (1,4,8),true,(25617/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(25617/250000)⟩, ⟨areaIndex (1,8,9),true,(24841/100000)⟩, ⟨areaIndex (0,8,9),true,(113143/500000)⟩,
   ⟨areaIndex (1,4,7),true,(166461/1000000)⟩, ⟨areaIndex (4,5,8),true,(50927/500000)⟩, ⟨areaIndex (1,5,8),true,(7411/62500)⟩,
   ⟨areaIndex (0,5,8),true,(51033/500000)⟩, ⟨areaIndex (2,4,8),true,(87091/500000)⟩, ⟨areaIndex (0,3,4),true,(83029/500000)⟩,
   ⟨areaIndex (1,3,4),true,(44217/200000)⟩, ⟨areaIndex (1,2,7),true,(76019/500000)⟩, ⟨areaIndex (4,8,9),true,(64177/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 40,[453, 415, 21, 425, 39, 418, 376],⟨areaIndex (0,7,9),true,(127713/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 416, 441, 426, 41, 422, 371],⟨areaIndex (1,7,9),true,(131451/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[449, 8, 6],⟨areaIndex (0,4,5),true,(7423/25000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 417],⟨areaIndex (0,5,9),true,(52669/125000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 443, 436],⟨areaIndex (1,2,3),true,(169019/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 10, 9],⟨areaIndex (1,4,5),true,(161449/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 4, 424],⟨areaIndex (1,4,9),true,(6108/15625)⟩⟩, .regular ⟨.polynomial 52,[12, 44, 423],⟨areaIndex (1,5,7),true,(367529/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 435, 12],⟨areaIndex (2,4,5),true,(92259/250000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (2,5,9),false,(81659/125000)⟩⟩,
   .regular ⟨.polynomial 20,[23],⟨areaIndex (4,5,9),false,(664703/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(169019/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(169019/500000)⟩, ⟨areaIndex (4,5,9),false,(664703/1000000)⟩, ⟨areaIndex (2,5,9),false,(81659/125000)⟩,
   ⟨areaIndex (2,4,5),true,(92259/250000)⟩, ⟨areaIndex (1,5,7),true,(367529/1000000)⟩, ⟨areaIndex (1,4,9),true,(6108/15625)⟩,
   ⟨areaIndex (1,4,5),true,(161449/500000)⟩, ⟨areaIndex (1,2,3),true,(169019/500000)⟩, ⟨areaIndex (0,5,9),true,(52669/125000)⟩,
   ⟨areaIndex (0,4,5),true,(7423/25000)⟩, ⟨areaIndex (1,7,9),true,(131451/1000000)⟩, ⟨areaIndex (0,7,9),true,(127713/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[9],⟨areaIndex (0,2,5),true,(7423/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[420, 17, 19, 460, 470, 22, 453],⟨areaIndex (1,3,8),true,(57529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[421, 18, 20, 461, 43, 17, 6],⟨areaIndex (1,7,8),true,(6241/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[422, 19, 21, 462, 469, 449, 252],⟨areaIndex (2,3,8),true,(169817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[423, 20, 22, 463, 38, 446, 30],⟨areaIndex (2,7,8),true,(32261/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[421, 449, 456, 27, 473, 470, 25],⟨areaIndex (0,4,7),true,(175911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[422, 450, 457, 28, 12, 9, 442],⟨areaIndex (4,5,7),true,(80399/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[422, 43, 24, 5, 460, 450, 32],⟨areaIndex (2,8,9),true,(149309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[422, 441, 18, 459, 20, 46, 31],⟨areaIndex (4,7,8),true,(13499/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[422, 439, 19, 24, 9, 397, 11],⟨areaIndex (2,5,7),false,(594329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[392, 245, 36, 454, 17, 10],⟨areaIndex (1,2,7),true,(152063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[393, 47, 450, 7, 11, 463],⟨areaIndex (1,5,8),true,(118591/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(118591/1000000)⟩, ⟨areaIndex (1,2,7),true,(152063/1000000)⟩, ⟨areaIndex (2,5,7),false,(594329/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(13499/100000)⟩, ⟨areaIndex (2,8,9),true,(149309/1000000)⟩, ⟨areaIndex (4,5,7),true,(80399/500000)⟩,
   ⟨areaIndex (0,4,7),true,(175911/1000000)⟩, ⟨areaIndex (2,7,8),true,(32261/250000)⟩, ⟨areaIndex (2,3,8),true,(169817/500000)⟩,
   ⟨areaIndex (1,7,8),true,(6241/40000)⟩, ⟨areaIndex (1,3,8),true,(57529/250000)⟩, ⟨areaIndex (0,2,5),true,(7423/25000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 440, 7, 451, 458, 448, 447],⟨areaIndex (3,4,8),true,(24421/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 439, 5, 452, 12, 21],⟨areaIndex (0,5,8),true,(102253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[16, 440, 6, 453, 263, 227],⟨areaIndex (3,5,8),true,(37873/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[17, 441, 7, 454, 18, 39],⟨areaIndex (4,5,8),true,(12737/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[17, 443, 446, 9, 481, 15, 479],⟨areaIndex (0,2,7),true,(164049/1000000)⟩⟩, .regular ⟨.polynomial 26,[476, 3, 1],⟨areaIndex (0,4,5),true,(297149/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 29, 448],⟨areaIndex (0,4,9),true,(24789/62500)⟩⟩, .regular ⟨.polynomial 45,[5, 33, 445],⟨areaIndex (0,5,9),true,(421539/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 471, 464],⟨areaIndex (1,2,3),true,(338063/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 18, 449],⟨areaIndex (1,5,7),true,(5744/15625)⟩⟩,
   .regular ⟨.polynomial 53,[10, 35, 448],⟨areaIndex (1,5,9),true,(460001/1000000)⟩⟩, .regular ⟨.polynomial 29,[42, 462, 7],⟨areaIndex (2,4,5),true,(184539/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(184539/500000)⟩, ⟨areaIndex (1,5,9),true,(460001/1000000)⟩, ⟨areaIndex (1,5,7),true,(5744/15625)⟩,
   ⟨areaIndex (1,2,3),true,(338063/1000000)⟩, ⟨areaIndex (0,5,9),true,(421539/1000000)⟩, ⟨areaIndex (0,4,9),true,(24789/62500)⟩,
   ⟨areaIndex (0,4,5),true,(297149/1000000)⟩, ⟨areaIndex (0,2,7),true,(164049/1000000)⟩, ⟨areaIndex (4,5,8),true,(12737/125000)⟩,
   ⟨areaIndex (3,5,8),true,(37873/250000)⟩, ⟨areaIndex (0,5,8),true,(102253/1000000)⟩, ⟨areaIndex (3,4,8),true,(24421/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 30,[463, 19, 452],⟨areaIndex (2,5,7),true,(78761/250000)⟩⟩, .regular ⟨.polynomial 31,[464, 17, 451],⟨areaIndex (2,5,9),true,(335309/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[19, 456, 453],⟨areaIndex (4,5,9),true,(173399/500000)⟩⟩, .regular ⟨.polynomial 32,[18, 457, 452],⟨areaIndex (4,8,9),true,(32099/100000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 3, 28, 472, 410],⟨areaIndex (1,2,7),true,(76043/500000)⟩⟩, .regular ⟨.polynomial 3,[8, 465, 481, 475, 411],⟨areaIndex (1,3,4),true,(55273/250000)⟩⟩,
   .regular ⟨.polynomial 33,[495, 466, 12, 476, 418],⟨areaIndex (0,3,4),true,(8309/50000)⟩⟩, .regular ⟨.polynomial 6,[496, 3, 490, 472, 449],⟨areaIndex (2,4,8),true,(174229/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 458, 12, 471, 34],⟨areaIndex (0,5,8),true,(2557/25000)⟩⟩, .regular ⟨.polynomial 34,[33, 18, 485, 472, 415],⟨areaIndex (1,5,8),true,(118603/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 460, 473, 7, 36],⟨areaIndex (4,5,8),true,(12739/125000)⟩⟩, .regular ⟨.polynomial 36,[481, 13, 471, 6, 11, 486, 417],⟨areaIndex (1,4,7),true,(166519/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(166519/1000000)⟩, ⟨areaIndex (4,5,8),true,(12739/125000)⟩, ⟨areaIndex (1,5,8),true,(118603/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2557/25000)⟩, ⟨areaIndex (2,4,8),true,(174229/1000000)⟩, ⟨areaIndex (0,3,4),true,(8309/50000)⟩,
   ⟨areaIndex (1,3,4),true,(55273/250000)⟩, ⟨areaIndex (1,2,7),true,(76043/500000)⟩, ⟨areaIndex (4,8,9),true,(32099/100000)⟩,
   ⟨areaIndex (4,5,9),true,(173399/500000)⟩, ⟨areaIndex (2,5,9),true,(335309/1000000)⟩, ⟨areaIndex (2,5,7),true,(78761/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 38,[495, 10, 8, 35, 17, 475, 424],⟨areaIndex (0,8,9),true,(226599/1000000)⟩⟩, .regular ⟨.polynomial 50,[49, 11, 9, 37, 42, 476, 425],⟨areaIndex (1,8,9),true,(248571/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[506, 464, 497, 15, 406, 11, 455],⟨areaIndex (1,4,8),true,(20503/200000)⟩⟩, .regular ⟨.polynomial 40,[504, 466, 21, 476, 38, 469, 427],⟨areaIndex (0,7,9),true,(127821/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 467, 492, 477, 40, 473, 422],⟨areaIndex (1,7,9),true,(131467/1000000)⟩⟩, .regular ⟨.polynomial 41,[500, 8, 6],⟨areaIndex (0,4,5),true,(37149/125000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 5, 468],⟨areaIndex (0,5,9),true,(421879/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 494, 487],⟨areaIndex (1,2,3),true,(169043/500000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 10, 9],⟨areaIndex (1,4,5),true,(32303/100000)⟩⟩, .regular ⟨.polynomial 14,[13, 484, 10],⟨areaIndex (2,4,5),true,(369141/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19],⟨areaIndex (2,5,9),false,(326601/500000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(169043/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(169043/500000)⟩, ⟨areaIndex (2,5,9),false,(326601/500000)⟩, ⟨areaIndex (2,4,5),true,(369141/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(32303/100000)⟩, ⟨areaIndex (1,2,3),true,(169043/500000)⟩, ⟨areaIndex (0,5,9),true,(421879/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(37149/125000)⟩, ⟨areaIndex (1,7,9),true,(131467/1000000)⟩, ⟨areaIndex (0,7,9),true,(127821/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(20503/200000)⟩, ⟨areaIndex (1,8,9),true,(248571/1000000)⟩, ⟨areaIndex (0,8,9),true,(226599/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(37149/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[468, 14, 16, 508, 518, 19, 501],⟨areaIndex (1,3,8),true,(23013/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[469, 15, 17, 509, 516, 496, 299],⟨areaIndex (2,3,8),true,(339639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[470, 16, 18, 510, 34, 493, 26],⟨areaIndex (2,7,8),true,(16133/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[468, 496, 503, 23, 520, 517, 21],⟨areaIndex (0,4,7),true,(8797/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[469, 497, 504, 24, 8, 7, 489],⟨areaIndex (4,5,7),true,(160829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[469, 39, 20, 4, 507, 497, 28],⟨areaIndex (2,8,9),true,(37329/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[469, 488, 14, 506, 16, 42, 27],⟨areaIndex (4,7,8),true,(135037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[469, 486, 15, 20, 8, 444, 9],⟨areaIndex (2,5,7),false,(118861/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[439, 292, 32, 501, 13, 9],⟨areaIndex (1,2,7),true,(152099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[440, 43, 497, 7, 10, 510],⟨areaIndex (1,5,8),true,(118611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 487, 7, 498, 505, 495, 494],⟨areaIndex (3,4,8),true,(61053/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(61053/500000)⟩, ⟨areaIndex (1,5,8),true,(118611/1000000)⟩, ⟨areaIndex (1,2,7),true,(152099/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(118861/200000)⟩, ⟨areaIndex (4,7,8),true,(135037/1000000)⟩, ⟨areaIndex (2,8,9),true,(37329/250000)⟩,
   ⟨areaIndex (4,5,7),true,(160829/1000000)⟩, ⟨areaIndex (0,4,7),true,(8797/50000)⟩, ⟨areaIndex (2,7,8),true,(16133/125000)⟩,
   ⟨areaIndex (2,3,8),true,(339639/1000000)⟩, ⟨areaIndex (1,3,8),true,(23013/100000)⟩, ⟨areaIndex (0,2,5),true,(37149/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[13, 486, 5, 499, 11, 17],⟨areaIndex (0,5,8),true,(51189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[14, 487, 6, 500, 15, 34],⟨areaIndex (4,5,8),true,(25483/250000)⟩⟩,
   .regular ⟨.polynomial 26,[521, 1, 0],⟨areaIndex (0,4,5),true,(29731/100000)⟩⟩, .regular ⟨.polynomial 27,[10, 23, 493],⟨areaIndex (0,4,9),true,(396761/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 515, 508],⟨areaIndex (1,2,3),true,(338099/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 27, 491],⟨areaIndex (1,5,9),true,(230091/500000)⟩⟩,
   .regular ⟨.polynomial 29,[34, 505, 4],⟨areaIndex (2,4,5),true,(369161/1000000)⟩⟩, .regular ⟨.polynomial 31,[506, 12, 493],⟨areaIndex (2,5,9),true,(83829/250000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 498, 495],⟨areaIndex (4,5,9),true,(346829/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 499, 494],⟨areaIndex (4,8,9),true,(321037/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[535, 506, 7, 516, 458],⟨areaIndex (0,3,4),true,(83121/500000)⟩⟩, .regular ⟨.polynomial 6,[536, 1, 530, 512, 489],⟨areaIndex (2,4,8),true,(174251/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(174251/1000000)⟩, ⟨areaIndex (0,3,4),true,(83121/500000)⟩, ⟨areaIndex (4,8,9),true,(321037/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(346829/1000000)⟩, ⟨areaIndex (2,5,9),true,(83829/250000)⟩, ⟨areaIndex (2,4,5),true,(369161/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(230091/500000)⟩, ⟨areaIndex (1,2,3),true,(338099/1000000)⟩, ⟨areaIndex (0,4,9),true,(396761/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(29731/100000)⟩, ⟨areaIndex (4,5,8),true,(25483/250000)⟩, ⟨areaIndex (0,5,8),true,(51189/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 35,[5, 498, 511, 3, 25],⟨areaIndex (4,5,8),true,(101939/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 512, 13, 24, 532, 322, 461],⟨areaIndex (0,3,8),true,(162421/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[533, 6, 4, 25, 10, 513, 462],⟨areaIndex (0,8,9),true,(113379/500000)⟩⟩, .regular ⟨.polynomial 54,[543, 501, 534, 9, 443, 6, 492],⟨areaIndex (1,4,8),true,(51269/500000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 503, 528, 513, 28, 509, 458],⟨areaIndex (1,7,9),true,(32869/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 516, 4],⟨areaIndex (2,4,5),true,(36919/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[492, 511, 1, 529, 446, 4, 3],⟨areaIndex (0,7,8),true,(129101/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(129101/1000000)⟩, ⟨areaIndex (2,4,5),true,(36919/100000)⟩, ⟨areaIndex (1,7,9),true,(32869/250000)⟩,
   ⟨areaIndex (1,4,8),true,(51269/500000)⟩, ⟨areaIndex (0,8,9),true,(113379/500000)⟩, ⟨areaIndex (0,3,8),true,(162421/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(101939/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(133473609839/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(129101/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(51269/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(36919/100000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(61053/500000)⟩, ⟨areaIndex (3,7,8),true,(102907/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmpmpStage2
