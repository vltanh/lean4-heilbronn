module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(684173/1000000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((327059/1000000),(378263/500000)), ((24103/200000),(556079/1000000)), ((9/40),(94299/125000)), ((186657/500000),(35443/40000)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(12039905583/20000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(146049382763/200000000000)⟩, ⟨areaIndex (0,1,3),false,(386921743497/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37871881/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12039905583/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (146049382763/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (386921743497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 1 2 4 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 2 1 3 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 0 3 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 8 0 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 1 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 8 0 4 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 7 0 1 2 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 0 1 4 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 1 3 4 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 1 3 4 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 0 2 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 7 9 0 1 2 4

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,3,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,3,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 5 2 4 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,2,4,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 49, 30],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 50, 16],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 38, 19],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 54, 63, 60, 15],⟨areaIndex (0,2,5),true,(100227/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 52, 65, 59, 15],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[62, 51, 60, 55, 12],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 45, 66, 51, 19],⟨areaIndex (1,2,5),true,(53183/500000)⟩⟩, .regular ⟨.polynomial 7,[69, 36, 64, 48, 12],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 44, 57, 52, 20],⟨areaIndex (2,4,8),true,(24783/200000)⟩⟩, .regular ⟨.polynomial 9,[2, 28, 48, 36, 10],⟨areaIndex (1,5,8),true,(2363/12500)⟩⟩,
   .regular ⟨.polynomial 10,[41, 29, 37, 33, 11],⟨areaIndex (4,5,8),true,(95573/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 31, 59, 43, 19],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (4,5,8),true,(95573/1000000)⟩, ⟨areaIndex (1,5,8),true,(2363/12500)⟩,
   ⟨areaIndex (2,4,8),true,(24783/200000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(53183/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,2,5),true,(100227/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(695577/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[1, 74, 39, 73, 3, 72, 12],⟨areaIndex (0,1,8),true,(111451/1000000)⟩⟩, .regular ⟨.polynomial 13,[53, 69, 34, 75, 49, 71, 24],⟨areaIndex (1,3,8),true,(51689/500000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 6, 40, 62, 5, 60, 12],⟨areaIndex (2,4,7),true,(61111/500000)⟩⟩, .regular ⟨.polynomial 15,[43, 1, 41, 54, 42, 53, 21],⟨areaIndex (5,7,8),true,(16557/125000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 51, 36, 75, 64, 54, 24],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩, .regular ⟨.polynomial 17,[75, 53, 51, 4, 71, 59, 28],⟨areaIndex (1,3,8),true,(29051/200000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 44, 37, 61, 0, 46, 15],⟨areaIndex (2,3,7),true,(56443/500000)⟩⟩, .regular ⟨.polynomial 19,[69, 43, 65, 10, 67, 45, 18],⟨areaIndex (4,7,9),true,(146659/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[82, 42, 77, 58, 81, 1, 25],⟨areaIndex (0,3,7),true,(5397/40000)⟩⟩, .regular ⟨.polynomial 21,[55, 5, 44, 47, 54, 37, 21],⟨areaIndex (3,7,8),true,(20163/200000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 71, 58],⟨areaIndex (0,1,4),true,(297451/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 70, 49],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(297451/1000000)⟩, ⟨areaIndex (3,7,8),true,(20163/200000)⟩,
   ⟨areaIndex (0,3,7),true,(5397/40000)⟩, ⟨areaIndex (4,7,9),true,(146659/1000000)⟩, ⟨areaIndex (2,3,7),true,(56443/500000)⟩,
   ⟨areaIndex (1,3,8),true,(29051/200000)⟩, ⟨areaIndex (1,4,7),true,(125947/1000000)⟩, ⟨areaIndex (5,7,8),true,(16557/125000)⟩,
   ⟨areaIndex (2,4,7),true,(61111/500000)⟩, ⟨areaIndex (1,3,8),true,(51689/500000)⟩, ⟨areaIndex (0,1,8),true,(111451/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3, 70, 42],⟨areaIndex (0,3,9),true,(12837/40000)⟩⟩, .regular ⟨.polynomial 25,[68, 63, 6],⟨areaIndex (1,2,3),true,(149443/500000)⟩⟩,
   .regular ⟨.polynomial 26,[69, 9, 11],⟨areaIndex (1,2,4),true,(341169/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 62, 7],⟨areaIndex (1,4,9),true,(182803/500000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 13, 56],⟨areaIndex (4,5,7),false,(133271/200000)⟩⟩, .regular ⟨.polynomial 29,[57, 55, 13],⟨areaIndex (2,5,8),true,(39807/125000)⟩⟩,
   .regular ⟨.polynomial 30,[49, 8, 14],⟨areaIndex (3,5,7),true,(326271/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 47, 15],⟨areaIndex (4,5,7),true,(321029/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(149443/500000)⟩⟩, .regular ⟨.polynomial 33,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[46, 70, 83, 21, 96, 45],⟨areaIndex (0,2,8),false,(645189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[47, 71, 84, 22, 30, 42],⟨areaIndex (0,8,9),false,(642887/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(642887/1000000)⟩, ⟨areaIndex (0,2,8),false,(645189/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(149443/500000)⟩, ⟨areaIndex (4,5,7),true,(321029/1000000)⟩, ⟨areaIndex (3,5,7),true,(326271/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(39807/125000)⟩, ⟨areaIndex (4,5,7),false,(133271/200000)⟩, ⟨areaIndex (1,4,9),true,(182803/500000)⟩,
   ⟨areaIndex (1,2,4),true,(341169/1000000)⟩, ⟨areaIndex (1,2,3),true,(149443/500000)⟩, ⟨areaIndex (0,3,9),true,(12837/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[48, 72, 85, 23, 93, 9],⟨areaIndex (2,4,8),true,(131833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[49, 73, 86, 24, 33, 4, 37],⟨areaIndex (2,5,8),false,(151551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[50, 74, 87, 25, 13, 75, 58],⟨areaIndex (3,8,9),true,(29143/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[51, 75, 88, 26, 87, 11],⟨areaIndex (4,8,9),true,(26989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[5, 66, 87, 34, 94, 74, 61],⟨areaIndex (3,4,7),true,(4939/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 67, 88, 35, 16, 73, 2],⟨areaIndex (3,7,9),true,(67127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 68, 89, 36, 90, 30, 2],⟨areaIndex (4,7,9),true,(46603/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[53, 64, 92, 95, 102, 81, 26],⟨areaIndex (1,7,8),true,(98089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[51, 1, 90, 94, 101, 36],⟨areaIndex (0,2,7),true,(51617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[52, 2, 91, 95, 52],⟨areaIndex (0,4,7),false,(24029/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 60, 92, 93, 108, 88, 87],⟨areaIndex (1,2,7),true,(59953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[53, 28, 85, 0, 24, 104, 101],⟨areaIndex (0,4,7),true,(337613/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(337613/1000000)⟩, ⟨areaIndex (1,2,7),true,(59953/500000)⟩, ⟨areaIndex (0,4,7),false,(24029/40000)⟩,
   ⟨areaIndex (0,2,7),true,(51617/500000)⟩, ⟨areaIndex (1,7,8),true,(98089/1000000)⟩, ⟨areaIndex (4,7,9),true,(46603/250000)⟩,
   ⟨areaIndex (3,7,9),true,(67127/500000)⟩, ⟨areaIndex (3,4,7),true,(4939/40000)⟩, ⟨areaIndex (4,8,9),true,(26989/200000)⟩,
   ⟨areaIndex (3,8,9),true,(29143/200000)⟩, ⟨areaIndex (2,5,8),false,(151551/250000)⟩, ⟨areaIndex (2,4,8),true,(131833/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[54, 29, 86, 1, 35, 24, 100],⟨areaIndex (0,7,8),true,(122241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[52, 7, 84, 87, 85, 70, 9],⟨areaIndex (4,7,8),true,(98541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[52, 39, 40, 86, 24, 84, 83],⟨areaIndex (2,3,8),true,(99353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[53, 40, 41, 87, 89, 10, 20],⟨areaIndex (3,7,8),true,(124143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[18, 71, 22, 1, 48, 105],⟨areaIndex (0,5,8),true,(27059/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[19, 72, 23, 2, 20, 92],⟨areaIndex (1,5,8),true,(3043/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[20, 73, 24, 3, 20],⟨areaIndex (2,3,8),false,(61943/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 74, 25, 4, 86, 78],⟨areaIndex (4,5,8),true,(103813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[56, 24, 84, 41, 118, 33, 116],⟨areaIndex (0,1,7),true,(14321/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[57, 1, 27, 20, 119, 34, 117],⟨areaIndex (0,1,8),true,(83427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 42, 84, 86, 91, 7],⟨areaIndex (2,3,7),true,(136953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[21, 43, 85, 87, 90, 22],⟨areaIndex (2,4,7),true,(63347/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(63347/500000)⟩, ⟨areaIndex (2,3,7),true,(136953/1000000)⟩, ⟨areaIndex (0,1,8),true,(83427/500000)⟩,
   ⟨areaIndex (0,1,7),true,(14321/125000)⟩, ⟨areaIndex (4,5,8),true,(103813/1000000)⟩, ⟨areaIndex (2,3,8),false,(61943/125000)⟩,
   ⟨areaIndex (1,5,8),true,(3043/12500)⟩, ⟨areaIndex (0,5,8),true,(27059/250000)⟩, ⟨areaIndex (3,7,8),true,(124143/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(99353/500000)⟩, ⟨areaIndex (4,7,8),true,(98541/1000000)⟩, ⟨areaIndex (0,7,8),true,(122241/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[31, 44, 10, 4, 94, 93, 1],⟨areaIndex (2,3,8),true,(103213/500000)⟩⟩, .regular ⟨.polynomial 34,[87, 11],⟨areaIndex (0,2,4),true,(698391/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 76],⟨areaIndex (0,4,9),true,(698391/1000000)⟩⟩, .regular ⟨.polynomial 36,[89, 11],⟨areaIndex (2,3,5),true,(723993/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[90, 14],⟨areaIndex (2,4,5),true,(698391/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 114, 101],⟨areaIndex (0,1,4),true,(176427/500000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 17, 92],⟨areaIndex (0,2,8),true,(12739/40000)⟩⟩, .regular ⟨.polynomial 40,[119, 14, 86],⟨areaIndex (0,3,5),true,(73559/250000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 51, 8],⟨areaIndex (1,2,4),true,(372547/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 25, 95],⟨areaIndex (1,2,8),true,(62199/200000)⟩⟩,
   .regular ⟨.polynomial 43,[53, 105, 27],⟨areaIndex (1,4,9),true,(405359/1000000)⟩⟩, .regular ⟨.polynomial 44,[90, 19, 55],⟨areaIndex (3,5,7),true,(349599/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(349599/1000000)⟩, ⟨areaIndex (1,4,9),true,(405359/1000000)⟩, ⟨areaIndex (1,2,8),true,(62199/200000)⟩,
   ⟨areaIndex (1,2,4),true,(372547/1000000)⟩, ⟨areaIndex (0,3,5),true,(73559/250000)⟩, ⟨areaIndex (0,2,8),true,(12739/40000)⟩,
   ⟨areaIndex (0,1,4),true,(176427/500000)⟩, ⟨areaIndex (2,4,5),true,(698391/1000000)⟩, ⟨areaIndex (2,3,5),true,(723993/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(698391/1000000)⟩, ⟨areaIndex (0,2,4),true,(698391/1000000)⟩, ⟨areaIndex (2,3,8),true,(103213/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[10, 118, 64, 24, 79],⟨areaIndex (0,2,7),true,(5499/50000)⟩⟩, .regular ⟨.polynomial 7,[135, 61, 11, 114, 78],⟨areaIndex (0,2,9),true,(759/8000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 100, 13, 102, 36],⟨areaIndex (2,3,7),true,(142739/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 111, 124, 6, 87],⟨areaIndex (2,4,8),true,(34097/250000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 96, 130, 5, 83],⟨areaIndex (1,3,4),true,(165781/1000000)⟩⟩, .regular ⟨.polynomial 47,[126, 34, 14, 27, 31],⟨areaIndex (4,8,9),true,(7171/50000)⟩⟩,
   .regular ⟨.polynomial 48,[138, 14, 10, 45, 82],⟨areaIndex (0,2,5),true,(31363/200000)⟩⟩, .regular ⟨.polynomial 49,[46, 7, 118, 107, 45],⟨areaIndex (1,5,7),true,(177347/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 99, 50, 103, 46],⟨areaIndex (4,5,8),true,(104263/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 100, 133, 51, 26],⟨areaIndex (0,5,8),true,(59767/500000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 102, 19, 114, 90],⟨areaIndex (2,4,9),true,(23431/250000)⟩⟩, .regular ⟨.polynomial 14,[33, 9, 109, 20, 7, 129, 47],⟨areaIndex (2,4,7),true,(135301/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(135301/1000000)⟩, ⟨areaIndex (2,4,9),true,(23431/250000)⟩, ⟨areaIndex (0,5,8),true,(59767/500000)⟩,
   ⟨areaIndex (4,5,8),true,(104263/1000000)⟩, ⟨areaIndex (1,5,7),true,(177347/1000000)⟩, ⟨areaIndex (0,2,5),true,(31363/200000)⟩,
   ⟨areaIndex (4,8,9),true,(7171/50000)⟩, ⟨areaIndex (1,3,4),true,(165781/1000000)⟩, ⟨areaIndex (2,4,8),true,(34097/250000)⟩,
   ⟨areaIndex (2,3,7),true,(142739/1000000)⟩, ⟨areaIndex (0,2,9),true,(759/8000)⟩, ⟨areaIndex (0,2,7),true,(5499/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[112, 66, 110, 123, 54, 122, 90],⟨areaIndex (5,7,8),true,(28671/200000)⟩⟩, .regular ⟨.polynomial 51,[19, 55, 121, 6, 134, 52, 85],⟨areaIndex (0,1,8),true,(10971/62500)⟩⟩,
   .regular ⟨.polynomial 52,[9, 114, 45, 53, 124, 21, 52],⟨areaIndex (1,4,7),true,(129297/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 57, 108, 54, 123, 23, 87],⟨areaIndex (1,3,8),true,(10487/62500)⟩⟩,
   .regular ⟨.polynomial 20,[150, 47, 26, 126, 22, 13, 93],⟨areaIndex (0,3,7),true,(81713/500000)⟩⟩, .regular ⟨.polynomial 54,[6, 40, 26, 115, 15, 39, 100],⟨areaIndex (7,8,9),true,(24319/250000)⟩⟩,
   .regular ⟨.polynomial 55,[152, 47, 21, 136, 24, 115, 101],⟨areaIndex (1,7,9),true,(96189/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 140, 127],⟨areaIndex (0,1,4),true,(5649/15625)⟩⟩,
   .regular ⟨.polynomial 23,[19, 43, 118],⟨areaIndex (0,2,8),true,(325221/1000000)⟩⟩, .regular ⟨.polynomial 56,[145, 11, 112],⟨areaIndex (0,3,5),true,(152767/500000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 140, 52],⟨areaIndex (0,3,9),true,(9767/25000)⟩⟩, .regular ⟨.polynomial 25,[48, 133, 20],⟨areaIndex (1,2,3),true,(71129/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(71129/200000)⟩, ⟨areaIndex (0,3,9),true,(9767/25000)⟩, ⟨areaIndex (0,3,5),true,(152767/500000)⟩,
   ⟨areaIndex (0,2,8),true,(325221/1000000)⟩, ⟨areaIndex (0,1,4),true,(5649/15625)⟩, ⟨areaIndex (1,7,9),true,(96189/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(24319/250000)⟩, ⟨areaIndex (0,3,7),true,(81713/500000)⟩, ⟨areaIndex (1,3,8),true,(10487/62500)⟩,
   ⟨areaIndex (1,4,7),true,(129297/1000000)⟩, ⟨areaIndex (0,1,8),true,(10971/62500)⟩, ⟨areaIndex (5,7,8),true,(28671/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[49, 9, 12],⟨areaIndex (1,2,4),true,(48063/125000)⟩⟩, .regular ⟨.polynomial 57,[135, 6, 55],⟨areaIndex (1,3,9),true,(323443/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[98, 14, 126],⟨areaIndex (4,5,7),false,(163319/250000)⟩⟩, .regular ⟨.polynomial 29,[127, 125, 14],⟨areaIndex (2,5,8),true,(65871/200000)⟩⟩,
   .regular ⟨.polynomial 30,[119, 48, 15],⟨areaIndex (3,5,7),true,(180249/500000)⟩⟩, .regular ⟨.polynomial 31,[20, 51, 16],⟨areaIndex (4,5,7),true,(346159/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(71129/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[115, 139, 152, 17, 41, 6],⟨areaIndex (2,4,8),true,(137911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[116, 140, 153, 18, 25, 1, 104],⟨areaIndex (2,5,8),false,(591769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[117, 141, 154, 19, 10, 7, 125],⟨areaIndex (3,8,9),true,(80129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[117, 2, 155, 13, 32, 113],⟨areaIndex (0,8,9),false,(127919/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[72, 133, 58, 34, 161, 141, 128],⟨areaIndex (3,4,7),true,(124627/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(124627/1000000)⟩, ⟨areaIndex (0,8,9),false,(127919/200000)⟩, ⟨areaIndex (3,8,9),true,(80129/500000)⟩,
   ⟨areaIndex (2,5,8),false,(591769/1000000)⟩, ⟨areaIndex (2,4,8),true,(137911/1000000)⟩, ⟨areaIndex (1,2,5),true,(71129/200000)⟩,
   ⟨areaIndex (4,5,7),true,(346159/1000000)⟩, ⟨areaIndex (3,5,7),true,(180249/500000)⟩, ⟨areaIndex (2,5,8),true,(65871/200000)⟩,
   ⟨areaIndex (4,5,7),false,(163319/250000)⟩, ⟨areaIndex (1,3,9),true,(323443/1000000)⟩, ⟨areaIndex (1,2,4),true,(48063/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[73, 134, 59, 35, 13, 140, 2],⟨areaIndex (3,7,9),true,(147373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[74, 135, 60, 36, 46, 26, 31],⟨areaIndex (4,7,9),true,(94677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[119, 129, 28, 162, 53, 148, 30],⟨areaIndex (1,7,8),true,(104191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[65, 61, 62, 160, 48, 1],⟨areaIndex (4,8,9),true,(35969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[119, 2, 158, 64, 119],⟨areaIndex (0,4,7),false,(597783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 23, 159, 64, 175, 43, 154],⟨areaIndex (1,2,7),true,(124697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[120, 39, 152, 0, 22, 52, 168],⟨areaIndex (0,4,7),true,(22011/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[121, 40, 153, 1, 29, 22, 167],⟨areaIndex (0,7,8),true,(70547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[119, 7, 25, 154, 152, 137, 4],⟨areaIndex (4,7,8),true,(99721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[119, 36, 63, 153, 21, 151, 53],⟨areaIndex (2,3,8),true,(105181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[120, 37, 64, 154, 156, 10, 17],⟨areaIndex (3,7,8),true,(4061/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[85, 138, 19, 1, 40, 25],⟨areaIndex (0,5,8),true,(63513/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(63513/500000)⟩, ⟨areaIndex (3,7,8),true,(4061/31250)⟩, ⟨areaIndex (2,3,8),true,(105181/500000)⟩,
   ⟨areaIndex (4,7,8),true,(99721/1000000)⟩, ⟨areaIndex (0,7,8),true,(70547/500000)⟩, ⟨areaIndex (0,4,7),true,(22011/62500)⟩,
   ⟨areaIndex (1,2,7),true,(124697/1000000)⟩, ⟨areaIndex (0,4,7),false,(597783/1000000)⟩, ⟨areaIndex (4,8,9),true,(35969/250000)⟩,
   ⟨areaIndex (1,7,8),true,(104191/1000000)⟩, ⟨areaIndex (4,7,9),true,(94677/500000)⟩, ⟨areaIndex (3,7,9),true,(147373/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[86, 139, 20, 2, 17, 159],⟨areaIndex (1,5,8),true,(128271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[87, 140, 21, 3, 56, 144],⟨areaIndex (4,5,8),true,(5269/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[122, 20, 150, 38, 184, 30, 182],⟨areaIndex (0,1,7),true,(7583/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[123, 21, 151, 39, 89, 146],⟨areaIndex (3,5,7),false,(132461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[124, 2, 24, 20, 186, 32, 184],⟨areaIndex (0,1,8),true,(48331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 40, 151, 153, 61, 7],⟨areaIndex (2,3,7),true,(146839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[27, 41, 9, 4, 160, 62, 0],⟨areaIndex (2,3,8),true,(43089/200000)⟩⟩, .regular ⟨.polynomial 34,[153, 10],⟨areaIndex (0,2,4),true,(699571/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 38],⟨areaIndex (0,4,9),true,(703847/1000000)⟩⟩, .regular ⟨.polynomial 36,[155, 10],⟨areaIndex (2,3,5),true,(364901/500000)⟩⟩,
   .regular ⟨.polynomial 37,[156, 13],⟨areaIndex (2,4,5),true,(699571/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 180, 167],⟨areaIndex (0,1,4),true,(94831/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(94831/250000)⟩, ⟨areaIndex (2,4,5),true,(699571/1000000)⟩, ⟨areaIndex (2,3,5),true,(364901/500000)⟩,
   ⟨areaIndex (0,4,9),true,(703847/1000000)⟩, ⟨areaIndex (0,2,4),true,(699571/1000000)⟩, ⟨areaIndex (2,3,8),true,(43089/200000)⟩,
   ⟨areaIndex (2,3,7),true,(146839/1000000)⟩, ⟨areaIndex (0,1,8),true,(48331/250000)⟩, ⟨areaIndex (3,5,7),false,(132461/200000)⟩,
   ⟨areaIndex (0,1,7),true,(7583/62500)⟩, ⟨areaIndex (4,5,8),true,(5269/50000)⟩, ⟨areaIndex (1,5,8),true,(128271/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[184, 12, 151],⟨areaIndex (0,3,5),true,(156513/500000)⟩⟩, .regular ⟨.polynomial 41,[19, 46, 49],⟨areaIndex (1,2,4),true,(77859/200000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 23, 160],⟨areaIndex (1,2,8),true,(10059/31250)⟩⟩, .regular ⟨.polynomial 44,[154, 16, 50],⟨areaIndex (3,5,7),true,(366307/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 182, 62, 21, 143],⟨areaIndex (0,2,7),true,(111883/1000000)⟩⟩, .regular ⟨.polynomial 7,[199, 54, 9, 178, 142],⟨areaIndex (0,2,9),true,(95087/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 164, 11, 166, 33],⟨areaIndex (2,3,7),true,(148551/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 173, 193, 5, 150],⟨areaIndex (1,3,4),true,(87079/500000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 176, 189, 6, 152],⟨areaIndex (2,4,8),true,(138671/1000000)⟩⟩, .regular ⟨.polynomial 47,[190, 31, 12, 24, 28],⟨areaIndex (4,8,9),true,(146873/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[202, 12, 9, 39, 146],⟨areaIndex (0,2,5),true,(11311/62500)⟩⟩, .regular ⟨.polynomial 59,[0, 162, 10, 43, 109],⟨areaIndex (0,5,8),true,(2066/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2066/15625)⟩, ⟨areaIndex (0,2,5),true,(11311/62500)⟩, ⟨areaIndex (4,8,9),true,(146873/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(138671/1000000)⟩, ⟨areaIndex (1,3,4),true,(87079/500000)⟩, ⟨areaIndex (2,3,7),true,(148551/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(95087/1000000)⟩, ⟨areaIndex (0,2,7),true,(111883/1000000)⟩, ⟨areaIndex (3,5,7),true,(366307/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(10059/31250)⟩, ⟨areaIndex (1,2,4),true,(77859/200000)⟩, ⟨areaIndex (0,3,5),true,(156513/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[41, 8, 183, 172, 110],⟨areaIndex (1,5,7),true,(12861/62500)⟩⟩, .regular ⟨.polynomial 10,[14, 164, 45, 168, 111],⟨areaIndex (4,5,8),true,(105501/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 166, 17, 178, 154],⟨areaIndex (2,4,9),true,(94393/1000000)⟩⟩, .regular ⟨.polynomial 14,[30, 9, 173, 18, 6, 193, 40],⟨areaIndex (2,4,7),true,(137331/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[176, 60, 174, 187, 48, 186, 154],⟨areaIndex (5,7,8),true,(36959/250000)⟩⟩, .regular ⟨.polynomial 51,[17, 49, 185, 6, 198, 46, 149],⟨areaIndex (0,1,8),true,(49581/250000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 178, 42, 47, 188, 19, 116],⟨areaIndex (1,4,7),true,(17307/125000)⟩⟩, .regular ⟨.polynomial 53,[11, 51, 172, 48, 187, 21, 151],⟨areaIndex (1,3,8),true,(179571/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 171, 35, 22, 178, 175, 28],⟨areaIndex (2,4,8),true,(71113/500000)⟩⟩, .regular ⟨.polynomial 20,[215, 45, 25, 191, 21, 14, 158],⟨areaIndex (0,3,7),true,(171417/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 38, 25, 180, 16, 37, 165],⟨areaIndex (7,8,9),true,(50057/500000)⟩⟩, .regular ⟨.polynomial 55,[217, 45, 21, 201, 23, 180, 166],⟨areaIndex (1,7,9),true,(101059/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(101059/1000000)⟩, ⟨areaIndex (7,8,9),true,(50057/500000)⟩, ⟨areaIndex (0,3,7),true,(171417/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(71113/500000)⟩, ⟨areaIndex (1,3,8),true,(179571/1000000)⟩, ⟨areaIndex (1,4,7),true,(17307/125000)⟩,
   ⟨areaIndex (0,1,8),true,(49581/250000)⟩, ⟨areaIndex (5,7,8),true,(36959/250000)⟩, ⟨areaIndex (2,4,7),true,(137331/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(94393/1000000)⟩, ⟨areaIndex (4,5,8),true,(105501/1000000)⟩, ⟨areaIndex (1,5,7),true,(12861/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[6, 205, 192],⟨areaIndex (0,1,4),true,(96081/250000)⟩⟩, .regular ⟨.polynomial 23,[20, 41, 183],⟨areaIndex (0,2,8),true,(345977/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[210, 14, 177],⟨areaIndex (0,3,5),true,(19889/62500)⟩⟩, .regular ⟨.polynomial 24,[5, 205, 50],⟨areaIndex (0,3,9),true,(41179/100000)⟩⟩,
   .regular ⟨.polynomial 25,[46, 198, 21],⟨areaIndex (1,2,3),true,(45781/125000)⟩⟩, .regular ⟨.polynomial 57,[199, 5, 52],⟨areaIndex (1,3,9),true,(42679/125000)⟩⟩,
   .regular ⟨.polynomial 28,[162, 14, 190],⟨areaIndex (4,5,7),false,(325623/500000)⟩⟩, .regular ⟨.polynomial 29,[191, 189, 14],⟨areaIndex (2,5,8),true,(83459/250000)⟩⟩,
   .regular ⟨.polynomial 30,[183, 45, 15],⟨areaIndex (3,5,7),true,(92697/250000)⟩⟩, .regular ⟨.polynomial 31,[19, 48, 16],⟨areaIndex (4,5,7),true,(176529/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(45781/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[179, 203, 216, 17, 24, 0, 167],⟨areaIndex (2,5,8),false,(587341/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(587341/1000000)⟩, ⟨areaIndex (1,2,5),true,(45781/125000)⟩, ⟨areaIndex (4,5,7),true,(176529/500000)⟩,
   ⟨areaIndex (3,5,7),true,(92697/250000)⟩, ⟨areaIndex (2,5,8),true,(83459/250000)⟩, ⟨areaIndex (4,5,7),false,(325623/500000)⟩,
   ⟨areaIndex (1,3,9),true,(42679/125000)⟩, ⟨areaIndex (1,2,3),true,(45781/125000)⟩, ⟨areaIndex (0,3,9),true,(41179/100000)⟩,
   ⟨areaIndex (0,3,5),true,(19889/62500)⟩, ⟨areaIndex (0,2,8),true,(345977/1000000)⟩, ⟨areaIndex (0,1,4),true,(96081/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[180, 204, 217, 18, 8, 6, 188],⟨areaIndex (3,8,9),true,(82619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[180, 16, 218, 11, 31, 176],⟨areaIndex (0,8,9),false,(127053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[135, 196, 54, 33, 224, 204, 191],⟨areaIndex (3,4,7),true,(12537/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[136, 197, 55, 34, 11, 203, 2],⟨areaIndex (3,7,9),true,(75739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[137, 198, 56, 35, 43, 25, 30],⟨areaIndex (4,7,9),true,(95671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[182, 192, 29, 225, 50, 211, 28],⟨areaIndex (1,7,8),true,(107909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[61, 57, 58, 223, 45, 1],⟨areaIndex (4,8,9),true,(73591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[182, 2, 221, 60, 182],⟨areaIndex (0,4,7),false,(119159/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 21, 222, 60, 238, 41, 217],⟨areaIndex (1,2,7),true,(31627/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[183, 38, 215, 0, 20, 49, 231],⟨areaIndex (0,4,7),true,(357903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[184, 39, 216, 1, 28, 20, 230],⟨areaIndex (0,7,8),true,(29889/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[182, 7, 23, 217, 215, 200, 4],⟨areaIndex (4,7,8),true,(50079/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(50079/500000)⟩, ⟨areaIndex (0,7,8),true,(29889/200000)⟩, ⟨areaIndex (0,4,7),true,(357903/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31627/250000)⟩, ⟨areaIndex (0,4,7),false,(119159/200000)⟩, ⟨areaIndex (4,8,9),true,(73591/500000)⟩,
   ⟨areaIndex (1,7,8),true,(107909/1000000)⟩, ⟨areaIndex (4,7,9),true,(95671/500000)⟩, ⟨areaIndex (3,7,9),true,(75739/500000)⟩,
   ⟨areaIndex (3,4,7),true,(12537/100000)⟩, ⟨areaIndex (0,8,9),false,(127053/200000)⟩, ⟨areaIndex (3,8,9),true,(82619/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[182, 34, 59, 216, 218, 9, 15],⟨areaIndex (3,7,8),true,(32931/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[147, 200, 17, 54, 38, 22],⟨areaIndex (0,5,8),true,(33921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[148, 201, 18, 55, 15, 221],⟨areaIndex (1,5,8),true,(16289/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[149, 202, 19, 56, 52, 206],⟨areaIndex (4,5,8),true,(105961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[184, 18, 212, 36, 246, 27, 244],⟨areaIndex (0,1,7),true,(30933/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[185, 19, 213, 37, 151, 208],⟨areaIndex (3,5,7),false,(82527/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[186, 2, 22, 33, 248, 29, 246],⟨areaIndex (0,1,8),true,(101659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 38, 213, 215, 57, 60],⟨areaIndex (2,3,7),true,(149671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 39, 8, 4, 222, 58, 0],⟨areaIndex (2,3,8),true,(217533/1000000)⟩⟩, .regular ⟨.polynomial 34,[215, 9],⟨areaIndex (0,2,4),true,(87501/125000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 35],⟨areaIndex (0,4,9),true,(353561/500000)⟩⟩, .regular ⟨.polynomial 36,[217, 10],⟨areaIndex (2,3,5),true,(365787/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(365787/500000)⟩, ⟨areaIndex (0,4,9),true,(353561/500000)⟩, ⟨areaIndex (0,2,4),true,(87501/125000)⟩,
   ⟨areaIndex (2,3,8),true,(217533/1000000)⟩, ⟨areaIndex (2,3,7),true,(149671/1000000)⟩, ⟨areaIndex (0,1,8),true,(101659/500000)⟩,
   ⟨areaIndex (3,5,7),false,(82527/125000)⟩, ⟨areaIndex (0,1,7),true,(30933/250000)⟩, ⟨areaIndex (4,5,8),true,(105961/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(16289/62500)⟩, ⟨areaIndex (0,5,8),true,(33921/250000)⟩, ⟨areaIndex (3,7,8),true,(32931/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[218, 12],⟨areaIndex (2,4,5),true,(87501/125000)⟩⟩, .regular ⟨.polynomial 38,[6, 242, 229],⟨areaIndex (0,1,4),true,(194659/500000)⟩⟩,
   .regular ⟨.polynomial 40,[246, 12, 213],⟨areaIndex (0,3,5),true,(80421/250000)⟩⟩, .regular ⟨.polynomial 41,[18, 44, 47],⟨areaIndex (1,2,4),true,(80459/200000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 22, 222],⟨areaIndex (1,2,8),true,(327417/1000000)⟩⟩, .regular ⟨.polynomial 44,[216, 16, 48],⟨areaIndex (3,5,7),true,(4657/12500)⟩⟩,
   .regular ⟨.polynomial 5,[8, 244, 60, 20, 205],⟨areaIndex (0,2,7),true,(112633/1000000)⟩⟩, .regular ⟨.polynomial 7,[261, 52, 9, 240, 204],⟨areaIndex (0,2,9),true,(95219/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 226, 11, 228, 32],⟨areaIndex (2,3,7),true,(75141/500000)⟩⟩, .regular ⟨.polynomial 58,[7, 235, 255, 5, 212],⟨areaIndex (1,3,4),true,(35923/200000)⟩⟩,
   .regular ⟨.polynomial 47,[251, 29, 11, 22, 26],⟨areaIndex (4,8,9),true,(7437/50000)⟩⟩, .regular ⟨.polynomial 48,[263, 11, 8, 36, 207],⟨areaIndex (0,2,5),true,(187697/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(187697/1000000)⟩, ⟨areaIndex (4,8,9),true,(7437/50000)⟩, ⟨areaIndex (1,3,4),true,(35923/200000)⟩,
   ⟨areaIndex (2,3,7),true,(75141/500000)⟩, ⟨areaIndex (0,2,9),true,(95219/1000000)⟩, ⟨areaIndex (0,2,7),true,(112633/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4657/12500)⟩, ⟨areaIndex (1,2,8),true,(327417/1000000)⟩, ⟨areaIndex (1,2,4),true,(80459/200000)⟩,
   ⟨areaIndex (0,3,5),true,(80421/250000)⟩, ⟨areaIndex (0,1,4),true,(194659/500000)⟩, ⟨areaIndex (2,4,5),true,(87501/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 59,[0, 223, 9, 40, 170],⟨areaIndex (0,5,8),true,(68823/500000)⟩⟩, .regular ⟨.polynomial 49,[38, 7, 244, 233, 171],⟨areaIndex (1,5,7),true,(212583/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 225, 42, 229, 172],⟨areaIndex (4,5,8),true,(53003/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 227, 16, 239, 215],⟨areaIndex (2,4,9),true,(23699/250000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 8, 234, 17, 55, 254, 38],⟨areaIndex (2,4,7),true,(139353/1000000)⟩⟩, .regular ⟨.polynomial 15,[237, 57, 235, 248, 45, 247, 215],⟨areaIndex (5,7,8),true,(30003/200000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 46, 246, 6, 259, 43, 210],⟨areaIndex (0,1,8),true,(25733/125000)⟩⟩, .regular ⟨.polynomial 52,[9, 239, 40, 44, 249, 18, 177],⟨areaIndex (1,4,7),true,(140817/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 48, 233, 45, 248, 20, 212],⟨areaIndex (1,3,8),true,(45957/250000)⟩⟩, .regular ⟨.polynomial 60,[4, 232, 33, 21, 239, 236, 27],⟨areaIndex (2,4,8),true,(143713/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[276, 43, 24, 252, 20, 13, 219],⟨areaIndex (0,3,7),true,(8717/50000)⟩⟩, .regular ⟨.polynomial 54,[7, 36, 24, 241, 15, 35, 226],⟨areaIndex (7,8,9),true,(25371/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(25371/250000)⟩, ⟨areaIndex (0,3,7),true,(8717/50000)⟩, ⟨areaIndex (2,4,8),true,(143713/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(45957/250000)⟩, ⟨areaIndex (1,4,7),true,(140817/1000000)⟩, ⟨areaIndex (0,1,8),true,(25733/125000)⟩,
   ⟨areaIndex (5,7,8),true,(30003/200000)⟩, ⟨areaIndex (2,4,7),true,(139353/1000000)⟩, ⟨areaIndex (2,4,9),true,(23699/250000)⟩,
   ⟨areaIndex (4,5,8),true,(53003/500000)⟩, ⟨areaIndex (1,5,7),true,(212583/1000000)⟩, ⟨areaIndex (0,5,8),true,(68823/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[278, 43, 20, 262, 22, 241, 227],⟨areaIndex (1,7,9),true,(51847/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 266, 253],⟨areaIndex (0,1,4),true,(48983/125000)⟩⟩,
   .regular ⟨.polynomial 61,[229, 267, 4],⟨areaIndex (0,2,8),false,(10076/15625)⟩⟩, .regular ⟨.polynomial 23,[20, 40, 245],⟨areaIndex (0,2,8),true,(177539/500000)⟩⟩,
   .regular ⟨.polynomial 56,[272, 15, 239],⟨areaIndex (0,3,5),true,(161823/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 267, 49],⟨areaIndex (0,3,9),true,(209409/500000)⟩⟩,
   .regular ⟨.polynomial 25,[45, 260, 21],⟨areaIndex (1,2,3),true,(36979/100000)⟩⟩, .regular ⟨.polynomial 57,[261, 6, 51],⟨areaIndex (1,3,9),true,(87043/250000)⟩⟩,
   .regular ⟨.polynomial 28,[224, 15, 252],⟨areaIndex (4,5,7),false,(81153/125000)⟩⟩, .regular ⟨.polynomial 29,[253, 251, 15],⟨areaIndex (2,5,8),true,(67203/200000)⟩⟩,
   .regular ⟨.polynomial 30,[245, 45, 16],⟨areaIndex (3,5,7),true,(374739/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 47, 17],⟨areaIndex (4,5,7),true,(356179/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(356179/1000000)⟩, ⟨areaIndex (3,5,7),true,(374739/1000000)⟩, ⟨areaIndex (2,5,8),true,(67203/200000)⟩,
   ⟨areaIndex (4,5,7),false,(81153/125000)⟩, ⟨areaIndex (1,3,9),true,(87043/250000)⟩, ⟨areaIndex (1,2,3),true,(36979/100000)⟩,
   ⟨areaIndex (0,3,9),true,(209409/500000)⟩, ⟨areaIndex (0,3,5),true,(161823/500000)⟩, ⟨areaIndex (0,2,8),true,(177539/500000)⟩,
   ⟨areaIndex (0,2,8),false,(10076/15625)⟩, ⟨areaIndex (0,1,4),true,(48983/125000)⟩, ⟨areaIndex (1,7,9),true,(51847/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(36979/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[241, 265, 278, 18, 25, 0, 229],⟨areaIndex (2,5,8),false,(293017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[242, 266, 279, 19, 8, 6, 250],⟨areaIndex (3,8,9),true,(166991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[242, 17, 280, 11, 31, 238],⟨areaIndex (0,8,9),false,(316883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 258, 53, 33, 286, 266, 253],⟨areaIndex (3,4,7),true,(25143/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 259, 54, 34, 11, 265, 2],⟨areaIndex (3,7,9),true,(152911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 260, 55, 35, 43, 26, 31],⟨areaIndex (4,7,9),true,(7701/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[244, 254, 30, 287, 50, 273, 29],⟨areaIndex (1,7,8),true,(108883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[60, 56, 57, 285, 45, 1],⟨areaIndex (4,8,9),true,(37231/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[244, 2, 283, 59, 244],⟨areaIndex (0,4,7),false,(148653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 22, 284, 59, 300, 41, 279],⟨areaIndex (1,2,7),true,(63699/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[245, 38, 277, 0, 28, 19, 291],⟨areaIndex (0,7,8),true,(1907/12500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1907/12500)⟩, ⟨areaIndex (1,2,7),true,(63699/500000)⟩, ⟨areaIndex (0,4,7),false,(148653/250000)⟩,
   ⟨areaIndex (4,8,9),true,(37231/250000)⟩, ⟨areaIndex (1,7,8),true,(108883/1000000)⟩, ⟨areaIndex (4,7,9),true,(7701/40000)⟩,
   ⟨areaIndex (3,7,9),true,(152911/1000000)⟩, ⟨areaIndex (3,4,7),true,(25143/200000)⟩, ⟨areaIndex (0,8,9),false,(316883/500000)⟩,
   ⟨areaIndex (3,8,9),true,(166991/1000000)⟩, ⟨areaIndex (2,5,8),false,(293017/500000)⟩, ⟨areaIndex (1,2,5),true,(36979/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[243, 6, 23, 278, 22, 294, 49],⟨areaIndex (0,4,7),true,(360077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[244, 7, 24, 279, 277, 262, 4],⟨areaIndex (4,7,8),true,(25097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[244, 35, 59, 278, 280, 9, 15],⟨areaIndex (3,7,8),true,(132393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[209, 262, 17, 54, 39, 22],⟨areaIndex (0,5,8),true,(69573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[210, 263, 18, 55, 15, 283],⟨areaIndex (1,5,8),true,(262443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[211, 264, 19, 56, 52, 268],⟨areaIndex (4,5,8),true,(106229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[246, 18, 274, 37, 308, 28, 306],⟨areaIndex (0,1,7),true,(124527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[247, 19, 275, 38, 213, 270],⟨areaIndex (3,5,7),false,(82267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[248, 2, 22, 34, 310, 30, 308],⟨areaIndex (0,1,8),true,(3233/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 39, 275, 277, 57, 60],⟨areaIndex (2,3,7),true,(150617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 40, 8, 4, 284, 58, 0],⟨areaIndex (2,3,8),true,(437/2000)⟩⟩, .regular ⟨.polynomial 34,[277, 9],⟨areaIndex (0,2,4),true,(350119/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(350119/500000)⟩, ⟨areaIndex (2,3,8),true,(437/2000)⟩, ⟨areaIndex (2,3,7),true,(150617/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(3233/15625)⟩, ⟨areaIndex (3,5,7),false,(82267/125000)⟩, ⟨areaIndex (0,1,7),true,(124527/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(106229/1000000)⟩, ⟨areaIndex (1,5,8),true,(262443/1000000)⟩, ⟨areaIndex (0,5,8),true,(69573/500000)⟩,
   ⟨areaIndex (3,7,8),true,(132393/1000000)⟩, ⟨areaIndex (4,7,8),true,(25097/250000)⟩, ⟨areaIndex (0,4,7),true,(360077/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 35,[10, 36],⟨areaIndex (0,4,9),true,(354361/500000)⟩⟩, .regular ⟨.polynomial 36,[279, 10],⟨areaIndex (2,3,5),true,(732243/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[280, 12],⟨areaIndex (2,4,5),true,(350119/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 304, 291],⟨areaIndex (0,1,4),true,(24557/62500)⟩⟩,
   .regular ⟨.polynomial 40,[308, 12, 275],⟨areaIndex (0,3,5),true,(162573/500000)⟩⟩, .regular ⟨.polynomial 41,[18, 45, 48],⟨areaIndex (1,2,4),true,(25473/62500)⟩⟩,
   .regular ⟨.polynomial 42,[19, 22, 284],⟨areaIndex (1,2,8),true,(329281/1000000)⟩⟩, .regular ⟨.polynomial 44,[278, 16, 49],⟨areaIndex (3,5,7),true,(23463/62500)⟩⟩,
   .regular ⟨.polynomial 5,[8, 306, 60, 19, 267],⟨areaIndex (0,2,7),true,(56473/500000)⟩⟩, .regular ⟨.polynomial 7,[323, 53, 9, 302, 266],⟨areaIndex (0,2,9),true,(19059/200000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 288, 11, 290, 32],⟨areaIndex (2,3,7),true,(150877/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 297, 317, 5, 274],⟨areaIndex (1,3,4),true,(90883/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(90883/500000)⟩, ⟨areaIndex (2,3,7),true,(150877/1000000)⟩, ⟨areaIndex (0,2,9),true,(19059/200000)⟩,
   ⟨areaIndex (0,2,7),true,(56473/500000)⟩, ⟨areaIndex (3,5,7),true,(23463/62500)⟩, ⟨areaIndex (1,2,8),true,(329281/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(25473/62500)⟩, ⟨areaIndex (0,3,5),true,(162573/500000)⟩, ⟨areaIndex (0,1,4),true,(24557/62500)⟩,
   ⟨areaIndex (2,4,5),true,(350119/500000)⟩, ⟨areaIndex (2,3,5),true,(732243/1000000)⟩, ⟨areaIndex (0,4,9),true,(354361/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 47,[313, 29, 11, 22, 26],⟨areaIndex (4,8,9),true,(37441/250000)⟩⟩, .regular ⟨.polynomial 48,[325, 11, 8, 36, 269],⟨areaIndex (0,2,5),true,(190203/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 285, 9, 40, 232],⟨areaIndex (0,5,8),true,(69979/500000)⟩⟩, .regular ⟨.polynomial 49,[38, 7, 306, 295, 233],⟨areaIndex (1,5,7),true,(215199/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 287, 42, 291, 234],⟨areaIndex (4,5,8),true,(106253/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 289, 16, 301, 277],⟨areaIndex (2,4,9),true,(47497/500000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 8, 296, 17, 56, 316, 38],⟨areaIndex (2,4,7),true,(70091/500000)⟩⟩, .regular ⟨.polynomial 15,[299, 58, 297, 310, 45, 309, 277],⟨areaIndex (5,7,8),true,(150877/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 46, 308, 6, 321, 43, 272],⟨areaIndex (0,1,8),true,(104417/500000)⟩⟩, .regular ⟨.polynomial 52,[9, 301, 40, 44, 311, 18, 239],⟨areaIndex (1,4,7),true,(141691/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 48, 295, 45, 310, 20, 274],⟨areaIndex (1,3,8),true,(185537/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 294, 33, 21, 301, 298, 27],⟨areaIndex (2,4,8),true,(72321/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(72321/500000)⟩, ⟨areaIndex (1,3,8),true,(185537/1000000)⟩, ⟨areaIndex (1,4,7),true,(141691/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(104417/500000)⟩, ⟨areaIndex (5,7,8),true,(150877/1000000)⟩, ⟨areaIndex (2,4,7),true,(70091/500000)⟩,
   ⟨areaIndex (2,4,9),true,(47497/500000)⟩, ⟨areaIndex (4,5,8),true,(106253/1000000)⟩, ⟨areaIndex (1,5,7),true,(215199/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(69979/500000)⟩, ⟨areaIndex (0,2,5),true,(190203/1000000)⟩, ⟨areaIndex (4,8,9),true,(37441/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 20,[338, 43, 24, 314, 20, 13, 281],⟨areaIndex (0,3,7),true,(87703/500000)⟩⟩, .regular ⟨.polynomial 54,[7, 37, 24, 303, 15, 35, 288],⟨areaIndex (7,8,9),true,(20411/200000)⟩⟩,
   .regular ⟨.polynomial 55,[340, 43, 20, 324, 22, 303, 289],⟨areaIndex (1,7,9),true,(52377/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 328, 315],⟨areaIndex (0,1,4),true,(197417/500000)⟩⟩,
   .regular ⟨.polynomial 61,[291, 329, 4],⟨areaIndex (0,2,8),false,(128787/200000)⟩⟩, .regular ⟨.polynomial 23,[20, 41, 307],⟨areaIndex (0,2,8),true,(179253/500000)⟩⟩,
   .regular ⟨.polynomial 56,[334, 15, 301],⟨areaIndex (0,3,5),true,(162979/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 329, 49],⟨areaIndex (0,3,9),true,(421317/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[45, 322, 21],⟨areaIndex (1,2,3),true,(14851/40000)⟩⟩, .regular ⟨.polynomial 57,[323, 6, 51],⟨areaIndex (1,3,9),true,(70133/200000)⟩⟩,
   .regular ⟨.polynomial 28,[286, 15, 314],⟨areaIndex (4,5,7),false,(129679/200000)⟩⟩, .regular ⟨.polynomial 29,[315, 313, 15],⟨areaIndex (2,5,8),true,(336877/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(336877/1000000)⟩, ⟨areaIndex (4,5,7),false,(129679/200000)⟩, ⟨areaIndex (1,3,9),true,(70133/200000)⟩,
   ⟨areaIndex (1,2,3),true,(14851/40000)⟩, ⟨areaIndex (0,3,9),true,(421317/1000000)⟩, ⟨areaIndex (0,3,5),true,(162979/500000)⟩,
   ⟨areaIndex (0,2,8),true,(179253/500000)⟩, ⟨areaIndex (0,2,8),false,(128787/200000)⟩, ⟨areaIndex (0,1,4),true,(197417/500000)⟩,
   ⟨areaIndex (1,7,9),true,(52377/500000)⟩, ⟨areaIndex (7,8,9),true,(20411/200000)⟩, ⟨areaIndex (0,3,7),true,(87703/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[307, 45, 16],⟨areaIndex (3,5,7),true,(37627/100000)⟩⟩, .regular ⟨.polynomial 31,[20, 47, 17],⟨areaIndex (4,5,7),true,(178759/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(14851/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[303, 327, 340, 18, 25, 0, 291],⟨areaIndex (2,5,8),false,(292763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[304, 328, 341, 19, 8, 6, 312],⟨areaIndex (3,8,9),true,(167627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[304, 17, 342, 11, 31, 300],⟨areaIndex (0,8,9),false,(632831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 320, 54, 33, 348, 328, 315],⟨areaIndex (3,4,7),true,(62943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 321, 55, 34, 11, 327, 2],⟨areaIndex (3,7,9),true,(76753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 322, 56, 35, 43, 26, 31],⟨areaIndex (4,7,9),true,(96619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[306, 316, 30, 349, 50, 335, 29],⟨areaIndex (1,7,8),true,(109243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[60, 56, 58, 347, 45, 1],⟨areaIndex (4,8,9),true,(37469/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[306, 2, 345, 58, 306],⟨areaIndex (0,4,7),false,(593899/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(593899/1000000)⟩, ⟨areaIndex (4,8,9),true,(37469/250000)⟩, ⟨areaIndex (1,7,8),true,(109243/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(96619/500000)⟩, ⟨areaIndex (3,7,9),true,(76753/500000)⟩, ⟨areaIndex (3,4,7),true,(62943/500000)⟩,
   ⟨areaIndex (0,8,9),false,(632831/1000000)⟩, ⟨areaIndex (3,8,9),true,(167627/1000000)⟩, ⟨areaIndex (2,5,8),false,(292763/500000)⟩,
   ⟨areaIndex (1,2,5),true,(14851/40000)⟩, ⟨areaIndex (4,5,7),true,(178759/500000)⟩, ⟨areaIndex (3,5,7),true,(37627/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 22, 346, 60, 362, 41, 341],⟨areaIndex (1,2,7),true,(127723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[307, 38, 339, 0, 28, 19, 353],⟨areaIndex (0,7,8),true,(153761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[305, 6, 23, 340, 22, 356, 49],⟨areaIndex (0,4,7),true,(361031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[306, 7, 24, 341, 339, 324, 4],⟨areaIndex (4,7,8),true,(50257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[306, 35, 59, 340, 342, 9, 15],⟨areaIndex (3,7,8),true,(132673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[271, 324, 17, 54, 39, 22],⟨areaIndex (0,5,8),true,(140569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[272, 325, 18, 55, 15, 345],⟨areaIndex (1,5,8),true,(263171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[273, 326, 19, 56, 52, 330],⟨areaIndex (4,5,8),true,(106341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[308, 18, 336, 37, 370, 28, 368],⟨areaIndex (0,1,7),true,(124841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[309, 19, 337, 38, 275, 332],⟨areaIndex (3,5,7),false,(657283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[18, 38, 336, 338, 56, 59],⟨areaIndex (2,3,7),true,(151007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 39, 7, 3, 345, 57, 0],⟨areaIndex (2,3,8),true,(218921/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(218921/1000000)⟩, ⟨areaIndex (2,3,7),true,(151007/1000000)⟩, ⟨areaIndex (3,5,7),false,(657283/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(124841/1000000)⟩, ⟨areaIndex (4,5,8),true,(106341/1000000)⟩, ⟨areaIndex (1,5,8),true,(263171/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(140569/1000000)⟩, ⟨areaIndex (3,7,8),true,(132673/1000000)⟩, ⟨areaIndex (4,7,8),true,(50257/500000)⟩,
   ⟨areaIndex (0,4,7),true,(361031/1000000)⟩, ⟨areaIndex (0,7,8),true,(153761/1000000)⟩, ⟨areaIndex (1,2,7),true,(127723/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 34,[338, 8],⟨areaIndex (0,2,4),true,(175091/250000)⟩⟩, .regular ⟨.polynomial 35,[9, 35],⟨areaIndex (0,4,9),true,(709419/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[340, 9],⟨areaIndex (2,3,5),true,(732523/1000000)⟩⟩, .regular ⟨.polynomial 37,[341, 11],⟨areaIndex (2,4,5),true,(175091/250000)⟩⟩,
   .regular ⟨.polynomial 40,[368, 10, 335],⟨areaIndex (0,3,5),true,(326569/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 43, 46],⟨areaIndex (1,2,4),true,(102399/250000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 20, 344],⟨areaIndex (1,2,8),true,(164983/500000)⟩⟩, .regular ⟨.polynomial 44,[338, 14, 47],⟨areaIndex (3,5,7),true,(7531/20000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 366, 58, 17, 327],⟨areaIndex (0,2,7),true,(56547/500000)⟩⟩, .regular ⟨.polynomial 7,[383, 51, 8, 362, 326],⟨areaIndex (0,2,9),true,(47667/500000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 348, 10, 350, 30],⟨areaIndex (2,3,7),true,(151119/1000000)⟩⟩, .regular ⟨.polynomial 58,[43, 357, 377, 5, 334],⟨areaIndex (1,3,4),true,(91333/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(91333/500000)⟩, ⟨areaIndex (2,3,7),true,(151119/1000000)⟩, ⟨areaIndex (0,2,9),true,(47667/500000)⟩,
   ⟨areaIndex (0,2,7),true,(56547/500000)⟩, ⟨areaIndex (3,5,7),true,(7531/20000)⟩, ⟨areaIndex (1,2,8),true,(164983/500000)⟩,
   ⟨areaIndex (1,2,4),true,(102399/250000)⟩, ⟨areaIndex (0,3,5),true,(326569/1000000)⟩, ⟨areaIndex (2,4,5),true,(175091/250000)⟩,
   ⟨areaIndex (2,3,5),true,(732523/1000000)⟩, ⟨areaIndex (0,4,9),true,(709419/1000000)⟩, ⟨areaIndex (0,2,4),true,(175091/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 47,[373, 27, 10, 20, 24],⟨areaIndex (4,8,9),true,(37581/250000)⟩⟩, .regular ⟨.polynomial 48,[385, 10, 8, 34, 329],⟨areaIndex (0,2,5),true,(191251/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 345, 9, 38, 292],⟨areaIndex (0,5,8),true,(17613/125000)⟩⟩, .regular ⟨.polynomial 49,[36, 7, 366, 355, 293],⟨areaIndex (1,5,7),true,(216281/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 347, 40, 351, 294],⟨areaIndex (4,5,8),true,(53177/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 349, 15, 361, 337],⟨areaIndex (2,4,9),true,(95081/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[26, 8, 356, 16, 54, 376, 36],⟨areaIndex (2,4,7),true,(140653/1000000)⟩⟩, .regular ⟨.polynomial 15,[359, 56, 357, 370, 43, 369, 337],⟨areaIndex (5,7,8),true,(75611/500000)⟩⟩,
   .regular ⟨.polynomial 51,[52, 44, 368, 6, 381, 41, 332],⟨areaIndex (0,1,8),true,(10511/50000)⟩⟩, .regular ⟨.polynomial 52,[9, 361, 38, 42, 371, 17, 299],⟨areaIndex (1,4,7),true,(17759/125000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 46, 355, 43, 370, 19, 334],⟨areaIndex (1,3,8),true,(46561/250000)⟩⟩, .regular ⟨.polynomial 60,[4, 354, 31, 20, 361, 358, 25],⟨areaIndex (2,4,8),true,(145079/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(145079/1000000)⟩, ⟨areaIndex (1,3,8),true,(46561/250000)⟩, ⟨areaIndex (1,4,7),true,(17759/125000)⟩,
   ⟨areaIndex (0,1,8),true,(10511/50000)⟩, ⟨areaIndex (5,7,8),true,(75611/500000)⟩, ⟨areaIndex (2,4,7),true,(140653/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(95081/1000000)⟩, ⟨areaIndex (4,5,8),true,(53177/500000)⟩, ⟨areaIndex (1,5,7),true,(216281/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(17613/125000)⟩, ⟨areaIndex (0,2,5),true,(191251/1000000)⟩, ⟨areaIndex (4,8,9),true,(37581/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 20,[398, 41, 23, 374, 56, 13, 341],⟨areaIndex (0,3,7),true,(175939/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 35, 23, 363, 15, 33, 348],⟨areaIndex (7,8,9),true,(102291/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[400, 41, 20, 384, 58, 363, 349],⟨areaIndex (1,7,9),true,(52623/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 388, 375],⟨areaIndex (0,1,4),true,(19811/50000)⟩⟩,
   .regular ⟨.polynomial 61,[351, 389, 4],⟨areaIndex (0,2,8),false,(321749/500000)⟩⟩, .regular ⟨.polynomial 23,[20, 39, 367],⟨areaIndex (0,2,8),true,(71971/200000)⟩⟩,
   .regular ⟨.polynomial 56,[394, 15, 361],⟨areaIndex (0,3,5),true,(40863/125000)⟩⟩, .regular ⟨.polynomial 24,[6, 389, 47],⟨areaIndex (0,3,9),true,(84489/200000)⟩⟩,
   .regular ⟨.polynomial 25,[43, 382, 21],⟨areaIndex (1,2,3),true,(185921/500000)⟩⟩, .regular ⟨.polynomial 57,[383, 6, 49],⟨areaIndex (1,3,9),true,(43969/125000)⟩⟩,
   .regular ⟨.polynomial 28,[346, 15, 374],⟨areaIndex (4,5,7),false,(161981/250000)⟩⟩, .regular ⟨.polynomial 29,[375, 373, 15],⟨areaIndex (2,5,8),true,(168611/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(168611/500000)⟩, ⟨areaIndex (4,5,7),false,(161981/250000)⟩, ⟨areaIndex (1,3,9),true,(43969/125000)⟩,
   ⟨areaIndex (1,2,3),true,(185921/500000)⟩, ⟨areaIndex (0,3,9),true,(84489/200000)⟩, ⟨areaIndex (0,3,5),true,(40863/125000)⟩,
   ⟨areaIndex (0,2,8),true,(71971/200000)⟩, ⟨areaIndex (0,2,8),false,(321749/500000)⟩, ⟨areaIndex (0,1,4),true,(19811/50000)⟩,
   ⟨areaIndex (1,7,9),true,(52623/500000)⟩, ⟨areaIndex (7,8,9),true,(102291/1000000)⟩, ⟨areaIndex (0,3,7),true,(175939/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[367, 43, 16],⟨areaIndex (3,5,7),true,(75379/200000)⟩⟩, .regular ⟨.polynomial 31,[20, 45, 17],⟨areaIndex (4,5,7),true,(35809/100000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(185921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[363, 387, 400, 18, 25, 0, 351],⟨areaIndex (2,5,8),false,(14633/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[364, 388, 401, 19, 8, 6, 372],⟨areaIndex (3,8,9),true,(167909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[364, 17, 402, 11, 31, 360],⟨areaIndex (0,8,9),false,(63239/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 380, 52, 33, 408, 388, 375],⟨areaIndex (3,4,7),true,(25191/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 381, 53, 34, 11, 387, 2],⟨areaIndex (3,7,9),true,(153777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 382, 54, 35, 42, 26, 31],⟨areaIndex (4,7,9),true,(7743/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[366, 376, 30, 409, 48, 395, 29],⟨areaIndex (1,7,8),true,(109391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[58, 54, 56, 407, 44, 1],⟨areaIndex (4,8,9),true,(150377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[366, 2, 405, 56, 366],⟨areaIndex (0,4,7),false,(296781/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(296781/500000)⟩, ⟨areaIndex (4,8,9),true,(150377/1000000)⟩, ⟨areaIndex (1,7,8),true,(109391/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(7743/40000)⟩, ⟨areaIndex (3,7,9),true,(153777/1000000)⟩, ⟨areaIndex (3,4,7),true,(25191/200000)⟩,
   ⟨areaIndex (0,8,9),false,(63239/100000)⟩, ⟨areaIndex (3,8,9),true,(167909/1000000)⟩, ⟨areaIndex (2,5,8),false,(14633/25000)⟩,
   ⟨areaIndex (1,2,5),true,(185921/500000)⟩, ⟨areaIndex (4,5,7),true,(35809/100000)⟩, ⟨areaIndex (3,5,7),true,(75379/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 22, 406, 58, 422, 41, 401],⟨areaIndex (1,2,7),true,(15981/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[367, 38, 399, 0, 28, 19, 413],⟨areaIndex (0,7,8),true,(38571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[365, 6, 23, 400, 22, 416, 48],⟨areaIndex (0,4,7),true,(361471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[366, 7, 24, 401, 399, 384, 4],⟨areaIndex (4,7,8),true,(5029/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[366, 35, 57, 400, 402, 9, 15],⟨areaIndex (3,7,8),true,(66393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[331, 384, 17, 53, 39, 22],⟨areaIndex (0,5,8),true,(4411/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[332, 385, 18, 54, 15, 405],⟨areaIndex (1,5,8),true,(13173/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[333, 386, 19, 55, 51, 390],⟨areaIndex (4,5,8),true,(106389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[368, 18, 396, 37, 430, 28, 428],⟨areaIndex (0,1,7),true,(124987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[369, 19, 397, 38, 335, 392],⟨areaIndex (3,5,7),false,(656799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[18, 38, 396, 398, 55, 58],⟨areaIndex (2,3,7),true,(37793/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 39, 7, 3, 405, 56, 0],⟨areaIndex (2,3,8),true,(219129/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(219129/1000000)⟩, ⟨areaIndex (2,3,7),true,(37793/250000)⟩, ⟨areaIndex (3,5,7),false,(656799/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(124987/1000000)⟩, ⟨areaIndex (4,5,8),true,(106389/1000000)⟩, ⟨areaIndex (1,5,8),true,(13173/50000)⟩,
   ⟨areaIndex (0,5,8),true,(4411/31250)⟩, ⟨areaIndex (3,7,8),true,(66393/500000)⟩, ⟨areaIndex (4,7,8),true,(5029/50000)⟩,
   ⟨areaIndex (0,4,7),true,(361471/1000000)⟩, ⟨areaIndex (0,7,8),true,(38571/250000)⟩, ⟨areaIndex (1,2,7),true,(15981/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 34,[398, 8],⟨areaIndex (0,2,4),true,(70043/100000)⟩⟩, .regular ⟨.polynomial 35,[9, 35],⟨areaIndex (0,4,9),true,(709721/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[400, 9],⟨areaIndex (2,3,5),true,(183159/250000)⟩⟩, .regular ⟨.polynomial 37,[401, 11],⟨areaIndex (2,4,5),true,(70043/100000)⟩⟩,
   .regular ⟨.polynomial 40,[428, 10, 395],⟨areaIndex (0,3,5),true,(20447/62500)⟩⟩, .regular ⟨.polynomial 41,[16, 43, 46],⟨areaIndex (1,2,4),true,(410573/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 20, 404],⟨areaIndex (1,2,8),true,(330239/1000000)⟩⟩, .regular ⟨.polynomial 44,[398, 14, 47],⟨areaIndex (3,5,7),true,(23563/62500)⟩⟩,
   .regular ⟨.polynomial 5,[7, 426, 58, 17, 387],⟨areaIndex (0,2,7),true,(28291/250000)⟩⟩, .regular ⟨.polynomial 7,[443, 51, 8, 422, 386],⟨areaIndex (0,2,9),true,(11919/125000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 408, 10, 410, 30],⟨areaIndex (2,3,7),true,(151223/1000000)⟩⟩, .regular ⟨.polynomial 58,[43, 417, 437, 5, 394],⟨areaIndex (1,3,4),true,(91581/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(91581/500000)⟩, ⟨areaIndex (2,3,7),true,(151223/1000000)⟩, ⟨areaIndex (0,2,9),true,(11919/125000)⟩,
   ⟨areaIndex (0,2,7),true,(28291/250000)⟩, ⟨areaIndex (3,5,7),true,(23563/62500)⟩, ⟨areaIndex (1,2,8),true,(330239/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(410573/1000000)⟩, ⟨areaIndex (0,3,5),true,(20447/62500)⟩, ⟨areaIndex (2,4,5),true,(70043/100000)⟩,
   ⟨areaIndex (2,3,5),true,(183159/250000)⟩, ⟨areaIndex (0,4,9),true,(709721/1000000)⟩, ⟨areaIndex (0,2,4),true,(70043/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 47,[433, 27, 10, 20, 24],⟨areaIndex (4,8,9),true,(2353/15625)⟩⟩, .regular ⟨.polynomial 48,[445, 10, 8, 34, 389],⟨areaIndex (0,2,5),true,(47917/250000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 405, 9, 38, 352],⟨areaIndex (0,5,8),true,(141287/1000000)⟩⟩, .regular ⟨.polynomial 49,[36, 7, 426, 415, 353],⟨areaIndex (1,5,7),true,(3386/15625)⟩⟩,
   .regular ⟨.polynomial 10,[12, 407, 40, 411, 354],⟨areaIndex (4,5,8),true,(26599/250000)⟩⟩, .regular ⟨.polynomial 11,[7, 409, 15, 421, 397],⟨areaIndex (2,4,9),true,(95119/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[26, 8, 416, 16, 54, 436, 36],⟨areaIndex (2,4,7),true,(140873/1000000)⟩⟩, .regular ⟨.polynomial 15,[419, 56, 417, 430, 43, 429, 397],⟨areaIndex (5,7,8),true,(151363/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[52, 44, 428, 6, 441, 41, 392],⟨areaIndex (0,1,8),true,(3297/15625)⟩⟩, .regular ⟨.polynomial 52,[9, 421, 38, 42, 431, 17, 359],⟨areaIndex (1,4,7),true,(142237/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 46, 415, 43, 430, 19, 394],⟨areaIndex (1,3,8),true,(186577/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 414, 31, 20, 421, 418, 25],⟨areaIndex (2,4,8),true,(36327/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(36327/250000)⟩, ⟨areaIndex (1,3,8),true,(186577/1000000)⟩, ⟨areaIndex (1,4,7),true,(142237/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(3297/15625)⟩, ⟨areaIndex (5,7,8),true,(151363/1000000)⟩, ⟨areaIndex (2,4,7),true,(140873/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(95119/1000000)⟩, ⟨areaIndex (4,5,8),true,(26599/250000)⟩, ⟨areaIndex (1,5,7),true,(3386/15625)⟩,
   ⟨areaIndex (0,5,8),true,(141287/1000000)⟩, ⟨areaIndex (0,2,5),true,(47917/250000)⟩, ⟨areaIndex (4,8,9),true,(2353/15625)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 20,[458, 41, 23, 434, 56, 13, 401],⟨areaIndex (0,3,7),true,(88139/500000)⟩⟩, .regular ⟨.polynomial 54,[7, 35, 23, 423, 15, 33, 408],⟨areaIndex (7,8,9),true,(20479/200000)⟩⟩,
   .regular ⟨.polynomial 55,[460, 41, 20, 444, 58, 423, 409],⟨areaIndex (1,7,9),true,(105531/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 448, 435],⟨areaIndex (0,1,4),true,(24813/62500)⟩⟩,
   .regular ⟨.polynomial 61,[411, 449, 4],⟨areaIndex (0,2,8),false,(643269/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 39, 427],⟨areaIndex (0,2,8),true,(5632/15625)⟩⟩,
   .regular ⟨.polynomial 56,[454, 15, 421],⟨areaIndex (0,3,5),true,(327287/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 449, 47],⟨areaIndex (0,3,9),true,(84611/200000)⟩⟩,
   .regular ⟨.polynomial 25,[43, 442, 21],⟨areaIndex (1,2,3),true,(372071/1000000)⟩⟩, .regular ⟨.polynomial 57,[443, 6, 49],⟨areaIndex (1,3,9),true,(88077/250000)⟩⟩,
   .regular ⟨.polynomial 28,[406, 15, 434],⟨areaIndex (4,5,7),false,(80963/125000)⟩⟩, .regular ⟨.polynomial 29,[435, 433, 15],⟨areaIndex (2,5,8),true,(337363/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(337363/1000000)⟩, ⟨areaIndex (4,5,7),false,(80963/125000)⟩, ⟨areaIndex (1,3,9),true,(88077/250000)⟩,
   ⟨areaIndex (1,2,3),true,(372071/1000000)⟩, ⟨areaIndex (0,3,9),true,(84611/200000)⟩, ⟨areaIndex (0,3,5),true,(327287/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(5632/15625)⟩, ⟨areaIndex (0,2,8),false,(643269/1000000)⟩, ⟨areaIndex (0,1,4),true,(24813/62500)⟩,
   ⟨areaIndex (1,7,9),true,(105531/1000000)⟩, ⟨areaIndex (7,8,9),true,(20479/200000)⟩, ⟨areaIndex (0,3,7),true,(88139/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 30,[427, 43, 16],⟨areaIndex (3,5,7),true,(377149/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 45, 17],⟨areaIndex (4,5,7),true,(358339/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(372071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[423, 447, 460, 18, 25, 0, 411],⟨areaIndex (2,5,8),false,(292619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[424, 448, 461, 19, 8, 6, 432],⟨areaIndex (3,8,9),true,(168057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[424, 17, 462, 11, 31, 420],⟨areaIndex (0,8,9),false,(3951/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 440, 52, 33, 468, 448, 435],⟨areaIndex (3,4,7),true,(31497/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 441, 53, 34, 11, 447, 2],⟨areaIndex (3,7,9),true,(153921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 442, 54, 35, 42, 26, 31],⟨areaIndex (4,7,9),true,(193733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[426, 436, 30, 469, 48, 455, 29],⟨areaIndex (1,7,8),true,(109451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[58, 54, 56, 467, 44, 1],⟨areaIndex (4,8,9),true,(150617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[426, 2, 465, 56, 426],⟨areaIndex (0,4,7),false,(148351/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(148351/250000)⟩, ⟨areaIndex (4,8,9),true,(150617/1000000)⟩, ⟨areaIndex (1,7,8),true,(109451/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(193733/1000000)⟩, ⟨areaIndex (3,7,9),true,(153921/1000000)⟩, ⟨areaIndex (3,4,7),true,(31497/250000)⟩,
   ⟨areaIndex (0,8,9),false,(3951/6250)⟩, ⟨areaIndex (3,8,9),true,(168057/1000000)⟩, ⟨areaIndex (2,5,8),false,(292619/500000)⟩,
   ⟨areaIndex (1,2,5),true,(372071/1000000)⟩, ⟨areaIndex (4,5,7),true,(358339/1000000)⟩, ⟨areaIndex (3,5,7),true,(377149/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 22, 466, 58, 482, 41, 461],⟨areaIndex (1,2,7),true,(127901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[427, 38, 459, 0, 28, 19, 473],⟨areaIndex (0,7,8),true,(154553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[425, 6, 23, 460, 22, 476, 48],⟨areaIndex (0,4,7),true,(361707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[426, 7, 24, 461, 459, 444, 4],⟨areaIndex (4,7,8),true,(100611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[426, 35, 57, 460, 462, 9, 15],⟨areaIndex (3,7,8),true,(66417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[391, 444, 17, 53, 39, 22],⟨areaIndex (0,5,8),true,(35347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[392, 445, 18, 54, 15, 465],⟨areaIndex (1,5,8),true,(263577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[393, 446, 19, 55, 51, 450],⟨areaIndex (4,5,8),true,(10641/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[428, 18, 456, 37, 490, 28, 488],⟨areaIndex (0,1,7),true,(12507/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[429, 19, 457, 38, 395, 452],⟨areaIndex (3,5,7),false,(164143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[18, 38, 456, 458, 55, 58],⟨areaIndex (2,3,7),true,(37811/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 39, 7, 3, 465, 56, 0],⟨areaIndex (2,3,8),true,(219223/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(219223/1000000)⟩, ⟨areaIndex (2,3,7),true,(37811/250000)⟩, ⟨areaIndex (3,5,7),false,(164143/250000)⟩,
   ⟨areaIndex (0,1,7),true,(12507/100000)⟩, ⟨areaIndex (4,5,8),true,(10641/100000)⟩, ⟨areaIndex (1,5,8),true,(263577/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(35347/250000)⟩, ⟨areaIndex (3,7,8),true,(66417/500000)⟩, ⟨areaIndex (4,7,8),true,(100611/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(361707/1000000)⟩, ⟨areaIndex (0,7,8),true,(154553/1000000)⟩, ⟨areaIndex (1,2,7),true,(127901/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[458, 8],⟨areaIndex (0,2,4),true,(700461/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 35],⟨areaIndex (0,4,9),true,(22183/31250)⟩⟩,
   .regular ⟨.polynomial 36,[460, 9],⟨areaIndex (2,3,5),true,(183171/250000)⟩⟩, .regular ⟨.polynomial 37,[461, 11],⟨areaIndex (2,4,5),true,(700461/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[488, 10, 455],⟨areaIndex (0,3,5),true,(81847/250000)⟩⟩, .regular ⟨.polynomial 41,[16, 43, 46],⟨areaIndex (1,2,4),true,(411011/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 20, 464],⟨areaIndex (1,2,8),true,(20647/62500)⟩⟩, .regular ⟨.polynomial 44,[458, 14, 47],⟨areaIndex (3,5,7),true,(377197/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 486, 58, 17, 447],⟨areaIndex (0,2,7),true,(283/2500)⟩⟩, .regular ⟨.polynomial 7,[503, 51, 8, 482, 446],⟨areaIndex (0,2,9),true,(95361/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 468, 10, 470, 30],⟨areaIndex (2,3,7),true,(151267/1000000)⟩⟩, .regular ⟨.polynomial 58,[43, 477, 497, 5, 454],⟨areaIndex (1,3,4),true,(91703/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(91703/500000)⟩, ⟨areaIndex (2,3,7),true,(151267/1000000)⟩, ⟨areaIndex (0,2,9),true,(95361/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(283/2500)⟩, ⟨areaIndex (3,5,7),true,(377197/1000000)⟩, ⟨areaIndex (1,2,8),true,(20647/62500)⟩,
   ⟨areaIndex (1,2,4),true,(411011/1000000)⟩, ⟨areaIndex (0,3,5),true,(81847/250000)⟩, ⟨areaIndex (2,4,5),true,(700461/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(183171/250000)⟩, ⟨areaIndex (0,4,9),true,(22183/31250)⟩, ⟨areaIndex (0,2,4),true,(700461/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 47,[493, 27, 10, 20, 24],⟨areaIndex (4,8,9),true,(150717/1000000)⟩⟩, .regular ⟨.polynomial 48,[505, 10, 8, 34, 449],⟨areaIndex (0,2,5),true,(47959/250000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 465, 9, 38, 412],⟨areaIndex (0,5,8),true,(141443/1000000)⟩⟩, .regular ⟨.polynomial 49,[36, 7, 486, 475, 413],⟨areaIndex (1,5,7),true,(216877/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 467, 40, 471, 414],⟨areaIndex (4,5,8),true,(53207/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 469, 15, 481, 457],⟨areaIndex (2,4,9),true,(2973/31250)⟩⟩,
   .regular ⟨.polynomial 14,[26, 8, 476, 16, 54, 496, 36],⟨areaIndex (2,4,7),true,(17623/125000)⟩⟩, .regular ⟨.polynomial 15,[479, 56, 477, 490, 43, 489, 457],⟨areaIndex (5,7,8),true,(75713/500000)⟩⟩,
   .regular ⟨.polynomial 51,[52, 44, 488, 6, 501, 41, 452],⟨areaIndex (0,1,8),true,(42283/200000)⟩⟩, .regular ⟨.polynomial 52,[9, 481, 38, 42, 491, 17, 419],⟨areaIndex (1,4,7),true,(142311/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 46, 475, 43, 490, 19, 454],⟨areaIndex (1,3,8),true,(186729/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 474, 31, 20, 481, 478, 25],⟨areaIndex (2,4,8),true,(18177/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(18177/125000)⟩, ⟨areaIndex (1,3,8),true,(186729/1000000)⟩, ⟨areaIndex (1,4,7),true,(142311/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(42283/200000)⟩, ⟨areaIndex (5,7,8),true,(75713/500000)⟩, ⟨areaIndex (2,4,7),true,(17623/125000)⟩,
   ⟨areaIndex (2,4,9),true,(2973/31250)⟩, ⟨areaIndex (4,5,8),true,(53207/500000)⟩, ⟨areaIndex (1,5,7),true,(216877/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(141443/1000000)⟩, ⟨areaIndex (0,2,5),true,(47959/250000)⟩, ⟨areaIndex (4,8,9),true,(150717/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 20,[518, 41, 23, 494, 56, 13, 461],⟨areaIndex (0,3,7),true,(88231/500000)⟩⟩, .regular ⟨.polynomial 54,[7, 35, 23, 483, 15, 33, 468],⟨areaIndex (7,8,9),true,(51223/500000)⟩⟩,
   .regular ⟨.polynomial 55,[520, 41, 20, 504, 58, 483, 469],⟨areaIndex (1,7,9),true,(105677/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 508, 495],⟨areaIndex (0,1,4),true,(79483/200000)⟩⟩,
   .regular ⟨.polynomial 61,[471, 509, 4],⟨areaIndex (0,2,8),false,(643161/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 39, 487],⟨areaIndex (0,2,8),true,(360753/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[514, 15, 481],⟨areaIndex (0,3,5),true,(327443/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 509, 47],⟨areaIndex (0,3,9),true,(423383/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[43, 502, 21],⟨areaIndex (1,2,3),true,(46521/125000)⟩⟩, .regular ⟨.polynomial 57,[503, 6, 49],⟨areaIndex (1,3,9),true,(176299/500000)⟩⟩,
   .regular ⟨.polynomial 28,[466, 15, 494],⟨areaIndex (4,5,7),false,(647593/1000000)⟩⟩, .regular ⟨.polynomial 29,[495, 493, 15],⟨areaIndex (2,5,8),true,(168713/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(168713/500000)⟩, ⟨areaIndex (4,5,7),false,(647593/1000000)⟩, ⟨areaIndex (1,3,9),true,(176299/500000)⟩,
   ⟨areaIndex (1,2,3),true,(46521/125000)⟩, ⟨areaIndex (0,3,9),true,(423383/1000000)⟩, ⟨areaIndex (0,3,5),true,(327443/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(360753/1000000)⟩, ⟨areaIndex (0,2,8),false,(643161/1000000)⟩, ⟨areaIndex (0,1,4),true,(79483/200000)⟩,
   ⟨areaIndex (1,7,9),true,(105677/1000000)⟩, ⟨areaIndex (7,8,9),true,(51223/500000)⟩, ⟨areaIndex (0,3,7),true,(88231/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 30,[487, 43, 16],⟨areaIndex (3,5,7),true,(18863/50000)⟩⟩, .regular ⟨.polynomial 31,[20, 45, 17],⟨areaIndex (4,5,7),true,(358451/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(46521/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[483, 507, 520, 18, 25, 0, 471],⟨areaIndex (2,5,8),false,(146301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[484, 508, 521, 19, 8, 6, 492],⟨areaIndex (3,8,9),true,(21017/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[484, 17, 522, 11, 31, 480],⟨areaIndex (0,8,9),false,(632051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 500, 52, 33, 528, 508, 495],⟨areaIndex (3,4,7),true,(31501/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 501, 53, 34, 11, 507, 2],⟨areaIndex (3,7,9),true,(153997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 502, 54, 35, 42, 26, 31],⟨areaIndex (4,7,9),true,(96903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[486, 496, 30, 529, 48, 515, 29],⟨areaIndex (1,7,8),true,(54739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[58, 54, 56, 527, 44, 1],⟨areaIndex (4,8,9),true,(150729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[486, 2, 525, 56, 486],⟨areaIndex (0,4,7),false,(593331/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(593331/1000000)⟩, ⟨areaIndex (4,8,9),true,(150729/1000000)⟩, ⟨areaIndex (1,7,8),true,(54739/500000)⟩,
   ⟨areaIndex (4,7,9),true,(96903/500000)⟩, ⟨areaIndex (3,7,9),true,(153997/1000000)⟩, ⟨areaIndex (3,4,7),true,(31501/250000)⟩,
   ⟨areaIndex (0,8,9),false,(632051/1000000)⟩, ⟨areaIndex (3,8,9),true,(21017/125000)⟩, ⟨areaIndex (2,5,8),false,(146301/250000)⟩,
   ⟨areaIndex (1,2,5),true,(46521/125000)⟩, ⟨areaIndex (4,5,7),true,(358451/1000000)⟩, ⟨areaIndex (3,5,7),true,(18863/50000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 22, 526, 58, 542, 41, 521],⟨areaIndex (1,2,7),true,(127923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[487, 38, 519, 0, 28, 19, 533],⟨areaIndex (0,7,8),true,(15469/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[485, 6, 23, 520, 22, 536, 48],⟨areaIndex (0,4,7),true,(180913/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[486, 7, 24, 521, 519, 504, 4],⟨areaIndex (4,7,8),true,(50313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[486, 35, 57, 520, 522, 9, 15],⟨areaIndex (3,7,8),true,(26571/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[451, 504, 17, 53, 39, 22],⟨areaIndex (0,5,8),true,(70743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[452, 505, 18, 54, 15, 525],⟨areaIndex (1,5,8),true,(263629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[453, 506, 19, 55, 51, 510],⟨areaIndex (4,5,8),true,(5321/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[488, 18, 516, 37, 550, 28, 548],⟨areaIndex (0,1,7),true,(125113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[489, 19, 517, 38, 455, 512],⟨areaIndex (3,5,7),false,(328229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[18, 38, 516, 518, 55, 58],⟨areaIndex (2,3,7),true,(37819/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 39, 7, 3, 525, 56, 0],⟨areaIndex (2,3,8),true,(54817/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(54817/250000)⟩, ⟨areaIndex (2,3,7),true,(37819/250000)⟩, ⟨areaIndex (3,5,7),false,(328229/500000)⟩,
   ⟨areaIndex (0,1,7),true,(125113/1000000)⟩, ⟨areaIndex (4,5,8),true,(5321/50000)⟩, ⟨areaIndex (1,5,8),true,(263629/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(70743/500000)⟩, ⟨areaIndex (3,7,8),true,(26571/200000)⟩, ⟨areaIndex (4,7,8),true,(50313/500000)⟩,
   ⟨areaIndex (0,4,7),true,(180913/500000)⟩, ⟨areaIndex (0,7,8),true,(15469/100000)⟩, ⟨areaIndex (1,2,7),true,(127923/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 34,[518, 8],⟨areaIndex (0,2,4),true,(175119/250000)⟩⟩, .regular ⟨.polynomial 35,[9, 35],⟨areaIndex (0,4,9),true,(354961/500000)⟩⟩,
   .regular ⟨.polynomial 36,[520, 9],⟨areaIndex (2,3,5),true,(146541/200000)⟩⟩, .regular ⟨.polynomial 37,[521, 11],⟨areaIndex (2,4,5),true,(175119/250000)⟩⟩,
   .regular ⟨.polynomial 40,[548, 10, 515],⟨areaIndex (0,3,5),true,(163743/500000)⟩⟩, .regular ⟨.polynomial 41,[16, 43, 46],⟨areaIndex (1,2,4),true,(205609/500000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 20, 524],⟨areaIndex (1,2,8),true,(330401/1000000)⟩⟩, .regular ⟨.polynomial 44,[518, 14, 47],⟨areaIndex (3,5,7),true,(377281/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 546, 58, 17, 507],⟨areaIndex (0,2,7),true,(113219/1000000)⟩⟩, .regular ⟨.polynomial 7,[563, 51, 8, 542, 506],⟨areaIndex (0,2,9),true,(23841/250000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 528, 10, 530, 30],⟨areaIndex (2,3,7),true,(75643/500000)⟩⟩, .regular ⟨.polynomial 58,[43, 537, 557, 5, 514],⟨areaIndex (1,3,4),true,(91763/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(91763/500000)⟩, ⟨areaIndex (2,3,7),true,(75643/500000)⟩, ⟨areaIndex (0,2,9),true,(23841/250000)⟩,
   ⟨areaIndex (0,2,7),true,(113219/1000000)⟩, ⟨areaIndex (3,5,7),true,(377281/1000000)⟩, ⟨areaIndex (1,2,8),true,(330401/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(205609/500000)⟩, ⟨areaIndex (0,3,5),true,(163743/500000)⟩, ⟨areaIndex (2,4,5),true,(175119/250000)⟩,
   ⟨areaIndex (2,3,5),true,(146541/200000)⟩, ⟨areaIndex (0,4,9),true,(354961/500000)⟩, ⟨areaIndex (0,2,4),true,(175119/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 47,[553, 27, 10, 20, 24],⟨areaIndex (4,8,9),true,(18847/125000)⟩⟩, .regular ⟨.polynomial 48,[565, 10, 8, 34, 509],⟨areaIndex (0,2,5),true,(191907/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 525, 9, 38, 472],⟨areaIndex (0,5,8),true,(14151/100000)⟩⟩, .regular ⟨.polynomial 49,[36, 7, 546, 535, 473],⟨areaIndex (1,5,7),true,(27119/125000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 527, 40, 531, 474],⟨areaIndex (4,5,8),true,(53211/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 529, 15, 541, 517],⟨areaIndex (2,4,9),true,(11893/125000)⟩⟩,
   .regular ⟨.polynomial 14,[26, 8, 536, 16, 54, 556, 36],⟨areaIndex (2,4,7),true,(35259/250000)⟩⟩, .regular ⟨.polynomial 15,[539, 56, 537, 550, 43, 549, 517],⟨areaIndex (5,7,8),true,(30291/200000)⟩⟩,
   .regular ⟨.polynomial 51,[52, 44, 548, 6, 561, 41, 512],⟨areaIndex (0,1,8),true,(211617/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 541, 38, 42, 551, 17, 479],⟨areaIndex (1,4,7),true,(17793/125000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 46, 535, 43, 550, 19, 514],⟨areaIndex (1,3,8),true,(186801/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 534, 31, 20, 541, 538, 25],⟨areaIndex (2,4,8),true,(145469/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(145469/1000000)⟩, ⟨areaIndex (1,3,8),true,(186801/1000000)⟩, ⟨areaIndex (1,4,7),true,(17793/125000)⟩,
   ⟨areaIndex (0,1,8),true,(211617/1000000)⟩, ⟨areaIndex (5,7,8),true,(30291/200000)⟩, ⟨areaIndex (2,4,7),true,(35259/250000)⟩,
   ⟨areaIndex (2,4,9),true,(11893/125000)⟩, ⟨areaIndex (4,5,8),true,(53211/500000)⟩, ⟨areaIndex (1,5,7),true,(27119/125000)⟩,
   ⟨areaIndex (0,5,8),true,(14151/100000)⟩, ⟨areaIndex (0,2,5),true,(191907/1000000)⟩, ⟨areaIndex (4,8,9),true,(18847/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 20,[578, 41, 23, 554, 56, 13, 521],⟨areaIndex (0,3,7),true,(35311/200000)⟩⟩, .regular ⟨.polynomial 54,[7, 35, 23, 543, 15, 33, 528],⟨areaIndex (7,8,9),true,(102471/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[580, 41, 20, 564, 58, 543, 529],⟨areaIndex (1,7,9),true,(423/4000)⟩⟩, .regular ⟨.polynomial 22,[6, 568, 555],⟨areaIndex (0,1,4),true,(397617/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[531, 569, 4],⟨areaIndex (0,2,8),false,(160777/250000)⟩⟩, .regular ⟨.polynomial 23,[20, 39, 547],⟨areaIndex (0,2,8),true,(360909/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[574, 15, 541],⟨areaIndex (0,3,5),true,(32751/100000)⟩⟩, .regular ⟨.polynomial 24,[6, 569, 47],⟨areaIndex (0,3,9),true,(6618/15625)⟩⟩,
   .regular ⟨.polynomial 25,[43, 562, 21],⟨areaIndex (1,2,3),true,(372209/1000000)⟩⟩, .regular ⟨.polynomial 57,[563, 6, 49],⟨areaIndex (1,3,9),true,(352747/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[526, 15, 554],⟨areaIndex (4,5,7),false,(647541/1000000)⟩⟩, .regular ⟨.polynomial 29,[555, 553, 15],⟨areaIndex (2,5,8),true,(67491/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(67491/200000)⟩, ⟨areaIndex (4,5,7),false,(647541/1000000)⟩, ⟨areaIndex (1,3,9),true,(352747/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(372209/1000000)⟩, ⟨areaIndex (0,3,9),true,(6618/15625)⟩, ⟨areaIndex (0,3,5),true,(32751/100000)⟩,
   ⟨areaIndex (0,2,8),true,(360909/1000000)⟩, ⟨areaIndex (0,2,8),false,(160777/250000)⟩, ⟨areaIndex (0,1,4),true,(397617/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(423/4000)⟩, ⟨areaIndex (7,8,9),true,(102471/1000000)⟩, ⟨areaIndex (0,3,7),true,(35311/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 30,[547, 43, 16],⟨areaIndex (3,5,7),true,(37731/100000)⟩⟩, .regular ⟨.polynomial 31,[20, 45, 17],⟨areaIndex (4,5,7),true,(358503/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(372209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[543, 567, 580, 18, 25, 0, 531],⟨areaIndex (2,5,8),false,(58519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[544, 568, 581, 19, 8, 6, 552],⟨areaIndex (3,8,9),true,(168177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[544, 17, 582, 11, 31, 540],⟨areaIndex (0,8,9),false,(315999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 560, 52, 33, 588, 568, 555],⟨areaIndex (3,4,7),true,(31503/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 561, 53, 34, 11, 567, 2],⟨areaIndex (3,7,9),true,(38509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 562, 54, 35, 42, 26, 31],⟨areaIndex (4,7,9),true,(193841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[546, 556, 30, 589, 48, 575, 29],⟨areaIndex (1,7,8),true,(10949/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[58, 54, 56, 587, 44, 1],⟨areaIndex (4,8,9),true,(75391/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[546, 2, 585, 56, 546],⟨areaIndex (0,4,7),false,(37081/62500)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(37081/62500)⟩, ⟨areaIndex (4,8,9),true,(75391/500000)⟩, ⟨areaIndex (1,7,8),true,(10949/100000)⟩,
   ⟨areaIndex (4,7,9),true,(193841/1000000)⟩, ⟨areaIndex (3,7,9),true,(38509/250000)⟩, ⟨areaIndex (3,4,7),true,(31503/250000)⟩,
   ⟨areaIndex (0,8,9),false,(315999/500000)⟩, ⟨areaIndex (3,8,9),true,(168177/1000000)⟩, ⟨areaIndex (2,5,8),false,(58519/100000)⟩,
   ⟨areaIndex (1,2,5),true,(372209/1000000)⟩, ⟨areaIndex (4,5,7),true,(358503/1000000)⟩, ⟨areaIndex (3,5,7),true,(37731/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 22, 586, 58, 602, 41, 581],⟨areaIndex (1,2,7),true,(63967/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[547, 38, 579, 0, 28, 19, 593],⟨areaIndex (0,7,8),true,(77379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[545, 6, 23, 580, 22, 596, 48],⟨areaIndex (0,4,7),true,(180943/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[546, 7, 24, 581, 579, 564, 4],⟨areaIndex (4,7,8),true,(100633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[546, 35, 57, 580, 582, 9, 15],⟨areaIndex (3,7,8),true,(2076/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[511, 564, 17, 53, 39, 22],⟨areaIndex (0,5,8),true,(141529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[512, 565, 18, 54, 50, 569],⟨areaIndex (4,5,8),true,(4257/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[547, 17, 575, 36, 609, 27, 607],⟨areaIndex (0,1,7),true,(62567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[548, 18, 576, 37, 514, 571],⟨areaIndex (3,5,7),false,(131281/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[17, 37, 575, 577, 54, 57],⟨areaIndex (2,3,7),true,(15129/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[23, 38, 6, 3, 584, 55, 0],⟨areaIndex (2,3,8),true,(219289/1000000)⟩⟩, .regular ⟨.polynomial 34,[577, 7],⟨areaIndex (0,2,4),true,(700483/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(700483/1000000)⟩, ⟨areaIndex (2,3,8),true,(219289/1000000)⟩, ⟨areaIndex (2,3,7),true,(15129/100000)⟩,
   ⟨areaIndex (3,5,7),false,(131281/200000)⟩, ⟨areaIndex (0,1,7),true,(62567/500000)⟩, ⟨areaIndex (4,5,8),true,(4257/40000)⟩,
   ⟨areaIndex (0,5,8),true,(141529/1000000)⟩, ⟨areaIndex (3,7,8),true,(2076/15625)⟩, ⟨areaIndex (4,7,8),true,(100633/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(180943/500000)⟩, ⟨areaIndex (0,7,8),true,(77379/500000)⟩, ⟨areaIndex (1,2,7),true,(63967/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 35,[8, 34],⟨areaIndex (0,4,9),true,(354977/500000)⟩⟩, .regular ⟨.polynomial 36,[579, 8],⟨areaIndex (2,3,5),true,(366357/500000)⟩⟩,
   .regular ⟨.polynomial 37,[580, 10],⟨areaIndex (2,4,5),true,(700483/1000000)⟩⟩, .regular ⟨.polynomial 40,[607, 9, 574],⟨areaIndex (0,3,5),true,(327529/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 42, 45],⟨areaIndex (1,2,4),true,(205657/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 19, 583],⟨areaIndex (1,2,8),true,(41303/125000)⟩⟩,
   .regular ⟨.polynomial 44,[577, 13, 46],⟨areaIndex (3,5,7),true,(377319/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 605, 57, 16, 566],⟨areaIndex (0,2,7),true,(113227/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[622, 50, 8, 601, 565],⟨areaIndex (0,2,9),true,(47683/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 587, 10, 589, 29],⟨areaIndex (2,3,7),true,(75647/500000)⟩⟩,
   .regular ⟨.polynomial 47,[611, 25, 9, 18, 22],⟨areaIndex (4,8,9),true,(30161/200000)⟩⟩, .regular ⟨.polynomial 48,[623, 9, 7, 32, 567],⟨areaIndex (0,2,5),true,(95969/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(95969/500000)⟩, ⟨areaIndex (4,8,9),true,(30161/200000)⟩, ⟨areaIndex (2,3,7),true,(75647/500000)⟩,
   ⟨areaIndex (0,2,9),true,(47683/500000)⟩, ⟨areaIndex (0,2,7),true,(113227/1000000)⟩, ⟨areaIndex (3,5,7),true,(377319/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(41303/125000)⟩, ⟨areaIndex (1,2,4),true,(205657/500000)⟩, ⟨areaIndex (0,3,5),true,(327529/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(700483/1000000)⟩, ⟨areaIndex (2,3,5),true,(366357/500000)⟩, ⟨areaIndex (0,4,9),true,(354977/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 59,[0, 583, 8, 36, 530],⟨areaIndex (0,5,8),true,(141539/1000000)⟩⟩, .regular ⟨.polynomial 49,[34, 6, 604, 593, 531],⟨areaIndex (1,5,7),true,(27123/125000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 586, 13, 598, 574],⟨areaIndex (2,4,9),true,(23787/250000)⟩⟩, .regular ⟨.polynomial 14,[23, 6, 593, 14, 51, 613, 33],⟨areaIndex (2,4,7),true,(70531/500000)⟩⟩,
   .regular ⟨.polynomial 15,[596, 53, 594, 607, 40, 606, 574],⟨areaIndex (5,7,8),true,(37867/250000)⟩⟩, .regular ⟨.polynomial 51,[49, 41, 605, 5, 618, 38, 569],⟨areaIndex (0,1,8),true,(42343/200000)⟩⟩,
   .regular ⟨.polynomial 60,[2, 589, 26, 16, 596, 593, 21],⟨areaIndex (2,4,8),true,(145493/1000000)⟩⟩, .regular ⟨.polynomial 20,[633, 36, 19, 609, 51, 9, 576],⟨areaIndex (0,3,7),true,(883/5000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 30, 19, 598, 11, 28, 583],⟨areaIndex (7,8,9),true,(25621/250000)⟩⟩, .regular ⟨.polynomial 55,[635, 36, 16, 619, 53, 598, 584],⟨areaIndex (1,7,9),true,(21157/200000)⟩⟩,
   .regular ⟨.polynomial 61,[585, 623, 3],⟨areaIndex (0,2,8),false,(160771/250000)⟩⟩, .regular ⟨.polynomial 23,[15, 33, 601],⟨areaIndex (0,2,8),true,(72197/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72197/200000)⟩, ⟨areaIndex (0,2,8),false,(160771/250000)⟩, ⟨areaIndex (1,7,9),true,(21157/200000)⟩,
   ⟨areaIndex (7,8,9),true,(25621/250000)⟩, ⟨areaIndex (0,3,7),true,(883/5000)⟩, ⟨areaIndex (2,4,8),true,(145493/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(42343/200000)⟩, ⟨areaIndex (5,7,8),true,(37867/250000)⟩, ⟨areaIndex (2,4,7),true,(70531/500000)⟩,
   ⟨areaIndex (2,4,9),true,(23787/250000)⟩, ⟨areaIndex (1,5,7),true,(27123/125000)⟩, ⟨areaIndex (0,5,8),true,(141539/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 56,[628, 11, 595],⟨areaIndex (0,3,5),true,(327539/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 623, 41],⟨areaIndex (0,3,9),true,(105909/250000)⟩⟩,
   .regular ⟨.polynomial 62,[36, 624, 5],⟨areaIndex (0,8,9),true,(175121/500000)⟩⟩, .regular ⟨.polynomial 25,[38, 617, 17],⟨areaIndex (1,2,3),true,(93057/250000)⟩⟩,
   .regular ⟨.polynomial 57,[618, 6, 44],⟨areaIndex (1,3,9),true,(352821/1000000)⟩⟩, .regular ⟨.polynomial 29,[609, 607, 12],⟨areaIndex (2,5,8),true,(84367/250000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (1,2,5),true,(93057/250000)⟩⟩, .regular ⟨.polynomial 63,[28],⟨areaIndex (2,3,4),false,(299517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[596, 620, 633, 14, 6, 3, 604],⟨areaIndex (3,8,9),true,(168197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[596, 14, 634, 9, 24, 592],⟨areaIndex (0,8,9),false,(315987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[11, 612, 44, 26, 8, 618, 1],⟨areaIndex (3,7,9),true,(77027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[12, 613, 45, 27, 34, 20, 24],⟨areaIndex (4,7,9),true,(96929/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(96929/500000)⟩, ⟨areaIndex (3,7,9),true,(77027/500000)⟩, ⟨areaIndex (0,8,9),false,(315987/500000)⟩,
   ⟨areaIndex (3,8,9),true,(168197/1000000)⟩, ⟨areaIndex (2,3,4),false,(299517/1000000)⟩, ⟨areaIndex (1,2,5),true,(93057/250000)⟩,
   ⟨areaIndex (2,5,8),true,(84367/250000)⟩, ⟨areaIndex (1,3,9),true,(352821/1000000)⟩, ⟨areaIndex (1,2,3),true,(93057/250000)⟩,
   ⟨areaIndex (0,8,9),true,(175121/500000)⟩, ⟨areaIndex (0,3,9),true,(105909/250000)⟩, ⟨areaIndex (0,3,5),true,(327539/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[597, 607, 23, 640, 40, 626, 22],⟨areaIndex (1,7,8),true,(13687/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[49, 45, 47, 638, 36, 1],⟨areaIndex (4,8,9),true,(150807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[4, 17, 636, 48, 652, 32, 631],⟨areaIndex (1,2,7),true,(63969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[594, 4, 17, 629, 627, 612, 1],⟨areaIndex (4,7,8),true,(100637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[558, 611, 10, 41, 9, 631],⟨areaIndex (1,5,8),true,(16479/62500)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(16479/62500)⟩, ⟨areaIndex (4,7,8),true,(100637/1000000)⟩, ⟨areaIndex (1,2,7),true,(63969/500000)⟩,
   ⟨areaIndex (4,8,9),true,(150807/1000000)⟩, ⟨areaIndex (1,7,8),true,(13687/125000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72197/200000)⟩, ⟨areaIndex (0,3,5),true,(327539/1000000)⟩, ⟨areaIndex (0,3,9),true,(105909/250000)⟩,
   ⟨areaIndex (0,4,9),true,(354977/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(175121/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(63969/500000)⟩, ⟨areaIndex (1,2,8),true,(41303/125000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(16479/62500)⟩,
   ⟨areaIndex (1,7,8),true,(13687/125000)⟩, ⟨areaIndex (2,3,4),false,(299517/1000000)⟩, ⟨areaIndex (2,4,7),true,(70531/500000)⟩,
   ⟨areaIndex (2,4,8),true,(145493/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(100637/1000000)⟩]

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
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmpStage0
