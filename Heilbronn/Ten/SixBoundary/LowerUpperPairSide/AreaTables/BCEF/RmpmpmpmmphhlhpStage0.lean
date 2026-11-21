module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLHp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(358691/1000000)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(135963/200000)), ((1606061/2000000),(1)), ((21133/200000),(551277/1000000)), ((150401/1000000),(774649/1000000)), ((209057/500000),(74563/100000)), ((212863/1000000),(523401/1000000)), ((150123/250000),(907/1000)), ((504821/1000000),(163007/200000)), ((71/100),(1)), ((119863/1000000),(245981/500000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (6,7,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,6,8) false, Bracket.fact (1,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (2,6,7) false,
   Bracket.fact (5,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(100991001513/200000000000)⟩, ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(719555960259/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(593364843/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(94630292359/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(173793/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (0,2,3),false,(842067603293/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(33621293533/100000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(723765639871/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(488469726941/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,8),true,(56332454203/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (100991001513/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (95125324113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (719555960259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (593364843/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94630292359/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36016456467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (173793/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428696600697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (842067603293/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (33621293533/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (723765639871/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (488469726941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (56332454203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,4,5,6⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 2 1 3 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 5 3 4 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 7 0 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 0 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 0 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 2 3 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 0 1 3 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 1 3 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 1 3 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 8 9 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((20164/15625),[(0,5,9)]), ((-20164/15625),[(1,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-1),[(0,5,9),(0,4,5)]), ((1156/625),[(0,5,9)]), ((-1156/625),[(0,4,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 9) (W 3) := by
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
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,3,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,5,7) 6

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (0,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,4,5,6,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 7 0 1 3 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 8 1 3 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (1,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,4,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 6 1 2 3 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 6 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 1 3 4 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,2,4,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,3,6) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[77, 59, 74, 67, 18],⟨areaIndex (0,1,9),true,(94329/1000000)⟩⟩, .regular ⟨.polynomial 1,[70, 61, 69, 62, 16],⟨areaIndex (0,2,6),true,(119289/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 44, 70, 46, 5],⟨areaIndex (0,2,7),true,(12399/125000)⟩⟩, .regular ⟨.polynomial 3,[51, 45, 50, 47, 6],⟨areaIndex (2,3,7),true,(31439/250000)⟩⟩,
   .regular ⟨.polynomial 4,[80, 35, 69, 57, 12],⟨areaIndex (0,3,7),true,(28359/250000)⟩⟩, .regular ⟨.polynomial 5,[81, 35, 69, 59, 22],⟨areaIndex (1,3,8),true,(23643/250000)⟩⟩,
   .regular ⟨.polynomial 6,[76, 36, 70, 53, 23],⟨areaIndex (2,3,8),true,(56921/500000)⟩⟩, .regular ⟨.polynomial 7,[54, 39, 53, 42, 12],⟨areaIndex (3,5,9),true,(170447/500000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 48, 67, 64, 14],⟨areaIndex (0,2,9),true,(19203/200000)⟩⟩, .regular ⟨.polynomial 9,[64, 6, 43, 86, 62, 78, 29],⟨areaIndex (1,4,7),true,(31379/250000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 69, 34, 75, 38, 72, 11],⟨areaIndex (0,5,8),true,(307019/1000000)⟩⟩, .regular ⟨.polynomial 11,[56, 64, 53, 66, 55, 65, 22],⟨areaIndex (4,5,7),true,(195983/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(195983/1000000)⟩, ⟨areaIndex (0,5,8),true,(307019/1000000)⟩, ⟨areaIndex (1,4,7),true,(31379/250000)⟩,
   ⟨areaIndex (0,2,9),true,(19203/200000)⟩, ⟨areaIndex (3,5,9),true,(170447/500000)⟩, ⟨areaIndex (2,3,8),true,(56921/500000)⟩,
   ⟨areaIndex (1,3,8),true,(23643/250000)⟩, ⟨areaIndex (0,3,7),true,(28359/250000)⟩, ⟨areaIndex (2,3,7),true,(31439/250000)⟩,
   ⟨areaIndex (0,2,7),true,(12399/125000)⟩, ⟨areaIndex (0,2,6),true,(119289/1000000)⟩, ⟨areaIndex (0,1,9),true,(94329/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 6, 50, 66, 53, 65, 23],⟨areaIndex (5,7,8),true,(147049/1000000)⟩⟩, .regular ⟨.polynomial 13,[78, 63, 5, 85, 72, 66, 29],⟨areaIndex (1,5,7),true,(51067/250000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 56, 48, 82, 9, 59, 18],⟨areaIndex (0,4,7),true,(78107/500000)⟩⟩, .regular ⟨.polynomial 15,[7, 59, 55, 49, 61, 3, 19],⟨areaIndex (4,7,9),true,(16819/125000)⟩⟩,
   .regular ⟨.polynomial 16,[81, 40, 75, 49, 79, 42, 16],⟨areaIndex (0,4,8),true,(19043/100000)⟩⟩, .regular ⟨.polynomial 17,[64, 41, 57, 50, 63, 43, 17],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 18,[94, 40, 71, 77, 90, 10, 24],⟨areaIndex (0,3,7),true,(14817/125000)⟩⟩, .regular ⟨.polynomial 19,[95, 6, 84, 70, 93, 48, 27],⟨areaIndex (0,7,8),true,(99349/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 71, 72, 49, 74, 45, 29],⟨areaIndex (5,7,8),true,(74429/500000)⟩⟩, .regular ⟨.polynomial 21,[56, 57, 66, 49, 68, 45, 26],⟨areaIndex (5,8,9),true,(92453/500000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 2, 60],⟨areaIndex (0,2,8),true,(291541/1000000)⟩⟩, .regular ⟨.polynomial 23,[87, 6, 56],⟨areaIndex (0,3,4),true,(37643/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(37643/100000)⟩, ⟨areaIndex (0,2,8),true,(291541/1000000)⟩, ⟨areaIndex (5,8,9),true,(92453/500000)⟩,
   ⟨areaIndex (5,7,8),true,(74429/500000)⟩, ⟨areaIndex (0,7,8),true,(99349/1000000)⟩, ⟨areaIndex (0,3,7),true,(14817/125000)⟩,
   ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (0,4,8),true,(19043/100000)⟩, ⟨areaIndex (4,7,9),true,(16819/125000)⟩,
   ⟨areaIndex (0,4,7),true,(78107/500000)⟩, ⟨areaIndex (1,5,7),true,(51067/250000)⟩, ⟨areaIndex (5,7,8),true,(147049/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[9, 82, 8],⟨areaIndex (0,4,9),true,(191883/500000)⟩⟩, .regular ⟨.polynomial 25,[82, 78, 21],⟨areaIndex (1,2,3),true,(77939/250000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 8, 59],⟨areaIndex (2,3,4),true,(328617/1000000)⟩⟩, .regular ⟨.polynomial 27,[57, 56, 6],⟨areaIndex (3,5,7),true,(167429/500000)⟩⟩,
   .regular ⟨.polynomial 28,[58, 56, 6],⟨areaIndex (3,5,9),true,(185453/500000)⟩⟩, .support 29 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [61, 31] ⟨areaIndex (3,7,9),true,(149283/1000000)⟩,
   .regular ⟨.polynomial 30,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(671383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,2,3, true⟩,[50, 75, 92, 30, 52, 1],⟨areaIndex (2,3,6),false,(158101/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[50, 63, 22, 97, 105, 86, 19],⟨areaIndex (1,7,8),true,(104757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[51, 64, 23, 98, 25, 80, 74],⟨areaIndex (2,8,9),true,(28243/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[51, 5, 93, 16, 112, 9, 91],⟨areaIndex (1,2,7),true,(23769/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23769/200000)⟩, ⟨areaIndex (2,8,9),true,(28243/250000)⟩, ⟨areaIndex (1,7,8),true,(104757/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(158101/200000)⟩, ⟨areaIndex (2,4,5),false,(671383/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,7,9),true,(149283/1000000)⟩, ⟨areaIndex (3,5,9),true,(185453/500000)⟩, ⟨areaIndex (3,5,7),true,(167429/500000)⟩,
   ⟨areaIndex (2,3,4),true,(328617/1000000)⟩, ⟨areaIndex (1,2,3),true,(77939/250000)⟩, ⟨areaIndex (0,4,9),true,(191883/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[51, 63, 96, 97, 12, 101],⟨areaIndex (0,3,6),true,(166379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, false⟩,[52, 64, 97, 98, 12, 96],⟨areaIndex (0,6,9),true,(167519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[53, 65, 98, 99, 19, 72, 10],⟨areaIndex (3,6,7),true,(1771/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[50, 35, 92, 3, 114, 108, 15],⟨areaIndex (0,4,7),true,(28407/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[51, 36, 93, 4, 111, 17, 104],⟨areaIndex (0,7,8),true,(123169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[51, 85, 31, 5, 90, 6, 65],⟨areaIndex (7,8,9),true,(4741/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[49, 12, 92, 95, 115, 5, 4],⟨areaIndex (0,6,7),true,(112539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[10, 4, 82, 39, 120, 119, 116],⟨areaIndex (0,1,7),true,(51103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 32, 86, 88, 17, 91],⟨areaIndex (2,3,7),true,(35413/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 33, 87, 89, 14, 80],⟨areaIndex (3,5,7),false,(642843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 34, 88, 90, 92, 78, 17],⟨areaIndex (3,7,9),true,(7863/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[48, 71, 75, 80, 94, 92, 87],⟨areaIndex (2,5,8),true,(376383/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(376383/1000000)⟩, ⟨areaIndex (3,7,9),true,(7863/50000)⟩, ⟨areaIndex (3,5,7),false,(642843/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(35413/250000)⟩, ⟨areaIndex (0,1,7),true,(51103/500000)⟩, ⟨areaIndex (0,6,7),true,(112539/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(4741/40000)⟩, ⟨areaIndex (0,7,8),true,(123169/1000000)⟩, ⟨areaIndex (0,4,7),true,(28407/125000)⟩,
   ⟨areaIndex (3,6,7),true,(1771/10000)⟩, ⟨areaIndex (0,6,9),true,(167519/1000000)⟩, ⟨areaIndex (0,3,6),true,(166379/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[49, 72, 76, 81, 3, 92, 85],⟨areaIndex (2,7,8),true,(2549/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[50, 73, 77, 82, 21, 37, 71],⟨areaIndex (5,7,8),true,(156511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 0, 79, 80, 97, 5],⟨areaIndex (2,3,8),true,(120893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 1, 80, 81, 97, 91, 88],⟨areaIndex (2,8,9),true,(29977/250000)⟩⟩,
   .support 32 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (20164/15625)⟩ [111, 73] ⟨areaIndex (1,5,9),true,(251763/500000)⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (0,4,5), areaIndex (0,4,9), (1156/625)⟩ [112, 68] ⟨areaIndex (0,4,9),true,(58687/125000)⟩,
   .regular ⟨.polynomial 34,[5, 83],⟨areaIndex (2,3,5),true,(70181/100000)⟩⟩, .regular ⟨.polynomial 35,[36, 113, 8],⟨areaIndex (0,3,9),true,(92199/250000)⟩⟩,
   .regular ⟨.polynomial 36,[116, 13, 79],⟨areaIndex (0,5,7),true,(298539/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 115, 15],⟨areaIndex (0,8,9),true,(167347/500000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 24, 9],⟨areaIndex (1,2,8),true,(162781/500000)⟩⟩, .regular ⟨.polynomial 39,[112, 109, 12],⟨areaIndex (1,3,9),true,(17163/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(17163/50000)⟩, ⟨areaIndex (1,2,8),true,(162781/500000)⟩, ⟨areaIndex (0,8,9),true,(167347/500000)⟩,
   ⟨areaIndex (0,5,7),true,(298539/1000000)⟩, ⟨areaIndex (0,3,9),true,(92199/250000)⟩, ⟨areaIndex (2,3,5),true,(70181/100000)⟩,
   ⟨areaIndex (0,4,9),true,(58687/125000)⟩, ⟨areaIndex (1,5,9),true,(251763/500000)⟩, ⟨areaIndex (2,8,9),true,(29977/250000)⟩,
   ⟨areaIndex (2,3,8),true,(120893/1000000)⟩, ⟨areaIndex (5,7,8),true,(156511/1000000)⟩, ⟨areaIndex (2,7,8),true,(2549/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[9, 42, 93],⟨areaIndex (2,3,4),true,(83917/250000)⟩⟩, .regular ⟨.polynomial 41,[122, 120, 7, 121, 76],⟨areaIndex (0,6,9),true,(36169/200000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 104, 7, 106, 30],⟨areaIndex (2,3,7),true,(143711/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 92, 0, 93, 17],⟨areaIndex (2,3,8),true,(122321/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[106, 58, 15, 118, 16, 117, 75],⟨areaIndex (5,7,8),true,(169443/1000000)⟩⟩, .regular ⟨.polynomial 43,[141, 107, 130, 29, 139, 2, 73],⟨areaIndex (0,2,7),true,(112879/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[131, 90, 125, 99, 10, 92, 66],⟨areaIndex (0,4,8),true,(12543/62500)⟩⟩, .regular ⟨.polynomial 44,[121, 91, 14, 100, 7, 93, 67],⟨areaIndex (1,4,8),true,(44853/250000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 92, 108, 101, 114, 94, 68],⟨areaIndex (2,4,8),true,(122667/1000000)⟩⟩, .regular ⟨.polynomial 18,[145, 91, 122, 128, 25, 40, 75],⟨areaIndex (0,3,7),true,(62547/500000)⟩⟩,
   .regular ⟨.polynomial 21,[105, 18, 115, 98, 15, 94, 75],⟨areaIndex (5,8,9),true,(47587/250000)⟩⟩, .regular ⟨.polynomial 23,[135, 4, 104],⟨areaIndex (0,3,4),true,(6042/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(6042/15625)⟩, ⟨areaIndex (5,8,9),true,(47587/250000)⟩, ⟨areaIndex (0,3,7),true,(62547/500000)⟩,
   ⟨areaIndex (2,4,8),true,(122667/1000000)⟩, ⟨areaIndex (1,4,8),true,(44853/250000)⟩, ⟨areaIndex (0,4,8),true,(12543/62500)⟩,
   ⟨areaIndex (0,2,7),true,(112879/1000000)⟩, ⟨areaIndex (5,7,8),true,(169443/1000000)⟩, ⟨areaIndex (2,3,8),true,(122321/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(143711/1000000)⟩, ⟨areaIndex (0,6,9),true,(36169/200000)⟩, ⟨areaIndex (2,3,4),true,(83917/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[36, 125, 9],⟨areaIndex (1,2,3),true,(88889/250000)⟩⟩, .regular ⟨.polynomial 45,[67, 5, 106],⟨areaIndex (1,3,4),true,(45873/125000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 5, 107],⟨areaIndex (2,3,4),true,(84497/250000)⟩⟩, .regular ⟨.polynomial 27,[105, 104, 10],⟨areaIndex (3,5,7),true,(355443/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[106, 104, 5],⟨areaIndex (3,5,9),true,(94087/250000)⟩⟩, .regular ⟨.polynomial 46,[4],⟨areaIndex (1,2,5),true,(88889/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (2,4,5),false,(165503/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[98, 123, 39, 13, 21, 27, 103],⟨areaIndex (7,8,9),true,(31587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,3, false⟩,[95, 107, 140, 141, 8, 145],⟨areaIndex (0,3,6),true,(83987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[94, 103, 139, 24, 14, 107, 105],⟨areaIndex (4,7,8),true,(52189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[94, 2, 140, 41, 159, 23, 138],⟨areaIndex (1,2,7),true,(7757/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[94, 20, 136, 0, 158, 152, 11],⟨areaIndex (0,4,7),true,(57721/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(57721/250000)⟩, ⟨areaIndex (1,2,7),true,(7757/62500)⟩, ⟨areaIndex (4,7,8),true,(52189/500000)⟩,
   ⟨areaIndex (0,3,6),true,(83987/500000)⟩, ⟨areaIndex (7,8,9),true,(31587/250000)⟩, ⟨areaIndex (2,4,5),false,(165503/250000)⟩,
   ⟨areaIndex (1,2,5),true,(88889/250000)⟩, ⟨areaIndex (3,5,9),true,(94087/250000)⟩, ⟨areaIndex (3,5,7),true,(355443/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(84497/250000)⟩, ⟨areaIndex (1,3,4),true,(45873/125000)⟩, ⟨areaIndex (1,2,3),true,(88889/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[91, 37, 134, 137, 157, 3, 22],⟨areaIndex (0,6,7),true,(11451/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 73, 127, 129, 10, 30],⟨areaIndex (2,3,7),true,(146071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 74, 128, 130, 55, 121],⟨areaIndex (3,5,7),false,(9986/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 75, 129, 131, 133, 119, 10],⟨areaIndex (3,7,9),true,(79467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[89, 112, 116, 121, 33, 133, 128],⟨areaIndex (2,5,8),true,(377821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[90, 113, 117, 122, 3, 133, 126],⟨areaIndex (2,7,8),true,(51387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 25, 119, 120, 35, 4],⟨areaIndex (2,3,8),true,(6169/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 26, 120, 121, 137, 131, 128],⟨areaIndex (2,8,9),true,(60033/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 121],⟨areaIndex (2,3,5),true,(21957/31250)⟩⟩, .regular ⟨.polynomial 35,[23, 151, 5],⟨areaIndex (0,3,9),true,(94257/250000)⟩⟩,
   .regular ⟨.polynomial 36,[154, 9, 117],⟨areaIndex (0,5,7),true,(30051/100000)⟩⟩, .regular ⟨.polynomial 47,[12, 148, 9],⟨areaIndex (1,2,3),true,(363183/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(363183/1000000)⟩, ⟨areaIndex (0,5,7),true,(30051/100000)⟩, ⟨areaIndex (0,3,9),true,(94257/250000)⟩,
   ⟨areaIndex (2,3,5),true,(21957/31250)⟩, ⟨areaIndex (2,8,9),true,(60033/500000)⟩, ⟨areaIndex (2,3,8),true,(6169/50000)⟩,
   ⟨areaIndex (2,7,8),true,(51387/500000)⟩, ⟨areaIndex (2,5,8),true,(377821/1000000)⟩, ⟨areaIndex (3,7,9),true,(79467/500000)⟩,
   ⟨areaIndex (3,5,7),false,(9986/15625)⟩, ⟨areaIndex (2,3,7),true,(146071/1000000)⟩, ⟨areaIndex (0,6,7),true,(11451/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[149, 146, 8],⟨areaIndex (1,3,9),true,(172467/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 28, 130],⟨areaIndex (2,3,4),true,(339047/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[131, 127, 16],⟨areaIndex (3,4,7),true,(145189/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 141, 6, 143, 20],⟨areaIndex (2,3,7),true,(73167/500000)⟩⟩,
   .regular ⟨.polynomial 4,[176, 24, 165, 153, 108],⟨areaIndex (0,3,7),true,(126657/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 130, 1, 131, 14],⟨areaIndex (2,3,8),true,(123537/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 162, 9, 175, 24, 21, 110],⟨areaIndex (0,2,6),true,(160421/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 163, 138, 0, 10, 164, 24],⟨areaIndex (0,3,6),true,(16887/100000)⟩⟩,
   .regular ⟨.polynomial 11,[149, 157, 146, 30, 148, 158, 115],⟨areaIndex (4,5,7),true,(99399/500000)⟩⟩, .regular ⟨.polynomial 12,[147, 99, 15, 159, 16, 158, 116],⟨areaIndex (5,7,8),true,(34097/200000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 148, 7, 28, 159, 151, 75],⟨areaIndex (1,4,7),true,(47933/250000)⟩⟩, .regular ⟨.polynomial 15,[30, 151, 147, 8, 153, 2, 76],⟨areaIndex (4,7,9),true,(29659/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(29659/200000)⟩, ⟨areaIndex (1,4,7),true,(47933/250000)⟩, ⟨areaIndex (5,7,8),true,(34097/200000)⟩,
   ⟨areaIndex (4,5,7),true,(99399/500000)⟩, ⟨areaIndex (0,3,6),true,(16887/100000)⟩, ⟨areaIndex (0,2,6),true,(160421/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(123537/1000000)⟩, ⟨areaIndex (0,3,7),true,(126657/1000000)⟩, ⟨areaIndex (2,3,7),true,(73167/500000)⟩,
   ⟨areaIndex (3,4,7),true,(145189/500000)⟩, ⟨areaIndex (2,3,4),true,(339047/1000000)⟩, ⟨areaIndex (1,3,9),true,(172467/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[173, 132, 167, 141, 14, 134, 108],⟨areaIndex (0,4,8),true,(201629/1000000)⟩⟩, .regular ⟨.polynomial 44,[163, 133, 56, 142, 12, 135, 109],⟨areaIndex (1,4,8),true,(44901/250000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 134, 150, 143, 156, 136, 110],⟨areaIndex (2,4,8),true,(3069/25000)⟩⟩, .regular ⟨.polynomial 21,[146, 19, 156, 139, 18, 135, 116],⟨areaIndex (5,8,9),true,(381/2000)⟩⟩,
   .regular ⟨.polynomial 23,[176, 3, 145],⟨areaIndex (0,3,4),true,(387629/1000000)⟩⟩, .regular ⟨.polynomial 25,[30, 166, 13],⟨areaIndex (1,2,3),true,(181723/500000)⟩⟩,
   .regular ⟨.polynomial 52,[31, 7, 158],⟨areaIndex (1,2,4),true,(102211/250000)⟩⟩, .regular ⟨.polynomial 45,[109, 5, 148],⟨areaIndex (1,3,4),true,(45897/125000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 5, 149],⟨areaIndex (2,3,4),true,(339297/1000000)⟩⟩, .regular ⟨.polynomial 27,[147, 146, 11],⟨areaIndex (3,5,7),true,(71297/200000)⟩⟩,
   .regular ⟨.polynomial 28,[148, 146, 6],⟨areaIndex (3,5,9),true,(753/2000)⟩⟩, .regular ⟨.polynomial 46,[5],⟨areaIndex (1,2,5),true,(181723/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(181723/500000)⟩, ⟨areaIndex (3,5,9),true,(753/2000)⟩, ⟨areaIndex (3,5,7),true,(71297/200000)⟩,
   ⟨areaIndex (2,3,4),true,(339297/1000000)⟩, ⟨areaIndex (1,3,4),true,(45897/125000)⟩, ⟨areaIndex (1,2,4),true,(102211/250000)⟩,
   ⟨areaIndex (1,2,3),true,(181723/500000)⟩, ⟨areaIndex (0,3,4),true,(387629/1000000)⟩, ⟨areaIndex (5,8,9),true,(381/2000)⟩,
   ⟨areaIndex (2,4,8),true,(3069/25000)⟩, ⟨areaIndex (1,4,8),true,(44901/250000)⟩, ⟨areaIndex (0,4,8),true,(201629/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[3],⟨areaIndex (2,4,5),false,(660703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[135, 13, 179, 37, 198, 6, 177],⟨areaIndex (1,2,7),true,(126373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[135, 144, 180, 27, 13, 148, 146],⟨areaIndex (4,7,8),true,(52239/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[134, 23, 176, 1, 198, 192, 10],⟨areaIndex (0,4,7),true,(115929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[135, 24, 177, 2, 197, 21, 20],⟨areaIndex (0,6,7),true,(2317/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 20, 167, 169, 8, 32],⟨areaIndex (2,3,7),true,(146659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 21, 168, 170, 95, 161],⟨areaIndex (3,5,7),false,(638573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 22, 169, 171, 173, 159, 8],⟨areaIndex (3,7,9),true,(79543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[129, 152, 156, 161, 35, 173, 168],⟨areaIndex (2,5,8),true,(377971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[130, 153, 157, 162, 3, 173, 166],⟨areaIndex (2,7,8),true,(51441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 24, 159, 160, 37, 4],⟨areaIndex (2,3,8),true,(123687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 25, 160, 161, 177, 171, 168],⟨areaIndex (2,8,9),true,(15011/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(15011/125000)⟩, ⟨areaIndex (2,3,8),true,(123687/1000000)⟩, ⟨areaIndex (2,7,8),true,(51441/500000)⟩,
   ⟨areaIndex (2,5,8),true,(377971/1000000)⟩, ⟨areaIndex (3,7,9),true,(79543/500000)⟩, ⟨areaIndex (3,5,7),false,(638573/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(146659/1000000)⟩, ⟨areaIndex (0,6,7),true,(2317/20000)⟩, ⟨areaIndex (0,4,7),true,(115929/500000)⟩,
   ⟨areaIndex (4,7,8),true,(52239/500000)⟩, ⟨areaIndex (1,2,7),true,(126373/1000000)⟩, ⟨areaIndex (2,4,5),false,(660703/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[2, 161],⟨areaIndex (2,3,5),true,(175683/250000)⟩⟩, .regular ⟨.polynomial 35,[32, 191, 5],⟨areaIndex (0,3,9),true,(378743/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[194, 9, 157],⟨areaIndex (0,5,7),true,(6037/20000)⟩⟩, .regular ⟨.polynomial 47,[13, 188, 9],⟨areaIndex (1,2,3),true,(22877/62500)⟩⟩,
   .regular ⟨.polynomial 39,[189, 186, 8],⟨areaIndex (1,3,9),true,(172543/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 26, 170],⟨areaIndex (2,3,4),true,(339447/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[171, 167, 15],⟨areaIndex (3,4,7),true,(145239/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 181, 6, 183, 18],⟨areaIndex (2,3,7),true,(18337/125000)⟩⟩,
   .regular ⟨.polynomial 4,[216, 22, 205, 193, 148],⟨areaIndex (0,3,7),true,(126837/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 170, 1, 171, 14],⟨areaIndex (2,3,8),true,(30927/250000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 202, 9, 215, 22, 38, 150],⟨areaIndex (0,2,6),true,(81183/500000)⟩⟩, .regular ⟨.polynomial 50,[5, 203, 178, 0, 10, 204, 22],⟨areaIndex (0,3,6),true,(3391/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(3391/20000)⟩, ⟨areaIndex (0,2,6),true,(81183/500000)⟩, ⟨areaIndex (2,3,8),true,(30927/250000)⟩,
   ⟨areaIndex (0,3,7),true,(126837/1000000)⟩, ⟨areaIndex (2,3,7),true,(18337/125000)⟩, ⟨areaIndex (3,4,7),true,(145239/500000)⟩,
   ⟨areaIndex (2,3,4),true,(339447/1000000)⟩, ⟨areaIndex (1,3,9),true,(172543/500000)⟩, ⟨areaIndex (1,2,3),true,(22877/62500)⟩,
   ⟨areaIndex (0,5,7),true,(6037/20000)⟩, ⟨areaIndex (0,3,9),true,(378743/1000000)⟩, ⟨areaIndex (2,3,5),true,(175683/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 11,[189, 197, 186, 28, 188, 198, 155],⟨areaIndex (4,5,7),true,(198823/1000000)⟩⟩, .regular ⟨.polynomial 12,[187, 139, 15, 199, 16, 198, 156],⟨areaIndex (5,7,8),true,(85309/500000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 188, 7, 26, 199, 191, 115],⟨areaIndex (1,4,7),true,(97159/500000)⟩⟩, .regular ⟨.polynomial 15,[28, 191, 187, 8, 193, 2, 116],⟨areaIndex (4,7,9),true,(18543/125000)⟩⟩,
   .regular ⟨.polynomial 16,[213, 172, 207, 181, 14, 174, 148],⟨areaIndex (0,4,8),true,(6307/31250)⟩⟩, .regular ⟨.polynomial 44,[203, 173, 96, 182, 12, 175, 149],⟨areaIndex (1,4,8),true,(179621/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 174, 190, 183, 196, 176, 150],⟨areaIndex (2,4,8),true,(30693/250000)⟩⟩, .regular ⟨.polynomial 21,[186, 19, 196, 179, 18, 175, 156],⟨areaIndex (5,8,9),true,(190521/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[216, 3, 185],⟨areaIndex (0,3,4),true,(24239/62500)⟩⟩, .regular ⟨.polynomial 25,[31, 206, 13],⟨areaIndex (1,2,3),true,(366069/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 7, 198],⟨areaIndex (1,2,4),true,(413691/1000000)⟩⟩, .regular ⟨.polynomial 45,[149, 5, 188],⟨areaIndex (1,3,4),true,(367193/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(367193/1000000)⟩, ⟨areaIndex (1,2,4),true,(413691/1000000)⟩, ⟨areaIndex (1,2,3),true,(366069/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(24239/62500)⟩, ⟨areaIndex (5,8,9),true,(190521/1000000)⟩, ⟨areaIndex (2,4,8),true,(30693/250000)⟩,
   ⟨areaIndex (1,4,8),true,(179621/1000000)⟩, ⟨areaIndex (0,4,8),true,(6307/31250)⟩, ⟨areaIndex (4,7,9),true,(18543/125000)⟩,
   ⟨areaIndex (1,4,7),true,(97159/500000)⟩, ⟨areaIndex (5,7,8),true,(85309/500000)⟩, ⟨areaIndex (4,5,7),true,(198823/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[14, 5, 189],⟨areaIndex (2,3,4),true,(8487/25000)⟩⟩, .regular ⟨.polynomial 27,[187, 186, 11],⟨areaIndex (3,5,7),true,(178309/500000)⟩⟩,
   .regular ⟨.polynomial 28,[188, 186, 6],⟨areaIndex (3,5,9),true,(376521/1000000)⟩⟩, .regular ⟨.polynomial 46,[5],⟨areaIndex (1,2,5),true,(366069/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (2,4,5),false,(16513/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[175, 13, 219, 37, 238, 6, 217],⟨areaIndex (1,2,7),true,(25377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[175, 184, 220, 27, 13, 188, 186],⟨areaIndex (4,7,8),true,(52249/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[174, 23, 216, 1, 238, 232, 10],⟨areaIndex (0,4,7),true,(232077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[175, 24, 217, 2, 237, 21, 20],⟨areaIndex (0,6,7),true,(116291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 20, 207, 209, 8, 32],⟨areaIndex (2,3,7),true,(146741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 21, 208, 210, 135, 201],⟨areaIndex (3,5,7),false,(319249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 22, 209, 211, 213, 199, 8],⟨areaIndex (3,7,9),true,(159107/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(159107/1000000)⟩, ⟨areaIndex (3,5,7),false,(319249/500000)⟩, ⟨areaIndex (2,3,7),true,(146741/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(116291/1000000)⟩, ⟨areaIndex (0,4,7),true,(232077/1000000)⟩, ⟨areaIndex (4,7,8),true,(52249/500000)⟩,
   ⟨areaIndex (1,2,7),true,(25377/200000)⟩, ⟨areaIndex (2,4,5),false,(16513/25000)⟩, ⟨areaIndex (1,2,5),true,(366069/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(376521/1000000)⟩, ⟨areaIndex (3,5,7),true,(178309/500000)⟩, ⟨areaIndex (2,3,4),true,(8487/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[169, 192, 196, 201, 35, 213, 208],⟨areaIndex (2,5,8),true,(377991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[170, 193, 197, 202, 3, 213, 206],⟨areaIndex (2,7,8),true,(102897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 24, 199, 200, 37, 4],⟨areaIndex (2,3,8),true,(123729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 25, 200, 201, 217, 211, 208],⟨areaIndex (2,8,9),true,(120091/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 201],⟨areaIndex (2,3,5),true,(702747/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 231, 5],⟨areaIndex (0,3,9),true,(5921/15625)⟩⟩,
   .regular ⟨.polynomial 36,[234, 9, 197],⟨areaIndex (0,5,7),true,(302291/1000000)⟩⟩, .regular ⟨.polynomial 39,[228, 225, 7],⟨areaIndex (1,3,9),true,(345107/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 25, 209],⟨areaIndex (2,3,4),true,(339501/1000000)⟩⟩, .regular ⟨.polynomial 48,[210, 206, 14],⟨areaIndex (3,4,7),true,(145249/500000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 220, 5, 222, 17],⟨areaIndex (2,3,7),true,(73373/500000)⟩⟩, .regular ⟨.polynomial 4,[255, 21, 244, 232, 187],⟨areaIndex (0,3,7),true,(6343/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(6343/50000)⟩, ⟨areaIndex (2,3,7),true,(73373/500000)⟩, ⟨areaIndex (3,4,7),true,(145249/500000)⟩,
   ⟨areaIndex (2,3,4),true,(339501/1000000)⟩, ⟨areaIndex (1,3,9),true,(345107/1000000)⟩, ⟨areaIndex (0,5,7),true,(302291/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(5921/15625)⟩, ⟨areaIndex (2,3,5),true,(702747/1000000)⟩, ⟨areaIndex (2,8,9),true,(120091/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(123729/1000000)⟩, ⟨areaIndex (2,7,8),true,(102897/1000000)⟩, ⟨areaIndex (2,5,8),true,(377991/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[7, 209, 1, 210, 13],⟨areaIndex (2,3,8),true,(30933/250000)⟩⟩, .regular ⟨.polynomial 11,[226, 234, 223, 25, 225, 235, 192],⟨areaIndex (4,5,7),true,(99413/500000)⟩⟩,
   .regular ⟨.polynomial 12,[224, 176, 12, 236, 13, 235, 193],⟨areaIndex (5,7,8),true,(42659/250000)⟩⟩, .regular ⟨.polynomial 51,[27, 225, 5, 23, 236, 228, 152],⟨areaIndex (1,4,7),true,(6099/31250)⟩⟩,
   .regular ⟨.polynomial 15,[25, 228, 224, 6, 230, 2, 153],⟨areaIndex (4,7,9),true,(148353/1000000)⟩⟩, .regular ⟨.polynomial 16,[250, 209, 244, 218, 11, 211, 185],⟨areaIndex (0,4,8),true,(201847/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[240, 210, 133, 219, 10, 212, 186],⟨areaIndex (1,4,8),true,(179623/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 211, 227, 220, 233, 213, 187],⟨areaIndex (2,4,8),true,(61387/500000)⟩⟩,
   .regular ⟨.polynomial 21,[223, 16, 233, 216, 15, 212, 193],⟨areaIndex (5,8,9),true,(190523/1000000)⟩⟩, .regular ⟨.polynomial 23,[253, 3, 222],⟨areaIndex (0,3,4),true,(387847/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 243, 11],⟨areaIndex (1,2,3),true,(366631/1000000)⟩⟩, .regular ⟨.polynomial 52,[29, 7, 235],⟨areaIndex (1,2,4),true,(415053/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(415053/1000000)⟩, ⟨areaIndex (1,2,3),true,(366631/1000000)⟩, ⟨areaIndex (0,3,4),true,(387847/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(190523/1000000)⟩, ⟨areaIndex (2,4,8),true,(61387/500000)⟩, ⟨areaIndex (1,4,8),true,(179623/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(201847/1000000)⟩, ⟨areaIndex (4,7,9),true,(148353/1000000)⟩, ⟨areaIndex (1,4,7),true,(6099/31250)⟩,
   ⟨areaIndex (5,7,8),true,(42659/250000)⟩, ⟨areaIndex (4,5,7),true,(99413/500000)⟩, ⟨areaIndex (2,3,8),true,(30933/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[186, 5, 225],⟨areaIndex (1,3,4),true,(73439/200000)⟩⟩, .regular ⟨.polynomial 26,[12, 5, 226],⟨areaIndex (2,3,4),true,(169753/500000)⟩⟩,
   .regular ⟨.polynomial 27,[224, 223, 11],⟨areaIndex (3,5,7),true,(89159/250000)⟩⟩, .regular ⟨.polynomial 28,[225, 223, 6],⟨areaIndex (3,5,9),true,(376523/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5],⟨areaIndex (1,2,5),true,(366631/1000000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (2,4,5),false,(330247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[212, 13, 256, 34, 275, 6, 254],⟨areaIndex (1,2,7),true,(127029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[212, 221, 257, 24, 13, 225, 223],⟨areaIndex (4,7,8),true,(104501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[211, 21, 253, 1, 275, 269, 10],⟨areaIndex (0,4,7),true,(58033/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 19, 243, 245, 7, 28],⟨areaIndex (2,3,7),true,(146753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[4, 20, 244, 246, 171, 237],⟨areaIndex (3,5,7),false,(79811/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 21, 245, 247, 249, 235, 7],⟨areaIndex (3,7,9),true,(15911/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(15911/100000)⟩, ⟨areaIndex (3,5,7),false,(79811/125000)⟩, ⟨areaIndex (2,3,7),true,(146753/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(58033/250000)⟩, ⟨areaIndex (4,7,8),true,(104501/1000000)⟩, ⟨areaIndex (1,2,7),true,(127029/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(330247/500000)⟩, ⟨areaIndex (1,2,5),true,(366631/1000000)⟩, ⟨areaIndex (3,5,9),true,(376523/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(89159/250000)⟩, ⟨areaIndex (2,3,4),true,(169753/500000)⟩, ⟨areaIndex (1,3,4),true,(73439/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[205, 228, 232, 237, 31, 249, 244],⟨areaIndex (2,5,8),true,(188997/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[206, 229, 233, 238, 3, 249, 242],⟨areaIndex (2,7,8),true,(102899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 23, 235, 236, 33, 4],⟨areaIndex (2,3,8),true,(24747/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 24, 236, 237, 253, 247, 244],⟨areaIndex (2,8,9),true,(30023/250000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 237],⟨areaIndex (2,3,5),true,(702749/1000000)⟩⟩, .regular ⟨.polynomial 35,[29, 267, 5],⟨areaIndex (0,3,9),true,(37897/100000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 263, 8],⟨areaIndex (1,2,3),true,(183391/500000)⟩⟩, .regular ⟨.polynomial 39,[264, 261, 7],⟨areaIndex (1,3,9),true,(34511/100000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 24, 245],⟨areaIndex (2,3,4),true,(339509/1000000)⟩⟩, .regular ⟨.polynomial 48,[246, 242, 13],⟨areaIndex (3,4,7),true,(290501/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[290, 19, 279, 267, 222],⟨areaIndex (0,3,7),true,(126863/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 257, 1, 18, 268, 260, 184],⟨areaIndex (1,4,7),true,(195349/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(195349/1000000)⟩, ⟨areaIndex (0,3,7),true,(126863/1000000)⟩, ⟨areaIndex (3,4,7),true,(290501/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(339509/1000000)⟩, ⟨areaIndex (1,3,9),true,(34511/100000)⟩, ⟨areaIndex (1,2,3),true,(183391/500000)⟩,
   ⟨areaIndex (0,3,9),true,(37897/100000)⟩, ⟨areaIndex (2,3,5),true,(702749/1000000)⟩, ⟨areaIndex (2,8,9),true,(30023/250000)⟩,
   ⟨areaIndex (2,3,8),true,(24747/200000)⟩, ⟨areaIndex (2,7,8),true,(102899/1000000)⟩, ⟨areaIndex (2,5,8),true,(188997/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[20, 260, 256, 2, 262, 34, 185],⟨areaIndex (4,7,9),true,(74177/500000)⟩⟩, .regular ⟨.polynomial 16,[282, 241, 276, 250, 7, 243, 217],⟨areaIndex (0,4,8),true,(4037/20000)⟩⟩,
   .regular ⟨.polynomial 44,[272, 242, 165, 251, 6, 244, 218],⟨areaIndex (1,4,8),true,(22453/125000)⟩⟩, .regular ⟨.polynomial 21,[254, 11, 264, 247, 10, 243, 224],⟨areaIndex (5,8,9),true,(47631/250000)⟩⟩,
   .regular ⟨.polynomial 23,[284, 2, 253],⟨areaIndex (0,3,4),true,(7757/20000)⟩⟩, .regular ⟨.polynomial 52,[22, 5, 265],⟨areaIndex (1,2,4),true,(207689/500000)⟩⟩,
   .regular ⟨.polynomial 45,[216, 3, 255],⟨areaIndex (1,3,4),true,(91799/250000)⟩⟩, .regular ⟨.polynomial 28,[253, 251, 3],⟨areaIndex (3,5,9),true,(94131/250000)⟩⟩,
   .regular ⟨.polynomial 46,[13],⟨areaIndex (1,2,5),true,(183391/500000)⟩⟩, .regular ⟨.polynomial 31,[12],⟨areaIndex (2,4,5),false,(660491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[240, 9, 284, 25, 303, 4, 282],⟨areaIndex (1,2,7),true,(15883/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[238, 25, 280, 0, 302, 296, 6],⟨areaIndex (0,4,7),true,(46429/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(46429/200000)⟩, ⟨areaIndex (1,2,7),true,(15883/125000)⟩, ⟨areaIndex (2,4,5),false,(660491/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(183391/500000)⟩, ⟨areaIndex (3,5,9),true,(94131/250000)⟩, ⟨areaIndex (1,3,4),true,(91799/250000)⟩,
   ⟨areaIndex (1,2,4),true,(207689/500000)⟩, ⟨areaIndex (0,3,4),true,(7757/20000)⟩, ⟨areaIndex (5,8,9),true,(47631/250000)⟩,
   ⟨areaIndex (1,4,8),true,(22453/125000)⟩, ⟨areaIndex (0,4,8),true,(4037/20000)⟩, ⟨areaIndex (4,7,9),true,(74177/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[2, 46, 270, 272, 15, 19],⟨areaIndex (2,3,7),true,(73377/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 47, 271, 273, 275, 261, 5],⟨areaIndex (3,7,9),true,(159111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[231, 254, 258, 263, 1, 274, 267],⟨areaIndex (2,7,8),true,(1029/10000)⟩⟩, .regular ⟨.polynomial 35,[16, 289, 1],⟨areaIndex (0,3,9),true,(189487/500000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 285, 3],⟨areaIndex (1,2,3),true,(183409/500000)⟩⟩, .regular ⟨.polynomial 12,[275, 227, 2, 287, 28, 286, 244],⟨areaIndex (5,7,8),true,(170639/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 276, 20, 9, 287, 279, 203],⟨areaIndex (1,4,7),true,(195397/1000000)⟩⟩, .regular ⟨.polynomial 16,[300, 259, 294, 268, 3, 261, 235],⟨areaIndex (0,4,8),true,(201851/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[300, 0, 269],⟨areaIndex (0,3,4),true,(387851/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 2, 281],⟨areaIndex (1,2,4),true,(415461/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[268, 267, 4],⟨areaIndex (3,5,7),true,(356639/1000000)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (1,2,5),true,(183409/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(183409/500000)⟩, ⟨areaIndex (3,5,7),true,(356639/1000000)⟩, ⟨areaIndex (1,2,4),true,(415461/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(387851/1000000)⟩, ⟨areaIndex (0,4,8),true,(201851/1000000)⟩, ⟨areaIndex (1,4,7),true,(195397/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(170639/1000000)⟩, ⟨areaIndex (1,2,3),true,(183409/500000)⟩, ⟨areaIndex (0,3,9),true,(189487/500000)⟩,
   ⟨areaIndex (2,7,8),true,(1029/10000)⟩, ⟨areaIndex (3,7,9),true,(159111/1000000)⟩, ⟨areaIndex (2,3,7),true,(73377/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[254, 23, 298, 12, 317, 2, 296],⟨areaIndex (1,2,7),true,(3971/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[252, 12, 294, 0, 316, 310, 4],⟨areaIndex (0,4,7),true,(58037/250000)⟩⟩,
   .regular ⟨.polynomial 4,[318, 3, 307, 295, 250],⟨areaIndex (0,3,7),true,(7929/62500)⟩⟩, .regular ⟨.polynomial 51,[20, 285, 29, 3, 296, 288, 212],⟨areaIndex (1,4,7),true,(195409/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[3, 0, 288],⟨areaIndex (1,2,4),true,(415481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[260, 272, 305, 306, 2, 31, 6],⟨areaIndex (3,6,7),true,(188013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[260, 29, 304, 4, 323, 1, 302],⟨areaIndex (1,2,7),true,(5083/40000)⟩⟩, .regular ⟨.polynomial 47,[0, 300, 18],⟨areaIndex (1,2,3),true,(366829/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 287, 2],⟨areaIndex (2,3,6),true,(427767/1000000)⟩⟩, .regular ⟨.polynomial 46,[1],⟨areaIndex (1,2,5),true,(366829/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 292, 36, 0, 303, 295, 219],⟨areaIndex (1,4,7),true,(195413/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 0, 295],⟨areaIndex (1,2,4),true,(6492/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(6492/15625)⟩, ⟨areaIndex (1,4,7),true,(195413/1000000)⟩, ⟨areaIndex (1,2,5),true,(366829/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(427767/1000000)⟩, ⟨areaIndex (1,2,3),true,(366829/1000000)⟩, ⟨areaIndex (1,2,7),true,(5083/40000)⟩,
   ⟨areaIndex (3,6,7),true,(188013/1000000)⟩, ⟨areaIndex (1,2,4),true,(415481/1000000)⟩, ⟨areaIndex (1,4,7),true,(195409/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(7929/62500)⟩, ⟨areaIndex (0,4,7),true,(58037/250000)⟩, ⟨areaIndex (1,2,7),true,(3971/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[267, 279, 312, 313, 329, 0, 2],⟨areaIndex (1,2,6),true,(185687/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(185687/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (1,2,6),true,(185687/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(427767/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(290501/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhpStage0
