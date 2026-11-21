module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmLLmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((7507/62500),(182493/500000)), ((107327/1000000),(69629/200000)), ((733829/1000000),(881577/1000000)), ((394351/500000),(907/1000)), ((82227/500000),(25139/62500)), ((394351/500000),(986599/1000000)), ((107323/1000000),(16719/31250)), ((26639/125000),(380499/500000)), ((138971/200000),(433051/500000)), ((492777/1000000),(166693/250000)), ((28927/125000),(568611/1000000)), ((91847/200000),(395053/500000)), ((871613/1000000),(1)), ((7507/62500),(111611/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,6,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(47279136309/100000000000)⟩, ⟨areaIndex (4,5,9),false,(3001380901/6250000000)⟩, ⟨areaIndex (3,5,9),false,(797107476813/1000000000000)⟩,
   ⟨areaIndex (2,5,7),false,(123959407903/200000000000)⟩, ⟨areaIndex (2,4,5),false,(251755165097/500000000000)⟩, ⟨areaIndex (2,3,5),false,(928186945429/1000000000000)⟩,
   ⟨areaIndex (1,5,8),false,(269951019889/500000000000)⟩, ⟨areaIndex (1,4,5),false,(401499287321/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(87804208953/125000000000)⟩,
   ⟨areaIndex (1,3,5),false,(978055878127/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(3055497103/4000000000)⟩, ⟨areaIndex (1,2,4),false,(3097/4000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(54993/62500)⟩, ⟨areaIndex (0,3,5),false,(866487/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(146488031561/250000000000)⟩, ⟨areaIndex (0,2,3),false,(421406538039/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(394351/500000)⟩,
   ⟨areaIndex (2,3,4),true,(248244834903/500000000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(56834581347/125000000000)⟩,
   ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(394351/500000)⟩, ⟨areaIndex (1,3,4),true,(602805347/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(47514051117/250000000000)⟩, ⟨areaIndex (1,2,5),true,(38023717771/125000000000)⟩,
   ⟨areaIndex (0,5,9),true,(92329093477/250000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(2556281403/25000000000)⟩,
   ⟨areaIndex (0,2,5),true,(77733772141/250000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(61074273111/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(6543198791/62500000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7136789889/62500000000)⟩, ⟨areaIndex (0,1,3),true,(19186975893/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (47279136309/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (3001380901/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (797107476813/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (123959407903/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (251755165097/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (928186945429/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (269951019889/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (401499287321/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (87804208953/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (978055878127/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (3055497103/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (3097/4000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (54993/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (866487/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (146488031561/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (421406538039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (394351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (248244834903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (56834581347/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (394351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (602805347/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (47514051117/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (38023717771/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (92329093477/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (2556281403/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (77733772141/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (61074273111/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (6543198791/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7136789889/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (19186975893/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,6,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 4 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 6 3 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 5 2 4 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 0 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,6,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (3,7,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (5,7,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (2,3,6) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (5,7,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 8 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 8 0 2 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 2 3 4 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,5,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[49, 45, 36],⟨areaIndex (1,2,3),true,(47007/125000)⟩⟩, .regular ⟨.polynomial 1,[3, 25, 19],⟨areaIndex (3,5,7),false,(106277/250000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 37, 55, 41, 18],⟨areaIndex (2,4,9),true,(68407/500000)⟩⟩, .regular ⟨.polynomial 3,[53, 38, 51, 41, 15],⟨areaIndex (2,5,9),true,(146453/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 40, 60, 49, 16],⟨areaIndex (0,3,7),true,(53777/500000)⟩⟩, .regular ⟨.polynomial 5,[52, 41, 50, 44, 17],⟨areaIndex (3,4,7),true,(147311/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 42, 51, 44, 18],⟨areaIndex (3,5,7),true,(211381/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 41, 62, 51, 18],⟨areaIndex (0,4,8),true,(24269/250000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 27, 50, 28, 14],⟨areaIndex (5,6,7),true,(135563/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 28, 41, 2, 12],⟨areaIndex (3,5,8),true,(150061/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 28, 6, 3, 12],⟨areaIndex (2,5,7),true,(62979/200000)⟩⟩, .regular ⟨.polynomial 11,[49, 28, 7, 1, 13],⟨areaIndex (2,5,8),true,(11959/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(11959/100000)⟩, ⟨areaIndex (2,5,7),true,(62979/200000)⟩, ⟨areaIndex (3,5,8),true,(150061/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(135563/1000000)⟩, ⟨areaIndex (0,4,8),true,(24269/250000)⟩, ⟨areaIndex (3,5,7),true,(211381/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(147311/1000000)⟩, ⟨areaIndex (0,3,7),true,(53777/500000)⟩, ⟨areaIndex (2,5,9),true,(146453/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(68407/500000)⟩, ⟨areaIndex (3,5,7),false,(106277/250000)⟩, ⟨areaIndex (1,2,3),true,(47007/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 29, 39, 31, 12],⟨areaIndex (3,5,8),true,(44523/250000)⟩⟩, .regular ⟨.polynomial 13,[58, 2, 55, 49, 11],⟨areaIndex (1,2,7),true,(220713/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 41, 55, 49, 22],⟨areaIndex (2,5,9),true,(152081/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 67, 34, 71, 3, 10, 29],⟨areaIndex (2,7,8),true,(7137/62500)⟩⟩,
   .regular ⟨.polynomial 16,[37, 15, 46, 63, 13, 61, 24],⟨areaIndex (2,4,7),true,(147711/1000000)⟩⟩, .regular ⟨.polynomial 17,[36, 14, 34, 0, 35, 51, 21],⟨areaIndex (7,8,9),true,(26021/250000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 49, 36, 55, 42, 51, 20],⟨areaIndex (2,6,7),true,(133167/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 46, 48, 47, 16, 6, 24],⟨areaIndex (4,8,9),true,(6569/62500)⟩⟩,
   .regular ⟨.polynomial 20,[75, 37, 54, 71, 12, 5, 21],⟨areaIndex (0,2,8),true,(47333/200000)⟩⟩, .regular ⟨.polynomial 21,[7, 66, 57],⟨areaIndex (1,2,3),true,(406713/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 3, 48],⟨areaIndex (2,3,6),true,(319167/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 7, 42],⟨areaIndex (2,5,7),true,(163391/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(163391/500000)⟩, ⟨areaIndex (2,3,6),true,(319167/1000000)⟩, ⟨areaIndex (1,2,3),true,(406713/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(47333/200000)⟩, ⟨areaIndex (4,8,9),true,(6569/62500)⟩, ⟨areaIndex (2,6,7),true,(133167/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(26021/250000)⟩, ⟨areaIndex (2,4,7),true,(147711/1000000)⟩, ⟨areaIndex (2,7,8),true,(7137/62500)⟩,
   ⟨areaIndex (2,5,9),true,(152081/1000000)⟩, ⟨areaIndex (1,2,7),true,(220713/1000000)⟩, ⟨areaIndex (3,5,8),true,(44523/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[49, 48, 6],⟨areaIndex (3,8,9),true,(72521/250000)⟩⟩, .regular ⟨.polynomial 25,[44, 42, 7],⟨areaIndex (5,7,9),true,(72521/250000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(406713/1000000)⟩⟩, .regular ⟨.polynomial 27,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[40, 64, 73, 14, 86, 7, 80],⟨areaIndex (0,7,8),true,(112251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[41, 65, 74, 15, 39, 38],⟨areaIndex (1,5,7),false,(81829/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[0, 21, 70, 73, 78, 15, 60],⟨areaIndex (2,6,9),true,(49857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[3, 24, 7, 67, 3],⟨areaIndex (2,5,7),false,(602619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[36, 55, 20, 66, 42, 39],⟨areaIndex (1,5,8),false,(134179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[37, 56, 21, 67, 63, 54, 7],⟨areaIndex (7,8,9),true,(64701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 53, 18, 22, 73, 62, 28],⟨areaIndex (3,4,8),true,(166047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[37, 9, 59, 28, 13, 8, 83],⟨areaIndex (1,2,7),true,(30471/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30471/125000)⟩, ⟨areaIndex (3,4,8),true,(166047/1000000)⟩, ⟨areaIndex (7,8,9),true,(64701/500000)⟩,
   ⟨areaIndex (1,5,8),false,(134179/250000)⟩, ⟨areaIndex (2,5,7),false,(602619/1000000)⟩, ⟨areaIndex (2,6,9),true,(49857/500000)⟩,
   ⟨areaIndex (1,5,7),false,(81829/100000)⟩, ⟨areaIndex (0,7,8),true,(112251/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(406713/1000000)⟩, ⟨areaIndex (5,7,9),true,(72521/250000)⟩, ⟨areaIndex (3,8,9),true,(72521/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[38, 10, 60, 29, 13, 69, 5],⟨areaIndex (2,6,7),true,(177087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[39, 54, 12, 24, 98, 96, 94],⟨areaIndex (0,1,8),true,(107147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[40, 55, 13, 25, 76, 23],⟨areaIndex (2,5,8),true,(125997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[40, 56, 19, 62, 94, 93, 92],⟨areaIndex (0,2,8),true,(262523/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 85, 76],⟨areaIndex (1,2,3),true,(53721/125000)⟩⟩, .regular ⟨.polynomial 28,[77, 4, 67],⟨areaIndex (2,3,6),true,(363087/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 3, 65],⟨areaIndex (2,4,5),true,(311997/1000000)⟩⟩, .regular ⟨.polynomial 30,[62, 60, 9],⟨areaIndex (5,7,9),true,(157701/500000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 79, 92, 82, 56],⟨areaIndex (2,5,9),true,(2503/15625)⟩⟩, .regular ⟨.polynomial 8,[88, 64, 87, 65, 12],⟨areaIndex (5,6,7),true,(8523/62500)⟩⟩,
   .regular ⟨.polynomial 11,[84, 63, 1, 33, 48],⟨areaIndex (2,5,8),true,(127809/1000000)⟩⟩, .regular ⟨.polynomial 16,[68, 6, 77, 94, 44, 92, 55],⟨areaIndex (2,4,7),true,(154823/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(154823/1000000)⟩, ⟨areaIndex (2,5,8),true,(127809/1000000)⟩, ⟨areaIndex (5,6,7),true,(8523/62500)⟩,
   ⟨areaIndex (2,5,9),true,(2503/15625)⟩, ⟨areaIndex (5,7,9),true,(157701/500000)⟩, ⟨areaIndex (2,4,5),true,(311997/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(363087/1000000)⟩, ⟨areaIndex (1,2,3),true,(53721/125000)⟩, ⟨areaIndex (0,2,8),true,(262523/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(125997/1000000)⟩, ⟨areaIndex (0,1,8),true,(107147/1000000)⟩, ⟨areaIndex (2,6,7),true,(177087/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 18,[41, 17, 4, 6, 72, 81, 50],⟨areaIndex (2,6,7),true,(1131/6250)⟩⟩, .regular ⟨.polynomial 31,[76, 83, 4, 14, 84, 72, 21],⟨areaIndex (4,8,9),true,(55011/500000)⟩⟩,
   .regular ⟨.polynomial 32,[105, 16, 47, 21, 103, 72, 63],⟨areaIndex (2,7,8),true,(5213/40000)⟩⟩, .regular ⟨.polynomial 33,[90, 70, 79, 0, 8, 76, 23],⟨areaIndex (4,7,8),true,(96261/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[88, 3, 78],⟨areaIndex (2,3,6),true,(4587/12500)⟩⟩, .regular ⟨.polynomial 34,[87, 6, 76],⟨areaIndex (2,4,5),true,(313809/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13],⟨areaIndex (1,2,5),true,(53721/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[67, 91, 100, 19, 17, 15, 107],⟨areaIndex (0,7,8),true,(29403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[26, 10, 96, 99, 104, 11, 86],⟨areaIndex (2,6,9),true,(25159/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[61, 80, 10, 91, 67, 64],⟨areaIndex (1,5,8),false,(530801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[62, 81, 11, 92, 88, 79, 14],⟨areaIndex (7,8,9),true,(67039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[27, 78, 8, 12, 98, 87, 53],⟨areaIndex (3,4,8),true,(166787/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(166787/1000000)⟩, ⟨areaIndex (7,8,9),true,(67039/500000)⟩, ⟨areaIndex (1,5,8),false,(530801/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(25159/250000)⟩, ⟨areaIndex (0,7,8),true,(29403/250000)⟩, ⟨areaIndex (1,2,5),true,(53721/125000)⟩,
   ⟨areaIndex (2,4,5),true,(313809/1000000)⟩, ⟨areaIndex (2,3,6),true,(4587/12500)⟩, ⟨areaIndex (4,7,8),true,(96261/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(5213/40000)⟩, ⟨areaIndex (4,8,9),true,(55011/500000)⟩, ⟨areaIndex (2,6,7),true,(1131/6250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[62, 16, 84, 53, 19, 5, 108],⟨areaIndex (1,2,7),true,(33193/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[63, 17, 85, 54, 8, 94, 4],⟨areaIndex (2,6,7),true,(101713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[63, 79, 12, 85, 117, 116, 115],⟨areaIndex (0,2,8),true,(13233/50000)⟩⟩, .regular ⟨.polynomial 0,[2, 108, 99],⟨areaIndex (1,2,3),true,(56443/125000)⟩⟩,
   .regular ⟨.polynomial 28,[100, 2, 90],⟨areaIndex (2,3,6),true,(194713/500000)⟩⟩, .regular ⟨.polynomial 30,[84, 82, 6],⟨areaIndex (5,7,9),true,(160039/500000)⟩⟩,
   .regular ⟨.polynomial 35,[121, 96, 119, 18, 81],⟨areaIndex (2,4,9),true,(68583/500000)⟩⟩, .regular ⟨.polynomial 3,[12, 102, 115, 105, 79],⟨areaIndex (2,5,9),true,(81641/500000)⟩⟩,
   .regular ⟨.polynomial 8,[111, 87, 110, 88, 10],⟨areaIndex (5,6,7),true,(137887/1000000)⟩⟩, .regular ⟨.polynomial 11,[107, 86, 1, 56, 71],⟨areaIndex (2,5,8),true,(257/2000)⟩⟩,
   .regular ⟨.polynomial 16,[91, 6, 100, 117, 3, 115, 78],⟨areaIndex (2,4,7),true,(19719/125000)⟩⟩, .regular ⟨.polynomial 31,[98, 105, 3, 11, 106, 94, 43],⟨areaIndex (4,8,9),true,(110721/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(110721/1000000)⟩, ⟨areaIndex (2,4,7),true,(19719/125000)⟩, ⟨areaIndex (2,5,8),true,(257/2000)⟩,
   ⟨areaIndex (5,6,7),true,(137887/1000000)⟩, ⟨areaIndex (2,5,9),true,(81641/500000)⟩, ⟨areaIndex (2,4,9),true,(68583/500000)⟩,
   ⟨areaIndex (5,7,9),true,(160039/500000)⟩, ⟨areaIndex (2,3,6),true,(194713/500000)⟩, ⟨areaIndex (1,2,3),true,(56443/125000)⟩,
   ⟨areaIndex (0,2,8),true,(13233/50000)⟩, ⟨areaIndex (2,6,7),true,(101713/500000)⟩, ⟨areaIndex (1,2,7),true,(33193/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 32,[127, 13, 5, 16, 125, 20, 85],⟨areaIndex (2,7,8),true,(135273/1000000)⟩⟩, .regular ⟨.polynomial 33,[112, 92, 101, 0, 19, 98, 45],⟨areaIndex (4,7,8),true,(48477/500000)⟩⟩,
   .regular ⟨.polynomial 34,[108, 4, 97],⟨areaIndex (2,4,5),true,(629/2000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (1,2,5),true,(56443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[88, 112, 121, 15, 38, 13, 128],⟨areaIndex (0,7,8),true,(117899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[47, 8, 117, 120, 125, 9, 107],⟨areaIndex (2,6,9),true,(100987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[82, 101, 8, 112, 88, 85],⟨areaIndex (1,5,8),false,(8286/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[83, 102, 9, 113, 109, 100, 13],⟨areaIndex (7,8,9),true,(67471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[48, 99, 7, 10, 119, 108, 74],⟨areaIndex (3,4,8),true,(3337/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[83, 15, 105, 74, 17, 5, 129],⟨areaIndex (1,2,7),true,(55761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[84, 16, 106, 75, 17, 115, 4],⟨areaIndex (2,6,7),true,(214147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[84, 100, 11, 106, 138, 137, 136],⟨areaIndex (0,2,8),true,(66241/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(66241/250000)⟩, ⟨areaIndex (2,6,7),true,(214147/1000000)⟩, ⟨areaIndex (1,2,7),true,(55761/200000)⟩,
   ⟨areaIndex (3,4,8),true,(3337/20000)⟩, ⟨areaIndex (7,8,9),true,(67471/500000)⟩, ⟨areaIndex (1,5,8),false,(8286/15625)⟩,
   ⟨areaIndex (2,6,9),true,(100987/1000000)⟩, ⟨areaIndex (0,7,8),true,(117899/1000000)⟩, ⟨areaIndex (1,2,5),true,(56443/125000)⟩,
   ⟨areaIndex (2,4,5),true,(629/2000)⟩, ⟨areaIndex (4,7,8),true,(48477/500000)⟩, ⟨areaIndex (2,7,8),true,(135273/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 0,[2, 129, 120],⟨areaIndex (1,2,3),true,(92961/200000)⟩⟩, .regular ⟨.polynomial 28,[121, 2, 111],⟨areaIndex (2,3,6),true,(400147/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[105, 103, 6],⟨areaIndex (5,7,9),true,(160471/500000)⟩⟩, .regular ⟨.polynomial 35,[142, 117, 140, 16, 102],⟨areaIndex (2,4,9),true,(137677/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 123, 136, 126, 100],⟨areaIndex (2,5,9),true,(831/5000)⟩⟩, .regular ⟨.polynomial 8,[132, 108, 131, 109, 10],⟨areaIndex (5,6,7),true,(138017/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[128, 107, 1, 77, 92],⟨areaIndex (2,5,8),true,(2018/15625)⟩⟩, .regular ⟨.polynomial 16,[112, 6, 121, 138, 3, 136, 99],⟨areaIndex (2,4,7),true,(19947/125000)⟩⟩,
   .regular ⟨.polynomial 31,[119, 126, 3, 11, 127, 115, 64],⟨areaIndex (4,8,9),true,(111269/1000000)⟩⟩, .regular ⟨.polynomial 32,[148, 13, 5, 16, 146, 19, 106],⟨areaIndex (2,7,8),true,(34037/250000)⟩⟩,
   .regular ⟨.polynomial 33,[133, 113, 122, 0, 19, 119, 66],⟨areaIndex (4,7,8),true,(19423/200000)⟩⟩, .regular ⟨.polynomial 34,[129, 4, 118],⟨areaIndex (2,4,5),true,(19697/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(19697/62500)⟩, ⟨areaIndex (4,7,8),true,(19423/200000)⟩, ⟨areaIndex (2,7,8),true,(34037/250000)⟩,
   ⟨areaIndex (4,8,9),true,(111269/1000000)⟩, ⟨areaIndex (2,4,7),true,(19947/125000)⟩, ⟨areaIndex (2,5,8),true,(2018/15625)⟩,
   ⟨areaIndex (5,6,7),true,(138017/1000000)⟩, ⟨areaIndex (2,5,9),true,(831/5000)⟩, ⟨areaIndex (2,4,9),true,(137677/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(160471/500000)⟩, ⟨areaIndex (2,3,6),true,(400147/1000000)⟩, ⟨areaIndex (1,2,3),true,(92961/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[11],⟨areaIndex (1,2,5),true,(92961/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[109, 133, 142, 15, 59, 13, 149],⟨areaIndex (0,7,8),true,(117939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[110, 134, 143, 16, 1, 70],⟨areaIndex (2,5,7),false,(601627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[69, 9, 139, 142, 147, 10, 129],⟨areaIndex (2,6,9),true,(101319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[104, 123, 9, 134, 110, 107],⟨areaIndex (1,5,8),false,(264917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[105, 124, 10, 135, 131, 122, 14],⟨areaIndex (7,8,9),true,(135101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 121, 8, 11, 141, 130, 96],⟨areaIndex (3,4,8),true,(16703/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[105, 16, 127, 96, 18, 6, 151],⟨areaIndex (1,2,7),true,(894/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[106, 17, 128, 97, 18, 137, 4],⟨areaIndex (2,6,7),true,(218873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[106, 122, 12, 128, 160, 159, 158],⟨areaIndex (0,2,8),true,(132601/500000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 151, 142],⟨areaIndex (1,2,3),true,(5901/12500)⟩⟩, .regular ⟨.polynomial 28,[143, 2, 133],⟨areaIndex (2,3,6),true,(404873/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(404873/1000000)⟩, ⟨areaIndex (1,2,3),true,(5901/12500)⟩, ⟨areaIndex (0,2,8),true,(132601/500000)⟩,
   ⟨areaIndex (2,6,7),true,(218873/1000000)⟩, ⟨areaIndex (1,2,7),true,(894/3125)⟩, ⟨areaIndex (3,4,8),true,(16703/100000)⟩,
   ⟨areaIndex (7,8,9),true,(135101/1000000)⟩, ⟨areaIndex (1,5,8),false,(264917/500000)⟩, ⟨areaIndex (2,6,9),true,(101319/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(601627/1000000)⟩, ⟨areaIndex (0,7,8),true,(117939/1000000)⟩, ⟨areaIndex (1,2,5),true,(92961/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[127, 125, 6],⟨areaIndex (5,7,9),true,(321101/1000000)⟩⟩, .regular ⟨.polynomial 35,[164, 139, 162, 17, 124],⟨areaIndex (2,4,9),true,(27599/200000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 145, 158, 148, 122],⟨areaIndex (2,5,9),true,(167977/1000000)⟩⟩, .regular ⟨.polynomial 8,[154, 130, 153, 131, 10],⟨areaIndex (5,6,7),true,(138139/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[150, 129, 1, 99, 114],⟨areaIndex (2,5,8),true,(129549/1000000)⟩⟩, .regular ⟨.polynomial 16,[134, 6, 143, 160, 3, 158, 121],⟨areaIndex (2,4,7),true,(160581/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[141, 148, 3, 11, 149, 137, 86],⟨areaIndex (4,8,9),true,(111629/1000000)⟩⟩, .regular ⟨.polynomial 32,[170, 13, 5, 17, 168, 20, 128],⟨areaIndex (2,7,8),true,(136341/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[155, 135, 144, 0, 20, 141, 88],⟨areaIndex (4,7,8),true,(48601/500000)⟩⟩, .regular ⟨.polynomial 34,[151, 4, 140],⟨areaIndex (2,4,5),true,(315549/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (1,2,5),true,(5901/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[131, 155, 164, 15, 81, 13, 171],⟨areaIndex (0,7,8),true,(117971/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(117971/1000000)⟩, ⟨areaIndex (1,2,5),true,(5901/12500)⟩, ⟨areaIndex (2,4,5),true,(315549/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48601/500000)⟩, ⟨areaIndex (2,7,8),true,(136341/1000000)⟩, ⟨areaIndex (4,8,9),true,(111629/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(160581/1000000)⟩, ⟨areaIndex (2,5,8),true,(129549/1000000)⟩, ⟨areaIndex (5,6,7),true,(138139/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(167977/1000000)⟩, ⟨areaIndex (2,4,9),true,(27599/200000)⟩, ⟨areaIndex (5,7,9),true,(321101/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[132, 156, 165, 16, 1, 92],⟨areaIndex (2,5,7),false,(600653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[91, 9, 161, 164, 169, 10, 151],⟨areaIndex (2,6,9),true,(101521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[126, 145, 9, 156, 132, 129],⟨areaIndex (1,5,8),false,(529549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[127, 146, 10, 157, 153, 144, 14],⟨areaIndex (7,8,9),true,(13513/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 143, 8, 11, 163, 152, 118],⟨areaIndex (3,4,8),true,(83593/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[127, 16, 149, 118, 18, 6, 173],⟨areaIndex (1,2,7),true,(289933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[128, 17, 150, 119, 18, 159, 4],⟨areaIndex (2,6,7),true,(55223/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[128, 144, 12, 150, 182, 181, 180],⟨areaIndex (0,2,8),true,(265359/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 173, 164],⟨areaIndex (1,2,3),true,(475933/1000000)⟩⟩, .regular ⟨.polynomial 28,[165, 2, 155],⟨areaIndex (2,3,6),true,(101723/250000)⟩⟩,
   .regular ⟨.polynomial 30,[149, 147, 6],⟨areaIndex (5,7,9),true,(32113/100000)⟩⟩, .regular ⟨.polynomial 35,[186, 161, 184, 17, 146],⟨areaIndex (2,4,9),true,(138171/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(138171/1000000)⟩, ⟨areaIndex (5,7,9),true,(32113/100000)⟩, ⟨areaIndex (2,3,6),true,(101723/250000)⟩,
   ⟨areaIndex (1,2,3),true,(475933/1000000)⟩, ⟨areaIndex (0,2,8),true,(265359/1000000)⟩, ⟨areaIndex (2,6,7),true,(55223/250000)⟩,
   ⟨areaIndex (1,2,7),true,(289933/1000000)⟩, ⟨areaIndex (3,4,8),true,(83593/500000)⟩, ⟨areaIndex (7,8,9),true,(13513/100000)⟩,
   ⟨areaIndex (1,5,8),false,(529549/1000000)⟩, ⟨areaIndex (2,6,9),true,(101521/1000000)⟩, ⟨areaIndex (2,5,7),false,(600653/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[13, 167, 180, 170, 144],⟨areaIndex (2,5,9),true,(21119/125000)⟩⟩, .regular ⟨.polynomial 8,[176, 152, 175, 153, 10],⟨areaIndex (5,6,7),true,(138213/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[172, 151, 1, 121, 136],⟨areaIndex (2,5,8),true,(129767/1000000)⟩⟩, .regular ⟨.polynomial 16,[156, 6, 165, 182, 3, 180, 143],⟨areaIndex (2,4,7),true,(80557/500000)⟩⟩,
   .regular ⟨.polynomial 31,[163, 170, 3, 11, 171, 159, 108],⟨areaIndex (4,8,9),true,(55919/500000)⟩⟩, .regular ⟨.polynomial 32,[192, 13, 5, 17, 190, 20, 150],⟨areaIndex (2,7,8),true,(136403/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[177, 157, 166, 0, 20, 163, 110],⟨areaIndex (4,7,8),true,(97249/1000000)⟩⟩, .regular ⟨.polynomial 34,[173, 4, 162],⟨areaIndex (2,4,5),true,(315767/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (1,2,5),true,(475933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[153, 177, 186, 15, 103, 13, 193],⟨areaIndex (0,7,8),true,(14749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[154, 178, 187, 16, 1, 114],⟨areaIndex (2,5,7),false,(75017/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[113, 9, 183, 186, 191, 10, 173],⟨areaIndex (2,6,9),true,(1588/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(1588/15625)⟩, ⟨areaIndex (2,5,7),false,(75017/125000)⟩, ⟨areaIndex (0,7,8),true,(14749/125000)⟩,
   ⟨areaIndex (1,2,5),true,(475933/1000000)⟩, ⟨areaIndex (2,4,5),true,(315767/1000000)⟩, ⟨areaIndex (4,7,8),true,(97249/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(136403/1000000)⟩, ⟨areaIndex (4,8,9),true,(55919/500000)⟩, ⟨areaIndex (2,4,7),true,(80557/500000)⟩,
   ⟨areaIndex (2,5,8),true,(129767/1000000)⟩, ⟨areaIndex (5,6,7),true,(138213/1000000)⟩, ⟨areaIndex (2,5,9),true,(21119/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[148, 167, 9, 178, 154, 151],⟨areaIndex (1,5,8),false,(33087/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[149, 168, 10, 179, 175, 166, 14],⟨areaIndex (7,8,9),true,(4223/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 165, 8, 11, 185, 174, 140],⟨areaIndex (3,4,8),true,(16727/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[149, 16, 171, 140, 18, 6, 195],⟨areaIndex (1,2,7),true,(291949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[150, 17, 172, 141, 18, 181, 4],⟨areaIndex (2,6,7),true,(110873/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[150, 166, 12, 172, 204, 203, 202],⟨areaIndex (0,2,8),true,(265449/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 195, 186],⟨areaIndex (1,2,3),true,(477949/1000000)⟩⟩, .regular ⟨.polynomial 28,[187, 2, 177],⟨areaIndex (2,3,6),true,(203873/500000)⟩⟩,
   .regular ⟨.polynomial 30,[171, 169, 6],⟨areaIndex (5,7,9),true,(20071/62500)⟩⟩, .regular ⟨.polynomial 35,[208, 183, 206, 17, 168],⟨areaIndex (2,4,9),true,(17283/125000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 189, 202, 192, 166],⟨areaIndex (2,5,9),true,(42367/250000)⟩⟩, .regular ⟨.polynomial 8,[198, 174, 197, 175, 10],⟨areaIndex (5,6,7),true,(69127/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(69127/500000)⟩, ⟨areaIndex (2,5,9),true,(42367/250000)⟩, ⟨areaIndex (2,4,9),true,(17283/125000)⟩,
   ⟨areaIndex (5,7,9),true,(20071/62500)⟩, ⟨areaIndex (2,3,6),true,(203873/500000)⟩, ⟨areaIndex (1,2,3),true,(477949/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(265449/1000000)⟩, ⟨areaIndex (2,6,7),true,(110873/500000)⟩, ⟨areaIndex (1,2,7),true,(291949/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(16727/100000)⟩, ⟨areaIndex (7,8,9),true,(4223/31250)⟩, ⟨areaIndex (1,5,8),false,(33087/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[194, 173, 1, 143, 158],⟨areaIndex (2,5,8),true,(64941/500000)⟩⟩, .regular ⟨.polynomial 16,[178, 6, 187, 204, 3, 202, 165],⟨areaIndex (2,4,7),true,(80697/500000)⟩⟩,
   .regular ⟨.polynomial 31,[185, 192, 3, 11, 193, 181, 130],⟨areaIndex (4,8,9),true,(111949/1000000)⟩⟩, .regular ⟨.polynomial 32,[214, 13, 5, 17, 212, 20, 172],⟨areaIndex (2,7,8),true,(136429/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[199, 179, 188, 0, 20, 185, 132],⟨areaIndex (4,7,8),true,(48637/500000)⟩⟩, .regular ⟨.polynomial 36,[197, 1, 186],⟨areaIndex (2,3,8),true,(322429/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[196, 5, 185],⟨areaIndex (2,4,5),true,(157941/500000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (1,2,5),true,(477949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[176, 200, 209, 16, 126, 14, 216],⟨areaIndex (0,7,8),true,(29501/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[177, 201, 210, 17, 1, 137],⟨areaIndex (2,5,7),false,(299933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[136, 10, 206, 209, 214, 11, 196],⟨areaIndex (2,6,9),true,(10169/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[139, 154, 10, 5, 229, 228, 226],⟨areaIndex (0,1,8),true,(53579/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(53579/500000)⟩, ⟨areaIndex (2,6,9),true,(10169/100000)⟩, ⟨areaIndex (2,5,7),false,(299933/500000)⟩,
   ⟨areaIndex (0,7,8),true,(29501/250000)⟩, ⟨areaIndex (1,2,5),true,(477949/1000000)⟩, ⟨areaIndex (2,4,5),true,(157941/500000)⟩,
   ⟨areaIndex (2,3,8),true,(322429/1000000)⟩, ⟨areaIndex (4,7,8),true,(48637/500000)⟩, ⟨areaIndex (2,7,8),true,(136429/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(111949/1000000)⟩, ⟨areaIndex (2,4,7),true,(80697/500000)⟩, ⟨areaIndex (2,5,8),true,(64941/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[172, 191, 11, 202, 178, 175],⟨areaIndex (1,5,8),false,(529309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[173, 192, 12, 203, 199, 190, 16],⟨areaIndex (7,8,9),true,(135137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 189, 10, 13, 209, 198, 164],⟨areaIndex (3,4,8),true,(83657/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[173, 18, 195, 164, 20, 7, 219],⟨areaIndex (1,2,7),true,(292999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[174, 19, 196, 165, 20, 205, 5],⟨areaIndex (2,6,7),true,(55527/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[174, 190, 14, 196, 228, 227, 226],⟨areaIndex (0,2,8),true,(132749/500000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 219, 210],⟨areaIndex (1,2,3),true,(478999/1000000)⟩⟩, .regular ⟨.polynomial 28,[211, 2, 201],⟨areaIndex (2,3,6),true,(102027/250000)⟩⟩,
   .regular ⟨.polynomial 30,[195, 193, 6],⟨areaIndex (5,7,9),true,(321137/1000000)⟩⟩, .regular ⟨.polynomial 35,[232, 207, 230, 19, 192],⟨areaIndex (2,4,9),true,(17289/125000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 213, 226, 216, 190],⟨areaIndex (2,5,9),true,(84869/500000)⟩⟩, .regular ⟨.polynomial 8,[222, 198, 221, 199, 10],⟨areaIndex (5,6,7),true,(34569/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(34569/250000)⟩, ⟨areaIndex (2,5,9),true,(84869/500000)⟩, ⟨areaIndex (2,4,9),true,(17289/125000)⟩,
   ⟨areaIndex (5,7,9),true,(321137/1000000)⟩, ⟨areaIndex (2,3,6),true,(102027/250000)⟩, ⟨areaIndex (1,2,3),true,(478999/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(132749/500000)⟩, ⟨areaIndex (2,6,7),true,(55527/250000)⟩, ⟨areaIndex (1,2,7),true,(292999/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(83657/500000)⟩, ⟨areaIndex (7,8,9),true,(135137/1000000)⟩, ⟨areaIndex (1,5,8),false,(529309/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[218, 197, 1, 167, 182],⟨areaIndex (2,5,8),true,(64971/500000)⟩⟩, .regular ⟨.polynomial 16,[202, 6, 211, 228, 3, 226, 189],⟨areaIndex (2,4,7),true,(161539/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[209, 216, 3, 11, 217, 205, 154],⟨areaIndex (4,8,9),true,(112007/1000000)⟩⟩, .regular ⟨.polynomial 32,[238, 13, 5, 18, 236, 22, 196],⟨areaIndex (2,7,8),true,(136441/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[223, 203, 212, 0, 21, 209, 156],⟨areaIndex (4,7,8),true,(97287/1000000)⟩⟩, .regular ⟨.polynomial 36,[221, 1, 210],⟨areaIndex (2,3,8),true,(322441/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[220, 5, 209],⟨areaIndex (2,4,5),true,(157971/500000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (1,2,5),true,(478999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[200, 224, 233, 16, 20, 14, 240],⟨areaIndex (0,7,8),true,(29503/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[159, 9, 229, 232, 237, 10, 219],⟨areaIndex (2,6,9),true,(101721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[162, 177, 9, 4, 252, 251, 249],⟨areaIndex (0,1,8),true,(26791/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[195, 214, 10, 225, 201, 198],⟨areaIndex (1,5,8),false,(264633/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(264633/500000)⟩, ⟨areaIndex (0,1,8),true,(26791/250000)⟩, ⟨areaIndex (2,6,9),true,(101721/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(29503/250000)⟩, ⟨areaIndex (1,2,5),true,(478999/1000000)⟩, ⟨areaIndex (2,4,5),true,(157971/500000)⟩,
   ⟨areaIndex (2,3,8),true,(322441/1000000)⟩, ⟨areaIndex (4,7,8),true,(97287/1000000)⟩, ⟨areaIndex (2,7,8),true,(136441/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(112007/1000000)⟩, ⟨areaIndex (2,4,7),true,(161539/1000000)⟩, ⟨areaIndex (2,5,8),true,(64971/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[194, 15, 216, 185, 17, 4, 240],⟨areaIndex (1,2,7),true,(58709/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[195, 16, 217, 186, 17, 226, 3],⟨areaIndex (2,6,7),true,(111131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[195, 211, 11, 217, 249, 248, 247],⟨areaIndex (0,2,8),true,(265523/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 240, 231],⟨areaIndex (1,2,3),true,(95909/200000)⟩⟩,
   .regular ⟨.polynomial 28,[232, 2, 222],⟨areaIndex (2,3,6),true,(204131/500000)⟩⟩, .regular ⟨.polynomial 35,[252, 227, 250, 15, 212],⟨areaIndex (2,4,9),true,(69169/500000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 233, 246, 236, 210],⟨areaIndex (2,5,9),true,(169879/1000000)⟩⟩, .regular ⟨.polynomial 8,[242, 218, 241, 219, 7],⟨areaIndex (5,6,7),true,(138287/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[221, 4, 230, 247, 2, 245, 208],⟨areaIndex (2,4,7),true,(32323/200000)⟩⟩, .regular ⟨.polynomial 32,[256, 31, 3, 12, 254, 16, 214],⟨areaIndex (2,7,8),true,(136447/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[241, 221, 230, 0, 15, 227, 174],⟨areaIndex (4,7,8),true,(48647/500000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(95909/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(95909/200000)⟩, ⟨areaIndex (4,7,8),true,(48647/500000)⟩, ⟨areaIndex (2,7,8),true,(136447/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(32323/200000)⟩, ⟨areaIndex (5,6,7),true,(138287/1000000)⟩, ⟨areaIndex (2,5,9),true,(169879/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(69169/500000)⟩, ⟨areaIndex (2,3,6),true,(204131/500000)⟩, ⟨areaIndex (1,2,3),true,(95909/200000)⟩,
   ⟨areaIndex (0,2,8),true,(265523/1000000)⟩, ⟨areaIndex (2,6,7),true,(111131/500000)⟩, ⟨areaIndex (1,2,7),true,(58709/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[216, 240, 249, 11, 13, 9, 256],⟨areaIndex (0,7,8),true,(118017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[175, 5, 245, 248, 253, 6, 235],⟨areaIndex (2,6,9),true,(101737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[208, 29, 230, 199, 10, 2, 254],⟨areaIndex (1,2,7),true,(293829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[209, 30, 231, 200, 10, 240, 1],⟨areaIndex (2,6,7),true,(222329/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 253, 244],⟨areaIndex (1,2,3),true,(479829/1000000)⟩⟩, .regular ⟨.polynomial 28,[245, 1, 235],⟨areaIndex (2,3,6),true,(408329/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[265, 240, 263, 9, 225],⟨areaIndex (2,4,9),true,(138351/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 246, 259, 249, 223],⟨areaIndex (2,5,9),true,(5311/31250)⟩⟩,
   .regular ⟨.polynomial 11,[250, 229, 0, 199, 214],⟨areaIndex (2,5,8),true,(12999/100000)⟩⟩, .regular ⟨.polynomial 32,[268, 43, 2, 8, 266, 10, 226],⟨areaIndex (2,7,8),true,(2729/20000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 37, 260, 244, 10, 238, 186],⟨areaIndex (1,7,9),true,(299931/1000000)⟩⟩, .regular ⟨.polynomial 38,[257, 0, 215],⟨areaIndex (1,5,9),true,(521139/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(521139/1000000)⟩, ⟨areaIndex (1,7,9),true,(299931/1000000)⟩, ⟨areaIndex (2,7,8),true,(2729/20000)⟩,
   ⟨areaIndex (2,5,8),true,(12999/100000)⟩, ⟨areaIndex (2,5,9),true,(5311/31250)⟩, ⟨areaIndex (2,4,9),true,(138351/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(408329/1000000)⟩, ⟨areaIndex (1,2,3),true,(479829/1000000)⟩, ⟨areaIndex (2,6,7),true,(222329/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(293829/1000000)⟩, ⟨areaIndex (2,6,9),true,(101737/1000000)⟩, ⟨areaIndex (0,7,8),true,(118017/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[250, 3, 239],⟨areaIndex (2,4,5),true,(31599/100000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (1,2,5),true,(479829/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1],⟨areaIndex (2,3,4),false,(68401/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[231, 255, 264, 12, 1, 191],⟨areaIndex (2,5,7),false,(299807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 239, 6, 7, 259, 248, 214],⟨areaIndex (3,4,8),true,(33471/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[221, 51, 238, 240, 263, 5],⟨areaIndex (1,5,8),true,(119511/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(119511/500000)⟩, ⟨areaIndex (3,4,8),true,(33471/200000)⟩, ⟨areaIndex (2,5,7),false,(299807/500000)⟩,
   ⟨areaIndex (2,3,4),false,(68401/100000)⟩, ⟨areaIndex (1,2,5),true,(479829/1000000)⟩, ⟨areaIndex (2,4,5),true,(31599/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(119511/500000)⟩,
   ⟨areaIndex (2,3,4),false,(68401/100000)⟩, ⟨areaIndex (2,3,6),true,(408329/1000000)⟩, ⟨areaIndex (2,4,5),true,(31599/100000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(33471/200000)⟩, ⟨areaIndex (3,5,8),true,(44523/250000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(321137/1000000)⟩,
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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpmStage0
