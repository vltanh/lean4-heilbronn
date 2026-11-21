module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((126811/1000000),(16503/25000)), ((213/2000),(201211/500000)), ((227081/500000),(419937/500000)), ((303299/500000),(907/1000)), ((213/2000),(52029/62500)), ((303299/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((413177/1000000),(419937/500000)), ((176349/1000000),(320187/500000)), ((213/2000),(154877/250000)), ((67727/250000),(843667/1000000)), ((813611/1000000),(1)), ((326231/1000000),(5893/8000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3521540333/4000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩, ⟨areaIndex (1,5,9),false,(15551209/16000000)⟩,
   ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,4,5),false,(52029/62500)⟩, ⟨areaIndex (1,3,9),false,(1037834203/2000000000)⟩,
   ⟨areaIndex (1,3,5),false,(1980191/2000000)⟩, ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩, ⟨areaIndex (0,5,9),false,(873189/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(85195077/100000000)⟩, ⟨areaIndex (0,3,9),false,(580769/1000000)⟩, ⟨areaIndex (0,3,5),false,(873189/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(83893433049/100000000000)⟩, ⟨areaIndex (0,2,3),false,(2710837791/3125000000)⟩, ⟨areaIndex (0,1,9),false,(69090729511/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(8578766563/12500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303299/500000)⟩,
   ⟨areaIndex (1,3,4),true,(103764953/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(193743810561/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(355816631/2000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (3521540333/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478881467/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (15551209/16000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (1787/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (52029/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1037834203/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1980191/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (332585109/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (873189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (85195077/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (580769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (873189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (83893433049/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2710837791/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (69090729511/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (8578766563/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (103764953/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (193743810561/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (355816631/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,4,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 1 2 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 1 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 0 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 7 0 1 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 8 1 2 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 7 0 4 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,4) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨0,1,4,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,4,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,5,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 8 1 2 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 8 1 2 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 52, 20],⟨areaIndex (0,4,7),false,(665951/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 56, 20],⟨areaIndex (0,8,9),false,(665951/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 57, 53],⟨areaIndex (4,8,9),false,(479951/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 55, 20],⟨areaIndex (0,5,7),false,(687189/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[68, 58, 66, 64, 16],⟨areaIndex (0,1,9),true,(28273/200000)⟩⟩, .regular ⟨.polynomial 4,[69, 58, 66, 65, 19],⟨areaIndex (0,2,5),true,(23899/200000)⟩⟩,
   .regular ⟨.polynomial 5,[62, 57, 61, 59, 15],⟨areaIndex (0,5,8),true,(106213/1000000)⟩⟩, .regular ⟨.polynomial 6,[71, 44, 1, 57, 20],⟨areaIndex (1,2,5),true,(22567/200000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 44, 54, 45, 15],⟨areaIndex (3,5,7),true,(181841/1000000)⟩⟩, .regular ⟨.polynomial 8,[64, 52, 63, 53, 24],⟨areaIndex (4,8,9),true,(2637/20000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 27, 63, 28, 6],⟨areaIndex (5,8,9),true,(21659/200000)⟩⟩, .regular ⟨.polynomial 10,[45, 35, 41, 39, 12],⟨areaIndex (4,5,9),true,(94479/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(94479/1000000)⟩, ⟨areaIndex (5,8,9),true,(21659/200000)⟩, ⟨areaIndex (4,8,9),true,(2637/20000)⟩,
   ⟨areaIndex (3,5,7),true,(181841/1000000)⟩, ⟨areaIndex (1,2,5),true,(22567/200000)⟩, ⟨areaIndex (0,5,8),true,(106213/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(23899/200000)⟩, ⟨areaIndex (0,1,9),true,(28273/200000)⟩, ⟨areaIndex (0,5,7),false,(687189/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(479951/1000000)⟩, ⟨areaIndex (0,8,9),false,(665951/1000000)⟩, ⟨areaIndex (0,4,7),false,(665951/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[67, 51, 63, 56, 9],⟨areaIndex (0,1,8),true,(108123/1000000)⟩⟩, .regular ⟨.polynomial 12,[73, 30, 65, 43, 21],⟨areaIndex (2,7,9),true,(1891/20000)⟩⟩,
   .regular ⟨.polynomial 13,[71, 2, 67, 39, 23],⟨areaIndex (3,5,9),true,(53349/500000)⟩⟩, .regular ⟨.polynomial 14,[69, 31, 67, 5, 13],⟨areaIndex (4,7,9),true,(115329/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[69, 32, 68, 5, 14],⟨areaIndex (5,7,9),true,(2801/25000)⟩⟩, .regular ⟨.polynomial 16,[35, 71, 33, 73, 0, 72, 16],⟨areaIndex (5,8,9),true,(2511/20000)⟩⟩,
   .regular ⟨.polynomial 17,[68, 70, 54, 13, 64, 78, 28],⟨areaIndex (1,2,7),true,(49169/500000)⟩⟩, .regular ⟨.polynomial 18,[67, 70, 45, 14, 63, 76, 28],⟨areaIndex (1,3,8),true,(2277/20000)⟩⟩,
   .regular ⟨.polynomial 19,[36, 83, 71, 66, 72, 0, 25],⟨areaIndex (0,7,8),true,(10229/100000)⟩⟩, .regular ⟨.polynomial 20,[83, 44, 75, 67, 16, 48, 24],⟨areaIndex (0,3,7),true,(28997/250000)⟩⟩,
   .regular ⟨.polynomial 21,[72, 43, 59, 66, 14, 48, 28],⟨areaIndex (2,4,8),true,(12749/125000)⟩⟩, .regular ⟨.polynomial 22,[78, 6, 74, 45, 77, 41, 19],⟨areaIndex (4,8,9),true,(73421/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(73421/500000)⟩, ⟨areaIndex (2,4,8),true,(12749/125000)⟩, ⟨areaIndex (0,3,7),true,(28997/250000)⟩,
   ⟨areaIndex (0,7,8),true,(10229/100000)⟩, ⟨areaIndex (1,3,8),true,(2277/20000)⟩, ⟨areaIndex (1,2,7),true,(49169/500000)⟩,
   ⟨areaIndex (5,8,9),true,(2511/20000)⟩, ⟨areaIndex (5,7,9),true,(2801/25000)⟩, ⟨areaIndex (4,7,9),true,(115329/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(53349/500000)⟩, ⟨areaIndex (2,7,9),true,(1891/20000)⟩, ⟨areaIndex (0,1,8),true,(108123/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[11, 79, 68],⟨areaIndex (0,1,4),true,(294123/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 77, 48],⟨areaIndex (0,3,9),true,(75497/250000)⟩⟩,
   .regular ⟨.polynomial 25,[34, 78, 9],⟨areaIndex (0,5,7),false,(668149/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 79, 43],⟨areaIndex (0,8,9),true,(28829/100000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 74, 64],⟨areaIndex (1,2,3),true,(142169/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 60, 50],⟨areaIndex (2,4,5),true,(35999/125000)⟩⟩,
   .regular ⟨.polynomial 29,[61, 30, 12],⟨areaIndex (2,8,9),false,(165459/250000)⟩⟩, .regular ⟨.polynomial 30,[60, 17, 47],⟨areaIndex (2,8,9),true,(5611/20000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(142169/500000)⟩⟩, .regular ⟨.polynomial 32,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[72],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[50, 79, 90, 22, 30, 44],⟨areaIndex (0,8,9),false,(601901/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(601901/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(142169/500000)⟩, ⟨areaIndex (2,8,9),true,(5611/20000)⟩, ⟨areaIndex (2,8,9),false,(165459/250000)⟩,
   ⟨areaIndex (2,4,5),true,(35999/125000)⟩, ⟨areaIndex (1,2,3),true,(142169/500000)⟩, ⟨areaIndex (0,8,9),true,(28829/100000)⟩,
   ⟨areaIndex (0,5,7),false,(668149/1000000)⟩, ⟨areaIndex (0,3,9),true,(75497/250000)⟩, ⟨areaIndex (0,1,4),true,(294123/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[46, 59, 88, 14, 100, 7, 85],⟨areaIndex (1,2,7),true,(123639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[46, 13, 9, 92, 12, 32],⟨areaIndex (0,1,8),true,(114959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[47, 14, 10, 93, 94, 91],⟨areaIndex (0,5,8),true,(107227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 57, 18, 0, 93, 27, 23],⟨areaIndex (4,8,9),true,(22659/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[48, 22, 12, 1, 99, 68, 65],⟨areaIndex (3,4,8),true,(119743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[5, 57, 93, 20, 100, 0, 66],⟨areaIndex (3,4,7),true,(125871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 58, 94, 21, 96, 2],⟨areaIndex (4,7,9),true,(67619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[7, 59, 95, 22, 96, 25],⟨areaIndex (5,7,9),true,(126629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[51, 80, 90, 7, 11, 10],⟨areaIndex (2,5,7),false,(76703/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[52, 81, 91, 8, 90, 15, 73],⟨areaIndex (4,5,7),true,(146267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[51, 69, 86, 92, 8, 104, 18],⟨areaIndex (0,7,8),true,(26387/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[52, 70, 87, 93, 91, 6, 7],⟨areaIndex (4,7,8),true,(28403/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(28403/250000)⟩, ⟨areaIndex (0,7,8),true,(26387/200000)⟩, ⟨areaIndex (4,5,7),true,(146267/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(76703/125000)⟩, ⟨areaIndex (5,7,9),true,(126629/1000000)⟩, ⟨areaIndex (4,7,9),true,(67619/500000)⟩,
   ⟨areaIndex (3,4,7),true,(125871/1000000)⟩, ⟨areaIndex (3,4,8),true,(119743/1000000)⟩, ⟨areaIndex (4,8,9),true,(22659/125000)⟩,
   ⟨areaIndex (0,5,8),true,(107227/1000000)⟩, ⟨areaIndex (0,1,8),true,(114959/1000000)⟩, ⟨areaIndex (1,2,7),true,(123639/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[52, 69, 90, 92, 11, 81, 80],⟨areaIndex (2,7,8),true,(58601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[53, 70, 91, 93, 95, 7, 40],⟨areaIndex (3,7,8),true,(106597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[16, 41, 82, 86, 85, 80],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 72, 82, 28, 115, 26, 112],⟨areaIndex (0,1,8),true,(59471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 70, 3, 83, 90, 80, 10],⟨areaIndex (3,4,8),true,(126171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 71, 4, 84, 90, 44],⟨areaIndex (3,5,8),true,(132741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[54, 36, 22, 85, 21, 95],⟨areaIndex (1,5,8),true,(113859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[24, 71, 4, 6, 92, 1, 40],⟨areaIndex (3,5,7),true,(3863/20000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 72],⟨areaIndex (0,4,9),true,(356731/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 75],⟨areaIndex (2,3,5),true,(706447/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 113, 102],⟨areaIndex (0,1,4),true,(152471/500000)⟩⟩, .regular ⟨.polynomial 37,[117, 114, 6],⟨areaIndex (0,3,4),true,(312171/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(312171/1000000)⟩, ⟨areaIndex (0,1,4),true,(152471/500000)⟩, ⟨areaIndex (2,3,5),true,(706447/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(356731/500000)⟩, ⟨areaIndex (3,5,7),true,(3863/20000)⟩, ⟨areaIndex (1,5,8),true,(113859/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(132741/1000000)⟩, ⟨areaIndex (3,4,8),true,(126171/1000000)⟩, ⟨areaIndex (0,1,8),true,(59471/500000)⟩,
   ⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (3,7,8),true,(106597/1000000)⟩, ⟨areaIndex (2,7,8),true,(58601/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[69, 112, 17],⟨areaIndex (0,4,7),false,(623713/1000000)⟩⟩, .regular ⟨.polynomial 1,[70, 116, 21],⟨areaIndex (0,8,9),false,(577679/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 114, 18],⟨areaIndex (0,5,7),false,(16339/25000)⟩⟩, .regular ⟨.polynomial 38,[16, 115, 79],⟨areaIndex (0,8,9),true,(63587/200000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 110, 100],⟨areaIndex (1,2,3),true,(309639/1000000)⟩⟩, .regular ⟨.polynomial 40,[109, 10, 86],⟨areaIndex (1,4,5),true,(299859/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[102, 99, 24],⟨areaIndex (2,3,4),true,(311871/1000000)⟩⟩, .regular ⟨.polynomial 42,[98, 18, 85],⟨areaIndex (2,5,7),true,(151601/500000)⟩⟩,
   .regular ⟨.polynomial 3,[132, 11, 9, 128, 80],⟨areaIndex (0,1,9),true,(74757/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 5, 0, 124, 78],⟨areaIndex (0,1,8),true,(3253/25000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 2, 37, 106, 36],⟨areaIndex (1,2,7),true,(16583/125000)⟩⟩, .regular ⟨.polynomial 45,[107, 101, 106, 3, 37],⟨areaIndex (2,7,9),true,(12781/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(12781/125000)⟩, ⟨areaIndex (1,2,7),true,(16583/125000)⟩, ⟨areaIndex (0,1,8),true,(3253/25000)⟩,
   ⟨areaIndex (0,1,9),true,(74757/500000)⟩, ⟨areaIndex (2,5,7),true,(151601/500000)⟩, ⟨areaIndex (2,3,4),true,(311871/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(299859/1000000)⟩, ⟨areaIndex (1,2,3),true,(309639/1000000)⟩, ⟨areaIndex (0,8,9),true,(63587/200000)⟩,
   ⟨areaIndex (0,5,7),false,(16339/25000)⟩, ⟨areaIndex (0,8,9),false,(577679/1000000)⟩, ⟨areaIndex (0,4,7),false,(623713/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[133, 102, 125, 39, 74],⟨areaIndex (0,2,5),true,(269429/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 55, 126, 104, 73],⟨areaIndex (0,5,8),true,(111733/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 59, 104, 102, 40],⟨areaIndex (4,5,9),true,(52519/500000)⟩⟩, .regular ⟨.polynomial 13,[49, 0, 128, 100, 84],⟨areaIndex (3,5,9),true,(11299/100000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 92, 128, 36, 14],⟨areaIndex (4,7,9),true,(72021/500000)⟩⟩, .regular ⟨.polynomial 15,[130, 93, 129, 59, 15],⟨areaIndex (5,7,9),true,(65969/500000)⟩⟩,
   .regular ⟨.polynomial 16,[96, 21, 94, 134, 0, 133, 17],⟨areaIndex (5,8,9),true,(69961/500000)⟩⟩, .regular ⟨.polynomial 20,[20, 102, 22, 125, 10, 37, 82],⟨areaIndex (0,3,7),true,(127063/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 101, 22, 124, 47, 27, 86],⟨areaIndex (2,4,8),true,(5267/40000)⟩⟩, .regular ⟨.polynomial 22,[136, 3, 17, 35, 24, 99, 18],⟨areaIndex (4,8,9),true,(47863/250000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 137, 126],⟨areaIndex (0,1,4),true,(7903/25000)⟩⟩, .regular ⟨.polynomial 24,[3, 135, 106],⟨areaIndex (0,3,9),true,(313063/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(313063/1000000)⟩, ⟨areaIndex (0,1,4),true,(7903/25000)⟩, ⟨areaIndex (4,8,9),true,(47863/250000)⟩,
   ⟨areaIndex (2,4,8),true,(5267/40000)⟩, ⟨areaIndex (0,3,7),true,(127063/1000000)⟩, ⟨areaIndex (5,8,9),true,(69961/500000)⟩,
   ⟨areaIndex (5,7,9),true,(65969/500000)⟩, ⟨areaIndex (4,7,9),true,(72021/500000)⟩, ⟨areaIndex (3,5,9),true,(11299/100000)⟩,
   ⟨areaIndex (4,5,9),true,(52519/500000)⟩, ⟨areaIndex (0,5,8),true,(111733/1000000)⟩, ⟨areaIndex (0,2,5),true,(269429/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[139, 93, 2],⟨areaIndex (0,8,9),false,(567499/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 38, 103],⟨areaIndex (0,5,7),true,(84167/250000)⟩⟩,
   .regular ⟨.polynomial 25,[94, 138, 8],⟨areaIndex (0,5,7),false,(648251/1000000)⟩⟩, .regular ⟨.polynomial 27,[16, 133, 123],⟨areaIndex (1,2,3),true,(39833/125000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 119, 109],⟨areaIndex (2,4,5),true,(12707/40000)⟩⟩, .regular ⟨.polynomial 29,[120, 89, 10],⟨areaIndex (2,8,9),false,(80933/125000)⟩⟩,
   .regular ⟨.polynomial 30,[41, 18, 106],⟨areaIndex (2,8,9),true,(6249/20000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(39833/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[101, 10, 28, 147, 9, 23],⟨areaIndex (0,1,8),true,(33573/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[6, 111, 46, 19, 20, 48],⟨areaIndex (2,5,8),false,(90513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[7, 112, 47, 20, 34, 122, 52],⟨areaIndex (3,4,8),true,(32527/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 113, 48, 21, 38, 20, 18],⟨areaIndex (4,8,9),true,(199047/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(199047/1000000)⟩, ⟨areaIndex (3,4,8),true,(32527/250000)⟩, ⟨areaIndex (2,5,8),false,(90513/250000)⟩,
   ⟨areaIndex (0,1,8),true,(33573/250000)⟩, ⟨areaIndex (1,2,5),true,(39833/125000)⟩, ⟨areaIndex (2,8,9),true,(6249/20000)⟩,
   ⟨areaIndex (2,8,9),false,(80933/125000)⟩, ⟨areaIndex (2,4,5),true,(12707/40000)⟩, ⟨areaIndex (1,2,3),true,(39833/125000)⟩,
   ⟨areaIndex (0,5,7),false,(648251/1000000)⟩, ⟨areaIndex (0,5,7),true,(84167/250000)⟩, ⟨areaIndex (0,8,9),false,(567499/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[104, 18, 148, 10, 27, 137],⟨areaIndex (1,7,9),true,(48253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[105, 19, 149, 11, 157, 127],⟨areaIndex (2,7,9),true,(103189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[13, 114, 150, 51, 25, 4, 98],⟨areaIndex (2,5,7),false,(121403/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[14, 115, 151, 52, 39, 4, 124],⟨areaIndex (3,4,7),true,(67499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[15, 116, 152, 53, 43, 4],⟨areaIndex (4,7,9),true,(149539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[16, 117, 153, 54, 154, 22],⟨areaIndex (5,7,9),true,(6833/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[109, 138, 148, 31, 36, 13, 130],⟨areaIndex (4,5,7),true,(76667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[108, 126, 6, 149, 10, 161, 39],⟨areaIndex (0,7,8),true,(140713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[109, 127, 7, 150, 148, 9, 8],⟨areaIndex (4,7,8),true,(59453/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[109, 126, 50, 149, 34, 138, 37],⟨areaIndex (2,7,8),true,(60457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[110, 127, 51, 150, 152, 6, 50],⟨areaIndex (3,7,8),true,(27483/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[73, 51, 39, 143, 19, 15],⟨areaIndex (1,2,7),true,(139201/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(139201/1000000)⟩, ⟨areaIndex (3,7,8),true,(27483/250000)⟩, ⟨areaIndex (2,7,8),true,(60457/500000)⟩,
   ⟨areaIndex (4,7,8),true,(59453/500000)⟩, ⟨areaIndex (0,7,8),true,(140713/1000000)⟩, ⟨areaIndex (4,5,7),true,(76667/500000)⟩,
   ⟨areaIndex (5,7,9),true,(6833/50000)⟩, ⟨areaIndex (4,7,9),true,(149539/1000000)⟩, ⟨areaIndex (3,4,7),true,(67499/500000)⟩,
   ⟨areaIndex (2,5,7),false,(121403/200000)⟩, ⟨areaIndex (2,7,9),true,(103189/1000000)⟩, ⟨areaIndex (1,7,9),true,(48253/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 126, 2, 139, 41, 136, 8],⟨areaIndex (3,4,8),true,(132967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 127, 3, 140, 51, 53],⟨areaIndex (3,5,8),true,(68913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[110, 31, 19, 141, 18, 151],⟨areaIndex (1,5,8),true,(123957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[21, 127, 13, 5, 53, 1, 35],⟨areaIndex (3,5,7),true,(20219/100000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 128],⟨areaIndex (0,4,9),true,(179689/250000)⟩⟩, .regular ⟨.polynomial 35,[6, 131],⟨areaIndex (2,3,5),true,(354891/500000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 169, 158],⟨areaIndex (0,1,4),true,(80073/250000)⟩⟩, .regular ⟨.polynomial 37,[173, 170, 6],⟨areaIndex (0,3,4),true,(318967/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[125, 168, 15],⟨areaIndex (0,4,7),false,(152353/250000)⟩⟩, .regular ⟨.polynomial 1,[126, 172, 21],⟨areaIndex (0,8,9),false,(17497/31250)⟩⟩,
   .regular ⟨.polynomial 2,[126, 170, 16],⟨areaIndex (0,5,7),false,(643529/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 171, 135],⟨areaIndex (0,8,9),true,(326713/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(326713/1000000)⟩, ⟨areaIndex (0,5,7),false,(643529/1000000)⟩, ⟨areaIndex (0,8,9),false,(17497/31250)⟩,
   ⟨areaIndex (0,4,7),false,(152353/250000)⟩, ⟨areaIndex (0,3,4),true,(318967/1000000)⟩, ⟨areaIndex (0,1,4),true,(80073/250000)⟩,
   ⟨areaIndex (2,3,5),true,(354891/500000)⟩, ⟨areaIndex (0,4,9),true,(179689/250000)⟩, ⟨areaIndex (3,5,7),true,(20219/100000)⟩,
   ⟨areaIndex (1,5,8),true,(123957/1000000)⟩, ⟨areaIndex (3,5,8),true,(68913/500000)⟩, ⟨areaIndex (3,4,8),true,(132967/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[12, 166, 156],⟨areaIndex (1,2,3),true,(325201/1000000)⟩⟩, .regular ⟨.polynomial 41,[157, 154, 21],⟨areaIndex (2,3,4),true,(160499/500000)⟩⟩,
   .regular ⟨.polynomial 42,[153, 16, 140],⟨areaIndex (2,5,7),true,(153457/500000)⟩⟩, .regular ⟨.polynomial 3,[187, 10, 8, 183, 135],⟨areaIndex (0,1,9),true,(30729/200000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 4, 0, 179, 133],⟨areaIndex (0,1,8),true,(349/2500)⟩⟩, .regular ⟨.polynomial 44,[4, 2, 33, 161, 91],⟨areaIndex (1,2,7),true,(142717/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[187, 156, 179, 34, 128],⟨areaIndex (0,2,5),true,(293939/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 48, 180, 158, 127],⟨areaIndex (0,5,8),true,(120027/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 52, 158, 156, 94],⟨areaIndex (4,5,9),true,(55367/500000)⟩⟩, .regular ⟨.polynomial 12,[189, 27, 181, 159, 137],⟨areaIndex (2,7,9),true,(104237/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 1, 183, 155, 139],⟨areaIndex (3,5,9),true,(3639/31250)⟩⟩, .regular ⟨.polynomial 14,[18, 147, 183, 35, 13],⟨areaIndex (4,7,9),true,(76223/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(76223/500000)⟩, ⟨areaIndex (3,5,9),true,(3639/31250)⟩, ⟨areaIndex (2,7,9),true,(104237/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(55367/500000)⟩, ⟨areaIndex (0,5,8),true,(120027/1000000)⟩, ⟨areaIndex (0,2,5),true,(293939/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(142717/1000000)⟩, ⟨areaIndex (0,1,8),true,(349/2500)⟩, ⟨areaIndex (0,1,9),true,(30729/200000)⟩,
   ⟨areaIndex (2,5,7),true,(153457/500000)⟩, ⟨areaIndex (2,3,4),true,(160499/500000)⟩, ⟨areaIndex (1,2,3),true,(325201/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[185, 148, 184, 53, 14],⟨areaIndex (5,7,9),true,(69257/500000)⟩⟩, .regular ⟨.polynomial 16,[151, 20, 149, 189, 0, 188, 16],⟨areaIndex (5,8,9),true,(145017/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 157, 21, 180, 10, 34, 137],⟨areaIndex (0,3,7),true,(131363/1000000)⟩⟩, .regular ⟨.polynomial 50,[43, 39, 165, 179, 184, 156, 137],⟨areaIndex (2,4,8),true,(70281/500000)⟩⟩,
   .regular ⟨.polynomial 22,[191, 3, 16, 33, 23, 154, 17],⟨areaIndex (4,8,9),true,(100867/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 192, 181],⟨areaIndex (0,1,4),true,(407/1250)⟩⟩,
   .regular ⟨.polynomial 24,[3, 190, 161],⟨areaIndex (0,3,9),true,(317363/1000000)⟩⟩, .regular ⟨.polynomial 48,[194, 148, 2],⟨areaIndex (0,8,9),false,(557217/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 36, 158],⟨areaIndex (0,5,7),true,(17687/50000)⟩⟩, .regular ⟨.polynomial 25,[149, 193, 8],⟨areaIndex (0,5,7),false,(25667/40000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 188, 178],⟨areaIndex (1,2,3),true,(328717/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 174, 164],⟨areaIndex (2,4,5),true,(163281/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(163281/500000)⟩, ⟨areaIndex (1,2,3),true,(328717/1000000)⟩, ⟨areaIndex (0,5,7),false,(25667/40000)⟩,
   ⟨areaIndex (0,5,7),true,(17687/50000)⟩, ⟨areaIndex (0,8,9),false,(557217/1000000)⟩, ⟨areaIndex (0,3,9),true,(317363/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(407/1250)⟩, ⟨areaIndex (4,8,9),true,(100867/500000)⟩, ⟨areaIndex (2,4,8),true,(70281/500000)⟩,
   ⟨areaIndex (0,3,7),true,(131363/1000000)⟩, ⟨areaIndex (5,8,9),true,(145017/1000000)⟩, ⟨areaIndex (5,7,9),true,(69257/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[175, 144, 10],⟨areaIndex (2,8,9),false,(642369/1000000)⟩⟩, .regular ⟨.polynomial 30,[39, 15, 161],⟨areaIndex (2,8,9),true,(318151/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(328717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[156, 10, 27, 202, 9, 23],⟨areaIndex (0,1,8),true,(28327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[6, 166, 44, 20, 21, 49],⟨areaIndex (2,5,8),false,(13733/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[7, 167, 45, 21, 33, 177, 49],⟨areaIndex (3,4,8),true,(26721/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 168, 46, 22, 37, 21, 18],⟨areaIndex (4,8,9),true,(103329/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[159, 18, 203, 10, 27, 192],⟨areaIndex (1,7,9),true,(98287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[160, 19, 204, 11, 212, 182],⟨areaIndex (2,7,9),true,(13081/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[13, 169, 205, 49, 26, 4, 153],⟨areaIndex (2,5,7),false,(297377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[14, 170, 206, 50, 38, 4, 179],⟨areaIndex (3,4,7),true,(137491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[15, 171, 207, 51, 42, 4],⟨areaIndex (4,7,9),true,(38613/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(38613/250000)⟩, ⟨areaIndex (3,4,7),true,(137491/1000000)⟩, ⟨areaIndex (2,5,7),false,(297377/500000)⟩,
   ⟨areaIndex (2,7,9),true,(13081/125000)⟩, ⟨areaIndex (1,7,9),true,(98287/1000000)⟩, ⟨areaIndex (4,8,9),true,(103329/500000)⟩,
   ⟨areaIndex (3,4,8),true,(26721/200000)⟩, ⟨areaIndex (2,5,8),false,(13733/40000)⟩, ⟨areaIndex (0,1,8),true,(28327/200000)⟩,
   ⟨areaIndex (1,2,5),true,(328717/1000000)⟩, ⟨areaIndex (2,8,9),true,(318151/1000000)⟩, ⟨areaIndex (2,8,9),false,(642369/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[16, 172, 208, 52, 209, 22],⟨areaIndex (5,7,9),true,(2188/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[162, 180, 5, 203, 9, 215, 37],⟨areaIndex (0,7,8),true,(71801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[163, 181, 6, 204, 202, 8, 7],⟨areaIndex (4,7,8),true,(6053/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[163, 180, 48, 203, 33, 192, 36],⟨areaIndex (2,7,8),true,(122451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[164, 181, 49, 204, 206, 5, 48],⟨areaIndex (3,7,8),true,(111823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[127, 49, 38, 197, 18, 14],⟨areaIndex (1,2,7),true,(144937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 180, 2, 193, 40, 190, 7],⟨areaIndex (3,4,8),true,(16951/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 181, 3, 194, 49, 51],⟨areaIndex (3,5,8),true,(71301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[164, 30, 18, 195, 17, 205],⟨areaIndex (1,5,8),true,(127457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[20, 181, 12, 5, 51, 1, 34],⟨areaIndex (3,5,7),true,(206609/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 182],⟨areaIndex (0,4,9),true,(72091/100000)⟩⟩, .regular ⟨.polynomial 35,[6, 185],⟨areaIndex (2,3,5),true,(711673/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(711673/1000000)⟩, ⟨areaIndex (0,4,9),true,(72091/100000)⟩, ⟨areaIndex (3,5,7),true,(206609/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(127457/1000000)⟩, ⟨areaIndex (3,5,8),true,(71301/500000)⟩, ⟨areaIndex (3,4,8),true,(16951/125000)⟩,
   ⟨areaIndex (1,2,7),true,(144937/1000000)⟩, ⟨areaIndex (3,7,8),true,(111823/1000000)⟩, ⟨areaIndex (2,7,8),true,(122451/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6053/50000)⟩, ⟨areaIndex (0,7,8),true,(71801/500000)⟩, ⟨areaIndex (5,7,9),true,(2188/15625)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[20, 223, 212],⟨areaIndex (0,1,4),true,(65527/200000)⟩⟩, .regular ⟨.polynomial 37,[227, 224, 6],⟨areaIndex (0,3,4),true,(40201/125000)⟩⟩,
   .regular ⟨.polynomial 0,[179, 222, 14],⟨areaIndex (0,4,7),false,(604499/1000000)⟩⟩, .regular ⟨.polynomial 1,[180, 226, 20],⟨areaIndex (0,8,9),false,(552293/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 224, 188],⟨areaIndex (0,8,9),true,(164801/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 219, 209],⟨areaIndex (1,2,3),true,(330937/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[210, 207, 19],⟨areaIndex (2,3,4),true,(323491/1000000)⟩⟩, .regular ⟨.polynomial 42,[206, 15, 193],⟨areaIndex (2,5,7),true,(308451/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[240, 9, 7, 236, 188],⟨areaIndex (0,1,9),true,(7779/50000)⟩⟩, .regular ⟨.polynomial 43,[8, 4, 0, 232, 186],⟨areaIndex (0,1,8),true,(71869/500000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 2, 31, 214, 144],⟨areaIndex (1,2,7),true,(146249/1000000)⟩⟩, .regular ⟨.polynomial 46,[240, 209, 232, 32, 181],⟨areaIndex (0,2,5),true,(301117/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(301117/1000000)⟩, ⟨areaIndex (1,2,7),true,(146249/1000000)⟩, ⟨areaIndex (0,1,8),true,(71869/500000)⟩,
   ⟨areaIndex (0,1,9),true,(7779/50000)⟩, ⟨areaIndex (2,5,7),true,(308451/1000000)⟩, ⟨areaIndex (2,3,4),true,(323491/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(330937/1000000)⟩, ⟨areaIndex (0,8,9),true,(164801/500000)⟩, ⟨areaIndex (0,8,9),false,(552293/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(604499/1000000)⟩, ⟨areaIndex (0,3,4),true,(40201/125000)⟩, ⟨areaIndex (0,1,4),true,(65527/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 47,[0, 46, 233, 211, 180],⟨areaIndex (0,5,8),true,(122911/1000000)⟩⟩, .regular ⟨.polynomial 10,[37, 50, 211, 209, 147],⟨areaIndex (4,5,9),true,(56543/500000)⟩⟩,
   .regular ⟨.polynomial 12,[242, 25, 234, 212, 190],⟨areaIndex (2,7,9),true,(20997/200000)⟩⟩, .regular ⟨.polynomial 13,[44, 1, 236, 208, 192],⟨areaIndex (3,5,9),true,(117883/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 200, 236, 33, 12],⟨areaIndex (4,7,9),true,(4881/31250)⟩⟩, .regular ⟨.polynomial 15,[238, 201, 237, 51, 13],⟨areaIndex (5,7,9),true,(141281/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[204, 19, 202, 242, 0, 241, 15],⟨areaIndex (5,8,9),true,(18369/125000)⟩⟩, .regular ⟨.polynomial 20,[18, 210, 20, 233, 10, 32, 190],⟨areaIndex (0,3,7),true,(66539/500000)⟩⟩,
   .regular ⟨.polynomial 50,[41, 37, 218, 232, 237, 209, 190],⟨areaIndex (2,4,8),true,(29039/200000)⟩⟩, .regular ⟨.polynomial 23,[11, 244, 233],⟨areaIndex (0,1,4),true,(164869/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 242, 213],⟨areaIndex (0,3,9),true,(159539/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 33, 209],⟨areaIndex (0,5,7),true,(359513/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(359513/1000000)⟩, ⟨areaIndex (0,3,9),true,(159539/500000)⟩, ⟨areaIndex (0,1,4),true,(164869/500000)⟩,
   ⟨areaIndex (2,4,8),true,(29039/200000)⟩, ⟨areaIndex (0,3,7),true,(66539/500000)⟩, ⟨areaIndex (5,8,9),true,(18369/125000)⟩,
   ⟨areaIndex (5,7,9),true,(141281/1000000)⟩, ⟨areaIndex (4,7,9),true,(4881/31250)⟩, ⟨areaIndex (3,5,9),true,(117883/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(20997/200000)⟩, ⟨areaIndex (4,5,9),true,(56543/500000)⟩, ⟨areaIndex (0,5,8),true,(122911/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[200, 244, 6],⟨areaIndex (0,5,7),false,(159727/250000)⟩⟩, .regular ⟨.polynomial 27,[14, 239, 229],⟨areaIndex (1,2,3),true,(332249/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 225, 215],⟨areaIndex (2,4,5),true,(66239/200000)⟩⟩, .regular ⟨.polynomial 29,[226, 195, 8],⟨areaIndex (2,8,9),false,(320217/500000)⟩⟩,
   .regular ⟨.polynomial 30,[36, 13, 212],⟨areaIndex (2,8,9),true,(80109/250000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(332249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[207, 47, 25, 253, 8, 21],⟨areaIndex (0,1,8),true,(18069/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[6, 217, 41, 18, 19, 45],⟨areaIndex (2,5,8),false,(330673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[7, 218, 42, 19, 33, 18, 15],⟨areaIndex (4,8,9),true,(209853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[209, 15, 253, 9, 24, 242],⟨areaIndex (1,7,9),true,(99087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[210, 16, 254, 10, 262, 232],⟨areaIndex (2,7,9),true,(52631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[31, 219, 255, 45, 23, 3, 203],⟨areaIndex (2,5,7),false,(147217/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(147217/250000)⟩, ⟨areaIndex (2,7,9),true,(52631/500000)⟩, ⟨areaIndex (1,7,9),true,(99087/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(209853/1000000)⟩, ⟨areaIndex (2,5,8),false,(330673/1000000)⟩, ⟨areaIndex (0,1,8),true,(18069/125000)⟩,
   ⟨areaIndex (1,2,5),true,(332249/1000000)⟩, ⟨areaIndex (2,8,9),true,(80109/250000)⟩, ⟨areaIndex (2,8,9),false,(320217/500000)⟩,
   ⟨areaIndex (2,4,5),true,(66239/200000)⟩, ⟨areaIndex (1,2,3),true,(332249/1000000)⟩, ⟨areaIndex (0,5,7),false,(159727/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[32, 220, 256, 46, 34, 41, 229],⟨areaIndex (3,4,7),true,(138669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[33, 221, 257, 47, 38, 4],⟨areaIndex (4,7,9),true,(15673/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[34, 222, 258, 48, 259, 19],⟨areaIndex (5,7,9),true,(70803/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[212, 230, 5, 253, 8, 265, 34],⟨areaIndex (0,7,8),true,(72321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[213, 231, 6, 254, 252, 45, 7],⟨areaIndex (4,7,8),true,(61039/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[213, 230, 44, 253, 30, 242, 33],⟨areaIndex (2,7,8),true,(61509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[214, 231, 45, 254, 256, 5, 44],⟨areaIndex (3,7,8),true,(28171/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[177, 45, 35, 247, 17, 13],⟨areaIndex (1,2,7),true,(73529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 230, 2, 243, 37, 240, 7],⟨areaIndex (3,4,8),true,(136613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 231, 3, 244, 45, 47],⟨areaIndex (3,5,8),true,(2266/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[214, 27, 17, 245, 16, 255],⟨areaIndex (1,5,8),true,(128769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[19, 231, 12, 5, 47, 1, 31],⟨areaIndex (3,5,7),true,(20857/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(20857/100000)⟩, ⟨areaIndex (1,5,8),true,(128769/1000000)⟩, ⟨areaIndex (3,5,8),true,(2266/15625)⟩,
   ⟨areaIndex (3,4,8),true,(136613/1000000)⟩, ⟨areaIndex (1,2,7),true,(73529/500000)⟩, ⟨areaIndex (3,7,8),true,(28171/250000)⟩,
   ⟨areaIndex (2,7,8),true,(61509/500000)⟩, ⟨areaIndex (4,7,8),true,(61039/500000)⟩, ⟨areaIndex (0,7,8),true,(72321/500000)⟩,
   ⟨areaIndex (5,7,9),true,(70803/500000)⟩, ⟨areaIndex (4,7,9),true,(15673/100000)⟩, ⟨areaIndex (3,4,7),true,(138669/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[7, 232],⟨areaIndex (0,4,9),true,(90241/125000)⟩⟩, .regular ⟨.polynomial 35,[6, 235],⟨areaIndex (2,3,5),true,(356267/500000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 273, 262],⟨areaIndex (0,1,4),true,(41319/125000)⟩⟩, .regular ⟨.polynomial 37,[277, 274, 6],⟨areaIndex (0,3,4),true,(322613/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[229, 272, 14],⟨areaIndex (0,4,7),false,(602221/1000000)⟩⟩, .regular ⟨.polynomial 1,[230, 276, 20],⟨areaIndex (0,8,9),false,(274549/500000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 274, 238],⟨areaIndex (0,8,9),true,(165321/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 269, 259],⟨areaIndex (1,2,3),true,(166529/500000)⟩⟩,
   .regular ⟨.polynomial 41,[260, 257, 19],⟨areaIndex (2,3,4),true,(324669/1000000)⟩⟩, .regular ⟨.polynomial 42,[256, 15, 243],⟨areaIndex (2,5,7),true,(154509/500000)⟩⟩,
   .regular ⟨.polynomial 3,[290, 9, 7, 286, 238],⟨areaIndex (0,1,9),true,(156367/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 4, 0, 282, 236],⟨areaIndex (0,1,8),true,(36339/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(36339/250000)⟩, ⟨areaIndex (0,1,9),true,(156367/1000000)⟩, ⟨areaIndex (2,5,7),true,(154509/500000)⟩,
   ⟨areaIndex (2,3,4),true,(324669/1000000)⟩, ⟨areaIndex (1,2,3),true,(166529/500000)⟩, ⟨areaIndex (0,8,9),true,(165321/500000)⟩,
   ⟨areaIndex (0,8,9),false,(274549/500000)⟩, ⟨areaIndex (0,4,7),false,(602221/1000000)⟩, ⟨areaIndex (0,3,4),true,(322613/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(41319/125000)⟩, ⟨areaIndex (2,3,5),true,(356267/500000)⟩, ⟨areaIndex (0,4,9),true,(90241/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[4, 2, 30, 264, 194],⟨areaIndex (1,2,7),true,(147541/1000000)⟩⟩, .regular ⟨.polynomial 46,[290, 259, 282, 31, 231],⟨areaIndex (0,2,5),true,(303639/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 43, 283, 261, 230],⟨areaIndex (0,5,8),true,(123993/1000000)⟩⟩, .regular ⟨.polynomial 10,[36, 47, 261, 259, 197],⟨areaIndex (4,5,9),true,(22841/200000)⟩⟩,
   .regular ⟨.polynomial 12,[292, 25, 284, 262, 240],⟨areaIndex (2,7,9),true,(52667/500000)⟩⟩, .regular ⟨.polynomial 13,[42, 1, 286, 258, 242],⟨areaIndex (3,5,9),true,(11853/100000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 250, 286, 33, 12],⟨areaIndex (4,7,9),true,(78907/500000)⟩⟩, .regular ⟨.polynomial 15,[288, 251, 287, 48, 13],⟨areaIndex (5,7,9),true,(14243/100000)⟩⟩,
   .regular ⟨.polynomial 16,[254, 19, 252, 292, 0, 291, 15],⟨areaIndex (5,8,9),true,(147843/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 260, 20, 283, 10, 32, 240],⟨areaIndex (0,3,7),true,(26763/200000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 37, 268, 282, 287, 259, 240],⟨areaIndex (2,4,8),true,(73519/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 294, 283],⟨areaIndex (0,1,4),true,(82839/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(82839/250000)⟩, ⟨areaIndex (2,4,8),true,(73519/500000)⟩, ⟨areaIndex (0,3,7),true,(26763/200000)⟩,
   ⟨areaIndex (5,8,9),true,(147843/1000000)⟩, ⟨areaIndex (5,7,9),true,(14243/100000)⟩, ⟨areaIndex (4,7,9),true,(78907/500000)⟩,
   ⟨areaIndex (3,5,9),true,(11853/100000)⟩, ⟨areaIndex (2,7,9),true,(52667/500000)⟩, ⟨areaIndex (4,5,9),true,(22841/200000)⟩,
   ⟨areaIndex (0,5,8),true,(123993/1000000)⟩, ⟨areaIndex (0,2,5),true,(303639/1000000)⟩, ⟨areaIndex (1,2,7),true,(147541/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[2, 292, 263],⟨areaIndex (0,3,9),true,(63963/200000)⟩⟩, .regular ⟨.polynomial 49,[10, 33, 259],⟨areaIndex (0,5,7),true,(72327/200000)⟩⟩,
   .regular ⟨.polynomial 25,[250, 294, 6],⟨areaIndex (0,5,7),false,(637759/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 289, 279],⟨areaIndex (1,2,3),true,(333541/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 275, 265],⟨areaIndex (2,4,5),true,(166519/500000)⟩⟩, .regular ⟨.polynomial 29,[276, 245, 8],⟨areaIndex (2,8,9),false,(639543/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[36, 13, 262],⟨areaIndex (2,8,9),true,(40169/125000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(333541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[257, 47, 25, 303, 8, 21],⟨areaIndex (0,1,8),true,(36417/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[6, 267, 41, 18, 19, 45],⟨areaIndex (2,5,8),false,(325167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[7, 268, 42, 19, 33, 18, 15],⟨areaIndex (4,8,9),true,(211303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[259, 15, 303, 9, 24, 292],⟨areaIndex (1,7,9),true,(99421/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(99421/1000000)⟩, ⟨areaIndex (4,8,9),true,(211303/1000000)⟩, ⟨areaIndex (2,5,8),false,(325167/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(36417/250000)⟩, ⟨areaIndex (1,2,5),true,(333541/1000000)⟩, ⟨areaIndex (2,8,9),true,(40169/125000)⟩,
   ⟨areaIndex (2,8,9),false,(639543/1000000)⟩, ⟨areaIndex (2,4,5),true,(166519/500000)⟩, ⟨areaIndex (1,2,3),true,(333541/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(637759/1000000)⟩, ⟨areaIndex (0,5,7),true,(72327/200000)⟩, ⟨areaIndex (0,3,9),true,(63963/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[260, 16, 304, 10, 312, 282],⟨areaIndex (2,7,9),true,(105517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[31, 269, 305, 45, 23, 3, 253],⟨areaIndex (2,5,7),false,(146453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[32, 270, 306, 46, 34, 41, 279],⟨areaIndex (3,4,7),true,(5571/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[33, 271, 307, 47, 38, 4],⟨areaIndex (4,7,9),true,(7903/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[34, 272, 308, 48, 309, 19],⟨areaIndex (5,7,9),true,(142581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[262, 280, 5, 303, 8, 315, 34],⟨areaIndex (0,7,8),true,(145029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[263, 281, 6, 304, 302, 45, 7],⟨areaIndex (4,7,8),true,(61279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[263, 280, 44, 303, 30, 292, 33],⟨areaIndex (2,7,8),true,(4929/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[264, 281, 45, 304, 306, 5, 44],⟨areaIndex (3,7,8),true,(113069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[227, 45, 35, 297, 17, 13],⟨areaIndex (1,2,7),true,(73919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 280, 2, 293, 37, 290, 7],⟨areaIndex (3,4,8),true,(34281/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 281, 3, 294, 45, 47],⟨areaIndex (3,5,8),true,(36557/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(36557/250000)⟩, ⟨areaIndex (3,4,8),true,(34281/250000)⟩, ⟨areaIndex (1,2,7),true,(73919/500000)⟩,
   ⟨areaIndex (3,7,8),true,(113069/1000000)⟩, ⟨areaIndex (2,7,8),true,(4929/40000)⟩, ⟨areaIndex (4,7,8),true,(61279/500000)⟩,
   ⟨areaIndex (0,7,8),true,(145029/1000000)⟩, ⟨areaIndex (5,7,9),true,(142581/1000000)⟩, ⟨areaIndex (4,7,9),true,(7903/50000)⟩,
   ⟨areaIndex (3,4,7),true,(5571/40000)⟩, ⟨areaIndex (2,5,7),false,(146453/250000)⟩, ⟨areaIndex (2,7,9),true,(105517/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[264, 27, 17, 295, 16, 305],⟨areaIndex (1,5,8),true,(64661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[19, 281, 12, 5, 47, 1, 31],⟨areaIndex (3,5,7),true,(209477/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 282],⟨areaIndex (0,4,9),true,(90301/125000)⟩⟩, .regular ⟨.polynomial 35,[6, 285],⟨areaIndex (2,3,5),true,(712919/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 323, 312],⟨areaIndex (0,1,4),true,(82917/250000)⟩⟩, .regular ⟨.polynomial 37,[327, 324, 6],⟨areaIndex (0,3,4),true,(80781/250000)⟩⟩,
   .regular ⟨.polynomial 0,[279, 322, 14],⟨areaIndex (0,4,7),false,(600891/1000000)⟩⟩, .regular ⟨.polynomial 1,[280, 326, 20],⟨areaIndex (0,8,9),false,(8557/15625)⟩⟩,
   .regular ⟨.polynomial 38,[14, 324, 288],⟨areaIndex (0,8,9),true,(331029/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 319, 309],⟨areaIndex (1,2,3),true,(166919/500000)⟩⟩,
   .regular ⟨.polynomial 41,[310, 307, 19],⟨areaIndex (2,3,4),true,(13011/40000)⟩⟩, .regular ⟨.polynomial 42,[306, 15, 293],⟨areaIndex (2,5,7),true,(12369/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(12369/40000)⟩, ⟨areaIndex (2,3,4),true,(13011/40000)⟩, ⟨areaIndex (1,2,3),true,(166919/500000)⟩,
   ⟨areaIndex (0,8,9),true,(331029/1000000)⟩, ⟨areaIndex (0,8,9),false,(8557/15625)⟩, ⟨areaIndex (0,4,7),false,(600891/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(80781/250000)⟩, ⟨areaIndex (0,1,4),true,(82917/250000)⟩, ⟨areaIndex (2,3,5),true,(712919/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(90301/125000)⟩, ⟨areaIndex (3,5,7),true,(209477/1000000)⟩, ⟨areaIndex (1,5,8),true,(64661/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 3,[340, 9, 7, 336, 288],⟨areaIndex (0,1,9),true,(78339/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 4, 0, 332, 286],⟨areaIndex (0,1,8),true,(72987/500000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 2, 30, 314, 244],⟨areaIndex (1,2,7),true,(29603/200000)⟩⟩, .regular ⟨.polynomial 46,[340, 309, 332, 31, 281],⟨areaIndex (0,2,5),true,(152281/500000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 43, 333, 311, 280],⟨areaIndex (0,5,8),true,(15557/125000)⟩⟩, .regular ⟨.polynomial 10,[36, 47, 311, 309, 247],⟨areaIndex (4,5,9),true,(57341/500000)⟩⟩,
   .regular ⟨.polynomial 12,[342, 25, 334, 312, 290],⟨areaIndex (2,7,9),true,(105551/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 1, 336, 308, 292],⟨areaIndex (3,5,9),true,(14851/125000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 300, 336, 33, 12],⟨areaIndex (4,7,9),true,(991/6250)⟩⟩, .regular ⟨.polynomial 15,[338, 301, 337, 48, 13],⟨areaIndex (5,7,9),true,(142959/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[304, 19, 302, 342, 0, 341, 15],⟨areaIndex (5,8,9),true,(74163/500000)⟩⟩, .regular ⟨.polynomial 20,[18, 310, 20, 333, 10, 32, 290],⟨areaIndex (0,3,7),true,(26827/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(26827/200000)⟩, ⟨areaIndex (5,8,9),true,(74163/500000)⟩, ⟨areaIndex (5,7,9),true,(142959/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(991/6250)⟩, ⟨areaIndex (3,5,9),true,(14851/125000)⟩, ⟨areaIndex (2,7,9),true,(105551/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(57341/500000)⟩, ⟨areaIndex (0,5,8),true,(15557/125000)⟩, ⟨areaIndex (0,2,5),true,(152281/500000)⟩,
   ⟨areaIndex (1,2,7),true,(29603/200000)⟩, ⟨areaIndex (0,1,8),true,(72987/500000)⟩, ⟨areaIndex (0,1,9),true,(78339/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[40, 37, 318, 332, 337, 309, 290],⟨areaIndex (2,4,8),true,(29563/200000)⟩⟩, .regular ⟨.polynomial 23,[11, 344, 333],⟨areaIndex (0,1,4),true,(165987/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 342, 313],⟨areaIndex (0,3,9),true,(64027/200000)⟩⟩, .regular ⟨.polynomial 49,[10, 33, 309],⟨areaIndex (0,5,7),true,(72497/200000)⟩⟩,
   .regular ⟨.polynomial 25,[300, 344, 6],⟨areaIndex (0,5,7),false,(63723/100000)⟩⟩, .regular ⟨.polynomial 27,[14, 339, 329],⟨areaIndex (1,2,3),true,(66803/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 325, 315],⟨areaIndex (2,4,5),true,(66763/200000)⟩⟩, .regular ⟨.polynomial 29,[326, 295, 8],⟨areaIndex (2,8,9),false,(31953/50000)⟩⟩,
   .regular ⟨.polynomial 30,[36, 13, 312],⟨areaIndex (2,8,9),true,(20111/62500)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(66803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[307, 47, 25, 353, 8, 21],⟨areaIndex (0,1,8),true,(146093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[6, 317, 41, 18, 19, 45],⟨areaIndex (2,5,8),false,(322541/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(322541/1000000)⟩, ⟨areaIndex (0,1,8),true,(146093/1000000)⟩, ⟨areaIndex (1,2,5),true,(66803/200000)⟩,
   ⟨areaIndex (2,8,9),true,(20111/62500)⟩, ⟨areaIndex (2,8,9),false,(31953/50000)⟩, ⟨areaIndex (2,4,5),true,(66763/200000)⟩,
   ⟨areaIndex (1,2,3),true,(66803/200000)⟩, ⟨areaIndex (0,5,7),false,(63723/100000)⟩, ⟨areaIndex (0,5,7),true,(72497/200000)⟩,
   ⟨areaIndex (0,3,9),true,(64027/200000)⟩, ⟨areaIndex (0,1,4),true,(165987/500000)⟩, ⟨areaIndex (2,4,8),true,(29563/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[7, 318, 42, 19, 33, 18, 15],⟨areaIndex (4,8,9),true,(42389/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[309, 15, 353, 9, 24, 342],⟨areaIndex (1,7,9),true,(49783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[310, 16, 354, 10, 362, 332],⟨areaIndex (2,7,9),true,(21127/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[31, 319, 355, 45, 23, 3, 303],⟨areaIndex (2,5,7),false,(58443/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[32, 320, 356, 46, 34, 41, 329],⟨areaIndex (3,4,7),true,(34893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[33, 321, 357, 47, 38, 4],⟨areaIndex (4,7,9),true,(158669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[34, 322, 358, 48, 359, 19],⟨areaIndex (5,7,9),true,(143041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[312, 330, 5, 353, 8, 365, 34],⟨areaIndex (0,7,8),true,(72587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[313, 331, 6, 354, 352, 45, 7],⟨areaIndex (4,7,8),true,(122783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[313, 330, 44, 353, 30, 342, 33],⟨areaIndex (2,7,8),true,(123301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[314, 331, 45, 354, 356, 5, 44],⟨areaIndex (3,7,8),true,(113247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[277, 45, 35, 347, 17, 13],⟨areaIndex (1,2,7),true,(37031/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(37031/250000)⟩, ⟨areaIndex (3,7,8),true,(113247/1000000)⟩, ⟨areaIndex (2,7,8),true,(123301/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(122783/1000000)⟩, ⟨areaIndex (0,7,8),true,(72587/500000)⟩, ⟨areaIndex (5,7,9),true,(143041/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(158669/1000000)⟩, ⟨areaIndex (3,4,7),true,(34893/250000)⟩, ⟨areaIndex (2,5,7),false,(58443/100000)⟩,
   ⟨areaIndex (2,7,9),true,(21127/200000)⟩, ⟨areaIndex (1,7,9),true,(49783/500000)⟩, ⟨areaIndex (4,8,9),true,(42389/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 330, 2, 343, 37, 340, 7],⟨areaIndex (3,4,8),true,(34343/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 331, 3, 344, 45, 47],⟨areaIndex (3,5,8),true,(7339/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[314, 27, 17, 345, 16, 355],⟨areaIndex (1,5,8),true,(25917/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[19, 331, 12, 5, 47, 1, 31],⟨areaIndex (3,5,7),true,(20989/100000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 332],⟨areaIndex (0,4,9),true,(722633/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 335],⟨areaIndex (2,3,5),true,(713097/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 373, 362],⟨areaIndex (0,1,4),true,(332093/1000000)⟩⟩, .regular ⟨.polynomial 37,[377, 374, 6],⟨areaIndex (0,3,4),true,(80843/250000)⟩⟩,
   .regular ⟨.polynomial 0,[329, 372, 14],⟨areaIndex (0,4,7),false,(300141/500000)⟩⟩, .regular ⟨.polynomial 1,[330, 376, 20],⟨areaIndex (0,8,9),false,(273503/500000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 374, 338],⟨areaIndex (0,8,9),true,(165587/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 369, 359],⟨areaIndex (1,2,3),true,(83531/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(83531/250000)⟩, ⟨areaIndex (0,8,9),true,(165587/500000)⟩, ⟨areaIndex (0,8,9),false,(273503/500000)⟩,
   ⟨areaIndex (0,4,7),false,(300141/500000)⟩, ⟨areaIndex (0,3,4),true,(80843/250000)⟩, ⟨areaIndex (0,1,4),true,(332093/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(713097/1000000)⟩, ⟨areaIndex (0,4,9),true,(722633/1000000)⟩, ⟨areaIndex (3,5,7),true,(20989/100000)⟩,
   ⟨areaIndex (1,5,8),true,(25917/200000)⟩, ⟨areaIndex (3,5,8),true,(7339/50000)⟩, ⟨areaIndex (3,4,8),true,(34343/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[360, 357, 19],⟨areaIndex (2,3,4),true,(81393/250000)⟩⟩, .regular ⟨.polynomial 42,[356, 15, 343],⟨areaIndex (2,5,7),true,(309301/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[390, 9, 7, 386, 338],⟨areaIndex (0,1,9),true,(156801/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 4, 0, 382, 336],⟨areaIndex (0,1,8),true,(146209/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 2, 30, 364, 294],⟨areaIndex (1,2,7),true,(148189/1000000)⟩⟩, .regular ⟨.polynomial 46,[390, 359, 382, 31, 331],⟨areaIndex (0,2,5),true,(3049/10000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 43, 383, 361, 330],⟨areaIndex (0,5,8),true,(3117/25000)⟩⟩, .regular ⟨.polynomial 10,[36, 47, 361, 359, 297],⟨areaIndex (4,5,9),true,(57443/500000)⟩⟩,
   .regular ⟨.polynomial 12,[392, 25, 384, 362, 340],⟨areaIndex (2,7,9),true,(105653/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 1, 386, 358, 342],⟨areaIndex (3,5,9),true,(7433/62500)⟩⟩,
   .regular ⟨.polynomial 14,[17, 350, 386, 33, 12],⟨areaIndex (4,7,9),true,(158893/1000000)⟩⟩, .regular ⟨.polynomial 15,[388, 351, 387, 48, 13],⟨areaIndex (5,7,9),true,(143209/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(143209/1000000)⟩, ⟨areaIndex (4,7,9),true,(158893/1000000)⟩, ⟨areaIndex (3,5,9),true,(7433/62500)⟩,
   ⟨areaIndex (2,7,9),true,(105653/1000000)⟩, ⟨areaIndex (4,5,9),true,(57443/500000)⟩, ⟨areaIndex (0,5,8),true,(3117/25000)⟩,
   ⟨areaIndex (0,2,5),true,(3049/10000)⟩, ⟨areaIndex (1,2,7),true,(148189/1000000)⟩, ⟨areaIndex (0,1,8),true,(146209/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(156801/1000000)⟩, ⟨areaIndex (2,5,7),true,(309301/1000000)⟩, ⟨areaIndex (2,3,4),true,(81393/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 16,[354, 19, 352, 392, 0, 391, 15],⟨areaIndex (5,8,9),true,(2971/20000)⟩⟩, .regular ⟨.polynomial 20,[18, 360, 20, 383, 10, 32, 340],⟨areaIndex (0,3,7),true,(67137/500000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 37, 368, 382, 387, 359, 340],⟨areaIndex (2,4,8),true,(148139/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 394, 383],⟨areaIndex (0,1,4),true,(332209/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 392, 363],⟨areaIndex (0,3,9),true,(160137/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 33, 359],⟨areaIndex (0,5,7),true,(181427/500000)⟩⟩,
   .regular ⟨.polynomial 25,[350, 394, 6],⟨areaIndex (0,5,7),false,(31849/50000)⟩⟩, .regular ⟨.polynomial 27,[14, 389, 379],⟨areaIndex (1,2,3),true,(334189/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 375, 365],⟨areaIndex (2,4,5),true,(334139/1000000)⟩⟩, .regular ⟨.polynomial 29,[376, 345, 8],⟨areaIndex (2,8,9),false,(159709/250000)⟩⟩,
   .regular ⟨.polynomial 30,[36, 13, 362],⟨areaIndex (2,8,9),true,(160977/500000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(334189/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(334189/1000000)⟩, ⟨areaIndex (2,8,9),true,(160977/500000)⟩, ⟨areaIndex (2,8,9),false,(159709/250000)⟩,
   ⟨areaIndex (2,4,5),true,(334139/1000000)⟩, ⟨areaIndex (1,2,3),true,(334189/1000000)⟩, ⟨areaIndex (0,5,7),false,(31849/50000)⟩,
   ⟨areaIndex (0,5,7),true,(181427/500000)⟩, ⟨areaIndex (0,3,9),true,(160137/500000)⟩, ⟨areaIndex (0,1,4),true,(332209/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(148139/1000000)⟩, ⟨areaIndex (0,3,7),true,(67137/500000)⟩, ⟨areaIndex (5,8,9),true,(2971/20000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[357, 47, 25, 403, 8, 21],⟨areaIndex (0,1,8),true,(73127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[6, 367, 41, 18, 19, 45],⟨areaIndex (2,5,8),false,(32139/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[7, 368, 42, 19, 33, 18, 15],⟨areaIndex (4,8,9),true,(212231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[359, 15, 403, 9, 24, 392],⟨areaIndex (1,7,9),true,(99631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[360, 16, 404, 10, 412, 382],⟨areaIndex (2,7,9),true,(10569/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[31, 369, 405, 45, 23, 3, 353],⟨areaIndex (2,5,7),false,(583829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[32, 370, 406, 46, 34, 41, 379],⟨areaIndex (3,4,7),true,(13971/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[33, 371, 407, 47, 38, 4],⟨areaIndex (4,7,9),true,(79471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[34, 372, 408, 48, 409, 19],⟨areaIndex (5,7,9),true,(143247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[362, 380, 5, 403, 8, 415, 34],⟨areaIndex (0,7,8),true,(145229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[363, 381, 6, 404, 402, 45, 7],⟨areaIndex (4,7,8),true,(122887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[363, 380, 44, 403, 30, 392, 33],⟨areaIndex (2,7,8),true,(123329/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(123329/1000000)⟩, ⟨areaIndex (4,7,8),true,(122887/1000000)⟩, ⟨areaIndex (0,7,8),true,(145229/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(143247/1000000)⟩, ⟨areaIndex (4,7,9),true,(79471/500000)⟩, ⟨areaIndex (3,4,7),true,(13971/100000)⟩,
   ⟨areaIndex (2,5,7),false,(583829/1000000)⟩, ⟨areaIndex (2,7,9),true,(10569/100000)⟩, ⟨areaIndex (1,7,9),true,(99631/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(212231/1000000)⟩, ⟨areaIndex (2,5,8),false,(32139/100000)⟩, ⟨areaIndex (0,1,8),true,(73127/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[364, 381, 45, 404, 406, 5, 44],⟨areaIndex (3,7,8),true,(113329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[327, 45, 35, 397, 17, 13],⟨areaIndex (1,2,7),true,(148229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 380, 2, 393, 37, 390, 7],⟨areaIndex (3,4,8),true,(137487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 381, 3, 394, 45, 47],⟨areaIndex (3,5,8),true,(5881/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[364, 27, 17, 395, 16, 405],⟨areaIndex (1,5,8),true,(129699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[19, 381, 12, 5, 47, 1, 31],⟨areaIndex (3,5,7),true,(210073/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 382],⟨areaIndex (0,4,9),true,(722737/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 385],⟨areaIndex (2,3,5),true,(713179/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 423, 412],⟨areaIndex (0,1,4),true,(166127/500000)⟩⟩, .regular ⟨.polynomial 37,[427, 424, 6],⟨areaIndex (0,3,4),true,(323487/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[379, 422, 14],⟨areaIndex (0,4,7),false,(600009/1000000)⟩⟩, .regular ⟨.polynomial 1,[380, 426, 20],⟨areaIndex (0,8,9),false,(3417/6250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(3417/6250)⟩, ⟨areaIndex (0,4,7),false,(600009/1000000)⟩, ⟨areaIndex (0,3,4),true,(323487/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(166127/500000)⟩, ⟨areaIndex (2,3,5),true,(713179/1000000)⟩, ⟨areaIndex (0,4,9),true,(722737/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(210073/1000000)⟩, ⟨areaIndex (1,5,8),true,(129699/1000000)⟩, ⟨areaIndex (3,5,8),true,(5881/40000)⟩,
   ⟨areaIndex (3,4,8),true,(137487/1000000)⟩, ⟨areaIndex (1,2,7),true,(148229/1000000)⟩, ⟨areaIndex (3,7,8),true,(113329/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 38,[14, 424, 388],⟨areaIndex (0,8,9),true,(331229/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 419, 409],⟨areaIndex (1,2,3),true,(334229/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[410, 407, 19],⟨areaIndex (2,3,4),true,(32571/100000)⟩⟩, .regular ⟨.polynomial 42,[406, 15, 393],⟨areaIndex (2,5,7),true,(309329/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[440, 9, 7, 436, 388],⟨areaIndex (0,1,9),true,(156849/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 4, 0, 432, 386],⟨areaIndex (0,1,8),true,(73149/500000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 2, 30, 414, 344],⟨areaIndex (1,2,7),true,(148253/1000000)⟩⟩, .regular ⟨.polynomial 46,[440, 409, 432, 31, 381],⟨areaIndex (0,2,5),true,(4766/15625)⟩⟩,
   .regular ⟨.polynomial 47,[0, 43, 433, 411, 380],⟨areaIndex (0,5,8),true,(62389/500000)⟩⟩, .regular ⟨.polynomial 10,[36, 47, 411, 409, 347],⟨areaIndex (4,5,9),true,(28743/250000)⟩⟩,
   .regular ⟨.polynomial 12,[442, 25, 434, 412, 390],⟨areaIndex (2,7,9),true,(105699/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 1, 436, 408, 392],⟨areaIndex (3,5,9),true,(118979/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(118979/1000000)⟩, ⟨areaIndex (2,7,9),true,(105699/1000000)⟩, ⟨areaIndex (4,5,9),true,(28743/250000)⟩,
   ⟨areaIndex (0,5,8),true,(62389/500000)⟩, ⟨areaIndex (0,2,5),true,(4766/15625)⟩, ⟨areaIndex (1,2,7),true,(148253/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(73149/500000)⟩, ⟨areaIndex (0,1,9),true,(156849/1000000)⟩, ⟨areaIndex (2,5,7),true,(309329/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(32571/100000)⟩, ⟨areaIndex (1,2,3),true,(334229/1000000)⟩, ⟨areaIndex (0,8,9),true,(331229/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 14,[17, 400, 436, 33, 12],⟨areaIndex (4,7,9),true,(159043/1000000)⟩⟩, .regular ⟨.polynomial 15,[438, 401, 437, 48, 13],⟨areaIndex (5,7,9),true,(71661/500000)⟩⟩,
   .regular ⟨.polynomial 16,[404, 19, 402, 442, 0, 441, 15],⟨areaIndex (5,8,9),true,(148651/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 410, 20, 433, 10, 32, 390],⟨areaIndex (0,3,7),true,(67167/500000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 37, 418, 432, 437, 409, 390],⟨areaIndex (2,4,8),true,(5931/40000)⟩⟩, .regular ⟨.polynomial 23,[11, 444, 433],⟨areaIndex (0,1,4),true,(166149/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 442, 413],⟨areaIndex (0,3,9),true,(160167/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 33, 409],⟨areaIndex (0,5,7),true,(363007/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[400, 444, 6],⟨areaIndex (0,5,7),false,(636867/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 439, 429],⟨areaIndex (1,2,3),true,(334253/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 425, 415],⟨areaIndex (2,4,5),true,(13371/40000)⟩⟩, .regular ⟨.polynomial 29,[426, 395, 8],⟨areaIndex (2,8,9),false,(127747/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(127747/200000)⟩, ⟨areaIndex (2,4,5),true,(13371/40000)⟩, ⟨areaIndex (1,2,3),true,(334253/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(636867/1000000)⟩, ⟨areaIndex (0,5,7),true,(363007/1000000)⟩, ⟨areaIndex (0,3,9),true,(160167/500000)⟩,
   ⟨areaIndex (0,1,4),true,(166149/500000)⟩, ⟨areaIndex (2,4,8),true,(5931/40000)⟩, ⟨areaIndex (0,3,7),true,(67167/500000)⟩,
   ⟨areaIndex (5,8,9),true,(148651/1000000)⟩, ⟨areaIndex (5,7,9),true,(71661/500000)⟩, ⟨areaIndex (4,7,9),true,(159043/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[36, 13, 412],⟨areaIndex (2,8,9),true,(80507/250000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(334253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[407, 47, 25, 453, 8, 21],⟨areaIndex (0,1,8),true,(29263/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[6, 417, 41, 18, 19, 45],⟨areaIndex (2,5,8),false,(160449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[7, 418, 42, 19, 33, 18, 15],⟨areaIndex (4,8,9),true,(53089/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[409, 15, 453, 9, 24, 442],⟨areaIndex (1,7,9),true,(99659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[410, 16, 454, 10, 462, 432],⟨areaIndex (2,7,9),true,(21143/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[31, 419, 455, 45, 23, 3, 403],⟨areaIndex (2,5,7),false,(583569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[32, 420, 456, 46, 34, 41, 429],⟨areaIndex (3,4,7),true,(69887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[33, 421, 457, 47, 38, 4],⟨areaIndex (4,7,9),true,(19883/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[34, 422, 458, 48, 459, 19],⟨areaIndex (5,7,9),true,(143339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[412, 430, 5, 453, 8, 465, 34],⟨areaIndex (0,7,8),true,(581/4000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(581/4000)⟩, ⟨areaIndex (5,7,9),true,(143339/1000000)⟩, ⟨areaIndex (4,7,9),true,(19883/125000)⟩,
   ⟨areaIndex (3,4,7),true,(69887/500000)⟩, ⟨areaIndex (2,5,7),false,(583569/1000000)⟩, ⟨areaIndex (2,7,9),true,(21143/200000)⟩,
   ⟨areaIndex (1,7,9),true,(99659/1000000)⟩, ⟨areaIndex (4,8,9),true,(53089/250000)⟩, ⟨areaIndex (2,5,8),false,(160449/500000)⟩,
   ⟨areaIndex (0,1,8),true,(29263/200000)⟩, ⟨areaIndex (1,2,5),true,(334253/1000000)⟩, ⟨areaIndex (2,8,9),true,(80507/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[413, 431, 6, 454, 452, 45, 7],⟨areaIndex (4,7,8),true,(61467/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[413, 430, 44, 453, 30, 442, 33],⟨areaIndex (2,7,8),true,(6167/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[414, 431, 45, 454, 456, 5, 44],⟨areaIndex (3,7,8),true,(56683/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[377, 45, 35, 447, 17, 13],⟨areaIndex (1,2,7),true,(37067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 430, 2, 443, 37, 440, 7],⟨areaIndex (3,4,8),true,(137539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 431, 3, 444, 45, 47],⟨areaIndex (3,5,8),true,(147133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[414, 27, 17, 445, 16, 455],⟨areaIndex (1,5,8),true,(32437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[19, 431, 12, 5, 47, 1, 31],⟨areaIndex (3,5,7),true,(105077/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 432],⟨areaIndex (0,4,9),true,(22587/31250)⟩⟩, .regular ⟨.polynomial 35,[6, 435],⟨areaIndex (2,3,5),true,(11144/15625)⟩⟩,
   .regular ⟨.polynomial 36,[19, 473, 462],⟨areaIndex (0,1,4),true,(66463/200000)⟩⟩, .regular ⟨.polynomial 37,[477, 474, 6],⟨areaIndex (0,3,4),true,(323539/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(323539/1000000)⟩, ⟨areaIndex (0,1,4),true,(66463/200000)⟩, ⟨areaIndex (2,3,5),true,(11144/15625)⟩,
   ⟨areaIndex (0,4,9),true,(22587/31250)⟩, ⟨areaIndex (3,5,7),true,(105077/500000)⟩, ⟨areaIndex (1,5,8),true,(32437/250000)⟩,
   ⟨areaIndex (3,5,8),true,(147133/1000000)⟩, ⟨areaIndex (3,4,8),true,(137539/1000000)⟩, ⟨areaIndex (1,2,7),true,(37067/250000)⟩,
   ⟨areaIndex (3,7,8),true,(56683/500000)⟩, ⟨areaIndex (2,7,8),true,(6167/50000)⟩, ⟨areaIndex (4,7,8),true,(61467/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 0,[429, 472, 14],⟨areaIndex (0,4,7),false,(599887/1000000)⟩⟩, .regular ⟨.polynomial 1,[430, 476, 20],⟨areaIndex (0,8,9),false,(109319/200000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 474, 438],⟨areaIndex (0,8,9),true,(53/160)⟩⟩, .regular ⟨.polynomial 39,[11, 469, 459],⟨areaIndex (1,2,3),true,(83567/250000)⟩⟩,
   .regular ⟨.polynomial 41,[460, 457, 19],⟨areaIndex (2,3,4),true,(162887/500000)⟩⟩, .regular ⟨.polynomial 42,[456, 15, 443],⟨areaIndex (2,5,7),true,(15467/50000)⟩⟩,
   .regular ⟨.polynomial 3,[490, 9, 7, 486, 438],⟨areaIndex (0,1,9),true,(156869/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 4, 0, 482, 436],⟨areaIndex (0,1,8),true,(36583/250000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 2, 30, 464, 394],⟨areaIndex (1,2,7),true,(148277/1000000)⟩⟩, .regular ⟨.polynomial 46,[490, 459, 482, 31, 431],⟨areaIndex (0,2,5),true,(30507/100000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 43, 483, 461, 430],⟨areaIndex (0,5,8),true,(124821/1000000)⟩⟩, .regular ⟨.polynomial 10,[36, 47, 461, 459, 397],⟨areaIndex (4,5,9),true,(115009/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(115009/1000000)⟩, ⟨areaIndex (0,5,8),true,(124821/1000000)⟩, ⟨areaIndex (0,2,5),true,(30507/100000)⟩,
   ⟨areaIndex (1,2,7),true,(148277/1000000)⟩, ⟨areaIndex (0,1,8),true,(36583/250000)⟩, ⟨areaIndex (0,1,9),true,(156869/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(15467/50000)⟩, ⟨areaIndex (2,3,4),true,(162887/500000)⟩, ⟨areaIndex (1,2,3),true,(83567/250000)⟩,
   ⟨areaIndex (0,8,9),true,(53/160)⟩, ⟨areaIndex (0,8,9),false,(109319/200000)⟩, ⟨areaIndex (0,4,7),false,(599887/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 12,[492, 25, 484, 462, 440],⟨areaIndex (2,7,9),true,(105719/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 1, 486, 458, 442],⟨areaIndex (3,5,9),true,(119001/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 450, 486, 33, 12],⟨areaIndex (4,7,9),true,(39777/250000)⟩⟩, .regular ⟨.polynomial 15,[488, 451, 487, 48, 13],⟨areaIndex (5,7,9),true,(35843/250000)⟩⟩,
   .regular ⟨.polynomial 16,[454, 19, 452, 492, 0, 491, 15],⟨areaIndex (5,8,9),true,(148697/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 492, 481],⟨areaIndex (0,1,4),true,(83083/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 30, 456],⟨areaIndex (0,5,7),true,(363071/1000000)⟩⟩, .regular ⟨.polynomial 25,[447, 491, 3],⟨areaIndex (0,5,7),false,(636817/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 486, 476],⟨areaIndex (1,2,3),true,(334277/1000000)⟩⟩, .regular ⟨.polynomial 29,[472, 441, 4],⟨areaIndex (2,8,9),false,(638689/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[32, 9, 458],⟨areaIndex (2,8,9),true,(322059/1000000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(334277/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(334277/1000000)⟩, ⟨areaIndex (2,8,9),true,(322059/1000000)⟩, ⟨areaIndex (2,8,9),false,(638689/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(334277/1000000)⟩, ⟨areaIndex (0,5,7),false,(636817/1000000)⟩, ⟨areaIndex (0,5,7),true,(363071/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(83083/250000)⟩, ⟨areaIndex (5,8,9),true,(148697/1000000)⟩, ⟨areaIndex (5,7,9),true,(35843/250000)⟩,
   ⟨areaIndex (4,7,9),true,(39777/250000)⟩, ⟨areaIndex (3,5,9),true,(119001/1000000)⟩, ⟨areaIndex (2,7,9),true,(105719/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[453, 43, 21, 499, 6, 17],⟨areaIndex (0,1,8),true,(146339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[5, 463, 37, 14, 15, 41],⟨areaIndex (2,5,8),false,(320689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[6, 464, 38, 15, 29, 14, 11],⟨areaIndex (4,8,9),true,(212411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[455, 11, 499, 8, 20, 488],⟨areaIndex (1,7,9),true,(12459/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[456, 12, 500, 9, 508, 478],⟨areaIndex (2,7,9),true,(52863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[27, 465, 501, 41, 19, 3, 449],⟨areaIndex (2,5,7),false,(291729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[28, 466, 502, 42, 30, 37, 475],⟨areaIndex (3,4,7),true,(69901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[29, 467, 503, 43, 34, 4],⟨areaIndex (4,7,9),true,(79559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[30, 468, 504, 44, 505, 15],⟨areaIndex (5,7,9),true,(7169/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[458, 476, 5, 499, 8, 511, 30],⟨areaIndex (0,7,8),true,(72629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[459, 477, 6, 500, 498, 41, 7],⟨areaIndex (4,7,8),true,(24591/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[459, 476, 40, 499, 26, 488, 29],⟨areaIndex (2,7,8),true,(7709/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(7709/62500)⟩, ⟨areaIndex (4,7,8),true,(24591/200000)⟩, ⟨areaIndex (0,7,8),true,(72629/500000)⟩,
   ⟨areaIndex (5,7,9),true,(7169/50000)⟩, ⟨areaIndex (4,7,9),true,(79559/500000)⟩, ⟨areaIndex (3,4,7),true,(69901/500000)⟩,
   ⟨areaIndex (2,5,7),false,(291729/500000)⟩, ⟨areaIndex (2,7,9),true,(52863/500000)⟩, ⟨areaIndex (1,7,9),true,(12459/125000)⟩,
   ⟨areaIndex (4,8,9),true,(212411/1000000)⟩, ⟨areaIndex (2,5,8),false,(320689/1000000)⟩, ⟨areaIndex (0,1,8),true,(146339/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[460, 477, 41, 500, 502, 5, 40],⟨areaIndex (3,7,8),true,(56691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[423, 41, 31, 493, 16, 13],⟨areaIndex (1,2,7),true,(148283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 476, 2, 489, 33, 486, 7],⟨areaIndex (3,4,8),true,(68781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 477, 3, 490, 41, 43],⟨areaIndex (3,5,8),true,(7359/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[460, 23, 17, 491, 16, 501],⟨areaIndex (1,5,8),true,(12977/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[19, 477, 12, 5, 43, 1, 27],⟨areaIndex (3,5,7),true,(210189/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 478],⟨areaIndex (0,4,9),true,(144561/200000)⟩⟩, .regular ⟨.polynomial 35,[6, 481],⟨areaIndex (2,3,5),true,(44577/62500)⟩⟩,
   .regular ⟨.polynomial 36,[19, 519, 508],⟨areaIndex (0,1,4),true,(332339/1000000)⟩⟩, .regular ⟨.polynomial 37,[523, 520, 6],⟨areaIndex (0,3,4),true,(161781/500000)⟩⟩,
   .regular ⟨.polynomial 0,[475, 518, 14],⟨areaIndex (0,4,7),false,(599833/1000000)⟩⟩, .regular ⟨.polynomial 1,[476, 522, 20],⟨areaIndex (0,8,9),false,(27327/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(27327/50000)⟩, ⟨areaIndex (0,4,7),false,(599833/1000000)⟩, ⟨areaIndex (0,3,4),true,(161781/500000)⟩,
   ⟨areaIndex (0,1,4),true,(332339/1000000)⟩, ⟨areaIndex (2,3,5),true,(44577/62500)⟩, ⟨areaIndex (0,4,9),true,(144561/200000)⟩,
   ⟨areaIndex (3,5,7),true,(210189/1000000)⟩, ⟨areaIndex (1,5,8),true,(12977/100000)⟩, ⟨areaIndex (3,5,8),true,(7359/50000)⟩,
   ⟨areaIndex (3,4,8),true,(68781/500000)⟩, ⟨areaIndex (1,2,7),true,(148283/1000000)⟩, ⟨areaIndex (3,7,8),true,(56691/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 38,[14, 520, 484],⟨areaIndex (0,8,9),true,(165629/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 515, 505],⟨areaIndex (1,2,3),true,(334283/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[514, 9, 491],⟨areaIndex (1,4,5),true,(31577/100000)⟩⟩, .regular ⟨.polynomial 41,[507, 504, 20],⟨areaIndex (2,3,4),true,(162901/500000)⟩⟩,
   .regular ⟨.polynomial 42,[503, 16, 490],⟨areaIndex (2,5,7),true,(9667/31250)⟩⟩, .regular ⟨.polynomial 3,[537, 10, 8, 533, 485],⟨areaIndex (0,1,9),true,(39219/250000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 5, 0, 529, 483],⟨areaIndex (0,1,8),true,(29269/200000)⟩⟩, .regular ⟨.polynomial 44,[5, 2, 31, 511, 441],⟨areaIndex (1,2,7),true,(74143/500000)⟩⟩,
   .regular ⟨.polynomial 46,[537, 506, 529, 32, 478],⟨areaIndex (0,2,5),true,(305087/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 40, 530, 508, 477],⟨areaIndex (0,5,8),true,(3121/25000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 25, 530, 519, 486],⟨areaIndex (1,7,9),true,(49837/500000)⟩⟩, .regular ⟨.polynomial 12,[539, 26, 531, 509, 487],⟨areaIndex (2,7,9),true,(1652/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(1652/15625)⟩, ⟨areaIndex (1,7,9),true,(49837/500000)⟩, ⟨areaIndex (0,5,8),true,(3121/25000)⟩,
   ⟨areaIndex (0,2,5),true,(305087/1000000)⟩, ⟨areaIndex (1,2,7),true,(74143/500000)⟩, ⟨areaIndex (0,1,8),true,(29269/200000)⟩,
   ⟨areaIndex (0,1,9),true,(39219/250000)⟩, ⟨areaIndex (2,5,7),true,(9667/31250)⟩, ⟨areaIndex (2,3,4),true,(162901/500000)⟩,
   ⟨areaIndex (1,4,5),true,(31577/100000)⟩, ⟨areaIndex (1,2,3),true,(334283/1000000)⟩, ⟨areaIndex (0,8,9),true,(165629/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 15,[533, 496, 532, 43, 12],⟨areaIndex (5,7,9),true,(71697/500000)⟩⟩, .regular ⟨.polynomial 16,[499, 18, 497, 537, 0, 536, 14],⟨areaIndex (5,8,9),true,(148717/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 13, 512, 7, 531, 4, 484],⟨areaIndex (0,2,8),true,(230367/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 506, 20, 529, 9, 32, 486],⟨areaIndex (0,3,7),true,(13437/100000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 37, 514, 528, 533, 505, 486],⟨areaIndex (2,4,8),true,(37089/250000)⟩⟩, .regular ⟨.polynomial 23,[10, 540, 529],⟨areaIndex (0,1,4),true,(66469/200000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 538, 509],⟨areaIndex (0,3,9),true,(32037/100000)⟩⟩, .regular ⟨.polynomial 49,[9, 33, 505],⟨areaIndex (0,5,7),true,(181549/500000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 534, 524],⟨areaIndex (1,2,3),true,(167143/500000)⟩⟩, .regular ⟨.polynomial 53,[535, 10, 512],⟨areaIndex (1,3,9),true,(142837/500000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 10, 506],⟨areaIndex (2,8,9),true,(40259/125000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(167143/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(167143/500000)⟩, ⟨areaIndex (2,8,9),true,(40259/125000)⟩, ⟨areaIndex (1,3,9),true,(142837/500000)⟩,
   ⟨areaIndex (1,2,3),true,(167143/500000)⟩, ⟨areaIndex (0,5,7),true,(181549/500000)⟩, ⟨areaIndex (0,3,9),true,(32037/100000)⟩,
   ⟨areaIndex (0,1,4),true,(66469/200000)⟩, ⟨areaIndex (2,4,8),true,(37089/250000)⟩, ⟨areaIndex (0,3,7),true,(13437/100000)⟩,
   ⟨areaIndex (0,2,8),true,(230367/1000000)⟩, ⟨areaIndex (5,8,9),true,(148717/1000000)⟩, ⟨areaIndex (5,7,9),true,(71697/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 33,[20],⟨areaIndex (2,4,5),false,(337099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[502, 46, 24, 548, 7, 19],⟨areaIndex (0,1,8),true,(36587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[502, 13, 546, 6, 20, 535],⟨areaIndex (1,7,9),true,(99677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[503, 13, 26, 17, 559, 3, 544],⟨areaIndex (1,2,8),true,(36907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[501, 519, 1, 542, 10, 30, 33],⟨areaIndex (0,4,7),true,(24793/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[502, 520, 2, 543, 3, 555, 28],⟨areaIndex (0,7,8),true,(145261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[502, 519, 37, 542, 9, 26, 34],⟨areaIndex (2,3,8),true,(23127/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[465, 37, 26, 535, 10, 7],⟨areaIndex (1,2,7),true,(2317/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[500, 18, 9, 531, 23, 553],⟨areaIndex (0,5,8),true,(124847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[501, 19, 10, 532, 9, 542],⟨areaIndex (1,5,8),true,(129779/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(129779/1000000)⟩, ⟨areaIndex (0,5,8),true,(124847/1000000)⟩, ⟨areaIndex (1,2,7),true,(2317/15625)⟩,
   ⟨areaIndex (2,3,8),true,(23127/62500)⟩, ⟨areaIndex (0,7,8),true,(145261/1000000)⟩, ⟨areaIndex (0,4,7),true,(24793/62500)⟩,
   ⟨areaIndex (1,2,8),true,(36907/200000)⟩, ⟨areaIndex (1,7,9),true,(99677/1000000)⟩, ⟨areaIndex (0,1,8),true,(36587/250000)⟩,
   ⟨areaIndex (2,4,5),false,(337099/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(66469/200000)⟩, ⟨areaIndex (0,2,5),true,(305087/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(230367/1000000)⟩, ⟨areaIndex (0,3,5),false,(873189/1000000)⟩, ⟨areaIndex (0,3,9),true,(32037/100000)⟩,
   ⟨areaIndex (0,4,7),true,(24793/62500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(144561/200000)⟩,
   ⟨areaIndex (0,5,7),true,(181549/500000)⟩, ⟨areaIndex (0,5,8),true,(124847/1000000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,7,8),true,(145261/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(165629/500000)⟩,
   ⟨areaIndex (1,2,3),true,(167143/500000)⟩, ⟨areaIndex (1,2,7),true,(2317/15625)⟩, ⟨areaIndex (1,2,8),true,(36907/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(142837/500000)⟩, ⟨areaIndex (1,4,5),true,(31577/100000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(129779/1000000)⟩, ⟨areaIndex (2,3,8),true,(23127/62500)⟩,
   ⟨areaIndex (2,4,5),false,(337099/500000)⟩, ⟨areaIndex (2,4,8),true,(37089/250000)⟩, ⟨areaIndex (2,5,7),true,(9667/31250)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(148717/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpmpStage0
