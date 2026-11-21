module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmmpmStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3521540333/4000000000)⟩, ⟨areaIndex (2,5,7),false,(169136384147/250000000000)⟩, ⟨areaIndex (2,4,9),false,(3207738083/4000000000)⟩,
   ⟨areaIndex (2,4,7),false,(152086426397/250000000000)⟩, ⟨areaIndex (2,3,4),false,(430583717/500000000)⟩, ⟨areaIndex (1,5,9),false,(15551209/16000000)⟩,
   ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,3,5),false,(1980191/2000000)⟩, ⟨areaIndex (1,3,4),false,(1787/2000)⟩,
   ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩, ⟨areaIndex (0,4,9),false,(85195077/100000000)⟩, ⟨areaIndex (0,3,5),false,(873189/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(1644183369/2000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(2710837791/3125000000)⟩,
   ⟨areaIndex (0,1,9),false,(69090729511/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(213/2000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(213/2000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303299/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(2808292007/12500000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(213/2000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (169136384147/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (3207738083/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,7) false false
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (152086426397/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (430583717/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1980191/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (1787/2000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (85195077/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1644183369/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2808292007/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 4 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 5 7 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 9 0 2 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 1 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 1 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 3 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 5 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 7 2 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 7 2 4 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 1 2 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 2 3 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 2 4 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,5,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,5,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,5,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,1,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,2,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,3,4) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,4,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (1,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,5,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,4,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,4,9) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (2,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,8,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 3 2 5 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 8 1 2 3 4

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 5 0 2 3 4

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 1 9 2 4 5 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 3 0 1 4 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 3 4 7 8 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 3 5 7 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 7 0 1 4 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 3 8 0 1 4 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 4 8 0 2 3 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 4 8 1 2 3 5

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 7 8 2 3 4 5

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 8 9 2 3 4 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 8 9 2 3 5 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,5,8,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (1,4,7,8)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (1,4,7,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (1,4,8,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,5,8,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (2,3,5,7)

def clause86 : Clause := [(relation86.index facts true).getD []]

def terms87 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation88 : Relation := .fan (0,2,9) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (0,5,7) 8

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .fan (1,3,5) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (1,4,9) 8

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .fan (1,5,9) 8

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .fan (1,8,9) 7

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 1 5 0 2 4 9

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (1,2,4,9)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .fan (2,3,4) 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .fan (1,4,7) 8

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 3 4 2 5 7 8

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 5 7 1 4 8 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 5 8 1 2 3 7

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 8 9 1 2 4 7

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 8 9 2 3 4 5

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .affine (1,7,8,9)

def clause110 : Clause := [(relation110.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   clause87_holds S hs,
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 42, 19],⟨areaIndex (1,4,7),false,(283/400)⟩⟩, .regular ⟨.polynomial 1,[67, 41, 63, 53, 15],⟨areaIndex (1,2,4),true,(7333/50000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 36, 0, 40, 6],⟨areaIndex (1,2,7),true,(26557/250000)⟩⟩, .regular ⟨.polynomial 3,[41, 35, 39, 37, 7],⟨areaIndex (2,7,9),true,(105077/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 33, 37, 35, 6],⟨areaIndex (2,5,8),true,(23507/200000)⟩⟩, .regular ⟨.polynomial 5,[54, 43, 53, 44, 14],⟨areaIndex (3,5,7),true,(181841/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 24, 51, 39, 8],⟨areaIndex (1,4,8),true,(9749/100000)⟩⟩, .regular ⟨.polynomial 7,[70, 34, 64, 54, 13],⟨areaIndex (0,3,9),true,(58079/500000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 4, 61, 40, 21],⟨areaIndex (4,7,9),true,(67621/500000)⟩⟩, .regular ⟨.polynomial 9,[64, 5, 62, 40, 22],⟨areaIndex (5,7,9),true,(67621/500000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 31, 54, 37, 16],⟨areaIndex (3,5,9),true,(50637/500000)⟩⟩, .regular ⟨.polynomial 11,[45, 74, 2, 77, 7, 76, 13],⟨areaIndex (0,1,7),true,(25341/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25341/200000)⟩, ⟨areaIndex (3,5,9),true,(50637/500000)⟩, ⟨areaIndex (5,7,9),true,(67621/500000)⟩,
   ⟨areaIndex (4,7,9),true,(67621/500000)⟩, ⟨areaIndex (0,3,9),true,(58079/500000)⟩, ⟨areaIndex (1,4,8),true,(9749/100000)⟩,
   ⟨areaIndex (3,5,7),true,(181841/1000000)⟩, ⟨areaIndex (2,5,8),true,(23507/200000)⟩, ⟨areaIndex (2,7,9),true,(105077/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26557/250000)⟩, ⟨areaIndex (1,2,4),true,(7333/50000)⟩, ⟨areaIndex (1,4,7),false,(283/400)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 65, 1, 0, 59, 68, 17],⟨areaIndex (0,3,7),true,(151331/1000000)⟩⟩, .regular ⟨.polynomial 13,[30, 58, 29, 59, 3, 6, 12],⟨areaIndex (5,8,9),true,(6193/50000)⟩⟩,
   .regular ⟨.polynomial 14,[76, 56, 48, 77, 73, 64, 20],⟨areaIndex (0,2,7),true,(139543/1000000)⟩⟩, .regular ⟨.polynomial 15,[57, 77, 68, 13, 78, 49, 17],⟨areaIndex (0,1,7),true,(4379/31250)⟩⟩,
   .regular ⟨.polynomial 16,[77, 48, 40, 78, 8, 49, 20],⟨areaIndex (0,8,9),true,(111753/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 50, 34, 79, 71, 52, 20],⟨areaIndex (0,5,8),true,(93277/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 16, 59, 53, 62, 51, 20],⟨areaIndex (1,5,8),true,(140187/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 52, 36, 59, 45, 54, 22],⟨areaIndex (3,5,8),true,(75087/500000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 52, 36, 55, 10, 53, 23],⟨areaIndex (5,8,9),true,(2861/20000)⟩⟩, .regular ⟨.polynomial 21,[61, 38, 54, 15, 58, 44, 22],⟨areaIndex (3,4,8),true,(158747/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[55, 12, 51, 45, 54, 39, 23],⟨areaIndex (4,8,9),true,(76171/500000)⟩⟩, .regular ⟨.polynomial 23,[21, 2, 56, 67, 74, 44, 23],⟨areaIndex (1,4,8),true,(21393/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(21393/200000)⟩, ⟨areaIndex (4,8,9),true,(76171/500000)⟩, ⟨areaIndex (3,4,8),true,(158747/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(2861/20000)⟩, ⟨areaIndex (3,5,8),true,(75087/500000)⟩, ⟨areaIndex (1,5,8),true,(140187/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93277/1000000)⟩, ⟨areaIndex (0,8,9),true,(111753/1000000)⟩, ⟨areaIndex (0,1,7),true,(4379/31250)⟩,
   ⟨areaIndex (0,2,7),true,(139543/1000000)⟩, ⟨areaIndex (5,8,9),true,(6193/50000)⟩, ⟨areaIndex (0,3,7),true,(151331/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[64, 40, 51, 54, 60, 44, 26],⟨areaIndex (3,7,8),true,(102053/1000000)⟩⟩, .regular ⟨.polynomial 25,[60, 41, 46, 55, 57, 42, 25],⟨areaIndex (4,7,8),true,(18877/200000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 79, 68],⟨areaIndex (0,1,9),true,(20383/62500)⟩⟩, .regular ⟨.polynomial 27,[12, 14, 65],⟨areaIndex (0,2,3),true,(191937/500000)⟩⟩,
   .regular ⟨.polynomial 28,[89, 86, 6],⟨areaIndex (0,3,4),true,(344747/1000000)⟩⟩, .regular ⟨.polynomial 29,[90, 11, 9],⟨areaIndex (0,3,5),true,(336451/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 13, 7],⟨areaIndex (0,4,9),true,(71419/200000)⟩⟩, .regular ⟨.polynomial 31,[13, 85, 48],⟨areaIndex (0,5,7),true,(279277/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[29, 80, 70],⟨areaIndex (1,2,3),true,(73057/250000)⟩⟩, .regular ⟨.polynomial 33,[14, 76, 50],⟨areaIndex (1,5,7),true,(326187/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[72, 64, 9],⟨areaIndex (2,3,8),true,(288053/1000000)⟩⟩, .regular ⟨.polynomial 35,[68, 65, 9],⟨areaIndex (2,4,7),true,(56077/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(56077/200000)⟩, ⟨areaIndex (2,3,8),true,(288053/1000000)⟩, ⟨areaIndex (1,5,7),true,(326187/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(73057/250000)⟩, ⟨areaIndex (0,5,7),true,(279277/1000000)⟩, ⟨areaIndex (0,4,9),true,(71419/200000)⟩,
   ⟨areaIndex (0,3,5),true,(336451/1000000)⟩, ⟨areaIndex (0,3,4),true,(344747/1000000)⟩, ⟨areaIndex (0,2,3),true,(191937/500000)⟩,
   ⟨areaIndex (0,1,9),true,(20383/62500)⟩, ⟨areaIndex (4,7,8),true,(18877/200000)⟩, ⟨areaIndex (3,7,8),true,(102053/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[31, 66, 53],⟨areaIndex (2,5,7),true,(60707/200000)⟩⟩, .regular ⟨.polynomial 37,[37, 33, 27],⟨areaIndex (2,5,7),false,(640067/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[68, 34, 54],⟨areaIndex (2,8,9),true,(291077/1000000)⟩⟩, .support 39 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [7, 1] ⟨areaIndex (0,2,5),true,(104539/1000000)⟩,
   .regular ⟨.polynomial 40,[7],⟨areaIndex (1,2,5),true,(73057/250000)⟩⟩, .regular ⟨.polynomial 41,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[57, 84, 95, 26, 107, 48],⟨areaIndex (1,4,7),false,(5109/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[58, 85, 96, 27, 107, 48],⟨areaIndex (1,5,7),false,(697773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,4, false⟩,[59, 86, 97, 28, 106, 42, 46],⟨areaIndex (2,4,7),false,(536063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[60, 87, 98, 29, 5, 4, 45],⟨areaIndex (2,5,7),false,(589969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[59, 42, 99, 31, 17, 86, 73],⟨areaIndex (3,4,7),true,(211653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[60, 43, 100, 32, 17, 86, 36],⟨areaIndex (3,5,7),true,(21631/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(21631/100000)⟩, ⟨areaIndex (3,4,7),true,(211653/1000000)⟩, ⟨areaIndex (2,5,7),false,(589969/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(536063/1000000)⟩, ⟨areaIndex (1,5,7),false,(697773/1000000)⟩, ⟨areaIndex (1,4,7),false,(5109/8000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(73057/250000)⟩, ⟨areaIndex (0,2,5),true,(104539/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(291077/1000000)⟩, ⟨areaIndex (2,5,7),false,(640067/1000000)⟩, ⟨areaIndex (2,5,7),true,(60707/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[61, 44, 101, 33, 109, 13, 72],⟨areaIndex (3,7,8),true,(59569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,9, true⟩,[62, 45, 102, 34, 18, 81],⟨areaIndex (4,7,9),true,(73533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[62, 28, 108, 111, 23, 97, 95],⟨areaIndex (1,8,9),true,(335047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[63, 29, 109, 112, 104, 76, 1],⟨areaIndex (7,8,9),true,(24779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[63, 32, 34, 113, 36, 100, 18],⟨areaIndex (1,7,8),true,(125941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[10, 27, 0, 29, 100, 80, 78],⟨areaIndex (3,8,9),true,(120489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[10, 71, 1, 35, 99, 75, 4],⟨areaIndex (4,8,9),true,(45991/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[59, 8, 19, 93, 27, 117],⟨areaIndex (0,2,7),true,(74623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[60, 9, 20, 94, 92, 88],⟨areaIndex (2,7,9),true,(52613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[61, 10, 21, 95, 15, 85],⟨areaIndex (3,5,7),false,(5037/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[16, 10, 21, 96, 25, 17],⟨areaIndex (1,2,7),true,(1597/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[14, 33, 89, 92, 19, 119, 27],⟨areaIndex (0,5,8),true,(31837/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(31837/250000)⟩, ⟨areaIndex (1,2,7),true,(1597/12500)⟩, ⟨areaIndex (3,5,7),false,(5037/10000)⟩,
   ⟨areaIndex (2,7,9),true,(52613/500000)⟩, ⟨areaIndex (0,2,7),true,(74623/500000)⟩, ⟨areaIndex (4,8,9),true,(45991/250000)⟩,
   ⟨areaIndex (3,8,9),true,(120489/1000000)⟩, ⟨areaIndex (1,7,8),true,(125941/1000000)⟩, ⟨areaIndex (7,8,9),true,(24779/250000)⟩,
   ⟨areaIndex (1,8,9),true,(335047/1000000)⟩, ⟨areaIndex (4,7,9),true,(73533/500000)⟩, ⟨areaIndex (3,7,8),true,(59569/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[62, 10, 3, 24, 126, 125, 33],⟨areaIndex (0,1,7),true,(176281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[63, 6, 22, 94, 127, 126, 34],⟨areaIndex (0,1,8),true,(24987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[64, 7, 23, 95, 21, 108, 106],⟨areaIndex (1,5,8),true,(108619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[65, 8, 24, 96, 67, 99],⟨areaIndex (2,3,8),false,(276481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[66, 9, 25, 97, 99, 95],⟨areaIndex (2,5,8),true,(119139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[67, 10, 26, 98, 67],⟨areaIndex (2,8,9),false,(524971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[20, 83, 96, 1, 106, 94, 19],⟨areaIndex (3,4,8),true,(211699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[21, 84, 97, 2, 106, 19],⟨areaIndex (3,5,8),true,(3827/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[22, 85, 98, 3, 100, 89, 18],⟨areaIndex (4,8,9),true,(198657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[3, 17, 12, 99, 108, 1, 58],⟨areaIndex (3,5,7),true,(111783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[4, 18, 13, 100, 102, 1],⟨areaIndex (4,7,9),true,(5339/31250)⟩⟩, .regular ⟨.polynomial 42,[45, 19],⟨areaIndex (1,4,9),true,(700351/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(700351/1000000)⟩, ⟨areaIndex (4,7,9),true,(5339/31250)⟩, ⟨areaIndex (3,5,7),true,(111783/500000)⟩,
   ⟨areaIndex (4,8,9),true,(198657/1000000)⟩, ⟨areaIndex (3,5,8),true,(3827/25000)⟩, ⟨areaIndex (3,4,8),true,(211699/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(524971/1000000)⟩, ⟨areaIndex (2,5,8),true,(119139/1000000)⟩, ⟨areaIndex (2,3,8),false,(276481/500000)⟩,
   ⟨areaIndex (1,5,8),true,(108619/500000)⟩, ⟨areaIndex (0,1,8),true,(24987/200000)⟩, ⟨areaIndex (0,1,7),true,(176281/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[89, 20],⟨areaIndex (1,5,9),true,(349483/500000)⟩⟩, .regular ⟨.polynomial 44,[24, 47],⟨areaIndex (2,3,4),true,(720373/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 91],⟨areaIndex (2,3,5),true,(179747/250000)⟩⟩, .regular ⟨.polynomial 46,[49, 23],⟨areaIndex (2,4,9),true,(700351/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[93, 24],⟨areaIndex (2,5,9),true,(349483/500000)⟩⟩, .regular ⟨.polynomial 48,[16, 130, 119],⟨areaIndex (0,1,9),true,(362281/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 65, 116],⟨areaIndex (0,2,3),true,(393577/1000000)⟩⟩, .regular ⟨.polynomial 50,[140, 137, 12],⟨areaIndex (0,3,4),true,(397699/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[141, 20, 12],⟨areaIndex (0,3,5),true,(93357/250000)⟩⟩, .regular ⟨.polynomial 52,[139, 64, 12],⟨areaIndex (0,4,9),true,(40341/100000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 65, 61],⟨areaIndex (0,5,9),true,(382151/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 131, 121],⟨areaIndex (1,2,3),true,(1961/6250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(1961/6250)⟩, ⟨areaIndex (0,5,9),true,(382151/1000000)⟩, ⟨areaIndex (0,4,9),true,(40341/100000)⟩,
   ⟨areaIndex (0,3,5),true,(93357/250000)⟩, ⟨areaIndex (0,3,4),true,(397699/1000000)⟩, ⟨areaIndex (0,2,3),true,(393577/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(362281/1000000)⟩, ⟨areaIndex (2,5,9),true,(349483/500000)⟩, ⟨areaIndex (2,4,9),true,(700351/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(179747/250000)⟩, ⟨areaIndex (2,3,4),true,(720373/1000000)⟩, ⟨areaIndex (1,5,9),true,(349483/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 0,[90, 126, 13],⟨areaIndex (1,4,7),false,(157413/250000)⟩⟩, .regular ⟨.polynomial 55,[22, 32, 102],⟨areaIndex (1,5,7),true,(436179/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[88, 29, 15],⟨areaIndex (2,4,7),false,(525861/1000000)⟩⟩, .regular ⟨.polynomial 57,[89, 120, 18],⟨areaIndex (2,8,9),false,(255139/500000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 118, 105],⟨areaIndex (2,5,7),true,(305139/1000000)⟩⟩, .regular ⟨.polynomial 59,[119, 32, 37],⟨areaIndex (2,8,9),true,(148671/500000)⟩⟩,
   .regular ⟨.polynomial 60,[154, 18, 12, 136, 95],⟨areaIndex (0,1,4),true,(26677/250000)⟩⟩, .regular ⟨.polynomial 61,[7, 126, 50, 17, 49],⟨areaIndex (1,2,4),true,(13447/50000)⟩⟩,
   .regular ⟨.polynomial 3,[130, 16, 128, 56, 96],⟨areaIndex (2,7,9),true,(13239/125000)⟩⟩, .regular ⟨.polynomial 4,[128, 3, 126, 16, 95],⟨areaIndex (2,5,8),true,(60273/500000)⟩⟩,
   .regular ⟨.polynomial 62,[156, 25, 12, 127, 96],⟨areaIndex (0,4,8),true,(102437/1000000)⟩⟩, .regular ⟨.polynomial 63,[3, 123, 141, 21, 103],⟨areaIndex (2,4,5),true,(1779/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(1779/15625)⟩, ⟨areaIndex (0,4,8),true,(102437/1000000)⟩, ⟨areaIndex (2,5,8),true,(60273/500000)⟩,
   ⟨areaIndex (2,7,9),true,(13239/125000)⟩, ⟨areaIndex (1,2,4),true,(13447/50000)⟩, ⟨areaIndex (0,1,4),true,(26677/250000)⟩,
   ⟨areaIndex (2,8,9),true,(148671/500000)⟩, ⟨areaIndex (2,5,7),true,(305139/1000000)⟩, ⟨areaIndex (2,8,9),false,(255139/500000)⟩,
   ⟨areaIndex (2,4,7),false,(525861/1000000)⟩, ⟨areaIndex (1,5,7),true,(436179/1000000)⟩, ⟨areaIndex (1,4,7),false,(157413/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[4, 27, 24, 129, 98],⟨areaIndex (1,4,8),true,(147841/1000000)⟩⟩, .regular ⟨.polynomial 64,[161, 20, 14, 56, 102],⟨areaIndex (0,2,5),true,(181777/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[146, 9, 12, 136, 40],⟨areaIndex (1,2,7),true,(17109/125000)⟩⟩, .regular ⟨.polynomial 7,[21, 126, 17, 146, 105],⟨areaIndex (0,3,9),true,(81837/500000)⟩⟩,
   .regular ⟨.polynomial 10,[147, 121, 27, 127, 106],⟨areaIndex (3,5,9),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 66,[24, 49, 8, 80, 13],⟨areaIndex (5,7,9),true,(165457/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 163, 119, 23, 8, 89, 113],⟨areaIndex (2,7,8),true,(95309/1000000)⟩⟩, .regular ⟨.polynomial 68,[19, 8, 29, 41, 11, 164, 111],⟨areaIndex (0,2,8),true,(164691/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[121, 32, 52, 150, 2, 7, 19],⟨areaIndex (5,8,9),true,(31811/200000)⟩⟩, .regular ⟨.polynomial 69,[26, 151, 31, 169, 25, 64, 112],⟨areaIndex (0,2,4),true,(227381/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[10, 55, 128, 156, 139, 33, 112],⟨areaIndex (2,5,8),true,(1001/8000)⟩⟩, .regular ⟨.polynomial 71,[16, 143, 25, 23, 29, 33, 113],⟨areaIndex (0,2,3),true,(444851/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(444851/1000000)⟩, ⟨areaIndex (2,5,8),true,(1001/8000)⟩, ⟨areaIndex (0,2,4),true,(227381/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(31811/200000)⟩, ⟨areaIndex (0,2,8),true,(164691/1000000)⟩, ⟨areaIndex (2,7,8),true,(95309/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(165457/1000000)⟩, ⟨areaIndex (3,5,9),true,(101791/1000000)⟩, ⟨areaIndex (0,3,9),true,(81837/500000)⟩,
   ⟨areaIndex (1,2,7),true,(17109/125000)⟩, ⟨areaIndex (0,2,5),true,(181777/1000000)⟩, ⟨areaIndex (1,4,8),true,(147841/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[82, 144, 56, 34, 39, 146, 44],⟨areaIndex (4,7,9),true,(22301/125000)⟩⟩, .regular ⟨.polynomial 73,[126, 145, 57, 34, 4, 147, 45],⟨areaIndex (5,7,9),true,(171267/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[152, 4, 163, 18, 32, 74, 112],⟨areaIndex (0,1,7),true,(5757/31250)⟩⟩, .regular ⟨.polynomial 16,[172, 35, 57, 5, 11, 144, 115],⟨areaIndex (0,8,9),true,(62561/500000)⟩⟩,
   .regular ⟨.polynomial 19,[42, 145, 129, 38, 63, 16, 25],⟨areaIndex (3,5,8),true,(192733/1000000)⟩⟩, .regular ⟨.polynomial 20,[130, 37, 61, 17, 3, 146, 26],⟨areaIndex (5,8,9),true,(21951/125000)⟩⟩,
   .regular ⟨.polynomial 74,[23, 21, 32, 15, 36, 78, 120],⟨areaIndex (0,2,7),true,(188131/1000000)⟩⟩, .regular ⟨.polynomial 75,[24, 61, 43, 176, 37, 48, 125],⟨areaIndex (1,3,8),true,(45391/250000)⟩⟩,
   .regular ⟨.polynomial 76,[8, 138, 35, 149, 18, 49, 74],⟨areaIndex (0,4,8),true,(12633/100000)⟩⟩, .regular ⟨.polynomial 77,[33, 139, 166, 150, 76, 50, 75],⟨areaIndex (1,4,8),true,(162577/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[44, 135, 146, 15, 22, 69, 76],⟨areaIndex (4,7,8),true,(3081/31250)⟩⟩, .regular ⟨.polynomial 79,[45, 67, 83, 65, 157, 50, 31],⟨areaIndex (3,4,7),true,(7573/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(7573/31250)⟩, ⟨areaIndex (4,7,8),true,(3081/31250)⟩, ⟨areaIndex (1,4,8),true,(162577/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(12633/100000)⟩, ⟨areaIndex (1,3,8),true,(45391/250000)⟩, ⟨areaIndex (0,2,7),true,(188131/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(21951/125000)⟩, ⟨areaIndex (3,5,8),true,(192733/1000000)⟩, ⟨areaIndex (0,8,9),true,(62561/500000)⟩,
   ⟨areaIndex (0,1,7),true,(5757/31250)⟩, ⟨areaIndex (5,7,9),true,(171267/1000000)⟩, ⟨areaIndex (4,7,9),true,(22301/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 80,[45, 68, 31, 66, 158, 6, 32],⟨areaIndex (3,5,7),true,(243711/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 174, 163],⟨areaIndex (0,1,9),true,(23139/62500)⟩⟩,
   .regular ⟨.polynomial 81,[62, 10, 8],⟨areaIndex (0,5,9),true,(214039/500000)⟩⟩, .regular ⟨.polynomial 32,[24, 171, 161],⟨areaIndex (1,2,3),true,(40359/125000)⟩⟩,
   .regular ⟨.polynomial 82,[6, 71, 5],⟨areaIndex (1,4,7),true,(38711/100000)⟩⟩, .regular ⟨.polynomial 83,[131, 167, 16],⟨areaIndex (1,4,7),false,(155523/250000)⟩⟩,
   .regular ⟨.polynomial 84,[8, 132, 57],⟨areaIndex (1,8,9),false,(266133/500000)⟩⟩, .regular ⟨.polynomial 85,[64, 76, 13],⟨areaIndex (1,5,9),true,(727893/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[86, 166, 7],⟨areaIndex (2,5,7),false,(570289/1000000)⟩⟩, .regular ⟨.polynomial 34,[167, 26, 80],⟨areaIndex (2,3,8),true,(307447/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[163, 27, 11],⟨areaIndex (2,4,7),true,(286901/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 28, 148],⟨areaIndex (2,5,7),true,(156717/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(156717/500000)⟩, ⟨areaIndex (2,4,7),true,(286901/1000000)⟩, ⟨areaIndex (2,3,8),true,(307447/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(570289/1000000)⟩, ⟨areaIndex (1,5,9),true,(727893/1000000)⟩, ⟨areaIndex (1,8,9),false,(266133/500000)⟩,
   ⟨areaIndex (1,4,7),false,(155523/250000)⟩, ⟨areaIndex (1,4,7),true,(38711/100000)⟩, ⟨areaIndex (1,2,3),true,(40359/125000)⟩,
   ⟨areaIndex (0,5,9),true,(214039/500000)⟩, ⟨areaIndex (0,1,9),true,(23139/62500)⟩, ⟨areaIndex (3,5,7),true,(243711/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[29, 39, 80],⟨areaIndex (2,8,9),true,(300337/1000000)⟩⟩, .regular ⟨.polynomial 40,[9],⟨areaIndex (1,2,5),true,(40359/125000)⟩⟩,
   .regular ⟨.polynomial 87,[60],⟨areaIndex (2,4,5),false,(279627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[148, 42, 188, 20, 196, 5, 81],⟨areaIndex (3,7,8),true,(32297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[148, 69, 19, 197, 25, 184, 11],⟨areaIndex (1,7,8),true,(74881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[149, 70, 20, 198, 15, 184, 65],⟨areaIndex (1,8,9),true,(350157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[150, 71, 21, 199, 191, 163, 29],⟨areaIndex (7,8,9),true,(102661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[148, 177, 187, 40, 77, 35, 200],⟨areaIndex (0,7,8),true,(3359/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[14, 21, 3, 22, 187, 167, 165],⟨areaIndex (3,8,9),true,(61239/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[147, 72, 3, 23, 49, 143],⟨areaIndex (2,4,8),false,(7799/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[148, 73, 4, 24, 147, 163],⟨areaIndex (5,8,9),false,(47219/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[99, 160, 6, 80, 9, 14],⟨areaIndex (2,5,8),false,(20553/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(20553/62500)⟩, ⟨areaIndex (5,8,9),false,(47219/125000)⟩, ⟨areaIndex (2,4,8),false,(7799/31250)⟩,
   ⟨areaIndex (3,8,9),true,(61239/500000)⟩, ⟨areaIndex (0,7,8),true,(3359/31250)⟩, ⟨areaIndex (7,8,9),true,(102661/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(350157/1000000)⟩, ⟨areaIndex (1,7,8),true,(74881/500000)⟩, ⟨areaIndex (3,7,8),true,(32297/250000)⟩,
   ⟨areaIndex (2,4,5),false,(279627/1000000)⟩, ⟨areaIndex (1,2,5),true,(40359/125000)⟩, ⟨areaIndex (2,8,9),true,(300337/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[100, 161, 7, 81, 72, 165, 35],⟨areaIndex (4,8,9),true,(100269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,4, false⟩,[18, 6, 187, 8, 53, 3, 147],⟨areaIndex (2,4,7),false,(249439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,5, false⟩,[19, 7, 188, 9, 12, 2, 146],⟨areaIndex (2,5,7),false,(27597/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[151, 27, 16, 185, 183, 71],⟨areaIndex (2,7,9),true,(13327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[152, 28, 17, 186, 106, 176],⟨areaIndex (3,5,7),false,(496837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[107, 28, 17, 187, 25, 15],⟨areaIndex (1,2,7),true,(144681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[152, 41, 2, 19, 216, 59, 28],⟨areaIndex (0,1,7),true,(97001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[153, 6, 18, 184, 53, 211, 28],⟨areaIndex (0,5,8),true,(154059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[154, 7, 19, 185, 18, 198, 24],⟨areaIndex (1,5,8),true,(23267/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[155, 8, 20, 186, 157, 189],⟨areaIndex (2,3,8),false,(535163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[156, 9, 21, 187, 156],⟨areaIndex (2,8,9),false,(508397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 172, 52, 48, 81, 183, 35],⟨areaIndex (3,4,8),true,(58141/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(58141/250000)⟩, ⟨areaIndex (2,8,9),false,(508397/1000000)⟩, ⟨areaIndex (2,3,8),false,(535163/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(23267/100000)⟩, ⟨areaIndex (0,5,8),true,(154059/1000000)⟩, ⟨areaIndex (0,1,7),true,(97001/500000)⟩,
   ⟨areaIndex (1,2,7),true,(144681/1000000)⟩, ⟨areaIndex (3,5,7),false,(496837/1000000)⟩, ⟨areaIndex (2,7,9),true,(13327/125000)⟩,
   ⟨areaIndex (2,5,7),false,(27597/50000)⟩, ⟨areaIndex (2,4,7),false,(249439/500000)⟩, ⟨areaIndex (4,8,9),true,(100269/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[9, 173, 53, 49, 80, 177, 47],⟨areaIndex (4,8,9),true,(107349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 18, 9, 54, 82, 44, 56],⟨areaIndex (3,5,7),true,(245493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[3, 19, 10, 55, 82, 1],⟨areaIndex (4,7,9),true,(93223/500000)⟩⟩, .regular ⟨.polynomial 44,[23, 40],⟨areaIndex (2,3,4),true,(73463/100000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 177],⟨areaIndex (2,3,5),true,(364519/500000)⟩⟩, .regular ⟨.polynomial 46,[42, 22],⟨areaIndex (2,4,9),true,(708103/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[179, 23],⟨areaIndex (2,5,9),true,(702511/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 216, 205],⟨areaIndex (0,1,9),true,(190001/500000)⟩⟩,
   .regular ⟨.polynomial 88,[49, 217, 16],⟨areaIndex (0,2,9),true,(387747/1000000)⟩⟩, .regular ⟨.polynomial 51,[226, 13, 52],⟨areaIndex (0,3,5),true,(27487/62500)⟩⟩,
   .regular ⟨.polynomial 52,[49, 54, 9],⟨areaIndex (0,4,9),true,(9323/20000)⟩⟩, .regular ⟨.polynomial 89,[15, 27, 184],⟨areaIndex (0,5,7),true,(354547/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(354547/1000000)⟩, ⟨areaIndex (0,4,9),true,(9323/20000)⟩, ⟨areaIndex (0,3,5),true,(27487/62500)⟩,
   ⟨areaIndex (0,2,9),true,(387747/1000000)⟩, ⟨areaIndex (0,1,9),true,(190001/500000)⟩, ⟨areaIndex (2,5,9),true,(702511/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(708103/1000000)⟩, ⟨areaIndex (2,3,5),true,(364519/500000)⟩, ⟨areaIndex (2,3,4),true,(73463/100000)⟩,
   ⟨areaIndex (4,7,9),true,(93223/500000)⟩, ⟨areaIndex (3,5,7),true,(245493/1000000)⟩, ⟨areaIndex (4,8,9),true,(107349/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 53,[16, 56, 54],⟨areaIndex (0,5,9),true,(454789/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 217, 207],⟨areaIndex (1,2,3),true,(330681/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[54, 17, 57],⟨areaIndex (1,3,5),true,(606967/1000000)⟩⟩, .regular ⟨.polynomial 0,[177, 213, 12],⟨areaIndex (1,4,7),false,(307027/500000)⟩⟩,
   .regular ⟨.polynomial 91,[54, 34, 15],⟨areaIndex (1,4,9),true,(90929/125000)⟩⟩, .regular ⟨.polynomial 91,[179, 55, 16],⟨areaIndex (1,8,9),false,(20649/40000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 37, 191],⟨areaIndex (1,5,7),true,(59429/125000)⟩⟩, .regular ⟨.polynomial 92,[22, 37, 61],⟨areaIndex (1,5,9),true,(151687/200000)⟩⟩,
   .regular ⟨.polynomial 93,[2, 218, 37],⟨areaIndex (1,7,8),false,(80141/250000)⟩⟩, .regular ⟨.polynomial 57,[179, 210, 20],⟨areaIndex (2,8,9),false,(494237/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[75, 30, 39],⟨areaIndex (2,8,9),true,(152293/500000)⟩⟩, .regular ⟨.polynomial 60,[243, 6, 15, 225, 184],⟨areaIndex (0,1,4),true,(111241/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(111241/1000000)⟩, ⟨areaIndex (2,8,9),true,(152293/500000)⟩, ⟨areaIndex (2,8,9),false,(494237/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(80141/250000)⟩, ⟨areaIndex (1,5,9),true,(151687/200000)⟩, ⟨areaIndex (1,5,7),true,(59429/125000)⟩,
   ⟨areaIndex (1,8,9),false,(20649/40000)⟩, ⟨areaIndex (1,4,9),true,(90929/125000)⟩, ⟨areaIndex (1,4,7),false,(307027/500000)⟩,
   ⟨areaIndex (1,3,5),true,(606967/1000000)⟩, ⟨areaIndex (1,2,3),true,(330681/1000000)⟩, ⟨areaIndex (0,5,9),true,(454789/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 61,[10, 84, 46, 20, 138],⟨areaIndex (1,2,4),true,(151511/500000)⟩⟩, .regular ⟨.polynomial 3,[219, 19, 217, 50, 185],⟨areaIndex (2,7,9),true,(107453/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[1, 210, 228, 22, 190],⟨areaIndex (2,4,5),true,(119103/1000000)⟩⟩, .regular ⟨.polynomial 63,[191, 48, 2, 211, 23],⟨areaIndex (1,4,5),false,(150869/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 27, 11, 217, 186],⟨areaIndex (1,4,8),true,(82743/500000)⟩⟩, .regular ⟨.polynomial 64,[249, 22, 16, 51, 190],⟨areaIndex (0,2,5),true,(43659/200000)⟩⟩,
   .regular ⟨.polynomial 65,[234, 54, 11, 224, 37],⟨areaIndex (1,2,7),true,(147663/1000000)⟩⟩, .regular ⟨.polynomial 94,[34, 48, 49, 204, 10],⟨areaIndex (5,8,9),true,(88049/500000)⟩⟩,
   .regular ⟨.polynomial 95,[81, 49, 9, 205, 45],⟨areaIndex (2,7,8),true,(1703/15625)⟩⟩, .regular ⟨.polynomial 7,[25, 216, 22, 236, 195],⟨areaIndex (0,3,9),true,(18511/100000)⟩⟩,
   .regular ⟨.polynomial 66,[27, 51, 8, 2, 12],⟨areaIndex (5,7,9),true,(11513/62500)⟩⟩, .regular ⟨.polynomial 13,[208, 18, 52, 237, 0, 6, 19],⟨areaIndex (5,8,9),true,(8881/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(8881/50000)⟩, ⟨areaIndex (5,7,9),true,(11513/62500)⟩, ⟨areaIndex (0,3,9),true,(18511/100000)⟩,
   ⟨areaIndex (2,7,8),true,(1703/15625)⟩, ⟨areaIndex (5,8,9),true,(88049/500000)⟩, ⟨areaIndex (1,2,7),true,(147663/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(43659/200000)⟩, ⟨areaIndex (1,4,8),true,(82743/500000)⟩, ⟨areaIndex (1,4,5),false,(150869/500000)⟩,
   ⟨areaIndex (2,4,5),true,(119103/1000000)⟩, ⟨areaIndex (2,7,9),true,(107453/1000000)⟩, ⟨areaIndex (1,2,4),true,(151511/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 96,[30, 256, 25, 58, 27, 238, 197],⟨areaIndex (0,2,4),true,(265091/1000000)⟩⟩, .regular ⟨.polynomial 70,[10, 55, 215, 243, 226, 17, 199],⟨areaIndex (2,5,8),true,(135297/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[14, 230, 27, 24, 30, 34, 200],⟨areaIndex (0,2,3),true,(248267/500000)⟩⟩, .regular ⟨.polynomial 72,[76, 231, 56, 35, 38, 233, 41],⟨areaIndex (4,7,9),true,(24421/125000)⟩⟩,
   .regular ⟨.polynomial 73,[213, 232, 57, 35, 4, 234, 42],⟨areaIndex (5,7,9),true,(584/3125)⟩⟩, .regular ⟨.polynomial 15,[239, 4, 250, 16, 33, 66, 199],⟨areaIndex (0,1,7),true,(201833/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[259, 36, 57, 5, 8, 231, 202],⟨areaIndex (0,8,9),true,(67081/500000)⟩⟩, .regular ⟨.polynomial 19,[41, 232, 216, 39, 63, 16, 53],⟨areaIndex (3,5,8),true,(42711/200000)⟩⟩,
   .regular ⟨.polynomial 20,[217, 38, 61, 17, 3, 233, 54],⟨areaIndex (5,8,9),true,(3827/20000)⟩⟩, .regular ⟨.polynomial 74,[21, 19, 34, 14, 37, 70, 207],⟨areaIndex (0,2,7),true,(212433/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[22, 61, 29, 263, 38, 46, 212],⟨areaIndex (1,3,8),true,(199131/1000000)⟩⟩, .regular ⟨.polynomial 76,[8, 225, 37, 236, 17, 47, 161],⟨areaIndex (0,4,8),true,(7599/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(7599/50000)⟩, ⟨areaIndex (1,3,8),true,(199131/1000000)⟩, ⟨areaIndex (0,2,7),true,(212433/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(3827/20000)⟩, ⟨areaIndex (3,5,8),true,(42711/200000)⟩, ⟨areaIndex (0,8,9),true,(67081/500000)⟩,
   ⟨areaIndex (0,1,7),true,(201833/1000000)⟩, ⟨areaIndex (5,7,9),true,(584/3125)⟩, ⟨areaIndex (4,7,9),true,(24421/125000)⟩,
   ⟨areaIndex (0,2,3),true,(248267/500000)⟩, ⟨areaIndex (2,5,8),true,(135297/1000000)⟩, ⟨areaIndex (0,2,4),true,(265091/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 77,[34, 226, 33, 237, 70, 48, 162],⟨areaIndex (1,4,8),true,(17893/100000)⟩⟩, .regular ⟨.polynomial 78,[45, 222, 233, 16, 22, 69, 163],⟨areaIndex (4,7,8),true,(20693/200000)⟩⟩,
   .regular ⟨.polynomial 79,[46, 67, 75, 65, 244, 49, 28],⟨areaIndex (3,4,7),true,(264091/1000000)⟩⟩, .regular ⟨.polynomial 80,[46, 68, 75, 66, 245, 6, 29],⟨areaIndex (3,5,7),true,(265111/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 261, 250],⟨areaIndex (0,1,9),true,(387833/1000000)⟩⟩, .regular ⟨.polynomial 32,[22, 257, 247],⟨areaIndex (1,2,3),true,(333663/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[29, 216, 48],⟨areaIndex (1,2,9),true,(941/8000)⟩⟩, .regular ⟨.polynomial 82,[6, 74, 5],⟨areaIndex (1,4,7),true,(432157/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[218, 254, 16],⟨areaIndex (1,4,7),false,(151283/250000)⟩⟩, .regular ⟨.polynomial 84,[8, 219, 56],⟨areaIndex (1,8,9),false,(15621/31250)⟩⟩,
   .regular ⟨.polynomial 84,[9, 76, 57],⟨areaIndex (1,4,9),true,(148757/200000)⟩⟩, .regular ⟨.polynomial 85,[62, 77, 14],⟨areaIndex (1,5,9),true,(774177/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(774177/1000000)⟩, ⟨areaIndex (1,4,9),true,(148757/200000)⟩, ⟨areaIndex (1,8,9),false,(15621/31250)⟩,
   ⟨areaIndex (1,4,7),false,(151283/250000)⟩, ⟨areaIndex (1,4,7),true,(432157/1000000)⟩, ⟨areaIndex (1,2,9),true,(941/8000)⟩,
   ⟨areaIndex (1,2,3),true,(333663/1000000)⟩, ⟨areaIndex (0,1,9),true,(387833/1000000)⟩, ⟨areaIndex (3,5,7),true,(265111/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(264091/1000000)⟩, ⟨areaIndex (4,7,8),true,(20693/200000)⟩, ⟨areaIndex (1,4,8),true,(17893/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 86,[174, 254, 8],⟨areaIndex (2,5,7),false,(548889/1000000)⟩⟩, .regular ⟨.polynomial 34,[255, 28, 81],⟨areaIndex (2,3,8),true,(16559/50000)⟩⟩,
   .regular ⟨.polynomial 35,[251, 29, 12],⟨areaIndex (2,4,7),true,(305457/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 30, 236],⟨areaIndex (2,5,7),true,(337289/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[31, 38, 81],⟨areaIndex (2,8,9),true,(159553/500000)⟩⟩, .regular ⟨.polynomial 40,[11],⟨areaIndex (1,2,5),true,(333663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[235, 40, 275, 20, 283, 4, 81],⟨areaIndex (3,7,8),true,(6697/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[235, 67, 19, 284, 25, 271, 11],⟨areaIndex (1,7,8),true,(32431/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[236, 68, 20, 285, 15, 271, 9],⟨areaIndex (1,8,9),true,(362367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[237, 69, 21, 286, 278, 250, 29],⟨areaIndex (7,8,9),true,(5229/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[13, 20, 2, 21, 273, 253, 251],⟨areaIndex (3,8,9),true,(62401/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,5, false⟩,[233, 31, 269, 15, 43, 232],⟨areaIndex (1,5,7),false,(68967/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(68967/100000)⟩, ⟨areaIndex (3,8,9),true,(62401/500000)⟩, ⟨areaIndex (7,8,9),true,(5229/50000)⟩,
   ⟨areaIndex (1,8,9),true,(362367/1000000)⟩, ⟨areaIndex (1,7,8),true,(32431/200000)⟩, ⟨areaIndex (3,7,8),true,(6697/50000)⟩,
   ⟨areaIndex (1,2,5),true,(333663/1000000)⟩, ⟨areaIndex (2,8,9),true,(159553/500000)⟩, ⟨areaIndex (2,5,7),true,(337289/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(305457/1000000)⟩, ⟨areaIndex (2,3,8),true,(16559/50000)⟩, ⟨areaIndex (2,5,7),false,(548889/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[234, 71, 3, 23, 47, 230],⟨areaIndex (2,4,8),false,(42239/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[235, 72, 4, 24, 235],⟨areaIndex (4,8,9),false,(352203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[236, 73, 5, 25, 235, 251],⟨areaIndex (5,8,9),false,(34541/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[3, 248, 7, 78, 9, 14],⟨areaIndex (2,5,8),false,(12033/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 249, 8, 79, 17, 253, 36],⟨areaIndex (4,8,9),true,(215291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[238, 32, 8, 80, 238],⟨areaIndex (1,5,8),false,(209117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,1,5, false⟩,[20, 8, 276, 10, 0, 239],⟨areaIndex (1,5,7),false,(166397/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,4, false⟩,[21, 9, 277, 11, 54, 6, 237],⟨areaIndex (2,4,7),false,(460857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,5, false⟩,[22, 10, 278, 12, 14, 4, 236],⟨areaIndex (2,5,7),false,(129641/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[23, 11, 279, 13, 22, 4],⟨areaIndex (4,7,9),true,(12229/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[242, 31, 19, 276, 274, 76],⟨areaIndex (2,7,9),true,(109457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[197, 31, 19, 277, 29, 17],⟨areaIndex (1,2,7),true,(39573/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(39573/250000)⟩, ⟨areaIndex (2,7,9),true,(109457/1000000)⟩, ⟨areaIndex (4,7,9),true,(12229/62500)⟩,
   ⟨areaIndex (2,5,7),false,(129641/250000)⟩, ⟨areaIndex (2,4,7),false,(460857/1000000)⟩, ⟨areaIndex (1,5,7),false,(166397/250000)⟩,
   ⟨areaIndex (1,5,8),false,(209117/500000)⟩, ⟨areaIndex (4,8,9),true,(215291/1000000)⟩, ⟨areaIndex (2,5,8),false,(12033/40000)⟩,
   ⟨areaIndex (5,8,9),false,(34541/100000)⟩, ⟨areaIndex (4,8,9),false,(352203/1000000)⟩, ⟨areaIndex (2,4,8),false,(42239/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[198, 32, 20, 278, 198],⟨areaIndex (3,5,7),false,(476711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[5, 35, 52, 274, 55, 301, 73],⟨areaIndex (0,5,8),true,(173909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[244, 4, 3, 23, 308, 62, 33],⟨areaIndex (0,1,7),true,(207791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[245, 10, 22, 276, 21, 289, 27],⟨areaIndex (1,5,8),true,(48983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 261, 55, 50, 84, 272, 37],⟨areaIndex (3,4,8),true,(252709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[8, 262, 56, 51, 83, 266, 7],⟨areaIndex (4,8,9),true,(230099/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 40],⟨areaIndex (2,3,4),true,(148851/200000)⟩⟩, .regular ⟨.polynomial 45,[24, 264],⟨areaIndex (2,3,5),true,(73379/100000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 22],⟨areaIndex (2,4,9),true,(142979/200000)⟩⟩, .regular ⟨.polynomial 47,[266, 23],⟨areaIndex (2,5,9),true,(70443/100000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 303, 292],⟨areaIndex (0,1,9),true,(393791/1000000)⟩⟩, .regular ⟨.polynomial 88,[49, 304, 12],⟨areaIndex (0,2,9),true,(41489/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(41489/100000)⟩, ⟨areaIndex (0,1,9),true,(393791/1000000)⟩, ⟨areaIndex (2,5,9),true,(70443/100000)⟩,
   ⟨areaIndex (2,4,9),true,(142979/200000)⟩, ⟨areaIndex (2,3,5),true,(73379/100000)⟩, ⟨areaIndex (2,3,4),true,(148851/200000)⟩,
   ⟨areaIndex (4,8,9),true,(230099/1000000)⟩, ⟨areaIndex (3,4,8),true,(252709/1000000)⟩, ⟨areaIndex (1,5,8),true,(48983/200000)⟩,
   ⟨areaIndex (0,1,7),true,(207791/1000000)⟩, ⟨areaIndex (0,5,8),true,(173909/1000000)⟩, ⟨areaIndex (3,5,7),false,(476711/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 51,[313, 10, 52],⟨areaIndex (0,3,5),true,(30029/62500)⟩⟩, .regular ⟨.polynomial 52,[49, 54, 7],⟨areaIndex (0,4,9),true,(516241/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 55, 53],⟨areaIndex (0,5,9),true,(499421/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 303, 293],⟨areaIndex (1,2,3),true,(86073/250000)⟩⟩,
   .regular ⟨.polynomial 90,[53, 12, 56],⟨areaIndex (1,3,5),true,(657601/1000000)⟩⟩, .regular ⟨.polynomial 91,[52, 32, 11],⟨areaIndex (1,4,9),true,(192849/250000)⟩⟩,
   .regular ⟨.polynomial 91,[264, 33, 12],⟨areaIndex (1,4,8),false,(150517/500000)⟩⟩, .regular ⟨.polynomial 91,[265, 54, 13],⟨areaIndex (1,8,9),false,(484471/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 36, 277],⟨areaIndex (1,5,7),true,(50007/100000)⟩⟩, .regular ⟨.polynomial 92,[17, 36, 60],⟨areaIndex (1,5,9),true,(99829/125000)⟩⟩,
   .regular ⟨.polynomial 93,[2, 304, 36],⟨areaIndex (1,7,8),false,(286891/1000000)⟩⟩, .regular ⟨.polynomial 98,[267, 296, 18],⟨areaIndex (2,3,8),false,(515459/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(515459/1000000)⟩, ⟨areaIndex (1,7,8),false,(286891/1000000)⟩, ⟨areaIndex (1,5,9),true,(99829/125000)⟩,
   ⟨areaIndex (1,5,7),true,(50007/100000)⟩, ⟨areaIndex (1,8,9),false,(484471/1000000)⟩, ⟨areaIndex (1,4,8),false,(150517/500000)⟩,
   ⟨areaIndex (1,4,9),true,(192849/250000)⟩, ⟨areaIndex (1,3,5),true,(657601/1000000)⟩, ⟨areaIndex (1,2,3),true,(86073/250000)⟩,
   ⟨areaIndex (0,5,9),true,(499421/1000000)⟩, ⟨areaIndex (0,4,9),true,(516241/1000000)⟩, ⟨areaIndex (0,3,5),true,(30029/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 57,[266, 297, 18],⟨areaIndex (2,8,9),false,(119709/250000)⟩⟩, .regular ⟨.polynomial 59,[76, 26, 39],⟨areaIndex (2,8,9),true,(323029/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[330, 8, 15, 312, 271],⟨areaIndex (0,1,4),true,(116959/1000000)⟩⟩, .regular ⟨.polynomial 61,[11, 84, 45, 20, 225],⟨areaIndex (1,2,4),true,(319003/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[306, 19, 304, 49, 272],⟨areaIndex (2,7,9),true,(11019/100000)⟩⟩, .regular ⟨.polynomial 99,[1, 291, 315, 302, 10],⟨areaIndex (2,4,5),true,(32863/250000)⟩⟩,
   .regular ⟨.polynomial 64,[334, 20, 15, 48, 275],⟨areaIndex (0,2,5),true,(238849/1000000)⟩⟩, .regular ⟨.polynomial 65,[319, 51, 10, 309, 30],⟨areaIndex (1,2,7),true,(163357/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[11, 46, 314, 289, 9],⟨areaIndex (5,7,9),true,(212437/1000000)⟩⟩, .regular ⟨.polynomial 94,[29, 47, 48, 290, 42],⟨areaIndex (1,7,8),true,(85859/500000)⟩⟩,
   .regular ⟨.polynomial 94,[30, 48, 49, 291, 11],⟨areaIndex (5,8,9),true,(41349/200000)⟩⟩, .regular ⟨.polynomial 101,[308, 0, 9, 297, 45],⟨areaIndex (2,5,8),true,(8743/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(8743/62500)⟩, ⟨areaIndex (5,8,9),true,(41349/200000)⟩, ⟨areaIndex (1,7,8),true,(85859/500000)⟩,
   ⟨areaIndex (5,7,9),true,(212437/1000000)⟩, ⟨areaIndex (1,2,7),true,(163357/1000000)⟩, ⟨areaIndex (0,2,5),true,(238849/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(32863/250000)⟩, ⟨areaIndex (2,7,9),true,(11019/100000)⟩, ⟨areaIndex (1,2,4),true,(319003/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(116959/1000000)⟩, ⟨areaIndex (2,8,9),true,(323029/1000000)⟩, ⟨areaIndex (2,8,9),false,(119709/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 95,[0, 50, 10, 293, 45],⟨areaIndex (2,7,8),true,(129327/1000000)⟩⟩, .regular ⟨.polynomial 96,[28, 341, 23, 55, 25, 323, 282],⟨areaIndex (0,2,4),true,(145543/500000)⟩⟩,
   .regular ⟨.polynomial 70,[8, 53, 300, 67, 311, 16, 284],⟨areaIndex (2,5,8),true,(3717/25000)⟩⟩, .regular ⟨.polynomial 71,[12, 315, 25, 23, 28, 32, 285],⟨areaIndex (0,2,3),true,(539111/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[74, 316, 54, 33, 34, 318, 16],⟨areaIndex (4,7,9),true,(211181/1000000)⟩⟩, .regular ⟨.polynomial 15,[323, 3, 334, 13, 30, 62, 283],⟨areaIndex (0,1,7),true,(110373/500000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 315, 299, 35, 59, 12, 46],⟨areaIndex (3,5,8),true,(60473/250000)⟩⟩, .regular ⟨.polynomial 20,[300, 34, 57, 13, 10, 316, 47],⟨areaIndex (5,8,9),true,(216963/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[17, 15, 30, 12, 33, 65, 290],⟨areaIndex (0,2,7),true,(24343/100000)⟩⟩, .regular ⟨.polynomial 75,[18, 58, 27, 346, 34, 40, 295],⟨areaIndex (1,3,8),true,(218147/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[6, 308, 33, 319, 15, 41, 244],⟨areaIndex (0,4,8),true,(171091/1000000)⟩⟩, .regular ⟨.polynomial 77,[31, 309, 30, 320, 65, 42, 245],⟨areaIndex (1,4,8),true,(39139/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(39139/200000)⟩, ⟨areaIndex (0,4,8),true,(171091/1000000)⟩, ⟨areaIndex (1,3,8),true,(218147/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(24343/100000)⟩, ⟨areaIndex (5,8,9),true,(216963/1000000)⟩, ⟨areaIndex (3,5,8),true,(60473/250000)⟩,
   ⟨areaIndex (0,1,7),true,(110373/500000)⟩, ⟨areaIndex (4,7,9),true,(211181/1000000)⟩, ⟨areaIndex (0,2,3),true,(539111/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(3717/25000)⟩, ⟨areaIndex (0,2,4),true,(145543/500000)⟩, ⟨areaIndex (2,7,8),true,(129327/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 78,[41, 305, 316, 11, 18, 65, 246],⟨areaIndex (4,7,8),true,(21797/200000)⟩⟩, .regular ⟨.polynomial 79,[42, 63, 70, 62, 327, 43, 24],⟨areaIndex (3,4,7),true,(286851/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[42, 64, 70, 63, 328, 6, 25],⟨areaIndex (3,5,7),true,(290311/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 344, 333],⟨areaIndex (0,1,9),true,(203373/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 340, 330],⟨areaIndex (1,2,3),true,(349357/1000000)⟩⟩, .regular ⟨.polynomial 82,[5, 19, 4],⟨areaIndex (1,4,7),true,(238199/500000)⟩⟩,
   .regular ⟨.polynomial 83,[300, 336, 13],⟨areaIndex (1,4,7),false,(589319/1000000)⟩⟩, .regular ⟨.polynomial 84,[7, 301, 49],⟨areaIndex (1,8,9),false,(233853/500000)⟩⟩,
   .regular ⟨.polynomial 84,[8, 71, 50],⟨areaIndex (1,4,9),true,(788161/1000000)⟩⟩, .regular ⟨.polynomial 85,[53, 72, 13],⟨areaIndex (1,5,9),true,(164849/200000)⟩⟩,
   .regular ⟨.polynomial 34,[336, 21, 75],⟨areaIndex (2,3,8),true,(356267/1000000)⟩⟩, .regular ⟨.polynomial 35,[332, 22, 10],⟨areaIndex (2,4,7),true,(20707/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(20707/62500)⟩, ⟨areaIndex (2,3,8),true,(356267/1000000)⟩, ⟨areaIndex (1,5,9),true,(164849/200000)⟩,
   ⟨areaIndex (1,4,9),true,(788161/1000000)⟩, ⟨areaIndex (1,8,9),false,(233853/500000)⟩, ⟨areaIndex (1,4,7),false,(589319/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(238199/500000)⟩, ⟨areaIndex (1,2,3),true,(349357/1000000)⟩, ⟨areaIndex (0,1,9),true,(203373/500000)⟩,
   ⟨areaIndex (3,5,7),true,(290311/1000000)⟩, ⟨areaIndex (3,4,7),true,(286851/1000000)⟩, ⟨areaIndex (4,7,8),true,(21797/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[21, 23, 317],⟨areaIndex (2,5,7),true,(371007/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 32, 75],⟨areaIndex (2,8,9),true,(344097/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9],⟨areaIndex (1,2,5),true,(349357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[316, 34, 356, 18, 364, 4, 76],⟨areaIndex (3,7,8),true,(69717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[316, 59, 17, 365, 22, 352, 10],⟨areaIndex (1,7,8),true,(175641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[317, 60, 18, 366, 13, 352, 8],⟨areaIndex (1,8,9),true,(93967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[318, 61, 19, 367, 359, 331, 25],⟨areaIndex (7,8,9),true,(106369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[12, 18, 2, 19, 354, 334, 332],⟨areaIndex (3,8,9),true,(127397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[314, 62, 2, 20, 314],⟨areaIndex (1,4,8),false,(287533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[315, 63, 3, 21, 41, 311],⟨areaIndex (2,4,8),false,(43979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[316, 64, 4, 22, 316],⟨areaIndex (4,8,9),false,(321937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, false⟩,[317, 65, 5, 23, 316, 332],⟨areaIndex (5,8,9),false,(155541/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(155541/500000)⟩, ⟨areaIndex (4,8,9),false,(321937/1000000)⟩, ⟨areaIndex (2,4,8),false,(43979/250000)⟩,
   ⟨areaIndex (1,4,8),false,(287533/1000000)⟩, ⟨areaIndex (3,8,9),true,(127397/1000000)⟩, ⟨areaIndex (7,8,9),true,(106369/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(93967/250000)⟩, ⟨areaIndex (1,7,8),true,(175641/1000000)⟩, ⟨areaIndex (3,7,8),true,(69717/500000)⟩,
   ⟨areaIndex (1,2,5),true,(349357/1000000)⟩, ⟨areaIndex (2,8,9),true,(344097/1000000)⟩, ⟨areaIndex (2,5,7),true,(371007/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[77, 329, 7, 68, 9, 75],⟨areaIndex (2,5,8),false,(5209/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[78, 330, 8, 69, 16, 334, 32],⟨areaIndex (4,8,9),true,(116809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[319, 30, 8, 70, 319],⟨areaIndex (1,5,8),false,(4739/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,4, false⟩,[19, 8, 357, 10, 6, 321],⟨areaIndex (1,4,7),false,(284901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,1,5, false⟩,[20, 9, 358, 11, 1, 321],⟨areaIndex (1,5,7),false,(633023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,4, false⟩,[21, 10, 359, 12, 49, 7, 319],⟨areaIndex (2,4,7),false,(105631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,5, false⟩,[22, 11, 360, 13, 15, 5, 318],⟨areaIndex (2,5,7),false,(477439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,8, true⟩,[23, 12, 361, 14, 31, 8],⟨areaIndex (4,7,8),false,(140199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[24, 13, 362, 15, 23, 6],⟨areaIndex (4,7,9),true,(112851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[325, 31, 21, 359, 357, 72],⟨areaIndex (2,7,9),true,(56491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[326, 77, 355, 23, 280, 350],⟨areaIndex (3,5,8),false,(395349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[281, 32, 22, 361, 30, 20],⟨areaIndex (1,2,7),true,(7149/40000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(7149/40000)⟩, ⟨areaIndex (3,5,8),false,(395349/1000000)⟩, ⟨areaIndex (2,7,9),true,(56491/500000)⟩,
   ⟨areaIndex (4,7,9),true,(112851/500000)⟩, ⟨areaIndex (4,7,8),false,(140199/1000000)⟩, ⟨areaIndex (2,5,7),false,(477439/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(105631/250000)⟩, ⟨areaIndex (1,5,7),false,(633023/1000000)⟩, ⟨areaIndex (1,4,7),false,(284901/500000)⟩,
   ⟨areaIndex (1,5,8),false,(4739/12500)⟩, ⟨areaIndex (4,8,9),true,(116809/500000)⟩, ⟨areaIndex (2,5,8),false,(5209/20000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[60, 20, 47, 362, 54, 352, 346],⟨areaIndex (4,5,7),true,(103401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[7, 36, 48, 358, 76, 4],⟨areaIndex (4,8,9),true,(58519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[328, 0, 24, 359, 23, 372, 28],⟨areaIndex (1,5,8),true,(260623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[8, 344, 50, 48, 78, 348, 6],⟨areaIndex (4,8,9),true,(255463/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 39],⟨areaIndex (2,3,4),true,(755269/1000000)⟩⟩, .regular ⟨.polynomial 46,[40, 22],⟨areaIndex (2,4,9),true,(180551/250000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 378, 368],⟨areaIndex (1,2,3),true,(14589/40000)⟩⟩, .regular ⟨.polynomial 90,[45, 4, 48],⟨areaIndex (1,3,5),true,(360331/500000)⟩⟩,
   .regular ⟨.polynomial 102,[44, 27, 43],⟨areaIndex (1,4,7),true,(480321/1000000)⟩⟩, .regular ⟨.polynomial 0,[339, 0, 375],⟨areaIndex (4,7,9),false,(320179/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[46, 28, 6],⟨areaIndex (1,4,9),true,(413513/500000)⟩⟩, .regular ⟨.polynomial 91,[341, 29, 7],⟨areaIndex (1,4,8),false,(262169/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(262169/1000000)⟩, ⟨areaIndex (1,4,9),true,(413513/500000)⟩, ⟨areaIndex (4,7,9),false,(320179/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(480321/1000000)⟩, ⟨areaIndex (1,3,5),true,(360331/500000)⟩, ⟨areaIndex (1,2,3),true,(14589/40000)⟩,
   ⟨areaIndex (2,4,9),true,(180551/250000)⟩, ⟨areaIndex (2,3,4),true,(755269/1000000)⟩, ⟨areaIndex (4,8,9),true,(255463/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(260623/1000000)⟩, ⟨areaIndex (4,8,9),true,(58519/250000)⟩, ⟨areaIndex (4,5,7),true,(103401/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 91,[342, 48, 8],⟨areaIndex (1,8,9),false,(221171/500000)⟩⟩, .regular ⟨.polynomial 55,[10, 32, 354],⟨areaIndex (1,5,7),true,(33079/62500)⟩⟩,
   .regular ⟨.polynomial 92,[11, 32, 54],⟨areaIndex (1,5,9),true,(426727/500000)⟩⟩, .regular ⟨.polynomial 93,[2, 381, 32],⟨areaIndex (1,7,8),false,(242973/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[63, 18, 33],⟨areaIndex (2,8,9),true,(174339/500000)⟩⟩, .regular ⟨.polynomial 61,[10, 71, 38, 12, 299],⟨areaIndex (1,2,4),true,(343773/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 364, 388, 375, 6],⟨areaIndex (2,4,5),true,(79863/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 15, 8, 376, 345],⟨areaIndex (1,4,8),true,(205421/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[11, 37, 386, 55, 10],⟨areaIndex (1,7,8),true,(95613/500000)⟩⟩, .regular ⟨.polynomial 100,[7, 38, 387, 362, 5],⟨areaIndex (5,7,9),true,(133649/500000)⟩⟩,
   .regular ⟨.polynomial 104,[2, 363, 1, 368, 26],⟨areaIndex (1,5,8),true,(32889/125000)⟩⟩, .regular ⟨.polynomial 94,[0, 40, 41, 364, 35],⟨areaIndex (1,7,8),true,(101167/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(101167/500000)⟩, ⟨areaIndex (1,5,8),true,(32889/125000)⟩, ⟨areaIndex (5,7,9),true,(133649/500000)⟩,
   ⟨areaIndex (1,7,8),true,(95613/500000)⟩, ⟨areaIndex (1,4,8),true,(205421/1000000)⟩, ⟨areaIndex (2,4,5),true,(79863/500000)⟩,
   ⟨areaIndex (1,2,4),true,(343773/1000000)⟩, ⟨areaIndex (2,8,9),true,(174339/500000)⟩, ⟨areaIndex (1,7,8),false,(242973/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(426727/500000)⟩, ⟨areaIndex (1,5,7),true,(33079/62500)⟩, ⟨areaIndex (1,8,9),false,(221171/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 94,[1, 41, 42, 365, 8],⟨areaIndex (5,8,9),true,(64763/250000)⟩⟩, .regular ⟨.polynomial 101,[382, 0, 8, 371, 38],⟨areaIndex (2,5,8),true,(87779/500000)⟩⟩,
   .regular ⟨.polynomial 95,[0, 43, 9, 367, 38],⟨areaIndex (2,7,8),true,(41067/250000)⟩⟩, .regular ⟨.polynomial 18,[2, 9, 45, 8, 12, 384, 353],⟨areaIndex (1,5,8),true,(35611/125000)⟩⟩,
   .regular ⟨.polynomial 20,[369, 22, 45, 9, 6, 385, 40],⟨areaIndex (2,4,7),true,(350433/1000000)⟩⟩, .regular ⟨.polynomial 105,[370, 24, 2, 381, 3, 63, 34],⟨areaIndex (3,4,8),true,(284593/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[23, 376, 22, 387, 51, 0, 312],⟨areaIndex (1,4,8),true,(22091/100000)⟩⟩, .regular ⟨.polynomial 106,[0, 9, 49, 30, 20, 372, 38],⟨areaIndex (4,8,9),true,(138089/500000)⟩⟩,
   .regular ⟨.polynomial 107,[25, 373, 394, 4, 404, 6, 33],⟨areaIndex (1,2,7),true,(194109/1000000)⟩⟩, .regular ⟨.polynomial 108,[15, 50, 4, 51, 0, 1, 41],⟨areaIndex (2,8,9),true,(389419/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[29, 9, 386, 0, 15, 50, 316],⟨areaIndex (4,8,9),true,(278079/1000000)⟩⟩, .regular ⟨.polynomial 84,[4, 365, 0],⟨areaIndex (1,8,9),false,(394511/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(394511/1000000)⟩, ⟨areaIndex (4,8,9),true,(278079/1000000)⟩, ⟨areaIndex (2,8,9),true,(389419/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(194109/1000000)⟩, ⟨areaIndex (4,8,9),true,(138089/500000)⟩, ⟨areaIndex (1,4,8),true,(22091/100000)⟩,
   ⟨areaIndex (3,4,8),true,(284593/1000000)⟩, ⟨areaIndex (2,4,7),true,(350433/1000000)⟩, ⟨areaIndex (1,5,8),true,(35611/125000)⟩,
   ⟨areaIndex (2,7,8),true,(41067/250000)⟩, ⟨areaIndex (2,5,8),true,(87779/500000)⟩, ⟨areaIndex (5,8,9),true,(64763/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 110,[402, 0, 53],⟨areaIndex (1,7,8),false,(97571/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(97571/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 13) (u := 0)
    (index := areaIndex (1,7,8)) (low := (101167/500000))
    (high := (97571/500000)) hb31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmmpmStage0
