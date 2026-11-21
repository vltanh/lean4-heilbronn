module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmmmStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3521540333/4000000000)⟩, ⟨areaIndex (2,5,7),false,(169136384147/250000000000)⟩, ⟨areaIndex (2,4,9),false,(3207738083/4000000000)⟩,
   ⟨areaIndex (2,4,7),false,(152086426397/250000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩, ⟨areaIndex (2,3,4),false,(430583717/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(15551209/16000000)⟩, ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,3,9),false,(1037834203/2000000000)⟩,
   ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩, ⟨areaIndex (0,5,9),false,(873189/1000000)⟩, ⟨areaIndex (0,4,9),false,(85195077/100000000)⟩,
   ⟨areaIndex (0,3,9),false,(580769/1000000)⟩, ⟨areaIndex (0,3,5),false,(873189/1000000)⟩, ⟨areaIndex (0,3,4),false,(1644183369/2000000000)⟩,
   ⟨areaIndex (0,2,3),false,(2710837791/3125000000)⟩, ⟨areaIndex (0,1,9),false,(69090729511/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(213/2000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(213/2000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(303299/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(193743810561/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(2808292007/12500000000)⟩, ⟨areaIndex (0,1,9),true,(124413054521/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(213/2000)⟩,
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478881467/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1037834203/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1644183369/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (193743810561/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2808292007/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (124413054521/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (355816631/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 8 1 2 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 9 2 4 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 0 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 3 4 5 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 3 4 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 3 5 7 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 0 5 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 1 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 4 3 5 7 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 4 5 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 2 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 9 0 1 3 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 7 0 4 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 7 2 3 4 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 0 2 4 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 1 2 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 0 4 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 2 3 4 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 8 2 4 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 8 9 2 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,4,8,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,5,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,3,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,4,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,7,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,5,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,8,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,4,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 5 0 2 4 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 8 1 2 3 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 8 9 2 3 5 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,4,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,5,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,5,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,7,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (2,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,4,9) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (1,8,9) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 4 9 0 1 2 3

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,5,8,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,4,8,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (0,3,5) 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (0,5,9) 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (1,4,9) 8

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .fan (2,8,9) 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 1 4 5 7 8 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 4 8 0 2 3 5

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 8 9 0 1 2 5

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 8 9 0 1 3 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (1,2,4,9)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (1,4,7,8)

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (1,4,7,9)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (2,5,7,9)

def clause99 : Clause := [(relation99.index facts true).getD []]

def terms100 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause100 : Clause := [(terms100.index facts).getD []]

theorem clause100_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause100).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms100 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms100,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms101 : SignedPoly := [((1),[(0,2,5),(0,2,8)]), ((-1023/1000),[(0,2,5)]), ((-1023/1000),[(0,5,8)])]

def clause101 : Clause := [(terms101.index facts).getD []]

theorem clause101_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause101).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms101 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 8) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms101,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation102 : Relation := .fan (0,3,9) 7

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .fan (0,4,7) 8

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .fan (1,5,9) 7

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .fan (2,4,7) 8

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .fan (2,5,7) 8

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .fan (2,5,9) 7

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨8,0,1,5,9⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .six 0 4 1 2 7 9

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .six 0 5 2 4 7 8

def clause140 : Clause := [(relation140.index facts true).getD []]

def relation141 : Relation := .six 0 7 1 4 8 9

def clause141 : Clause := [(relation141.index facts false).getD []]

def relation142 : Relation := .six 0 7 1 5 8 9

def clause142 : Clause := [(relation142.index facts false).getD []]

def relation143 : Relation := .six 0 7 2 3 4 5

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .six 0 7 2 4 5 8

def clause144 : Clause := [(relation144.index facts false).getD []]

def relation145 : Relation := .six 0 8 1 2 3 5

def clause145 : Clause := [(relation145.index facts false).getD []]

def relation146 : Relation := .six 0 8 1 2 5 7

def clause146 : Clause := [(relation146.index facts true).getD []]

def relation147 : Relation := .six 1 3 0 5 7 9

def clause147 : Clause := [(relation147.index facts true).getD []]

def relation148 : Relation := .six 1 5 0 2 4 7

def clause148 : Clause := [(relation148.index facts false).getD []]

def relation149 : Relation := .six 2 3 0 1 4 9

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .six 2 3 0 4 7 8

def clause150 : Clause := [(relation150.index facts false).getD []]

def relation151 : Relation := .six 2 4 0 5 7 8

def clause151 : Clause := [(relation151.index facts false).getD []]

def relation152 : Relation := .six 2 4 0 5 7 9

def clause152 : Clause := [(relation152.index facts true).getD []]

def relation153 : Relation := .six 2 4 3 5 7 9

def clause153 : Clause := [(relation153.index facts false).getD []]

def relation154 : Relation := .six 2 7 4 5 8 9

def clause154 : Clause := [(relation154.index facts true).getD []]

def relation155 : Relation := .six 2 8 0 3 5 9

def clause155 : Clause := [(relation155.index facts false).getD []]

def relation156 : Relation := .six 2 8 0 4 7 9

def clause156 : Clause := [(relation156.index facts true).getD []]

def relation157 : Relation := .six 2 8 0 5 7 9

def clause157 : Clause := [(relation157.index facts true).getD []]

def relation158 : Relation := .six 2 8 1 3 5 9

def clause158 : Clause := [(relation158.index facts false).getD []]

def relation159 : Relation := .six 2 8 3 4 7 9

def clause159 : Clause := [(relation159.index facts false).getD []]

def relation160 : Relation := .six 3 4 2 5 7 8

def clause160 : Clause := [(relation160.index facts false).getD []]

def relation161 : Relation := .six 3 4 2 7 8 9

def clause161 : Clause := [(relation161.index facts false).getD []]

def relation162 : Relation := .six 3 7 0 1 2 8

def clause162 : Clause := [(relation162.index facts true).getD []]

def relation163 : Relation := .six 4 7 0 1 2 3

def clause163 : Clause := [(relation163.index facts false).getD []]

def relation164 : Relation := .six 4 7 0 2 8 9

def clause164 : Clause := [(relation164.index facts false).getD []]

def relation165 : Relation := .six 4 8 0 1 2 9

def clause165 : Clause := [(relation165.index facts false).getD []]

def relation166 : Relation := .six 4 8 0 1 5 7

def clause166 : Clause := [(relation166.index facts false).getD []]

def relation167 : Relation := .six 4 8 0 2 3 7

def clause167 : Clause := [(relation167.index facts false).getD []]

def relation168 : Relation := .six 4 8 0 2 5 7

def clause168 : Clause := [(relation168.index facts false).getD []]

def relation169 : Relation := .six 4 8 0 5 7 9

def clause169 : Clause := [(relation169.index facts false).getD []]

def relation170 : Relation := .six 4 8 1 2 3 7

def clause170 : Clause := [(relation170.index facts false).getD []]

def relation171 : Relation := .six 4 8 1 2 5 7

def clause171 : Clause := [(relation171.index facts false).getD []]

def relation172 : Relation := .six 4 8 1 2 5 9

def clause172 : Clause := [(relation172.index facts false).getD []]

def relation173 : Relation := .six 4 8 1 2 7 9

def clause173 : Clause := [(relation173.index facts false).getD []]

def relation174 : Relation := .six 4 9 0 1 2 5

def clause174 : Clause := [(relation174.index facts false).getD []]

def relation175 : Relation := .six 4 9 0 5 7 8

def clause175 : Clause := [(relation175.index facts true).getD []]

def relation176 : Relation := .six 4 9 1 2 5 7

def clause176 : Clause := [(relation176.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161, clause162, clause163, clause164, clause165, clause166, clause167, clause168, clause169, clause170, clause171, clause172, clause173, clause174, clause175, clause176]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   clause100_holds S hs,
   clause101_holds S hs,
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation161 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation162 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation163 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation164 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation165 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation166 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation167 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation168 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation169 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation170 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation171 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation172 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation173 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation174 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation175 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation176 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 56, 21],⟨areaIndex (0,4,7),false,(665951/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 57, 19],⟨areaIndex (0,5,7),false,(687189/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 38, 32],⟨areaIndex (2,3,8),false,(21099/31250)⟩⟩, .regular ⟨.polynomial 3,[5, 39, 23],⟨areaIndex (2,8,9),false,(123187/200000)⟩⟩,
   .regular ⟨.polynomial 4,[74, 61, 71, 66, 20],⟨areaIndex (0,2,5),true,(23899/200000)⟩⟩, .regular ⟨.polynomial 5,[75, 48, 68, 59, 20],⟨areaIndex (1,2,4),true,(7333/50000)⟩⟩,
   .regular ⟨.polynomial 6,[76, 48, 1, 60, 21],⟨areaIndex (1,2,5),true,(22567/200000)⟩⟩, .regular ⟨.polynomial 7,[61, 44, 1, 48, 12],⟨areaIndex (1,2,7),true,(26557/250000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 43, 47, 45, 13],⟨areaIndex (2,7,9),true,(105077/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 41, 45, 43, 11],⟨areaIndex (2,5,8),true,(23507/200000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 51, 60, 52, 19],⟨areaIndex (3,5,7),true,(181841/1000000)⟩⟩, .regular ⟨.polynomial 11,[74, 31, 69, 47, 13],⟨areaIndex (0,4,8),true,(13317/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(13317/125000)⟩, ⟨areaIndex (3,5,7),true,(181841/1000000)⟩, ⟨areaIndex (2,5,8),true,(23507/200000)⟩,
   ⟨areaIndex (2,7,9),true,(105077/1000000)⟩, ⟨areaIndex (1,2,7),true,(26557/250000)⟩, ⟨areaIndex (1,2,5),true,(22567/200000)⟩,
   ⟨areaIndex (1,2,4),true,(7333/50000)⟩, ⟨areaIndex (0,2,5),true,(23899/200000)⟩, ⟨areaIndex (2,8,9),false,(123187/200000)⟩,
   ⟨areaIndex (2,3,8),false,(21099/31250)⟩, ⟨areaIndex (0,5,7),false,(687189/1000000)⟩, ⟨areaIndex (0,4,7),false,(665951/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[79, 46, 69, 5, 18],⟨areaIndex (0,2,5),true,(146971/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 31, 47, 32, 14],⟨areaIndex (5,8,9),true,(27889/250000)⟩⟩,
   .regular ⟨.polynomial 14,[74, 37, 71, 43, 25],⟨areaIndex (3,5,9),true,(106213/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 32, 6, 1, 11],⟨areaIndex (5,7,9),true,(61909/500000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 74, 33, 75, 0, 4, 15],⟨areaIndex (5,8,9),true,(8107/62500)⟩⟩, .regular ⟨.polynomial 17,[11, 72, 52, 82, 69, 5, 24],⟨areaIndex (0,2,8),true,(129119/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 73, 42, 80, 54, 75, 29],⟨areaIndex (2,5,8),true,(16473/125000)⟩⟩, .regular ⟨.polynomial 19,[36, 88, 74, 69, 75, 68, 27],⟨areaIndex (0,7,8),true,(49277/500000)⟩⟩,
   .regular ⟨.polynomial 20,[44, 59, 3, 63, 43, 60, 24],⟨areaIndex (4,8,9),true,(130111/1000000)⟩⟩, .regular ⟨.polynomial 21,[43, 60, 38, 64, 0, 62, 18],⟨areaIndex (4,7,9),true,(63163/500000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 61, 39, 64, 5, 63, 19],⟨areaIndex (5,7,9),true,(126271/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 86, 78, 61, 80, 59, 25],⟨areaIndex (0,5,8),true,(76937/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(76937/500000)⟩, ⟨areaIndex (5,7,9),true,(126271/1000000)⟩, ⟨areaIndex (4,7,9),true,(63163/500000)⟩,
   ⟨areaIndex (4,8,9),true,(130111/1000000)⟩, ⟨areaIndex (0,7,8),true,(49277/500000)⟩, ⟨areaIndex (2,5,8),true,(16473/125000)⟩,
   ⟨areaIndex (0,2,8),true,(129119/1000000)⟩, ⟨areaIndex (5,8,9),true,(8107/62500)⟩, ⟨areaIndex (5,7,9),true,(61909/500000)⟩,
   ⟨areaIndex (3,5,9),true,(106213/1000000)⟩, ⟨areaIndex (5,8,9),true,(27889/250000)⟩, ⟨areaIndex (0,2,5),true,(146971/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7, 18, 68, 62, 70, 60, 26],⟨areaIndex (1,5,8),true,(141257/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 61, 44, 68, 53, 63, 28],⟨areaIndex (3,5,8),true,(75087/500000)⟩⟩,
   .regular ⟨.polynomial 26,[45, 61, 43, 64, 3, 62, 29],⟨areaIndex (5,8,9),true,(70839/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 6, 84, 63, 89, 51, 27],⟨areaIndex (0,4,8),true,(57749/500000)⟩⟩,
   .regular ⟨.polynomial 28,[97, 6, 78, 86, 94, 57, 35],⟨areaIndex (0,3,7),true,(26767/250000)⟩⟩, .regular ⟨.polynomial 29,[1, 6, 84, 54, 87, 48, 27],⟨areaIndex (4,8,9),true,(76451/500000)⟩⟩,
   .regular ⟨.polynomial 30,[73, 49, 66, 19, 70, 55, 31],⟨areaIndex (3,4,8),true,(158747/1000000)⟩⟩, .regular ⟨.polynomial 31,[94, 4, 67, 88, 13, 54, 31],⟨areaIndex (0,4,8),true,(24621/200000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 5, 68, 78, 85, 55, 32],⟨areaIndex (1,4,8),true,(6671/62500)⟩⟩, .regular ⟨.polynomial 33,[92, 50, 56, 13, 91, 52, 43],⟨areaIndex (4,7,8),true,(23579/250000)⟩⟩,
   .regular ⟨.polynomial 34,[77, 51, 63, 67, 73, 0, 36],⟨areaIndex (3,7,8),true,(20441/200000)⟩⟩, .regular ⟨.polynomial 35,[73, 52, 58, 68, 70, 54, 35],⟨areaIndex (4,7,8),true,(18877/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(18877/200000)⟩, ⟨areaIndex (3,7,8),true,(20441/200000)⟩, ⟨areaIndex (4,7,8),true,(23579/250000)⟩,
   ⟨areaIndex (1,4,8),true,(6671/62500)⟩, ⟨areaIndex (0,4,8),true,(24621/200000)⟩, ⟨areaIndex (3,4,8),true,(158747/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(76451/500000)⟩, ⟨areaIndex (0,3,7),true,(26767/250000)⟩, ⟨areaIndex (0,4,8),true,(57749/500000)⟩,
   ⟨areaIndex (5,8,9),true,(70839/500000)⟩, ⟨areaIndex (3,5,8),true,(75087/500000)⟩, ⟨areaIndex (1,5,8),true,(141257/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[79, 53, 73, 62, 77, 6, 32],⟨areaIndex (3,4,7),true,(169999/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 93, 64],⟨areaIndex (0,3,9),true,(73267/250000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 18, 2],⟨areaIndex (0,4,7),true,(79011/250000)⟩⟩, .regular ⟨.polynomial 39,[7, 50, 9],⟨areaIndex (0,8,9),false,(71993/125000)⟩⟩,
   .regular ⟨.polynomial 40,[50, 96, 17],⟨areaIndex (0,5,7),false,(326959/500000)⟩⟩, .regular ⟨.polynomial 41,[21, 97, 58],⟨areaIndex (0,8,9),true,(142277/500000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 92, 83],⟨areaIndex (1,2,3),true,(73057/250000)⟩⟩, .regular ⟨.polynomial 43,[18, 88, 62],⟨areaIndex (1,5,7),true,(327257/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[85, 77, 9],⟨areaIndex (2,3,8),true,(57641/200000)⟩⟩, .regular ⟨.polynomial 45,[81, 78, 9],⟨areaIndex (2,4,7),true,(56077/200000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 79, 65],⟨areaIndex (2,5,7),true,(39723/125000)⟩⟩, .regular ⟨.polynomial 47,[80, 38, 64],⟨areaIndex (2,8,9),true,(291077/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(291077/1000000)⟩, ⟨areaIndex (2,5,7),true,(39723/125000)⟩, ⟨areaIndex (2,4,7),true,(56077/200000)⟩,
   ⟨areaIndex (2,3,8),true,(57641/200000)⟩, ⟨areaIndex (1,5,7),true,(327257/1000000)⟩, ⟨areaIndex (1,2,3),true,(73057/250000)⟩,
   ⟨areaIndex (0,8,9),true,(142277/500000)⟩, ⟨areaIndex (0,5,7),false,(326959/500000)⟩, ⟨areaIndex (0,8,9),false,(71993/125000)⟩,
   ⟨areaIndex (0,4,7),true,(79011/250000)⟩, ⟨areaIndex (0,3,9),true,(73267/250000)⟩, ⟨areaIndex (3,4,7),true,(169999/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[5],⟨areaIndex (1,2,5),true,(73057/250000)⟩⟩, .regular ⟨.polynomial 49,[80],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[63, 24, 26, 111, 116, 100, 6],⟨areaIndex (1,7,8),true,(117949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[63, 78, 107, 22, 121, 8, 103],⟨areaIndex (1,2,7),true,(62451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[63, 30, 108, 13, 116, 99],⟨areaIndex (1,7,9),true,(18841/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[12, 72, 33, 29, 15, 38, 80],⟨areaIndex (3,8,9),true,(30861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[13, 73, 34, 30, 112, 77, 32],⟨areaIndex (4,8,9),true,(37263/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[15, 72, 111, 35, 113, 0],⟨areaIndex (4,7,9),true,(35537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[65, 97, 106, 4, 7, 6],⟨areaIndex (2,5,7),false,(612521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[65, 84, 4, 107, 122, 118, 15],⟨areaIndex (0,7,8),true,(12733/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[65, 3, 102, 25, 65],⟨areaIndex (1,8,9),false,(600449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 76, 6, 8, 110, 33, 44],⟨areaIndex (3,5,7),true,(190611/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(190611/1000000)⟩, ⟨areaIndex (1,8,9),false,(600449/1000000)⟩, ⟨areaIndex (0,7,8),true,(12733/100000)⟩,
   ⟨areaIndex (2,5,7),false,(612521/1000000)⟩, ⟨areaIndex (4,7,9),true,(35537/250000)⟩, ⟨areaIndex (4,8,9),true,(37263/200000)⟩,
   ⟨areaIndex (3,8,9),true,(30861/250000)⟩, ⟨areaIndex (1,7,9),true,(18841/200000)⟩, ⟨areaIndex (1,2,7),true,(62451/500000)⟩,
   ⟨areaIndex (1,7,8),true,(117949/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(73057/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[65, 23, 14, 101, 99, 95],⟨areaIndex (2,7,9),true,(52613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[66, 30, 97, 16, 131, 130, 129],⟨areaIndex (0,1,8),true,(106687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 2, 15, 103, 132, 131, 129],⟨areaIndex (0,1,7),true,(122749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[13, 3, 16, 104, 20, 14],⟨areaIndex (1,2,7),true,(132351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[66, 9, 16, 100, 51, 123, 121],⟨areaIndex (0,5,8),true,(43809/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[67, 10, 17, 101, 16, 113, 111],⟨areaIndex (1,5,8),true,(108891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[68, 11, 18, 102, 71, 105],⟨areaIndex (2,3,8),false,(550437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[69, 12, 19, 103, 69],⟨areaIndex (2,8,9),false,(26131/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 87, 101, 49, 111, 99, 31],⟨areaIndex (3,4,8),true,(200817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[12, 88, 102, 50, 104, 92, 13],⟨areaIndex (4,8,9),true,(24353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 87, 9, 103, 112, 44, 55],⟨areaIndex (3,5,7),true,(10983/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[3, 88, 10, 104, 106, 1],⟨areaIndex (4,7,9),true,(162723/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(162723/1000000)⟩, ⟨areaIndex (3,5,7),true,(10983/50000)⟩, ⟨areaIndex (4,8,9),true,(24353/125000)⟩,
   ⟨areaIndex (3,4,8),true,(200817/1000000)⟩, ⟨areaIndex (2,8,9),false,(26131/50000)⟩, ⟨areaIndex (2,3,8),false,(550437/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(108891/500000)⟩, ⟨areaIndex (0,5,8),true,(43809/250000)⟩, ⟨areaIndex (1,2,7),true,(132351/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122749/1000000)⟩, ⟨areaIndex (0,1,8),true,(106687/1000000)⟩, ⟨areaIndex (2,7,9),true,(52613/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[4, 89, 11, 105, 106, 45],⟨areaIndex (5,7,9),true,(76011/500000)⟩⟩, .regular ⟨.polynomial 50,[37, 90],⟨areaIndex (0,4,9),true,(138847/200000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 91],⟨areaIndex (1,4,9),true,(138847/200000)⟩⟩, .regular ⟨.polynomial 52,[40, 39],⟨areaIndex (2,3,4),true,(8793/12500)⟩⟩,
   .regular ⟨.polynomial 53,[41, 95],⟨areaIndex (2,3,5),true,(140411/200000)⟩⟩, .regular ⟨.polynomial 54,[41, 94],⟨areaIndex (2,4,9),true,(138847/200000)⟩⟩,
   .regular ⟨.polynomial 0,[89, 134, 6],⟨areaIndex (0,4,7),false,(149057/250000)⟩⟩, .regular ⟨.polynomial 55,[14, 21, 98],⟨areaIndex (0,5,7),true,(197783/500000)⟩⟩,
   .regular ⟨.polynomial 1,[90, 136, 7],⟨areaIndex (0,5,7),false,(628167/1000000)⟩⟩, .regular ⟨.polynomial 1,[91, 1, 137],⟨areaIndex (5,7,9),false,(384623/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 138, 99],⟨areaIndex (0,8,9),true,(31333/100000)⟩⟩, .regular ⟨.polynomial 57,[19, 133, 124],⟨areaIndex (1,2,3),true,(318351/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(318351/1000000)⟩, ⟨areaIndex (0,8,9),true,(31333/100000)⟩, ⟨areaIndex (5,7,9),false,(384623/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(628167/1000000)⟩, ⟨areaIndex (0,5,7),true,(197783/500000)⟩, ⟨areaIndex (0,4,7),false,(149057/250000)⟩,
   ⟨areaIndex (2,4,9),true,(138847/200000)⟩, ⟨areaIndex (2,3,5),true,(140411/200000)⟩, ⟨areaIndex (2,3,4),true,(8793/12500)⟩,
   ⟨areaIndex (1,4,9),true,(138847/200000)⟩, ⟨areaIndex (0,4,9),true,(138847/200000)⟩, ⟨areaIndex (5,7,9),true,(76011/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[18, 33, 103],⟨areaIndex (1,5,7),true,(428731/1000000)⟩⟩, .regular ⟨.polynomial 59,[87, 24, 13],⟨areaIndex (2,4,7),false,(266993/500000)⟩⟩,
   .regular ⟨.polynomial 3,[88, 122, 16],⟨areaIndex (2,8,9),false,(514111/1000000)⟩⟩, .regular ⟨.polynomial 60,[3, 125, 38, 11, 37],⟨areaIndex (1,2,4),true,(264023/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 41, 39, 129, 38],⟨areaIndex (1,2,7),true,(141503/1000000)⟩⟩, .regular ⟨.polynomial 8,[130, 11, 128, 43, 94],⟨areaIndex (2,7,9),true,(26313/250000)⟩⟩,
   .regular ⟨.polynomial 62,[158, 12, 16, 2, 97],⟨areaIndex (0,2,4),true,(28789/100000)⟩⟩, .regular ⟨.polynomial 63,[0, 122, 150, 15, 105],⟨areaIndex (2,4,5),true,(22429/200000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 22, 18, 128, 94],⟨areaIndex (0,4,8),true,(3009/20000)⟩⟩, .regular ⟨.polynomial 12,[160, 127, 150, 44, 99],⟨areaIndex (0,2,5),true,(275063/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[29, 21, 151, 113, 13],⟨areaIndex (5,8,9),true,(29031/200000)⟩⟩, .regular ⟨.polynomial 65,[10, 112, 42, 114, 13],⟨areaIndex (1,7,8),true,(126443/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(126443/1000000)⟩, ⟨areaIndex (5,8,9),true,(29031/200000)⟩, ⟨areaIndex (0,2,5),true,(275063/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3009/20000)⟩, ⟨areaIndex (2,4,5),true,(22429/200000)⟩, ⟨areaIndex (0,2,4),true,(28789/100000)⟩,
   ⟨areaIndex (2,7,9),true,(26313/250000)⟩, ⟨areaIndex (1,2,7),true,(141503/1000000)⟩, ⟨areaIndex (1,2,4),true,(264023/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(514111/1000000)⟩, ⟨areaIndex (2,4,7),false,(266993/500000)⟩, ⟨areaIndex (1,5,7),true,(428731/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[49, 113, 6, 115, 14],⟨areaIndex (2,7,8),true,(6393/62500)⟩⟩, .regular ⟨.polynomial 67,[161, 25, 153, 22, 108],⟨areaIndex (1,7,9),true,(49773/500000)⟩⟩,
   .regular ⟨.polynomial 68,[160, 26, 154, 20, 109],⟨areaIndex (2,7,9),true,(28197/250000)⟩⟩, .regular ⟨.polynomial 14,[61, 122, 156, 128, 110],⟨areaIndex (3,5,9),true,(107749/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[22, 117, 1, 30, 13],⟨areaIndex (4,7,9),true,(42081/250000)⟩⟩, .regular ⟨.polynomial 15,[135, 118, 2, 6, 14],⟨areaIndex (5,7,9),true,(31477/200000)⟩⟩,
   .regular ⟨.polynomial 16,[121, 28, 119, 161, 0, 9, 23],⟨areaIndex (5,8,9),true,(162507/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 20, 127, 165, 139, 160, 114],⟨areaIndex (2,5,8),true,(138151/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[26, 171, 30, 55, 166, 152, 110],⟨areaIndex (0,2,4),true,(59277/200000)⟩⟩, .regular ⟨.polynomial 22,[124, 144, 122, 28, 2, 146, 38],⟨areaIndex (5,7,9),true,(80893/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 1, 23, 14, 163, 142, 108],⟨areaIndex (0,5,8),true,(4609/25000)⟩⟩, .regular ⟨.polynomial 25,[36, 143, 126, 31, 72, 15, 21],⟨areaIndex (3,5,8),true,(182233/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(182233/1000000)⟩, ⟨areaIndex (0,5,8),true,(4609/25000)⟩, ⟨areaIndex (5,7,9),true,(80893/500000)⟩,
   ⟨areaIndex (0,2,4),true,(59277/200000)⟩, ⟨areaIndex (2,5,8),true,(138151/1000000)⟩, ⟨areaIndex (5,8,9),true,(162507/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(31477/200000)⟩, ⟨areaIndex (4,7,9),true,(42081/250000)⟩, ⟨areaIndex (3,5,9),true,(107749/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(28197/250000)⟩, ⟨areaIndex (1,7,9),true,(49773/500000)⟩, ⟨areaIndex (2,7,8),true,(6393/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[127, 30, 125, 16, 2, 144, 22],⟨areaIndex (5,8,9),true,(168617/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 39, 166, 145, 171, 133, 109],⟨areaIndex (0,4,8),true,(154647/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[26, 134, 161, 146, 61, 41, 60],⟨areaIndex (1,4,8),true,(79771/500000)⟩⟩, .regular ⟨.polynomial 28,[180, 10, 161, 37, 48, 140, 118],⟨areaIndex (0,3,7),true,(118551/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[171, 129, 135, 54, 38, 131, 122],⟨areaIndex (4,7,8),true,(48703/500000)⟩⟩, .regular ⟨.polynomial 34,[37, 130, 142, 16, 152, 0, 115],⟨areaIndex (3,7,8),true,(3273/31250)⟩⟩,
   .regular ⟨.polynomial 36,[38, 131, 68, 60, 155, 44, 27],⟨areaIndex (3,4,7),true,(114907/500000)⟩⟩, .regular ⟨.polynomial 72,[38, 132, 68, 61, 156, 6, 28],⟨areaIndex (3,5,7),true,(233803/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 172, 143],⟨areaIndex (0,3,9),true,(304551/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 59, 4],⟨areaIndex (0,4,7),true,(379383/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[129, 174, 17],⟨areaIndex (0,4,7),false,(590627/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 130, 49],⟨areaIndex (0,8,9),false,(6281/12500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(6281/12500)⟩, ⟨areaIndex (0,4,7),false,(590627/1000000)⟩, ⟨areaIndex (0,4,7),true,(379383/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(304551/1000000)⟩, ⟨areaIndex (3,5,7),true,(233803/1000000)⟩, ⟨areaIndex (3,4,7),true,(114907/500000)⟩,
   ⟨areaIndex (3,7,8),true,(3273/31250)⟩, ⟨areaIndex (4,7,8),true,(48703/500000)⟩, ⟨areaIndex (0,3,7),true,(118551/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(79771/500000)⟩, ⟨areaIndex (0,4,8),true,(154647/1000000)⟩, ⟨areaIndex (5,8,9),true,(168617/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 74,[13, 62, 139],⟨areaIndex (0,5,7),true,(40469/100000)⟩⟩, .regular ⟨.polynomial 40,[131, 177, 15],⟨areaIndex (0,5,7),false,(618403/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 172, 163],⟨areaIndex (1,2,3),true,(327503/1000000)⟩⟩, .regular ⟨.polynomial 43,[57, 27, 142],⟨areaIndex (1,5,7),true,(17489/40000)⟩⟩,
   .regular ⟨.polynomial 75,[0, 26, 18],⟨areaIndex (1,5,9),true,(698557/1000000)⟩⟩, .regular ⟨.polynomial 76,[29, 27, 142],⟨areaIndex (1,8,9),true,(318989/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[76, 167, 10],⟨areaIndex (2,5,7),false,(580197/1000000)⟩⟩, .regular ⟨.polynomial 44,[168, 30, 13],⟨areaIndex (2,3,8),true,(37503/125000)⟩⟩,
   .regular ⟨.polynomial 45,[164, 31, 15],⟨areaIndex (2,4,7),true,(146347/500000)⟩⟩, .regular ⟨.polynomial 46,[25, 32, 148],⟨areaIndex (2,5,7),true,(333439/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[33, 31, 147],⟨areaIndex (2,8,9),true,(77019/250000)⟩⟩, .regular ⟨.polynomial 48,[8],⟨areaIndex (1,2,5),true,(327503/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(327503/1000000)⟩, ⟨areaIndex (2,8,9),true,(77019/250000)⟩, ⟨areaIndex (2,5,7),true,(333439/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(146347/500000)⟩, ⟨areaIndex (2,3,8),true,(37503/125000)⟩, ⟨areaIndex (2,5,7),false,(580197/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(318989/1000000)⟩, ⟨areaIndex (1,5,9),true,(698557/1000000)⟩, ⟨areaIndex (1,5,7),true,(17489/40000)⟩,
   ⟨areaIndex (1,2,3),true,(327503/1000000)⟩, ⟨areaIndex (0,5,7),false,(618403/1000000)⟩, ⟨areaIndex (0,5,7),true,(40469/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[145, 24, 25, 193, 69, 182, 8],⟨areaIndex (1,7,8),true,(13587/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[14, 20, 75, 23, 16, 162, 160],⟨areaIndex (3,8,9),true,(7993/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[145, 33, 190, 16, 198, 59],⟨areaIndex (1,7,9),true,(25091/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, false⟩,[146, 34, 191, 17, 30, 137],⟨areaIndex (2,4,7),false,(99479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,9, false⟩,[147, 35, 192, 18, 198, 58],⟨areaIndex (2,7,9),true,(57031/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,4, false⟩,[15, 156, 79, 30, 32, 45, 1],⟨areaIndex (2,4,8),false,(63129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[16, 157, 80, 31, 44, 11],⟨areaIndex (2,5,8),false,(166057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[17, 158, 81, 32, 65, 162, 38],⟨areaIndex (4,8,9),true,(205873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[150, 34, 196, 19, 207, 146],⟨areaIndex (1,5,7),false,(167779/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,4, false⟩,[21, 158, 197, 83, 36, 3, 143],⟨areaIndex (2,4,7),false,(62121/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[22, 159, 198, 84, 48, 3, 142],⟨areaIndex (2,5,7),false,(282529/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[151, 170, 8, 193, 81, 204, 60],⟨areaIndex (0,7,8),true,(6747/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6747/50000)⟩, ⟨areaIndex (2,5,7),false,(282529/500000)⟩, ⟨areaIndex (2,4,7),false,(62121/125000)⟩,
   ⟨areaIndex (1,5,7),false,(167779/250000)⟩, ⟨areaIndex (4,8,9),true,(205873/1000000)⟩, ⟨areaIndex (2,5,8),false,(166057/500000)⟩,
   ⟨areaIndex (2,4,8),false,(63129/250000)⟩, ⟨areaIndex (2,7,9),true,(57031/500000)⟩, ⟨areaIndex (2,4,7),false,(99479/200000)⟩,
   ⟨areaIndex (1,7,9),true,(25091/250000)⟩, ⟨areaIndex (3,8,9),true,(7993/62500)⟩, ⟨areaIndex (1,7,8),true,(13587/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[151, 4, 18, 33, 208, 155],⟨areaIndex (0,8,9),false,(237431/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[152, 5, 19, 34, 152],⟨areaIndex (1,8,9),false,(105617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[5, 165, 13, 80, 14, 3],⟨areaIndex (2,5,8),false,(163487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,5, false⟩,[1, 164, 12, 14, 15, 0, 147],⟨areaIndex (2,5,7),false,(56249/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[153, 79, 184, 20, 218, 217, 216],⟨areaIndex (0,1,8),true,(13359/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[99, 33, 19, 190, 219, 218, 216],⟨areaIndex (0,1,7),true,(62107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[100, 34, 20, 191, 27, 18],⟨areaIndex (1,2,7),true,(7699/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[153, 11, 20, 187, 57, 210, 208],⟨areaIndex (0,5,8),true,(209437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[154, 12, 21, 188, 20, 200, 27],⟨areaIndex (1,5,8),true,(28987/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[155, 13, 22, 189, 155],⟨areaIndex (2,8,9),false,(251531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 173, 57, 50, 78, 185, 39],⟨areaIndex (3,4,8),true,(22753/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[7, 174, 58, 51, 77, 178, 54],⟨areaIndex (4,8,9),true,(42181/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(42181/200000)⟩, ⟨areaIndex (3,4,8),true,(22753/100000)⟩, ⟨areaIndex (2,8,9),false,(251531/500000)⟩,
   ⟨areaIndex (1,5,8),true,(28987/125000)⟩, ⟨areaIndex (0,5,8),true,(209437/1000000)⟩, ⟨areaIndex (1,2,7),true,(7699/50000)⟩,
   ⟨areaIndex (0,1,7),true,(62107/500000)⟩, ⟨areaIndex (0,1,8),true,(13359/125000)⟩, ⟨areaIndex (2,5,7),false,(56249/100000)⟩,
   ⟨areaIndex (2,5,8),false,(163487/500000)⟩, ⟨areaIndex (1,8,9),false,(105617/200000)⟩, ⟨areaIndex (0,8,9),false,(237431/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 173, 19, 59, 79, 48, 56],⟨areaIndex (3,5,7),true,(46901/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[3, 174, 20, 60, 79, 1],⟨areaIndex (4,7,9),true,(176161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[4, 175, 21, 61, 192, 49],⟨areaIndex (5,7,9),true,(166529/1000000)⟩⟩, .regular ⟨.polynomial 50,[46, 176],⟨areaIndex (0,4,9),true,(87157/125000)⟩⟩,
   .regular ⟨.polynomial 52,[46, 47],⟨areaIndex (2,3,4),true,(11078/15625)⟩⟩, .regular ⟨.polynomial 53,[47, 180],⟨areaIndex (2,3,5),true,(352293/500000)⟩⟩,
   .regular ⟨.polynomial 54,[49, 179],⟨areaIndex (2,4,9),true,(87157/125000)⟩⟩, .regular ⟨.polynomial 78,[174, 80, 7],⟨areaIndex (0,4,8),false,(81929/250000)⟩⟩,
   .regular ⟨.polynomial 55,[12, 20, 183],⟨areaIndex (0,5,7),true,(437377/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 221, 6],⟨areaIndex (0,5,9),true,(348453/500000)⟩⟩,
   .regular ⟨.polynomial 1,[176, 222, 7],⟨areaIndex (0,5,7),false,(30683/50000)⟩⟩, .regular ⟨.polynomial 1,[177, 2, 223],⟨areaIndex (5,7,9),false,(85703/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(85703/250000)⟩, ⟨areaIndex (0,5,7),false,(30683/50000)⟩, ⟨areaIndex (0,5,9),true,(348453/500000)⟩,
   ⟨areaIndex (0,5,7),true,(437377/1000000)⟩, ⟨areaIndex (0,4,8),false,(81929/250000)⟩, ⟨areaIndex (2,4,9),true,(87157/125000)⟩,
   ⟨areaIndex (2,3,5),true,(352293/500000)⟩, ⟨areaIndex (2,3,4),true,(11078/15625)⟩, ⟨areaIndex (0,4,9),true,(87157/125000)⟩,
   ⟨areaIndex (5,7,9),true,(166529/1000000)⟩, ⟨areaIndex (4,7,9),true,(176161/1000000)⟩, ⟨areaIndex (3,5,7),true,(46901/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 56,[24, 224, 185],⟨areaIndex (0,8,9),true,(16047/50000)⟩⟩, .regular ⟨.polynomial 56,[24, 225, 186],⟨areaIndex (0,7,8),false,(144431/500000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 220, 211],⟨areaIndex (1,2,3),true,(16999/50000)⟩⟩, .regular ⟨.polynomial 58,[18, 38, 190],⟨areaIndex (1,5,7),true,(230383/500000)⟩⟩,
   .regular ⟨.polynomial 79,[39, 37, 189],⟨areaIndex (1,8,9),true,(164617/500000)⟩⟩, .regular ⟨.polynomial 3,[175, 209, 17],⟨areaIndex (2,8,9),false,(49803/100000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 82, 42, 13, 124],⟨areaIndex (1,2,4),true,(298041/1000000)⟩⟩, .regular ⟨.polynomial 61,[4, 45, 43, 216, 125],⟨areaIndex (1,2,7),true,(158567/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[244, 13, 16, 1, 183],⟨areaIndex (0,2,4),true,(315689/1000000)⟩⟩, .regular ⟨.polynomial 80,[0, 201, 236, 213, 13],⟨areaIndex (2,4,5),true,(57989/500000)⟩⟩,
   .regular ⟨.polynomial 12,[245, 212, 12, 46, 184],⟨areaIndex (0,2,5),true,(30123/100000)⟩⟩, .regular ⟨.polynomial 81,[29, 20, 235, 7, 12],⟨areaIndex (1,7,9),true,(6471/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(6471/62500)⟩, ⟨areaIndex (0,2,5),true,(30123/100000)⟩, ⟨areaIndex (2,4,5),true,(57989/500000)⟩,
   ⟨areaIndex (0,2,4),true,(315689/1000000)⟩, ⟨areaIndex (1,2,7),true,(158567/1000000)⟩, ⟨areaIndex (1,2,4),true,(298041/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(49803/100000)⟩, ⟨areaIndex (1,8,9),true,(164617/500000)⟩, ⟨areaIndex (1,5,7),true,(230383/500000)⟩,
   ⟨areaIndex (1,2,3),true,(16999/50000)⟩, ⟨areaIndex (0,7,8),false,(144431/500000)⟩, ⟨areaIndex (0,8,9),true,(16047/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 82,[15, 197, 236, 199, 12],⟨areaIndex (0,7,8),true,(143883/1000000)⟩⟩, .regular ⟨.polynomial 82,[16, 198, 237, 200, 11],⟨areaIndex (5,7,9),true,(42689/250000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 199, 2, 201, 14],⟨areaIndex (1,7,8),true,(153087/1000000)⟩⟩, .regular ⟨.polynomial 66,[53, 200, 46, 202, 15],⟨areaIndex (2,7,8),true,(607/5000)⟩⟩,
   .regular ⟨.polynomial 68,[246, 26, 240, 21, 195],⟨areaIndex (2,7,9),true,(58087/500000)⟩⟩, .regular ⟨.polynomial 69,[22, 202, 0, 29, 11],⟨areaIndex (4,7,9),true,(179399/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 17, 210, 248, 222, 20, 197],⟨areaIndex (2,5,8),true,(70457/500000)⟩⟩, .regular ⟨.polynomial 70,[24, 254, 27, 55, 249, 235, 193],⟨areaIndex (0,2,4),true,(40361/125000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 224, 207, 27, 74, 10, 46],⟨areaIndex (3,5,8),true,(201003/1000000)⟩⟩, .regular ⟨.polynomial 26,[208, 26, 206, 11, 7, 225, 47],⟨areaIndex (5,8,9),true,(92069/500000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 34, 24, 226, 252, 214, 190],⟨areaIndex (0,4,8),true,(83123/500000)⟩⟩, .regular ⟨.polynomial 71,[20, 215, 242, 227, 59, 36, 141],⟨areaIndex (1,4,8),true,(35843/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(35843/200000)⟩, ⟨areaIndex (0,4,8),true,(83123/500000)⟩, ⟨areaIndex (5,8,9),true,(92069/500000)⟩,
   ⟨areaIndex (3,5,8),true,(201003/1000000)⟩, ⟨areaIndex (0,2,4),true,(40361/125000)⟩, ⟨areaIndex (2,5,8),true,(70457/500000)⟩,
   ⟨areaIndex (4,7,9),true,(179399/1000000)⟩, ⟨areaIndex (2,7,9),true,(58087/500000)⟩, ⟨areaIndex (2,7,8),true,(607/5000)⟩,
   ⟨areaIndex (1,7,8),true,(153087/1000000)⟩, ⟨areaIndex (5,7,9),true,(42689/250000)⟩, ⟨areaIndex (0,7,8),true,(143883/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 83,[262, 221, 21, 32, 261, 29, 199],⟨areaIndex (0,2,3),true,(413821/1000000)⟩⟩, .regular ⟨.polynomial 28,[262, 7, 243, 33, 43, 222, 200],⟨areaIndex (0,3,7),true,(121223/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[253, 211, 217, 13, 34, 213, 204],⟨areaIndex (4,7,8),true,(99491/1000000)⟩⟩, .regular ⟨.polynomial 34,[34, 212, 224, 11, 234, 0, 197],⟨areaIndex (3,7,8),true,(53919/500000)⟩⟩,
   .regular ⟨.polynomial 36,[35, 213, 67, 62, 237, 40, 22],⟨areaIndex (3,4,7),true,(246937/1000000)⟩⟩, .regular ⟨.polynomial 72,[35, 214, 67, 63, 238, 7, 23],⟨areaIndex (3,5,7),true,(251579/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 254, 225],⟨areaIndex (0,3,9),true,(307223/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 18, 4],⟨areaIndex (0,4,7),true,(20481/50000)⟩⟩,
   .regular ⟨.polynomial 73,[211, 256, 14],⟨areaIndex (0,4,7),false,(18111/31250)⟩⟩, .regular ⟨.polynomial 39,[10, 212, 45],⟨areaIndex (0,8,9),false,(1187/2500)⟩⟩,
   .regular ⟨.polynomial 39,[11, 33, 46],⟨areaIndex (0,4,9),true,(698091/1000000)⟩⟩, .regular ⟨.polynomial 40,[213, 259, 21],⟨areaIndex (0,5,7),false,(609433/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(609433/1000000)⟩, ⟨areaIndex (0,4,9),true,(698091/1000000)⟩, ⟨areaIndex (0,8,9),false,(1187/2500)⟩,
   ⟨areaIndex (0,4,7),false,(18111/31250)⟩, ⟨areaIndex (0,4,7),true,(20481/50000)⟩, ⟨areaIndex (0,3,9),true,(307223/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(251579/1000000)⟩, ⟨areaIndex (3,4,7),true,(246937/1000000)⟩, ⟨areaIndex (3,7,8),true,(53919/500000)⟩,
   ⟨areaIndex (4,7,8),true,(99491/1000000)⟩, ⟨areaIndex (0,3,7),true,(121223/1000000)⟩, ⟨areaIndex (0,2,3),true,(413821/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 84,[52, 35, 14],⟨areaIndex (0,5,9),true,(142903/200000)⟩⟩, .regular ⟨.polynomial 41,[24, 261, 222],⟨areaIndex (0,8,9),true,(329883/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 256, 247],⟨areaIndex (1,2,3),true,(344567/1000000)⟩⟩, .regular ⟨.polynomial 85,[15, 214, 51],⟨areaIndex (1,8,9),false,(25169/50000)⟩⟩,
   .regular ⟨.polynomial 85,[16, 35, 52],⟨areaIndex (1,4,9),true,(359677/500000)⟩⟩, .regular ⟨.polynomial 43,[56, 26, 228],⟨areaIndex (1,5,7),true,(477983/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[0, 30, 28],⟨areaIndex (1,5,9),true,(30091/40000)⟩⟩, .regular ⟨.polynomial 76,[28, 31, 228],⟨areaIndex (1,8,9),true,(349623/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[162, 253, 14],⟨areaIndex (2,5,7),false,(562421/1000000)⟩⟩, .regular ⟨.polynomial 45,[249, 29, 18],⟨areaIndex (2,4,7),true,(313891/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 30, 233],⟨areaIndex (2,5,7),true,(177657/500000)⟩⟩, .regular ⟨.polynomial 47,[31, 30, 232],⟨areaIndex (2,8,9),true,(165287/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(165287/500000)⟩, ⟨areaIndex (2,5,7),true,(177657/500000)⟩, ⟨areaIndex (2,4,7),true,(313891/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(562421/1000000)⟩, ⟨areaIndex (1,8,9),true,(349623/1000000)⟩, ⟨areaIndex (1,5,9),true,(30091/40000)⟩,
   ⟨areaIndex (1,5,7),true,(477983/1000000)⟩, ⟨areaIndex (1,4,9),true,(359677/500000)⟩, ⟨areaIndex (1,8,9),false,(25169/50000)⟩,
   ⟨areaIndex (1,2,3),true,(344567/1000000)⟩, ⟨areaIndex (0,8,9),true,(329883/1000000)⟩, ⟨areaIndex (0,5,9),true,(142903/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[9],⟨areaIndex (1,2,5),true,(344567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[16, 22, 36, 26, 18, 246, 244],⟨areaIndex (3,8,9),true,(5191/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[229, 32, 274, 18, 282, 9],⟨areaIndex (1,7,9),true,(104723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,9, false⟩,[230, 33, 275, 19, 281, 56],⟨areaIndex (2,7,9),true,(11691/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[231, 64, 14, 29, 288, 227],⟨areaIndex (1,4,8),false,(149987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, false⟩,[232, 65, 15, 30, 33, 223],⟨areaIndex (2,4,8),false,(212963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[18, 241, 41, 70, 43, 9],⟨areaIndex (2,5,8),false,(74461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[19, 242, 42, 71, 20, 246, 37],⟨areaIndex (4,8,9),true,(215029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[234, 34, 18, 72, 291, 230],⟨areaIndex (1,5,8),false,(19009/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[23, 242, 281, 44, 293, 4, 232],⟨areaIndex (1,4,7),false,(581373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,5, false⟩,[24, 243, 282, 45, 293, 1, 232],⟨areaIndex (1,5,7),false,(323723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[25, 244, 283, 46, 78, 19],⟨areaIndex (1,7,8),false,(285251/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(285251/1000000)⟩, ⟨areaIndex (1,5,7),false,(323723/500000)⟩, ⟨areaIndex (1,4,7),false,(581373/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(19009/50000)⟩, ⟨areaIndex (4,8,9),true,(215029/1000000)⟩, ⟨areaIndex (2,5,8),false,(74461/250000)⟩,
   ⟨areaIndex (2,4,8),false,(212963/1000000)⟩, ⟨areaIndex (1,4,8),false,(149987/500000)⟩, ⟨areaIndex (2,7,9),true,(11691/100000)⟩,
   ⟨areaIndex (1,7,9),true,(104723/1000000)⟩, ⟨areaIndex (3,8,9),true,(5191/40000)⟩, ⟨areaIndex (1,2,5),true,(344567/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,2,4, false⟩,[26, 245, 284, 47, 40, 6, 230],⟨areaIndex (2,4,7),false,(466251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[27, 246, 285, 48, 50, 6, 229],⟨areaIndex (2,5,7),false,(534837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[239, 271, 280, 54, 278, 52, 261],⟨areaIndex (4,5,7),true,(981/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[238, 7, 19, 39, 295, 242],⟨areaIndex (0,8,9),false,(446099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[239, 8, 20, 40, 239],⟨areaIndex (1,8,9),false,(62407/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[6, 252, 50, 80, 16, 3],⟨areaIndex (2,5,8),false,(141029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,5, false⟩,[1, 251, 15, 51, 17, 0, 234],⟨areaIndex (2,5,7),false,(526701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,5,9, true⟩,[2, 252, 16, 52, 24, 45],⟨areaIndex (5,7,9),true,(44689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[186, 38, 21, 277, 306, 305, 303],⟨areaIndex (0,1,7),true,(63131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[187, 39, 22, 278, 30, 20],⟨areaIndex (1,2,7),true,(170313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[240, 14, 22, 274, 50, 35],⟨areaIndex (0,4,8),true,(33507/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[241, 15, 23, 275, 60, 298, 34],⟨areaIndex (0,5,8),true,(220911/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(220911/1000000)⟩, ⟨areaIndex (0,4,8),true,(33507/200000)⟩, ⟨areaIndex (1,2,7),true,(170313/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(63131/500000)⟩, ⟨areaIndex (5,7,9),true,(44689/250000)⟩, ⟨areaIndex (2,5,7),false,(526701/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(141029/500000)⟩, ⟨areaIndex (1,8,9),false,(62407/125000)⟩, ⟨areaIndex (0,8,9),false,(446099/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(981/10000)⟩, ⟨areaIndex (2,5,7),false,(534837/1000000)⟩, ⟨areaIndex (2,4,7),false,(466251/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[242, 16, 24, 276, 23, 288, 29],⟨areaIndex (1,5,8),true,(9809/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[243, 17, 25, 277, 243],⟨areaIndex (2,8,9),false,(246953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 261, 58, 55, 81, 273, 45],⟨areaIndex (3,4,8),true,(4859/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[8, 262, 59, 56, 80, 266, 57],⟨areaIndex (4,8,9),true,(222809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[2, 261, 24, 60, 81, 0],⟨areaIndex (4,7,9),true,(184029/1000000)⟩⟩, .regular ⟨.polynomial 52,[49, 50],⟨areaIndex (2,3,4),true,(714179/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[50, 265],⟨areaIndex (2,3,5),true,(88461/125000)⟩⟩, .regular ⟨.polynomial 54,[52, 264],⟨areaIndex (2,4,9),true,(699341/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[309, 8, 59],⟨areaIndex (0,3,5),true,(257457/500000)⟩⟩, .regular ⟨.polynomial 78,[10, 43, 5],⟨areaIndex (0,4,9),true,(720227/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[261, 44, 6],⟨areaIndex (0,4,8),false,(299259/1000000)⟩⟩, .regular ⟨.polynomial 55,[11, 70, 270],⟨areaIndex (0,5,7),true,(228897/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(228897/500000)⟩, ⟨areaIndex (0,4,8),false,(299259/1000000)⟩, ⟨areaIndex (0,4,9),true,(720227/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(257457/500000)⟩, ⟨areaIndex (2,4,9),true,(699341/1000000)⟩, ⟨areaIndex (2,3,5),true,(88461/125000)⟩,
   ⟨areaIndex (2,3,4),true,(714179/1000000)⟩, ⟨areaIndex (4,7,9),true,(184029/1000000)⟩, ⟨areaIndex (4,8,9),true,(222809/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(4859/20000)⟩, ⟨areaIndex (2,8,9),false,(246953/500000)⟩, ⟨areaIndex (1,5,8),true,(9809/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 1,[262, 308, 16],⟨areaIndex (0,5,7),false,(601433/1000000)⟩⟩, .regular ⟨.polynomial 1,[263, 1, 309],⟨areaIndex (5,7,9),false,(64479/200000)⟩⟩,
   .regular ⟨.polynomial 87,[14, 48, 64],⟨areaIndex (0,5,9),true,(183733/250000)⟩⟩, .regular ⟨.polynomial 57,[17, 305, 296],⟨areaIndex (1,2,3),true,(356313/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[64, 44, 12],⟨areaIndex (1,4,9),true,(751647/1000000)⟩⟩, .regular ⟨.polynomial 88,[264, 65, 13],⟨areaIndex (1,8,9),false,(122869/250000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 75, 277],⟨areaIndex (1,5,7),true,(30707/62500)⟩⟩, .regular ⟨.polynomial 3,[261, 295, 15],⟨areaIndex (2,8,9),false,(243063/500000)⟩⟩,
   .regular ⟨.polynomial 89,[76, 40, 277],⟨areaIndex (2,8,9),true,(33131/100000)⟩⟩, .regular ⟨.polynomial 60,[5, 83, 44, 15, 211],⟨areaIndex (1,2,4),true,(79219/250000)⟩⟩,
   .regular ⟨.polynomial 61,[6, 47, 45, 303, 212],⟨areaIndex (1,2,7),true,(87457/500000)⟩⟩, .regular ⟨.polynomial 62,[331, 15, 13, 1, 270],⟨areaIndex (0,2,4),true,(169391/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(169391/500000)⟩, ⟨areaIndex (1,2,7),true,(87457/500000)⟩, ⟨areaIndex (1,2,4),true,(79219/250000)⟩,
   ⟨areaIndex (2,8,9),true,(33131/100000)⟩, ⟨areaIndex (2,8,9),false,(243063/500000)⟩, ⟨areaIndex (1,5,7),true,(30707/62500)⟩,
   ⟨areaIndex (1,8,9),false,(122869/250000)⟩, ⟨areaIndex (1,4,9),true,(751647/1000000)⟩, ⟨areaIndex (1,2,3),true,(356313/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(183733/250000)⟩, ⟨areaIndex (5,7,9),false,(64479/200000)⟩, ⟨areaIndex (0,5,7),false,(601433/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 80,[0, 288, 323, 300, 13],⟨areaIndex (2,4,5),true,(134183/1000000)⟩⟩, .regular ⟨.polynomial 12,[332, 299, 10, 48, 271],⟨areaIndex (0,2,5),true,(65389/200000)⟩⟩,
   .regular ⟨.polynomial 81,[29, 30, 322, 7, 13],⟨areaIndex (1,7,9),true,(113499/1000000)⟩⟩, .regular ⟨.polynomial 82,[15, 284, 323, 286, 13],⟨areaIndex (0,7,8),true,(31777/200000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 285, 1, 287, 14],⟨areaIndex (1,7,8),true,(174467/1000000)⟩⟩, .regular ⟨.polynomial 65,[10, 286, 2, 288, 41],⟨areaIndex (5,7,9),true,(39437/200000)⟩⟩,
   .regular ⟨.polynomial 66,[55, 287, 50, 289, 16],⟨areaIndex (2,7,8),true,(6811/50000)⟩⟩, .regular ⟨.polynomial 90,[20, 11, 65, 307, 27],⟨areaIndex (0,2,8),false,(515233/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[334, 27, 328, 24, 283],⟨areaIndex (2,7,9),true,(118191/1000000)⟩⟩, .regular ⟨.polynomial 14,[74, 296, 18, 302, 284],⟨areaIndex (3,5,9),true,(56881/500000)⟩⟩,
   .regular ⟨.polynomial 91,[24, 291, 330, 30, 42],⟨areaIndex (4,7,9),true,(98299/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 69, 299, 337, 311, 20, 286],⟨areaIndex (2,5,8),true,(38333/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(38333/250000)⟩, ⟨areaIndex (4,7,9),true,(98299/500000)⟩, ⟨areaIndex (3,5,9),true,(56881/500000)⟩,
   ⟨areaIndex (2,7,9),true,(118191/1000000)⟩, ⟨areaIndex (0,2,8),false,(515233/1000000)⟩, ⟨areaIndex (2,7,8),true,(6811/50000)⟩,
   ⟨areaIndex (5,7,9),true,(39437/200000)⟩, ⟨areaIndex (1,7,8),true,(174467/1000000)⟩, ⟨areaIndex (0,7,8),true,(31777/200000)⟩,
   ⟨areaIndex (1,7,9),true,(113499/1000000)⟩, ⟨areaIndex (0,2,5),true,(65389/200000)⟩, ⟨areaIndex (2,4,5),true,(134183/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 92,[295, 19, 293, 324, 6, 84, 50],⟨areaIndex (5,8,9),true,(198059/1000000)⟩⟩, .regular ⟨.polynomial 70,[29, 344, 27, 60, 339, 325, 283],⟨areaIndex (0,2,4),true,(343473/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 0, 72, 13, 23, 314, 280],⟨areaIndex (0,5,8),true,(28157/125000)⟩⟩, .regular ⟨.polynomial 26,[298, 31, 296, 14, 9, 315, 50],⟨areaIndex (5,8,9),true,(51397/250000)⟩⟩,
   .regular ⟨.polynomial 93,[87, 304, 31, 316, 14, 37, 230],⟨areaIndex (0,4,8),true,(45701/250000)⟩⟩, .regular ⟨.polynomial 71,[25, 305, 332, 317, 64, 38, 231],⟨areaIndex (1,4,8),true,(47757/250000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 12, 76, 51, 32, 301, 29],⟨areaIndex (4,8,9),true,(22511/100000)⟩⟩, .regular ⟨.polynomial 33,[342, 300, 306, 15, 33, 302, 293],⟨areaIndex (4,7,8),true,(20707/200000)⟩⟩,
   .regular ⟨.polynomial 34,[38, 301, 313, 13, 323, 0, 286],⟨areaIndex (3,7,8),true,(110627/1000000)⟩⟩, .regular ⟨.polynomial 94,[355, 5, 68, 79, 352, 24, 27],⟨areaIndex (0,2,5),true,(332871/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[355, 303, 336, 80, 49, 68, 28],⟨areaIndex (0,3,7),true,(64713/500000)⟩⟩, .regular ⟨.polynomial 36,[41, 304, 73, 69, 328, 4, 27],⟨areaIndex (3,4,7),true,(263489/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(263489/1000000)⟩, ⟨areaIndex (0,3,7),true,(64713/500000)⟩, ⟨areaIndex (0,2,5),true,(332871/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(110627/1000000)⟩, ⟨areaIndex (4,7,8),true,(20707/200000)⟩, ⟨areaIndex (4,8,9),true,(22511/100000)⟩,
   ⟨areaIndex (1,4,8),true,(47757/250000)⟩, ⟨areaIndex (0,4,8),true,(45701/250000)⟩, ⟨areaIndex (5,8,9),true,(51397/250000)⟩,
   ⟨areaIndex (0,5,8),true,(28157/125000)⟩, ⟨areaIndex (0,2,4),true,(343473/1000000)⟩, ⟨areaIndex (5,8,9),true,(198059/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 72,[41, 305, 73, 70, 329, 8, 28],⟨areaIndex (3,5,7),true,(269571/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 345, 316],⟨areaIndex (0,3,9),true,(157713/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 22, 6],⟨areaIndex (0,4,7),true,(55653/125000)⟩⟩, .regular ⟨.polynomial 39,[10, 85, 8],⟨areaIndex (0,4,9),true,(737797/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[13, 24, 311],⟨areaIndex (0,5,7),true,(477141/1000000)⟩⟩, .regular ⟨.polynomial 40,[303, 349, 23],⟨areaIndex (0,5,7),false,(145751/250000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 350, 24],⟨areaIndex (0,5,9),true,(383663/500000)⟩⟩, .regular ⟨.polynomial 84,[305, 89, 15],⟨areaIndex (0,5,8),false,(168859/500000)⟩⟩,
   .regular ⟨.polynomial 84,[17, 306, 16],⟨areaIndex (0,8,9),false,(88469/200000)⟩⟩, .regular ⟨.polynomial 41,[29, 353, 314],⟨areaIndex (0,8,9),true,(68977/200000)⟩⟩,
   .regular ⟨.polynomial 42,[35, 348, 339],⟨areaIndex (1,2,3),true,(180457/500000)⟩⟩, .regular ⟨.polynomial 96,[37, 306, 51],⟨areaIndex (1,2,9),true,(122717/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(122717/1000000)⟩, ⟨areaIndex (1,2,3),true,(180457/500000)⟩, ⟨areaIndex (0,8,9),true,(68977/200000)⟩,
   ⟨areaIndex (0,8,9),false,(88469/200000)⟩, ⟨areaIndex (0,5,8),false,(168859/500000)⟩, ⟨areaIndex (0,5,9),true,(383663/500000)⟩,
   ⟨areaIndex (0,5,7),false,(145751/250000)⟩, ⟨areaIndex (0,5,7),true,(477141/1000000)⟩, ⟨areaIndex (0,4,9),true,(737797/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(55653/125000)⟩, ⟨areaIndex (0,3,9),true,(157713/500000)⟩, ⟨areaIndex (3,5,7),true,(269571/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 97,[18, 31, 16],⟨areaIndex (1,4,7),true,(46903/100000)⟩⟩, .regular ⟨.polynomial 98,[0, 34, 26],⟨areaIndex (1,4,9),true,(779127/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[61, 33, 321],⟨areaIndex (1,5,7),true,(128173/250000)⟩⟩, .regular ⟨.polynomial 75,[0, 36, 33],⟨areaIndex (1,5,9),true,(51461/62500)⟩⟩,
   .regular ⟨.polynomial 76,[35, 37, 321],⟨areaIndex (1,8,9),true,(190483/500000)⟩⟩, .regular ⟨.polynomial 45,[341, 34, 21],⟨areaIndex (2,4,7),true,(66551/200000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 35, 325],⟨areaIndex (2,5,7),true,(47819/125000)⟩⟩, .regular ⟨.polynomial 99,[0, 34, 37],⟨areaIndex (2,5,9),true,(87241/125000)⟩⟩,
   .regular ⟨.polynomial 47,[37, 35, 325],⟨areaIndex (2,8,9),true,(347411/1000000)⟩⟩, .support 100 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 12] ⟨areaIndex (0,2,9),true,(19719/100000)⟩,
   .support 101 ⟨areaIndex (0,2,5), areaIndex (0,2,8), areaIndex (0,5,8), (1023/1000)⟩ [14, 38] ⟨areaIndex (0,2,5),false,(340201/500000)⟩, .regular ⟨.polynomial 48,[12],⟨areaIndex (1,2,5),true,(180457/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(180457/500000)⟩, ⟨areaIndex (0,2,5),false,(340201/500000)⟩, ⟨areaIndex (0,2,9),true,(19719/100000)⟩,
   ⟨areaIndex (2,8,9),true,(347411/1000000)⟩, ⟨areaIndex (2,5,9),true,(87241/125000)⟩, ⟨areaIndex (2,5,7),true,(47819/125000)⟩,
   ⟨areaIndex (2,4,7),true,(66551/200000)⟩, ⟨areaIndex (1,8,9),true,(190483/500000)⟩, ⟨areaIndex (1,5,9),true,(51461/62500)⟩,
   ⟨areaIndex (1,5,7),true,(128173/250000)⟩, ⟨areaIndex (1,4,9),true,(779127/1000000)⟩, ⟨areaIndex (1,4,7),true,(46903/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,9, false⟩,[323, 37, 368, 21, 2, 64],⟨areaIndex (2,7,9),true,(30461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[19, 332, 45, 34, 27, 78],⟨areaIndex (2,5,8),false,(246043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[20, 333, 46, 35, 24, 40, 341],⟨areaIndex (3,8,9),true,(134139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[21, 334, 47, 36, 23, 338, 40],⟨areaIndex (4,8,9),true,(58971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[326, 46, 372, 23, 380, 12],⟨areaIndex (1,7,9),true,(115789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[327, 37, 19, 38, 387, 5, 17],⟨areaIndex (1,2,8),true,(51621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,4, false⟩,[328, 38, 20, 39, 386, 366, 325],⟨areaIndex (1,4,8),false,(65771/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[329, 39, 21, 40, 386, 325],⟨areaIndex (1,5,8),false,(337321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,2,4, false⟩,[330, 40, 22, 41, 42, 55, 322],⟨areaIndex (2,4,8),false,(32503/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[24, 338, 377, 53, 389, 2, 328],⟨areaIndex (1,4,7),false,(550717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,5, false⟩,[25, 339, 378, 54, 389, 2, 328],⟨areaIndex (1,5,7),false,(307313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,4, false⟩,[26, 340, 379, 55, 45, 2, 325],⟨areaIndex (2,4,7),false,(426687/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(426687/1000000)⟩, ⟨areaIndex (1,5,7),false,(307313/500000)⟩, ⟨areaIndex (1,4,7),false,(550717/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(32503/200000)⟩, ⟨areaIndex (1,5,8),false,(337321/1000000)⟩, ⟨areaIndex (1,4,8),false,(65771/250000)⟩,
   ⟨areaIndex (1,2,8),true,(51621/250000)⟩, ⟨areaIndex (1,7,9),true,(115789/1000000)⟩, ⟨areaIndex (4,8,9),true,(58971/250000)⟩,
   ⟨areaIndex (3,8,9),true,(134139/1000000)⟩, ⟨areaIndex (2,5,8),false,(246043/1000000)⟩, ⟨areaIndex (2,7,9),true,(30461/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[27, 341, 380, 56, 38, 10, 324],⟨areaIndex (2,5,7),false,(491941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[28, 342, 381, 57, 35, 10],⟨areaIndex (3,7,9),true,(94517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[29, 343, 382, 58, 34, 10],⟨areaIndex (4,7,9),true,(204709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[30, 344, 383, 59, 32, 47],⟨areaIndex (5,7,9),true,(51137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,3, false⟩,[6, 44, 59, 46, 29, 82, 369],⟨areaIndex (2,3,8),true,(340157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[7, 45, 60, 47, 67, 5],⟨areaIndex (2,4,8),false,(151723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,7, false⟩,[8, 46, 61, 48, 67, 24],⟨areaIndex (2,7,8),true,(1383/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[338, 15, 26, 49, 338],⟨areaIndex (1,8,9),false,(116647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[339, 16, 27, 50, 339],⟨areaIndex (4,8,9),false,(160753/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[10, 352, 64, 92, 21, 8],⟨areaIndex (2,5,8),false,(223253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[11, 353, 65, 93, 32, 357, 7],⟨areaIndex (4,8,9),true,(60347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,5,9, true⟩,[12, 354, 66, 94, 31, 7],⟨areaIndex (5,8,9),true,(206197/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(206197/1000000)⟩, ⟨areaIndex (4,8,9),true,(60347/250000)⟩, ⟨areaIndex (2,5,8),false,(223253/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(160753/500000)⟩, ⟨areaIndex (1,8,9),false,(116647/250000)⟩, ⟨areaIndex (2,7,8),true,(1383/10000)⟩,
   ⟨areaIndex (2,4,8),false,(151723/1000000)⟩, ⟨areaIndex (2,3,8),true,(340157/1000000)⟩, ⟨areaIndex (5,7,9),true,(51137/250000)⟩,
   ⟨areaIndex (4,7,9),true,(204709/1000000)⟩, ⟨areaIndex (3,7,9),true,(94517/1000000)⟩, ⟨areaIndex (2,5,7),false,(491941/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,2,4, false⟩,[4, 353, 19, 67, 74, 6, 338],⟨areaIndex (2,4,7),false,(417577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,5, false⟩,[5, 354, 20, 68, 25, 3, 337],⟨areaIndex (2,5,7),false,(58737/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,8, true⟩,[6, 355, 21, 69, 56, 5],⟨areaIndex (4,7,8),false,(139563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[7, 356, 22, 70, 37, 4],⟨areaIndex (4,7,9),true,(107599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,5,9, true⟩,[8, 357, 23, 71, 36, 4],⟨areaIndex (5,7,9),true,(53821/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[346, 98, 377, 12, 411, 410, 409],⟨areaIndex (0,1,8),true,(107501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[292, 53, 35, 383, 412, 411, 409],⟨areaIndex (0,1,7),true,(32203/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[293, 54, 36, 384, 44, 31],⟨areaIndex (1,2,7),true,(189231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[294, 55, 37, 385, 294],⟨areaIndex (3,5,7),false,(53931/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[347, 10, 36, 381, 67, 53],⟨areaIndex (0,4,8),true,(188949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[348, 11, 37, 382, 60, 405, 51],⟨areaIndex (0,5,8),true,(60851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[349, 12, 38, 383, 35, 395, 43],⟨areaIndex (1,5,8),true,(33277/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(33277/125000)⟩, ⟨areaIndex (0,5,8),true,(60851/250000)⟩, ⟨areaIndex (0,4,8),true,(188949/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(53931/125000)⟩, ⟨areaIndex (1,2,7),true,(189231/1000000)⟩, ⟨areaIndex (0,1,7),true,(32203/250000)⟩,
   ⟨areaIndex (0,1,8),true,(107501/1000000)⟩, ⟨areaIndex (5,7,9),true,(53821/250000)⟩, ⟨areaIndex (4,7,9),true,(107599/500000)⟩,
   ⟨areaIndex (4,7,8),false,(139563/1000000)⟩, ⟨areaIndex (2,5,7),false,(58737/125000)⟩, ⟨areaIndex (2,4,7),false,(417577/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 367, 17, 72, 102, 379, 60],⟨areaIndex (3,4,8),true,(271573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[11, 368, 18, 73, 101, 372, 9],⟨areaIndex (4,8,9),true,(252879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 369, 19, 74, 42, 9],⟨areaIndex (5,8,9),true,(10419/50000)⟩⟩, .regular ⟨.polynomial 52,[66, 67],⟨areaIndex (2,3,4),true,(180253/250000)⟩⟩,
   .regular ⟨.polynomial 54,[68, 369],⟨areaIndex (2,4,9),true,(140677/200000)⟩⟩, .regular ⟨.polynomial 102,[66, 409, 27],⟨areaIndex (0,3,9),true,(316943/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[8, 86, 70],⟨areaIndex (0,4,7),true,(451369/1000000)⟩⟩, .regular ⟨.polynomial 0,[366, 411, 15],⟨areaIndex (0,4,7),false,(543753/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[10, 58, 6],⟨areaIndex (0,4,9),true,(786713/1000000)⟩⟩, .regular ⟨.polynomial 78,[368, 59, 7],⟨areaIndex (0,4,8),false,(254187/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[369, 12, 8],⟨areaIndex (0,8,9),false,(410123/1000000)⟩⟩, .regular ⟨.polynomial 78,[370, 13, 61],⟨areaIndex (4,8,9),false,(318117/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(318117/1000000)⟩, ⟨areaIndex (0,8,9),false,(410123/1000000)⟩, ⟨areaIndex (0,4,8),false,(254187/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(786713/1000000)⟩, ⟨areaIndex (0,4,7),false,(543753/1000000)⟩, ⟨areaIndex (0,4,7),true,(451369/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(316943/1000000)⟩, ⟨areaIndex (2,4,9),true,(140677/200000)⟩, ⟨areaIndex (2,3,4),true,(180253/250000)⟩,
   ⟨areaIndex (5,8,9),true,(10419/50000)⟩, ⟨areaIndex (4,8,9),true,(252879/1000000)⟩, ⟨areaIndex (3,4,8),true,(271573/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[13, 92, 379],⟨areaIndex (0,5,7),true,(495289/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 417, 20],⟨areaIndex (0,5,9),true,(803573/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[372, 418, 21],⟨areaIndex (0,5,7),false,(112981/200000)⟩⟩, .regular ⟨.polynomial 1,[373, 2, 419],⟨areaIndex (5,7,9),false,(2849/10000)⟩⟩,
   .regular ⟨.polynomial 87,[374, 66, 13],⟨areaIndex (0,5,8),false,(79981/250000)⟩⟩, .regular ⟨.polynomial 87,[375, 18, 67],⟨areaIndex (5,8,9),false,(2849/10000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 422, 383],⟨areaIndex (0,7,8),false,(224123/1000000)⟩⟩, .regular ⟨.polynomial 57,[23, 417, 408],⟨areaIndex (1,2,3),true,(375231/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[86, 63, 18],⟨areaIndex (1,4,9),true,(824873/1000000)⟩⟩, .regular ⟨.polynomial 88,[376, 87, 19],⟨areaIndex (1,8,9),false,(449593/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 101, 389],⟨areaIndex (1,5,7),true,(533683/1000000)⟩⟩, .regular ⟨.polynomial 104,[0, 54, 30],⟨areaIndex (1,5,9),true,(216189/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(216189/250000)⟩, ⟨areaIndex (1,5,7),true,(533683/1000000)⟩, ⟨areaIndex (1,8,9),false,(449593/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(824873/1000000)⟩, ⟨areaIndex (1,2,3),true,(375231/1000000)⟩, ⟨areaIndex (0,7,8),false,(224123/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(2849/10000)⟩, ⟨areaIndex (0,5,8),false,(79981/250000)⟩, ⟨areaIndex (5,7,9),false,(2849/10000)⟩,
   ⟨areaIndex (0,5,7),false,(112981/200000)⟩, ⟨areaIndex (0,5,9),true,(803573/1000000)⟩, ⟨areaIndex (0,5,7),true,(495289/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 79,[103, 55, 389],⟨areaIndex (1,8,9),true,(47907/125000)⟩⟩, .regular ⟨.polynomial 79,[3, 56, 390],⟨areaIndex (1,7,8),false,(60201/250000)⟩⟩,
   .regular ⟨.polynomial 79,[4, 105, 391],⟨areaIndex (1,7,9),false,(91063/500000)⟩⟩, .regular ⟨.polynomial 105,[411, 44, 91],⟨areaIndex (2,4,7),true,(66967/200000)⟩⟩,
   .regular ⟨.polynomial 3,[378, 412, 26],⟨areaIndex (2,8,9),false,(57007/125000)⟩⟩, .regular ⟨.polynomial 106,[101, 46, 396],⟨areaIndex (2,5,7),true,(48079/125000)⟩⟩,
   .regular ⟨.polynomial 107,[0, 65, 37],⟨areaIndex (2,5,9),true,(4511/6250)⟩⟩, .regular ⟨.polynomial 89,[2, 48, 396],⟨areaIndex (2,7,9),false,(56189/250000)⟩⟩,
   .regular ⟨.polynomial 4,[450, 18, 447, 70, 69],⟨areaIndex (0,1,9),true,(34197/250000)⟩⟩, .regular ⟨.polynomial 60,[13, 116, 69, 29, 331],⟨areaIndex (1,2,4),true,(342417/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 4, 70, 423, 332],⟨areaIndex (1,2,7),true,(196131/1000000)⟩⟩, .regular ⟨.polynomial 62,[451, 30, 26, 1, 390],⟨areaIndex (0,2,4),true,(96333/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(96333/250000)⟩, ⟨areaIndex (1,2,7),true,(196131/1000000)⟩, ⟨areaIndex (1,2,4),true,(342417/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(34197/250000)⟩, ⟨areaIndex (2,7,9),false,(56189/250000)⟩, ⟨areaIndex (2,5,9),true,(4511/6250)⟩,
   ⟨areaIndex (2,5,7),true,(48079/125000)⟩, ⟨areaIndex (2,8,9),false,(57007/125000)⟩, ⟨areaIndex (2,4,7),true,(66967/200000)⟩,
   ⟨areaIndex (1,7,9),false,(91063/500000)⟩, ⟨areaIndex (1,7,8),false,(60201/250000)⟩, ⟨areaIndex (1,8,9),true,(47907/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 108,[452, 408, 443, 102, 26],⟨areaIndex (1,4,5),true,(108857/1000000)⟩⟩, .regular ⟨.polynomial 80,[1, 409, 444, 421, 27],⟨areaIndex (2,4,5),true,(5469/31250)⟩⟩,
   .regular ⟨.polynomial 11,[28, 388, 29, 422, 36],⟨areaIndex (0,2,4),false,(258379/500000)⟩⟩, .regular ⟨.polynomial 109,[446, 416, 30, 418, 401],⟨areaIndex (4,5,9),true,(49759/500000)⟩⟩,
   .regular ⟨.polynomial 110,[6, 38, 19, 424, 390],⟨areaIndex (1,4,8),true,(50909/250000)⟩⟩, .regular ⟨.polynomial 12,[456, 10, 27, 77, 395],⟨areaIndex (0,2,5),true,(367451/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[43, 49, 28, 409, 27],⟨areaIndex (5,8,9),true,(56263/250000)⟩⟩, .regular ⟨.polynomial 111,[48, 15, 36, 8, 69],⟨areaIndex (0,2,7),true,(119533/500000)⟩⟩,
   .regular ⟨.polynomial 112,[49, 104, 37, 442, 70],⟨areaIndex (0,3,7),true,(34463/250000)⟩⟩, .regular ⟨.polynomial 81,[50, 52, 449, 22, 30],⟨areaIndex (1,7,9),true,(136949/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[39, 411, 450, 110, 27],⟨areaIndex (4,7,9),true,(230257/1000000)⟩⟩, .regular ⟨.polynomial 82,[34, 412, 451, 414, 31],⟨areaIndex (0,7,8),true,(38407/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(38407/200000)⟩, ⟨areaIndex (4,7,9),true,(230257/1000000)⟩, ⟨areaIndex (1,7,9),true,(136949/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(34463/250000)⟩, ⟨areaIndex (0,2,7),true,(119533/500000)⟩, ⟨areaIndex (5,8,9),true,(56263/250000)⟩,
   ⟨areaIndex (0,2,5),true,(367451/1000000)⟩, ⟨areaIndex (1,4,8),true,(50909/250000)⟩, ⟨areaIndex (4,5,9),true,(49759/500000)⟩,
   ⟨areaIndex (0,2,4),false,(258379/500000)⟩, ⟨areaIndex (2,4,5),true,(5469/31250)⟩, ⟨areaIndex (1,4,5),true,(108857/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 114,[446, 18, 25, 437, 51],⟨areaIndex (1,2,7),true,(39589/200000)⟩⟩, .regular ⟨.polynomial 115,[0, 2, 3, 21, 75],⟨areaIndex (2,7,9),true,(83013/500000)⟩⟩,
   .regular ⟨.polynomial 116,[448, 3, 4, 110, 76],⟨areaIndex (3,7,9),true,(52203/500000)⟩⟩, .regular ⟨.polynomial 65,[28, 416, 5, 418, 35],⟨areaIndex (1,7,8),true,(109457/500000)⟩⟩,
   .regular ⟨.polynomial 65,[29, 417, 6, 419, 26],⟨areaIndex (5,7,9),true,(129501/500000)⟩⟩, .regular ⟨.polynomial 65,[27, 37, 7, 420, 418],⟨areaIndex (1,5,7),false,(30037/50000)⟩⟩,
   .regular ⟨.polynomial 117,[443, 1, 24, 3, 22],⟨areaIndex (3,5,7),true,(285843/1000000)⟩⟩, .regular ⟨.polynomial 66,[25, 420, 5, 422, 39],⟨areaIndex (2,7,8),true,(179751/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[1, 421, 5, 423, 40],⟨areaIndex (3,7,8),true,(127389/1000000)⟩⟩, .regular ⟨.polynomial 119,[63, 1, 9, 87, 31],⟨areaIndex (0,2,8),true,(244911/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[64, 56, 108, 17, 36],⟨areaIndex (0,4,8),true,(8667/40000)⟩⟩, .regular ⟨.polynomial 120,[49, 37, 65, 57, 109],⟨areaIndex (1,4,8),false,(252537/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(252537/1000000)⟩, ⟨areaIndex (0,4,8),true,(8667/40000)⟩, ⟨areaIndex (0,2,8),true,(244911/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(127389/1000000)⟩, ⟨areaIndex (2,7,8),true,(179751/1000000)⟩, ⟨areaIndex (3,5,7),true,(285843/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(30037/50000)⟩, ⟨areaIndex (5,7,9),true,(129501/500000)⟩, ⟨areaIndex (1,7,8),true,(109457/500000)⟩,
   ⟨areaIndex (3,7,9),true,(52203/500000)⟩, ⟨areaIndex (2,7,9),true,(83013/500000)⟩, ⟨areaIndex (1,2,7),true,(39589/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 121,[66, 17, 110, 60, 38],⟨areaIndex (0,5,8),true,(258027/1000000)⟩⟩, .regular ⟨.polynomial 122,[3, 433, 0, 445, 51],⟨areaIndex (2,5,8),true,(184011/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[52, 33, 112, 446, 60],⟨areaIndex (0,2,8),false,(331579/1000000)⟩⟩, .regular ⟨.polynomial 123,[5, 430, 15, 1, 46],⟨areaIndex (2,7,8),true,(181647/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[6, 429, 114, 0, 45],⟨areaIndex (2,8,9),true,(95287/250000)⟩⟩, .regular ⟨.polynomial 125,[6, 432, 17, 437, 74],⟨areaIndex (0,5,8),true,(5447/20000)⟩⟩,
   .regular ⟨.polynomial 125,[7, 433, 18, 438, 49],⟨areaIndex (4,7,8),true,(118809/1000000)⟩⟩, .regular ⟨.polynomial 126,[8, 432, 117, 0, 48],⟨areaIndex (4,8,9),true,(54547/200000)⟩⟩,
   .regular ⟨.polynomial 127,[2, 433, 118, 435, 50],⟨areaIndex (0,7,8),true,(50371/250000)⟩⟩, .regular ⟨.polynomial 128,[9, 40, 44, 453, 1],⟨areaIndex (1,2,8),false,(72899/250000)⟩⟩,
   .regular ⟨.polynomial 129,[29, 437, 18, 442, 79],⟨areaIndex (1,5,8),true,(70393/250000)⟩⟩, .regular ⟨.polynomial 130,[0, 436, 46, 438, 45],⟨areaIndex (5,8,9),true,(6419/25000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(6419/25000)⟩, ⟨areaIndex (1,5,8),true,(70393/250000)⟩, ⟨areaIndex (1,2,8),false,(72899/250000)⟩,
   ⟨areaIndex (0,7,8),true,(50371/250000)⟩, ⟨areaIndex (4,8,9),true,(54547/200000)⟩, ⟨areaIndex (4,7,8),true,(118809/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5447/20000)⟩, ⟨areaIndex (2,8,9),true,(95287/250000)⟩, ⟨areaIndex (2,7,8),true,(181647/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(331579/1000000)⟩, ⟨areaIndex (2,5,8),true,(184011/1000000)⟩, ⟨areaIndex (0,5,8),true,(258027/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 131,[456, 0, 7, 444, 60],⟨areaIndex (2,5,8),true,(186489/1000000)⟩⟩, .regular ⟨.polynomial 132,[0, 438, 8, 440, 55],⟨areaIndex (2,7,8),true,(185293/1000000)⟩⟩,
   .regular ⟨.polynomial 133,[73, 441, 17, 446, 83],⟨areaIndex (3,5,8),true,(132927/500000)⟩⟩, .regular ⟨.polynomial 134,[0, 440, 108, 442, 57],⟨areaIndex (3,7,8),true,(130569/1000000)⟩⟩,
   .regular ⟨.polynomial 135,[448, 441, 8, 443, 58],⟨areaIndex (4,7,8),true,(59693/500000)⟩⟩, .regular ⟨.polynomial 14,[71, 37, 63, 454, 436],⟨areaIndex (3,5,9),true,(124741/1000000)⟩⟩,
   .regular ⟨.polynomial 136,[72, 25, 482, 0, 436],⟨areaIndex (3,7,9),true,(3353/31250)⟩⟩, .regular ⟨.polynomial 137,[65, 444, 483, 7, 63],⟨areaIndex (0,8,9),true,(86531/250000)⟩⟩,
   .regular ⟨.polynomial 138,[59, 445, 34, 12, 58],⟨areaIndex (4,7,9),true,(31713/125000)⟩⟩, .regular ⟨.polynomial 139,[32, 72, 31, 497, 54, 42, 73],⟨areaIndex (1,2,9),true,(4557/31250)⟩⟩,
   .regular ⟨.polynomial 140,[5, 40, 8, 489, 466, 69, 65],⟨areaIndex (2,4,7),true,(167481/500000)⟩⟩, .regular ⟨.polynomial 141,[42, 487, 15, 88, 62, 14, 61],⟨areaIndex (0,4,7),true,(61241/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(61241/125000)⟩, ⟨areaIndex (2,4,7),true,(167481/500000)⟩, ⟨areaIndex (1,2,9),true,(4557/31250)⟩,
   ⟨areaIndex (4,7,9),true,(31713/125000)⟩, ⟨areaIndex (0,8,9),true,(86531/250000)⟩, ⟨areaIndex (3,7,9),true,(3353/31250)⟩,
   ⟨areaIndex (3,5,9),true,(124741/1000000)⟩, ⟨areaIndex (4,7,8),true,(59693/500000)⟩, ⟨areaIndex (3,7,8),true,(130569/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(132927/500000)⟩, ⟨areaIndex (2,7,8),true,(185293/1000000)⟩, ⟨areaIndex (2,5,8),true,(186489/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 142,[13, 488, 12, 89, 60, 15, 62],⟨areaIndex (0,5,7),true,(259673/500000)⟩⟩, .regular ⟨.polynomial 143,[81, 0, 464, 41, 47, 40, 77],⟨areaIndex (2,3,5),true,(48369/62500)⟩⟩,
   .regular ⟨.polynomial 144,[48, 17, 458, 42, 470, 1, 78],⟨areaIndex (2,5,8),true,(194561/1000000)⟩⟩, .regular ⟨.polynomial 145,[67, 21, 1, 93, 123, 496, 24],⟨areaIndex (1,3,5),true,(660339/1000000)⟩⟩,
   .regular ⟨.polynomial 146,[124, 19, 58, 94, 39, 22, 34],⟨areaIndex (0,2,8),true,(4369/15625)⟩⟩, .regular ⟨.polynomial 147,[36, 506, 493, 1, 75, 487, 74],⟨areaIndex (1,3,9),true,(322571/1000000)⟩⟩,
   .regular ⟨.polynomial 148,[7, 505, 6, 126, 46, 53, 36],⟨areaIndex (0,2,4),true,(77903/200000)⟩⟩, .regular ⟨.polynomial 149,[507, 478, 82, 71, 58, 87, 446],⟨areaIndex (0,2,3),true,(451851/1000000)⟩⟩,
   .regular ⟨.polynomial 150,[15, 0, 23, 88, 33, 481, 84],⟨areaIndex (2,3,8),true,(50429/125000)⟩⟩, .regular ⟨.polynomial 151,[8, 477, 460, 2, 24, 55, 76],⟨areaIndex (2,4,7),true,(187209/500000)⟩⟩,
   .regular ⟨.polynomial 152,[41, 3, 498, 56, 80, 0, 79],⟨areaIndex (2,4,9),true,(370003/500000)⟩⟩, .regular ⟨.polynomial 23,[23, 4, 15, 57, 81, 479, 445],⟨areaIndex (0,5,8),true,(146719/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(146719/500000)⟩, ⟨areaIndex (2,4,9),true,(370003/500000)⟩, ⟨areaIndex (2,4,7),true,(187209/500000)⟩,
   ⟨areaIndex (2,3,8),true,(50429/125000)⟩, ⟨areaIndex (0,2,3),true,(451851/1000000)⟩, ⟨areaIndex (0,2,4),true,(77903/200000)⟩,
   ⟨areaIndex (1,3,9),true,(322571/1000000)⟩, ⟨areaIndex (0,2,8),true,(4369/15625)⟩, ⟨areaIndex (1,3,5),true,(660339/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(194561/1000000)⟩, ⟨areaIndex (2,3,5),true,(48369/62500)⟩, ⟨areaIndex (0,5,7),true,(259673/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 153,[99, 446, 43, 92, 17, 58, 2],⟨areaIndex (3,5,9),false,(187587/500000)⟩⟩, .regular ⟨.polynomial 26,[464, 2, 462, 59, 44, 481, 108],⟨areaIndex (5,8,9),true,(261469/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[465, 3, 463, 60, 45, 482, 80],⟨areaIndex (2,4,7),true,(191617/500000)⟩⟩, .regular ⟨.polynomial 154,[471, 49, 1, 0, 59, 25, 109],⟨areaIndex (4,8,9),true,(71337/250000)⟩⟩,
   .regular ⟨.polynomial 154,[88, 110, 472, 50, 2, 1, 26],⟨areaIndex (4,5,9),false,(91309/500000)⟩⟩, .regular ⟨.polynomial 155,[87, 8, 95, 14, 4, 38, 72],⟨areaIndex (0,3,5),true,(573289/1000000)⟩⟩,
   .regular ⟨.polynomial 156,[21, 13, 506, 486, 93, 28, 73],⟨areaIndex (0,4,7),true,(61769/125000)⟩⟩, .regular ⟨.polynomial 157,[50, 14, 507, 16, 89, 29, 74],⟨areaIndex (0,5,7),true,(524961/1000000)⟩⟩,
   .regular ⟨.polynomial 158,[80, 11, 14, 17, 7, 34, 75],⟨areaIndex (1,3,5),true,(132541/200000)⟩⟩, .regular ⟨.polynomial 159,[24, 12, 26, 489, 482, 31, 76],⟨areaIndex (3,4,7),true,(142047/500000)⟩⟩,
   .regular ⟨.polynomial 160,[473, 102, 32, 485, 19, 0, 116],⟨areaIndex (3,4,8),true,(297001/1000000)⟩⟩, .regular ⟨.polynomial 161,[33, 484, 472, 103, 57, 0, 78],⟨areaIndex (3,4,7),true,(146469/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(146469/500000)⟩, ⟨areaIndex (3,4,8),true,(297001/1000000)⟩, ⟨areaIndex (3,4,7),true,(142047/500000)⟩,
   ⟨areaIndex (1,3,5),true,(132541/200000)⟩, ⟨areaIndex (0,5,7),true,(524961/1000000)⟩, ⟨areaIndex (0,4,7),true,(61769/125000)⟩,
   ⟨areaIndex (0,3,5),true,(573289/1000000)⟩, ⟨areaIndex (4,5,9),false,(91309/500000)⟩, ⟨areaIndex (4,8,9),true,(71337/250000)⟩,
   ⟨areaIndex (2,4,7),true,(191617/500000)⟩, ⟨areaIndex (5,8,9),true,(261469/1000000)⟩, ⟨areaIndex (3,5,9),false,(187587/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 162,[526, 32, 19, 506, 114, 497, 38],⟨areaIndex (0,3,7),true,(165107/1000000)⟩⟩, .regular ⟨.polynomial 163,[527, 1, 89, 6, 526, 10, 135],⟨areaIndex (0,2,3),true,(254981/500000)⟩⟩,
   .regular ⟨.polynomial 164,[81, 102, 21, 29, 30, 11, 33],⟨areaIndex (0,2,9),false,(371867/1000000)⟩⟩, .regular ⟨.polynomial 165,[0, 51, 29, 52, 78, 495, 11],⟨areaIndex (0,1,2),false,(173797/1000000)⟩⟩,
   .regular ⟨.polynomial 166,[58, 102, 527, 35, 117, 484, 8],⟨areaIndex (1,4,8),false,(24691/100000)⟩⟩, .regular ⟨.polynomial 93,[3, 485, 11, 497, 71, 6, 411],⟨areaIndex (0,4,8),true,(46279/200000)⟩⟩,
   .regular ⟨.polynomial 93,[412, 104, 4, 486, 12, 498, 72],⟨areaIndex (3,4,8),false,(353259/1000000)⟩⟩, .regular ⟨.polynomial 167,[5, 38, 504, 1, 6, 499, 0],⟨areaIndex (0,2,7),true,(34591/125000)⟩⟩,
   .regular ⟨.polynomial 168,[126, 106, 12, 500, 0, 488, 39],⟨areaIndex (0,2,5),false,(375961/1000000)⟩⟩, .regular ⟨.polynomial 168,[75, 40, 13, 501, 1, 489, 107],⟨areaIndex (2,5,7),true,(465899/1000000)⟩⟩,
   .regular ⟨.polynomial 168,[76, 41, 14, 502, 2, 490, 128],⟨areaIndex (0,4,8),true,(10081/40000)⟩⟩, .regular ⟨.polynomial 168,[129, 109, 77, 42, 3, 491, 503],⟨areaIndex (0,5,7),false,(107177/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(107177/200000)⟩, ⟨areaIndex (0,4,8),true,(10081/40000)⟩, ⟨areaIndex (2,5,7),true,(465899/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(375961/1000000)⟩, ⟨areaIndex (0,2,7),true,(34591/125000)⟩, ⟨areaIndex (3,4,8),false,(353259/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(46279/200000)⟩, ⟨areaIndex (1,4,8),false,(24691/100000)⟩, ⟨areaIndex (0,1,2),false,(173797/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(371867/1000000)⟩, ⟨areaIndex (0,2,3),true,(254981/500000)⟩, ⟨areaIndex (0,3,7),true,(165107/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 169,[67, 1, 524, 492, 106, 43, 0],⟨areaIndex (4,8,9),true,(316969/1000000)⟩⟩, .regular ⟨.polynomial 169,[1, 109, 68, 2, 525, 493, 107],⟨areaIndex (4,7,8),false,(15019/125000)⟩⟩,
   .regular ⟨.polynomial 71,[102, 494, 17, 506, 158, 15, 420],⟨areaIndex (1,4,8),true,(7019/31250)⟩⟩, .regular ⟨.polynomial 71,[421, 10, 103, 495, 18, 507, 159],⟨areaIndex (3,4,8),false,(353047/1000000)⟩⟩,
   .regular ⟨.polynomial 170,[104, 47, 513, 1, 522, 508, 0],⟨areaIndex (1,2,7),true,(26319/125000)⟩⟩, .regular ⟨.polynomial 171,[135, 12, 161, 48, 0, 497, 509],⟨areaIndex (1,5,7),false,(143421/250000)⟩⟩,
   .regular ⟨.polynomial 172,[474, 13, 162, 5, 102, 510, 498],⟨areaIndex (1,2,9),false,(7579/31250)⟩⟩, .regular ⟨.polynomial 173,[95, 14, 0, 5, 81, 511, 6],⟨areaIndex (1,2,7),false,(14177/62500)⟩⟩,
   .regular ⟨.polynomial 174,[164, 119, 543, 33, 16, 27, 11],⟨areaIndex (1,4,9),true,(853859/1000000)⟩⟩, .regular ⟨.polynomial 175,[9, 117, 496, 120, 33, 48, 60],⟨areaIndex (4,5,9),false,(28369/250000)⟩⟩,
   .regular ⟨.polynomial 176,[4, 480, 2, 0, 12, 1, 49],⟨areaIndex (1,2,5),false,(173401/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(173401/500000)⟩, ⟨areaIndex (4,5,9),false,(28369/250000)⟩, ⟨areaIndex (1,4,9),true,(853859/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(14177/62500)⟩, ⟨areaIndex (1,2,9),false,(7579/31250)⟩, ⟨areaIndex (1,5,7),false,(143421/250000)⟩,
   ⟨areaIndex (1,2,7),true,(26319/125000)⟩, ⟨areaIndex (3,4,8),false,(353047/1000000)⟩, ⟨areaIndex (1,4,8),true,(7019/31250)⟩,
   ⟨areaIndex (4,7,8),false,(15019/125000)⟩, ⟨areaIndex (4,8,9),true,(316969/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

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
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  exact false_of_endpoints (l := 167) (u := 0)
    (index := areaIndex (1,2,5)) (low := (180457/500000))
    (high := (173401/500000)) hb40
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmmmStage0
