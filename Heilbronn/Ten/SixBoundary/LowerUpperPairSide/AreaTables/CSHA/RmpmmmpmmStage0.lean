module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpmmStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3521540333/4000000000)⟩, ⟨areaIndex (2,5,7),false,(169136384147/250000000000)⟩, ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(15551209/16000000)⟩, ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,3,9),false,(1037834203/2000000000)⟩,
   ⟨areaIndex (1,2,4),false,(366687/500000)⟩, ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩, ⟨areaIndex (0,5,9),false,(873189/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(85195077/100000000)⟩, ⟨areaIndex (0,3,9),false,(580769/1000000)⟩, ⟨areaIndex (0,3,5),false,(873189/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(213/2000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(303299/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(193743810561/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(124413054521/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1037834203/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (366687/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (193743810561/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,4,5,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 5 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 1 2 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 1 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 9 1 4 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 0 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 0 5 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 0 1 3 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 7 0 4 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 4 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 3 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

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

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,5,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 3 5 7 8 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 8 0 1 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,3,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (1,8,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 47, 16],⟨areaIndex (0,4,7),false,(665951/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 51, 16],⟨areaIndex (0,8,9),false,(665951/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 49, 15],⟨areaIndex (0,5,7),false,(687189/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 49, 53, 51, 12],⟨areaIndex (0,5,8),true,(106213/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 35, 45, 36, 11],⟨areaIndex (3,5,7),true,(181841/1000000)⟩⟩, .regular ⟨.polynomial 5,[42, 32, 41, 33, 11],⟨areaIndex (4,8,9),true,(123387/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 19, 54, 20, 3],⟨areaIndex (5,8,9),true,(21659/200000)⟩⟩, .regular ⟨.polynomial 7,[36, 27, 31, 29, 9],⟨areaIndex (4,5,9),true,(94479/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 22, 33, 3, 9],⟨areaIndex (3,5,8),true,(24079/200000)⟩⟩, .regular ⟨.polynomial 9,[61, 1, 57, 30, 18],⟨areaIndex (3,5,9),true,(53349/500000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 22, 57, 4, 8],⟨areaIndex (4,7,9),true,(28537/250000)⟩⟩, .regular ⟨.polynomial 11,[59, 23, 58, 4, 9],⟨areaIndex (5,7,9),true,(2801/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(2801/25000)⟩, ⟨areaIndex (4,7,9),true,(28537/250000)⟩, ⟨areaIndex (3,5,9),true,(53349/500000)⟩,
   ⟨areaIndex (3,5,8),true,(24079/200000)⟩, ⟨areaIndex (4,5,9),true,(94479/1000000)⟩, ⟨areaIndex (5,8,9),true,(21659/200000)⟩,
   ⟨areaIndex (4,8,9),true,(123387/1000000)⟩, ⟨areaIndex (3,5,7),true,(181841/1000000)⟩, ⟨areaIndex (0,5,8),true,(106213/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(687189/1000000)⟩, ⟨areaIndex (0,8,9),false,(665951/1000000)⟩, ⟨areaIndex (0,4,7),false,(665951/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 61, 24, 63, 0, 62, 11],⟨areaIndex (5,8,9),true,(2511/20000)⟩⟩, .regular ⟨.polynomial 13,[58, 60, 44, 68, 54, 67, 23],⟨areaIndex (1,2,7),true,(11953/125000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 60, 42, 69, 51, 68, 23],⟨areaIndex (1,2,8),true,(63049/500000)⟩⟩, .regular ⟨.polynomial 15,[53, 61, 32, 70, 52, 63, 24],⟨areaIndex (1,5,8),true,(24843/200000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 76, 62, 57, 63, 56, 21],⟨areaIndex (0,7,8),true,(49277/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 76, 63, 55, 65, 54, 21],⟨areaIndex (0,5,8),true,(24091/200000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 7, 59, 67, 75, 39, 22],⟨areaIndex (0,3,7),true,(104643/1000000)⟩⟩, .regular ⟨.polynomial 19,[69, 7, 65, 37, 68, 33, 16],⟨areaIndex (4,8,9),true,(73421/500000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 32, 12, 3, 69, 34, 28],⟨areaIndex (4,7,8),true,(94483/1000000)⟩⟩, .regular ⟨.polynomial 21,[63, 33, 11, 56, 60, 35, 24],⟨areaIndex (3,7,8),true,(47473/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 69, 41],⟨areaIndex (0,3,9),true,(290643/1000000)⟩⟩, .regular ⟨.polynomial 23,[73, 32, 3],⟨areaIndex (0,8,9),false,(612109/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(612109/1000000)⟩, ⟨areaIndex (0,3,9),true,(290643/1000000)⟩, ⟨areaIndex (3,7,8),true,(47473/500000)⟩,
   ⟨areaIndex (4,7,8),true,(94483/1000000)⟩, ⟨areaIndex (4,8,9),true,(73421/500000)⟩, ⟨areaIndex (0,3,7),true,(104643/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24091/200000)⟩, ⟨areaIndex (0,7,8),true,(49277/500000)⟩, ⟨areaIndex (1,5,8),true,(24843/200000)⟩,
   ⟨areaIndex (1,2,8),true,(63049/500000)⟩, ⟨areaIndex (1,2,7),true,(11953/125000)⟩, ⟨areaIndex (5,8,9),true,(2511/20000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[32, 71, 12],⟨areaIndex (0,5,7),false,(668149/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 72, 37],⟨areaIndex (0,8,9),true,(142277/500000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 67, 57],⟨areaIndex (1,2,3),true,(35203/125000)⟩⟩, .regular ⟨.polynomial 27,[12, 64, 55],⟨areaIndex (1,2,4),true,(156049/500000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 63, 42],⟨areaIndex (1,5,7),true,(62043/200000)⟩⟩, .regular ⟨.polynomial 29,[60, 52, 7],⟨areaIndex (2,3,8),true,(140473/500000)⟩⟩,
   .regular ⟨.polynomial 30,[55, 30, 17],⟨areaIndex (2,8,9),false,(165459/250000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(35203/125000)⟩⟩,
   .regular ⟨.polynomial 32,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[62],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[45, 25, 16, 87, 91, 75, 5],⟨areaIndex (1,7,8),true,(58067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 54, 82, 16, 96, 8, 78],⟨areaIndex (1,2,7),true,(30801/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30801/250000)⟩, ⟨areaIndex (1,7,8),true,(58067/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(35203/125000)⟩, ⟨areaIndex (2,8,9),false,(165459/250000)⟩,
   ⟨areaIndex (2,3,8),true,(140473/500000)⟩, ⟨areaIndex (1,5,7),true,(62043/200000)⟩, ⟨areaIndex (1,2,4),true,(156049/500000)⟩,
   ⟨areaIndex (1,2,3),true,(35203/125000)⟩, ⟨areaIndex (0,8,9),true,(142277/500000)⟩, ⟨areaIndex (0,5,7),false,(668149/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[45, 16, 10, 86, 97, 8, 79],⟨areaIndex (1,2,8),true,(166179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 51, 20, 19, 86, 29, 26],⟨areaIndex (4,8,9),true,(5671/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[14, 50, 85, 21, 87, 0],⟨areaIndex (4,7,9),true,(133013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[15, 51, 86, 22, 87, 26],⟨areaIndex (5,7,9),true,(124517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[47, 71, 81, 4, 8, 7],⟨areaIndex (2,5,7),false,(614003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[47, 69, 78, 4, 48, 7],⟨areaIndex (2,3,8),false,(62249/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[47, 61, 76, 83, 98, 95, 16],⟨areaIndex (0,7,8),true,(12733/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[47, 5, 76, 80, 101, 94, 91],⟨areaIndex (0,5,8),true,(31111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[48, 6, 77, 81, 99, 53],⟨areaIndex (0,8,9),false,(282487/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[49, 7, 78, 82, 49],⟨areaIndex (1,8,9),false,(154757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 58, 80, 11, 88, 37, 36],⟨areaIndex (3,5,7),true,(91929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 0, 73, 78, 108, 107, 105],⟨areaIndex (0,1,7),true,(59559/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(59559/500000)⟩, ⟨areaIndex (3,5,7),true,(91929/500000)⟩, ⟨areaIndex (1,8,9),false,(154757/250000)⟩,
   ⟨areaIndex (0,8,9),false,(282487/500000)⟩, ⟨areaIndex (0,5,8),true,(31111/200000)⟩, ⟨areaIndex (0,7,8),true,(12733/100000)⟩,
   ⟨areaIndex (2,3,8),false,(62249/100000)⟩, ⟨areaIndex (2,5,7),false,(614003/1000000)⟩, ⟨areaIndex (5,7,9),true,(124517/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(133013/1000000)⟩, ⟨areaIndex (4,8,9),true,(5671/31250)⟩, ⟨areaIndex (1,2,8),true,(166179/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[15, 1, 74, 79, 78, 72],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 40, 74, 19, 110, 109, 107],⟨areaIndex (0,1,8),true,(50853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 64, 73, 75, 82, 3],⟨areaIndex (3,5,8),true,(33241/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[20, 63, 2, 74, 83, 0, 41],⟨areaIndex (3,5,7),true,(6037/31250)⟩⟩,
   .regular ⟨.polynomial 34,[31, 64],⟨areaIndex (0,4,9),true,(694333/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 65],⟨areaIndex (1,4,9),true,(694333/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 68],⟨areaIndex (2,3,5),true,(173699/250000)⟩⟩, .regular ⟨.polynomial 0,[64, 102, 16],⟨areaIndex (0,4,7),false,(312969/500000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 13, 70],⟨areaIndex (0,5,7),true,(75177/200000)⟩⟩, .regular ⟨.polynomial 2,[65, 104, 17],⟨areaIndex (0,5,7),false,(81959/125000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 105, 70],⟨areaIndex (0,8,9),true,(31333/100000)⟩⟩, .regular ⟨.polynomial 39,[23, 100, 90],⟨areaIndex (1,2,3),true,(77301/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(77301/250000)⟩, ⟨areaIndex (0,8,9),true,(31333/100000)⟩, ⟨areaIndex (0,5,7),false,(81959/125000)⟩,
   ⟨areaIndex (0,5,7),true,(75177/200000)⟩, ⟨areaIndex (0,4,7),false,(312969/500000)⟩, ⟨areaIndex (2,3,5),true,(173699/250000)⟩,
   ⟨areaIndex (1,4,9),true,(694333/1000000)⟩, ⟨areaIndex (0,4,9),true,(694333/1000000)⟩, ⟨areaIndex (3,5,7),true,(6037/31250)⟩,
   ⟨areaIndex (3,5,8),true,(33241/250000)⟩, ⟨areaIndex (0,1,8),true,(50853/500000)⟩, ⟨areaIndex (2,7,9),true,(99767/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[23, 97, 88],⟨areaIndex (1,2,4),true,(352179/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 87, 29, 92, 28],⟨areaIndex (1,2,7),true,(12399/100000)⟩⟩,
   .regular ⟨.polynomial 42,[121, 24, 9, 99, 66],⟨areaIndex (0,4,8),true,(939/10000)⟩⟩, .regular ⟨.polynomial 43,[121, 87, 111, 31, 66],⟨areaIndex (0,2,5),true,(66873/250000)⟩⟩,
   .regular ⟨.polynomial 6,[20, 24, 112, 78, 6],⟨areaIndex (5,8,9),true,(127977/1000000)⟩⟩, .regular ⟨.polynomial 7,[94, 55, 89, 87, 32],⟨areaIndex (4,5,9),true,(5199/50000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 80, 91, 14, 25],⟨areaIndex (3,5,8),true,(134497/1000000)⟩⟩, .regular ⟨.polynomial 44,[122, 28, 114, 13, 76],⟨areaIndex (1,7,9),true,(47609/500000)⟩⟩,
   .regular ⟨.polynomial 9,[45, 2, 116, 89, 77],⟨areaIndex (3,5,9),true,(11123/100000)⟩⟩, .regular ⟨.polynomial 10,[16, 81, 116, 31, 24],⟨areaIndex (4,7,9),true,(28833/200000)⟩⟩,
   .regular ⟨.polynomial 11,[118, 82, 117, 5, 25],⟨areaIndex (5,7,9),true,(27061/200000)⟩⟩, .regular ⟨.polynomial 12,[85, 18, 83, 122, 0, 8, 15],⟨areaIndex (5,8,9),true,(137277/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(137277/1000000)⟩, ⟨areaIndex (5,7,9),true,(27061/200000)⟩, ⟨areaIndex (4,7,9),true,(28833/200000)⟩,
   ⟨areaIndex (3,5,9),true,(11123/100000)⟩, ⟨areaIndex (1,7,9),true,(47609/500000)⟩, ⟨areaIndex (3,5,8),true,(134497/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(5199/50000)⟩, ⟨areaIndex (5,8,9),true,(127977/1000000)⟩, ⟨areaIndex (0,2,5),true,(66873/250000)⟩,
   ⟨areaIndex (0,4,8),true,(939/10000)⟩, ⟨areaIndex (1,2,7),true,(12399/100000)⟩, ⟨areaIndex (1,2,4),true,(352179/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[110, 13, 89, 127, 109, 120, 81],⟨areaIndex (1,5,8),true,(128507/1000000)⟩⟩, .regular ⟨.polynomial 45,[87, 103, 85, 18, 1, 104, 31],⟨areaIndex (5,7,9),true,(27641/200000)⟩⟩,
   .regular ⟨.polynomial 46,[132, 36, 122, 111, 129, 91, 77],⟨areaIndex (0,4,8),true,(11959/125000)⟩⟩, .regular ⟨.polynomial 18,[135, 5, 116, 22, 27, 96, 79],⟨areaIndex (0,3,7),true,(113373/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[127, 88, 10, 33, 23, 90, 84],⟨areaIndex (4,7,8),true,(49509/500000)⟩⟩, .regular ⟨.polynomial 21,[119, 89, 8, 42, 116, 91, 80],⟨areaIndex (3,7,8),true,(98027/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 125, 97],⟨areaIndex (0,3,9),true,(299373/1000000)⟩⟩, .regular ⟨.polynomial 47,[4, 36, 2],⟨areaIndex (0,4,7),true,(16101/50000)⟩⟩,
   .regular ⟨.polynomial 24,[88, 127, 6],⟨areaIndex (0,5,7),false,(10031/15625)⟩⟩, .regular ⟨.polynomial 26,[19, 122, 112],⟨areaIndex (1,2,3),true,(30999/100000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 47, 96],⟨areaIndex (1,5,7),true,(337641/1000000)⟩⟩, .regular ⟨.polynomial 48,[48, 15, 95],⟨areaIndex (1,8,9),true,(9511/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(9511/31250)⟩, ⟨areaIndex (1,5,7),true,(337641/1000000)⟩, ⟨areaIndex (1,2,3),true,(30999/100000)⟩,
   ⟨areaIndex (0,5,7),false,(10031/15625)⟩, ⟨areaIndex (0,4,7),true,(16101/50000)⟩, ⟨areaIndex (0,3,9),true,(299373/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(98027/1000000)⟩, ⟨areaIndex (4,7,8),true,(49509/500000)⟩, ⟨areaIndex (0,3,7),true,(113373/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(11959/125000)⟩, ⟨areaIndex (5,7,9),true,(27641/200000)⟩, ⟨areaIndex (1,5,8),true,(128507/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[109, 84, 12],⟨areaIndex (2,8,9),false,(650109/1000000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(30999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[97, 19, 42, 139, 38, 127, 3],⟨areaIndex (1,7,8),true,(61539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[97, 106, 134, 11, 148, 5, 130],⟨areaIndex (1,2,7),true,(127747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[97, 18, 135, 8, 143, 34],⟨areaIndex (1,7,9),true,(96847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[98, 51, 30, 14, 150, 28, 132],⟨areaIndex (1,2,8),true,(1177/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 104, 47, 46, 37, 24, 20],⟨areaIndex (4,8,9),true,(199237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[99, 17, 138, 34, 27, 91],⟨areaIndex (2,5,7),false,(302469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[100, 18, 139, 35, 146, 116],⟨areaIndex (2,7,9),true,(5229/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[48, 105, 140, 50, 40, 2],⟨areaIndex (4,7,9),true,(147089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[99, 113, 5, 135, 44, 147, 35],⟨areaIndex (0,7,8),true,(134047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[99, 4, 11, 132, 150, 104],⟨areaIndex (0,8,9),false,(272781/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(272781/500000)⟩, ⟨areaIndex (0,7,8),true,(134047/1000000)⟩, ⟨areaIndex (4,7,9),true,(147089/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(5229/50000)⟩, ⟨areaIndex (2,5,7),false,(302469/500000)⟩, ⟨areaIndex (4,8,9),true,(199237/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(1177/6250)⟩, ⟨areaIndex (1,7,9),true,(96847/1000000)⟩, ⟨areaIndex (1,2,7),true,(127747/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(61539/500000)⟩, ⟨areaIndex (1,2,5),true,(30999/100000)⟩, ⟨areaIndex (2,8,9),false,(650109/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 110, 119, 121, 41, 44],⟨areaIndex (3,5,8),true,(136513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[12, 109, 4, 120, 42, 0, 28],⟨areaIndex (3,5,7),true,(198777/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 110],⟨areaIndex (0,4,9),true,(174717/250000)⟩⟩, .regular ⟨.polynomial 35,[22, 111],⟨areaIndex (1,4,9),true,(174717/250000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 114],⟨areaIndex (2,3,5),true,(697877/1000000)⟩⟩, .regular ⟨.polynomial 0,[110, 148, 7],⟨areaIndex (0,4,7),false,(305931/500000)⟩⟩,
   .regular ⟨.polynomial 37,[58, 7, 116],⟨areaIndex (0,5,7),true,(191301/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 150, 115],⟨areaIndex (0,8,9),true,(320047/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 145, 135],⟨areaIndex (1,2,3),true,(313747/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 142, 133],⟨areaIndex (1,2,4),true,(4679/12500)⟩⟩,
   .regular ⟨.polynomial 49,[147, 17, 125],⟨areaIndex (1,3,9),true,(282847/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 133, 21, 138, 74],⟨areaIndex (1,2,7),true,(16037/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(16037/125000)⟩, ⟨areaIndex (1,3,9),true,(282847/1000000)⟩, ⟨areaIndex (1,2,4),true,(4679/12500)⟩,
   ⟨areaIndex (1,2,3),true,(313747/1000000)⟩, ⟨areaIndex (0,8,9),true,(320047/1000000)⟩, ⟨areaIndex (0,5,7),true,(191301/500000)⟩,
   ⟨areaIndex (0,4,7),false,(305931/500000)⟩, ⟨areaIndex (2,3,5),true,(697877/1000000)⟩, ⟨areaIndex (1,4,9),true,(174717/250000)⟩,
   ⟨areaIndex (0,4,9),true,(174717/250000)⟩, ⟨areaIndex (3,5,7),true,(198777/1000000)⟩, ⟨areaIndex (3,5,8),true,(136513/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[167, 17, 9, 145, 112],⟨areaIndex (0,4,8),true,(96489/1000000)⟩⟩, .regular ⟨.polynomial 43,[167, 133, 157, 23, 112],⟨areaIndex (0,2,5),true,(143873/500000)⟩⟩,
   .regular ⟨.polynomial 7,[139, 41, 134, 132, 77],⟨areaIndex (4,5,9),true,(843/8000)⟩⟩, .regular ⟨.polynomial 8,[10, 125, 136, 13, 19],⟨areaIndex (3,5,8),true,(68923/500000)⟩⟩,
   .regular ⟨.polynomial 44,[167, 18, 159, 12, 121],⟨areaIndex (1,7,9),true,(97769/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 2, 161, 134, 122],⟨areaIndex (3,5,9),true,(56393/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 126, 161, 23, 18],⟨areaIndex (4,7,9),true,(19137/125000)⟩⟩, .regular ⟨.polynomial 11,[163, 127, 162, 43, 19],⟨areaIndex (5,7,9),true,(17713/125000)⟩⟩,
   .regular ⟨.polynomial 12,[130, 17, 128, 167, 0, 7, 14],⟨areaIndex (5,8,9),true,(71353/500000)⟩⟩, .regular ⟨.polynomial 15,[155, 13, 134, 172, 154, 165, 126],⟨areaIndex (1,5,8),true,(129347/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[176, 27, 166, 155, 173, 135, 121],⟨areaIndex (0,4,8),true,(24343/250000)⟩⟩, .regular ⟨.polynomial 18,[179, 4, 160, 20, 71, 140, 123],⟨areaIndex (0,3,7),true,(115623/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(115623/1000000)⟩, ⟨areaIndex (0,4,8),true,(24343/250000)⟩, ⟨areaIndex (1,5,8),true,(129347/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(71353/500000)⟩, ⟨areaIndex (5,7,9),true,(17713/125000)⟩, ⟨areaIndex (4,7,9),true,(19137/125000)⟩,
   ⟨areaIndex (3,5,9),true,(56393/500000)⟩, ⟨areaIndex (1,7,9),true,(97769/1000000)⟩, ⟨areaIndex (3,5,8),true,(68923/500000)⟩,
   ⟨areaIndex (4,5,9),true,(843/8000)⟩, ⟨areaIndex (0,2,5),true,(143873/500000)⟩, ⟨areaIndex (0,4,8),true,(96489/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[171, 132, 9, 25, 21, 134, 128],⟨areaIndex (4,7,8),true,(20103/200000)⟩⟩, .regular ⟨.polynomial 21,[163, 133, 7, 34, 14, 135, 124],⟨areaIndex (3,7,8),true,(99387/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 169, 141],⟨areaIndex (0,3,9),true,(301623/1000000)⟩⟩, .regular ⟨.polynomial 47,[4, 28, 2],⟨areaIndex (0,4,7),true,(165967/500000)⟩⟩,
   .regular ⟨.polynomial 24,[132, 171, 8],⟨areaIndex (0,5,7),false,(127697/200000)⟩⟩, .regular ⟨.polynomial 26,[17, 166, 156],⟨areaIndex (1,2,3),true,(39287/125000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 39, 140],⟨areaIndex (1,5,7),true,(13817/40000)⟩⟩, .regular ⟨.polynomial 48,[40, 14, 139],⟨areaIndex (1,8,9),true,(313847/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[153, 128, 11],⟨areaIndex (2,8,9),false,(16117/25000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(39287/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[141, 18, 86, 183, 82, 171, 3],⟨areaIndex (1,7,8),true,(124007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[140, 16, 178, 7, 186, 31],⟨areaIndex (1,7,9),true,(49323/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(49323/500000)⟩, ⟨areaIndex (1,7,8),true,(124007/1000000)⟩, ⟨areaIndex (1,2,5),true,(39287/125000)⟩,
   ⟨areaIndex (2,8,9),false,(16117/25000)⟩, ⟨areaIndex (1,8,9),true,(313847/1000000)⟩, ⟨areaIndex (1,5,7),true,(13817/40000)⟩,
   ⟨areaIndex (1,2,3),true,(39287/125000)⟩, ⟨areaIndex (0,5,7),false,(127697/200000)⟩, ⟨areaIndex (0,4,7),true,(165967/500000)⟩,
   ⟨areaIndex (0,3,9),true,(301623/1000000)⟩, ⟨areaIndex (3,7,8),true,(99387/1000000)⟩, ⟨areaIndex (4,7,8),true,(20103/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[141, 41, 28, 13, 193, 26, 175],⟨areaIndex (1,2,8),true,(198681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[8, 147, 38, 89, 23, 41],⟨areaIndex (2,5,8),false,(347909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 148, 39, 90, 35, 23, 19],⟨areaIndex (4,8,9),true,(203447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[143, 19, 182, 32, 189, 159],⟨areaIndex (2,7,9),true,(26339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[40, 148, 183, 41, 26, 2, 136],⟨areaIndex (2,5,7),false,(590489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[41, 149, 184, 42, 38, 2],⟨areaIndex (4,7,9),true,(76907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[143, 157, 6, 179, 88, 191, 34],⟨areaIndex (0,7,8),true,(135251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[143, 4, 11, 176, 194, 148],⟨areaIndex (0,8,9),false,(540961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[107, 42, 166, 171, 14, 10],⟨areaIndex (1,2,7),true,(64453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 155, 164, 166, 40, 43],⟨areaIndex (3,5,8),true,(141219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[13, 154, 6, 165, 41, 0, 28],⟨areaIndex (3,5,7),true,(50459/250000)⟩⟩, .regular ⟨.polynomial 34,[22, 155],⟨areaIndex (0,4,9),true,(140073/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(140073/200000)⟩, ⟨areaIndex (3,5,7),true,(50459/250000)⟩, ⟨areaIndex (3,5,8),true,(141219/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(64453/500000)⟩, ⟨areaIndex (0,8,9),false,(540961/1000000)⟩, ⟨areaIndex (0,7,8),true,(135251/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(76907/500000)⟩, ⟨areaIndex (2,5,7),false,(590489/1000000)⟩, ⟨areaIndex (2,7,9),true,(26339/250000)⟩,
   ⟨areaIndex (4,8,9),true,(203447/1000000)⟩, ⟨areaIndex (2,5,8),false,(347909/1000000)⟩, ⟨areaIndex (1,2,8),true,(198681/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[23, 156],⟨areaIndex (1,4,9),true,(140073/200000)⟩⟩, .regular ⟨.polynomial 36,[23, 159],⟨areaIndex (2,3,5),true,(699237/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[155, 193, 8],⟨areaIndex (0,4,7),false,(605137/1000000)⟩⟩, .regular ⟨.polynomial 37,[103, 8, 161],⟨areaIndex (0,5,7),true,(191903/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 195, 160],⟨areaIndex (0,8,9),true,(321251/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 190, 180],⟨areaIndex (1,2,3),true,(157453/500000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 187, 178],⟨areaIndex (1,2,4),true,(384681/1000000)⟩⟩, .regular ⟨.polynomial 49,[192, 19, 170],⟨areaIndex (1,3,9),true,(142323/500000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 178, 22, 183, 119],⟨areaIndex (1,2,7),true,(64547/500000)⟩⟩, .regular ⟨.polynomial 43,[211, 177, 201, 23, 156],⟨areaIndex (0,2,5),true,(14541/50000)⟩⟩,
   .regular ⟨.polynomial 7,[183, 40, 178, 176, 121],⟨areaIndex (4,5,9),true,(105853/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 169, 180, 12, 18],⟨areaIndex (3,5,8),true,(28383/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(28383/200000)⟩, ⟨areaIndex (4,5,9),true,(105853/1000000)⟩, ⟨areaIndex (0,2,5),true,(14541/50000)⟩,
   ⟨areaIndex (1,2,7),true,(64547/500000)⟩, ⟨areaIndex (1,3,9),true,(142323/500000)⟩, ⟨areaIndex (1,2,4),true,(384681/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(157453/500000)⟩, ⟨areaIndex (0,8,9),true,(321251/1000000)⟩, ⟨areaIndex (0,5,7),true,(191903/500000)⟩,
   ⟨areaIndex (0,4,7),false,(605137/1000000)⟩, ⟨areaIndex (2,3,5),true,(699237/1000000)⟩, ⟨areaIndex (1,4,9),true,(140073/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 44,[211, 18, 203, 11, 165],⟨areaIndex (1,7,9),true,(49457/500000)⟩⟩, .regular ⟨.polynomial 9,[34, 2, 205, 178, 166],⟨areaIndex (3,5,9),true,(113233/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 170, 205, 23, 18],⟨areaIndex (4,7,9),true,(155379/1000000)⟩⟩, .regular ⟨.polynomial 11,[207, 171, 206, 42, 19],⟨areaIndex (5,7,9),true,(143843/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[174, 16, 172, 211, 0, 41, 13],⟨areaIndex (5,8,9),true,(145073/1000000)⟩⟩, .regular ⟨.polynomial 15,[199, 12, 178, 216, 198, 209, 170],⟨areaIndex (1,5,8),true,(129497/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[220, 27, 210, 199, 217, 179, 165],⟨areaIndex (0,4,8),true,(3911/40000)⟩⟩, .regular ⟨.polynomial 18,[223, 4, 204, 19, 115, 184, 167],⟨areaIndex (0,3,7),true,(58117/500000)⟩⟩,
   .regular ⟨.polynomial 20,[215, 176, 9, 25, 20, 178, 172],⟨areaIndex (4,7,8),true,(50447/500000)⟩⟩, .regular ⟨.polynomial 21,[207, 177, 7, 34, 13, 179, 168],⟨areaIndex (3,7,8),true,(24931/250000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 213, 185],⟨areaIndex (0,3,9),true,(151117/500000)⟩⟩, .regular ⟨.polynomial 47,[4, 28, 2],⟨areaIndex (0,4,7),true,(2087/6250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(2087/6250)⟩, ⟨areaIndex (0,3,9),true,(151117/500000)⟩, ⟨areaIndex (3,7,8),true,(24931/250000)⟩,
   ⟨areaIndex (4,7,8),true,(50447/500000)⟩, ⟨areaIndex (0,3,7),true,(58117/500000)⟩, ⟨areaIndex (0,4,8),true,(3911/40000)⟩,
   ⟨areaIndex (1,5,8),true,(129497/1000000)⟩, ⟨areaIndex (5,8,9),true,(145073/1000000)⟩, ⟨areaIndex (5,7,9),true,(143843/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(155379/1000000)⟩, ⟨areaIndex (3,5,9),true,(113233/1000000)⟩, ⟨areaIndex (1,7,9),true,(49457/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[176, 215, 8],⟨areaIndex (0,5,7),false,(318173/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 210, 200],⟨areaIndex (1,2,3),true,(157547/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 39, 184],⟨areaIndex (1,5,7),true,(43313/125000)⟩⟩, .regular ⟨.polynomial 48,[40, 14, 183],⟨areaIndex (1,8,9),true,(315921/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[197, 172, 11],⟨areaIndex (2,8,9),false,(642313/1000000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(157547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[185, 18, 130, 227, 126, 215, 3],⟨areaIndex (1,7,8),true,(31061/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[184, 16, 222, 7, 230, 30],⟨areaIndex (1,7,9),true,(99143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[185, 41, 27, 13, 237, 25, 219],⟨areaIndex (1,2,8),true,(101493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[8, 191, 38, 133, 23, 40],⟨areaIndex (2,5,8),false,(67237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 192, 39, 134, 34, 23, 19],⟨areaIndex (4,8,9),true,(40969/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[187, 19, 226, 31, 233, 203],⟨areaIndex (2,7,9),true,(105831/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(105831/1000000)⟩, ⟨areaIndex (4,8,9),true,(40969/200000)⟩, ⟨areaIndex (2,5,8),false,(67237/200000)⟩,
   ⟨areaIndex (1,2,8),true,(101493/500000)⟩, ⟨areaIndex (1,7,9),true,(99143/1000000)⟩, ⟨areaIndex (1,7,8),true,(31061/250000)⟩,
   ⟨areaIndex (1,2,5),true,(157547/500000)⟩, ⟨areaIndex (2,8,9),false,(642313/1000000)⟩, ⟨areaIndex (1,8,9),true,(315921/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(43313/125000)⟩, ⟨areaIndex (1,2,3),true,(157547/500000)⟩, ⟨areaIndex (0,5,7),false,(318173/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[40, 192, 227, 41, 26, 2, 180],⟨areaIndex (2,5,7),false,(14637/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[41, 193, 228, 42, 37, 2],⟨areaIndex (4,7,9),true,(7781/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[187, 201, 6, 223, 132, 235, 33],⟨areaIndex (0,7,8),true,(135467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[187, 4, 11, 220, 238, 192],⟨areaIndex (0,8,9),false,(539433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[151, 41, 210, 215, 14, 10],⟨areaIndex (1,2,7),true,(129233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 199, 208, 210, 39, 42],⟨areaIndex (3,5,8),true,(14313/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[13, 198, 6, 209, 40, 0, 28],⟨areaIndex (3,5,7),true,(101503/500000)⟩⟩, .regular ⟨.polynomial 34,[22, 199],⟨areaIndex (0,4,9),true,(87593/125000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 200],⟨areaIndex (1,4,9),true,(87593/125000)⟩⟩, .regular ⟨.polynomial 36,[23, 203],⟨areaIndex (2,3,5),true,(349787/500000)⟩⟩,
   .regular ⟨.polynomial 0,[199, 237, 8],⟨areaIndex (0,4,7),false,(603331/1000000)⟩⟩, .regular ⟨.polynomial 37,[147, 8, 205],⟨areaIndex (0,5,7),true,(192011/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(192011/500000)⟩, ⟨areaIndex (0,4,7),false,(603331/1000000)⟩, ⟨areaIndex (2,3,5),true,(349787/500000)⟩,
   ⟨areaIndex (1,4,9),true,(87593/125000)⟩, ⟨areaIndex (0,4,9),true,(87593/125000)⟩, ⟨areaIndex (3,5,7),true,(101503/500000)⟩,
   ⟨areaIndex (3,5,8),true,(14313/100000)⟩, ⟨areaIndex (1,2,7),true,(129233/1000000)⟩, ⟨areaIndex (0,8,9),false,(539433/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(135467/1000000)⟩, ⟨areaIndex (4,7,9),true,(7781/50000)⟩, ⟨areaIndex (2,5,7),false,(14637/25000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[9, 239, 204],⟨areaIndex (0,8,9),true,(321467/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 234, 224],⟨areaIndex (1,2,3),true,(315233/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 231, 222],⟨areaIndex (1,2,4),true,(194493/500000)⟩⟩, .regular ⟨.polynomial 49,[236, 19, 214],⟨areaIndex (1,3,9),true,(285143/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 222, 22, 227, 163],⟨areaIndex (1,2,7),true,(32319/250000)⟩⟩, .regular ⟨.polynomial 43,[255, 221, 245, 23, 200],⟨areaIndex (0,2,5),true,(29139/100000)⟩⟩,
   .regular ⟨.polynomial 7,[227, 40, 222, 220, 165],⟨areaIndex (4,5,9),true,(105991/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 213, 224, 12, 18],⟨areaIndex (3,5,8),true,(143369/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[255, 18, 247, 11, 209],⟨areaIndex (1,7,9),true,(99219/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 2, 249, 222, 210],⟨areaIndex (3,5,9),true,(56679/500000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 214, 249, 23, 18],⟨areaIndex (4,7,9),true,(78063/500000)⟩⟩, .regular ⟨.polynomial 11,[251, 215, 250, 42, 19],⟨areaIndex (5,7,9),true,(72329/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(72329/500000)⟩, ⟨areaIndex (4,7,9),true,(78063/500000)⟩, ⟨areaIndex (3,5,9),true,(56679/500000)⟩,
   ⟨areaIndex (1,7,9),true,(99219/1000000)⟩, ⟨areaIndex (3,5,8),true,(143369/1000000)⟩, ⟨areaIndex (4,5,9),true,(105991/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(29139/100000)⟩, ⟨areaIndex (1,2,7),true,(32319/250000)⟩, ⟨areaIndex (1,3,9),true,(285143/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(194493/500000)⟩, ⟨areaIndex (1,2,3),true,(315233/1000000)⟩, ⟨areaIndex (0,8,9),true,(321467/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[218, 16, 216, 255, 0, 41, 13],⟨areaIndex (5,8,9),true,(72897/500000)⟩⟩, .regular ⟨.polynomial 15,[243, 12, 222, 260, 242, 253, 214],⟨areaIndex (1,5,8),true,(32381/250000)⟩⟩,
   .regular ⟨.polynomial 46,[264, 27, 254, 243, 261, 223, 209],⟨areaIndex (0,4,8),true,(97909/1000000)⟩⟩, .regular ⟨.polynomial 18,[267, 4, 248, 19, 159, 228, 211],⟨areaIndex (0,3,7),true,(58211/500000)⟩⟩,
   .regular ⟨.polynomial 20,[259, 220, 9, 25, 20, 222, 216],⟨areaIndex (4,7,8),true,(50491/500000)⟩⟩, .regular ⟨.polynomial 21,[251, 221, 7, 34, 13, 223, 212],⟨areaIndex (3,7,8),true,(19963/200000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 257, 229],⟨areaIndex (0,3,9),true,(151211/500000)⟩⟩, .regular ⟨.polynomial 47,[4, 28, 2],⟨areaIndex (0,4,7),true,(167179/500000)⟩⟩,
   .regular ⟨.polynomial 24,[220, 259, 8],⟨areaIndex (0,5,7),false,(635531/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 254, 244],⟨areaIndex (1,2,3),true,(78819/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 39, 228],⟨areaIndex (1,5,7),true,(21673/62500)⟩⟩, .regular ⟨.polynomial 48,[40, 14, 227],⟨areaIndex (1,8,9),true,(316463/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(316463/1000000)⟩, ⟨areaIndex (1,5,7),true,(21673/62500)⟩, ⟨areaIndex (1,2,3),true,(78819/250000)⟩,
   ⟨areaIndex (0,5,7),false,(635531/1000000)⟩, ⟨areaIndex (0,4,7),true,(167179/500000)⟩, ⟨areaIndex (0,3,9),true,(151211/500000)⟩,
   ⟨areaIndex (3,7,8),true,(19963/200000)⟩, ⟨areaIndex (4,7,8),true,(50491/500000)⟩, ⟨areaIndex (0,3,7),true,(58211/500000)⟩,
   ⟨areaIndex (0,4,8),true,(97909/1000000)⟩, ⟨areaIndex (1,5,8),true,(32381/250000)⟩, ⟨areaIndex (5,8,9),true,(72897/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[241, 216, 11],⟨areaIndex (2,8,9),false,(80199/125000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(78819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[229, 18, 174, 271, 170, 259, 3],⟨areaIndex (1,7,8),true,(31079/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[228, 16, 266, 7, 274, 30],⟨areaIndex (1,7,9),true,(99293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[229, 41, 27, 13, 281, 25, 263],⟨areaIndex (1,2,8),true,(51171/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[8, 235, 38, 177, 23, 40],⟨areaIndex (2,5,8),false,(166183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 236, 39, 178, 34, 23, 19],⟨areaIndex (4,8,9),true,(41059/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[231, 19, 270, 31, 277, 247],⟨areaIndex (2,7,9),true,(26503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[40, 236, 271, 41, 26, 2, 224],⟨areaIndex (2,5,7),false,(583887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[41, 237, 272, 42, 37, 2],⟨areaIndex (4,7,9),true,(39051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[231, 245, 6, 267, 176, 279, 33],⟨areaIndex (0,7,8),true,(27101/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[231, 4, 11, 264, 282, 236],⟨areaIndex (0,8,9),false,(269471/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(269471/500000)⟩, ⟨areaIndex (0,7,8),true,(27101/200000)⟩, ⟨areaIndex (4,7,9),true,(39051/250000)⟩,
   ⟨areaIndex (2,5,7),false,(583887/1000000)⟩, ⟨areaIndex (2,7,9),true,(26503/250000)⟩, ⟨areaIndex (4,8,9),true,(41059/200000)⟩,
   ⟨areaIndex (2,5,8),false,(166183/500000)⟩, ⟨areaIndex (1,2,8),true,(51171/250000)⟩, ⟨areaIndex (1,7,9),true,(99293/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(31079/250000)⟩, ⟨areaIndex (1,2,5),true,(78819/250000)⟩, ⟨areaIndex (2,8,9),false,(80199/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[195, 41, 254, 259, 14, 10],⟨areaIndex (1,2,7),true,(32327/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 243, 252, 254, 39, 42],⟨areaIndex (3,5,8),true,(1797/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[13, 242, 6, 253, 40, 0, 28],⟨areaIndex (3,5,7),true,(101677/500000)⟩⟩, .regular ⟨.polynomial 34,[22, 243],⟨areaIndex (0,4,9),true,(21901/31250)⟩⟩,
   .regular ⟨.polynomial 35,[23, 244],⟨areaIndex (1,4,9),true,(21901/31250)⟩⟩, .regular ⟨.polynomial 36,[23, 247],⟨areaIndex (2,3,5),true,(139933/200000)⟩⟩,
   .regular ⟨.polynomial 0,[243, 281, 8],⟨areaIndex (0,4,7),false,(602747/1000000)⟩⟩, .regular ⟨.polynomial 37,[191, 8, 249],⟨areaIndex (0,5,7),true,(19203/50000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 283, 248],⟨areaIndex (0,8,9),true,(64301/200000)⟩⟩, .regular ⟨.polynomial 39,[8, 278, 268],⟨areaIndex (1,2,3),true,(78827/250000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 275, 266],⟨areaIndex (1,2,4),true,(97671/250000)⟩⟩, .regular ⟨.polynomial 49,[280, 19, 258],⟨areaIndex (1,3,9),true,(285293/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(285293/1000000)⟩, ⟨areaIndex (1,2,4),true,(97671/250000)⟩, ⟨areaIndex (1,2,3),true,(78827/250000)⟩,
   ⟨areaIndex (0,8,9),true,(64301/200000)⟩, ⟨areaIndex (0,5,7),true,(19203/50000)⟩, ⟨areaIndex (0,4,7),false,(602747/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(139933/200000)⟩, ⟨areaIndex (1,4,9),true,(21901/31250)⟩, ⟨areaIndex (0,4,9),true,(21901/31250)⟩,
   ⟨areaIndex (3,5,7),true,(101677/500000)⟩, ⟨areaIndex (3,5,8),true,(1797/12500)⟩, ⟨areaIndex (1,2,7),true,(32327/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[2, 266, 22, 271, 207],⟨areaIndex (1,2,7),true,(64659/500000)⟩⟩, .regular ⟨.polynomial 43,[299, 265, 289, 23, 244],⟨areaIndex (0,2,5),true,(911/3125)⟩⟩,
   .regular ⟨.polynomial 7,[271, 40, 266, 264, 209],⟨areaIndex (4,5,9),true,(106029/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 257, 268, 12, 18],⟨areaIndex (3,5,8),true,(14383/100000)⟩⟩,
   .regular ⟨.polynomial 44,[299, 18, 291, 11, 253],⟨areaIndex (1,7,9),true,(49657/500000)⟩⟩, .regular ⟨.polynomial 9,[34, 2, 293, 266, 254],⟨areaIndex (3,5,9),true,(22679/200000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 258, 293, 23, 18],⟨areaIndex (4,7,9),true,(156361/1000000)⟩⟩, .regular ⟨.polynomial 11,[295, 259, 294, 42, 19],⟨areaIndex (5,7,9),true,(28983/200000)⟩⟩,
   .regular ⟨.polynomial 12,[262, 16, 260, 299, 0, 41, 13],⟨areaIndex (5,8,9),true,(73011/500000)⟩⟩, .regular ⟨.polynomial 15,[287, 12, 266, 304, 286, 297, 258],⟨areaIndex (1,5,8),true,(129529/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[308, 27, 298, 287, 305, 267, 253],⟨areaIndex (0,4,8),true,(3061/31250)⟩⟩, .regular ⟨.polynomial 18,[311, 4, 292, 19, 203, 272, 255],⟨areaIndex (0,3,7),true,(58239/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(58239/500000)⟩, ⟨areaIndex (0,4,8),true,(3061/31250)⟩, ⟨areaIndex (1,5,8),true,(129529/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(73011/500000)⟩, ⟨areaIndex (5,7,9),true,(28983/200000)⟩, ⟨areaIndex (4,7,9),true,(156361/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(22679/200000)⟩, ⟨areaIndex (1,7,9),true,(49657/500000)⟩, ⟨areaIndex (3,5,8),true,(14383/100000)⟩,
   ⟨areaIndex (4,5,9),true,(106029/1000000)⟩, ⟨areaIndex (0,2,5),true,(911/3125)⟩, ⟨areaIndex (1,2,7),true,(64659/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[303, 264, 9, 25, 20, 266, 260],⟨areaIndex (4,7,8),true,(50501/500000)⟩⟩, .regular ⟨.polynomial 21,[295, 265, 7, 34, 13, 267, 256],⟨areaIndex (3,7,8),true,(99843/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 301, 273],⟨areaIndex (0,3,9),true,(151239/500000)⟩⟩, .regular ⟨.polynomial 47,[4, 28, 2],⟨areaIndex (0,4,7),true,(334459/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[264, 303, 8],⟨areaIndex (0,5,7),false,(317637/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 298, 288],⟨areaIndex (1,2,3),true,(157659/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 39, 272],⟨areaIndex (1,5,7),true,(69369/200000)⟩⟩, .regular ⟨.polynomial 48,[40, 14, 271],⟨areaIndex (1,8,9),true,(31663/100000)⟩⟩,
   .regular ⟨.polynomial 30,[285, 260, 11],⟨areaIndex (2,8,9),false,(160341/250000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(157659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[273, 18, 218, 315, 214, 303, 3],⟨areaIndex (1,7,8),true,(62169/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[272, 16, 310, 7, 318, 30],⟨areaIndex (1,7,9),true,(99337/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(99337/1000000)⟩, ⟨areaIndex (1,7,8),true,(62169/500000)⟩, ⟨areaIndex (1,2,5),true,(157659/500000)⟩,
   ⟨areaIndex (2,8,9),false,(160341/250000)⟩, ⟨areaIndex (1,8,9),true,(31663/100000)⟩, ⟨areaIndex (1,5,7),true,(69369/200000)⟩,
   ⟨areaIndex (1,2,3),true,(157659/500000)⟩, ⟨areaIndex (0,5,7),false,(317637/500000)⟩, ⟨areaIndex (0,4,7),true,(334459/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(151239/500000)⟩, ⟨areaIndex (3,7,8),true,(99843/1000000)⟩, ⟨areaIndex (4,7,8),true,(50501/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[273, 41, 27, 13, 325, 25, 307],⟨areaIndex (1,2,8),true,(102669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[8, 279, 38, 221, 23, 40],⟨areaIndex (2,5,8),false,(33119/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 280, 39, 222, 34, 23, 19],⟨areaIndex (4,8,9),true,(51357/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[275, 19, 314, 31, 321, 291],⟨areaIndex (2,7,9),true,(106069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[40, 280, 315, 41, 26, 2, 268],⟨areaIndex (2,5,7),false,(18231/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[41, 281, 316, 42, 37, 2],⟨areaIndex (4,7,9),true,(4887/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[275, 289, 6, 311, 220, 323, 33],⟨areaIndex (0,7,8),true,(16939/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[275, 4, 11, 308, 326, 280],⟨areaIndex (0,8,9),false,(134699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[239, 41, 298, 303, 14, 10],⟨areaIndex (1,2,7),true,(5173/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 287, 296, 298, 39, 42],⟨areaIndex (3,5,8),true,(8997/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[13, 286, 6, 297, 40, 0, 28],⟨areaIndex (3,5,7),true,(203459/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 287],⟨areaIndex (0,4,9),true,(175213/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(175213/250000)⟩, ⟨areaIndex (3,5,7),true,(203459/1000000)⟩, ⟨areaIndex (3,5,8),true,(8997/62500)⟩,
   ⟨areaIndex (1,2,7),true,(5173/40000)⟩, ⟨areaIndex (0,8,9),false,(134699/250000)⟩, ⟨areaIndex (0,7,8),true,(16939/125000)⟩,
   ⟨areaIndex (4,7,9),true,(4887/31250)⟩, ⟨areaIndex (2,5,7),false,(18231/31250)⟩, ⟨areaIndex (2,7,9),true,(106069/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(51357/250000)⟩, ⟨areaIndex (2,5,8),false,(33119/100000)⟩, ⟨areaIndex (1,2,8),true,(102669/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 35,[23, 288],⟨areaIndex (1,4,9),true,(175213/250000)⟩⟩, .regular ⟨.polynomial 36,[23, 291],⟨areaIndex (2,3,5),true,(699693/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[287, 325, 8],⟨areaIndex (0,4,7),false,(602567/1000000)⟩⟩, .regular ⟨.polynomial 37,[235, 8, 293],⟨areaIndex (0,5,7),true,(384067/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 327, 292],⟨areaIndex (0,8,9),true,(40189/125000)⟩⟩, .regular ⟨.polynomial 39,[8, 322, 312],⟨areaIndex (1,2,3),true,(12613/40000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 319, 310],⟨areaIndex (1,2,4),true,(195669/500000)⟩⟩, .regular ⟨.polynomial 49,[324, 19, 302],⟨areaIndex (1,3,9),true,(285337/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 310, 22, 315, 251],⟨areaIndex (1,2,7),true,(129327/1000000)⟩⟩, .regular ⟨.polynomial 43,[343, 309, 333, 23, 288],⟨areaIndex (0,2,5),true,(5831/20000)⟩⟩,
   .regular ⟨.polynomial 7,[315, 40, 310, 308, 253],⟨areaIndex (4,5,9),true,(106041/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 301, 312, 12, 18],⟨areaIndex (3,5,8),true,(143973/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(143973/1000000)⟩, ⟨areaIndex (4,5,9),true,(106041/1000000)⟩, ⟨areaIndex (0,2,5),true,(5831/20000)⟩,
   ⟨areaIndex (1,2,7),true,(129327/1000000)⟩, ⟨areaIndex (1,3,9),true,(285337/1000000)⟩, ⟨areaIndex (1,2,4),true,(195669/500000)⟩,
   ⟨areaIndex (1,2,3),true,(12613/40000)⟩, ⟨areaIndex (0,8,9),true,(40189/125000)⟩, ⟨areaIndex (0,5,7),true,(384067/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(602567/1000000)⟩, ⟨areaIndex (2,3,5),true,(699693/1000000)⟩, ⟨areaIndex (1,4,9),true,(175213/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 44,[343, 18, 335, 11, 297],⟨areaIndex (1,7,9),true,(99343/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 2, 337, 310, 298],⟨areaIndex (3,5,9),true,(56703/500000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 302, 337, 23, 18],⟨areaIndex (4,7,9),true,(15643/100000)⟩⟩, .regular ⟨.polynomial 11,[339, 303, 338, 42, 19],⟨areaIndex (5,7,9),true,(144993/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[306, 16, 304, 343, 0, 41, 13],⟨areaIndex (5,8,9),true,(36523/250000)⟩⟩, .regular ⟨.polynomial 15,[331, 12, 310, 348, 330, 341, 302],⟨areaIndex (1,5,8),true,(12953/100000)⟩⟩,
   .regular ⟨.polynomial 46,[352, 27, 342, 331, 349, 311, 297],⟨areaIndex (0,4,8),true,(19593/200000)⟩⟩, .regular ⟨.polynomial 18,[355, 4, 336, 19, 247, 316, 299],⟨areaIndex (0,3,7),true,(58247/500000)⟩⟩,
   .regular ⟨.polynomial 20,[347, 308, 9, 25, 20, 310, 304],⟨areaIndex (4,7,8),true,(50503/500000)⟩⟩, .regular ⟨.polynomial 21,[339, 309, 7, 34, 13, 311, 300],⟨areaIndex (3,7,8),true,(99851/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 345, 317],⟨areaIndex (0,3,9),true,(151247/500000)⟩⟩, .regular ⟨.polynomial 47,[4, 28, 2],⟨areaIndex (0,4,7),true,(334483/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(334483/1000000)⟩, ⟨areaIndex (0,3,9),true,(151247/500000)⟩, ⟨areaIndex (3,7,8),true,(99851/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(50503/500000)⟩, ⟨areaIndex (0,3,7),true,(58247/500000)⟩, ⟨areaIndex (0,4,8),true,(19593/200000)⟩,
   ⟨areaIndex (1,5,8),true,(12953/100000)⟩, ⟨areaIndex (5,8,9),true,(36523/250000)⟩, ⟨areaIndex (5,7,9),true,(144993/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(15643/100000)⟩, ⟨areaIndex (3,5,9),true,(56703/500000)⟩, ⟨areaIndex (1,7,9),true,(99343/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[308, 347, 8],⟨areaIndex (0,5,7),false,(158799/250000)⟩⟩, .regular ⟨.polynomial 26,[16, 342, 332],⟨areaIndex (1,2,3),true,(315327/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 39, 316],⟨areaIndex (1,5,7),true,(86717/250000)⟩⟩, .regular ⟨.polynomial 48,[40, 14, 315],⟨areaIndex (1,8,9),true,(316681/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[329, 304, 11],⟨areaIndex (2,8,9),false,(320647/500000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(315327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[317, 18, 262, 359, 258, 347, 3],⟨areaIndex (1,7,8),true,(15543/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[316, 16, 354, 7, 362, 30],⟨areaIndex (1,7,9),true,(99349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[317, 41, 27, 13, 369, 25, 351],⟨areaIndex (1,2,8),true,(205587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[8, 323, 38, 265, 23, 40],⟨areaIndex (2,5,8),false,(330831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 324, 39, 266, 34, 23, 19],⟨areaIndex (4,8,9),true,(51367/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[319, 19, 358, 31, 365, 335],⟨areaIndex (2,7,9),true,(53043/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(53043/500000)⟩, ⟨areaIndex (4,8,9),true,(51367/250000)⟩, ⟨areaIndex (2,5,8),false,(330831/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(205587/1000000)⟩, ⟨areaIndex (1,7,9),true,(99349/1000000)⟩, ⟨areaIndex (1,7,8),true,(15543/125000)⟩,
   ⟨areaIndex (1,2,5),true,(315327/1000000)⟩, ⟨areaIndex (2,8,9),false,(320647/500000)⟩, ⟨areaIndex (1,8,9),true,(316681/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(86717/250000)⟩, ⟨areaIndex (1,2,3),true,(315327/1000000)⟩, ⟨areaIndex (0,5,7),false,(158799/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[40, 324, 359, 41, 26, 2, 312],⟨areaIndex (2,5,7),false,(145811/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[41, 325, 360, 42, 37, 2],⟨areaIndex (4,7,9),true,(156437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[319, 333, 6, 355, 264, 367, 33],⟨areaIndex (0,7,8),true,(67757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[319, 4, 11, 352, 370, 324],⟨areaIndex (0,8,9),false,(538753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[283, 41, 342, 347, 14, 10],⟨areaIndex (1,2,7),true,(129329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 331, 340, 342, 39, 42],⟨areaIndex (3,5,8),true,(14401/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[13, 330, 6, 341, 40, 0, 28],⟨areaIndex (3,5,7),true,(203491/1000000)⟩⟩, .regular ⟨.polynomial 34,[22, 331],⟨areaIndex (0,4,9),true,(87607/125000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 332],⟨areaIndex (1,4,9),true,(87607/125000)⟩⟩, .regular ⟨.polynomial 36,[23, 335],⟨areaIndex (2,3,5),true,(699701/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[331, 369, 8],⟨areaIndex (0,4,7),false,(301257/500000)⟩⟩, .regular ⟨.polynomial 37,[279, 8, 337],⟨areaIndex (0,5,7),true,(384069/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(384069/1000000)⟩, ⟨areaIndex (0,4,7),false,(301257/500000)⟩, ⟨areaIndex (2,3,5),true,(699701/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(87607/125000)⟩, ⟨areaIndex (0,4,9),true,(87607/125000)⟩, ⟨areaIndex (3,5,7),true,(203491/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(14401/100000)⟩, ⟨areaIndex (1,2,7),true,(129329/1000000)⟩, ⟨areaIndex (0,8,9),false,(538753/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(67757/500000)⟩, ⟨areaIndex (4,7,9),true,(156437/1000000)⟩, ⟨areaIndex (2,5,7),false,(145811/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 38,[9, 371, 336],⟨areaIndex (0,8,9),true,(160757/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 366, 356],⟨areaIndex (1,2,3),true,(315329/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 363, 354],⟨areaIndex (1,2,4),true,(391587/1000000)⟩⟩, .regular ⟨.polynomial 49,[368, 19, 346],⟨areaIndex (1,3,9),true,(285349/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 21, 342],⟨areaIndex (1,5,7),true,(173437/500000)⟩⟩, .regular ⟨.polynomial 43,[387, 353, 377, 23, 332],⟨areaIndex (0,2,5),true,(72889/250000)⟩⟩,
   .regular ⟨.polynomial 7,[359, 40, 354, 352, 297],⟨areaIndex (4,5,9),true,(26511/250000)⟩⟩, .regular ⟨.polynomial 8,[9, 345, 356, 12, 18],⟨areaIndex (3,5,8),true,(9001/62500)⟩⟩,
   .regular ⟨.polynomial 44,[387, 18, 379, 11, 341],⟨areaIndex (1,7,9),true,(99351/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 2, 381, 354, 342],⟨areaIndex (3,5,9),true,(113409/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 346, 381, 23, 18],⟨areaIndex (4,7,9),true,(3129/20000)⟩⟩, .regular ⟨.polynomial 11,[383, 347, 382, 42, 19],⟨areaIndex (5,7,9),true,(145017/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(145017/1000000)⟩, ⟨areaIndex (4,7,9),true,(3129/20000)⟩, ⟨areaIndex (3,5,9),true,(113409/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(99351/1000000)⟩, ⟨areaIndex (3,5,8),true,(9001/62500)⟩, ⟨areaIndex (4,5,9),true,(26511/250000)⟩,
   ⟨areaIndex (0,2,5),true,(72889/250000)⟩, ⟨areaIndex (1,5,7),true,(173437/500000)⟩, ⟨areaIndex (1,3,9),true,(285349/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(391587/1000000)⟩, ⟨areaIndex (1,2,3),true,(315329/1000000)⟩, ⟨areaIndex (0,8,9),true,(160757/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 12,[350, 16, 348, 387, 0, 41, 13],⟨areaIndex (5,8,9),true,(146113/1000000)⟩⟩, .regular ⟨.polynomial 46,[395, 26, 385, 374, 392, 354, 340],⟨areaIndex (0,4,8),true,(6123/62500)⟩⟩,
   .regular ⟨.polynomial 20,[389, 350, 7, 23, 18, 352, 346],⟨areaIndex (4,7,8),true,(101007/1000000)⟩⟩, .regular ⟨.polynomial 21,[381, 351, 5, 32, 11, 353, 342],⟨areaIndex (3,7,8),true,(99853/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 25, 1],⟨areaIndex (0,4,7),true,(334489/1000000)⟩⟩, .regular ⟨.polynomial 24,[349, 388, 5],⟨areaIndex (0,5,7),false,(158793/250000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 9, 354],⟨areaIndex (1,8,9),true,(63339/200000)⟩⟩, .regular ⟨.polynomial 30,[368, 343, 6],⟨areaIndex (2,8,9),false,(641273/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[18],⟨areaIndex (1,2,5),true,(315329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[356, 13, 301, 398, 297, 386, 16],⟨areaIndex (1,7,8),true,(62173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[355, 11, 393, 5, 401, 25],⟨areaIndex (1,7,9),true,(99353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[356, 36, 22, 9, 408, 20, 390],⟨areaIndex (1,2,8),true,(102841/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(102841/500000)⟩, ⟨areaIndex (1,7,9),true,(99353/1000000)⟩, ⟨areaIndex (1,7,8),true,(62173/500000)⟩,
   ⟨areaIndex (1,2,5),true,(315329/1000000)⟩, ⟨areaIndex (2,8,9),false,(641273/1000000)⟩, ⟨areaIndex (1,8,9),true,(63339/200000)⟩,
   ⟨areaIndex (0,5,7),false,(158793/250000)⟩, ⟨areaIndex (0,4,7),true,(334489/1000000)⟩, ⟨areaIndex (3,7,8),true,(99853/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(101007/1000000)⟩, ⟨areaIndex (0,4,8),true,(6123/62500)⟩, ⟨areaIndex (5,8,9),true,(146113/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[6, 362, 33, 304, 18, 35],⟨areaIndex (2,5,8),false,(82681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[7, 363, 34, 305, 29, 18, 14],⟨areaIndex (4,8,9),true,(205479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[358, 14, 397, 26, 404, 374],⟨areaIndex (2,7,9),true,(106091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[35, 363, 398, 36, 21, 2, 351],⟨areaIndex (2,5,7),false,(583201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[36, 364, 399, 37, 32, 2],⟨areaIndex (4,7,9),true,(39113/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[357, 3, 10, 390, 408, 362],⟨areaIndex (0,8,9),false,(538741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[321, 35, 380, 385, 28, 9],⟨areaIndex (1,2,7),true,(12933/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 369, 378, 380, 33, 36],⟨areaIndex (3,5,8),true,(144027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[12, 368, 5, 379, 34, 0, 22],⟨areaIndex (3,5,7),true,(407/2000)⟩⟩, .regular ⟨.polynomial 34,[18, 369],⟨areaIndex (0,4,9),true,(700857/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 370],⟨areaIndex (1,4,9),true,(700857/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 373],⟨areaIndex (2,3,5),true,(699703/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(699703/1000000)⟩, ⟨areaIndex (1,4,9),true,(700857/1000000)⟩, ⟨areaIndex (0,4,9),true,(700857/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(407/2000)⟩, ⟨areaIndex (3,5,8),true,(144027/1000000)⟩, ⟨areaIndex (1,2,7),true,(12933/100000)⟩,
   ⟨areaIndex (0,8,9),false,(538741/1000000)⟩, ⟨areaIndex (4,7,9),true,(39113/250000)⟩, ⟨areaIndex (2,5,7),false,(583201/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(106091/1000000)⟩, ⟨areaIndex (4,8,9),true,(205479/1000000)⟩, ⟨areaIndex (2,5,8),false,(82681/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 0,[369, 407, 7],⟨areaIndex (0,4,7),false,(602499/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 402, 392],⟨areaIndex (1,2,3),true,(31533/100000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 399, 390],⟨areaIndex (1,2,4),true,(195841/500000)⟩⟩, .regular ⟨.polynomial 50,[69, 17, 377],⟨areaIndex (1,5,7),true,(86719/250000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 17, 376],⟨areaIndex (1,8,9),true,(316699/1000000)⟩⟩, .regular ⟨.polynomial 7,[394, 31, 389, 387, 332],⟨areaIndex (4,5,9),true,(21209/200000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 380, 391, 9, 14],⟨areaIndex (3,5,8),true,(144029/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 379, 414, 17, 13],⟨areaIndex (4,7,9),true,(31291/200000)⟩⟩,
   .regular ⟨.polynomial 11,[416, 380, 415, 31, 14],⟨areaIndex (5,7,9),true,(2266/15625)⟩⟩, .regular ⟨.polynomial 12,[383, 11, 381, 420, 0, 31, 8],⟨areaIndex (5,8,9),true,(73059/500000)⟩⟩,
   .regular ⟨.polynomial 46,[428, 20, 418, 407, 425, 387, 373],⟨areaIndex (0,4,8),true,(97969/1000000)⟩⟩, .regular ⟨.polynomial 20,[422, 383, 5, 56, 13, 385, 379],⟨areaIndex (4,7,8),true,(6313/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(6313/62500)⟩, ⟨areaIndex (0,4,8),true,(97969/1000000)⟩, ⟨areaIndex (5,8,9),true,(73059/500000)⟩,
   ⟨areaIndex (5,7,9),true,(2266/15625)⟩, ⟨areaIndex (4,7,9),true,(31291/200000)⟩, ⟨areaIndex (3,5,8),true,(144029/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(21209/200000)⟩, ⟨areaIndex (1,8,9),true,(316699/1000000)⟩, ⟨areaIndex (1,5,7),true,(86719/250000)⟩,
   ⟨areaIndex (1,2,4),true,(195841/500000)⟩, ⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (0,4,7),false,(602499/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 47,[1, 57, 0],⟨areaIndex (0,4,7),true,(334491/1000000)⟩⟩, .regular ⟨.polynomial 24,[381, 420, 4],⟨areaIndex (0,5,7),false,(127033/200000)⟩⟩,
   .regular ⟨.polynomial 31,[12],⟨areaIndex (1,2,5),true,(31533/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[386, 8, 331, 428, 327, 416, 11],⟨areaIndex (1,7,8),true,(124347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[385, 8, 423, 3, 431, 17],⟨areaIndex (1,7,9),true,(49677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[386, 27, 52, 6, 438, 14, 420],⟨areaIndex (1,2,8),true,(102859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[4, 392, 63, 334, 20, 12, 10],⟨areaIndex (4,8,9),true,(102741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[25, 391, 426, 64, 21, 0],⟨areaIndex (4,7,9),true,(19557/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[384, 1, 15, 417, 435, 389],⟨areaIndex (0,8,9),false,(538737/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 393],⟨areaIndex (0,4,9),true,(350429/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 394],⟨areaIndex (1,4,9),true,(350429/500000)⟩⟩, .regular ⟨.polynomial 0,[392, 430, 3],⟨areaIndex (0,4,7),false,(120499/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(120499/200000)⟩, ⟨areaIndex (1,4,9),true,(350429/500000)⟩, ⟨areaIndex (0,4,9),true,(350429/500000)⟩,
   ⟨areaIndex (0,8,9),false,(538737/1000000)⟩, ⟨areaIndex (4,7,9),true,(19557/125000)⟩, ⟨areaIndex (4,8,9),true,(102741/500000)⟩,
   ⟨areaIndex (1,2,8),true,(102859/500000)⟩, ⟨areaIndex (1,7,9),true,(49677/500000)⟩, ⟨areaIndex (1,7,8),true,(124347/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(31533/100000)⟩, ⟨areaIndex (0,5,7),false,(127033/200000)⟩, ⟨areaIndex (0,4,7),true,(334491/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 40,[6, 421, 412],⟨areaIndex (1,2,4),true,(195859/500000)⟩⟩, .regular ⟨.polynomial 49,[426, 8, 404],⟨areaIndex (1,3,9),true,(142677/500000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 9, 398],⟨areaIndex (1,8,9),true,(316701/1000000)⟩⟩, .regular ⟨.polynomial 43,[445, 411, 435, 12, 390],⟨areaIndex (0,2,5),true,(291559/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 400, 435, 9, 7],⟨areaIndex (4,7,9),true,(156457/1000000)⟩⟩, .regular ⟨.polynomial 11,[437, 401, 436, 19, 8],⟨areaIndex (5,7,9),true,(72513/500000)⟩⟩,
   .regular ⟨.polynomial 12,[404, 8, 402, 441, 0, 19, 6],⟨areaIndex (5,8,9),true,(3653/25000)⟩⟩, .regular ⟨.polynomial 46,[449, 12, 439, 428, 446, 408, 394],⟨areaIndex (0,4,8),true,(9797/100000)⟩⟩,
   .regular ⟨.polynomial 18,[452, 3, 433, 10, 344, 413, 396],⟨areaIndex (0,3,7),true,(233/2000)⟩⟩, .regular ⟨.polynomial 22,[0, 440, 412],⟨areaIndex (0,3,9),true,(121/400)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[403, 15, 69, 2, 455, 9, 437],⟨areaIndex (1,2,8),true,(205731/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(205731/1000000)⟩, ⟨areaIndex (0,3,9),true,(121/400)⟩, ⟨areaIndex (0,3,7),true,(233/2000)⟩,
   ⟨areaIndex (0,4,8),true,(9797/100000)⟩, ⟨areaIndex (5,8,9),true,(3653/25000)⟩, ⟨areaIndex (5,7,9),true,(72513/500000)⟩,
   ⟨areaIndex (4,7,9),true,(156457/1000000)⟩, ⟨areaIndex (0,2,5),true,(291559/1000000)⟩, ⟨areaIndex (1,8,9),true,(316701/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(142677/500000)⟩, ⟨areaIndex (1,2,4),true,(195859/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(291559/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(873189/1000000)⟩, ⟨areaIndex (0,3,9),true,(121/400)⟩, ⟨areaIndex (0,4,9),true,(350429/500000)⟩,
   ⟨areaIndex (0,5,7),true,(384069/1000000)⟩, ⟨areaIndex (0,5,8),true,(31111/200000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,7,8),true,(67757/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(160757/500000)⟩,
   ⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (1,2,4),true,(195859/500000)⟩, ⟨areaIndex (1,2,7),true,(12933/100000)⟩,
   ⟨areaIndex (1,2,8),true,(205731/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(142677/500000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(350429/500000)⟩, ⟨areaIndex (1,8,9),true,(316701/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(3653/25000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpmmStage0
