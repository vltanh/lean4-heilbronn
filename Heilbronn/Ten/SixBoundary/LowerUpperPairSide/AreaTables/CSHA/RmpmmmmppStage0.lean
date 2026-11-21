module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmmppStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3521540333/4000000000)⟩, ⟨areaIndex (2,4,9),false,(3207738083/4000000000)⟩, ⟨areaIndex (2,4,7),false,(152086426397/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(478881467/500000000)⟩, ⟨areaIndex (2,3,4),false,(430583717/500000000)⟩, ⟨areaIndex (1,5,9),false,(15551209/16000000)⟩,
   ⟨areaIndex (1,4,9),false,(1787/2000)⟩, ⟨areaIndex (1,3,4),false,(1787/2000)⟩, ⟨areaIndex (1,2,9),false,(2160886491/4000000000)⟩,
   ⟨areaIndex (1,2,4),false,(366687/500000)⟩, ⟨areaIndex (1,2,3),false,(332585109/500000000)⟩, ⟨areaIndex (0,5,9),false,(873189/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(85195077/100000000)⟩, ⟨areaIndex (0,3,4),false,(1644183369/2000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(366684369093/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(213/2000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(213/2000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303299/500000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(2808292007/12500000000)⟩, ⟨areaIndex (0,2,3),true,(172356011747/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(124413054521/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(213/2000)⟩, ⟨areaIndex (0,1,3),true,(355816631/2000000000)⟩,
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (1787/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (2160886491/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (366684369093/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (213/2000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2808292007/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (172356011747/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 8 1 2 3 4

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 9 2 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 3 1 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 3 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 1 3 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 5 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 4 2 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 5 1 2 4 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 8 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 2 3 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 2 4 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 9 1 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,4,7,8)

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

def terms39 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((-1),[(3,4,7),(3,7,8)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,4,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,4,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,5,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (1,2,3) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,2,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,5,7) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,5,9) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,3,8) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,5,7) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (2,8,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 4 1 2 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 5 2 4 8 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 9 2 3 5 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 3 1 5 7 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 4 3 5 7 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 5 7 0 1 3 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 5 7 0 2 4 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 5 7 2 3 4 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 5 7 2 4 8 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 7 8 2 3 4 5

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 7 9 0 1 2 3

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,2,4,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,5,8,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,2,4,9)

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (1,3,4,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,4,8,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (1,5,8,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,3,5) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (1,4,9) 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨9,1,3,4,7⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 1 9 2 4 5 8

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 1 9 2 4 7 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 5 8 1 2 3 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (1,3,5,8)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (1,3,4) 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .fan (2,4,7) 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 1 9 2 3 7 8

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 3 7 1 2 4 5

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 7 9 1 2 3 4

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (2,4,7,9)

def clause103 : Clause := [(relation103.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 18],⟨areaIndex (3,7,8),false,(130659/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 37, 31],⟨areaIndex (3,5,7),false,(585763/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 35, 29],⟨areaIndex (4,7,9),false,(85987/200000)⟩⟩, .regular ⟨.polynomial 3,[66, 34, 58, 48, 17],⟨areaIndex (1,2,4),true,(91659/500000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 33, 58, 49, 18],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 5,[61, 38, 60, 41, 9],⟨areaIndex (0,2,7),true,(135941/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 37, 41, 39, 10],⟨areaIndex (2,7,9),true,(105077/1000000)⟩⟩, .regular ⟨.polynomial 7,[41, 33, 39, 36, 8],⟨areaIndex (2,5,8),true,(23507/200000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 33, 52, 46, 11],⟨areaIndex (1,3,4),true,(93327/200000)⟩⟩, .regular ⟨.polynomial 9,[53, 31, 52, 32, 7],⟨areaIndex (1,3,9),true,(111073/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 34, 1, 41, 14],⟨areaIndex (1,4,9),true,(7917/20000)⟩⟩, .regular ⟨.polynomial 11,[6, 34, 55, 40, 14],⟨areaIndex (1,5,9),true,(113051/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(113051/250000)⟩, ⟨areaIndex (1,4,9),true,(7917/20000)⟩, ⟨areaIndex (1,3,9),true,(111073/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(93327/200000)⟩, ⟨areaIndex (2,5,8),true,(23507/200000)⟩, ⟨areaIndex (2,7,9),true,(105077/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(135941/1000000)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩, ⟨areaIndex (1,2,4),true,(91659/500000)⟩,
   ⟨areaIndex (4,7,9),false,(85987/200000)⟩, ⟨areaIndex (3,5,7),false,(585763/1000000)⟩, ⟨areaIndex (3,7,8),false,(130659/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 5, 51, 45, 9],⟨areaIndex (1,2,7),true,(128539/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 6, 52, 42, 21],⟨areaIndex (5,7,9),true,(20743/100000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 64, 52, 72, 10, 67, 21],⟨areaIndex (0,2,8),true,(24071/200000)⟩⟩, .regular ⟨.polynomial 15,[53, 54, 48, 5, 51, 4, 23],⟨areaIndex (3,4,7),true,(244983/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 51, 55, 54, 5, 52, 13],⟨areaIndex (1,2,3),true,(148049/500000)⟩⟩, .regular ⟨.polynomial 17,[39, 72, 64, 55, 69, 50, 18],⟨areaIndex (0,3,7),true,(34723/250000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 49, 39, 73, 70, 50, 22],⟨areaIndex (0,8,9),true,(27313/250000)⟩⟩, .regular ⟨.polynomial 19,[68, 51, 36, 74, 67, 53, 21],⟨areaIndex (0,5,8),true,(93277/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 16, 59, 58, 10, 53, 21],⟨areaIndex (1,3,7),true,(28077/200000)⟩⟩, .regular ⟨.polynomial 21,[38, 52, 37, 55, 7, 53, 23],⟨areaIndex (5,8,9),true,(30817/200000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 46, 0, 60, 48, 47, 22],⟨areaIndex (3,4,8),true,(20419/125000)⟩⟩, .regular ⟨.polynomial 23,[19, 46, 54, 67, 68, 48, 26],⟨areaIndex (1,4,9),true,(96887/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(96887/200000)⟩, ⟨areaIndex (3,4,8),true,(20419/125000)⟩, ⟨areaIndex (5,8,9),true,(30817/200000)⟩,
   ⟨areaIndex (1,3,7),true,(28077/200000)⟩, ⟨areaIndex (0,5,8),true,(93277/1000000)⟩, ⟨areaIndex (0,8,9),true,(27313/250000)⟩,
   ⟨areaIndex (0,3,7),true,(34723/250000)⟩, ⟨areaIndex (1,2,3),true,(148049/500000)⟩, ⟨areaIndex (3,4,7),true,(244983/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(24071/200000)⟩, ⟨areaIndex (5,7,9),true,(20743/100000)⟩, ⟨areaIndex (1,2,7),true,(128539/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7, 44, 68, 56, 19, 1, 27],⟨areaIndex (1,4,8),true,(109891/1000000)⟩⟩, .regular ⟨.polynomial 25,[63, 41, 49, 53, 60, 43, 26],⟨areaIndex (3,7,8),true,(102053/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 42, 45, 54, 57, 43, 26],⟨areaIndex (4,7,8),true,(18877/200000)⟩⟩, .regular ⟨.polynomial 27,[64, 66, 71, 20, 22, 49, 37],⟨areaIndex (5,7,9),true,(42217/200000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 10, 64],⟨areaIndex (0,2,3),true,(367833/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 76, 22],⟨areaIndex (0,2,9),true,(167009/500000)⟩⟩,
   .regular ⟨.polynomial 30,[80, 78, 3],⟨areaIndex (0,4,7),true,(56077/200000)⟩⟩, .regular ⟨.polynomial 31,[11, 79, 48],⟨areaIndex (0,5,7),true,(279277/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 11, 68],⟨areaIndex (1,2,3),true,(90481/250000)⟩⟩, .regular ⟨.polynomial 33,[8, 73, 6],⟨areaIndex (1,4,7),true,(74319/250000)⟩⟩,
   .regular ⟨.polynomial 34,[70, 62, 8],⟨areaIndex (2,3,8),true,(288053/1000000)⟩⟩, .regular ⟨.polynomial 35,[67, 63, 8],⟨areaIndex (2,4,7),true,(56077/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(56077/200000)⟩, ⟨areaIndex (2,3,8),true,(288053/1000000)⟩, ⟨areaIndex (1,4,7),true,(74319/250000)⟩,
   ⟨areaIndex (1,2,3),true,(90481/250000)⟩, ⟨areaIndex (0,5,7),true,(279277/1000000)⟩, ⟨areaIndex (0,4,7),true,(56077/200000)⟩,
   ⟨areaIndex (0,2,9),true,(167009/500000)⟩, ⟨areaIndex (0,2,3),true,(367833/1000000)⟩, ⟨areaIndex (5,7,9),true,(42217/200000)⟩,
   ⟨areaIndex (4,7,8),true,(18877/200000)⟩, ⟨areaIndex (3,7,8),true,(102053/1000000)⟩, ⟨areaIndex (1,4,8),true,(109891/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[28, 64, 53],⟨areaIndex (2,5,7),true,(60707/200000)⟩⟩, .regular ⟨.polynomial 37,[37, 30, 9],⟨areaIndex (2,5,7),false,(8816/15625)⟩⟩,
   .regular ⟨.polynomial 38,[66, 31, 54],⟨areaIndex (2,8,9),true,(291077/1000000)⟩⟩, .support 39 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [4, 49] ⟨areaIndex (1,3,8),true,(25189/250000)⟩,
   .support 40 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [8, 2] ⟨areaIndex (0,2,5),true,(31311/250000)⟩, .support 41 ⟨areaIndex (3,4,7), areaIndex (3,7,8), areaIndex (3,4,8), (1023/1000)⟩ [25, 40] ⟨areaIndex (3,4,8),true,(182403/1000000)⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (1,2,5),true,(90481/250000)⟩⟩, .regular ⟨.polynomial 43,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[58, 37, 91, 38, 59, 55],⟨areaIndex (0,5,7),false,(144449/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[58, 3, 95, 98, 104, 24, 11],⟨areaIndex (1,7,8),true,(121469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[59, 4, 96, 99, 103, 36, 22],⟨areaIndex (1,8,9),true,(156269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[55, 40, 86, 34, 109, 18, 99],⟨areaIndex (0,3,7),true,(39207/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(39207/250000)⟩, ⟨areaIndex (1,8,9),true,(156269/1000000)⟩, ⟨areaIndex (1,7,8),true,(121469/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(144449/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(90481/250000)⟩,
   ⟨areaIndex (3,4,8),true,(182403/1000000)⟩, ⟨areaIndex (0,2,5),true,(31311/250000)⟩, ⟨areaIndex (1,3,8),true,(25189/250000)⟩,
   ⟨areaIndex (2,8,9),true,(291077/1000000)⟩, ⟨areaIndex (2,5,7),false,(8816/15625)⟩, ⟨areaIndex (2,5,7),true,(60707/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[56, 41, 87, 35, 106, 33, 29],⟨areaIndex (0,7,8),true,(12697/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,1,4, false⟩,[57, 42, 88, 36, 58, 55],⟨areaIndex (1,4,7),false,(346071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,2,4, false⟩,[58, 43, 89, 37, 46, 51],⟨areaIndex (2,4,7),false,(236121/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[59, 44, 90, 38, 8, 51],⟨areaIndex (2,5,7),false,(121797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[60, 45, 91, 39, 43, 90, 76],⟨areaIndex (3,4,7),true,(269137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[61, 46, 92, 40, 97, 90, 76],⟨areaIndex (3,5,7),true,(296361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[62, 47, 93, 41, 14, 19, 75],⟨areaIndex (3,7,8),true,(128087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[63, 48, 94, 42, 97, 89, 74],⟨areaIndex (4,5,7),true,(97949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,9, true⟩,[64, 49, 95, 43, 32, 87],⟨areaIndex (4,7,9),true,(213699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[64, 15, 32, 17, 96, 79, 0],⟨areaIndex (7,8,9),true,(10661/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[8, 31, 12, 33, 48, 82, 80],⟨areaIndex (3,8,9),true,(11933/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[63, 6, 23, 95, 122, 121, 120],⟨areaIndex (0,1,7),true,(61051/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(61051/500000)⟩, ⟨areaIndex (3,8,9),true,(11933/125000)⟩, ⟨areaIndex (7,8,9),true,(10661/100000)⟩,
   ⟨areaIndex (4,7,9),true,(213699/1000000)⟩, ⟨areaIndex (4,5,7),true,(97949/1000000)⟩, ⟨areaIndex (3,7,8),true,(128087/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(296361/1000000)⟩, ⟨areaIndex (3,4,7),true,(269137/1000000)⟩, ⟨areaIndex (2,5,7),false,(121797/250000)⟩,
   ⟨areaIndex (2,4,7),false,(236121/500000)⟩, ⟨areaIndex (1,4,7),false,(346071/500000)⟩, ⟨areaIndex (0,7,8),true,(12697/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[64, 7, 24, 96, 95, 91],⟨areaIndex (2,7,9),true,(52613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[65, 8, 25, 97, 17, 86],⟨areaIndex (3,5,7),false,(5037/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[66, 20, 94, 27, 125, 124, 123],⟨areaIndex (0,1,8),true,(21337/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[67, 21, 95, 28, 20, 107, 105],⟨areaIndex (1,5,8),true,(13413/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[20, 10, 27, 100, 31, 21],⟨areaIndex (1,2,7),true,(158231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,4, true⟩,[14, 38, 93, 97, 120, 34],⟨areaIndex (0,4,8),true,(100119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[15, 39, 94, 98, 25, 117, 34],⟨areaIndex (0,5,8),true,(2127/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[16, 40, 95, 99, 98, 10],⟨areaIndex (4,8,9),true,(180791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[69, 11, 7, 32, 123, 38],⟨areaIndex (0,2,7),true,(146263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[70, 12, 8, 33, 70],⟨areaIndex (4,7,9),false,(104081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[71, 2, 31, 102, 104, 99],⟨areaIndex (2,5,8),true,(119139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,5,9, false⟩,[72, 3, 32, 103, 71, 90],⟨areaIndex (5,8,9),false,(21249/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(21249/50000)⟩, ⟨areaIndex (2,5,8),true,(119139/1000000)⟩, ⟨areaIndex (4,7,9),false,(104081/250000)⟩,
   ⟨areaIndex (0,2,7),true,(146263/1000000)⟩, ⟨areaIndex (4,8,9),true,(180791/1000000)⟩, ⟨areaIndex (0,5,8),true,(2127/15625)⟩,
   ⟨areaIndex (0,4,8),true,(100119/1000000)⟩, ⟨areaIndex (1,2,7),true,(158231/1000000)⟩, ⟨areaIndex (1,5,8),true,(13413/62500)⟩,
   ⟨areaIndex (0,1,8),true,(21337/200000)⟩, ⟨areaIndex (3,5,7),false,(5037/10000)⟩, ⟨areaIndex (2,7,9),true,(52613/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[20, 89, 100, 1, 110, 97, 19],⟨areaIndex (3,4,8),true,(250799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[21, 90, 101, 2, 104, 92, 16],⟨areaIndex (4,8,9),true,(237241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[22, 91, 102, 3, 103, 46],⟨areaIndex (5,8,9),true,(92049/500000)⟩⟩, .regular ⟨.polynomial 0,[20, 48],⟨areaIndex (2,3,4),true,(364661/500000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 93],⟨areaIndex (2,3,5),true,(727937/1000000)⟩⟩, .regular ⟨.polynomial 45,[50, 19],⟨areaIndex (2,4,9),true,(141569/200000)⟩⟩,
   .regular ⟨.polynomial 46,[95, 20],⟨areaIndex (2,5,9),true,(35323/50000)⟩⟩, .regular ⟨.polynomial 47,[10, 31, 115],⟨areaIndex (0,2,3),true,(396091/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[133, 14, 7],⟨areaIndex (0,3,4),true,(221959/500000)⟩⟩, .regular ⟨.polynomial 49,[15, 62, 7],⟨areaIndex (0,4,9),true,(111653/250000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 33, 99],⟨areaIndex (0,5,7),true,(20669/62500)⟩⟩, .regular ⟨.polynomial 51,[16, 64, 8],⟨areaIndex (0,5,9),true,(214739/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(214739/500000)⟩, ⟨areaIndex (0,5,7),true,(20669/62500)⟩, ⟨areaIndex (0,4,9),true,(111653/250000)⟩,
   ⟨areaIndex (0,3,4),true,(221959/500000)⟩, ⟨areaIndex (0,2,3),true,(396091/1000000)⟩, ⟨areaIndex (2,5,9),true,(35323/50000)⟩,
   ⟨areaIndex (2,4,9),true,(141569/200000)⟩, ⟨areaIndex (2,3,5),true,(727937/1000000)⟩, ⟨areaIndex (2,3,4),true,(364661/500000)⟩,
   ⟨areaIndex (5,8,9),true,(92049/500000)⟩, ⟨areaIndex (4,8,9),true,(237241/1000000)⟩, ⟨areaIndex (3,4,8),true,(250799/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[19, 63, 120],⟨areaIndex (1,2,3),true,(6119/15625)⟩⟩, .regular ⟨.polynomial 53,[20, 124, 24],⟨areaIndex (1,2,9),true,(356457/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 40, 103],⟨areaIndex (1,5,7),true,(429077/1000000)⟩⟩, .regular ⟨.polynomial 55,[23, 40, 12],⟨areaIndex (1,5,9),true,(22199/40000)⟩⟩,
   .regular ⟨.polynomial 56,[124, 116, 33],⟨areaIndex (2,3,8),true,(314087/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 117, 106],⟨areaIndex (2,5,7),true,(305139/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[118, 29, 32],⟨areaIndex (2,8,9),true,(76209/250000)⟩⟩, .regular ⟨.polynomial 59,[6, 125, 48, 15, 47],⟨areaIndex (1,2,4),true,(337007/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 2, 49, 128, 48],⟨areaIndex (1,2,7),true,(8443/50000)⟩⟩, .regular ⟨.polynomial 6,[129, 15, 128, 57, 97],⟨areaIndex (2,7,9),true,(106721/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[128, 3, 126, 15, 95],⟨areaIndex (2,5,8),true,(122411/1000000)⟩⟩, .regular ⟨.polynomial 9,[139, 117, 74, 118, 33],⟨areaIndex (1,3,9),true,(68959/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(68959/500000)⟩, ⟨areaIndex (2,5,8),true,(122411/1000000)⟩, ⟨areaIndex (2,7,9),true,(106721/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8443/50000)⟩, ⟨areaIndex (1,2,4),true,(337007/1000000)⟩, ⟨areaIndex (2,8,9),true,(76209/250000)⟩,
   ⟨areaIndex (2,5,7),true,(305139/1000000)⟩, ⟨areaIndex (2,3,8),true,(314087/1000000)⟩, ⟨areaIndex (1,5,9),true,(22199/40000)⟩,
   ⟨areaIndex (1,5,7),true,(429077/1000000)⟩, ⟨areaIndex (1,2,9),true,(356457/1000000)⟩, ⟨areaIndex (1,2,3),true,(6119/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[157, 20, 15, 4, 103],⟨areaIndex (0,2,4),true,(127183/500000)⟩⟩, .regular ⟨.polynomial 62,[0, 23, 15, 129, 98],⟨areaIndex (0,4,8),true,(127043/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 123, 140, 22, 105],⟨areaIndex (2,4,5),true,(15251/125000)⟩⟩, .regular ⟨.polynomial 64,[159, 20, 15, 56, 104],⟨areaIndex (0,2,5),true,(227521/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[52, 10, 17, 136, 38],⟨areaIndex (0,2,7),true,(4877/31250)⟩⟩, .regular ⟨.polynomial 66,[6, 43, 10, 118, 29],⟨areaIndex (2,7,8),true,(12177/125000)⟩⟩,
   .regular ⟨.polynomial 67,[20, 124, 149, 126, 32],⟨areaIndex (0,3,9),true,(6027/50000)⟩⟩, .regular ⟨.polynomial 68,[60, 21, 24, 164, 17, 154, 108],⟨areaIndex (0,2,4),true,(13891/50000)⟩⟩,
   .regular ⟨.polynomial 69,[136, 20, 30, 4, 13, 155, 105],⟨areaIndex (0,5,8),true,(76233/500000)⟩⟩, .regular ⟨.polynomial 14,[20, 7, 29, 42, 13, 158, 112],⟨areaIndex (0,2,8),true,(177841/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[29, 145, 16, 10, 142, 18, 114],⟨areaIndex (3,5,7),true,(74689/250000)⟩⟩, .regular ⟨.polynomial 71,[20, 142, 146, 30, 19, 143, 117],⟨areaIndex (5,7,9),true,(239359/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(239359/1000000)⟩, ⟨areaIndex (3,5,7),true,(74689/250000)⟩, ⟨areaIndex (0,2,8),true,(177841/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(76233/500000)⟩, ⟨areaIndex (0,2,4),true,(13891/50000)⟩, ⟨areaIndex (0,3,9),true,(6027/50000)⟩,
   ⟨areaIndex (2,7,8),true,(12177/125000)⟩, ⟨areaIndex (0,2,7),true,(4877/31250)⟩, ⟨areaIndex (0,2,5),true,(227521/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(15251/125000)⟩, ⟨areaIndex (0,4,8),true,(127043/1000000)⟩, ⟨areaIndex (0,2,4),true,(127183/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[130, 4, 155, 32, 5, 72, 109],⟨areaIndex (0,3,7),true,(79471/500000)⟩⟩, .regular ⟨.polynomial 18,[162, 31, 50, 5, 6, 141, 113],⟨areaIndex (0,8,9),true,(120257/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[132, 18, 149, 34, 14, 74, 111],⟨areaIndex (1,3,7),true,(85941/500000)⟩⟩, .regular ⟨.polynomial 72,[4, 143, 128, 35, 56, 12, 60],⟨areaIndex (3,5,8),true,(117777/500000)⟩⟩,
   .regular ⟨.polynomial 21,[129, 34, 54, 13, 4, 144, 61],⟨areaIndex (5,8,9),true,(214079/1000000)⟩⟩, .regular ⟨.polynomial 24,[28, 133, 157, 145, 70, 40, 69],⟨areaIndex (1,4,8),true,(20243/100000)⟩⟩,
   .regular ⟨.polynomial 73,[176, 131, 167, 27, 51, 7, 69],⟨areaIndex (1,3,8),true,(7643/62500)⟩⟩, .regular ⟨.polynomial 74,[11, 132, 147, 32, 9, 59, 63],⟨areaIndex (0,4,8),true,(37979/250000)⟩⟩,
   .regular ⟨.polynomial 75,[40, 133, 148, 9, 27, 60, 64],⟨areaIndex (3,4,8),true,(129699/500000)⟩⟩, .regular ⟨.polynomial 76,[149, 9, 26, 61, 39, 134, 65],⟨areaIndex (4,8,9),true,(2421/10000)⟩⟩,
   .regular ⟨.polynomial 77,[42, 135, 143, 16, 19, 63, 74],⟨areaIndex (4,7,8),true,(51/500)⟩⟩, .regular ⟨.polynomial 78,[182, 141, 39, 158, 181, 25, 129],⟨areaIndex (0,7,9),true,(3877/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(3877/40000)⟩, ⟨areaIndex (4,7,8),true,(51/500)⟩, ⟨areaIndex (4,8,9),true,(2421/10000)⟩,
   ⟨areaIndex (3,4,8),true,(129699/500000)⟩, ⟨areaIndex (0,4,8),true,(37979/250000)⟩, ⟨areaIndex (1,3,8),true,(7643/62500)⟩,
   ⟨areaIndex (1,4,8),true,(20243/100000)⟩, ⟨areaIndex (5,8,9),true,(214079/1000000)⟩, ⟨areaIndex (3,5,8),true,(117777/500000)⟩,
   ⟨areaIndex (1,3,7),true,(85941/500000)⟩, ⟨areaIndex (0,8,9),true,(120257/1000000)⟩, ⟨areaIndex (0,3,7),true,(79471/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[19, 11, 156],⟨areaIndex (0,2,3),true,(204003/500000)⟩⟩, .regular ⟨.polynomial 79,[135, 133, 43],⟨areaIndex (0,2,4),false,(419053/500000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 2, 28],⟨areaIndex (0,2,9),true,(35971/100000)⟩⟩, .regular ⟨.polynomial 80,[18, 13, 10],⟨areaIndex (0,5,9),true,(243401/500000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 13, 160],⟨areaIndex (1,2,3),true,(216871/500000)⟩⟩, .regular ⟨.polynomial 81,[133, 131, 47],⟨areaIndex (1,2,4),false,(725877/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[11, 12, 9],⟨areaIndex (1,3,4),true,(146029/250000)⟩⟩, .regular ⟨.polynomial 33,[13, 81, 8],⟨areaIndex (1,4,7),true,(425899/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[14, 81, 10],⟨areaIndex (1,4,9),true,(600799/1000000)⟩⟩, .regular ⟨.polynomial 84,[65, 82, 16],⟨areaIndex (1,5,9),true,(146239/250000)⟩⟩,
   .regular ⟨.polynomial 34,[166, 28, 75],⟨areaIndex (2,3,8),true,(318503/1000000)⟩⟩, .regular ⟨.polynomial 35,[163, 29, 12],⟨areaIndex (2,4,7),true,(4569/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(4569/15625)⟩, ⟨areaIndex (2,3,8),true,(318503/1000000)⟩, ⟨areaIndex (1,5,9),true,(146239/250000)⟩,
   ⟨areaIndex (1,4,9),true,(600799/1000000)⟩, ⟨areaIndex (1,4,7),true,(425899/1000000)⟩, ⟨areaIndex (1,3,4),true,(146029/250000)⟩,
   ⟨areaIndex (1,2,4),false,(725877/1000000)⟩, ⟨areaIndex (1,2,3),true,(216871/500000)⟩, ⟨areaIndex (0,5,9),true,(243401/500000)⟩,
   ⟨areaIndex (0,2,9),true,(35971/100000)⟩, ⟨areaIndex (0,2,4),false,(419053/500000)⟩, ⟨areaIndex (0,2,3),true,(204003/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[37, 30, 149],⟨areaIndex (2,5,7),true,(312827/1000000)⟩⟩, .regular ⟨.polynomial 38,[31, 39, 75],⟨areaIndex (2,8,9),true,(310747/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (1,2,5),true,(216871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,4, false⟩,[149, 41, 15, 34, 13, 147],⟨areaIndex (0,4,7),false,(22469/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[150, 42, 16, 35, 151, 147],⟨areaIndex (0,5,7),false,(359693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[150, 20, 21, 190, 77, 26, 9],⟨areaIndex (1,7,8),true,(41417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[151, 21, 22, 191, 195, 42, 9],⟨areaIndex (1,8,9),true,(113/625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 20, 90, 23, 36, 163, 161],⟨areaIndex (3,8,9),true,(48453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[150, 176, 29, 47, 182, 41, 165],⟨areaIndex (4,5,7),true,(102383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[149, 47, 180, 48, 203, 20, 38],⟨areaIndex (0,3,7),true,(2267/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[150, 48, 181, 49, 79, 36, 32],⟨areaIndex (0,7,8),true,(15397/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,2,4, false⟩,[151, 49, 182, 50, 51, 144],⟨areaIndex (2,4,7),false,(219441/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(219441/500000)⟩, ⟨areaIndex (0,7,8),true,(15397/125000)⟩, ⟨areaIndex (0,3,7),true,(2267/12500)⟩,
   ⟨areaIndex (4,5,7),true,(102383/1000000)⟩, ⟨areaIndex (3,8,9),true,(48453/500000)⟩, ⟨areaIndex (1,8,9),true,(113/625)⟩,
   ⟨areaIndex (1,7,8),true,(41417/250000)⟩, ⟨areaIndex (0,5,7),false,(359693/500000)⟩, ⟨areaIndex (0,4,7),false,(22469/31250)⟩,
   ⟨areaIndex (1,2,5),true,(216871/500000)⟩, ⟨areaIndex (2,8,9),true,(310747/1000000)⟩, ⟨areaIndex (2,5,7),true,(312827/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,2,5, false⟩,[152, 50, 183, 51, 9, 144],⟨areaIndex (2,5,7),false,(23461/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[153, 51, 184, 52, 18, 69, 169],⟨areaIndex (3,4,7),true,(299563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[154, 52, 185, 53, 190, 69, 169],⟨areaIndex (3,5,7),true,(151883/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[155, 53, 186, 54, 32, 16, 7],⟨areaIndex (3,7,8),true,(35017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,9, true⟩,[156, 54, 187, 55, 19, 70],⟨areaIndex (4,7,9),true,(7517/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[156, 32, 35, 34, 188, 171, 0],⟨areaIndex (7,8,9),true,(113193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[156, 32, 11, 36, 210, 201, 26],⟨areaIndex (0,5,8),true,(182219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[155, 5, 19, 187, 214, 213, 212],⟨areaIndex (0,1,7),true,(123289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[156, 6, 20, 188, 187, 74],⟨areaIndex (2,7,9),true,(108021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[157, 7, 21, 189, 109, 178],⟨areaIndex (3,5,7),false,(491029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[158, 37, 186, 23, 217, 216, 215],⟨areaIndex (0,1,8),true,(53581/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[159, 38, 187, 24, 111, 180],⟨areaIndex (3,5,8),false,(439201/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(439201/1000000)⟩, ⟨areaIndex (0,1,8),true,(53581/500000)⟩, ⟨areaIndex (3,5,7),false,(491029/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(108021/1000000)⟩, ⟨areaIndex (0,1,7),true,(123289/1000000)⟩, ⟨areaIndex (0,5,8),true,(182219/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(113193/1000000)⟩, ⟨areaIndex (4,7,9),true,(7517/31250)⟩, ⟨areaIndex (3,7,8),true,(35017/250000)⟩,
   ⟨areaIndex (3,5,7),true,(151883/500000)⟩, ⟨areaIndex (3,4,7),true,(299563/1000000)⟩, ⟨areaIndex (2,5,7),false,(23461/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[112, 9, 23, 192, 31, 21],⟨areaIndex (1,2,7),true,(194073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, false⟩,[158, 8, 4, 25, 53, 34],⟨areaIndex (0,2,7),true,(84293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[159, 9, 5, 26, 159],⟨areaIndex (4,7,9),false,(200749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[160, 41, 25, 191, 24, 201, 29],⟨areaIndex (1,5,8),true,(260779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[161, 42, 26, 192, 61, 81],⟨areaIndex (2,5,8),true,(25841/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 178, 59, 0, 85, 186, 15],⟨areaIndex (3,4,8),true,(275999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[17, 179, 60, 1, 84, 181, 13],⟨areaIndex (4,8,9),true,(25549/100000)⟩⟩, .regular ⟨.polynomial 0,[15, 44],⟨areaIndex (2,3,4),true,(374459/500000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 181],⟨areaIndex (2,3,5),true,(369959/500000)⟩⟩, .regular ⟨.polynomial 45,[46, 15],⟨areaIndex (2,4,9),true,(722043/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[183, 16],⟨areaIndex (2,5,9),true,(713043/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 25, 203],⟨areaIndex (0,2,3),true,(221473/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(221473/500000)⟩, ⟨areaIndex (2,5,9),true,(713043/1000000)⟩, ⟨areaIndex (2,4,9),true,(722043/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(369959/500000)⟩, ⟨areaIndex (2,3,4),true,(374459/500000)⟩, ⟨areaIndex (4,8,9),true,(25549/100000)⟩,
   ⟨areaIndex (3,4,8),true,(275999/1000000)⟩, ⟨areaIndex (2,5,8),true,(25841/200000)⟩, ⟨areaIndex (1,5,8),true,(260779/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(200749/500000)⟩, ⟨areaIndex (0,2,7),true,(84293/500000)⟩, ⟨areaIndex (1,2,7),true,(194073/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 48,[221, 52, 6],⟨areaIndex (0,3,4),true,(104183/200000)⟩⟩, .regular ⟨.polynomial 49,[53, 59, 6],⟨areaIndex (0,4,9),true,(527663/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 27, 187],⟨areaIndex (0,5,7),true,(79679/200000)⟩⟩, .regular ⟨.polynomial 52,[14, 60, 207],⟨areaIndex (1,2,3),true,(91791/200000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 211, 19],⟨areaIndex (1,2,9),true,(197547/500000)⟩⟩, .regular ⟨.polynomial 53,[181, 212, 20],⟨areaIndex (1,2,7),false,(339201/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[59, 14, 62],⟨areaIndex (1,3,5),true,(618621/1000000)⟩⟩, .regular ⟨.polynomial 86,[61, 36, 12],⟨areaIndex (1,4,9),true,(1996/3125)⟩⟩,
   .regular ⟨.polynomial 54,[16, 38, 193],⟨areaIndex (1,5,7),true,(519447/1000000)⟩⟩, .regular ⟨.polynomial 55,[17, 38, 64],⟨areaIndex (1,5,9),true,(327829/500000)⟩⟩,
   .regular ⟨.polynomial 56,[214, 76, 30],⟨areaIndex (2,3,8),true,(82621/250000)⟩⟩, .regular ⟨.polynomial 57,[18, 77, 196],⟨areaIndex (2,5,7),true,(319621/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(319621/1000000)⟩, ⟨areaIndex (2,3,8),true,(82621/250000)⟩, ⟨areaIndex (1,5,9),true,(327829/500000)⟩,
   ⟨areaIndex (1,5,7),true,(519447/1000000)⟩, ⟨areaIndex (1,4,9),true,(1996/3125)⟩, ⟨areaIndex (1,3,5),true,(618621/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(339201/1000000)⟩, ⟨areaIndex (1,2,9),true,(197547/500000)⟩, ⟨areaIndex (1,2,3),true,(91791/200000)⟩,
   ⟨areaIndex (0,5,7),true,(79679/200000)⟩, ⟨areaIndex (0,4,9),true,(527663/1000000)⟩, ⟨areaIndex (0,3,4),true,(104183/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 58,[78, 27, 30],⟨areaIndex (2,8,9),true,(31863/100000)⟩⟩, .regular ⟨.polynomial 87,[244, 5, 242, 8, 55],⟨areaIndex (0,1,9),true,(139801/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 83, 47, 18, 138],⟨areaIndex (1,2,4),true,(209941/500000)⟩⟩, .regular ⟨.polynomial 6,[219, 17, 218, 51, 187],⟨areaIndex (2,7,9),true,(54777/500000)⟩⟩,
   .regular ⟨.polynomial 61,[245, 20, 15, 1, 191],⟨areaIndex (0,2,4),true,(334059/1000000)⟩⟩, .regular ⟨.polynomial 62,[0, 22, 15, 217, 186],⟨areaIndex (0,4,8),true,(167621/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[3, 211, 228, 22, 193],⟨areaIndex (2,4,5),true,(13297/100000)⟩⟩, .regular ⟨.polynomial 65,[45, 7, 16, 223, 33],⟨areaIndex (0,2,7),true,(96753/500000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 210, 68, 212, 29],⟨areaIndex (0,3,9),true,(72337/500000)⟩⟩, .regular ⟨.polynomial 88,[13, 211, 228, 213, 30],⟨areaIndex (1,3,9),true,(16949/100000)⟩⟩,
   .regular ⟨.polynomial 68,[55, 20, 23, 251, 17, 241, 195],⟨areaIndex (0,2,4),true,(351409/1000000)⟩⟩, .regular ⟨.polynomial 14,[19, 5, 27, 36, 8, 244, 198],⟨areaIndex (0,2,8),true,(1757/8000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(1757/8000)⟩, ⟨areaIndex (0,2,4),true,(351409/1000000)⟩, ⟨areaIndex (1,3,9),true,(16949/100000)⟩,
   ⟨areaIndex (0,3,9),true,(72337/500000)⟩, ⟨areaIndex (0,2,7),true,(96753/500000)⟩, ⟨areaIndex (2,4,5),true,(13297/100000)⟩,
   ⟨areaIndex (0,4,8),true,(167621/1000000)⟩, ⟨areaIndex (0,2,4),true,(334059/1000000)⟩, ⟨areaIndex (2,7,9),true,(54777/500000)⟩,
   ⟨areaIndex (1,2,4),true,(209941/500000)⟩, ⟨areaIndex (0,1,9),true,(139801/1000000)⟩, ⟨areaIndex (2,8,9),true,(31863/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[28, 231, 60, 2, 228, 16, 200],⟨areaIndex (3,4,7),true,(330627/1000000)⟩⟩, .regular ⟨.polynomial 70,[28, 232, 13, 3, 229, 15, 201],⟨areaIndex (3,5,7),true,(340529/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[7, 55, 214, 21, 226, 16, 200],⟨areaIndex (2,5,8),true,(68137/500000)⟩⟩, .regular ⟨.polynomial 90,[63, 56, 76, 22, 227, 234, 201],⟨areaIndex (2,7,8),true,(113953/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 231, 235, 31, 18, 232, 206],⟨areaIndex (5,7,9),true,(133873/500000)⟩⟩, .regular ⟨.polynomial 20,[219, 14, 236, 33, 7, 65, 198],⟨areaIndex (1,3,7),true,(197347/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[215, 32, 48, 11, 1, 230, 54],⟨areaIndex (5,8,9),true,(3813/15625)⟩⟩, .regular ⟨.polynomial 24,[27, 219, 24, 231, 64, 37, 155],⟨areaIndex (1,4,8),true,(242477/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[262, 217, 253, 23, 45, 6, 63],⟨areaIndex (1,3,8),true,(70439/500000)⟩⟩, .regular ⟨.polynomial 74,[10, 218, 233, 30, 9, 60, 56],⟨areaIndex (0,4,8),true,(196533/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[38, 219, 234, 8, 23, 61, 57],⟨areaIndex (3,4,8),true,(7201/25000)⟩⟩, .regular ⟨.polynomial 76,[235, 6, 22, 62, 37, 220, 58],⟨areaIndex (4,8,9),true,(265701/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(265701/1000000)⟩, ⟨areaIndex (3,4,8),true,(7201/25000)⟩, ⟨areaIndex (0,4,8),true,(196533/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(70439/500000)⟩, ⟨areaIndex (1,4,8),true,(242477/1000000)⟩, ⟨areaIndex (5,8,9),true,(3813/15625)⟩,
   ⟨areaIndex (1,3,7),true,(197347/1000000)⟩, ⟨areaIndex (5,7,9),true,(133873/500000)⟩, ⟨areaIndex (2,7,8),true,(113953/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(68137/500000)⟩, ⟨areaIndex (3,5,7),true,(340529/1000000)⟩, ⟨areaIndex (3,4,7),true,(330627/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 91,[32, 221, 240, 44, 6, 9, 48],⟨areaIndex (1,2,7),true,(106817/500000)⟩⟩, .regular ⟨.polynomial 91,[33, 222, 241, 45, 7, 10, 31],⟨areaIndex (3,5,8),true,(34577/125000)⟩⟩,
   .regular ⟨.polynomial 77,[42, 223, 231, 10, 19, 58, 162],⟨areaIndex (4,7,8),true,(109009/1000000)⟩⟩, .regular ⟨.polynomial 78,[270, 229, 39, 246, 269, 23, 217],⟨areaIndex (0,7,9),true,(52117/500000)⟩⟩,
   .regular ⟨.polynomial 79,[222, 220, 42],⟨areaIndex (0,2,4),false,(205977/250000)⟩⟩, .regular ⟨.polynomial 32,[4, 11, 245],⟨areaIndex (1,2,3),true,(503981/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[218, 216, 44],⟨areaIndex (1,2,4),false,(711679/1000000)⟩⟩, .regular ⟨.polynomial 92,[10, 51, 5],⟨areaIndex (1,3,5),true,(678273/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 74, 5],⟨areaIndex (1,4,7),true,(258577/500000)⟩⟩, .regular ⟨.polynomial 83,[13, 74, 9],⟨areaIndex (1,4,9),true,(344489/500000)⟩⟩,
   .regular ⟨.polynomial 84,[54, 75, 15],⟨areaIndex (1,5,9),true,(685611/1000000)⟩⟩, .regular ⟨.polynomial 34,[251, 19, 67],⟨areaIndex (2,3,8),true,(347021/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(347021/1000000)⟩, ⟨areaIndex (1,5,9),true,(685611/1000000)⟩, ⟨areaIndex (1,4,9),true,(344489/500000)⟩,
   ⟨areaIndex (1,4,7),true,(258577/500000)⟩, ⟨areaIndex (1,3,5),true,(678273/1000000)⟩, ⟨areaIndex (1,2,4),false,(711679/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(503981/1000000)⟩, ⟨areaIndex (0,2,4),false,(205977/250000)⟩, ⟨areaIndex (0,7,9),true,(52117/500000)⟩,
   ⟨areaIndex (4,7,8),true,(109009/1000000)⟩, ⟨areaIndex (3,5,8),true,(34577/125000)⟩, ⟨areaIndex (1,2,7),true,(106817/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[248, 20, 9],⟨areaIndex (2,4,7),true,(157981/500000)⟩⟩, .regular ⟨.polynomial 36,[22, 21, 234],⟨areaIndex (2,5,7),true,(343227/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 34, 21],⟨areaIndex (2,5,9),true,(720527/1000000)⟩⟩, .regular ⟨.polynomial 38,[23, 35, 69],⟨areaIndex (2,8,9),true,(3367/10000)⟩⟩,
   .regular ⟨.polynomial 42,[10],⟨areaIndex (1,2,5),true,(503981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,4, false⟩,[235, 37, 13, 33, 12, 233],⟨areaIndex (0,4,7),false,(178313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[235, 19, 20, 275, 70, 24, 9],⟨areaIndex (1,7,8),true,(3711/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[236, 20, 21, 276, 41, 33, 9],⟨areaIndex (1,8,9),true,(3266/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[2, 17, 81, 22, 35, 248, 246],⟨areaIndex (3,8,9),true,(100897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[235, 261, 27, 20, 4, 181],⟨areaIndex (2,5,7),false,(440631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,1,4, false⟩,[234, 42, 265, 21, 15, 232],⟨areaIndex (1,4,7),false,(681003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[235, 43, 266, 22, 26, 11, 2],⟨areaIndex (3,7,8),true,(1211/8000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(1211/8000)⟩, ⟨areaIndex (1,4,7),false,(681003/1000000)⟩, ⟨areaIndex (2,5,7),false,(440631/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(100897/1000000)⟩, ⟨areaIndex (1,8,9),true,(3266/15625)⟩, ⟨areaIndex (1,7,8),true,(3711/20000)⟩,
   ⟨areaIndex (0,4,7),false,(178313/250000)⟩, ⟨areaIndex (1,2,5),true,(503981/1000000)⟩, ⟨areaIndex (2,8,9),true,(3367/10000)⟩,
   ⟨areaIndex (2,5,9),true,(720527/1000000)⟩, ⟨areaIndex (2,5,7),true,(343227/1000000)⟩, ⟨areaIndex (2,4,7),true,(157981/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,9, true⟩,[236, 44, 267, 23, 14, 62],⟨areaIndex (4,7,9),true,(264021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[236, 26, 29, 28, 268, 251, 0],⟨areaIndex (7,8,9),true,(29991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,4, false⟩,[3, 23, 7, 30, 3],⟨areaIndex (1,4,8),false,(96611/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,7, false⟩,[4, 24, 8, 31, 26, 14],⟨areaIndex (2,7,8),true,(24057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[236, 39, 15, 268, 267, 66],⟨areaIndex (2,7,9),true,(112097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[237, 40, 16, 269, 189, 258],⟨areaIndex (3,5,7),false,(46623/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[190, 40, 16, 270, 24, 13],⟨areaIndex (1,2,7),true,(30299/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[191, 41, 17, 271, 245, 23],⟨areaIndex (1,3,7),false,(137853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[237, 32, 16, 268, 15, 278, 21],⟨areaIndex (1,5,8),true,(152677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[238, 33, 17, 269, 50, 18],⟨areaIndex (2,5,8),true,(139387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 255, 6, 0, 74, 263, 45],⟨areaIndex (3,4,8),true,(19163/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[13, 256, 7, 1, 73, 258, 10],⟨areaIndex (4,8,9),true,(139933/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(139933/500000)⟩, ⟨areaIndex (3,4,8),true,(19163/62500)⟩, ⟨areaIndex (2,5,8),true,(139387/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(152677/500000)⟩, ⟨areaIndex (1,3,7),false,(137853/500000)⟩, ⟨areaIndex (1,2,7),true,(30299/125000)⟩,
   ⟨areaIndex (3,5,7),false,(46623/100000)⟩, ⟨areaIndex (2,7,9),true,(112097/1000000)⟩, ⟨areaIndex (2,7,8),true,(24057/200000)⟩,
   ⟨areaIndex (1,4,8),false,(96611/250000)⟩, ⟨areaIndex (7,8,9),true,(29991/250000)⟩, ⟨areaIndex (4,7,9),true,(264021/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[12, 33],⟨areaIndex (2,3,4),true,(383617/500000)⟩⟩, .regular ⟨.polynomial 52,[6, 43, 277],⟨areaIndex (1,2,3),true,(532739/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[250, 281, 9],⟨areaIndex (1,2,7),false,(2681/8000)⟩⟩, .regular ⟨.polynomial 93,[42, 43, 4],⟨areaIndex (1,3,4),true,(689963/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[44, 20, 4],⟨areaIndex (1,4,9),true,(731367/1000000)⟩⟩, .regular ⟨.polynomial 54,[8, 22, 262],⟨areaIndex (1,5,7),true,(18247/31250)⟩⟩,
   .regular ⟨.polynomial 56,[282, 14, 18],⟨areaIndex (2,3,8),true,(18233/50000)⟩⟩, .regular ⟨.polynomial 94,[279, 15, 40],⟨areaIndex (2,4,7),true,(161147/500000)⟩⟩,
   .regular ⟨.polynomial 2,[249, 0, 15],⟨areaIndex (4,7,9),false,(45943/125000)⟩⟩, .regular ⟨.polynomial 57,[11, 17, 266],⟨areaIndex (2,5,7),true,(11021/31250)⟩⟩,
   .regular ⟨.polynomial 59,[8, 63, 29, 9, 206],⟨areaIndex (1,2,4),true,(25221/50000)⟩⟩, .regular ⟨.polynomial 95,[0, 271, 293, 283, 20],⟨areaIndex (2,4,5),true,(147021/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(147021/1000000)⟩, ⟨areaIndex (1,2,4),true,(25221/50000)⟩, ⟨areaIndex (2,5,7),true,(11021/31250)⟩,
   ⟨areaIndex (4,7,9),false,(45943/125000)⟩, ⟨areaIndex (2,4,7),true,(161147/500000)⟩, ⟨areaIndex (2,3,8),true,(18233/50000)⟩,
   ⟨areaIndex (1,5,7),true,(18247/31250)⟩, ⟨areaIndex (1,4,9),true,(731367/1000000)⟩, ⟨areaIndex (1,3,4),true,(689963/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(2681/8000)⟩, ⟨areaIndex (1,2,3),true,(532739/1000000)⟩, ⟨areaIndex (2,3,4),true,(383617/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 96,[54, 2, 6, 288, 9],⟨areaIndex (3,5,7),true,(184859/500000)⟩⟩, .regular ⟨.polynomial 97,[7, 275, 292, 0, 17],⟨areaIndex (5,7,9),true,(321671/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[290, 0, 4, 276, 20],⟨areaIndex (2,7,9),true,(8407/62500)⟩⟩, .regular ⟨.polynomial 99,[7, 25, 0, 48, 6],⟨areaIndex (2,7,8),true,(145089/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[11, 278, 295, 280, 7],⟨areaIndex (1,3,9),true,(20859/100000)⟩⟩, .regular ⟨.polynomial 15,[16, 296, 9, 0, 293, 12, 265],⟨areaIndex (3,4,7),true,(38243/100000)⟩⟩,
   .regular ⟨.polynomial 100,[294, 34, 2, 1, 11, 297, 266],⟨areaIndex (3,7,8),true,(77391/500000)⟩⟩, .regular ⟨.polynomial 20,[281, 8, 298, 18, 2, 11, 260],⟨areaIndex (1,3,7),true,(28913/125000)⟩⟩,
   .regular ⟨.polynomial 101,[8, 0, 302, 296, 39, 2, 26],⟨areaIndex (1,2,4),true,(253789/500000)⟩⟩, .regular ⟨.polynomial 77,[20, 278, 286, 5, 9, 2, 217],⟨areaIndex (4,7,8),true,(23727/200000)⟩⟩,
   .regular ⟨.polynomial 102,[21, 301, 18, 7, 1, 284, 272],⟨areaIndex (4,7,9),true,(158881/500000)⟩⟩, .regular ⟨.polynomial 35,[295, 7, 1],⟨areaIndex (2,4,7),true,(89181/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(89181/250000)⟩, ⟨areaIndex (4,7,9),true,(158881/500000)⟩, ⟨areaIndex (4,7,8),true,(23727/200000)⟩,
   ⟨areaIndex (1,2,4),true,(253789/500000)⟩, ⟨areaIndex (1,3,7),true,(28913/125000)⟩, ⟨areaIndex (3,7,8),true,(77391/500000)⟩,
   ⟨areaIndex (3,4,7),true,(38243/100000)⟩, ⟨areaIndex (1,3,9),true,(20859/100000)⟩, ⟨areaIndex (2,7,8),true,(145089/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(8407/62500)⟩, ⟨areaIndex (5,7,9),true,(321671/1000000)⟩, ⟨areaIndex (3,5,7),true,(184859/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 103,[265, 9, 1],⟨areaIndex (2,4,7),false,(349661/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(349661/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,4,7)) (low := (89181/250000))
    (high := (349661/1000000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmmppStage0
