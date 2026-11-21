module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((6547/50000),(270339/1000000)), ((26711/200000),(30813/100000)), ((482291/1000000),(52391/62500)), ((21467/50000),(350549/500000)), ((26711/200000),(17173/40000)), ((602657/1000000),(408709/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((492091/1000000),(907/1000)), ((53729/100000),(402911/500000)), ((45311/200000),(572151/1000000)), ((48519/125000),(29591/50000)), ((359253/500000),(1)), ((131527/1000000),(29469/62500))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(470558111/781250000)⟩, ⟨areaIndex (3,4,9),false,(577641064683/1000000000000)⟩, ⟨areaIndex (3,4,8),false,(12558368859/25000000000)⟩,
   ⟨areaIndex (3,4,5),false,(18870092841/40000000000)⟩, ⟨areaIndex (2,3,5),false,(4758236943/6250000000)⟩, ⟨areaIndex (2,3,4),false,(11909486127/15625000000)⟩,
   ⟨areaIndex (1,5,9),false,(77121945573/100000000000)⟩, ⟨areaIndex (1,4,9),false,(173289/200000)⟩, ⟨areaIndex (1,3,5),false,(1002353603/1250000000)⟩,
   ⟨areaIndex (1,3,4),false,(173289/200000)⟩, ⟨areaIndex (0,5,9),false,(343239/500000)⟩, ⟨areaIndex (0,4,9),false,(173796320643/200000000000)⟩,
   ⟨areaIndex (0,4,5),false,(5894443347/20000000000)⟩, ⟨areaIndex (0,3,8),false,(98318997/250000000)⟩, ⟨areaIndex (0,3,5),false,(343239/500000)⟩,
   ⟨areaIndex (0,3,4),false,(207301797/250000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(28585811553/62500000000)⟩, ⟨areaIndex (2,3,4),true,(16865721777/50000000000)⟩,
   ⟨areaIndex (1,4,9),true,(4415400909/12500000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(26711/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(54925283279/100000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(437900642841/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(166159/500000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(26041334339/100000000000)⟩, ⟨areaIndex (0,2,5),true,(80136990269/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(343569543/1250000000)⟩, ⟨areaIndex (0,1,9),true,(3766382897/40000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(26711/200000)⟩, ⟨areaIndex (0,1,3),true,(42698203/250000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (470558111/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (577641064683/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (12558368859/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (18870092841/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (4758236943/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (11909486127/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (77121945573/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (173289/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1002353603/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (173289/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (343239/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (173796320643/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (5894443347/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (98318997/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (343239/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (207301797/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (28585811553/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (16865721777/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (4415400909/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (26711/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (54925283279/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (437900642841/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (166159/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (26041334339/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (80136990269/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (343569543/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (3766382897/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (26711/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (42698203/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,8) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 4 5 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 4 3 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 8 3 4 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 9 3 4 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 2 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 9 0 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 0 3 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 5 0 4 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 7 2 3 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 8 0 3 4 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 0 1 3 4

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,5,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,4,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((868473/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,3,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,2,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,3,4) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,5,9) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,4,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 0 7 2 5 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 1 4 0 3 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 8 0 3 4 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 1 3 8 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 8 2 3 5 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,3,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,3,4) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,3,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,4,5) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 8 2 3 5 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,3,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (2,4,5,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((868473/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation72 : Relation := .fan (0,3,4) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,3,4,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 5 8 1 3 4 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,2,4,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (0,4,7) 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨1,0,2,3,8⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨1,0,3,4,8⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 0 2 1 3 7 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 0 4 2 3 5 8

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 0 4 2 3 5 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 0 7 1 3 4 8

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 0 7 2 3 5 8

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 0 7 2 3 5 9

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 1 2 0 3 4 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 1 2 0 4 7 8

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 1 3 4 5 8 9

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 2 5 0 3 4 9

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 2 5 0 3 7 8

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 2 5 1 3 4 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 2 5 1 3 4 9

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 2 8 1 3 4 9

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 3 5 0 1 7 8

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 3 8 0 1 2 5

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .six 4 7 0 2 3 5

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 4 7 0 2 3 9

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 4 7 1 2 3 9

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 4 7 1 3 8 9

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 4 7 1 5 8 9

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 4 7 3 5 8 9

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 4 8 1 2 3 5

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 4 9 0 1 7 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 5 7 0 3 4 9

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 5 9 0 1 7 8

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .affine (0,3,5,7)

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .affine (0,3,5,9)

def clause123 : Clause := [(relation123.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 49, 24],⟨areaIndex (0,4,7),false,(80401/125000)⟩⟩, .regular ⟨.polynomial 1,[4, 25, 22],⟨areaIndex (4,5,7),false,(285753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 26, 22],⟨areaIndex (4,7,8),false,(63267/200000)⟩⟩, .regular ⟨.polynomial 3,[54, 44, 52, 49, 2],⟨areaIndex (0,3,8),true,(11379/100000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 40, 43, 42, 11],⟨areaIndex (1,2,3),true,(104437/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 27, 56, 35, 10],⟨areaIndex (0,3,9),true,(92643/500000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 27, 56, 30, 9],⟨areaIndex (0,3,7),true,(8093/40000)⟩⟩, .regular ⟨.polynomial 7,[3, 29, 1, 30, 22],⟨areaIndex (3,8,9),true,(25157/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 30, 46, 38, 13],⟨areaIndex (1,3,9),true,(61453/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 30, 46, 33, 12],⟨areaIndex (1,3,7),true,(245091/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 32, 1, 35, 19],⟨areaIndex (3,5,9),true,(108219/500000)⟩⟩, .regular ⟨.polynomial 11,[43, 32, 42, 35, 14],⟨areaIndex (2,3,7),true,(78331/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(78331/500000)⟩, ⟨areaIndex (3,5,9),true,(108219/500000)⟩, ⟨areaIndex (1,3,7),true,(245091/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(61453/500000)⟩, ⟨areaIndex (3,8,9),true,(25157/250000)⟩, ⟨areaIndex (0,3,7),true,(8093/40000)⟩,
   ⟨areaIndex (0,3,9),true,(92643/500000)⟩, ⟨areaIndex (1,2,3),true,(104437/1000000)⟩, ⟨areaIndex (0,3,8),true,(11379/100000)⟩,
   ⟨areaIndex (4,7,8),false,(63267/200000)⟩, ⟨areaIndex (4,5,7),false,(285753/1000000)⟩, ⟨areaIndex (0,4,7),false,(80401/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 1, 34, 33, 15],⟨areaIndex (3,7,9),true,(97669/1000000)⟩⟩, .regular ⟨.polynomial 13,[70, 36, 64, 47, 22],⟨areaIndex (0,4,8),true,(14687/125000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 3, 40, 39, 18],⟨areaIndex (4,5,9),true,(181563/1000000)⟩⟩, .regular ⟨.polynomial 15,[1, 35, 56, 38, 12],⟨areaIndex (0,3,8),true,(58283/500000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 10, 32, 70, 42, 0, 30],⟨areaIndex (2,8,9),true,(6857/62500)⟩⟩, .regular ⟨.polynomial 17,[36, 11, 33, 68, 2, 1, 31],⟨areaIndex (4,8,9),true,(2999/20000)⟩⟩,
   .regular ⟨.polynomial 18,[34, 69, 10, 66, 7, 4, 29],⟨areaIndex (3,5,8),true,(114307/1000000)⟩⟩, .regular ⟨.polynomial 19,[44, 60, 40, 5, 43, 62, 32],⟨areaIndex (4,5,7),true,(115753/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[45, 61, 41, 6, 44, 63, 18],⟨areaIndex (0,3,8),true,(159309/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 15, 42, 66, 45, 63, 24],⟨areaIndex (0,7,9),true,(186791/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[45, 81, 8, 17, 1, 62, 37],⟨areaIndex (1,2,8),true,(99691/1000000)⟩⟩, .regular ⟨.polynomial 22,[46, 78, 9, 14, 2, 56, 38],⟨areaIndex (1,8,9),true,(731/6250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(731/6250)⟩, ⟨areaIndex (1,2,8),true,(99691/1000000)⟩, ⟨areaIndex (0,7,9),true,(186791/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(159309/1000000)⟩, ⟨areaIndex (4,5,7),true,(115753/1000000)⟩, ⟨areaIndex (3,5,8),true,(114307/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(2999/20000)⟩, ⟨areaIndex (2,8,9),true,(6857/62500)⟩, ⟨areaIndex (0,3,8),true,(58283/500000)⟩,
   ⟨areaIndex (4,5,9),true,(181563/1000000)⟩, ⟨areaIndex (0,4,8),true,(14687/125000)⟩, ⟨areaIndex (3,7,9),true,(97669/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[3, 50, 16, 77, 18, 51, 28],⟨areaIndex (0,8,9),true,(511/5000)⟩⟩, .regular ⟨.polynomial 24,[72, 6, 66, 50, 11, 46, 39],⟨areaIndex (4,7,8),true,(100171/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[57, 44, 52, 50, 56, 6, 26],⟨areaIndex (2,4,7),true,(32893/250000)⟩⟩, .regular ⟨.polynomial 26,[78, 43, 49, 70, 21, 46, 38],⟨areaIndex (3,5,8),true,(123961/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[86, 2, 66, 69, 85, 48, 43],⟨areaIndex (1,7,8),true,(113447/1000000)⟩⟩, .regular ⟨.polynomial 28,[44, 22, 53],⟨areaIndex (0,4,7),false,(533883/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 73, 2],⟨areaIndex (0,3,5),true,(37627/100000)⟩⟩, .regular ⟨.polynomial 30,[17, 72, 5],⟨areaIndex (0,4,7),true,(310667/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[75, 7, 48],⟨areaIndex (0,5,9),true,(1441/5000)⟩⟩, .regular ⟨.polynomial 32,[10, 67, 61],⟨areaIndex (1,2,4),true,(285691/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[43, 24, 58],⟨areaIndex (1,4,7),false,(264177/500000)⟩⟩, .regular ⟨.polynomial 34,[69, 11, 17],⟨areaIndex (1,4,9),true,(35991/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(35991/100000)⟩, ⟨areaIndex (1,4,7),false,(264177/500000)⟩, ⟨areaIndex (1,2,4),true,(285691/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(1441/5000)⟩, ⟨areaIndex (0,4,7),true,(310667/1000000)⟩, ⟨areaIndex (0,3,5),true,(37627/100000)⟩,
   ⟨areaIndex (0,4,7),false,(533883/1000000)⟩, ⟨areaIndex (1,7,8),true,(113447/1000000)⟩, ⟨areaIndex (3,5,8),true,(123961/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(32893/250000)⟩, ⟨areaIndex (4,7,8),true,(100171/1000000)⟩, ⟨areaIndex (0,8,9),true,(511/5000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[24, 9, 60],⟨areaIndex (2,3,4),true,(190617/500000)⟩⟩, .regular ⟨.polynomial 36,[64, 20, 53],⟨areaIndex (2,5,9),true,(9241/31250)⟩⟩,
   .regular ⟨.polynomial 37,[62, 59, 18],⟨areaIndex (3,4,5),true,(301753/1000000)⟩⟩, .regular ⟨.polynomial 38,[63, 26, 57],⟨areaIndex (3,4,9),true,(283669/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[91],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 40,[2],⟨areaIndex (3,5,9),false,(1771/3125)⟩⟩,
   .support 41 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [36, 1] ⟨areaIndex (1,3,9),true,(129863/1000000)⟩, .regular ⟨.polynomial 42,[4],⟨areaIndex (2,3,5),false,(698247/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[73],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, false⟩,[60, 69, 13, 38, 59, 57],⟨areaIndex (0,5,7),false,(513899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[61, 70, 14, 39, 105, 41, 12],⟨areaIndex (1,2,7),true,(144301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[62, 71, 15, 40, 102, 4, 11],⟨areaIndex (1,7,9),true,(86189/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(86189/500000)⟩, ⟨areaIndex (1,2,7),true,(144301/1000000)⟩, ⟨areaIndex (0,5,7),false,(513899/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(698247/1000000)⟩, ⟨areaIndex (1,3,9),true,(129863/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(1771/3125)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,9),true,(283669/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(301753/1000000)⟩, ⟨areaIndex (2,5,9),true,(9241/31250)⟩, ⟨areaIndex (2,3,4),true,(190617/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[63, 72, 16, 41, 96, 9],⟨areaIndex (4,5,7),true,(123483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[19, 23, 90, 35, 100, 42],⟨areaIndex (0,3,8),true,(82709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[20, 24, 91, 36, 95, 28],⟨areaIndex (0,8,9),true,(29347/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[21, 25, 92, 37, 110, 17, 4],⟨areaIndex (1,2,8),true,(2154/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[22, 26, 93, 38, 110, 90, 42],⟨areaIndex (1,3,8),true,(69571/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[23, 27, 94, 39, 108, 17, 5],⟨areaIndex (1,8,9),true,(78833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[8, 71, 95, 97, 108, 85, 42],⟨areaIndex (2,3,8),true,(23247/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[65, 71, 4, 98, 106, 16, 15],⟨areaIndex (3,4,8),true,(6847/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[66, 72, 5, 99, 24, 7, 74],⟨areaIndex (4,7,8),true,(1277/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[66, 1, 91, 4, 115, 72],⟨areaIndex (0,3,8),false,(86271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[67, 2, 92, 5, 115, 109],⟨areaIndex (0,4,8),true,(6363/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[68, 3, 93, 6, 96, 94],⟨areaIndex (1,5,8),true,(101849/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(101849/1000000)⟩, ⟨areaIndex (0,4,8),true,(6363/50000)⟩, ⟨areaIndex (0,3,8),false,(86271/250000)⟩,
   ⟨areaIndex (4,7,8),true,(1277/10000)⟩, ⟨areaIndex (3,4,8),true,(6847/20000)⟩, ⟨areaIndex (2,3,8),true,(23247/100000)⟩,
   ⟨areaIndex (1,8,9),true,(78833/500000)⟩, ⟨areaIndex (1,3,8),true,(69571/250000)⟩, ⟨areaIndex (1,2,8),true,(2154/15625)⟩,
   ⟨areaIndex (0,8,9),true,(29347/250000)⟩, ⟨areaIndex (0,3,8),true,(82709/500000)⟩, ⟨areaIndex (4,5,7),true,(123483/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[68, 32, 0, 7, 99, 90, 22],⟨areaIndex (2,8,9),true,(40837/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[26, 4, 32, 95, 117, 109, 105],⟨areaIndex (0,5,8),true,(125739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[68, 78, 8, 2, 52, 83, 49],⟨areaIndex (3,7,8),true,(27989/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 35, 90, 8, 122, 121, 119],⟨areaIndex (0,1,8),true,(103361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[67, 15, 85, 88, 115, 33],⟨areaIndex (0,3,7),true,(21099/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[68, 16, 86, 89, 80, 113],⟨areaIndex (0,4,7),false,(483939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[69, 17, 87, 90, 80, 78],⟨areaIndex (0,5,7),false,(236959/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[70, 18, 88, 91, 61, 112, 34],⟨areaIndex (0,7,9),true,(255373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[71, 19, 89, 92, 77, 103],⟨areaIndex (1,4,7),false,(498499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[72, 20, 90, 93, 32, 100],⟨areaIndex (2,3,7),true,(4133/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[73, 21, 91, 94, 25, 99],⟨areaIndex (2,4,7),false,(381727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[74, 22, 92, 95, 31, 60],⟨areaIndex (3,7,9),true,(98589/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(98589/1000000)⟩, ⟨areaIndex (2,4,7),false,(381727/1000000)⟩, ⟨areaIndex (2,3,7),true,(4133/25000)⟩,
   ⟨areaIndex (1,4,7),false,(498499/1000000)⟩, ⟨areaIndex (0,7,9),true,(255373/1000000)⟩, ⟨areaIndex (0,5,7),false,(236959/500000)⟩,
   ⟨areaIndex (0,4,7),false,(483939/1000000)⟩, ⟨areaIndex (0,3,7),true,(21099/100000)⟩, ⟨areaIndex (0,1,8),true,(103361/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(27989/250000)⟩, ⟨areaIndex (0,5,8),true,(125739/1000000)⟩, ⟨areaIndex (2,8,9),true,(40837/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[73, 90, 0, 96, 44, 91, 88],⟨areaIndex (5,7,8),true,(1531/15625)⟩⟩, .regular ⟨.polynomial 44,[114, 10],⟨areaIndex (0,3,4),true,(355903/500000)⟩⟩,
   .regular ⟨.polynomial 45,[45, 11],⟨areaIndex (1,3,4),true,(732253/1000000)⟩⟩, .regular ⟨.polynomial 46,[25, 13, 47],⟨areaIndex (0,3,5),true,(207559/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 117, 3],⟨areaIndex (0,5,7),true,(316723/1000000)⟩⟩, .regular ⟨.polynomial 48,[25, 111, 105],⟨areaIndex (1,2,4),true,(20241/62500)⟩⟩,
   .regular ⟨.polynomial 49,[8, 51, 102],⟨areaIndex (2,3,4),true,(97473/250000)⟩⟩, .regular ⟨.polynomial 50,[106, 18, 95],⟨areaIndex (2,5,9),true,(87337/250000)⟩⟩,
   .regular ⟨.polynomial 1,[104, 101, 31],⟨areaIndex (3,4,5),true,(309483/1000000)⟩⟩, .regular ⟨.polynomial 51,[105, 9, 99],⟨areaIndex (3,4,9),true,(284589/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[141, 6, 138, 136, 41],⟨areaIndex (0,2,5),true,(209697/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 124, 18, 24, 17],⟨areaIndex (0,3,8),true,(192273/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(192273/1000000)⟩, ⟨areaIndex (0,2,5),true,(209697/1000000)⟩, ⟨areaIndex (3,4,9),true,(284589/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(309483/1000000)⟩, ⟨areaIndex (2,5,9),true,(87337/250000)⟩, ⟨areaIndex (2,3,4),true,(97473/250000)⟩,
   ⟨areaIndex (1,2,4),true,(20241/62500)⟩, ⟨areaIndex (0,5,7),true,(316723/1000000)⟩, ⟨areaIndex (0,3,5),true,(207559/500000)⟩,
   ⟨areaIndex (1,3,4),true,(732253/1000000)⟩, ⟨areaIndex (0,3,4),true,(355903/500000)⟩, ⟨areaIndex (5,7,8),true,(1531/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[143, 121, 140, 79, 43],⟨areaIndex (1,2,5),true,(19867/100000)⟩⟩, .regular ⟨.polynomial 4,[7, 42, 124, 10, 92],⟨areaIndex (1,2,3),true,(3973/31250)⟩⟩,
   .regular ⟨.polynomial 5,[140, 4, 12, 116, 41],⟨areaIndex (0,3,9),true,(200303/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 108, 11, 111, 90],⟨areaIndex (0,3,7),true,(111079/500000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 6, 1, 32, 103],⟨areaIndex (3,8,9),true,(148687/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 7, 14, 119, 44],⟨areaIndex (1,3,9),true,(144633/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 111, 127, 114, 93],⟨areaIndex (1,3,7),true,(31579/125000)⟩⟩, .regular ⟨.polynomial 10,[128, 9, 1, 10, 100],⟨areaIndex (3,5,9),true,(116033/500000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 113, 123, 116, 95],⟨areaIndex (2,3,7),true,(167027/1000000)⟩⟩, .regular ⟨.polynomial 12,[117, 1, 11, 114, 96],⟨areaIndex (3,7,9),true,(101851/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[151, 38, 20, 128, 103],⟨areaIndex (0,4,8),true,(32293/250000)⟩⟩, .regular ⟨.polynomial 15,[0, 32, 136, 39, 37],⟨areaIndex (4,7,8),true,(13417/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(13417/100000)⟩, ⟨areaIndex (0,4,8),true,(32293/250000)⟩, ⟨areaIndex (3,7,9),true,(101851/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(167027/1000000)⟩, ⟨areaIndex (3,5,9),true,(116033/500000)⟩, ⟨areaIndex (1,3,7),true,(31579/125000)⟩,
   ⟨areaIndex (1,3,9),true,(144633/1000000)⟩, ⟨areaIndex (3,8,9),true,(148687/1000000)⟩, ⟨areaIndex (0,3,7),true,(111079/500000)⟩,
   ⟨areaIndex (0,3,9),true,(200303/1000000)⟩, ⟨areaIndex (1,2,3),true,(3973/31250)⟩, ⟨areaIndex (1,2,5),true,(19867/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 54,[123, 28, 112, 148, 16, 137, 29],⟨areaIndex (2,8,9),true,(16977/100000)⟩⟩, .regular ⟨.polynomial 19,[16, 138, 118, 2, 121, 35, 39],⟨areaIndex (4,5,7),true,(152103/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 132, 35, 155, 139, 23, 29],⟨areaIndex (0,3,8),true,(208049/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 35, 147, 46, 23, 133, 114],⟨areaIndex (1,5,8),true,(23269/200000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 20, 11, 17, 13, 127, 56],⟨areaIndex (0,8,9),true,(175423/1000000)⟩⟩, .regular ⟨.polynomial 57,[48, 21, 12, 16, 11, 128, 57],⟨areaIndex (1,8,9),true,(251/1250)⟩⟩,
   .regular ⟨.polynomial 25,[133, 120, 22, 126, 132, 4, 31],⟨areaIndex (3,5,9),true,(233597/1000000)⟩⟩, .regular ⟨.polynomial 25,[134, 121, 23, 127, 133, 5, 61],⟨areaIndex (2,4,7),true,(31469/200000)⟩⟩,
   .regular ⟨.polynomial 58,[1, 132, 24, 48, 134, 123, 60],⟨areaIndex (4,8,9),true,(3356/15625)⟩⟩, .regular ⟨.polynomial 26,[31, 121, 23, 43, 18, 124, 116],⟨areaIndex (3,5,8),true,(69397/500000)⟩⟩,
   .regular ⟨.polynomial 27,[164, 10, 31, 147, 163, 43, 121],⟨areaIndex (1,7,8),true,(127793/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 148, 11],⟨areaIndex (0,4,7),true,(178171/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(178171/500000)⟩, ⟨areaIndex (1,7,8),true,(127793/1000000)⟩, ⟨areaIndex (3,5,8),true,(69397/500000)⟩,
   ⟨areaIndex (4,8,9),true,(3356/15625)⟩, ⟨areaIndex (2,4,7),true,(31469/200000)⟩, ⟨areaIndex (3,5,9),true,(233597/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(251/1250)⟩, ⟨areaIndex (0,8,9),true,(175423/1000000)⟩, ⟨areaIndex (1,5,8),true,(23269/200000)⟩,
   ⟨areaIndex (0,3,8),true,(208049/1000000)⟩, ⟨areaIndex (4,5,7),true,(152103/1000000)⟩, ⟨areaIndex (2,8,9),true,(16977/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[142, 6, 3],⟨areaIndex (1,4,9),true,(63573/125000)⟩⟩, .regular ⟨.polynomial 35,[16, 5, 133],⟨areaIndex (2,3,4),true,(104343/250000)⟩⟩,
   .regular ⟨.polynomial 59,[55, 137, 4],⟨areaIndex (2,3,5),true,(58033/125000)⟩⟩, .regular ⟨.polynomial 36,[138, 14, 127],⟨areaIndex (2,5,9),true,(35577/100000)⟩⟩,
   .regular ⟨.polynomial 37,[136, 133, 14],⟨areaIndex (3,4,5),true,(338103/1000000)⟩⟩, .regular ⟨.polynomial 38,[137, 19, 131],⟨areaIndex (3,4,9),true,(287851/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[40],⟨areaIndex (0,1,3),false,(144097/500000)⟩⟩, .regular ⟨.polynomial 40,[2],⟨areaIndex (3,5,9),false,(53037/100000)⟩⟩,
   .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,5),false,(661897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[132, 141, 9, 29, 176, 31, 39],⟨areaIndex (1,2,7),true,(169519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[133, 142, 10, 30, 173, 28, 9],⟨areaIndex (1,7,9),true,(709/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[134, 143, 11, 31, 167, 6],⟨areaIndex (4,5,7),true,(77863/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(77863/500000)⟩, ⟨areaIndex (1,7,9),true,(709/3125)⟩, ⟨areaIndex (1,2,7),true,(169519/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(661897/1000000)⟩, ⟨areaIndex (3,5,9),false,(53037/100000)⟩, ⟨areaIndex (0,1,3),false,(144097/500000)⟩,
   ⟨areaIndex (3,4,9),true,(287851/1000000)⟩, ⟨areaIndex (3,4,5),true,(338103/1000000)⟩, ⟨areaIndex (2,5,9),true,(35577/100000)⟩,
   ⟨areaIndex (2,3,5),true,(58033/125000)⟩, ⟨areaIndex (2,3,4),true,(104343/250000)⟩, ⟨areaIndex (1,4,9),true,(63573/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[54, 24, 161, 25, 179, 42, 2],⟨areaIndex (1,2,8),true,(39447/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[55, 25, 162, 26, 179, 46, 30],⟨areaIndex (1,3,8),true,(150267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[56, 26, 163, 27, 177, 13, 3],⟨areaIndex (1,8,9),true,(104613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[57, 27, 164, 28, 36, 9, 29],⟨areaIndex (3,8,9),true,(16489/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[57, 51, 165, 62, 178, 13, 31],⟨areaIndex (2,3,8),true,(247649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[135, 141, 24, 63, 51, 12, 11],⟨areaIndex (3,4,8),true,(358127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[136, 142, 25, 64, 18, 6, 144],⟨areaIndex (4,7,8),true,(28941/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[136, 1, 161, 5, 185, 142],⟨areaIndex (0,3,8),false,(523/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[137, 2, 162, 6, 137],⟨areaIndex (1,3,8),false,(207659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[137, 23, 29, 7, 168, 159, 17],⟨areaIndex (2,8,9),true,(95741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[61, 3, 23, 164, 186, 178, 53],⟨areaIndex (0,5,8),true,(134737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[137, 147, 8, 31, 40, 152, 37],⟨areaIndex (3,7,8),true,(7099/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(7099/62500)⟩, ⟨areaIndex (0,5,8),true,(134737/1000000)⟩, ⟨areaIndex (2,8,9),true,(95741/500000)⟩,
   ⟨areaIndex (1,3,8),false,(207659/500000)⟩, ⟨areaIndex (0,3,8),false,(523/1600)⟩, ⟨areaIndex (4,7,8),true,(28941/200000)⟩,
   ⟨areaIndex (3,4,8),true,(358127/1000000)⟩, ⟨areaIndex (2,3,8),true,(247649/1000000)⟩, ⟨areaIndex (3,8,9),true,(16489/100000)⟩,
   ⟨areaIndex (1,8,9),true,(104613/500000)⟩, ⟨areaIndex (1,3,8),true,(150267/500000)⟩, ⟨areaIndex (1,2,8),true,(39447/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 26, 159, 7, 191, 190, 188],⟨areaIndex (0,1,8),true,(10393/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[16, 27, 160, 8, 48, 170],⟨areaIndex (1,5,8),true,(7427/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[17, 28, 161, 9, 163, 21],⟨areaIndex (4,5,8),true,(106009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[138, 15, 156, 159, 25, 24],⟨areaIndex (2,3,7),true,(173803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[139, 16, 157, 160, 22, 33],⟨areaIndex (3,7,9),true,(25699/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[138, 155, 0, 161, 31, 2, 153],⟨areaIndex (5,7,8),true,(102687/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[179, 6],⟨areaIndex (0,3,4),true,(356717/500000)⟩⟩, .regular ⟨.polynomial 46,[40, 8, 33],⟨areaIndex (0,3,5),true,(24079/50000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 181, 2],⟨areaIndex (0,5,7),true,(41303/125000)⟩⟩, .regular ⟨.polynomial 48,[20, 175, 169],⟨areaIndex (1,2,4),true,(85947/250000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 176, 16],⟨areaIndex (1,3,4),true,(751661/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 9, 37],⟨areaIndex (1,3,5),true,(6977/12500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(6977/12500)⟩, ⟨areaIndex (1,3,4),true,(751661/1000000)⟩, ⟨areaIndex (1,2,4),true,(85947/250000)⟩,
   ⟨areaIndex (0,5,7),true,(41303/125000)⟩, ⟨areaIndex (0,3,5),true,(24079/50000)⟩, ⟨areaIndex (0,3,4),true,(356717/500000)⟩,
   ⟨areaIndex (5,7,8),true,(102687/1000000)⟩, ⟨areaIndex (3,7,9),true,(25699/250000)⟩, ⟨areaIndex (2,3,7),true,(173803/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(106009/1000000)⟩, ⟨areaIndex (1,5,8),true,(7427/62500)⟩, ⟨areaIndex (0,1,8),true,(10393/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[8, 40, 168],⟨areaIndex (2,3,4),true,(106037/250000)⟩⟩, .regular ⟨.polynomial 62,[20, 172, 39],⟨areaIndex (2,3,5),true,(479443/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[174, 173, 11],⟨areaIndex (2,4,5),true,(292009/1000000)⟩⟩, .regular ⟨.polynomial 50,[174, 17, 163],⟨areaIndex (2,5,9),true,(188741/500000)⟩⟩,
   .regular ⟨.polynomial 1,[172, 169, 28],⟨areaIndex (3,4,5),true,(170863/500000)⟩⟩, .regular ⟨.polynomial 51,[173, 12, 167],⟨areaIndex (3,4,9),true,(72199/250000)⟩⟩,
   .regular ⟨.polynomial 52,[209, 10, 206, 204, 35],⟨areaIndex (0,2,5),true,(244101/1000000)⟩⟩, .regular ⟨.polynomial 53,[210, 7, 207, 65, 36],⟨areaIndex (1,2,5),true,(27643/125000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 62, 191, 9, 159],⟨areaIndex (1,2,3),true,(138067/1000000)⟩⟩, .regular ⟨.polynomial 5,[207, 3, 14, 183, 108],⟨areaIndex (0,3,9),true,(202117/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 175, 14, 178, 157],⟨areaIndex (0,3,7),true,(235581/1000000)⟩⟩, .regular ⟨.polynomial 64,[15, 5, 1, 6, 170],⟨areaIndex (3,5,9),true,(251019/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(251019/1000000)⟩, ⟨areaIndex (0,3,7),true,(235581/1000000)⟩, ⟨areaIndex (0,3,9),true,(202117/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(138067/1000000)⟩, ⟨areaIndex (1,2,5),true,(27643/125000)⟩, ⟨areaIndex (0,2,5),true,(244101/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(72199/250000)⟩, ⟨areaIndex (3,4,5),true,(170863/500000)⟩, ⟨areaIndex (2,5,9),true,(188741/500000)⟩,
   ⟨areaIndex (2,4,5),true,(292009/1000000)⟩, ⟨areaIndex (2,3,5),true,(479443/1000000)⟩, ⟨areaIndex (2,3,4),true,(106037/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[3, 6, 13, 186, 111],⟨areaIndex (1,3,9),true,(152257/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 178, 13, 181, 160],⟨areaIndex (1,3,7),true,(129107/500000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 179, 12, 182, 161],⟨areaIndex (2,3,7),true,(178131/1000000)⟩⟩, .regular ⟨.polynomial 12,[183, 3, 9, 180, 162],⟨areaIndex (3,7,9),true,(106417/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[217, 11, 208, 17, 175],⟨areaIndex (1,4,5),true,(69671/500000)⟩⟩, .regular ⟨.polynomial 66,[14, 55, 188, 12, 44],⟨areaIndex (4,5,8),true,(54623/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 6, 14, 13, 45],⟨areaIndex (4,5,9),true,(305629/1000000)⟩⟩, .regular ⟨.polynomial 67,[30, 37, 64, 197, 34],⟨areaIndex (0,4,8),true,(27241/200000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 32, 205, 38, 36],⟨areaIndex (4,7,8),true,(7461/50000)⟩⟩, .regular ⟨.polynomial 19,[16, 206, 186, 1, 189, 34, 37],⟨areaIndex (4,5,7),true,(174311/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 200, 34, 223, 207, 23, 97],⟨areaIndex (0,3,8),true,(21461/100000)⟩⟩, .regular ⟨.polynomial 56,[18, 34, 215, 45, 27, 201, 182],⟨areaIndex (1,5,8),true,(130549/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(130549/1000000)⟩, ⟨areaIndex (0,3,8),true,(21461/100000)⟩, ⟨areaIndex (4,5,7),true,(174311/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(7461/50000)⟩, ⟨areaIndex (0,4,8),true,(27241/200000)⟩, ⟨areaIndex (4,5,9),true,(305629/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(54623/500000)⟩, ⟨areaIndex (1,4,5),true,(69671/500000)⟩, ⟨areaIndex (3,7,9),true,(106417/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(178131/1000000)⟩, ⟨areaIndex (1,3,7),true,(129107/500000)⟩, ⟨areaIndex (1,3,9),true,(152257/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 68,[12, 47, 20, 46, 198, 0, 51],⟨areaIndex (1,8,9),true,(124789/500000)⟩⟩, .regular ⟨.polynomial 23,[2, 21, 45, 18, 15, 196, 52],⟨areaIndex (0,8,9),true,(211601/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 188, 22, 194, 200, 4, 99],⟨areaIndex (3,5,9),true,(251239/1000000)⟩⟩, .regular ⟨.polynomial 25,[25, 189, 23, 195, 201, 5, 55],⟨areaIndex (2,4,7),true,(90413/500000)⟩⟩,
   .regular ⟨.polynomial 26,[33, 188, 22, 41, 18, 10, 183],⟨areaIndex (3,5,8),true,(7327/50000)⟩⟩, .regular ⟨.polynomial 27,[231, 8, 30, 214, 230, 41, 188],⟨areaIndex (1,7,8),true,(33333/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 215, 9],⟨areaIndex (0,4,7),true,(15137/40000)⟩⟩, .regular ⟨.polynomial 69,[53, 7, 2],⟨areaIndex (1,3,5),true,(577623/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 4, 200],⟨areaIndex (2,3,4),true,(451957/1000000)⟩⟩, .regular ⟨.polynomial 59,[52, 204, 4],⟨areaIndex (2,3,5),true,(487189/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[206, 205, 16],⟨areaIndex (2,4,5),true,(147623/500000)⟩⟩, .regular ⟨.polynomial 37,[203, 200, 13],⟨areaIndex (3,4,5),true,(360311/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(360311/1000000)⟩, ⟨areaIndex (2,4,5),true,(147623/500000)⟩, ⟨areaIndex (2,3,5),true,(487189/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(451957/1000000)⟩, ⟨areaIndex (1,3,5),true,(577623/1000000)⟩, ⟨areaIndex (0,4,7),true,(15137/40000)⟩,
   ⟨areaIndex (1,7,8),true,(33333/250000)⟩, ⟨areaIndex (3,5,8),true,(7327/50000)⟩, ⟨areaIndex (2,4,7),true,(90413/500000)⟩,
   ⟨areaIndex (3,5,9),true,(251239/1000000)⟩, ⟨areaIndex (0,8,9),true,(211601/1000000)⟩, ⟨areaIndex (1,8,9),true,(124789/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[204, 20, 198],⟨areaIndex (3,4,9),true,(292417/1000000)⟩⟩, .regular ⟨.polynomial 39,[42],⟨areaIndex (0,1,3),false,(143283/500000)⟩⟩,
   .regular ⟨.polynomial 71,[19],⟨areaIndex (3,4,9),false,(140711/250000)⟩⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (3,5,9),false,(254081/500000)⟩⟩,
   .regular ⟨.polynomial 42,[4],⟨areaIndex (2,3,5),false,(639689/1000000)⟩⟩, .regular ⟨.polynomial 43,[6],⟨areaIndex (2,3,4),false,(352377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[201, 210, 11, 31, 245, 33, 44],⟨areaIndex (1,2,7),true,(184817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[202, 211, 12, 32, 235, 7],⟨areaIndex (4,5,7),true,(34973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[122, 23, 229, 24, 247, 46, 1],⟨areaIndex (1,2,8),true,(41759/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[123, 24, 230, 25, 247, 46, 31],⟨areaIndex (1,3,8),true,(19189/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[124, 25, 231, 26, 244, 13, 31],⟨areaIndex (2,3,8),true,(260577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[201, 207, 21, 60, 52, 11, 10],⟨areaIndex (3,4,8),true,(370381/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(370381/1000000)⟩, ⟨areaIndex (2,3,8),true,(260577/1000000)⟩, ⟨areaIndex (1,3,8),true,(19189/62500)⟩,
   ⟨areaIndex (1,2,8),true,(41759/250000)⟩, ⟨areaIndex (4,5,7),true,(34973/200000)⟩, ⟨areaIndex (1,2,7),true,(184817/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(352377/500000)⟩, ⟨areaIndex (2,3,5),false,(639689/1000000)⟩, ⟨areaIndex (3,5,9),false,(254081/500000)⟩,
   ⟨areaIndex (3,4,9),false,(140711/250000)⟩, ⟨areaIndex (0,1,3),false,(143283/500000)⟩, ⟨areaIndex (3,4,9),true,(292417/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[202, 208, 22, 61, 17, 4, 210],⟨areaIndex (4,7,8),true,(156901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[202, 1, 227, 3, 251, 208],⟨areaIndex (0,3,8),false,(312733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[203, 2, 228, 4, 203],⟨areaIndex (1,3,8),false,(50383/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[203, 22, 27, 5, 234, 225, 47],⟨areaIndex (2,8,9),true,(100961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[127, 3, 22, 230, 252, 244, 55],⟨areaIndex (0,5,8),true,(137293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[203, 213, 28, 29, 39, 218, 37],⟨areaIndex (3,7,8),true,(57597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 25, 225, 7, 257, 256, 254],⟨areaIndex (0,1,8),true,(104309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 26, 226, 8, 47, 23],⟨areaIndex (1,5,8),true,(33659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 27, 227, 9, 21, 20],⟨areaIndex (4,5,8),true,(60009/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[204, 13, 222, 225, 48, 59, 49],⟨areaIndex (1,2,7),true,(194999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[205, 14, 223, 226, 211, 41],⟨areaIndex (1,4,7),false,(497359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[206, 15, 224, 227, 26, 25],⟨areaIndex (2,3,7),true,(9257/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(9257/50000)⟩, ⟨areaIndex (1,4,7),false,(497359/1000000)⟩, ⟨areaIndex (1,2,7),true,(194999/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(60009/500000)⟩, ⟨areaIndex (1,5,8),true,(33659/250000)⟩, ⟨areaIndex (0,1,8),true,(104309/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(57597/500000)⟩, ⟨areaIndex (0,5,8),true,(137293/1000000)⟩, ⟨areaIndex (2,8,9),true,(100961/500000)⟩,
   ⟨areaIndex (1,3,8),false,(50383/125000)⟩, ⟨areaIndex (0,3,8),false,(312733/1000000)⟩, ⟨areaIndex (4,7,8),true,(156901/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[207, 16, 225, 228, 23, 33],⟨areaIndex (3,7,9),true,(53587/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[22, 223, 0, 229, 32, 4, 221],⟨areaIndex (5,7,8),true,(106991/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[39, 42, 14],⟨areaIndex (0,3,4),true,(180299/250000)⟩⟩, .regular ⟨.polynomial 46,[40, 10, 34],⟨areaIndex (0,3,5),true,(498443/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 249, 2],⟨areaIndex (0,5,7),true,(84321/250000)⟩⟩, .regular ⟨.polynomial 48,[20, 243, 237],⟨areaIndex (1,2,4),true,(88259/250000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 244, 18],⟨areaIndex (1,3,4),true,(154081/200000)⟩⟩, .regular ⟨.polynomial 61,[21, 11, 38],⟨areaIndex (1,3,5),true,(2941/5000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 40, 236],⟨areaIndex (2,3,4),true,(229483/500000)⟩⟩, .regular ⟨.polynomial 62,[22, 240, 40],⟨areaIndex (2,3,5),true,(500117/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[242, 241, 13],⟨areaIndex (2,4,5),true,(153009/500000)⟩⟩, .regular ⟨.polynomial 50,[242, 19, 231],⟨areaIndex (2,5,9),true,(193961/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(193961/500000)⟩, ⟨areaIndex (2,4,5),true,(153009/500000)⟩, ⟨areaIndex (2,3,5),true,(500117/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(229483/500000)⟩, ⟨areaIndex (1,3,5),true,(2941/5000)⟩, ⟨areaIndex (1,3,4),true,(154081/200000)⟩,
   ⟨areaIndex (1,2,4),true,(88259/250000)⟩, ⟨areaIndex (0,5,7),true,(84321/250000)⟩, ⟨areaIndex (0,3,5),true,(498443/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(180299/250000)⟩, ⟨areaIndex (5,7,8),true,(106991/1000000)⟩, ⟨areaIndex (3,7,9),true,(53587/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 1,[240, 237, 28],⟨areaIndex (3,4,5),true,(72173/200000)⟩⟩, .regular ⟨.polynomial 51,[241, 12, 235],⟨areaIndex (3,4,9),true,(146587/500000)⟩⟩,
   .regular ⟨.polynomial 52,[277, 10, 274, 272, 36],⟨areaIndex (0,2,5),true,(3137/12500)⟩⟩, .regular ⟨.polynomial 53,[278, 7, 275, 66, 37],⟨areaIndex (1,2,5),true,(235697/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 63, 259, 9, 227],⟨areaIndex (1,2,3),true,(144729/1000000)⟩⟩, .regular ⟨.polynomial 5,[275, 3, 14, 251, 35],⟨areaIndex (0,3,9),true,(52377/250000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 243, 14, 246, 225],⟨areaIndex (0,3,7),true,(60109/250000)⟩⟩, .regular ⟨.polynomial 64,[15, 5, 1, 6, 238],⟨areaIndex (3,5,9),true,(53481/200000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 6, 13, 254, 38],⟨areaIndex (1,3,9),true,(161869/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 246, 13, 249, 228],⟨areaIndex (1,3,7),true,(267831/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[36, 8, 1, 34, 235],⟨areaIndex (3,8,9),true,(4327/25000)⟩⟩, .regular ⟨.polynomial 11,[14, 248, 13, 251, 230],⟨areaIndex (2,3,7),true,(189071/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(189071/1000000)⟩, ⟨areaIndex (3,8,9),true,(4327/25000)⟩, ⟨areaIndex (1,3,7),true,(267831/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(161869/1000000)⟩, ⟨areaIndex (3,5,9),true,(53481/200000)⟩, ⟨areaIndex (0,3,7),true,(60109/250000)⟩,
   ⟨areaIndex (0,3,9),true,(52377/250000)⟩, ⟨areaIndex (1,2,3),true,(144729/1000000)⟩, ⟨areaIndex (1,2,5),true,(235697/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(3137/12500)⟩, ⟨areaIndex (3,4,9),true,(146587/500000)⟩, ⟨areaIndex (3,4,5),true,(72173/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 12,[252, 4, 10, 249, 231],⟨areaIndex (3,7,9),true,(110511/1000000)⟩⟩, .regular ⟨.polynomial 65,[286, 12, 277, 18, 244],⟨areaIndex (1,4,5),true,(144527/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[10, 57, 18, 257, 45],⟨areaIndex (1,5,8),true,(139507/1000000)⟩⟩, .regular ⟨.polynomial 66,[16, 58, 258, 14, 46],⟨areaIndex (4,5,8),true,(61283/500000)⟩⟩,
   .regular ⟨.polynomial 67,[33, 40, 65, 266, 37],⟨areaIndex (0,4,8),true,(18171/125000)⟩⟩, .regular ⟨.polynomial 15,[0, 35, 274, 41, 39],⟨areaIndex (4,7,8),true,(163689/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 275, 255, 1, 258, 37, 40],⟨areaIndex (4,5,7),true,(19137/100000)⟩⟩, .regular ⟨.polynomial 55,[12, 269, 37, 292, 276, 24, 32],⟨areaIndex (0,3,8),true,(219947/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[12, 47, 20, 46, 266, 5, 51],⟨areaIndex (1,8,9),true,(276293/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 21, 10, 18, 15, 264, 52],⟨areaIndex (0,8,9),true,(231741/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 256, 22, 262, 268, 3, 54],⟨areaIndex (2,4,7),true,(39509/200000)⟩⟩, .regular ⟨.polynomial 26,[32, 255, 21, 42, 17, 7, 250],⟨areaIndex (3,5,8),true,(153053/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(153053/1000000)⟩, ⟨areaIndex (2,4,7),true,(39509/200000)⟩, ⟨areaIndex (0,8,9),true,(231741/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(276293/1000000)⟩, ⟨areaIndex (0,3,8),true,(219947/1000000)⟩, ⟨areaIndex (4,5,7),true,(19137/100000)⟩,
   ⟨areaIndex (4,7,8),true,(163689/1000000)⟩, ⟨areaIndex (0,4,8),true,(18171/125000)⟩, ⟨areaIndex (4,5,8),true,(61283/500000)⟩,
   ⟨areaIndex (1,5,8),true,(139507/1000000)⟩, ⟨areaIndex (1,4,5),true,(144527/1000000)⟩, ⟨areaIndex (3,7,9),true,(110511/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[298, 6, 29, 281, 297, 42, 255],⟨areaIndex (1,7,8),true,(138673/1000000)⟩⟩, .regular ⟨.polynomial 75,[5, 8, 49],⟨areaIndex (0,3,4),true,(45981/62500)⟩⟩,
   .regular ⟨.polynomial 30,[9, 283, 8],⟨areaIndex (0,4,7),true,(402057/1000000)⟩⟩, .regular ⟨.polynomial 69,[53, 12, 3],⟨areaIndex (1,3,5),true,(18737/31250)⟩⟩,
   .regular ⟨.polynomial 35,[16, 5, 268],⟨areaIndex (2,3,4),true,(7494/15625)⟩⟩, .regular ⟨.polynomial 59,[54, 272, 5],⟨areaIndex (2,3,5),true,(50663/100000)⟩⟩,
   .regular ⟨.polynomial 70,[274, 273, 14],⟨areaIndex (2,4,5),true,(154283/500000)⟩⟩, .regular ⟨.polynomial 37,[271, 268, 12],⟨areaIndex (3,4,5),true,(37737/100000)⟩⟩,
   .regular ⟨.polynomial 38,[272, 19, 266],⟨areaIndex (3,4,9),true,(296511/1000000)⟩⟩, .regular ⟨.polynomial 39,[7],⟨areaIndex (0,1,3),false,(16519/62500)⟩⟩,
   .regular ⟨.polynomial 40,[2],⟨areaIndex (3,5,9),false,(491103/1000000)⟩⟩, .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,5),false,(62263/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(62263/100000)⟩, ⟨areaIndex (3,5,9),false,(491103/1000000)⟩, ⟨areaIndex (0,1,3),false,(16519/62500)⟩,
   ⟨areaIndex (3,4,9),true,(296511/1000000)⟩, ⟨areaIndex (3,4,5),true,(37737/100000)⟩, ⟨areaIndex (2,4,5),true,(154283/500000)⟩,
   ⟨areaIndex (2,3,5),true,(50663/100000)⟩, ⟨areaIndex (2,3,4),true,(7494/15625)⟩, ⟨areaIndex (1,3,5),true,(18737/31250)⟩,
   ⟨areaIndex (0,4,7),true,(402057/1000000)⟩, ⟨areaIndex (0,3,4),true,(45981/62500)⟩, ⟨areaIndex (1,7,8),true,(138673/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[5],⟨areaIndex (2,3,4),false,(345717/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[268, 277, 10, 30, 301, 5],⟨areaIndex (4,5,7),true,(38681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[188, 20, 295, 21, 313, 44, 52],⟨areaIndex (1,2,8),true,(17361/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[189, 21, 296, 22, 313, 44, 29],⟨areaIndex (1,3,8),true,(31517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[190, 22, 297, 23, 310, 11, 28],⟨areaIndex (2,3,8),true,(273921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[267, 273, 19, 60, 15, 9, 8],⟨areaIndex (3,4,8),true,(76661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[268, 274, 20, 61, 15, 4, 276],⟨areaIndex (4,7,8),true,(168763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[268, 1, 293, 3, 317, 274],⟨areaIndex (0,3,8),false,(37227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[269, 2, 294, 4, 269],⟨areaIndex (1,3,8),false,(19507/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[270, 3, 295, 5, 270],⟨areaIndex (3,4,8),false,(18331/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[270, 22, 31, 6, 301, 292, 46],⟨areaIndex (2,8,9),true,(41783/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[60, 4, 22, 297, 319, 311, 54],⟨areaIndex (0,5,8),true,(69339/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(69339/500000)⟩, ⟨areaIndex (2,8,9),true,(41783/200000)⟩, ⟨areaIndex (3,4,8),false,(18331/40000)⟩,
   ⟨areaIndex (1,3,8),false,(19507/50000)⟩, ⟨areaIndex (0,3,8),false,(37227/125000)⟩, ⟨areaIndex (4,7,8),true,(168763/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(76661/200000)⟩, ⟨areaIndex (2,3,8),true,(273921/1000000)⟩, ⟨areaIndex (1,3,8),true,(31517/100000)⟩,
   ⟨areaIndex (1,2,8),true,(17361/100000)⟩, ⟨areaIndex (4,5,7),true,(38681/200000)⟩, ⟨areaIndex (2,3,4),false,(345717/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[61, 5, 23, 298, 39, 15, 35],⟨areaIndex (3,8,9),true,(179797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[271, 281, 28, 34, 39, 286, 36],⟨areaIndex (3,7,8),true,(469/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 26, 293, 9, 325, 324, 322],⟨areaIndex (0,1,8),true,(104619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[15, 27, 294, 10, 47, 23],⟨areaIndex (1,5,8),true,(18437/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 28, 295, 11, 21, 20],⟨areaIndex (4,5,8),true,(132217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[272, 15, 290, 293, 278, 39],⟨areaIndex (1,4,7),false,(31021/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[273, 16, 291, 294, 25, 24],⟨areaIndex (2,3,7),true,(7777/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[9, 12, 5, 295, 22, 6],⟨areaIndex (3,7,9),true,(112349/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[36, 39, 14],⟨areaIndex (0,3,4),true,(37431/50000)⟩⟩, .regular ⟨.polynomial 46,[37, 9, 33],⟨areaIndex (0,3,5),true,(255839/500000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 308, 302],⟨areaIndex (1,2,4),true,(35961/100000)⟩⟩, .regular ⟨.polynomial 60,[19, 309, 17],⟨areaIndex (1,3,4),true,(31659/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(31659/40000)⟩, ⟨areaIndex (1,2,4),true,(35961/100000)⟩, ⟨areaIndex (0,3,5),true,(255839/500000)⟩,
   ⟨areaIndex (0,3,4),true,(37431/50000)⟩, ⟨areaIndex (3,7,9),true,(112349/1000000)⟩, ⟨areaIndex (2,3,7),true,(7777/40000)⟩,
   ⟨areaIndex (1,4,7),false,(31021/62500)⟩, ⟨areaIndex (4,5,8),true,(132217/1000000)⟩, ⟨areaIndex (1,5,8),true,(18437/125000)⟩,
   ⟨areaIndex (0,1,8),true,(104619/1000000)⟩, ⟨areaIndex (3,7,8),true,(469/4000)⟩, ⟨areaIndex (3,8,9),true,(179797/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 61,[20, 8, 36],⟨areaIndex (1,3,5),true,(615719/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 38, 301],⟨areaIndex (2,3,4),true,(48497/100000)⟩⟩,
   .regular ⟨.polynomial 62,[21, 305, 38],⟨areaIndex (2,3,5),true,(259987/500000)⟩⟩, .regular ⟨.polynomial 63,[307, 306, 10],⟨areaIndex (2,4,5),true,(318217/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[307, 17, 296],⟨areaIndex (2,5,9),true,(78983/200000)⟩⟩, .regular ⟨.polynomial 1,[305, 302, 27],⟨areaIndex (3,4,5),true,(75881/200000)⟩⟩,
   .regular ⟨.polynomial 51,[306, 10, 300],⟨areaIndex (3,4,9),true,(298349/1000000)⟩⟩, .regular ⟨.polynomial 52,[342, 9, 339, 337, 33],⟨areaIndex (0,2,5),true,(55351/200000)⟩⟩,
   .regular ⟨.polynomial 76,[343, 48, 17, 338, 34],⟨areaIndex (0,2,8),true,(186187/1000000)⟩⟩, .regular ⟨.polynomial 53,[344, 8, 341, 64, 35],⟨areaIndex (1,2,5),true,(33447/125000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 61, 325, 10, 293],⟨areaIndex (1,2,3),true,(30427/200000)⟩⟩, .regular ⟨.polynomial 5,[341, 4, 14, 317, 34],⟨areaIndex (0,3,9),true,(21929/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(21929/100000)⟩, ⟨areaIndex (1,2,3),true,(30427/200000)⟩, ⟨areaIndex (1,2,5),true,(33447/125000)⟩,
   ⟨areaIndex (0,2,8),true,(186187/1000000)⟩, ⟨areaIndex (0,2,5),true,(55351/200000)⟩, ⟨areaIndex (3,4,9),true,(298349/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(75881/200000)⟩, ⟨areaIndex (2,5,9),true,(78983/200000)⟩, ⟨areaIndex (2,4,5),true,(318217/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(259987/500000)⟩, ⟨areaIndex (2,3,4),true,(48497/100000)⟩, ⟨areaIndex (1,3,5),true,(615719/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 6,[15, 309, 14, 312, 291],⟨areaIndex (0,3,7),true,(248451/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 6, 13, 319, 36],⟨areaIndex (1,3,9),true,(172101/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 311, 13, 314, 293],⟨areaIndex (1,3,7),true,(27741/100000)⟩⟩, .regular ⟨.polynomial 10,[14, 8, 1, 9, 300],⟨areaIndex (3,5,9),true,(2299/8000)⟩⟩,
   .regular ⟨.polynomial 73,[36, 9, 2, 34, 301],⟨areaIndex (3,8,9),true,(9233/50000)⟩⟩, .regular ⟨.polynomial 11,[15, 314, 14, 317, 296],⟨areaIndex (2,3,7),true,(198111/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[318, 2, 11, 315, 297],⟨areaIndex (3,7,9),true,(28867/250000)⟩⟩, .regular ⟨.polynomial 77,[11, 55, 21, 322, 43],⟨areaIndex (0,5,8),true,(72229/500000)⟩⟩,
   .regular ⟨.polynomial 74,[10, 56, 19, 323, 44],⟨areaIndex (1,5,8),true,(78871/500000)⟩⟩, .regular ⟨.polynomial 66,[17, 57, 324, 15, 45],⟨areaIndex (4,5,8),true,(134893/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 6, 17, 16, 46],⟨areaIndex (4,5,9),true,(193759/500000)⟩⟩, .regular ⟨.polynomial 67,[32, 41, 63, 333, 38],⟨areaIndex (0,4,8),true,(9701/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(9701/62500)⟩, ⟨areaIndex (4,5,9),true,(193759/500000)⟩, ⟨areaIndex (4,5,8),true,(134893/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(78871/500000)⟩, ⟨areaIndex (0,5,8),true,(72229/500000)⟩, ⟨areaIndex (3,7,9),true,(28867/250000)⟩,
   ⟨areaIndex (2,3,7),true,(198111/1000000)⟩, ⟨areaIndex (3,8,9),true,(9233/50000)⟩, ⟨areaIndex (3,5,9),true,(2299/8000)⟩,
   ⟨areaIndex (1,3,7),true,(27741/100000)⟩, ⟨areaIndex (1,3,9),true,(172101/1000000)⟩, ⟨areaIndex (0,3,7),true,(248451/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[0, 34, 341, 42, 40],⟨areaIndex (4,7,8),true,(45201/250000)⟩⟩, .regular ⟨.polynomial 19,[19, 342, 322, 1, 325, 5, 41],⟨areaIndex (4,5,7),true,(106029/500000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 336, 36, 359, 343, 26, 32],⟨areaIndex (0,3,8),true,(226403/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 22, 10, 19, 15, 330, 51],⟨areaIndex (0,8,9),true,(51687/200000)⟩⟩,
   .regular ⟨.polynomial 57,[48, 23, 11, 18, 14, 331, 52],⟨areaIndex (1,8,9),true,(152483/500000)⟩⟩, .regular ⟨.polynomial 25,[26, 323, 24, 329, 335, 3, 54],⟨areaIndex (2,4,7),true,(213409/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[30, 322, 23, 9, 16, 8, 313],⟨areaIndex (3,5,8),true,(166063/1000000)⟩⟩, .regular ⟨.polynomial 79,[22, 7, 335],⟨areaIndex (0,2,4),true,(434403/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[5, 8, 50],⟨areaIndex (0,3,4),true,(191231/250000)⟩⟩, .regular ⟨.polynomial 75,[324, 6, 9],⟨areaIndex (3,4,8),false,(447589/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 14, 3],⟨areaIndex (0,3,5),true,(134231/250000)⟩⟩, .regular ⟨.polynomial 30,[11, 352, 10],⟨areaIndex (0,4,7),true,(21451/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(21451/50000)⟩, ⟨areaIndex (0,3,5),true,(134231/250000)⟩, ⟨areaIndex (3,4,8),false,(447589/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(191231/250000)⟩, ⟨areaIndex (0,2,4),true,(434403/1000000)⟩, ⟨areaIndex (3,5,8),true,(166063/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(213409/1000000)⟩, ⟨areaIndex (1,8,9),true,(152483/500000)⟩, ⟨areaIndex (0,8,9),true,(51687/200000)⟩,
   ⟨areaIndex (0,3,8),true,(226403/1000000)⟩, ⟨areaIndex (4,5,7),true,(106029/500000)⟩, ⟨areaIndex (4,7,8),true,(45201/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 69,[56, 15, 5],⟨areaIndex (1,3,5),true,(25559/40000)⟩⟩, .regular ⟨.polynomial 35,[19, 7, 337],⟨areaIndex (2,3,4),true,(12613/25000)⟩⟩,
   .regular ⟨.polynomial 59,[57, 341, 7],⟨areaIndex (2,3,5),true,(66623/125000)⟩⟩, .regular ⟨.polynomial 70,[343, 342, 17],⟨areaIndex (2,4,5),true,(320893/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[340, 337, 14],⟨areaIndex (3,4,5),true,(199029/500000)⟩⟩, .regular ⟨.polynomial 38,[341, 22, 335],⟨areaIndex (3,4,9),true,(75367/250000)⟩⟩,
   .regular ⟨.polynomial 39,[9],⟨areaIndex (0,1,3),false,(58769/250000)⟩⟩, .regular ⟨.polynomial 71,[20],⟨areaIndex (3,4,9),false,(96191/200000)⟩⟩,
   .support 80 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [39, 330] ⟨areaIndex (0,2,9),true,(129909/1000000)⟩, .regular ⟨.polynomial 42,[4],⟨areaIndex (2,3,5),false,(300971/500000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (3,4,5),false,(58377/125000)⟩⟩, .regular ⟨.polynomial 43,[9],⟨areaIndex (2,4,5),false,(12387/25000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(12387/25000)⟩, ⟨areaIndex (3,4,5),false,(58377/125000)⟩, ⟨areaIndex (2,3,5),false,(300971/500000)⟩,
   ⟨areaIndex (0,2,9),true,(129909/1000000)⟩, ⟨areaIndex (3,4,9),false,(96191/200000)⟩, ⟨areaIndex (0,1,3),false,(58769/250000)⟩,
   ⟨areaIndex (3,4,9),true,(75367/250000)⟩, ⟨areaIndex (3,4,5),true,(199029/500000)⟩, ⟨areaIndex (2,4,5),true,(320893/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(66623/125000)⟩, ⟨areaIndex (2,3,4),true,(12613/25000)⟩, ⟨areaIndex (1,3,5),true,(25559/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[8],⟨areaIndex (2,3,4),false,(679107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[340, 349, 13, 36, 340],⟨areaIndex (0,3,7),false,(76797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[341, 350, 14, 37, 374, 9],⟨areaIndex (4,5,7),true,(216379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[261, 26, 368, 27, 18, 38],⟨areaIndex (0,3,8),true,(56671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[262, 27, 369, 28, 386, 52, 37],⟨areaIndex (1,3,8),true,(162133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[263, 28, 370, 29, 383, 15, 35],⟨areaIndex (2,3,8),true,(285667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, false⟩,[264, 29, 371, 30, 341, 348],⟨areaIndex (4,8,9),false,(196723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[341, 347, 27, 35, 22, 14, 13],⟨areaIndex (3,4,8),true,(400617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[342, 348, 28, 36, 20, 5, 350],⟨areaIndex (4,7,8),true,(184969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[342, 1, 367, 4, 342],⟨areaIndex (1,3,8),false,(93207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[343, 2, 368, 5, 343],⟨areaIndex (1,4,8),false,(70781/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[344, 3, 369, 6, 45, 17],⟨areaIndex (3,8,9),true,(96199/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(96199/500000)⟩, ⟨areaIndex (1,4,8),false,(70781/500000)⟩, ⟨areaIndex (1,3,8),false,(93207/250000)⟩,
   ⟨areaIndex (4,7,8),true,(184969/1000000)⟩, ⟨areaIndex (3,4,8),true,(400617/1000000)⟩, ⟨areaIndex (4,8,9),false,(196723/500000)⟩,
   ⟨areaIndex (2,3,8),true,(285667/1000000)⟩, ⟨areaIndex (1,3,8),true,(162133/500000)⟩, ⟨areaIndex (0,3,8),true,(56671/250000)⟩,
   ⟨areaIndex (4,5,7),true,(216379/1000000)⟩, ⟨areaIndex (0,3,7),false,(76797/250000)⟩, ⟨areaIndex (2,3,4),false,(679107/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[344, 29, 39, 7, 375, 366, 55],⟨areaIndex (2,8,9),true,(13443/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[343, 353, 32, 40, 46, 358, 42],⟨areaIndex (3,7,8),true,(119833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 31, 365, 8, 397, 396, 394],⟨areaIndex (0,1,8),true,(52509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[17, 32, 366, 9, 55, 28],⟨areaIndex (0,5,8),true,(31861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[18, 33, 367, 10, 54, 27],⟨areaIndex (1,5,8),true,(8627/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[19, 34, 368, 11, 19],⟨areaIndex (2,3,8),false,(342879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[20, 35, 369, 12, 26, 25],⟨areaIndex (4,5,8),true,(150027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[20, 16, 364, 367, 397, 35, 59],⟨areaIndex (0,2,7),true,(61401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[21, 17, 365, 368, 35, 33],⟨areaIndex (0,3,7),true,(51849/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[22, 18, 366, 369, 359, 357],⟨areaIndex (0,5,7),false,(471763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[23, 19, 367, 370, 32, 31],⟨areaIndex (2,3,7),true,(41321/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[24, 20, 368, 371, 25, 23],⟨areaIndex (2,5,7),false,(460873/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(460873/1000000)⟩, ⟨areaIndex (2,3,7),true,(41321/200000)⟩, ⟨areaIndex (0,5,7),false,(471763/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(51849/200000)⟩, ⟨areaIndex (0,2,7),true,(61401/200000)⟩, ⟨areaIndex (4,5,8),true,(150027/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(342879/1000000)⟩, ⟨areaIndex (1,5,8),true,(8627/50000)⟩, ⟨areaIndex (0,5,8),true,(31861/200000)⟩,
   ⟨areaIndex (0,1,8),true,(52509/500000)⟩, ⟨areaIndex (3,7,8),true,(119833/1000000)⟩, ⟨areaIndex (2,8,9),true,(13443/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,1,4, false⟩,[38, 15, 10, 372, 357, 13],⟨areaIndex (1,4,7),false,(30241/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,8, false⟩,[39, 16, 11, 373, 15, 383],⟨areaIndex (1,7,8),false,(85323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[40, 17, 12, 374, 32, 14],⟨areaIndex (3,7,9),true,(7543/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[31, 369, 0, 375, 44, 8, 367],⟨areaIndex (5,7,8),true,(121437/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[367, 7, 376],⟨areaIndex (0,4,7),false,(476963/1000000)⟩⟩, .regular ⟨.polynomial 72,[25, 53, 21],⟨areaIndex (0,3,4),true,(782517/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[369, 54, 22],⟨areaIndex (0,3,8),false,(2187/8000)⟩⟩, .regular ⟨.polynomial 46,[27, 15, 48],⟨areaIndex (0,3,5),true,(138013/250000)⟩⟩,
   .regular ⟨.polynomial 81,[56, 397, 23],⟨areaIndex (0,4,7),true,(86637/200000)⟩⟩, .regular ⟨.polynomial 81,[4, 398, 24],⟨areaIndex (0,4,8),false,(99497/500000)⟩⟩,
   .regular ⟨.polynomial 81,[5, 58, 399],⟨areaIndex (4,7,8),false,(228747/1000000)⟩⟩, .regular ⟨.polynomial 60,[30, 393, 27],⟨areaIndex (1,3,4),true,(817883/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(817883/1000000)⟩, ⟨areaIndex (4,7,8),false,(228747/1000000)⟩, ⟨areaIndex (0,4,8),false,(99497/500000)⟩,
   ⟨areaIndex (0,4,7),true,(86637/200000)⟩, ⟨areaIndex (0,3,5),true,(138013/250000)⟩, ⟨areaIndex (0,3,8),false,(2187/8000)⟩,
   ⟨areaIndex (0,3,4),true,(782517/1000000)⟩, ⟨areaIndex (0,4,7),false,(476963/1000000)⟩, ⟨areaIndex (5,7,8),true,(121437/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(7543/62500)⟩, ⟨areaIndex (1,7,8),false,(85323/500000)⟩, ⟨areaIndex (1,4,7),false,(30241/62500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 61,[31, 19, 53],⟨areaIndex (1,3,5),true,(662869/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 55, 385],⟨areaIndex (2,3,4),true,(256507/500000)⟩⟩,
   .regular ⟨.polynomial 62,[32, 389, 55],⟨areaIndex (2,3,5),true,(54473/100000)⟩⟩, .regular ⟨.polynomial 63,[391, 390, 20],⟨areaIndex (2,4,5),true,(336027/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[391, 27, 380],⟨areaIndex (2,5,9),true,(6267/15625)⟩⟩, .regular ⟨.polynomial 51,[389, 14, 383],⟨areaIndex (3,4,9),true,(4792/15625)⟩⟩,
   .regular ⟨.polynomial 82,[425, 12, 423, 420, 47],⟨areaIndex (0,2,4),true,(116433/250000)⟩⟩, .regular ⟨.polynomial 52,[426, 11, 423, 421, 48],⟨areaIndex (0,2,5),true,(163569/500000)⟩⟩,
   .regular ⟨.polynomial 83,[426, 409, 29, 23, 13],⟨areaIndex (0,1,7),true,(39423/250000)⟩⟩, .regular ⟨.polynomial 84,[428, 9, 426, 82, 50],⟨areaIndex (1,2,4),true,(410001/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[429, 9, 426, 83, 51],⟨areaIndex (1,2,5),true,(322429/1000000)⟩⟩, .regular ⟨.polynomial 85,[430, 42, 32, 84, 52],⟨areaIndex (1,2,8),true,(196249/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(196249/1000000)⟩, ⟨areaIndex (1,2,5),true,(322429/1000000)⟩, ⟨areaIndex (1,2,4),true,(410001/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(39423/250000)⟩, ⟨areaIndex (0,2,5),true,(163569/500000)⟩, ⟨areaIndex (0,2,4),true,(116433/250000)⟩,
   ⟨areaIndex (3,4,9),true,(4792/15625)⟩, ⟨areaIndex (2,5,9),true,(6267/15625)⟩, ⟨areaIndex (2,4,5),true,(336027/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(54473/100000)⟩, ⟨areaIndex (2,3,4),true,(256507/500000)⟩, ⟨areaIndex (1,3,5),true,(662869/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 86,[33, 12, 53, 37, 38],⟨areaIndex (0,1,4),true,(141123/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 83, 412, 13, 380],⟨areaIndex (1,2,3),true,(6769/40000)⟩⟩,
   .regular ⟨.polynomial 5,[428, 8, 20, 404, 49],⟨areaIndex (0,3,9),true,(231287/1000000)⟩⟩, .regular ⟨.polynomial 6,[21, 396, 19, 399, 49],⟨areaIndex (3,4,5),true,(80807/200000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 10, 1, 0, 391],⟨areaIndex (3,5,9),true,(507/1600)⟩⟩, .regular ⟨.polynomial 87,[3, 0, 16, 407, 55],⟨areaIndex (1,3,9),true,(23937/125000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 399, 17, 402, 55],⟨areaIndex (1,3,7),true,(294871/1000000)⟩⟩, .regular ⟨.polynomial 10,[18, 13, 1, 3, 388],⟨areaIndex (3,5,9),true,(323927/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[51, 14, 2, 48, 389],⟨areaIndex (3,8,9),true,(203319/1000000)⟩⟩, .regular ⟨.polynomial 11,[19, 402, 18, 405, 58],⟨areaIndex (2,3,7),true,(42127/200000)⟩⟩,
   .regular ⟨.polynomial 74,[11, 75, 21, 409, 60],⟨areaIndex (1,5,8),true,(47841/250000)⟩⟩, .regular ⟨.polynomial 66,[19, 76, 410, 7, 61],⟨areaIndex (4,5,8),true,(77563/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(77563/500000)⟩, ⟨areaIndex (1,5,8),true,(47841/250000)⟩, ⟨areaIndex (2,3,7),true,(42127/200000)⟩,
   ⟨areaIndex (3,8,9),true,(203319/1000000)⟩, ⟨areaIndex (3,5,9),true,(323927/1000000)⟩, ⟨areaIndex (1,3,7),true,(294871/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(23937/125000)⟩, ⟨areaIndex (3,5,9),true,(507/1600)⟩, ⟨areaIndex (3,4,5),true,(80807/200000)⟩,
   ⟨areaIndex (0,3,9),true,(231287/1000000)⟩, ⟨areaIndex (1,2,3),true,(6769/40000)⟩, ⟨areaIndex (0,1,4),true,(141123/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 14,[20, 4, 19, 8, 62],⟨areaIndex (4,5,9),true,(225023/500000)⟩⟩, .regular ⟨.polynomial 88,[16, 47, 426, 6, 35],⟨areaIndex (0,3,7),true,(271437/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[42, 48, 427, 4, 60],⟨areaIndex (2,7,8),true,(18353/100000)⟩⟩, .regular ⟨.polynomial 90,[30, 49, 428, 411, 61],⟨areaIndex (4,7,8),true,(197139/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[49, 1, 429, 16, 38],⟨areaIndex (0,2,8),true,(2199/10000)⟩⟩, .regular ⟨.polynomial 92,[50, 51, 430, 60, 34],⟨areaIndex (1,7,8),true,(78173/500000)⟩⟩,
   .regular ⟨.polynomial 92,[35, 40, 51, 52, 431],⟨areaIndex (1,3,8),false,(366299/1000000)⟩⟩, .regular ⟨.polynomial 93,[52, 3, 432, 425, 41],⟨areaIndex (0,4,8),true,(86003/500000)⟩⟩,
   .regular ⟨.polynomial 94,[53, 40, 433, 9, 42],⟨areaIndex (0,5,8),true,(7161/40000)⟩⟩, .regular ⟨.polynomial 15,[1, 55, 434, 61, 38],⟨areaIndex (4,7,8),true,(52921/250000)⟩⟩,
   .regular ⟨.polynomial 95,[62, 410, 13, 10, 63],⟨areaIndex (3,5,8),true,(87429/500000)⟩⟩, .regular ⟨.polynomial 96,[16, 6, 57, 454, 5, 449, 4],⟨areaIndex (0,2,7),true,(324759/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(324759/1000000)⟩, ⟨areaIndex (3,5,8),true,(87429/500000)⟩, ⟨areaIndex (4,7,8),true,(52921/250000)⟩,
   ⟨areaIndex (0,5,8),true,(7161/40000)⟩, ⟨areaIndex (0,4,8),true,(86003/500000)⟩, ⟨areaIndex (1,3,8),false,(366299/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(78173/500000)⟩, ⟨areaIndex (0,2,8),true,(2199/10000)⟩, ⟨areaIndex (4,7,8),true,(197139/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(18353/100000)⟩, ⟨areaIndex (0,3,7),true,(271437/1000000)⟩, ⟨areaIndex (4,5,9),true,(225023/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 97,[1, 29, 423, 42, 74, 38, 54],⟨areaIndex (0,4,5),true,(100409/1000000)⟩⟩, .regular ⟨.polynomial 98,[17, 30, 32, 43, 427, 0, 408],⟨areaIndex (2,3,5),true,(272767/500000)⟩⟩,
   .regular ⟨.polynomial 99,[7, 45, 38, 439, 66, 29, 12],⟨areaIndex (1,4,8),false,(13069/100000)⟩⟩, .regular ⟨.polynomial 99,[39, 440, 67, 30, 433, 13, 46],⟨areaIndex (1,3,8),true,(6897/20000)⟩⟩,
   .regular ⟨.polynomial 99,[40, 441, 68, 31, 434, 14, 9],⟨areaIndex (0,4,7),true,(224517/500000)⟩⟩, .regular ⟨.polynomial 100,[3, 442, 6, 5, 428, 15, 59],⟨areaIndex (0,5,7),true,(193603/500000)⟩⟩,
   .regular ⟨.polynomial 101,[22, 6, 37, 16, 432, 0, 80],⟨areaIndex (0,7,9),true,(103863/250000)⟩⟩, .regular ⟨.polynomial 54,[430, 0, 419, 7, 38, 444, 57],⟨areaIndex (2,8,9),true,(224987/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 445, 425, 12, 428, 11, 49],⟨areaIndex (4,5,7),true,(256867/1000000)⟩⟩, .regular ⟨.polynomial 102,[429, 464, 4, 31, 19, 35, 420],⟨areaIndex (1,2,7),true,(236281/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[12, 465, 447, 36, 14, 0, 53],⟨areaIndex (1,2,8),true,(206427/1000000)⟩⟩, .regular ⟨.polynomial 104,[23, 29, 423, 47, 22, 7, 76],⟨areaIndex (1,3,5),true,(331643/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(331643/500000)⟩, ⟨areaIndex (1,2,8),true,(206427/1000000)⟩, ⟨areaIndex (1,2,7),true,(236281/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(256867/1000000)⟩, ⟨areaIndex (2,8,9),true,(224987/1000000)⟩, ⟨areaIndex (0,7,9),true,(103863/250000)⟩,
   ⟨areaIndex (0,5,7),true,(193603/500000)⟩, ⟨areaIndex (0,4,7),true,(224517/500000)⟩, ⟨areaIndex (1,3,8),true,(6897/20000)⟩,
   ⟨areaIndex (1,4,8),false,(13069/100000)⟩, ⟨areaIndex (2,3,5),true,(272767/500000)⟩, ⟨areaIndex (0,4,5),true,(100409/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 55,[22, 442, 70, 35, 449, 48, 53],⟨areaIndex (1,4,7),true,(216219/500000)⟩⟩, .regular ⟨.polynomial 68,[29, 2, 44, 9, 439, 26, 87],⟨areaIndex (1,8,9),true,(370433/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[56, 45, 44, 42, 35, 46, 421],⟨areaIndex (2,3,5),true,(70759/125000)⟩⟩, .regular ⟨.polynomial 105,[422, 89, 57, 46, 45, 43, 47],⟨areaIndex (0,3,9),false,(324049/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[26, 439, 74, 44, 453, 1, 64],⟨areaIndex (0,3,8),true,(254061/1000000)⟩⟩, .regular ⟨.polynomial 107,[53, 440, 81, 42, 14, 91, 22],⟨areaIndex (2,4,5),true,(172763/500000)⟩⟩,
   .regular ⟨.polynomial 108,[54, 49, 48, 43, 36, 0, 92],⟨areaIndex (1,4,9),true,(819173/1000000)⟩⟩, .regular ⟨.polynomial 109,[55, 11, 49, 8, 37, 443, 422],⟨areaIndex (2,3,8),true,(152999/500000)⟩⟩,
   .regular ⟨.polynomial 110,[47, 21, 457, 8, 77, 437, 66],⟨areaIndex (0,3,5),true,(5803/10000)⟩⟩, .regular ⟨.polynomial 111,[476, 22, 46, 4, 473, 1, 26],⟨areaIndex (0,2,5),true,(172859/500000)⟩⟩,
   .regular ⟨.polynomial 112,[96, 65, 472, 13, 0, 442, 1],⟨areaIndex (2,4,7),false,(317683/1000000)⟩⟩, .regular ⟨.polynomial 113,[473, 437, 449, 18, 98, 443, 0],⟨areaIndex (0,3,9),true,(31243/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(31243/125000)⟩, ⟨areaIndex (2,4,7),false,(317683/1000000)⟩, ⟨areaIndex (0,2,5),true,(172859/500000)⟩,
   ⟨areaIndex (0,3,5),true,(5803/10000)⟩, ⟨areaIndex (2,3,8),true,(152999/500000)⟩, ⟨areaIndex (1,4,9),true,(819173/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(172763/500000)⟩, ⟨areaIndex (0,3,8),true,(254061/1000000)⟩, ⟨areaIndex (0,3,9),false,(324049/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(70759/125000)⟩, ⟨areaIndex (1,8,9),true,(370433/1000000)⟩, ⟨areaIndex (1,4,7),true,(216219/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 114,[46, 438, 450, 11, 459, 444, 1],⟨areaIndex (1,3,9),true,(101679/500000)⟩⟩, .regular ⟨.polynomial 115,[21, 439, 11, 445, 0, 27, 72],⟨areaIndex (3,8,9),true,(226449/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[39, 440, 438, 13, 12, 17, 63],⟨areaIndex (1,5,9),true,(133917/200000)⟩⟩, .regular ⟨.polynomial 117,[28, 441, 439, 447, 1, 18, 64],⟨areaIndex (3,5,9),true,(363187/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[50, 40, 53, 92, 102, 25, 432],⟨areaIndex (2,4,8),true,(95717/1000000)⟩⟩, .regular ⟨.polynomial 58,[1, 0, 60, 93, 455, 41, 103],⟨areaIndex (4,8,9),true,(348659/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[57, 0, 467, 11, 87, 444, 76],⟨areaIndex (0,4,9),true,(103233/125000)⟩⟩, .regular ⟨.polynomial 120,[61, 25, 0, 448, 7, 22, 442],⟨areaIndex (5,7,9),true,(156631/500000)⟩⟩,
   .regular ⟨.polynomial 121,[59, 444, 469, 5, 89, 0, 78],⟨areaIndex (0,5,9),true,(643641/1000000)⟩⟩, .regular ⟨.polynomial 28,[444, 28, 453],⟨areaIndex (0,3,7),false,(143587/500000)⟩⟩,
   .regular ⟨.polynomial 122,[0, 84, 451],⟨areaIndex (0,3,5),false,(665937/1000000)⟩⟩, .regular ⟨.polynomial 123,[19, 2, 7],⟨areaIndex (0,3,5),true,(682779/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(682779/1000000)⟩, ⟨areaIndex (0,3,5),false,(665937/1000000)⟩, ⟨areaIndex (0,3,7),false,(143587/500000)⟩,
   ⟨areaIndex (0,5,9),true,(643641/1000000)⟩, ⟨areaIndex (5,7,9),true,(156631/500000)⟩, ⟨areaIndex (0,4,9),true,(103233/125000)⟩,
   ⟨areaIndex (4,8,9),true,(348659/1000000)⟩, ⟨areaIndex (2,4,8),true,(95717/1000000)⟩, ⟨areaIndex (3,5,9),true,(363187/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(133917/200000)⟩, ⟨areaIndex (3,8,9),true,(226449/1000000)⟩, ⟨areaIndex (1,3,9),true,(101679/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,3,5)) (low := (682779/1000000))
    (high := (665937/1000000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmpStage2
