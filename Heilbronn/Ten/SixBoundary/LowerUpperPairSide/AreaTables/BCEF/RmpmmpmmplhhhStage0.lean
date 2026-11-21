module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15977/125000),(697543/2000000)), ((108317/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((69043/100000),(907/1000)), ((108317/1000000),(268273/1000000)), ((52401/62500),(493201/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270489/500000),(90807/125000)), ((83949/250000),(524461/1000000)), ((547051/1000000),(26121/31250)), ((625031/1000000),(424973/500000)), ((449419/500000),(1)), ((680741/2000000),(556941/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(138005485583/250000000000)⟩, ⟨areaIndex (2,3,5),false,(466444788957/500000000000)⟩, ⟨areaIndex (2,3,4),false,(419539891/500000000)⟩,
   ⟨areaIndex (1,3,9),false,(1010507784897/2000000000000)⟩, ⟨areaIndex (1,3,4),false,(891683/1000000)⟩, ⟨areaIndex (1,2,8),false,(61838246203/100000000000)⟩,
   ⟨areaIndex (1,2,4),false,(145511/200000)⟩, ⟨areaIndex (1,2,3),false,(131978477/200000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(429293/500000)⟩, ⟨areaIndex (0,3,4),false,(405621669681/500000000000)⟩, ⟨areaIndex (0,2,8),false,(11100719733/15625000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(79681308897/250000000000)⟩, ⟨areaIndex (1,4,9),true,(126113/200000)⟩,
   ⟨areaIndex (1,4,5),true,(108317/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(399357675911/500000000000)⟩, ⟨areaIndex (1,3,4),true,(731727/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,2,7),true,(3405559083/25000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(535721026739/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(979289/2000000)⟩, ⟨areaIndex (0,3,4),true,(1002941731239/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(75395790811/200000000000)⟩,
   ⟨areaIndex (0,2,7),true,(177831851391/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(659984966527/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(476668771541/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(253492883501/500000000000)⟩, ⟨areaIndex (0,1,8),true,(123778707771/1000000000000)⟩, ⟨areaIndex (0,1,4),true,(108317/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(94378330319/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (138005485583/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (466444788957/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (419539891/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1010507784897/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (891683/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (61838246203/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (145511/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (131978477/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (429293/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (405621669681/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (11100719733/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (79681308897/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (126113/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (108317/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (399357675911/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (731727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (27615620147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (3405559083/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (535721026739/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (979289/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1002941731239/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (75395790811/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (177831851391/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (659984966527/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (476668771541/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (253492883501/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (123778707771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (108317/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (94378330319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 2 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 5 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 4 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 7 0 1 2 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 44, 20],⟨areaIndex (0,4,8),false,(156311/250000)⟩⟩, .regular ⟨.polynomial 1,[41, 37, 29],⟨areaIndex (1,2,3),true,(161111/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 37, 22],⟨areaIndex (1,4,8),false,(705683/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 21, 47, 40, 12],⟨areaIndex (1,3,8),true,(1337/12500)⟩⟩,
   .regular ⟨.polynomial 4,[55, 24, 48, 33, 14],⟨areaIndex (2,3,8),true,(137679/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 27, 48, 34, 15],⟨areaIndex (2,4,5),true,(33551/250000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 25, 38, 28, 10],⟨areaIndex (4,5,9),true,(99657/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 3, 30, 61, 54, 43, 14],⟨areaIndex (0,7,8),true,(54277/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 4, 22, 6, 33, 45, 12],⟨areaIndex (2,5,8),true,(9363/31250)⟩⟩, .regular ⟨.polynomial 9,[35, 5, 32, 47, 34, 45, 16],⟨areaIndex (4,7,8),true,(157517/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 6, 33, 47, 1, 46, 17],⟨areaIndex (5,7,8),true,(21233/125000)⟩⟩, .regular ⟨.polynomial 11,[25, 45, 24, 48, 4, 7, 15],⟨areaIndex (5,8,9),true,(31089/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(31089/250000)⟩, ⟨areaIndex (5,7,8),true,(21233/125000)⟩, ⟨areaIndex (4,7,8),true,(157517/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(9363/31250)⟩, ⟨areaIndex (0,7,8),true,(54277/500000)⟩, ⟨areaIndex (4,5,9),true,(99657/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(33551/250000)⟩, ⟨areaIndex (2,3,8),true,(137679/1000000)⟩, ⟨areaIndex (1,3,8),true,(1337/12500)⟩,
   ⟨areaIndex (1,4,8),false,(705683/1000000)⟩, ⟨areaIndex (1,2,3),true,(161111/500000)⟩, ⟨areaIndex (0,4,8),false,(156311/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 35, 32, 60, 56, 38, 11],⟨areaIndex (2,3,7),true,(114873/1000000)⟩⟩, .regular ⟨.polynomial 13,[35, 53, 46, 0, 50, 39, 17],⟨areaIndex (2,5,7),true,(22293/200000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 37, 34, 54, 10, 40, 11],⟨areaIndex (2,3,7),true,(803/6250)⟩⟩, .regular ⟨.polynomial 15,[65, 33, 40, 60, 62, 37, 16],⟨areaIndex (0,4,8),true,(115769/500000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 37, 66, 52, 69, 1, 22],⟨areaIndex (0,3,7),true,(115721/1000000)⟩⟩, .regular ⟨.polynomial 17,[65, 9, 40],⟨areaIndex (0,2,8),true,(75877/200000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 59, 34],⟨areaIndex (0,3,9),true,(301721/1000000)⟩⟩, .regular ⟨.polynomial 19,[59, 55, 4],⟨areaIndex (1,2,3),true,(178851/500000)⟩⟩,
   .regular ⟨.polynomial 20,[46, 43, 10],⟨areaIndex (2,4,8),true,(343517/1000000)⟩⟩, .regular ⟨.polynomial 21,[41, 38, 11],⟨areaIndex (3,4,7),true,(343517/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 37, 10],⟨areaIndex (3,5,9),true,(77589/250000)⟩⟩, .regular ⟨.polynomial 23,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(77589/250000)⟩, ⟨areaIndex (3,4,7),true,(343517/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(343517/1000000)⟩, ⟨areaIndex (1,2,3),true,(178851/500000)⟩, ⟨areaIndex (0,3,9),true,(301721/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(75877/200000)⟩, ⟨areaIndex (0,3,7),true,(115721/1000000)⟩, ⟨areaIndex (0,4,8),true,(115769/500000)⟩,
   ⟨areaIndex (2,3,7),true,(803/6250)⟩, ⟨areaIndex (2,5,7),true,(22293/200000)⟩, ⟨areaIndex (2,3,7),true,(114873/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[35, 47, 16, 72, 5, 51, 39],⟨areaIndex (3,7,9),true,(60161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[35, 45, 9, 69, 78, 29],⟨areaIndex (1,4,8),false,(674823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[35, 44, 68, 70, 76, 28, 20],⟨areaIndex (2,4,8),false,(295569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[36, 45, 69, 71, 76, 3],⟨areaIndex (2,5,8),false,(42173/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[36, 3, 69, 11, 83, 8, 67],⟨areaIndex (1,2,7),true,(145651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[36, 14, 65, 0, 81, 11, 73],⟨areaIndex (0,7,8),true,(139353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[32, 8, 56, 15, 85, 84, 83],⟨areaIndex (0,1,7),true,(52979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[33, 51, 10, 26, 86, 85, 84],⟨areaIndex (0,1,8),true,(26943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[34, 52, 11, 27, 81, 77, 75],⟨areaIndex (0,5,8),true,(70413/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[6, 23, 56, 59, 62, 28],⟨areaIndex (2,3,7),true,(65421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 23, 57, 20, 61, 11, 49],⟨areaIndex (3,7,9),true,(122957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[35, 25, 52, 55, 64, 1],⟨areaIndex (2,3,8),true,(69481/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(69481/500000)⟩, ⟨areaIndex (3,7,9),true,(122957/1000000)⟩, ⟨areaIndex (2,3,7),true,(65421/500000)⟩,
   ⟨areaIndex (0,5,8),true,(70413/250000)⟩, ⟨areaIndex (0,1,8),true,(26943/200000)⟩, ⟨areaIndex (0,1,7),true,(52979/500000)⟩,
   ⟨areaIndex (0,7,8),true,(139353/1000000)⟩, ⟨areaIndex (1,2,7),true,(145651/1000000)⟩, ⟨areaIndex (2,5,8),false,(42173/62500)⟩,
   ⟨areaIndex (2,4,8),false,(295569/500000)⟩, ⟨areaIndex (1,4,8),false,(674823/1000000)⟩, ⟨areaIndex (3,7,9),true,(60161/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[84, 6, 59],⟨areaIndex (0,2,8),true,(51273/125000)⟩⟩, .regular ⟨.polynomial 25,[73, 67, 2],⟨areaIndex (1,3,9),true,(308957/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 61, 2, 64, 11],⟨areaIndex (2,3,7),true,(32761/250000)⟩⟩, .regular ⟨.polynomial 27,[68, 56, 0, 59, 39],⟨areaIndex (2,3,8),true,(34749/250000)⟩⟩,
   .regular ⟨.polynomial 9,[66, 36, 63, 78, 19, 76, 47],⟨areaIndex (4,7,8),true,(16661/100000)⟩⟩, .regular ⟨.polynomial 14,[79, 64, 61, 12, 37, 67, 15],⟨areaIndex (2,3,7),true,(27131/200000)⟩⟩,
   .regular ⟨.polynomial 16,[97, 20, 92, 78, 95, 0, 48],⟨areaIndex (0,3,7),true,(31259/250000)⟩⟩, .regular ⟨.polynomial 18,[0, 84, 8],⟨areaIndex (0,3,9),true,(340993/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 80, 2],⟨areaIndex (1,2,3),true,(187153/500000)⟩⟩, .regular ⟨.polynomial 20,[71, 68, 4],⟨areaIndex (2,4,8),true,(35261/100000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 63, 5],⟨areaIndex (3,4,7),true,(35261/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[58, 70, 17, 95, 3, 74, 62],⟨areaIndex (3,7,9),true,(125463/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(125463/1000000)⟩, ⟨areaIndex (3,4,7),true,(35261/100000)⟩, ⟨areaIndex (2,4,8),true,(35261/100000)⟩,
   ⟨areaIndex (1,2,3),true,(187153/500000)⟩, ⟨areaIndex (0,3,9),true,(340993/1000000)⟩, ⟨areaIndex (0,3,7),true,(31259/250000)⟩,
   ⟨areaIndex (2,3,7),true,(27131/200000)⟩, ⟨areaIndex (4,7,8),true,(16661/100000)⟩, ⟨areaIndex (2,3,8),true,(34749/250000)⟩,
   ⟨areaIndex (2,3,7),true,(32761/250000)⟩, ⟨areaIndex (1,3,9),true,(308957/1000000)⟩, ⟨areaIndex (0,2,8),true,(51273/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[57, 66, 15, 92, 17, 84, 79],⟨areaIndex (1,7,8),true,(118853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[57, 1, 90, 6, 104, 4, 88],⟨areaIndex (1,2,7),true,(149117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[57, 8, 86, 0, 18, 13, 94],⟨areaIndex (0,7,8),true,(36569/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[56, 74, 2, 1, 13, 78, 66],⟨areaIndex (3,7,9),true,(62739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[54, 72, 6, 12, 107, 106, 105],⟨areaIndex (0,1,8),true,(135777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[53, 12, 70, 73, 82, 11],⟨areaIndex (2,3,8),true,(139773/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 95, 66],⟨areaIndex (0,8,9),true,(83069/250000)⟩⟩, .regular ⟨.polynomial 29,[109, 8, 101, 91, 59],⟨areaIndex (0,3,7),true,(3967/31250)⟩⟩,
   .regular ⟨.polynomial 9,[82, 52, 79, 94, 10, 92, 63],⟨areaIndex (4,7,8),true,(167891/1000000)⟩⟩, .regular ⟨.polynomial 14,[95, 80, 77, 7, 53, 83, 31],⟨areaIndex (2,3,7),true,(136133/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 99, 6],⟨areaIndex (0,3,9),true,(172711/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 95, 1],⟨areaIndex (1,2,3),true,(1513/4000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(1513/4000)⟩, ⟨areaIndex (0,3,9),true,(172711/500000)⟩, ⟨areaIndex (2,3,7),true,(136133/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(167891/1000000)⟩, ⟨areaIndex (0,3,7),true,(3967/31250)⟩, ⟨areaIndex (0,8,9),true,(83069/250000)⟩,
   ⟨areaIndex (2,3,8),true,(139773/1000000)⟩, ⟨areaIndex (0,1,8),true,(135777/1000000)⟩, ⟨areaIndex (3,7,9),true,(62739/500000)⟩,
   ⟨areaIndex (0,7,8),true,(36569/250000)⟩, ⟨areaIndex (1,2,7),true,(149117/1000000)⟩, ⟨areaIndex (1,7,8),true,(118853/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[86, 83, 3],⟨areaIndex (2,4,8),true,(353891/1000000)⟩⟩, .regular ⟨.polynomial 21,[81, 78, 4],⟨areaIndex (3,4,7),true,(353891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[73, 85, 11, 110, 3, 89, 77],⟨areaIndex (3,7,9),true,(63021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[71, 0, 104, 7, 118, 3, 102],⟨areaIndex (1,2,7),true,(37479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[67, 1, 94, 100, 11, 108, 9],⟨areaIndex (0,7,8),true,(147713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[67, 3, 91, 7, 120, 119, 118],⟨areaIndex (0,1,7),true,(53049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[68, 86, 5, 12, 121, 120, 119],⟨areaIndex (0,1,8),true,(135937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[69, 87, 6, 13, 116, 112, 110],⟨areaIndex (0,5,8),true,(71639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[68, 11, 85, 88, 97, 10],⟨areaIndex (2,3,8),true,(139853/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 110, 81],⟨areaIndex (0,8,9),true,(333713/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[124, 8, 116, 106, 74],⟨areaIndex (0,3,7),true,(25443/200000)⟩⟩, .regular ⟨.polynomial 9,[97, 67, 94, 109, 10, 107, 78],⟨areaIndex (4,7,8),true,(21009/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(21009/125000)⟩, ⟨areaIndex (0,3,7),true,(25443/200000)⟩, ⟨areaIndex (0,8,9),true,(333713/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(139853/1000000)⟩, ⟨areaIndex (0,5,8),true,(71639/250000)⟩, ⟨areaIndex (0,1,8),true,(135937/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(53049/500000)⟩, ⟨areaIndex (0,7,8),true,(147713/1000000)⟩, ⟨areaIndex (1,2,7),true,(37479/250000)⟩,
   ⟨areaIndex (3,7,9),true,(63021/500000)⟩, ⟨areaIndex (3,4,7),true,(353891/1000000)⟩, ⟨areaIndex (2,4,8),true,(353891/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[110, 95, 92, 8, 68, 98, 46],⟨areaIndex (2,3,7),true,(136243/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 114, 10],⟨areaIndex (0,3,9),true,(346257/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[100, 97, 2],⟨areaIndex (2,4,8),true,(44259/125000)⟩⟩, .regular ⟨.polynomial 21,[95, 92, 3],⟨areaIndex (3,4,7),true,(44259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[87, 99, 11, 124, 2, 103, 91],⟨areaIndex (3,7,9),true,(15769/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[86, 95, 9, 121, 11, 113, 108],⟨areaIndex (1,7,8),true,(29717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[81, 1, 108, 114, 11, 122, 8],⟨areaIndex (0,7,8),true,(148027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[81, 99, 4, 10, 134, 133, 132],⟨areaIndex (0,1,8),true,(3399/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[80, 8, 97, 100, 109, 7],⟨areaIndex (2,3,8),true,(4371/31250)⟩⟩, .regular ⟨.polynomial 28,[2, 122, 93],⟨areaIndex (0,8,9),true,(334027/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[136, 6, 128, 118, 86],⟨areaIndex (0,3,7),true,(63627/500000)⟩⟩, .regular ⟨.polynomial 9,[109, 79, 106, 121, 8, 119, 90],⟨areaIndex (4,7,8),true,(168097/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(168097/1000000)⟩, ⟨areaIndex (0,3,7),true,(63627/500000)⟩, ⟨areaIndex (0,8,9),true,(334027/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(4371/31250)⟩, ⟨areaIndex (0,1,8),true,(3399/25000)⟩, ⟨areaIndex (0,7,8),true,(148027/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(29717/250000)⟩, ⟨areaIndex (3,7,9),true,(15769/125000)⟩, ⟨areaIndex (3,4,7),true,(44259/125000)⟩,
   ⟨areaIndex (2,4,8),true,(44259/125000)⟩, ⟨areaIndex (0,3,9),true,(346257/1000000)⟩, ⟨areaIndex (2,3,7),true,(136243/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[1, 125, 7],⟨areaIndex (0,3,9),true,(173203/500000)⟩⟩, .regular ⟨.polynomial 20,[111, 108, 1],⟨areaIndex (2,4,8),true,(354097/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[106, 103, 2],⟨areaIndex (3,4,7),true,(354097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[98, 110, 8, 135, 2, 114, 102],⟨areaIndex (3,7,9),true,(126171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[91, 0, 118, 124, 8, 132, 6],⟨areaIndex (0,7,8),true,(37023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[91, 109, 3, 8, 144, 143, 142],⟨areaIndex (0,1,8),true,(135963/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 131, 102],⟨areaIndex (0,8,9),true,(83523/250000)⟩⟩, .regular ⟨.polynomial 29,[145, 4, 137, 127, 95],⟨areaIndex (0,3,7),true,(127259/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[118, 88, 115, 130, 6, 128, 99],⟨areaIndex (4,7,8),true,(168101/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 134, 5],⟨areaIndex (0,3,9),true,(34643/100000)⟩⟩,
   .regular ⟨.polynomial 20,[120, 117, 1],⟨areaIndex (2,4,8),true,(354101/1000000)⟩⟩, .regular ⟨.polynomial 21,[115, 112, 2],⟨areaIndex (3,4,7),true,(354101/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(354101/1000000)⟩, ⟨areaIndex (2,4,8),true,(354101/1000000)⟩, ⟨areaIndex (0,3,9),true,(34643/100000)⟩,
   ⟨areaIndex (4,7,8),true,(168101/1000000)⟩, ⟨areaIndex (0,3,7),true,(127259/1000000)⟩, ⟨areaIndex (0,8,9),true,(83523/250000)⟩,
   ⟨areaIndex (0,1,8),true,(135963/1000000)⟩, ⟨areaIndex (0,7,8),true,(37023/250000)⟩, ⟨areaIndex (3,7,9),true,(126171/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(354097/1000000)⟩, ⟨areaIndex (2,4,8),true,(354097/1000000)⟩, ⟨areaIndex (0,3,9),true,(173203/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[107, 119, 7, 144, 2, 123, 111],⟨areaIndex (3,7,9),true,(63087/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[100, 0, 127, 133, 7, 141, 6],⟨areaIndex (0,7,8),true,(29621/200000)⟩⟩,
   .regular ⟨.polynomial 29,[152, 2, 144, 134, 102],⟨areaIndex (0,3,7),true,(6363/50000)⟩⟩, .regular ⟨.polynomial 9,[125, 95, 122, 137, 4, 135, 106],⟨areaIndex (4,7,8),true,(84051/500000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 141, 3],⟨areaIndex (0,3,9),true,(173217/500000)⟩⟩, .regular ⟨.polynomial 20,[127, 124, 1],⟨areaIndex (2,4,8),true,(177051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[113, 125, 4, 150, 1, 129, 117],⟨areaIndex (3,7,9),true,(5047/40000)⟩⟩, .regular ⟨.polynomial 25,[139, 133, 0],⟨areaIndex (1,3,9),true,(12487/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(12487/40000)⟩, ⟨areaIndex (3,7,9),true,(5047/40000)⟩, ⟨areaIndex (2,4,8),true,(177051/500000)⟩,
   ⟨areaIndex (0,3,9),true,(173217/500000)⟩, ⟨areaIndex (4,7,8),true,(84051/500000)⟩, ⟨areaIndex (0,3,7),true,(6363/50000)⟩,
   ⟨areaIndex (0,7,8),true,(29621/200000)⟩, ⟨areaIndex (3,7,9),true,(63087/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(145511/200000)⟩, ⟨areaIndex (1,3,9),true,(12487/40000)⟩, ⟨areaIndex (1,7,8),true,(29717/250000)⟩,
   ⟨areaIndex (2,4,8),true,(177051/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhStage0
