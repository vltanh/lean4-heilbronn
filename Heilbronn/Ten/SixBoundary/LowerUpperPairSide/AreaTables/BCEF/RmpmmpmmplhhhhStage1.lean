module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15977/125000),(697543/2000000)), ((108317/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((172619/250000),(907/1000)), ((108317/1000000),(268273/1000000)), ((52401/62500),(246597/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270489/500000),(362239/500000)), ((83949/250000),(522449/1000000)), ((69159/100000),(26121/31250)), ((627001/1000000),(83487/100000)), ((449419/500000),(1)), ((680741/2000000),(278447/500000))]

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
  [⟨areaIndex (2,4,8),false,(31707658931/50000000000)⟩, ⟨areaIndex (2,3,8),false,(3348616467/12500000000)⟩, ⟨areaIndex (2,3,4),false,(419539891/500000000)⟩,
   ⟨areaIndex (1,3,9),false,(1010507784897/2000000000000)⟩, ⟨areaIndex (1,3,4),false,(891683/1000000)⟩, ⟨areaIndex (1,2,4),false,(145511/200000)⟩,
   ⟨areaIndex (1,2,3),false,(131978477/200000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(214643/250000)⟩,
   ⟨areaIndex (0,3,4),false,(40561917839/50000000000)⟩, ⟨areaIndex (0,2,8),false,(2180763927/3125000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(47721818307/125000000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(79681308897/250000000000)⟩, ⟨areaIndex (1,4,9),true,(126113/200000)⟩, ⟨areaIndex (1,4,5),true,(108317/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(39936384619/50000000000)⟩, ⟨areaIndex (1,3,4),true,(731727/1000000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩,
   ⟨areaIndex (1,2,7),true,(3405559083/25000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(67726647951/200000000000)⟩,
   ⟨areaIndex (0,4,8),true,(639952030849/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(84963700779/200000000000)⟩, ⟨areaIndex (0,2,7),true,(177831851391/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(659984966527/2000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(476668771541/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(28493297817/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(108317/1000000)⟩, ⟨areaIndex (0,1,3),true,(9438082161/50000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (31707658931/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (3348616467/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (214643/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (40561917839/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2180763927/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (47721818307/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (39936384619/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5, 10]), ((1),[0, 10])] (67726647951/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (639952030849/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (84963700779/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (28493297817/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (108317/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (9438082161/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 2 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 4 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 4 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 0 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 1 3 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 1 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 7 0 1 2 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,8,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,3,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[44, 42, 19],⟨areaIndex (0,3,4),true,(63247/125000)⟩⟩, .regular ⟨.polynomial 0,[10, 45, 20],⟨areaIndex (0,4,8),false,(625239/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 36, 21],⟨areaIndex (1,4,8),false,(705683/1000000)⟩⟩, .regular ⟨.polynomial 2,[31, 24, 30, 28, 3],⟨areaIndex (2,3,7),true,(23083/200000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 21, 48, 40, 12],⟨areaIndex (1,3,8),true,(26741/250000)⟩⟩, .regular ⟨.polynomial 4,[33, 21, 1, 24, 6],⟨areaIndex (3,4,7),true,(56199/200000)⟩⟩,
   .regular ⟨.polynomial 5,[38, 24, 37, 26, 10],⟨areaIndex (4,5,9),true,(99657/1000000)⟩⟩, .regular ⟨.polynomial 6,[53, 2, 28, 59, 52, 42, 13],⟨areaIndex (0,7,8),true,(57649/500000)⟩⟩,
   .regular ⟨.polynomial 7,[33, 3, 29, 45, 32, 43, 14],⟨areaIndex (4,7,8),true,(78759/500000)⟩⟩, .regular ⟨.polynomial 8,[32, 4, 30, 45, 31, 44, 15],⟨areaIndex (5,7,8),true,(36289/200000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 43, 22, 46, 3, 5, 14],⟨areaIndex (5,8,9),true,(62179/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 32, 30, 57, 55, 36, 9],⟨areaIndex (2,3,7),true,(14443/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14443/125000)⟩, ⟨areaIndex (5,8,9),true,(62179/500000)⟩, ⟨areaIndex (5,7,8),true,(36289/200000)⟩,
   ⟨areaIndex (4,7,8),true,(78759/500000)⟩, ⟨areaIndex (0,7,8),true,(57649/500000)⟩, ⟨areaIndex (4,5,9),true,(99657/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(56199/200000)⟩, ⟨areaIndex (1,3,8),true,(26741/250000)⟩, ⟨areaIndex (2,3,7),true,(23083/200000)⟩,
   ⟨areaIndex (1,4,8),false,(705683/1000000)⟩, ⟨areaIndex (0,4,8),false,(625239/1000000)⟩, ⟨areaIndex (0,3,4),true,(63247/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[32, 51, 44, 0, 48, 37, 16],⟨areaIndex (2,5,7),true,(27887/250000)⟩⟩, .regular ⟨.polynomial 12,[50, 34, 32, 52, 8, 38, 10],⟨areaIndex (2,3,7),true,(128481/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 8, 62, 49, 65, 0, 19],⟨areaIndex (0,3,7),true,(14497/125000)⟩⟩, .regular ⟨.polynomial 14,[0, 55, 30],⟨areaIndex (0,3,9),true,(37747/125000)⟩⟩,
   .regular ⟨.polynomial 15,[55, 51, 2],⟨areaIndex (1,2,3),true,(357703/1000000)⟩⟩, .regular ⟨.polynomial 16,[42, 38, 8],⟨areaIndex (2,4,8),true,(171759/500000)⟩⟩,
   .regular ⟨.polynomial 17,[37, 34, 9],⟨areaIndex (3,4,7),true,(171759/500000)⟩⟩, .regular ⟨.polynomial 18,[36, 33, 8],⟨areaIndex (3,5,9),true,(155179/500000)⟩⟩,
   .regular ⟨.polynomial 19,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[31, 42, 13, 67, 5, 47, 35],⟨areaIndex (3,7,9),true,(120849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[31, 41, 64, 66, 73, 26],⟨areaIndex (1,4,8),false,(337411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[31, 40, 64, 67, 70, 2],⟨areaIndex (2,5,8),false,(134953/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(134953/200000)⟩, ⟨areaIndex (1,4,8),false,(337411/500000)⟩, ⟨areaIndex (3,7,9),true,(120849/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(155179/500000)⟩, ⟨areaIndex (3,4,7),true,(171759/500000)⟩,
   ⟨areaIndex (2,4,8),true,(171759/500000)⟩, ⟨areaIndex (1,2,3),true,(357703/1000000)⟩, ⟨areaIndex (0,3,9),true,(37747/125000)⟩,
   ⟨areaIndex (0,3,7),true,(14497/125000)⟩, ⟨areaIndex (2,3,7),true,(128481/1000000)⟩, ⟨areaIndex (2,5,7),true,(27887/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[31, 2, 64, 9, 77, 7, 62],⟨areaIndex (1,2,7),true,(145671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[31, 11, 60, 0, 74, 70, 69],⟨areaIndex (0,7,8),true,(74697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 16, 47, 13, 52, 6, 40],⟨areaIndex (3,7,9),true,(122957/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 67, 38],⟨areaIndex (0,8,9),true,(167697/500000)⟩⟩,
   .regular ⟨.polynomial 21,[80, 9, 27, 63, 32],⟨areaIndex (0,3,7),true,(125491/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 24, 50, 66, 11, 64, 35],⟨areaIndex (4,7,8),true,(166611/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[67, 51, 49, 5, 25, 55, 7],⟨areaIndex (2,3,7),true,(67829/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 71, 4],⟨areaIndex (0,3,9),true,(42681/125000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 67, 1],⟨areaIndex (1,2,3),true,(374329/1000000)⟩⟩, .regular ⟨.polynomial 16,[58, 54, 3],⟨areaIndex (2,4,8),true,(352611/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[53, 50, 4],⟨areaIndex (3,4,7),true,(352611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[45, 56, 9, 81, 3, 61, 49],⟨areaIndex (3,7,9),true,(12611/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(12611/100000)⟩, ⟨areaIndex (3,4,7),true,(352611/1000000)⟩, ⟨areaIndex (2,4,8),true,(352611/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(374329/1000000)⟩, ⟨areaIndex (0,3,9),true,(42681/125000)⟩, ⟨areaIndex (2,3,7),true,(67829/500000)⟩,
   ⟨areaIndex (4,7,8),true,(166611/1000000)⟩, ⟨areaIndex (0,3,7),true,(125491/1000000)⟩, ⟨areaIndex (0,8,9),true,(167697/500000)⟩,
   ⟨areaIndex (3,7,9),true,(122957/1000000)⟩, ⟨areaIndex (0,7,8),true,(74697/500000)⟩, ⟨areaIndex (1,2,7),true,(145671/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[43, 0, 76, 7, 89, 3, 74],⟨areaIndex (1,2,7),true,(149157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[40, 1, 66, 72, 86, 81, 9],⟨areaIndex (0,7,8),true,(149963/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 78, 49],⟨areaIndex (0,8,9),true,(335963/1000000)⟩⟩, .regular ⟨.polynomial 21,[91, 4, 38, 74, 43],⟨areaIndex (0,3,7),true,(15927/125000)⟩⟩,
   .regular ⟨.polynomial 7,[65, 35, 61, 77, 6, 75, 46],⟨areaIndex (4,7,8),true,(41973/250000)⟩⟩, .regular ⟨.polynomial 12,[78, 62, 60, 4, 36, 66, 18],⟨areaIndex (2,3,7),true,(136139/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 82, 6],⟨areaIndex (0,3,9),true,(173263/500000)⟩⟩, .regular ⟨.polynomial 16,[68, 64, 2],⟨areaIndex (2,4,8),true,(88473/250000)⟩⟩,
   .regular ⟨.polynomial 17,[63, 60, 3],⟨areaIndex (3,4,7),true,(88473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[55, 66, 7, 91, 2, 71, 59],⟨areaIndex (3,7,9),true,(63393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[49, 0, 75, 81, 95, 90, 7],⟨areaIndex (0,7,8),true,(75067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[49, 2, 72, 5, 100, 99, 98],⟨areaIndex (0,1,7),true,(53049/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(53049/500000)⟩, ⟨areaIndex (0,7,8),true,(75067/500000)⟩, ⟨areaIndex (3,7,9),true,(63393/500000)⟩,
   ⟨areaIndex (3,4,7),true,(88473/250000)⟩, ⟨areaIndex (2,4,8),true,(88473/250000)⟩, ⟨areaIndex (0,3,9),true,(173263/500000)⟩,
   ⟨areaIndex (2,3,7),true,(136139/1000000)⟩, ⟨areaIndex (4,7,8),true,(41973/250000)⟩, ⟨areaIndex (0,3,7),true,(15927/125000)⟩,
   ⟨areaIndex (0,8,9),true,(335963/1000000)⟩, ⟨areaIndex (0,7,8),true,(149963/1000000)⟩, ⟨areaIndex (1,2,7),true,(149157/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[1, 88, 59],⟨areaIndex (0,8,9),true,(168067/500000)⟩⟩, .regular ⟨.polynomial 21,[101, 4, 48, 84, 53],⟨areaIndex (0,3,7),true,(127687/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[75, 45, 71, 87, 6, 85, 56],⟨areaIndex (4,7,8),true,(168073/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 91, 5],⟨areaIndex (0,3,9),true,(347473/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 73, 1],⟨areaIndex (2,4,8),true,(354073/1000000)⟩⟩, .regular ⟨.polynomial 17,[72, 69, 2],⟨areaIndex (3,4,7),true,(354073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[64, 75, 7, 100, 2, 80, 68],⟨areaIndex (3,7,9),true,(1983/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[63, 72, 96, 99, 7, 90, 85],⟨areaIndex (1,7,8),true,(118869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[59, 1, 85, 91, 105, 100, 7],⟨areaIndex (0,7,8),true,(150177/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 97, 68],⟨areaIndex (0,8,9),true,(336177/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[110, 4, 57, 93, 62],⟨areaIndex (0,3,7),true,(63863/500000)⟩⟩, .regular ⟨.polynomial 7,[84, 54, 80, 96, 6, 94, 65],⟨areaIndex (4,7,8),true,(84049/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(84049/500000)⟩, ⟨areaIndex (0,3,7),true,(63863/500000)⟩, ⟨areaIndex (0,8,9),true,(336177/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(150177/1000000)⟩, ⟨areaIndex (1,7,8),true,(118869/1000000)⟩, ⟨areaIndex (3,7,9),true,(1983/15625)⟩,
   ⟨areaIndex (3,4,7),true,(354073/1000000)⟩, ⟨areaIndex (2,4,8),true,(354073/1000000)⟩, ⟨areaIndex (0,3,9),true,(347473/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(168073/1000000)⟩, ⟨areaIndex (0,3,7),true,(127687/1000000)⟩, ⟨areaIndex (0,8,9),true,(168067/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[1, 100, 5],⟨areaIndex (0,3,9),true,(173819/500000)⟩⟩, .regular ⟨.polynomial 16,[86, 82, 1],⟨areaIndex (2,4,8),true,(177049/500000)⟩⟩,
   .regular ⟨.polynomial 17,[81, 78, 2],⟨areaIndex (3,4,7),true,(177049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[73, 84, 6, 109, 2, 89, 77],⟨areaIndex (3,7,9),true,(63467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[67, 0, 93, 99, 113, 108, 6],⟨areaIndex (0,7,8),true,(150187/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 105, 76],⟨areaIndex (0,8,9),true,(336187/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[118, 3, 65, 101, 70],⟨areaIndex (0,3,7),true,(127731/1000000)⟩⟩, .regular ⟨.polynomial 7,[92, 62, 88, 104, 5, 102, 73],⟨areaIndex (4,7,8),true,(84051/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 108, 4],⟨areaIndex (0,3,9),true,(69533/200000)⟩⟩, .regular ⟨.polynomial 17,[88, 85, 1],⟨areaIndex (3,4,7),true,(177051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[80, 91, 5, 116, 1, 96, 84],⟨areaIndex (3,7,9),true,(63469/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[74, 0, 100, 106, 120, 115, 5],⟨areaIndex (0,7,8),true,(15019/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(15019/100000)⟩, ⟨areaIndex (3,7,9),true,(63469/500000)⟩, ⟨areaIndex (3,4,7),true,(177051/500000)⟩,
   ⟨areaIndex (0,3,9),true,(69533/200000)⟩, ⟨areaIndex (4,7,8),true,(84051/500000)⟩, ⟨areaIndex (0,3,7),true,(127731/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(336187/1000000)⟩, ⟨areaIndex (0,7,8),true,(150187/1000000)⟩, ⟨areaIndex (3,7,9),true,(63467/500000)⟩,
   ⟨areaIndex (3,4,7),true,(177049/500000)⟩, ⟨areaIndex (2,4,8),true,(177049/500000)⟩, ⟨areaIndex (0,3,9),true,(173819/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[124, 2, 71, 107, 76],⟨areaIndex (0,3,7),true,(31933/250000)⟩⟩, .regular ⟨.polynomial 14,[0, 113, 2],⟨areaIndex (0,3,9),true,(34767/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[84, 95, 2, 120, 0, 100, 88],⟨areaIndex (3,7,9),true,(126939/1000000)⟩⟩, .regular ⟨.polynomial 22,[110, 104, 0],⟨areaIndex (1,3,9),true,(312939/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(312939/1000000)⟩, ⟨areaIndex (3,7,9),true,(126939/1000000)⟩, ⟨areaIndex (0,3,9),true,(34767/100000)⟩,
   ⟨areaIndex (0,3,7),true,(31933/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(145511/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(312939/1000000)⟩, ⟨areaIndex (1,7,8),true,(118869/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩]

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
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhStage1
