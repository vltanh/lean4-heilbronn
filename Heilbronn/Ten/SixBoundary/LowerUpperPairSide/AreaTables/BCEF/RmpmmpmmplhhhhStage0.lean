module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15977/125000),(697543/2000000)), ((108317/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((345233/500000),(907/1000)), ((108317/1000000),(268273/1000000)), ((52401/62500),(246597/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270489/500000),(90807/125000)), ((83949/250000),(524461/1000000)), ((69159/100000),(26121/31250)), ((627001/1000000),(849919/1000000)), ((449419/500000),(1)), ((680741/2000000),(69613/125000))]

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
  [⟨areaIndex (2,3,4),false,(419539891/500000000)⟩, ⟨areaIndex (1,3,9),false,(1010507784897/2000000000000)⟩, ⟨areaIndex (1,3,4),false,(891683/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(123672563609/200000000000)⟩, ⟨areaIndex (1,2,4),false,(145511/200000)⟩, ⟨areaIndex (1,2,3),false,(131978477/200000000)⟩,
   ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(214643/250000)⟩, ⟨areaIndex (0,3,4),false,(16224788799/20000000000)⟩,
   ⟨areaIndex (0,2,8),false,(22200734199/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(47721818307/125000000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(79681308897/250000000000)⟩, ⟨areaIndex (1,4,9),true,(126113/200000)⟩,
   ⟨areaIndex (1,4,5),true,(108317/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(15974500193/20000000000)⟩, ⟨areaIndex (1,3,4),true,(731727/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,2,7),true,(3405559083/25000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(67726647951/200000000000)⟩, ⟨areaIndex (0,4,8),true,(126375510019/400000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(84963700779/200000000000)⟩, ⟨areaIndex (0,2,7),true,(177831851391/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(659984966527/2000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(476668771541/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(28493297817/200000000000)⟩, ⟨areaIndex (0,1,4),true,(108317/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(3775211201/20000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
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
      [((1),[2, 11]), ((-1),[1, 11])] (123672563609/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (16224788799/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (22200734199/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (15974500193/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (126375510019/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (108317/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (3775211201/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 0 2 7 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 2 4 7 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 4 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 0 3 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 1 3 4 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 7 0 1 2 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (1,3,9) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (0,8,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 40, 18],⟨areaIndex (0,3,4),true,(250969/500000)⟩⟩, .regular ⟨.polynomial 0,[9, 42, 19],⟨areaIndex (0,4,8),false,(15631/25000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 34, 20],⟨areaIndex (1,4,8),false,(705683/1000000)⟩⟩, .regular ⟨.polynomial 2,[51, 19, 44, 37, 10],⟨areaIndex (1,3,8),true,(106963/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[34, 21, 33, 24, 6],⟨areaIndex (4,5,9),true,(99657/1000000)⟩⟩, .regular ⟨.polynomial 4,[48, 1, 26, 53, 47, 38, 10],⟨areaIndex (0,7,8),true,(57649/500000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 2, 27, 41, 30, 39, 11],⟨areaIndex (4,7,8),true,(78759/500000)⟩⟩, .regular ⟨.polynomial 6,[30, 3, 28, 41, 29, 40, 12],⟨areaIndex (5,7,8),true,(45361/250000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 39, 19, 42, 3, 4, 10],⟨areaIndex (5,8,9),true,(62179/500000)⟩⟩, .regular ⟨.polynomial 8,[8, 30, 27, 52, 50, 34, 7],⟨areaIndex (2,3,7),true,(1796/15625)⟩⟩,
   .regular ⟨.polynomial 9,[30, 47, 40, 0, 44, 35, 12],⟨areaIndex (2,5,7),true,(4459/40000)⟩⟩, .regular ⟨.polynomial 10,[46, 32, 29, 48, 7, 36, 8],⟨areaIndex (2,3,7),true,(803/6250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(803/6250)⟩, ⟨areaIndex (2,5,7),true,(4459/40000)⟩, ⟨areaIndex (2,3,7),true,(1796/15625)⟩,
   ⟨areaIndex (5,8,9),true,(62179/500000)⟩, ⟨areaIndex (5,7,8),true,(45361/250000)⟩, ⟨areaIndex (4,7,8),true,(78759/500000)⟩,
   ⟨areaIndex (0,7,8),true,(57649/500000)⟩, ⟨areaIndex (4,5,9),true,(99657/1000000)⟩, ⟨areaIndex (1,3,8),true,(106963/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(705683/1000000)⟩, ⟨areaIndex (0,4,8),false,(15631/25000)⟩, ⟨areaIndex (0,3,4),true,(250969/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[61, 31, 57, 45, 59, 0, 16],⟨areaIndex (0,3,7),true,(115721/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 51, 27],⟨areaIndex (0,3,9),true,(301721/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 47, 2],⟨areaIndex (1,2,3),true,(178851/500000)⟩⟩, .regular ⟨.polynomial 14,[40, 36, 8],⟨areaIndex (2,4,8),true,(171759/500000)⟩⟩,
   .regular ⟨.polynomial 15,[34, 31, 9],⟨areaIndex (3,4,7),true,(171759/500000)⟩⟩, .regular ⟨.polynomial 16,[33, 30, 8],⟨areaIndex (3,5,9),true,(155179/500000)⟩⟩,
   .regular ⟨.polynomial 17,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 40, 13, 62, 5, 45, 32],⟨areaIndex (3,7,9),true,(120323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[28, 38, 60, 61, 67, 22],⟨areaIndex (1,4,8),false,(337411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[28, 37, 60, 62, 65, 2],⟨areaIndex (2,5,8),false,(134953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[28, 2, 60, 9, 71, 7, 58],⟨areaIndex (1,2,7),true,(145651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[28, 11, 56, 0, 69, 65, 64],⟨areaIndex (0,7,8),true,(74697/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(74697/500000)⟩, ⟨areaIndex (1,2,7),true,(145651/1000000)⟩, ⟨areaIndex (2,5,8),false,(134953/200000)⟩,
   ⟨areaIndex (1,4,8),false,(337411/500000)⟩, ⟨areaIndex (3,7,9),true,(120323/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),true,(155179/500000)⟩, ⟨areaIndex (3,4,7),true,(171759/500000)⟩, ⟨areaIndex (2,4,8),true,(171759/500000)⟩,
   ⟨areaIndex (1,2,3),true,(178851/500000)⟩, ⟨areaIndex (0,3,9),true,(301721/1000000)⟩, ⟨areaIndex (0,3,7),true,(115721/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[24, 7, 49, 12, 73, 72, 71],⟨areaIndex (0,1,7),true,(105959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[3, 17, 46, 14, 51, 7, 38],⟨areaIndex (3,7,9),true,(122957/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 53, 0],⟨areaIndex (1,3,9),true,(308957/1000000)⟩⟩, .regular ⟨.polynomial 19,[75, 10, 26, 60, 29],⟨areaIndex (0,3,7),true,(12507/100000)⟩⟩,
   .regular ⟨.polynomial 5,[53, 24, 49, 63, 12, 61, 33],⟨areaIndex (4,7,8),true,(166611/1000000)⟩⟩, .regular ⟨.polynomial 10,[64, 50, 47, 6, 25, 54, 8],⟨areaIndex (2,3,7),true,(16957/125000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 68, 4],⟨areaIndex (0,3,9),true,(341027/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 64, 1],⟨areaIndex (1,2,3),true,(374307/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 53, 3],⟨areaIndex (2,4,8),true,(352611/1000000)⟩⟩, .regular ⟨.polynomial 15,[51, 48, 4],⟨areaIndex (3,4,7),true,(352611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[43, 55, 10, 77, 3, 60, 47],⟨areaIndex (3,7,9),true,(31367/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[42, 51, 74, 76, 10, 68, 63],⟨areaIndex (1,7,8),true,(59427/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(59427/500000)⟩, ⟨areaIndex (3,7,9),true,(31367/250000)⟩, ⟨areaIndex (3,4,7),true,(352611/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(352611/1000000)⟩, ⟨areaIndex (1,2,3),true,(374307/1000000)⟩, ⟨areaIndex (0,3,9),true,(341027/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(16957/125000)⟩, ⟨areaIndex (4,7,8),true,(166611/1000000)⟩, ⟨areaIndex (0,3,7),true,(12507/100000)⟩,
   ⟨areaIndex (1,3,9),true,(308957/1000000)⟩, ⟨areaIndex (3,7,9),true,(122957/1000000)⟩, ⟨areaIndex (0,1,7),true,(105959/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[42, 1, 74, 8, 85, 4, 72],⟨areaIndex (1,2,7),true,(466/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[42, 7, 70, 0, 83, 79, 78],⟨areaIndex (0,7,8),true,(37483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[41, 59, 2, 1, 11, 64, 51],⟨areaIndex (3,7,9),true,(125479/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 77, 49],⟨areaIndex (0,8,9),true,(83983/250000)⟩⟩,
   .regular ⟨.polynomial 19,[88, 6, 39, 73, 42],⟨areaIndex (0,3,7),true,(25399/200000)⟩⟩, .regular ⟨.polynomial 5,[66, 37, 62, 76, 8, 74, 46],⟨areaIndex (4,7,8),true,(41973/250000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 80, 3],⟨areaIndex (0,3,9),true,(172737/500000)⟩⟩, .regular ⟨.polynomial 14,[68, 64, 1],⟨areaIndex (2,4,8),true,(88473/250000)⟩⟩,
   .regular ⟨.polynomial 15,[62, 59, 2],⟨areaIndex (3,4,7),true,(88473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[54, 66, 7, 88, 2, 71, 58],⟨areaIndex (3,7,9),true,(2521/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[47, 0, 73, 79, 92, 87, 6],⟨areaIndex (0,7,8),true,(18757/125000)⟩⟩, .regular ⟨.polynomial 20,[0, 85, 57],⟨areaIndex (0,8,9),true,(42007/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(42007/125000)⟩, ⟨areaIndex (0,7,8),true,(18757/125000)⟩, ⟨areaIndex (3,7,9),true,(2521/20000)⟩,
   ⟨areaIndex (3,4,7),true,(88473/250000)⟩, ⟨areaIndex (2,4,8),true,(88473/250000)⟩, ⟨areaIndex (0,3,9),true,(172737/500000)⟩,
   ⟨areaIndex (4,7,8),true,(41973/250000)⟩, ⟨areaIndex (0,3,7),true,(25399/200000)⟩, ⟨areaIndex (0,8,9),true,(83983/250000)⟩,
   ⟨areaIndex (3,7,9),true,(125479/1000000)⟩, ⟨areaIndex (0,7,8),true,(37483/250000)⟩, ⟨areaIndex (1,2,7),true,(466/3125)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 19,[96, 3, 47, 81, 50],⟨areaIndex (0,3,7),true,(63633/500000)⟩⟩, .regular ⟨.polynomial 5,[74, 45, 70, 84, 5, 82, 54],⟨areaIndex (4,7,8),true,(168073/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 88, 4],⟨areaIndex (0,3,9),true,(86579/250000)⟩⟩, .regular ⟨.polynomial 14,[76, 72, 1],⟨areaIndex (2,4,8),true,(354073/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 67, 2],⟨areaIndex (3,4,7),true,(354073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[62, 74, 6, 96, 2, 79, 66],⟨areaIndex (3,7,9),true,(126161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[55, 0, 81, 87, 100, 95, 6],⟨areaIndex (0,7,8),true,(15009/100000)⟩⟩, .regular ⟨.polynomial 20,[0, 93, 65],⟨areaIndex (0,8,9),true,(33609/100000)⟩⟩,
   .regular ⟨.polynomial 19,[104, 3, 55, 89, 58],⟨areaIndex (0,3,7),true,(15913/125000)⟩⟩, .regular ⟨.polynomial 5,[82, 53, 78, 92, 5, 90, 62],⟨areaIndex (4,7,8),true,(84049/500000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 96, 4],⟨areaIndex (0,3,9),true,(69293/200000)⟩⟩, .regular ⟨.polynomial 14,[84, 80, 1],⟨areaIndex (2,4,8),true,(177049/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(177049/500000)⟩, ⟨areaIndex (0,3,9),true,(69293/200000)⟩, ⟨areaIndex (4,7,8),true,(84049/500000)⟩,
   ⟨areaIndex (0,3,7),true,(15913/125000)⟩, ⟨areaIndex (0,8,9),true,(33609/100000)⟩, ⟨areaIndex (0,7,8),true,(15009/100000)⟩,
   ⟨areaIndex (3,7,9),true,(126161/1000000)⟩, ⟨areaIndex (3,4,7),true,(354073/1000000)⟩, ⟨areaIndex (2,4,8),true,(354073/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(86579/250000)⟩, ⟨areaIndex (4,7,8),true,(168073/1000000)⟩, ⟨areaIndex (0,3,7),true,(63633/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[78, 75, 2],⟨areaIndex (3,4,7),true,(177049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[70, 82, 6, 104, 2, 87, 74],⟨areaIndex (3,7,9),true,(6309/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[63, 0, 89, 95, 108, 103, 6],⟨areaIndex (0,7,8),true,(75049/500000)⟩⟩, .regular ⟨.polynomial 20,[0, 101, 73],⟨areaIndex (0,8,9),true,(168049/500000)⟩⟩,
   .regular ⟨.polynomial 19,[112, 3, 63, 97, 66],⟨areaIndex (0,3,7),true,(127309/1000000)⟩⟩, .regular ⟨.polynomial 5,[90, 61, 86, 100, 5, 98, 70],⟨areaIndex (4,7,8),true,(84051/500000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 104, 4],⟨areaIndex (0,3,9),true,(346489/1000000)⟩⟩, .regular ⟨.polynomial 15,[85, 82, 1],⟨areaIndex (3,4,7),true,(177051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[77, 89, 5, 111, 1, 94, 81],⟨areaIndex (3,7,9),true,(126183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[70, 0, 96, 102, 115, 110, 5],⟨areaIndex (0,7,8),true,(150099/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[118, 2, 69, 103, 72],⟨areaIndex (0,3,7),true,(12731/100000)⟩⟩, .regular ⟨.polynomial 12,[0, 109, 2],⟨areaIndex (0,3,9),true,(346493/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(346493/1000000)⟩, ⟨areaIndex (0,3,7),true,(12731/100000)⟩, ⟨areaIndex (0,7,8),true,(150099/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(126183/1000000)⟩, ⟨areaIndex (3,4,7),true,(177051/500000)⟩, ⟨areaIndex (0,3,9),true,(346489/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(84051/500000)⟩, ⟨areaIndex (0,3,7),true,(127309/1000000)⟩, ⟨areaIndex (0,8,9),true,(168049/500000)⟩,
   ⟨areaIndex (0,7,8),true,(75049/500000)⟩, ⟨areaIndex (3,7,9),true,(6309/50000)⟩, ⟨areaIndex (3,4,7),true,(177049/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[81, 93, 2, 115, 0, 98, 85],⟨areaIndex (3,7,9),true,(15773/125000)⟩⟩, .regular ⟨.polynomial 18,[106, 100, 0],⟨areaIndex (1,3,9),true,(39023/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(39023/125000)⟩, ⟨areaIndex (3,7,9),true,(15773/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(39023/125000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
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
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhStage0
