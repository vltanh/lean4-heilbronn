module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15977/125000),(697543/2000000)), ((108317/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((345233/500000),(907/1000)), ((108317/1000000),(268273/1000000)), ((52401/62500),(246597/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270489/500000),(90807/125000)), ((83949/250000),(524461/1000000)), ((136827/250000),(69159/100000)), ((627001/1000000),(849919/1000000)), ((449419/500000),(1)), ((680741/2000000),(69613/125000))]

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
  [⟨areaIndex (3,4,7),false,(138005485583/250000000000)⟩, ⟨areaIndex (2,5,8),false,(590203749653/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(249191642147/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(419539891/500000000)⟩, ⟨areaIndex (1,4,8),false,(583273/1000000)⟩, ⟨areaIndex (1,3,4),false,(891683/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(145511/200000)⟩, ⟨areaIndex (1,2,3),false,(131978477/200000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(214643/250000)⟩, ⟨areaIndex (0,3,4),false,(16224788799/20000000000)⟩, ⟨areaIndex (0,2,8),false,(43248871641/62500000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(14502037639/125000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(188432236057/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(446717961/625000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(126113/200000)⟩,
   ⟨areaIndex (1,4,5),true,(108317/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(15974500193/20000000000)⟩,
   ⟨areaIndex (1,3,4),true,(731727/1000000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(516270990403/2000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(756792512081/2000000000000)⟩, ⟨areaIndex (0,2,7),true,(177831851391/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(476668771541/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(10140200579/20000000000)⟩, ⟨areaIndex (0,1,9),true,(275818287169/2000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(108317/1000000)⟩, ⟨areaIndex (0,1,3),true,(3775211201/20000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (590203749653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (249191642147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (583273/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (16224788799/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (43248871641/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (14502037639/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (188432236057/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (446717961/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (516270990403/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (756792512081/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (476668771541/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (10140200579/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (275818287169/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (3775211201/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 9 1 2 3 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 0 2 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 5 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 7 0 1 2 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 9 2 4 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,2,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 4 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[42, 20, 40, 25, 11],⟨areaIndex (2,3,7),true,(23313/200000)⟩⟩, .regular ⟨.polynomial 1,[27, 23, 0, 24, 4],⟨areaIndex (2,5,7),true,(11917/125000)⟩⟩,
   .regular ⟨.polynomial 2,[29, 22, 27, 24, 4],⟨areaIndex (2,3,7),true,(20583/125000)⟩⟩, .regular ⟨.polynomial 3,[49, 19, 40, 35, 12],⟨areaIndex (1,3,8),true,(106963/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 1, 35, 31, 4],⟨areaIndex (1,2,3),true,(335187/1000000)⟩⟩, .regular ⟨.polynomial 4,[38, 2, 36, 32, 12],⟨areaIndex (3,4,7),true,(56079/200000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 25, 42, 33, 16],⟨areaIndex (2,4,5),true,(33551/250000)⟩⟩, .regular ⟨.polynomial 6,[37, 19, 36, 20, 11],⟨areaIndex (4,5,9),true,(117811/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 43, 5, 51, 39, 46, 16],⟨areaIndex (1,2,7),true,(137457/1000000)⟩⟩, .regular ⟨.polynomial 8,[49, 5, 29, 55, 48, 40, 16],⟨areaIndex (0,7,8),true,(21751/200000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 6, 23, 5, 31, 42, 15],⟨areaIndex (2,5,8),true,(300971/1000000)⟩⟩, .regular ⟨.polynomial 10,[33, 7, 31, 44, 32, 42, 18],⟨areaIndex (4,7,8),true,(78759/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(78759/500000)⟩, ⟨areaIndex (2,5,8),true,(300971/1000000)⟩, ⟨areaIndex (0,7,8),true,(21751/200000)⟩,
   ⟨areaIndex (1,2,7),true,(137457/1000000)⟩, ⟨areaIndex (4,5,9),true,(117811/1000000)⟩, ⟨areaIndex (2,4,5),true,(33551/250000)⟩,
   ⟨areaIndex (3,4,7),true,(56079/200000)⟩, ⟨areaIndex (1,2,3),true,(335187/1000000)⟩, ⟨areaIndex (1,3,8),true,(106963/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(20583/125000)⟩, ⟨areaIndex (2,5,7),true,(11917/125000)⟩, ⟨areaIndex (2,3,7),true,(23313/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[10, 8, 32, 44, 1, 43, 19],⟨areaIndex (5,7,8),true,(34087/200000)⟩⟩, .regular ⟨.polynomial 12,[32, 4, 43, 10, 45, 35, 18],⟨areaIndex (2,5,7),true,(117643/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 8, 55, 45, 59, 11, 20],⟨areaIndex (0,3,7),true,(60643/500000)⟩⟩, .regular ⟨.polynomial 14,[37, 29, 3, 39, 35, 32, 17],⟨areaIndex (3,7,9),true,(98809/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 51, 0],⟨areaIndex (0,3,9),true,(62619/200000)⟩⟩, .regular ⟨.polynomial 16,[8, 48, 14],⟨areaIndex (1,2,3),true,(395121/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 38, 6],⟨areaIndex (2,4,8),true,(171759/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 39, 6],⟨areaIndex (2,5,8),true,(190539/500000)⟩⟩,
   .regular ⟨.polynomial 19,[38, 35, 8],⟨areaIndex (3,4,7),true,(171759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[32, 41, 11, 61, 4, 45, 35],⟨areaIndex (3,7,9),true,(6129/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[30, 0, 57, 7, 69, 4, 56],⟨areaIndex (1,2,7),true,(30447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[25, 11, 43, 45, 47, 40, 37],⟨areaIndex (3,7,9),true,(31927/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31927/250000)⟩, ⟨areaIndex (1,2,7),true,(30447/200000)⟩, ⟨areaIndex (3,7,9),true,(6129/50000)⟩,
   ⟨areaIndex (3,4,7),true,(171759/500000)⟩, ⟨areaIndex (2,5,8),true,(190539/500000)⟩, ⟨areaIndex (2,4,8),true,(171759/500000)⟩,
   ⟨areaIndex (1,2,3),true,(395121/1000000)⟩, ⟨areaIndex (0,3,9),true,(62619/200000)⟩, ⟨areaIndex (3,7,9),true,(98809/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(60643/500000)⟩, ⟨areaIndex (2,5,7),true,(117643/1000000)⟩, ⟨areaIndex (5,7,8),true,(34087/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[1, 55, 21],⟨areaIndex (1,2,3),true,(409899/1000000)⟩⟩, .regular ⟨.polynomial 21,[56, 53, 1],⟨areaIndex (1,3,9),true,(78427/250000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 22, 46, 59, 7, 57, 33],⟨areaIndex (4,7,8),true,(166611/1000000)⟩⟩, .regular ⟨.polynomial 11,[13, 23, 47, 59, 7, 58, 34],⟨areaIndex (5,7,8),true,(185341/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 2, 40, 60, 20, 24, 33],⟨areaIndex (5,8,9),true,(26031/200000)⟩⟩, .regular ⟨.polynomial 12,[48, 6, 59, 26, 61, 51, 34],⟨areaIndex (2,5,7),true,(7449/62500)⟩⟩,
   .regular ⟨.polynomial 13,[77, 9, 71, 61, 75, 27, 36],⟨areaIndex (0,3,7),true,(25871/200000)⟩⟩, .regular ⟨.polynomial 17,[53, 51, 4],⟨areaIndex (2,4,8),true,(352611/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 52, 4],⟨areaIndex (2,5,8),true,(15901/40000)⟩⟩, .regular ⟨.polynomial 23,[49, 47, 4],⟨areaIndex (3,5,9),true,(63231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[42, 10, 69, 3, 81, 9, 68],⟨areaIndex (1,2,7),true,(77651/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[36, 7, 55, 5, 59, 1, 49],⟨areaIndex (3,7,9),true,(128163/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(128163/1000000)⟩, ⟨areaIndex (1,2,7),true,(77651/500000)⟩, ⟨areaIndex (3,5,9),true,(63231/200000)⟩,
   ⟨areaIndex (2,5,8),true,(15901/40000)⟩, ⟨areaIndex (2,4,8),true,(352611/1000000)⟩, ⟨areaIndex (0,3,7),true,(25871/200000)⟩,
   ⟨areaIndex (2,5,7),true,(7449/62500)⟩, ⟨areaIndex (5,8,9),true,(26031/200000)⟩, ⟨areaIndex (5,7,8),true,(185341/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(166611/1000000)⟩, ⟨areaIndex (1,3,9),true,(78427/250000)⟩, ⟨areaIndex (1,2,3),true,(409899/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[67, 64, 0],⟨areaIndex (1,3,9),true,(314163/1000000)⟩⟩, .regular ⟨.polynomial 10,[59, 33, 57, 70, 5, 68, 44],⟨areaIndex (4,7,8),true,(41973/250000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 34, 58, 70, 5, 69, 45],⟨areaIndex (5,7,8),true,(46977/250000)⟩⟩, .regular ⟨.polynomial 22,[52, 2, 51, 71, 31, 35, 44],⟨areaIndex (5,8,9),true,(130203/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[59, 5, 70, 37, 72, 62, 45],⟨areaIndex (2,5,7),true,(7469/62500)⟩⟩, .regular ⟨.polynomial 17,[63, 61, 3],⟨areaIndex (2,4,8),true,(88473/250000)⟩⟩,
   .regular ⟨.polynomial 23,[58, 56, 2],⟨areaIndex (3,5,9),true,(316203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[44, 4, 63, 2, 67, 0, 57],⟨areaIndex (3,7,9),true,(12817/100000)⟩⟩,
   .regular ⟨.polynomial 21,[75, 72, 0],⟨areaIndex (1,3,9),true,(31417/100000)⟩⟩, .regular ⟨.polynomial 10,[67, 41, 65, 78, 3, 76, 52],⟨areaIndex (4,7,8),true,(168073/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[68, 66, 0],⟨areaIndex (2,4,8),true,(354073/1000000)⟩⟩, .regular ⟨.polynomial 10,[69, 43, 67, 80, 0, 78, 54],⟨areaIndex (4,7,8),true,(84049/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(84049/500000)⟩, ⟨areaIndex (2,4,8),true,(354073/1000000)⟩, ⟨areaIndex (4,7,8),true,(168073/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(31417/100000)⟩, ⟨areaIndex (3,7,9),true,(12817/100000)⟩, ⟨areaIndex (3,5,9),true,(316203/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(88473/250000)⟩, ⟨areaIndex (2,5,7),true,(7469/62500)⟩, ⟨areaIndex (5,8,9),true,(130203/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(46977/250000)⟩, ⟨areaIndex (4,7,8),true,(41973/250000)⟩, ⟨areaIndex (1,3,9),true,(314163/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 17,[70, 68, 0],⟨areaIndex (2,4,8),true,(177049/500000)⟩⟩, .regular ⟨.polynomial 10,[71, 45, 69, 82, 0, 80, 56],⟨areaIndex (4,7,8),true,(84051/500000)⟩⟩,
   .regular ⟨.polynomial 17,[72, 70, 0],⟨areaIndex (2,4,8),true,(177051/500000)⟩⟩, .regular ⟨.polynomial 19,[69, 66, 1],⟨areaIndex (3,4,7),true,(177051/500000)⟩⟩,
   .regular ⟨.polynomial 13,[99, 0, 93, 83, 97, 49, 58],⟨areaIndex (0,3,7),true,(32677/250000)⟩⟩, .regular ⟨.polynomial 15,[0, 88, 9],⟨areaIndex (0,3,9),true,(175939/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(175939/500000)⟩, ⟨areaIndex (0,3,7),true,(32677/250000)⟩, ⟨areaIndex (3,4,7),true,(177051/500000)⟩,
   ⟨areaIndex (2,4,8),true,(177051/500000)⟩, ⟨areaIndex (4,7,8),true,(84051/500000)⟩, ⟨areaIndex (2,4,8),true,(177049/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(175939/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(31417/100000)⟩, ⟨areaIndex (2,4,8),true,(177051/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hsub : exported.all (state4.contains) = true := by decide +kernel
  intro e he
  exact hb5 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhlStage0
