module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((127843/1000000),(697543/2000000)), ((21747/200000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((140003/200000),(907/1000)), ((21747/200000),(268273/1000000)), ((52401/62500),(245769/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((541261/1000000),(334577/500000)), ((2687/8000),(465967/1000000)), ((548539/1000000),(69159/100000)), ((6311/10000),(84837/100000)), ((449419/500000),(1)), ((680741/2000000),(277251/500000))]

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
  [⟨areaIndex (2,5,8),false,(294550682541/500000000000)⟩, ⟨areaIndex (2,4,8),false,(6214406387/12500000000)⟩, ⟨areaIndex (2,3,4),false,(52418791/62500000)⟩,
   ⟨areaIndex (1,4,8),false,(116571/200000)⟩, ⟨areaIndex (1,3,4),false,(178253/200000)⟩, ⟨areaIndex (1,2,4),false,(727137/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(659513259/1000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(855233/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(40497093879/50000000000)⟩, ⟨areaIndex (0,2,8),false,(345341642457/500000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(3696893131/31250000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(1897687437/10000000000)⟩, ⟨areaIndex (2,3,7),true,(11286676671/100000000000)⟩, ⟨areaIndex (2,3,5),true,(22585327479/31250000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(126113/200000)⟩,
   ⟨areaIndex (1,4,5),true,(21747/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(801286748527/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(731727/1000000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,2,7),true,(109003529/800000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(516283134733/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(190794043057/500000000000)⟩, ⟨areaIndex (0,2,7),true,(355993175227/2000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(119203639507/250000000000)⟩, ⟨areaIndex (0,2,3),true,(128363578549/250000000000)⟩, ⟨areaIndex (0,1,9),true,(276038648293/2000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21747/200000)⟩, ⟨areaIndex (0,1,3),true,(9502906121/50000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (294550682541/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (6214406387/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (52418791/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (116571/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178253/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (727137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (659513259/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (855233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (40497093879/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (345341642457/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (3696893131/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (1897687437/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true true
      [((-1),[9]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[2, 3])] (11286676671/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (22585327479/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21747/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (801286748527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 9]), ((1),[1, 9])] (109003529/800000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (516283134733/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (190794043057/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (355993175227/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (119203639507/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (128363578549/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (276038648293/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21747/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (9502906121/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 9 1 2 3 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 2 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 7 0 1 2 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 9 2 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,7,8)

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
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[35, 31, 25],⟨areaIndex (1,2,3),true,(342121/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 20, 42, 25, 11],⟨areaIndex (2,3,7),true,(118041/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 23, 0, 24, 4],⟨areaIndex (2,5,7),true,(9679/100000)⟩⟩, .regular ⟨.polynomial 3,[30, 22, 27, 24, 4],⟨areaIndex (2,3,7),true,(82661/500000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 19, 42, 36, 12],⟨areaIndex (1,3,8),true,(107801/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 1, 36, 32, 11],⟨areaIndex (3,4,7),true,(281287/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 24, 43, 33, 15],⟨areaIndex (2,4,5),true,(33609/250000)⟩⟩, .regular ⟨.polynomial 7,[37, 18, 36, 19, 10],⟨areaIndex (4,5,9),true,(58981/500000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 44, 4, 52, 39, 47, 15],⟨areaIndex (1,2,7),true,(138789/1000000)⟩⟩, .regular ⟨.polynomial 9,[50, 4, 28, 56, 49, 40, 15],⟨areaIndex (0,7,8),true,(13713/125000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 5, 22, 9, 30, 42, 14],⟨areaIndex (2,5,8),true,(37849/125000)⟩⟩, .regular ⟨.polynomial 11,[32, 6, 30, 44, 31, 42, 17],⟨areaIndex (4,7,8),true,(157727/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(157727/1000000)⟩, ⟨areaIndex (2,5,8),true,(37849/125000)⟩, ⟨areaIndex (0,7,8),true,(13713/125000)⟩,
   ⟨areaIndex (1,2,7),true,(138789/1000000)⟩, ⟨areaIndex (4,5,9),true,(58981/500000)⟩, ⟨areaIndex (2,4,5),true,(33609/250000)⟩,
   ⟨areaIndex (3,4,7),true,(281287/1000000)⟩, ⟨areaIndex (1,3,8),true,(107801/1000000)⟩, ⟨areaIndex (2,3,7),true,(82661/500000)⟩,
   ⟨areaIndex (2,5,7),true,(9679/100000)⟩, ⟨areaIndex (2,3,7),true,(118041/1000000)⟩, ⟨areaIndex (1,2,3),true,(342121/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 7, 31, 44, 1, 43, 18],⟨areaIndex (5,7,8),true,(17151/100000)⟩⟩, .regular ⟨.polynomial 13,[31, 4, 43, 9, 45, 34, 17],⟨areaIndex (2,5,7),true,(59131/500000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 8, 56, 45, 60, 10, 19],⟨areaIndex (0,3,7),true,(60841/500000)⟩⟩, .regular ⟨.polynomial 15,[36, 28, 3, 38, 34, 31, 16],⟨areaIndex (3,7,9),true,(99093/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 52, 0],⟨areaIndex (0,3,9),true,(12551/40000)⟩⟩, .regular ⟨.polynomial 17,[8, 48, 13],⟨areaIndex (1,2,3),true,(397111/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 37, 6],⟨areaIndex (2,4,8),true,(343727/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 38, 6],⟨areaIndex (2,5,8),true,(95693/250000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 34, 8],⟨areaIndex (3,4,7),true,(343727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[31, 40, 11, 62, 4, 44, 34],⟨areaIndex (3,7,9),true,(122727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[29, 0, 58, 7, 70, 4, 56],⟨areaIndex (1,2,7),true,(152593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[24, 11, 42, 44, 46, 39, 36],⟨areaIndex (3,7,9),true,(63897/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(63897/500000)⟩, ⟨areaIndex (1,2,7),true,(152593/1000000)⟩, ⟨areaIndex (3,7,9),true,(122727/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(343727/1000000)⟩, ⟨areaIndex (2,5,8),true,(95693/250000)⟩, ⟨areaIndex (2,4,8),true,(343727/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(397111/1000000)⟩, ⟨areaIndex (0,3,9),true,(12551/40000)⟩, ⟨areaIndex (3,7,9),true,(99093/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(60841/500000)⟩, ⟨areaIndex (2,5,7),true,(59131/500000)⟩, ⟨areaIndex (5,7,8),true,(17151/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 0,[1, 55, 20],⟨areaIndex (1,2,3),true,(82183/200000)⟩⟩, .regular ⟨.polynomial 21,[56, 53, 1],⟨areaIndex (1,3,9),true,(156897/500000)⟩⟩,
   .regular ⟨.polynomial 11,[47, 21, 45, 59, 7, 57, 32],⟨areaIndex (4,7,8),true,(83427/500000)⟩⟩, .regular ⟨.polynomial 12,[13, 22, 46, 59, 7, 58, 33],⟨areaIndex (5,7,8),true,(93149/500000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 2, 39, 60, 20, 23, 32],⟨areaIndex (5,8,9),true,(65311/500000)⟩⟩, .regular ⟨.polynomial 13,[47, 6, 59, 25, 61, 50, 33],⟨areaIndex (2,5,7),true,(119703/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[78, 9, 72, 61, 76, 26, 35],⟨areaIndex (0,3,7),true,(32417/250000)⟩⟩, .regular ⟨.polynomial 18,[52, 50, 4],⟨areaIndex (2,4,8),true,(176427/500000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 51, 4],⟨areaIndex (2,5,8),true,(399001/1000000)⟩⟩, .regular ⟨.polynomial 23,[48, 46, 4],⟨areaIndex (3,5,9),true,(158311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 10, 70, 3, 82, 9, 68],⟨areaIndex (1,2,7),true,(77747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[35, 7, 54, 5, 58, 1, 48],⟨areaIndex (3,7,9),true,(64151/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(64151/500000)⟩, ⟨areaIndex (1,2,7),true,(77747/500000)⟩, ⟨areaIndex (3,5,9),true,(158311/500000)⟩,
   ⟨areaIndex (2,5,8),true,(399001/1000000)⟩, ⟨areaIndex (2,4,8),true,(176427/500000)⟩, ⟨areaIndex (0,3,7),true,(32417/250000)⟩,
   ⟨areaIndex (2,5,7),true,(119703/1000000)⟩, ⟨areaIndex (5,8,9),true,(65311/500000)⟩, ⟨areaIndex (5,7,8),true,(93149/500000)⟩,
   ⟨areaIndex (4,7,8),true,(83427/500000)⟩, ⟨areaIndex (1,3,9),true,(156897/500000)⟩, ⟨areaIndex (1,2,3),true,(82183/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[67, 64, 0],⟨areaIndex (1,3,9),true,(157151/500000)⟩⟩, .regular ⟨.polynomial 11,[58, 32, 56, 70, 5, 68, 43],⟨areaIndex (4,7,8),true,(168141/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 33, 57, 70, 5, 69, 44],⟨areaIndex (5,7,8),true,(94411/500000)⟩⟩, .regular ⟨.polynomial 22,[51, 2, 50, 71, 31, 34, 43],⟨areaIndex (5,8,9),true,(5227/40000)⟩⟩,
   .regular ⟨.polynomial 13,[58, 5, 70, 36, 72, 61, 44],⟨areaIndex (2,5,7),true,(24001/200000)⟩⟩, .regular ⟨.polynomial 18,[62, 60, 3],⟨areaIndex (2,4,8),true,(354141/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[57, 55, 2],⟨areaIndex (3,5,9),true,(12667/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[43, 4, 62, 2, 66, 0, 56],⟨areaIndex (3,7,9),true,(128311/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[75, 72, 0],⟨areaIndex (1,3,9),true,(314311/1000000)⟩⟩, .regular ⟨.polynomial 11,[66, 40, 64, 78, 3, 76, 51],⟨areaIndex (4,7,8),true,(84161/500000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 65, 0],⟨areaIndex (2,4,8),true,(177161/500000)⟩⟩, .regular ⟨.polynomial 11,[68, 42, 66, 80, 0, 78, 53],⟨areaIndex (4,7,8),true,(42087/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(42087/250000)⟩, ⟨areaIndex (2,4,8),true,(177161/500000)⟩, ⟨areaIndex (4,7,8),true,(84161/500000)⟩,
   ⟨areaIndex (1,3,9),true,(314311/1000000)⟩, ⟨areaIndex (3,7,9),true,(128311/1000000)⟩, ⟨areaIndex (3,5,9),true,(12667/40000)⟩,
   ⟨areaIndex (2,4,8),true,(354141/1000000)⟩, ⟨areaIndex (2,5,7),true,(24001/200000)⟩, ⟨areaIndex (5,8,9),true,(5227/40000)⟩,
   ⟨areaIndex (5,7,8),true,(94411/500000)⟩, ⟨areaIndex (4,7,8),true,(168141/1000000)⟩, ⟨areaIndex (1,3,9),true,(157151/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 18,[69, 67, 0],⟨areaIndex (2,4,8),true,(88587/250000)⟩⟩, .regular ⟨.polynomial 11,[70, 44, 68, 82, 0, 80, 55],⟨areaIndex (4,7,8),true,(5261/31250)⟩⟩,
   .regular ⟨.polynomial 18,[71, 69, 0],⟨areaIndex (2,4,8),true,(22147/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(22147/62500)⟩, ⟨areaIndex (4,7,8),true,(5261/31250)⟩, ⟨areaIndex (2,4,8),true,(88587/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(314311/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(22147/62500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhlStage1
