module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((131683/1000000),(153/500)), ((121589/1000000),(25933/50000)), ((420261/1000000),(822581/1000000)), ((133053/250000),(907/1000)), ((228403/1000000),(729991/1000000)), ((825683/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421297/1000000),(853571/1000000)), ((283747/1000000),(711779/1000000)), ((43653/250000),(297789/500000)), ((435163/1000000),(160807/200000)), ((850337/1000000),(1)), ((271881/1000000),(157/250))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(124079603773/200000000000)⟩, ⟨areaIndex (2,5,9),false,(210915727/250000000)⟩, ⟨areaIndex (2,4,9),false,(21882057/31250000)⟩,
   ⟨areaIndex (2,3,5),false,(960915727/1000000000)⟩, ⟨areaIndex (1,5,9),false,(238692223/250000000)⟩, ⟨areaIndex (1,4,9),false,(424685151433/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(729991/1000000)⟩, ⟨areaIndex (1,3,8),false,(6990657429/10000000000)⟩, ⟨areaIndex (1,3,5),false,(988692223/1000000000)⟩,
   ⟨areaIndex (0,8,9),false,(80983968353/125000000000)⟩, ⟨areaIndex (0,5,9),false,(868317/1000000)⟩, ⟨areaIndex (0,4,9),false,(418147678103/500000000000)⟩,
   ⟨areaIndex (0,3,4),false,(776834974813/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(285435541/500000000)⟩, ⟨areaIndex (0,2,4),false,(81038847103/100000000000)⟩,
   ⟨areaIndex (0,1,9),false,(11825213/25000000)⟩, ⟨areaIndex (0,1,4),false,(291663643/500000000)⟩, ⟨areaIndex (0,1,3),false,(30885733/50000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(118697156249/1000000000000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(519683/1000000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(170894678849/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(218402497263/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(90388113/250000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (124079603773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (210915727/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (21882057/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (960915727/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (238692223/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424685151433/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (729991/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (6990657429/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (988692223/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (80983968353/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (868317/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (418147678103/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (776834974813/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (285435541/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (81038847103/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (11825213/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (291663643/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (30885733/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (118697156249/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (519683/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (170894678849/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (218402497263/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (90388113/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,4,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 5 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 5 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 0 1 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 1 3 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 9 1 3 5 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 7 1 2 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 7 1 2 5 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 1 2 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 0 4 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 2 3 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,3,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation45 : Relation := .fan (0,1,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,8,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,5,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (2,5,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,4,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,3,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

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
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 49, 21],⟨areaIndex (0,4,7),false,(81287/125000)⟩⟩, .regular ⟨.polynomial 1,[12, 53, 49],⟨areaIndex (4,8,9),false,(58037/125000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 51, 21],⟨areaIndex (0,5,7),false,(682317/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 31, 22],⟨areaIndex (2,5,7),false,(657663/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 55, 67, 63, 18],⟨areaIndex (0,1,9),true,(69239/500000)⟩⟩, .regular ⟨.polynomial 5,[58, 53, 57, 55, 16],⟨areaIndex (0,5,8),true,(4671/40000)⟩⟩,
   .regular ⟨.polynomial 6,[71, 46, 68, 53, 21],⟨areaIndex (1,2,5),true,(30947/200000)⟩⟩, .regular ⟨.polynomial 7,[43, 37, 42, 39, 10],⟨areaIndex (2,7,9),true,(94169/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 53, 64, 54, 25],⟨areaIndex (3,5,7),true,(7309/40000)⟩⟩, .regular ⟨.polynomial 9,[61, 51, 60, 52, 25],⟨areaIndex (4,8,9),true,(1241/8000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 35, 61, 37, 22],⟨areaIndex (4,5,9),true,(97293/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 30, 61, 31, 8],⟨areaIndex (5,8,9),true,(27627/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(27627/250000)⟩, ⟨areaIndex (4,5,9),true,(97293/1000000)⟩, ⟨areaIndex (4,8,9),true,(1241/8000)⟩,
   ⟨areaIndex (3,5,7),true,(7309/40000)⟩, ⟨areaIndex (2,7,9),true,(94169/1000000)⟩, ⟨areaIndex (1,2,5),true,(30947/200000)⟩,
   ⟨areaIndex (0,5,8),true,(4671/40000)⟩, ⟨areaIndex (0,1,9),true,(69239/500000)⟩, ⟨areaIndex (2,5,7),false,(657663/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(682317/1000000)⟩, ⟨areaIndex (4,8,9),false,(58037/125000)⟩, ⟨areaIndex (0,4,7),false,(81287/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 0, 52, 43, 13],⟨areaIndex (1,5,8),true,(9677/100000)⟩⟩, .regular ⟨.polynomial 13,[50, 33, 44, 4, 9],⟨areaIndex (3,5,8),true,(123977/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 33, 44, 34, 10],⟨areaIndex (5,8,9),true,(111289/1000000)⟩⟩, .regular ⟨.polynomial 15,[67, 53, 63, 58, 13],⟨areaIndex (0,1,8),true,(111769/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 5, 66, 41, 27],⟨areaIndex (3,5,9),true,(54817/500000)⟩⟩, .regular ⟨.polynomial 17,[68, 35, 66, 7, 26],⟨areaIndex (4,7,9),true,(121889/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 36, 10, 3, 18],⟨areaIndex (5,7,9),true,(4837/40000)⟩⟩, .regular ⟨.polynomial 19,[39, 70, 37, 72, 0, 71, 18],⟨areaIndex (5,8,9),true,(66759/500000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 64, 38, 66, 0, 65, 27],⟨areaIndex (5,7,9),true,(6123/50000)⟩⟩, .regular ⟨.polynomial 21,[39, 82, 69, 55, 70, 54, 23],⟨areaIndex (0,7,8),true,(48713/500000)⟩⟩,
   .regular ⟨.polynomial 22,[86, 54, 67, 82, 78, 15, 25],⟨areaIndex (0,1,7),true,(366/3125)⟩⟩, .regular ⟨.polynomial 23,[68, 53, 47, 16, 67, 55, 26],⟨areaIndex (1,7,9),true,(21829/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(21829/200000)⟩, ⟨areaIndex (0,1,7),true,(366/3125)⟩, ⟨areaIndex (0,7,8),true,(48713/500000)⟩,
   ⟨areaIndex (5,7,9),true,(6123/50000)⟩, ⟨areaIndex (5,8,9),true,(66759/500000)⟩, ⟨areaIndex (5,7,9),true,(4837/40000)⟩,
   ⟨areaIndex (4,7,9),true,(121889/1000000)⟩, ⟨areaIndex (3,5,9),true,(54817/500000)⟩, ⟨areaIndex (0,1,8),true,(111769/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(111289/1000000)⟩, ⟨areaIndex (3,5,8),true,(123977/1000000)⟩, ⟨areaIndex (1,5,8),true,(9677/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 71, 65, 59, 69, 54, 32],⟨areaIndex (2,7,9),true,(108711/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 49, 55, 70, 72, 16, 29],⟨areaIndex (2,3,7),true,(10047/100000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 8, 66, 60, 73, 49, 27],⟨areaIndex (1,4,7),true,(109109/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 17, 57, 70, 74, 49, 31],⟨areaIndex (2,4,8),true,(50899/500000)⟩⟩,
   .regular ⟨.polynomial 28,[81, 46, 17, 6, 79, 48, 38],⟨areaIndex (4,7,8),true,(97959/1000000)⟩⟩, .regular ⟨.polynomial 29,[66, 47, 12, 58, 64, 49, 30],⟨areaIndex (3,7,8),true,(98839/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 82, 73],⟨areaIndex (0,1,4),true,(297769/1000000)⟩⟩, .regular ⟨.polynomial 31,[25, 9, 51],⟨areaIndex (0,5,7),true,(307201/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[42, 81, 11],⟨areaIndex (0,5,7),false,(652857/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 82, 51],⟨areaIndex (0,8,9),true,(141713/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 10, 16],⟨areaIndex (1,4,9),true,(340143/1000000)⟩⟩, .regular ⟨.polynomial 35,[22, 74, 55],⟨areaIndex (1,5,7),true,(28277/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(28277/100000)⟩, ⟨areaIndex (1,4,9),true,(340143/1000000)⟩, ⟨areaIndex (0,8,9),true,(141713/500000)⟩,
   ⟨areaIndex (0,5,7),false,(652857/1000000)⟩, ⟨areaIndex (0,5,7),true,(307201/1000000)⟩, ⟨areaIndex (0,1,4),true,(297769/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(98839/1000000)⟩, ⟨areaIndex (4,7,8),true,(97959/1000000)⟩, ⟨areaIndex (2,4,8),true,(50899/500000)⟩,
   ⟨areaIndex (1,4,7),true,(109109/1000000)⟩, ⟨areaIndex (2,3,7),true,(10047/100000)⟩, ⟨areaIndex (2,7,9),true,(108711/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[75, 12, 54],⟨areaIndex (1,8,9),true,(59029/200000)⟩⟩, .regular ⟨.polynomial 37,[11, 71, 63],⟨areaIndex (2,3,4),true,(28647/100000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 69, 60],⟨areaIndex (2,4,5),true,(143899/500000)⟩⟩, .regular ⟨.polynomial 39,[68, 14, 57],⟨areaIndex (2,8,9),true,(294711/1000000)⟩⟩,
   .support 40 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [94, 57] ⟨areaIndex (1,3,9),true,(27633/250000)⟩, .regular ⟨.polynomial 41,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 42,[4],⟨areaIndex (2,4,5),false,(71353/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[60, 88, 99, 20, 103, 36, 1],⟨areaIndex (2,5,7),false,(144429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[60, 87, 96, 28, 39, 55],⟨areaIndex (0,8,9),false,(547557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[61, 88, 97, 29, 60, 50],⟨areaIndex (1,8,9),false,(10218/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[62, 89, 98, 30, 97, 11],⟨areaIndex (4,8,9),true,(164873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[58, 0, 13, 99, 100, 97],⟨areaIndex (0,5,8),true,(117403/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(117403/1000000)⟩, ⟨areaIndex (4,8,9),true,(164873/1000000)⟩, ⟨areaIndex (1,8,9),false,(10218/15625)⟩,
   ⟨areaIndex (0,8,9),false,(547557/1000000)⟩, ⟨areaIndex (2,5,7),false,(144429/250000)⟩, ⟨areaIndex (2,4,5),false,(71353/100000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(27633/250000)⟩, ⟨areaIndex (2,8,9),true,(294711/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(143899/500000)⟩, ⟨areaIndex (2,3,4),true,(28647/100000)⟩, ⟨areaIndex (1,8,9),true,(59029/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[59, 1, 14, 100, 61, 50],⟨areaIndex (2,8,9),false,(74607/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[60, 2, 15, 101, 60],⟨areaIndex (4,8,9),false,(45987/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[17, 70, 28, 2, 101, 39, 32],⟨areaIndex (4,8,9),true,(186717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[61, 30, 100, 19, 116, 44, 98],⟨areaIndex (1,2,7),true,(24903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[62, 32, 18, 4, 117, 45, 99],⟨areaIndex (1,2,8),true,(2263/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[63, 33, 19, 5, 111, 80, 78],⟨areaIndex (3,4,8),true,(76/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[9, 72, 103, 32, 112, 0, 79],⟨areaIndex (3,4,7),true,(16181/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[10, 73, 104, 33, 106, 4],⟨areaIndex (4,7,9),true,(29917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[11, 74, 105, 34, 106, 36],⟨areaIndex (5,7,9),true,(2811/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[65, 48, 21, 102, 104, 92, 87],⟨areaIndex (2,7,9),true,(37383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[64, 80, 45, 101, 6, 92, 90],⟨areaIndex (2,7,8),true,(58769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[13, 77, 35, 98, 105, 45, 42],⟨areaIndex (3,5,7),true,(195131/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(195131/1000000)⟩, ⟨areaIndex (2,7,8),true,(58769/500000)⟩, ⟨areaIndex (2,7,9),true,(37383/250000)⟩,
   ⟨areaIndex (5,7,9),true,(2811/20000)⟩, ⟨areaIndex (4,7,9),true,(29917/200000)⟩, ⟨areaIndex (3,4,7),true,(16181/125000)⟩,
   ⟨areaIndex (3,4,8),true,(76/625)⟩, ⟨areaIndex (1,2,8),true,(2263/20000)⟩, ⟨areaIndex (1,2,7),true,(24903/250000)⟩,
   ⟨areaIndex (4,8,9),true,(186717/1000000)⟩, ⟨areaIndex (4,8,9),false,(45987/100000)⟩, ⟨areaIndex (2,8,9),false,(74607/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[17, 82, 91, 32, 125, 29, 122],⟨areaIndex (0,1,8),true,(119689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[63, 5, 3, 95, 8, 104, 24],⟨areaIndex (1,7,8),true,(15519/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[18, 82, 3, 93, 24, 89, 7],⟨areaIndex (3,4,8),true,(130011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[19, 83, 4, 94, 100, 3],⟨areaIndex (3,5,8),true,(143131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[20, 84, 5, 95, 94, 7],⟨areaIndex (5,8,9),true,(16793/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[66, 0, 25, 96, 58, 105],⟨areaIndex (1,5,8),true,(101141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[17, 84, 8, 7, 28, 3, 91],⟨areaIndex (3,4,7),true,(66209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[18, 85, 9, 8, 104, 3, 50],⟨areaIndex (3,5,7),true,(209079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[19, 86, 10, 9, 98, 3],⟨areaIndex (5,7,9),true,(70897/500000)⟩⟩, .regular ⟨.polynomial 43,[40, 87],⟨areaIndex (0,4,9),true,(697809/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 90],⟨areaIndex (2,3,5),true,(698689/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 123, 114],⟨areaIndex (0,1,4),true,(305689/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(305689/1000000)⟩, ⟨areaIndex (2,3,5),true,(698689/1000000)⟩, ⟨areaIndex (0,4,9),true,(697809/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(70897/500000)⟩, ⟨areaIndex (3,5,7),true,(209079/1000000)⟩, ⟨areaIndex (3,4,7),true,(66209/500000)⟩,
   ⟨areaIndex (1,5,8),true,(101141/1000000)⟩, ⟨areaIndex (5,8,9),true,(16793/125000)⟩, ⟨areaIndex (3,5,8),true,(143131/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(130011/1000000)⟩, ⟨areaIndex (1,7,8),true,(15519/125000)⟩, ⟨areaIndex (0,1,8),true,(119689/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[127, 124, 9],⟨areaIndex (0,3,4),true,(316011/1000000)⟩⟩, .regular ⟨.polynomial 0,[84, 122, 17],⟨areaIndex (0,4,7),false,(593711/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 50, 92],⟨areaIndex (1,8,9),true,(326297/1000000)⟩⟩, .regular ⟨.polynomial 48,[106, 16, 95],⟨areaIndex (2,5,7),true,(151769/500000)⟩⟩,
   .regular ⟨.polynomial 3,[77, 18, 7],⟨areaIndex (2,5,7),false,(552337/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 19, 95],⟨areaIndex (2,8,9),true,(36007/100000)⟩⟩,
   .regular ⟨.polynomial 4,[143, 8, 6, 137, 92],⟨areaIndex (0,1,9),true,(4517/31250)⟩⟩, .regular ⟨.polynomial 50,[40, 62, 109, 106, 37],⟨areaIndex (4,5,9),true,(105947/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[111, 11, 110, 100, 3],⟨areaIndex (5,8,9),true,(140727/1000000)⟩⟩, .regular ⟨.polynomial 15,[133, 6, 47, 124, 31],⟨areaIndex (0,1,8),true,(15413/125000)⟩⟩,
   .regular ⟨.polynomial 16,[136, 2, 132, 107, 93],⟨areaIndex (3,5,9),true,(112521/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 101, 132, 32, 38],⟨areaIndex (4,7,9),true,(18779/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(18779/125000)⟩, ⟨areaIndex (3,5,9),true,(112521/1000000)⟩, ⟨areaIndex (0,1,8),true,(15413/125000)⟩,
   ⟨areaIndex (5,8,9),true,(140727/1000000)⟩, ⟨areaIndex (4,5,9),true,(105947/1000000)⟩, ⟨areaIndex (0,1,9),true,(4517/31250)⟩,
   ⟨areaIndex (2,8,9),true,(36007/100000)⟩, ⟨areaIndex (2,5,7),false,(552337/1000000)⟩, ⟨areaIndex (2,5,7),true,(151769/500000)⟩,
   ⟨areaIndex (1,8,9),true,(326297/1000000)⟩, ⟨areaIndex (0,4,7),false,(593711/1000000)⟩, ⟨areaIndex (0,3,4),true,(316011/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[114, 102, 26, 3, 35],⟨areaIndex (5,7,9),true,(143393/1000000)⟩⟩, .regular ⟨.polynomial 19,[105, 15, 103, 138, 0, 137, 11],⟨areaIndex (5,8,9),true,(3759/25000)⟩⟩,
   .regular ⟨.polynomial 21,[104, 147, 52, 120, 135, 58, 88],⟨areaIndex (0,7,8),true,(49591/500000)⟩⟩, .regular ⟨.polynomial 23,[132, 117, 111, 80, 46, 11, 45],⟨areaIndex (1,7,9),true,(7751/62500)⟩⟩,
   .regular ⟨.polynomial 25,[81, 112, 118, 133, 135, 20, 92],⟨areaIndex (2,3,7),true,(103037/1000000)⟩⟩, .regular ⟨.polynomial 27,[82, 38, 119, 132, 136, 111, 93],⟨areaIndex (2,4,8),true,(53459/500000)⟩⟩,
   .regular ⟨.polynomial 28,[143, 108, 10, 3, 20, 110, 100],⟨areaIndex (4,7,8),true,(3111/31250)⟩⟩, .regular ⟨.polynomial 29,[20, 109, 8, 32, 126, 111, 92],⟨areaIndex (3,7,8),true,(102947/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[102, 141, 7],⟨areaIndex (0,5,7),false,(157981/250000)⟩⟩, .regular ⟨.polynomial 33,[6, 142, 111],⟨areaIndex (0,8,9),true,(142591/500000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 6, 112],⟨areaIndex (1,8,9),true,(21323/62500)⟩⟩, .regular ⟨.polynomial 37,[6, 129, 28],⟨areaIndex (2,3,4),true,(65691/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(65691/200000)⟩, ⟨areaIndex (1,8,9),true,(21323/62500)⟩, ⟨areaIndex (0,8,9),true,(142591/500000)⟩,
   ⟨areaIndex (0,5,7),false,(157981/250000)⟩, ⟨areaIndex (3,7,8),true,(102947/1000000)⟩, ⟨areaIndex (4,7,8),true,(3111/31250)⟩,
   ⟨areaIndex (2,4,8),true,(53459/500000)⟩, ⟨areaIndex (2,3,7),true,(103037/1000000)⟩, ⟨areaIndex (1,7,9),true,(7751/62500)⟩,
   ⟨areaIndex (0,7,8),true,(49591/500000)⟩, ⟨areaIndex (5,8,9),true,(3759/25000)⟩, ⟨areaIndex (5,7,9),true,(143393/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[6, 127, 118],⟨areaIndex (2,4,5),true,(146459/500000)⟩⟩, .regular ⟨.polynomial 51,[98, 39, 12],⟨areaIndex (2,5,7),false,(275369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[114, 141, 150, 16, 19, 109],⟨areaIndex (0,8,9),false,(54659/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[110, 48, 5, 151, 152, 149],⟨areaIndex (0,5,8),true,(29413/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[111, 49, 6, 152, 113, 102],⟨areaIndex (2,8,9),false,(593477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[8, 121, 14, 1, 28, 128, 34],⟨areaIndex (3,4,8),true,(133159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[9, 122, 15, 2, 32, 22, 18],⟨areaIndex (4,8,9),true,(12581/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[113, 17, 9, 3, 168, 96, 150],⟨areaIndex (1,2,8),true,(4531/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[5, 122, 153, 17, 31, 2, 129],⟨areaIndex (3,4,7),true,(137777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 123, 154, 18, 35, 2],⟨areaIndex (4,7,9),true,(76489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[112, 128, 40, 149, 54, 140, 30],⟨areaIndex (2,7,8),true,(15083/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[109, 1, 49, 141, 3, 150, 12],⟨areaIndex (1,7,8),true,(130389/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(130389/1000000)⟩, ⟨areaIndex (2,7,8),true,(15083/125000)⟩, ⟨areaIndex (4,7,9),true,(76489/500000)⟩,
   ⟨areaIndex (3,4,7),true,(137777/1000000)⟩, ⟨areaIndex (1,2,8),true,(4531/40000)⟩, ⟨areaIndex (4,8,9),true,(12581/62500)⟩,
   ⟨areaIndex (3,4,8),true,(133159/1000000)⟩, ⟨areaIndex (2,8,9),false,(593477/1000000)⟩, ⟨areaIndex (0,5,8),true,(29413/250000)⟩,
   ⟨areaIndex (0,8,9),false,(54659/100000)⟩, ⟨areaIndex (2,5,7),false,(275369/500000)⟩, ⟨areaIndex (2,4,5),true,(146459/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 128, 1, 139, 12, 135, 3],⟨areaIndex (3,4,8),true,(140321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 129, 2, 140, 38, 41],⟨areaIndex (3,5,8),true,(153289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[111, 24, 32, 141, 103, 150],⟨areaIndex (1,5,8),true,(104079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 129, 53, 4, 15, 2, 136],⟨areaIndex (3,4,7),true,(141819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[11, 130, 54, 5, 41, 2, 29],⟨areaIndex (3,5,7),true,(214647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[12, 131, 55, 6, 143, 27],⟨areaIndex (5,7,9),true,(36659/250000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 132],⟨areaIndex (0,4,9),true,(349701/500000)⟩⟩, .regular ⟨.polynomial 44,[23, 135],⟨areaIndex (2,3,5),true,(702797/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[127, 165, 10],⟨areaIndex (0,4,7),false,(295159/500000)⟩⟩, .regular ⟨.polynomial 1,[128, 169, 14],⟨areaIndex (0,8,9),false,(271/500)⟩⟩,
   .regular ⟨.polynomial 2,[128, 167, 4],⟨areaIndex (0,5,7),false,(628681/1000000)⟩⟩, .regular ⟨.polynomial 48,[150, 12, 139],⟨areaIndex (2,5,7),true,(38333/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(38333/125000)⟩, ⟨areaIndex (0,5,7),false,(628681/1000000)⟩, ⟨areaIndex (0,8,9),false,(271/500)⟩,
   ⟨areaIndex (0,4,7),false,(295159/500000)⟩, ⟨areaIndex (2,3,5),true,(702797/1000000)⟩, ⟨areaIndex (0,4,9),true,(349701/500000)⟩,
   ⟨areaIndex (5,7,9),true,(36659/250000)⟩, ⟨areaIndex (3,5,7),true,(214647/1000000)⟩, ⟨areaIndex (3,4,7),true,(141819/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(104079/1000000)⟩, ⟨areaIndex (3,5,8),true,(153289/1000000)⟩, ⟨areaIndex (3,4,8),true,(140321/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 3,[121, 62, 6],⟨areaIndex (2,5,7),false,(109499/200000)⟩⟩, .regular ⟨.polynomial 49,[14, 63, 139],⟨areaIndex (2,8,9),true,(90799/250000)⟩⟩,
   .regular ⟨.polynomial 50,[25, 39, 152, 149, 80],⟨areaIndex (4,5,9),true,(53749/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 143, 154, 10, 2],⟨areaIndex (3,5,8),true,(155841/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[178, 1, 174, 149, 135],⟨areaIndex (3,5,9),true,(56519/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 143, 174, 22, 7],⟨areaIndex (4,7,9),true,(154547/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[146, 11, 144, 179, 12, 178, 9],⟨areaIndex (5,8,9),true,(75993/500000)⟩⟩, .regular ⟨.polynomial 21,[145, 188, 33, 161, 176, 37, 129],⟨areaIndex (0,7,8),true,(20019/200000)⟩⟩,
   .regular ⟨.polynomial 23,[173, 158, 152, 121, 87, 8, 86],⟨areaIndex (1,7,9),true,(124397/1000000)⟩⟩, .regular ⟨.polynomial 25,[122, 153, 159, 174, 176, 16, 133],⟨areaIndex (2,3,7),true,(103579/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[123, 27, 160, 173, 177, 152, 134],⟨areaIndex (2,4,8),true,(109281/1000000)⟩⟩, .regular ⟨.polynomial 28,[184, 149, 8, 3, 16, 151, 141],⟨areaIndex (4,7,8),true,(100013/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(100013/1000000)⟩, ⟨areaIndex (2,4,8),true,(109281/1000000)⟩, ⟨areaIndex (2,3,7),true,(103579/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(124397/1000000)⟩, ⟨areaIndex (0,7,8),true,(20019/200000)⟩, ⟨areaIndex (5,8,9),true,(75993/500000)⟩,
   ⟨areaIndex (4,7,9),true,(154547/1000000)⟩, ⟨areaIndex (3,5,9),true,(56519/500000)⟩, ⟨areaIndex (3,5,8),true,(155841/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(53749/500000)⟩, ⟨areaIndex (2,8,9),true,(90799/250000)⟩, ⟨areaIndex (2,5,7),false,(109499/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[16, 150, 7, 25, 167, 152, 133],⟨areaIndex (3,7,8),true,(10389/100000)⟩⟩, .regular ⟨.polynomial 33,[5, 182, 151],⟨areaIndex (0,8,9),true,(57219/200000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 5, 152],⟨areaIndex (1,8,9),true,(173893/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 169, 23],⟨areaIndex (2,3,4),true,(169199/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 167, 158],⟨areaIndex (2,4,5),true,(295281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[148, 34, 3, 189, 190, 187],⟨areaIndex (0,5,8),true,(58891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[149, 35, 4, 190, 151, 140],⟨areaIndex (2,8,9),false,(295611/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[20, 159, 11, 1, 24, 16, 13],⟨areaIndex (4,8,9),true,(6371/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[150, 13, 6, 2, 205, 133, 187],⟨areaIndex (1,2,8),true,(5667/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[23, 159, 190, 13, 26, 1],⟨areaIndex (4,7,9),true,(154989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[148, 164, 31, 185, 90, 176, 22],⟨areaIndex (2,7,8),true,(60531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[145, 1, 85, 177, 2, 186, 8],⟨areaIndex (1,7,8),true,(131341/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(131341/1000000)⟩, ⟨areaIndex (2,7,8),true,(60531/500000)⟩, ⟨areaIndex (4,7,9),true,(154989/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(5667/50000)⟩, ⟨areaIndex (4,8,9),true,(6371/31250)⟩, ⟨areaIndex (2,8,9),false,(295611/500000)⟩,
   ⟨areaIndex (0,5,8),true,(58891/500000)⟩, ⟨areaIndex (2,4,5),true,(295281/1000000)⟩, ⟨areaIndex (2,3,4),true,(169199/500000)⟩,
   ⟨areaIndex (1,8,9),true,(173893/500000)⟩, ⟨areaIndex (0,8,9),true,(57219/200000)⟩, ⟨areaIndex (3,7,8),true,(10389/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[23, 164, 1, 175, 8, 171, 32],⟨areaIndex (3,4,8),true,(142977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[146, 18, 23, 176, 138, 185],⟨areaIndex (1,5,8),true,(104377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 164, 88, 3, 10, 1, 171],⟨areaIndex (3,4,7),true,(144241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[8, 165, 89, 4, 31, 23, 22],⟨areaIndex (3,5,7),true,(216633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[9, 166, 90, 5, 178, 21],⟨areaIndex (5,7,9),true,(147607/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 167],⟨areaIndex (0,4,9),true,(699863/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 170],⟨areaIndex (2,3,5),true,(35187/50000)⟩⟩, .regular ⟨.polynomial 0,[162, 200, 9],⟨areaIndex (0,4,7),false,(588307/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[163, 204, 12],⟨areaIndex (0,8,9),false,(16857/31250)⟩⟩, .regular ⟨.polynomial 2,[163, 202, 4],⟨areaIndex (0,5,7),false,(62771/100000)⟩⟩,
   .regular ⟨.polynomial 48,[185, 11, 174],⟨areaIndex (2,5,7),true,(153531/500000)⟩⟩, .regular ⟨.polynomial 3,[156, 97, 6],⟨areaIndex (2,5,7),false,(136631/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(136631/250000)⟩, ⟨areaIndex (2,5,7),true,(153531/500000)⟩, ⟨areaIndex (0,5,7),false,(62771/100000)⟩,
   ⟨areaIndex (0,8,9),false,(16857/31250)⟩, ⟨areaIndex (0,4,7),false,(588307/1000000)⟩, ⟨areaIndex (2,3,5),true,(35187/50000)⟩,
   ⟨areaIndex (0,4,9),true,(699863/1000000)⟩, ⟨areaIndex (5,7,9),true,(147607/1000000)⟩, ⟨areaIndex (3,5,7),true,(216633/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(144241/1000000)⟩, ⟨areaIndex (1,5,8),true,(104377/1000000)⟩, ⟨areaIndex (3,4,8),true,(142977/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[13, 98, 174],⟨areaIndex (2,8,9),true,(181797/500000)⟩⟩, .regular ⟨.polynomial 50,[20, 32, 187, 184, 115],⟨areaIndex (4,5,9),true,(2699/25000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 178, 189, 10, 2],⟨areaIndex (3,5,8),true,(19577/125000)⟩⟩, .regular ⟨.polynomial 16,[213, 1, 209, 184, 170],⟨areaIndex (3,5,9),true,(113193/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 178, 209, 20, 7],⟨areaIndex (4,7,9),true,(155809/1000000)⟩⟩, .regular ⟨.polynomial 19,[181, 11, 179, 214, 12, 213, 9],⟨areaIndex (5,8,9),true,(38183/250000)⟩⟩,
   .regular ⟨.polynomial 21,[180, 223, 28, 196, 211, 31, 164],⟨areaIndex (0,7,8),true,(10053/100000)⟩⟩, .regular ⟨.polynomial 23,[208, 193, 187, 156, 122, 8, 121],⟨areaIndex (1,7,9),true,(62223/500000)⟩⟩,
   .regular ⟨.polynomial 25,[157, 188, 194, 209, 211, 16, 168],⟨areaIndex (2,3,7),true,(25943/250000)⟩⟩, .regular ⟨.polynomial 27,[158, 25, 195, 208, 212, 187, 169],⟨areaIndex (2,4,8),true,(54849/500000)⟩⟩,
   .regular ⟨.polynomial 28,[219, 184, 8, 3, 16, 186, 176],⟨areaIndex (4,7,8),true,(100169/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 185, 7, 24, 202, 187, 168],⟨areaIndex (3,7,8),true,(10407/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(10407/100000)⟩, ⟨areaIndex (4,7,8),true,(100169/1000000)⟩, ⟨areaIndex (2,4,8),true,(54849/500000)⟩,
   ⟨areaIndex (2,3,7),true,(25943/250000)⟩, ⟨areaIndex (1,7,9),true,(62223/500000)⟩, ⟨areaIndex (0,7,8),true,(10053/100000)⟩,
   ⟨areaIndex (5,8,9),true,(38183/250000)⟩, ⟨areaIndex (4,7,9),true,(155809/1000000)⟩, ⟨areaIndex (3,5,9),true,(113193/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(19577/125000)⟩, ⟨areaIndex (4,5,9),true,(2699/25000)⟩, ⟨areaIndex (2,8,9),true,(181797/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[5, 217, 186],⟨areaIndex (0,8,9),true,(28653/100000)⟩⟩, .regular ⟨.polynomial 36,[25, 5, 187],⟨areaIndex (1,8,9),true,(348787/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 204, 23],⟨areaIndex (2,3,4),true,(341013/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 202, 193],⟨areaIndex (2,4,5),true,(147849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[183, 32, 3, 224, 225, 222],⟨areaIndex (0,5,8),true,(117843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[184, 33, 4, 225, 186, 175],⟨areaIndex (2,8,9),false,(73853/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[20, 194, 11, 1, 24, 16, 13],⟨areaIndex (4,8,9),true,(204637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[185, 13, 6, 2, 240, 168, 222],⟨areaIndex (1,2,8),true,(113371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[23, 194, 225, 13, 26, 1],⟨areaIndex (4,7,9),true,(155941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[183, 199, 31, 220, 125, 211, 22],⟨areaIndex (2,7,8),true,(121113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[180, 1, 120, 212, 2, 221, 8],⟨areaIndex (1,7,8),true,(32877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[23, 199, 1, 210, 8, 206, 32],⟨areaIndex (3,4,8),true,(71961/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(71961/500000)⟩, ⟨areaIndex (1,7,8),true,(32877/250000)⟩, ⟨areaIndex (2,7,8),true,(121113/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(155941/1000000)⟩, ⟨areaIndex (1,2,8),true,(113371/1000000)⟩, ⟨areaIndex (4,8,9),true,(204637/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(73853/125000)⟩, ⟨areaIndex (0,5,8),true,(117843/1000000)⟩, ⟨areaIndex (2,4,5),true,(147849/500000)⟩,
   ⟨areaIndex (2,3,4),true,(341013/1000000)⟩, ⟨areaIndex (1,8,9),true,(348787/1000000)⟩, ⟨areaIndex (0,8,9),true,(28653/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[181, 18, 23, 211, 173, 220],⟨areaIndex (1,5,8),true,(52257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 199, 123, 3, 10, 1, 206],⟨areaIndex (3,4,7),true,(72463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[8, 200, 124, 4, 31, 23, 22],⟨areaIndex (3,5,7),true,(217139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[9, 201, 125, 5, 213, 21],⟨areaIndex (5,7,9),true,(29579/200000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 202],⟨areaIndex (0,4,9),true,(700019/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 205],⟨areaIndex (2,3,5),true,(8799/12500)⟩⟩,
   .regular ⟨.polynomial 0,[197, 235, 9],⟨areaIndex (0,4,7),false,(117471/200000)⟩⟩, .regular ⟨.polynomial 1,[198, 239, 12],⟨areaIndex (0,8,9),false,(538659/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[198, 237, 4],⟨areaIndex (0,5,7),false,(313711/500000)⟩⟩, .regular ⟨.polynomial 48,[220, 11, 209],⟨areaIndex (2,5,7),true,(307113/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[191, 132, 6],⟨areaIndex (2,5,7),false,(136559/250000)⟩⟩, .regular ⟨.polynomial 50,[19, 31, 221, 218, 149],⟨areaIndex (4,5,9),true,(54031/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(54031/500000)⟩, ⟨areaIndex (2,5,7),false,(136559/250000)⟩, ⟨areaIndex (2,5,7),true,(307113/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(313711/500000)⟩, ⟨areaIndex (0,8,9),false,(538659/1000000)⟩, ⟨areaIndex (0,4,7),false,(117471/200000)⟩,
   ⟨areaIndex (2,3,5),true,(8799/12500)⟩, ⟨areaIndex (0,4,9),true,(700019/1000000)⟩, ⟨areaIndex (5,7,9),true,(29579/200000)⟩,
   ⟨areaIndex (3,5,7),true,(217139/1000000)⟩, ⟨areaIndex (3,4,7),true,(72463/500000)⟩, ⟨areaIndex (1,5,8),true,(52257/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[6, 212, 223, 9, 1],⟨areaIndex (3,5,8),true,(31363/200000)⟩⟩, .regular ⟨.polynomial 16,[247, 1, 243, 218, 204],⟨areaIndex (3,5,9),true,(113227/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 212, 243, 19, 6],⟨areaIndex (4,7,9),true,(156189/1000000)⟩⟩, .regular ⟨.polynomial 19,[215, 10, 213, 248, 11, 247, 8],⟨areaIndex (5,8,9),true,(3061/20000)⟩⟩,
   .regular ⟨.polynomial 21,[214, 257, 27, 230, 245, 30, 198],⟨areaIndex (0,7,8),true,(25161/250000)⟩⟩, .regular ⟨.polynomial 23,[242, 227, 221, 190, 156, 7, 155],⟨areaIndex (1,7,9),true,(31113/250000)⟩⟩,
   .regular ⟨.polynomial 25,[191, 222, 228, 243, 245, 15, 202],⟨areaIndex (2,3,7),true,(51911/500000)⟩⟩, .regular ⟨.polynomial 27,[192, 24, 229, 242, 246, 221, 203],⟨areaIndex (2,4,8),true,(54911/500000)⟩⟩,
   .regular ⟨.polynomial 28,[253, 218, 8, 3, 15, 220, 210],⟨areaIndex (4,7,8),true,(25053/250000)⟩⟩, .regular ⟨.polynomial 29,[15, 219, 7, 23, 236, 221, 202],⟨areaIndex (3,7,8),true,(104101/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 251, 220],⟨areaIndex (0,8,9),true,(71661/250000)⟩⟩, .regular ⟨.polynomial 36,[24, 5, 221],⟨areaIndex (1,8,9),true,(2181/6250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(2181/6250)⟩, ⟨areaIndex (0,8,9),true,(71661/250000)⟩, ⟨areaIndex (3,7,8),true,(104101/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25053/250000)⟩, ⟨areaIndex (2,4,8),true,(54911/500000)⟩, ⟨areaIndex (2,3,7),true,(51911/500000)⟩,
   ⟨areaIndex (1,7,9),true,(31113/250000)⟩, ⟨areaIndex (0,7,8),true,(25161/250000)⟩, ⟨areaIndex (5,8,9),true,(3061/20000)⟩,
   ⟨areaIndex (4,7,9),true,(156189/1000000)⟩, ⟨areaIndex (3,5,9),true,(113227/1000000)⟩, ⟨areaIndex (3,5,8),true,(31363/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[5, 238, 22],⟨areaIndex (2,3,4),true,(85437/250000)⟩⟩, .regular ⟨.polynomial 38,[5, 236, 227],⟨areaIndex (2,4,5),true,(147911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[217, 31, 3, 258, 259, 256],⟨areaIndex (0,5,8),true,(5893/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[218, 32, 4, 259, 220, 209],⟨areaIndex (2,8,9),false,(118141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[19, 228, 11, 1, 23, 16, 13],⟨areaIndex (4,8,9),true,(40969/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[219, 13, 6, 2, 274, 202, 256],⟨areaIndex (1,2,8),true,(113379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[22, 228, 259, 13, 25, 1],⟨areaIndex (4,7,9),true,(6249/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[217, 233, 30, 254, 159, 245, 21],⟨areaIndex (2,7,8),true,(757/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[214, 1, 154, 246, 2, 255, 8],⟨areaIndex (1,7,8),true,(131541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[22, 233, 1, 244, 8, 240, 31],⟨areaIndex (3,4,8),true,(144191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 232, 156, 2, 9, 0, 239],⟨areaIndex (3,4,7),true,(145121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[7, 233, 157, 3, 29, 22, 21],⟨areaIndex (3,5,7),true,(217259/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(217259/1000000)⟩, ⟨areaIndex (3,4,7),true,(145121/1000000)⟩, ⟨areaIndex (3,4,8),true,(144191/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(131541/1000000)⟩, ⟨areaIndex (2,7,8),true,(757/6250)⟩, ⟨areaIndex (4,7,9),true,(6249/40000)⟩,
   ⟨areaIndex (1,2,8),true,(113379/1000000)⟩, ⟨areaIndex (4,8,9),true,(40969/200000)⟩, ⟨areaIndex (2,8,9),false,(118141/200000)⟩,
   ⟨areaIndex (0,5,8),true,(5893/50000)⟩, ⟨areaIndex (2,4,5),true,(147911/500000)⟩, ⟨areaIndex (2,3,4),true,(85437/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[8, 234, 158, 4, 246, 20],⟨areaIndex (5,7,9),true,(29601/200000)⟩⟩, .regular ⟨.polynomial 43,[16, 235],⟨areaIndex (0,4,9),true,(350031/500000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 238],⟨areaIndex (2,3,5),true,(703951/1000000)⟩⟩, .regular ⟨.polynomial 0,[230, 268, 8],⟨areaIndex (0,4,7),false,(587071/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[231, 272, 11],⟨areaIndex (0,8,9),false,(538451/1000000)⟩⟩, .regular ⟨.polynomial 2,[231, 270, 4],⟨areaIndex (0,5,7),false,(39207/62500)⟩⟩,
   .regular ⟨.polynomial 48,[253, 10, 242],⟨areaIndex (2,5,7),true,(3839/12500)⟩⟩, .regular ⟨.polynomial 3,[224, 165, 6],⟨areaIndex (2,5,7),false,(273063/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 166, 242],⟨areaIndex (2,8,9),true,(90913/250000)⟩⟩, .regular ⟨.polynomial 50,[19, 31, 255, 252, 183],⟨areaIndex (4,5,9),true,(108089/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 246, 257, 10, 2],⟨areaIndex (3,5,8),true,(156873/1000000)⟩⟩, .regular ⟨.polynomial 16,[281, 1, 277, 252, 238],⟨areaIndex (3,5,9),true,(28309/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(28309/250000)⟩, ⟨areaIndex (3,5,8),true,(156873/1000000)⟩, ⟨areaIndex (4,5,9),true,(108089/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(90913/250000)⟩, ⟨areaIndex (2,5,7),false,(273063/500000)⟩, ⟨areaIndex (2,5,7),true,(3839/12500)⟩,
   ⟨areaIndex (0,5,7),false,(39207/62500)⟩, ⟨areaIndex (0,8,9),false,(538451/1000000)⟩, ⟨areaIndex (0,4,7),false,(587071/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(703951/1000000)⟩, ⟨areaIndex (0,4,9),true,(350031/500000)⟩, ⟨areaIndex (5,7,9),true,(29601/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[10, 246, 277, 19, 7],⟨areaIndex (4,7,9),true,(156293/1000000)⟩⟩, .regular ⟨.polynomial 19,[249, 11, 247, 282, 12, 281, 9],⟨areaIndex (5,8,9),true,(38287/250000)⟩⟩,
   .regular ⟨.polynomial 21,[248, 291, 27, 264, 279, 30, 232],⟨areaIndex (0,7,8),true,(4027/40000)⟩⟩, .regular ⟨.polynomial 23,[276, 261, 255, 224, 190, 8, 189],⟨areaIndex (1,7,9),true,(124453/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[225, 256, 262, 277, 279, 16, 236],⟨areaIndex (2,3,7),true,(103833/1000000)⟩⟩, .regular ⟨.polynomial 27,[226, 24, 263, 276, 280, 255, 237],⟨areaIndex (2,4,8),true,(3433/31250)⟩⟩,
   .regular ⟨.polynomial 28,[287, 252, 8, 3, 16, 254, 244],⟨areaIndex (4,7,8),true,(1566/15625)⟩⟩, .regular ⟨.polynomial 29,[16, 253, 7, 23, 270, 255, 236],⟨areaIndex (3,7,8),true,(104107/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 285, 254],⟨areaIndex (0,8,9),true,(11467/40000)⟩⟩, .regular ⟨.polynomial 36,[24, 5, 255],⟨areaIndex (1,8,9),true,(174497/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 272, 23],⟨areaIndex (2,3,4),true,(170977/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 270, 261],⟨areaIndex (2,4,5),true,(18491/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(18491/62500)⟩, ⟨areaIndex (2,3,4),true,(170977/500000)⟩, ⟨areaIndex (1,8,9),true,(174497/500000)⟩,
   ⟨areaIndex (0,8,9),true,(11467/40000)⟩, ⟨areaIndex (3,7,8),true,(104107/1000000)⟩, ⟨areaIndex (4,7,8),true,(1566/15625)⟩,
   ⟨areaIndex (2,4,8),true,(3433/31250)⟩, ⟨areaIndex (2,3,7),true,(103833/1000000)⟩, ⟨areaIndex (1,7,9),true,(124453/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(4027/40000)⟩, ⟨areaIndex (5,8,9),true,(38287/250000)⟩, ⟨areaIndex (4,7,9),true,(156293/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[251, 31, 3, 292, 293, 290],⟨areaIndex (0,5,8),true,(14733/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[252, 32, 4, 293, 254, 243],⟨areaIndex (2,8,9),false,(590673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[20, 262, 11, 1, 24, 16, 13],⟨areaIndex (4,8,9),true,(102453/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[253, 13, 6, 2, 308, 236, 290],⟨areaIndex (1,2,8),true,(113381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[23, 262, 293, 13, 26, 1],⟨areaIndex (4,7,9),true,(156303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[247, 0, 187, 279, 1, 288, 7],⟨areaIndex (1,7,8),true,(131549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[22, 266, 34, 277, 7, 273, 31],⟨areaIndex (3,4,8),true,(14427/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 265, 189, 35, 8, 0, 272],⟨areaIndex (3,4,7),true,(18147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[6, 266, 190, 36, 29, 21, 20],⟨areaIndex (3,5,7),true,(217289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[7, 267, 191, 37, 279, 19],⟨areaIndex (5,7,9),true,(74019/500000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 268],⟨areaIndex (0,4,9),true,(350037/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 271],⟨areaIndex (2,3,5),true,(703957/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(703957/1000000)⟩, ⟨areaIndex (0,4,9),true,(350037/500000)⟩, ⟨areaIndex (5,7,9),true,(74019/500000)⟩,
   ⟨areaIndex (3,5,7),true,(217289/1000000)⟩, ⟨areaIndex (3,4,7),true,(18147/125000)⟩, ⟨areaIndex (3,4,8),true,(14427/100000)⟩,
   ⟨areaIndex (1,7,8),true,(131549/1000000)⟩, ⟨areaIndex (4,7,9),true,(156303/1000000)⟩, ⟨areaIndex (1,2,8),true,(113381/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(102453/500000)⟩, ⟨areaIndex (2,8,9),false,(590673/1000000)⟩, ⟨areaIndex (0,5,8),true,(14733/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 0,[263, 301, 7],⟨areaIndex (0,4,7),false,(586993/1000000)⟩⟩, .regular ⟨.polynomial 1,[264, 305, 10],⟨areaIndex (0,8,9),false,(53839/100000)⟩⟩,
   .regular ⟨.polynomial 2,[264, 303, 4],⟨areaIndex (0,5,7),false,(627279/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 23, 273],⟨areaIndex (1,8,9),true,(174501/500000)⟩⟩,
   .regular ⟨.polynomial 3,[257, 198, 6],⟨areaIndex (2,5,7),false,(546093/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 29, 287, 284, 215],⟨areaIndex (4,5,9),true,(1689/15625)⟩⟩,
   .regular ⟨.polynomial 13,[6, 278, 289, 9, 1],⟨areaIndex (3,5,8),true,(19611/125000)⟩⟩, .regular ⟨.polynomial 16,[313, 1, 309, 284, 270],⟨areaIndex (3,5,9),true,(56619/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 278, 309, 17, 6],⟨areaIndex (4,7,9),true,(156323/1000000)⟩⟩, .regular ⟨.polynomial 19,[281, 10, 279, 314, 11, 313, 8],⟨areaIndex (5,8,9),true,(19147/125000)⟩⟩,
   .regular ⟨.polynomial 21,[280, 323, 25, 296, 311, 28, 264],⟨areaIndex (0,7,8),true,(25171/250000)⟩⟩, .regular ⟨.polynomial 25,[256, 287, 293, 308, 310, 14, 267],⟨areaIndex (2,3,7),true,(25959/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(25959/250000)⟩, ⟨areaIndex (0,7,8),true,(25171/250000)⟩, ⟨areaIndex (5,8,9),true,(19147/125000)⟩,
   ⟨areaIndex (4,7,9),true,(156323/1000000)⟩, ⟨areaIndex (3,5,9),true,(56619/500000)⟩, ⟨areaIndex (3,5,8),true,(19611/125000)⟩,
   ⟨areaIndex (4,5,9),true,(1689/15625)⟩, ⟨areaIndex (2,5,7),false,(546093/1000000)⟩, ⟨areaIndex (1,8,9),true,(174501/500000)⟩,
   ⟨areaIndex (0,5,7),false,(627279/1000000)⟩, ⟨areaIndex (0,8,9),false,(53839/100000)⟩, ⟨areaIndex (0,4,7),false,(586993/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[257, 21, 294, 307, 311, 286, 268],⟨areaIndex (2,4,8),true,(54933/500000)⟩⟩, .regular ⟨.polynomial 28,[318, 283, 7, 2, 14, 285, 275],⟨areaIndex (4,7,8),true,(100227/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 315, 284],⟨areaIndex (0,8,9),true,(71671/250000)⟩⟩, .regular ⟨.polynomial 37,[3, 301, 19],⟨areaIndex (2,3,4),true,(85503/250000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 299, 290],⟨areaIndex (2,4,5),true,(147933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[280, 26, 2, 321, 322, 319],⟨areaIndex (0,5,8),true,(23573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[281, 27, 3, 322, 283, 272],⟨areaIndex (2,8,9),false,(73833/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[16, 291, 8, 1, 20, 13, 10],⟨areaIndex (4,8,9),true,(51231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[282, 10, 5, 2, 337, 265, 319],⟨areaIndex (1,2,8),true,(56691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[19, 291, 322, 10, 22, 1],⟨areaIndex (4,7,9),true,(78163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[276, 0, 216, 308, 1, 317, 18],⟨areaIndex (1,7,8),true,(131551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[18, 295, 63, 306, 7, 302, 27],⟨areaIndex (3,4,8),true,(36073/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(36073/250000)⟩, ⟨areaIndex (1,7,8),true,(131551/1000000)⟩, ⟨areaIndex (4,7,9),true,(78163/500000)⟩,
   ⟨areaIndex (1,2,8),true,(56691/500000)⟩, ⟨areaIndex (4,8,9),true,(51231/250000)⟩, ⟨areaIndex (2,8,9),false,(73833/125000)⟩,
   ⟨areaIndex (0,5,8),true,(23573/200000)⟩, ⟨areaIndex (2,4,5),true,(147933/500000)⟩, ⟨areaIndex (2,3,4),true,(85503/250000)⟩,
   ⟨areaIndex (0,8,9),true,(71671/250000)⟩, ⟨areaIndex (4,7,8),true,(100227/1000000)⟩, ⟨areaIndex (2,4,8),true,(54933/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 294, 218, 64, 8, 0, 301],⟨areaIndex (3,4,7),true,(145191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[6, 295, 219, 65, 25, 18, 17],⟨areaIndex (3,5,7),true,(217297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[7, 296, 220, 66, 308, 16],⟨areaIndex (5,7,9),true,(9253/62500)⟩⟩, .regular ⟨.polynomial 43,[13, 297],⟨areaIndex (0,4,9),true,(700077/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[291, 329, 6],⟨areaIndex (0,4,7),false,(58697/100000)⟩⟩, .regular ⟨.polynomial 1,[292, 333, 9],⟨areaIndex (0,8,9),false,(134593/250000)⟩⟩,
   .regular ⟨.polynomial 2,[292, 331, 3],⟨areaIndex (0,5,7),false,(627269/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 51, 301],⟨areaIndex (1,8,9),true,(87251/250000)⟩⟩,
   .regular ⟨.polynomial 3,[285, 226, 5],⟨areaIndex (2,5,7),false,(546083/1000000)⟩⟩, .regular ⟨.polynomial 50,[16, 25, 315, 312, 243],⟨areaIndex (4,5,9),true,(54049/500000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 304, 335, 14, 4],⟨areaIndex (4,7,9),true,(39083/250000)⟩⟩, .regular ⟨.polynomial 19,[307, 7, 305, 340, 8, 339, 6],⟨areaIndex (5,8,9),true,(4787/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(4787/31250)⟩, ⟨areaIndex (4,7,9),true,(39083/250000)⟩, ⟨areaIndex (4,5,9),true,(54049/500000)⟩,
   ⟨areaIndex (2,5,7),false,(546083/1000000)⟩, ⟨areaIndex (1,8,9),true,(87251/250000)⟩, ⟨areaIndex (0,5,7),false,(627269/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(134593/250000)⟩, ⟨areaIndex (0,4,7),false,(58697/100000)⟩, ⟨areaIndex (0,4,9),true,(700077/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(9253/62500)⟩, ⟨areaIndex (3,5,7),true,(217297/1000000)⟩, ⟨areaIndex (3,4,7),true,(145191/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[306, 349, 21, 322, 337, 23, 290],⟨areaIndex (0,7,8),true,(50343/500000)⟩⟩, .regular ⟨.polynomial 25,[282, 313, 319, 334, 336, 11, 293],⟨areaIndex (2,3,7),true,(103837/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[283, 18, 320, 333, 337, 312, 294],⟨areaIndex (2,4,8),true,(109869/1000000)⟩⟩, .regular ⟨.polynomial 28,[344, 309, 5, 2, 11, 311, 301],⟨areaIndex (4,7,8),true,(25057/250000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 341, 310],⟨areaIndex (0,8,9),true,(143343/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 327, 16],⟨areaIndex (2,3,4),true,(85507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[305, 22, 1, 346, 347, 344],⟨areaIndex (0,5,8),true,(58933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[306, 23, 2, 347, 308, 297],⟨areaIndex (2,8,9),false,(590661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[307, 24, 3, 348, 307],⟨areaIndex (4,8,9),false,(45661/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[14, 317, 8, 2, 17, 11, 10],⟨areaIndex (4,8,9),true,(204929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[16, 316, 347, 9, 18, 0],⟨areaIndex (4,7,9),true,(156333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 319, 87, 330, 5, 326, 22],⟨areaIndex (3,4,8),true,(72149/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(72149/500000)⟩, ⟨areaIndex (4,7,9),true,(156333/1000000)⟩, ⟨areaIndex (4,8,9),true,(204929/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(45661/100000)⟩, ⟨areaIndex (2,8,9),false,(590661/1000000)⟩, ⟨areaIndex (0,5,8),true,(58933/500000)⟩,
   ⟨areaIndex (2,3,4),true,(85507/250000)⟩, ⟨areaIndex (0,8,9),true,(143343/500000)⟩, ⟨areaIndex (4,7,8),true,(25057/250000)⟩,
   ⟨areaIndex (2,4,8),true,(109869/1000000)⟩, ⟨areaIndex (2,3,7),true,(103837/1000000)⟩, ⟨areaIndex (0,7,8),true,(50343/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[301, 12, 75, 331, 293, 340],⟨areaIndex (1,5,8),true,(104597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 319, 243, 89, 7, 1, 326],⟨areaIndex (3,4,7),true,(36299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[6, 320, 244, 90, 332, 14],⟨areaIndex (5,7,9),true,(2961/20000)⟩⟩, .regular ⟨.polynomial 43,[11, 321],⟨areaIndex (0,4,9),true,(350039/500000)⟩⟩,
   .regular ⟨.polynomial 0,[315, 353, 5],⟨areaIndex (0,4,7),false,(586963/1000000)⟩⟩, .regular ⟨.polynomial 1,[316, 357, 7],⟨areaIndex (0,8,9),false,(538367/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[349, 5, 328],⟨areaIndex (1,4,5),true,(290597/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 341, 5],⟨areaIndex (2,3,4),true,(342033/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[309, 250, 5],⟨areaIndex (2,5,7),false,(546081/1000000)⟩⟩, .regular ⟨.polynomial 15,[361, 25, 16, 352, 12],⟨areaIndex (0,1,8),true,(64737/500000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 328, 359, 12, 4],⟨areaIndex (4,7,9),true,(31267/200000)⟩⟩, .regular ⟨.polynomial 19,[331, 7, 329, 364, 8, 363, 6],⟨areaIndex (5,8,9),true,(76593/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(76593/500000)⟩, ⟨areaIndex (4,7,9),true,(31267/200000)⟩, ⟨areaIndex (0,1,8),true,(64737/500000)⟩,
   ⟨areaIndex (2,5,7),false,(546081/1000000)⟩, ⟨areaIndex (2,3,4),true,(342033/1000000)⟩, ⟨areaIndex (1,4,5),true,(290597/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(538367/1000000)⟩, ⟨areaIndex (0,4,7),false,(586963/1000000)⟩, ⟨areaIndex (0,4,9),true,(350039/500000)⟩,
   ⟨areaIndex (5,7,9),true,(2961/20000)⟩, ⟨areaIndex (3,4,7),true,(36299/250000)⟩, ⟨areaIndex (1,5,8),true,(104597/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 21,[330, 373, 19, 346, 361, 21, 314],⟨areaIndex (0,7,8),true,(100687/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 365, 356],⟨areaIndex (0,1,4),true,(157737/500000)⟩⟩,
   .regular ⟨.polynomial 54,[325, 363, 3],⟨areaIndex (0,4,7),false,(586961/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 364, 333],⟨areaIndex (0,8,9),true,(286687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[327, 18, 0, 368, 329, 318],⟨areaIndex (2,8,9),false,(29533/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 337, 105, 348, 9, 344, 15],⟨areaIndex (3,4,8),true,(1443/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 336, 260, 106, 10, 0, 343],⟨areaIndex (3,4,7),true,(145197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[2, 337, 261, 107, 349, 7],⟨areaIndex (5,7,9),true,(148051/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[30, 354, 1],⟨areaIndex (2,3,4),true,(171017/500000)⟩⟩, .regular ⟨.polynomial 19,[341, 17, 339, 374, 1, 373, 6],⟨areaIndex (5,8,9),true,(153187/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[1],⟨areaIndex (2,4,5),false,(328983/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(328983/500000)⟩, ⟨areaIndex (5,8,9),true,(153187/1000000)⟩, ⟨areaIndex (2,3,4),true,(171017/500000)⟩,
   ⟨areaIndex (5,7,9),true,(148051/1000000)⟩, ⟨areaIndex (3,4,7),true,(145197/1000000)⟩, ⟨areaIndex (3,4,8),true,(1443/10000)⟩,
   ⟨areaIndex (2,8,9),false,(29533/50000)⟩, ⟨areaIndex (0,8,9),true,(286687/1000000)⟩, ⟨areaIndex (0,4,7),false,(586961/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(157737/500000)⟩, ⟨areaIndex (0,7,8),true,(100687/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(157737/500000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(350039/500000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(286687/1000000)⟩, ⟨areaIndex (1,4,5),true,(290597/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(328983/500000)⟩, ⟨areaIndex (2,5,7),true,(3839/12500)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(148051/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(153187/1000000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmpStage1
