module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmpp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmppStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30617/250000),(105151/500000)), ((105979/1000000),(34121/100000)), ((58949/100000),(215391/250000)), ((131523/250000),(794303/1000000)), ((248887/1000000),(410591/1000000)), ((436707/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((386433/1000000),(120211/200000)), ((371441/1000000),(506239/1000000)), ((462789/1000000),(159797/250000)), ((39657/62500),(199083/250000)), ((420103/500000),(1)), ((61257/500000),(141939/250000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(412665402943/1000000000000)⟩, ⟨areaIndex (3,4,7),false,(88765207321/200000000000)⟩, ⟨areaIndex (2,4,9),false,(150972349217/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(233838934089/500000000000)⟩, ⟨areaIndex (2,3,8),false,(427541233723/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(87874367547/100000000000)⟩,
   ⟨areaIndex (2,3,4),false,(681051984709/1000000000000)⟩, ⟨areaIndex (1,3,8),false,(131055661113/250000000000)⟩, ⟨areaIndex (1,3,7),false,(154856866147/500000000000)⟩,
   ⟨areaIndex (1,3,4),false,(51177390279/62500000000)⟩, ⟨areaIndex (1,2,9),false,(21449395863/50000000000)⟩, ⟨areaIndex (1,2,8),false,(30084825711/50000000000)⟩,
   ⟨areaIndex (1,2,4),false,(151117/200000)⟩, ⟨areaIndex (0,3,5),false,(219383/250000)⟩, ⟨areaIndex (0,3,4),false,(97134404189/125000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(122890694007/1000000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(6400923057/31250000000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(161345320113/500000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(28849605989/125000000000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(37745213019/50000000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(38360117421/125000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(36306880939/200000000000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(4886223661/12500000000)⟩, ⟨areaIndex (0,2,4),true,(258930253947/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(4505003897/12500000000)⟩, ⟨areaIndex (0,1,8),true,(13867844291/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7717541059/62500000000)⟩, ⟨areaIndex (0,1,3),true,(20655458487/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (412665402943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (88765207321/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (150972349217/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (233838934089/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (427541233723/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (87874367547/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (681051984709/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (131055661113/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (154856866147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (51177390279/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (21449395863/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (30084825711/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (151117/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (219383/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (97134404189/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (122890694007/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (6400923057/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (161345320113/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (28849605989/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (37745213019/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (38360117421/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (36306880939/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (4886223661/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (258930253947/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (4505003897/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (13867844291/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7717541059/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (20655458487/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 1 2 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 1 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 1 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 2 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 8 0 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 8 2 4 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 0 3 5 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 1 3 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 1 7 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 1 3 4

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 1 3 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (4,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,4,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 8 0 2 3 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,2,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,3,4) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,4,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 3 2 4 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 4 1 3 5 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,4,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,3,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 3 5 1 4 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,3,4,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 45, 20],⟨areaIndex (0,3,8),false,(119413/250000)⟩⟩, .regular ⟨.polynomial 0,[14, 49, 21],⟨areaIndex (0,5,8),false,(126383/250000)⟩⟩,
   .regular ⟨.polynomial 1,[34, 31, 24],⟨areaIndex (2,3,4),true,(390829/1000000)⟩⟩, .regular ⟨.polynomial 2,[33, 30, 22],⟨areaIndex (2,4,5),true,(30889/100000)⟩⟩,
   .regular ⟨.polynomial 3,[46, 38, 44, 41, 11],⟨areaIndex (1,4,7),true,(69809/500000)⟩⟩, .regular ⟨.polynomial 4,[58, 32, 57, 35, 8],⟨areaIndex (0,2,7),true,(18071/100000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 33, 39, 36, 9],⟨areaIndex (2,3,7),true,(215723/1000000)⟩⟩, .regular ⟨.polynomial 6,[65, 30, 56, 49, 21],⟨areaIndex (1,3,7),true,(71193/500000)⟩⟩,
   .regular ⟨.polynomial 7,[62, 29, 59, 39, 14],⟨areaIndex (0,3,9),true,(71991/500000)⟩⟩, .regular ⟨.polynomial 8,[60, 29, 57, 33, 22],⟨areaIndex (3,4,8),true,(103117/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 25, 56, 27, 10],⟨areaIndex (0,4,8),true,(98657/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 26, 47, 28, 11],⟨areaIndex (1,4,8),true,(187867/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(187867/1000000)⟩, ⟨areaIndex (0,4,8),true,(98657/500000)⟩, ⟨areaIndex (3,4,8),true,(103117/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(71991/500000)⟩, ⟨areaIndex (1,3,7),true,(71193/500000)⟩, ⟨areaIndex (2,3,7),true,(215723/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(18071/100000)⟩, ⟨areaIndex (1,4,7),true,(69809/500000)⟩, ⟨areaIndex (2,4,5),true,(30889/100000)⟩,
   ⟨areaIndex (2,3,4),true,(390829/1000000)⟩, ⟨areaIndex (0,5,8),false,(126383/250000)⟩, ⟨areaIndex (0,3,8),false,(119413/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[55, 33, 48, 43, 14],⟨areaIndex (1,3,9),true,(121199/1000000)⟩⟩, .regular ⟨.polynomial 12,[38, 71, 47, 67, 57, 62, 12],⟨areaIndex (1,2,7),true,(78333/500000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 72, 48, 65, 2, 63, 13],⟨areaIndex (1,4,7),true,(101937/500000)⟩⟩, .regular ⟨.polynomial 14,[0, 6, 31, 73, 51, 64, 29],⟨areaIndex (1,7,9),true,(180161/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 7, 31, 74, 52, 64, 30],⟨areaIndex (1,8,9),true,(151879/500000)⟩⟩, .regular ⟨.polynomial 16,[46, 8, 32, 71, 45, 65, 31],⟨areaIndex (2,8,9),true,(20067/125000)⟩⟩,
   .regular ⟨.polynomial 17,[51, 52, 38, 4, 44, 10, 22],⟨areaIndex (1,5,7),true,(55591/200000)⟩⟩, .regular ⟨.polynomial 18,[70, 53, 42, 74, 68, 7, 26],⟨areaIndex (0,4,7),true,(215493/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 54, 47, 8, 50, 55, 31],⟨areaIndex (4,5,7),true,(1979/15625)⟩⟩, .regular ⟨.polynomial 20,[71, 50, 41, 74, 69, 17, 19],⟨areaIndex (2,3,4),true,(393413/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 51, 56, 0, 61, 52, 34],⟨areaIndex (3,7,8),true,(1567/15625)⟩⟩, .regular ⟨.polynomial 22,[57, 51, 6, 53, 7, 52, 35],⟨areaIndex (7,8,9),true,(46951/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(46951/500000)⟩, ⟨areaIndex (3,7,8),true,(1567/15625)⟩, ⟨areaIndex (2,3,4),true,(393413/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(1979/15625)⟩, ⟨areaIndex (0,4,7),true,(215493/1000000)⟩, ⟨areaIndex (1,5,7),true,(55591/200000)⟩,
   ⟨areaIndex (2,8,9),true,(20067/125000)⟩, ⟨areaIndex (1,8,9),true,(151879/500000)⟩, ⟨areaIndex (1,7,9),true,(180161/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(101937/500000)⟩, ⟨areaIndex (1,2,7),true,(78333/500000)⟩, ⟨areaIndex (1,3,9),true,(121199/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[82, 41, 75, 58, 81, 1, 33],⟨areaIndex (0,7,8),true,(14089/125000)⟩⟩, .regular ⟨.polynomial 24,[49, 59, 63, 2, 66, 42, 34],⟨areaIndex (5,7,8),true,(15571/125000)⟩⟩,
   .regular ⟨.polynomial 25,[40, 15, 16],⟨areaIndex (0,3,8),false,(95329/200000)⟩⟩, .regular ⟨.polynomial 26,[76, 2, 4],⟨areaIndex (0,3,8),true,(153/500)⟩⟩,
   .regular ⟨.polynomial 27,[14, 62, 53],⟨areaIndex (1,2,8),true,(171333/500000)⟩⟩, .regular ⟨.polynomial 28,[21, 63, 6],⟨areaIndex (1,3,8),true,(167837/500000)⟩⟩,
   .regular ⟨.polynomial 29,[64, 14, 6],⟨areaIndex (1,8,9),true,(367063/1000000)⟩⟩, .regular ⟨.polynomial 30,[61, 58, 10],⟨areaIndex (2,4,5),true,(19541/62500)⟩⟩,
   .regular ⟨.polynomial 31,[61, 14, 47],⟨areaIndex (2,4,9),true,(43317/125000)⟩⟩, .regular ⟨.polynomial 32,[60, 58, 7],⟨areaIndex (2,5,8),true,(38821/125000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 11, 51],⟨areaIndex (3,4,7),true,(59281/200000)⟩⟩, .regular ⟨.polynomial 34,[55, 12, 9],⟨areaIndex (3,5,7),true,(9933/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(9933/31250)⟩, ⟨areaIndex (3,4,7),true,(59281/200000)⟩, ⟨areaIndex (2,5,8),true,(38821/125000)⟩,
   ⟨areaIndex (2,4,9),true,(43317/125000)⟩, ⟨areaIndex (2,4,5),true,(19541/62500)⟩, ⟨areaIndex (1,8,9),true,(367063/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(167837/500000)⟩, ⟨areaIndex (1,2,8),true,(171333/500000)⟩, ⟨areaIndex (0,3,8),true,(153/500)⟩,
   ⟨areaIndex (0,3,8),false,(95329/200000)⟩, ⟨areaIndex (5,7,8),true,(15571/125000)⟩, ⟨areaIndex (0,7,8),true,(14089/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[53, 51, 12],⟨areaIndex (4,7,9),true,(139951/500000)⟩⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 44] ⟨areaIndex (1,2,3),true,(167071/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[52, 3, 18, 87, 96, 80],⟨areaIndex (1,3,7),true,(146087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[52, 59, 84, 11, 96, 48, 77],⟨areaIndex (1,4,8),false,(352959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[53, 60, 85, 12, 94, 73],⟨areaIndex (2,3,8),true,(70049/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[54, 61, 86, 13, 92, 65],⟨areaIndex (3,4,8),true,(105979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[15, 19, 17, 91, 101, 4, 13],⟨areaIndex (1,2,7),true,(39807/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[54, 68, 77, 0, 81, 11, 61],⟨areaIndex (4,5,7),true,(18531/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[53, 2, 32, 14, 87, 75, 11],⟨areaIndex (2,8,9),true,(98467/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[52, 22, 79, 6, 102, 96, 34],⟨areaIndex (0,4,7),true,(245269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[51, 10, 73, 39, 105, 104, 102],⟨areaIndex (0,1,7),true,(20129/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[52, 67, 13, 6, 101, 60],⟨areaIndex (0,3,8),false,(436379/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(436379/1000000)⟩, ⟨areaIndex (0,1,7),true,(20129/200000)⟩, ⟨areaIndex (0,4,7),true,(245269/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(98467/500000)⟩, ⟨areaIndex (4,5,7),true,(18531/125000)⟩, ⟨areaIndex (1,2,7),true,(39807/250000)⟩,
   ⟨areaIndex (3,4,8),true,(105979/1000000)⟩, ⟨areaIndex (2,3,8),true,(70049/250000)⟩, ⟨areaIndex (1,4,8),false,(352959/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(146087/1000000)⟩, ⟨areaIndex (1,2,3),true,(167071/1000000)⟩, ⟨areaIndex (4,7,9),true,(139951/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[50, 63, 3, 77, 60, 58],⟨areaIndex (1,2,8),false,(9202/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[50, 66, 26, 7, 107, 106, 2],⟨areaIndex (0,1,8),true,(119341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[51, 67, 27, 8, 91, 88, 31],⟨areaIndex (1,5,8),true,(351879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,3, true⟩,[51, 27, 66, 68, 60, 59, 38],⟨areaIndex (1,3,8),false,(1969/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[52, 28, 67, 69, 37, 88],⟨areaIndex (1,4,8),true,(50587/250000)⟩⟩, .regular ⟨.polynomial 37,[28, 70],⟨areaIndex (0,3,4),true,(356281/500000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 28],⟨areaIndex (0,3,5),true,(74413/100000)⟩⟩, .regular ⟨.polynomial 39,[30, 72],⟨areaIndex (0,4,9),true,(356281/500000)⟩⟩,
   .regular ⟨.polynomial 40,[81, 33],⟨areaIndex (2,3,5),true,(350069/500000)⟩⟩, .regular ⟨.polynomial 41,[51, 11, 87],⟨areaIndex (0,2,4),true,(518979/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 92, 83],⟨areaIndex (1,2,8),true,(86307/250000)⟩⟩, .regular ⟨.polynomial 43,[29, 8, 79],⟨areaIndex (1,3,5),true,(780553/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(780553/1000000)⟩, ⟨areaIndex (1,2,8),true,(86307/250000)⟩, ⟨areaIndex (0,2,4),true,(518979/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(350069/500000)⟩, ⟨areaIndex (0,4,9),true,(356281/500000)⟩, ⟨areaIndex (0,3,5),true,(74413/100000)⟩,
   ⟨areaIndex (0,3,4),true,(356281/500000)⟩, ⟨areaIndex (1,4,8),true,(50587/250000)⟩, ⟨areaIndex (1,3,8),false,(1969/4000)⟩,
   ⟨areaIndex (1,5,8),true,(351879/1000000)⟩, ⟨areaIndex (0,1,8),true,(119341/1000000)⟩, ⟨areaIndex (1,2,8),false,(9202/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 44,[21, 94, 37],⟨areaIndex (1,3,8),true,(543/1600)⟩⟩, .regular ⟨.polynomial 1,[20, 90, 19],⟨areaIndex (2,3,4),true,(19167/40000)⟩⟩,
   .regular ⟨.polynomial 2,[92, 89, 18],⟨areaIndex (2,4,5),true,(41781/125000)⟩⟩, .regular ⟨.polynomial 45,[21, 40, 80],⟨areaIndex (3,4,7),true,(299267/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 91, 7, 94, 67],⟨areaIndex (2,3,7),true,(14657/62500)⟩⟩, .regular ⟨.polynomial 6,[123, 1, 114, 107, 79],⟨areaIndex (1,3,7),true,(18337/125000)⟩⟩,
   .regular ⟨.polynomial 7,[120, 87, 12, 97, 72],⟨areaIndex (0,3,9),true,(36629/250000)⟩⟩, .regular ⟨.polynomial 8,[13, 87, 39, 91, 80],⟨areaIndex (3,4,8),true,(53973/500000)⟩⟩,
   .regular ⟨.polynomial 9,[22, 83, 12, 85, 68],⟨areaIndex (0,4,8),true,(10793/50000)⟩⟩, .regular ⟨.polynomial 46,[103, 84, 38, 86, 29],⟨areaIndex (7,8,9),true,(6061/50000)⟩⟩,
   .regular ⟨.polynomial 12,[95, 128, 104, 124, 11, 119, 22],⟨areaIndex (1,2,7),true,(92799/500000)⟩⟩, .regular ⟨.polynomial 13,[88, 129, 105, 17, 18, 120, 23],⟨areaIndex (1,4,7),true,(230199/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(230199/1000000)⟩, ⟨areaIndex (1,2,7),true,(92799/500000)⟩, ⟨areaIndex (7,8,9),true,(6061/50000)⟩,
   ⟨areaIndex (0,4,8),true,(10793/50000)⟩, ⟨areaIndex (3,4,8),true,(53973/500000)⟩, ⟨areaIndex (0,3,9),true,(36629/250000)⟩,
   ⟨areaIndex (1,3,7),true,(18337/125000)⟩, ⟨areaIndex (2,3,7),true,(14657/62500)⟩, ⟨areaIndex (3,4,7),true,(299267/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(41781/125000)⟩, ⟨areaIndex (2,3,4),true,(19167/40000)⟩, ⟨areaIndex (1,3,8),true,(543/1600)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[0, 5, 35, 130, 108, 121, 86],⟨areaIndex (1,7,9),true,(185981/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 107, 93, 2, 39, 7, 77],⟨areaIndex (1,5,7),true,(74807/250000)⟩⟩,
   .regular ⟨.polynomial 47,[128, 108, 9, 24, 123, 15, 22],⟨areaIndex (0,2,7),true,(23771/125000)⟩⟩, .regular ⟨.polynomial 18,[21, 109, 11, 25, 124, 22, 23],⟨areaIndex (0,4,7),true,(122703/500000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 105, 96, 18, 48, 13, 82],⟨areaIndex (0,5,8),true,(322661/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 106, 111, 15, 16, 107, 89],⟨areaIndex (3,7,8),true,(23761/200000)⟩⟩,
   .regular ⟨.polynomial 23,[136, 95, 24, 112, 135, 0, 87],⟨areaIndex (0,7,8),true,(117613/1000000)⟩⟩, .regular ⟨.polynomial 24,[103, 113, 117, 1, 19, 96, 88],⟨areaIndex (5,7,8),true,(1327/10000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 1, 105],⟨areaIndex (0,2,8),true,(400781/1000000)⟩⟩, .regular ⟨.polynomial 26,[130, 2, 3],⟨areaIndex (0,3,8),true,(164709/500000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 10, 112],⟨areaIndex (1,2,4),true,(508797/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 117, 108],⟨areaIndex (1,2,8),true,(185799/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(185799/500000)⟩, ⟨areaIndex (1,2,4),true,(508797/1000000)⟩, ⟨areaIndex (0,3,8),true,(164709/500000)⟩,
   ⟨areaIndex (0,2,8),true,(400781/1000000)⟩, ⟨areaIndex (5,7,8),true,(1327/10000)⟩, ⟨areaIndex (0,7,8),true,(117613/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(23761/200000)⟩, ⟨areaIndex (0,5,8),true,(322661/1000000)⟩, ⟨areaIndex (0,4,7),true,(122703/500000)⟩,
   ⟨areaIndex (0,2,7),true,(23771/125000)⟩, ⟨areaIndex (1,5,7),true,(74807/250000)⟩, ⟨areaIndex (1,7,9),true,(185981/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[23, 33, 104],⟨areaIndex (1,3,5),true,(392127/500000)⟩⟩, .regular ⟨.polynomial 28,[19, 119, 7],⟨areaIndex (1,3,8),true,(358501/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[120, 13, 16],⟨areaIndex (1,8,9),true,(400201/1000000)⟩⟩, .regular ⟨.polynomial 32,[114, 112, 7],⟨areaIndex (2,5,8),true,(3187/10000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 10, 105],⟨areaIndex (3,4,7),true,(319751/1000000)⟩⟩, .regular ⟨.polynomial 35,[106, 104, 19],⟨areaIndex (4,7,9),true,(15361/50000)⟩⟩,
   .regular ⟨.polynomial 51,[27],⟨areaIndex (2,3,4),false,(83219/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[105, 2, 15, 140, 149, 133],⟨areaIndex (1,3,7),true,(37763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[105, 112, 15, 10, 105],⟨areaIndex (0,5,8),false,(227557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[106, 113, 16, 11, 150, 102, 131],⟨areaIndex (1,4,8),false,(324949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[107, 114, 17, 12, 148, 37],⟨areaIndex (2,3,8),true,(15051/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[108, 115, 18, 13, 41, 119],⟨areaIndex (3,4,8),true,(27607/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(27607/250000)⟩, ⟨areaIndex (2,3,8),true,(15051/50000)⟩, ⟨areaIndex (1,4,8),false,(324949/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(227557/500000)⟩, ⟨areaIndex (1,3,7),true,(37763/250000)⟩, ⟨areaIndex (2,3,4),false,(83219/125000)⟩,
   ⟨areaIndex (4,7,9),true,(15361/50000)⟩, ⟨areaIndex (3,4,7),true,(319751/1000000)⟩, ⟨areaIndex (2,5,8),true,(3187/10000)⟩,
   ⟨areaIndex (1,8,9),true,(400201/1000000)⟩, ⟨areaIndex (1,3,8),true,(358501/1000000)⟩, ⟨areaIndex (1,3,5),true,(392127/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[47, 121, 130, 25, 134, 33, 114],⟨areaIndex (4,5,7),true,(19107/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[106, 8, 25, 5, 106],⟨areaIndex (1,3,7),false,(268889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[107, 9, 26, 6, 107],⟨areaIndex (3,4,7),false,(109397/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[47, 21, 133, 7, 156, 45, 30],⟨areaIndex (0,4,7),true,(131561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[105, 120, 12, 5, 154, 113],⟨areaIndex (0,3,8),false,(214129/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[2, 118, 23, 5, 16, 139, 27],⟨areaIndex (1,5,8),true,(365691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,3, true⟩,[102, 32, 117, 119, 111, 4, 89],⟨areaIndex (1,3,8),false,(483049/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 120],⟨areaIndex (0,3,4),true,(717463/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 24],⟨areaIndex (0,3,5),true,(757163/1000000)⟩⟩, .regular ⟨.polynomial 40,[130, 27],⟨areaIndex (2,3,5),true,(143731/200000)⟩⟩,
   .regular ⟨.polynomial 41,[31, 6, 136],⟨areaIndex (0,2,4),true,(54629/100000)⟩⟩, .regular ⟨.polynomial 52,[121, 156, 7],⟨areaIndex (3,4,7),false,(210477/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(210477/500000)⟩, ⟨areaIndex (0,2,4),true,(54629/100000)⟩, ⟨areaIndex (2,3,5),true,(143731/200000)⟩,
   ⟨areaIndex (0,3,5),true,(757163/1000000)⟩, ⟨areaIndex (0,3,4),true,(717463/1000000)⟩, ⟨areaIndex (1,3,8),false,(483049/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(365691/1000000)⟩, ⟨areaIndex (0,3,8),false,(214129/500000)⟩, ⟨areaIndex (0,4,7),true,(131561/500000)⟩,
   ⟨areaIndex (3,4,7),false,(109397/250000)⟩, ⟨areaIndex (1,3,7),false,(268889/1000000)⟩, ⟨areaIndex (4,5,7),true,(19107/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 53,[16, 36, 19],⟨areaIndex (1,3,4),true,(350501/500000)⟩⟩, .regular ⟨.polynomial 43,[23, 7, 129],⟨areaIndex (1,3,5),true,(102149/125000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 144, 32],⟨areaIndex (1,3,8),true,(362857/1000000)⟩⟩, .regular ⟨.polynomial 54,[39, 38, 21],⟨areaIndex (1,4,9),true,(3617/5000)⟩⟩,
   .regular ⟨.polynomial 2,[142, 139, 15],⟨areaIndex (2,4,5),true,(42357/125000)⟩⟩, .regular ⟨.polynomial 45,[17, 35, 130],⟨areaIndex (3,4,7),true,(322233/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[172, 0, 163, 5, 128],⟨areaIndex (1,3,7),true,(152417/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 135, 33, 139, 128],⟨areaIndex (3,4,8),true,(110947/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[12, 133, 16, 0, 8],⟨areaIndex (0,4,8),true,(45571/200000)⟩⟩, .regular ⟨.polynomial 56,[8, 134, 45, 1, 9],⟨areaIndex (1,4,8),true,(215541/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[37, 138, 36, 30, 25],⟨areaIndex (2,3,8),true,(4884/15625)⟩⟩, .regular ⟨.polynomial 58,[37, 137, 2, 139, 26],⟨areaIndex (3,4,8),true,(911/8000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(911/8000)⟩, ⟨areaIndex (2,3,8),true,(4884/15625)⟩, ⟨areaIndex (1,4,8),true,(215541/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(45571/200000)⟩, ⟨areaIndex (3,4,8),true,(110947/1000000)⟩, ⟨areaIndex (1,3,7),true,(152417/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(322233/1000000)⟩, ⟨areaIndex (2,4,5),true,(42357/125000)⟩, ⟨areaIndex (1,4,9),true,(3617/5000)⟩,
   ⟨areaIndex (1,3,8),true,(362857/1000000)⟩, ⟨areaIndex (1,3,5),true,(102149/125000)⟩, ⟨areaIndex (1,3,4),true,(350501/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 59,[9, 137, 154, 0, 26],⟨areaIndex (3,7,8),true,(3411/25000)⟩⟩, .regular ⟨.polynomial 46,[155, 136, 34, 138, 27],⟨areaIndex (7,8,9),true,(141153/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[165, 143, 10, 153, 124],⟨areaIndex (1,3,9),true,(62863/500000)⟩⟩, .regular ⟨.polynomial 12,[148, 181, 157, 177, 39, 172, 22],⟨areaIndex (1,2,7),true,(48711/250000)⟩⟩,
   .regular ⟨.polynomial 13,[141, 182, 158, 20, 6, 173, 23],⟨areaIndex (1,4,7),true,(119247/500000)⟩⟩, .regular ⟨.polynomial 60,[155, 43, 142, 179, 154, 174, 139],⟨areaIndex (2,7,8),true,(93687/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 160, 146, 2, 38, 11, 130],⟨areaIndex (1,5,7),true,(156161/500000)⟩⟩, .regular ⟨.polynomial 20,[22, 156, 147, 20, 45, 14, 36],⟨areaIndex (0,5,8),true,(349749/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 157, 148, 45, 17, 15, 37],⟨areaIndex (1,5,8),true,(369917/1000000)⟩⟩, .regular ⟨.polynomial 23,[187, 146, 25, 163, 186, 8, 138],⟨areaIndex (0,7,8),true,(120829/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[154, 164, 168, 9, 20, 147, 139],⟨areaIndex (5,7,8),true,(17729/125000)⟩⟩, .regular ⟨.polynomial 26,[180, 1, 10],⟨areaIndex (0,3,8),true,(350269/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(350269/1000000)⟩, ⟨areaIndex (5,7,8),true,(17729/125000)⟩, ⟨areaIndex (0,7,8),true,(120829/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(369917/1000000)⟩, ⟨areaIndex (0,5,8),true,(349749/1000000)⟩, ⟨areaIndex (1,5,7),true,(156161/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93687/1000000)⟩, ⟨areaIndex (1,4,7),true,(119247/500000)⟩, ⟨areaIndex (1,2,7),true,(48711/250000)⟩,
   ⟨areaIndex (1,3,9),true,(62863/500000)⟩, ⟨areaIndex (7,8,9),true,(141153/1000000)⟩, ⟨areaIndex (3,7,8),true,(3411/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 62,[17, 7, 18],⟨areaIndex (1,3,4),true,(89143/125000)⟩⟩, .regular ⟨.polynomial 50,[22, 4, 153],⟨areaIndex (1,3,5),true,(412887/500000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 168, 13],⟨areaIndex (1,3,8),true,(381857/1000000)⟩⟩, .regular ⟨.polynomial 63,[16, 47, 155],⟨areaIndex (2,3,5),true,(181069/250000)⟩⟩,
   .regular ⟨.polynomial 32,[163, 10, 5],⟨areaIndex (2,5,8),true,(328519/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 16, 154],⟨areaIndex (3,4,7),true,(68663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[152, 0, 38, 187, 196, 5],⟨areaIndex (1,3,7),true,(79177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, true⟩,[153, 1, 39, 188, 152, 163],⟨areaIndex (3,5,7),false,(232121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[153, 160, 12, 8, 153],⟨areaIndex (0,5,8),false,(434263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[154, 161, 13, 9, 198, 150, 179],⟨areaIndex (1,4,8),false,(37501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[155, 162, 14, 10, 196, 6],⟨areaIndex (2,3,8),true,(327291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[156, 163, 15, 11, 195, 148],⟨areaIndex (2,5,8),false,(98359/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(98359/250000)⟩, ⟨areaIndex (2,3,8),true,(327291/1000000)⟩, ⟨areaIndex (1,4,8),false,(37501/125000)⟩,
   ⟨areaIndex (0,5,8),false,(434263/1000000)⟩, ⟨areaIndex (3,5,7),false,(232121/500000)⟩, ⟨areaIndex (1,3,7),true,(79177/500000)⟩,
   ⟨areaIndex (3,4,7),true,(68663/200000)⟩, ⟨areaIndex (2,5,8),true,(328519/1000000)⟩, ⟨areaIndex (2,3,5),true,(181069/250000)⟩,
   ⟨areaIndex (1,3,8),true,(381857/1000000)⟩, ⟨areaIndex (1,3,5),true,(412887/500000)⟩, ⟨areaIndex (1,3,4),true,(89143/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[153, 6, 19, 5, 153],⟨areaIndex (1,3,7),false,(23703/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[42, 24, 179, 6, 202, 41, 28],⟨areaIndex (0,4,7),true,(136027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[151, 166, 9, 3, 200, 159],⟨areaIndex (0,3,8),false,(418453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[3, 16, 21, 174, 151, 167],⟨areaIndex (3,7,8),false,(101263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[40, 165, 27, 28, 206, 205, 101],⟨areaIndex (0,1,8),true,(61159/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[41, 166, 28, 29, 15, 187, 22],⟨areaIndex (1,5,8),true,(384297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,3, true⟩,[150, 28, 165, 167, 159, 5, 27],⟨areaIndex (1,3,8),false,(474849/1000000)⟩⟩, .regular ⟨.polynomial 37,[21, 168],⟨areaIndex (0,3,4),true,(720679/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[166, 201, 6],⟨areaIndex (3,4,7),false,(206011/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 3, 173],⟨areaIndex (1,3,5),true,(429577/500000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 188, 33],⟨areaIndex (1,3,8),true,(193897/500000)⟩⟩, .regular ⟨.polynomial 55,[3, 172, 9, 35, 2],⟨areaIndex (0,4,8),true,(237859/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(237859/1000000)⟩, ⟨areaIndex (1,3,8),true,(193897/500000)⟩, ⟨areaIndex (1,3,5),true,(429577/500000)⟩,
   ⟨areaIndex (3,4,7),false,(206011/500000)⟩, ⟨areaIndex (0,3,4),true,(720679/1000000)⟩, ⟨areaIndex (1,3,8),false,(474849/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(384297/1000000)⟩, ⟨areaIndex (0,1,8),true,(61159/500000)⟩, ⟨areaIndex (3,7,8),false,(101263/500000)⟩,
   ⟨areaIndex (0,3,8),false,(418453/1000000)⟩, ⟨areaIndex (0,4,7),true,(136027/500000)⟩, ⟨areaIndex (1,3,7),false,(23703/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 58,[24, 174, 0, 176, 15],⟨areaIndex (3,4,8),true,(125951/1000000)⟩⟩, .regular ⟨.polynomial 59,[2, 174, 191, 0, 9],⟨areaIndex (1,4,8),true,(235911/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 175, 192, 1, 16],⟨areaIndex (3,7,8),true,(19907/125000)⟩⟩, .regular ⟨.polynomial 13,[176, 217, 193, 7, 1, 208, 12],⟨areaIndex (1,4,7),true,(62331/250000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 194, 22, 11, 209, 2, 9],⟨areaIndex (0,4,7),true,(55157/200000)⟩⟩, .regular ⟨.polynomial 64,[1, 181, 178, 7, 195, 185, 21],⟨areaIndex (1,4,8),true,(240687/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[171, 0, 5],⟨areaIndex (1,3,8),false,(452201/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 197, 4],⟨areaIndex (1,3,7),false,(39989/200000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 5, 181],⟨areaIndex (3,4,7),true,(378207/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(378207/1000000)⟩, ⟨areaIndex (1,3,7),false,(39989/200000)⟩, ⟨areaIndex (1,3,8),false,(452201/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(240687/1000000)⟩, ⟨areaIndex (0,4,7),true,(55157/200000)⟩, ⟨areaIndex (1,4,7),true,(62331/250000)⟩,
   ⟨areaIndex (3,7,8),true,(19907/125000)⟩, ⟨areaIndex (1,4,8),true,(235911/1000000)⟩, ⟨areaIndex (3,4,8),true,(125951/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,3,4), 7,1,7, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,3,4),false,(97134404189/125000000000)⟩, ⟨areaIndex (3,4,7),true,(378207/1000000)⟩, ⟨areaIndex (0,4,7),true,(55157/200000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(20129/200000)⟩, ⟨areaIndex (1,3,7),false,(39989/200000)⟩,
   ⟨areaIndex (1,4,7),true,(62331/250000)⟩]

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
  have hsub : zeroInputs.all (state13.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-2373789136079/19426880837800000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmppStage2
