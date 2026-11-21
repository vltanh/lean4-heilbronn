module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((147257/1000000),(277931/1000000)), ((109059/1000000),(34877/100000)), ((500777/1000000),(740413/1000000)), ((22159/31250),(907/1000)), ((47983/250000),(11959/20000)), ((841257/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((575727/1000000),(820481/1000000)), ((75881/200000),(569883/1000000)), ((9829/40000),(558781/1000000)), ((3301/6250),(753197/1000000)), ((450481/500000),(1)), ((388949/1000000),(586717/1000000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(14811441393/40000000000)⟩, ⟨areaIndex (2,8,9),false,(105131322043/200000000000)⟩, ⟨areaIndex (2,5,9),false,(793037379109/1000000000000)⟩,
   ⟨areaIndex (2,5,7),false,(605088299091/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(953427739/1000000000)⟩, ⟨areaIndex (1,5,9),false,(954927769303/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(858707629523/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(461552875991/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(315677/500000)⟩,
   ⟨areaIndex (1,2,3),false,(286319039/500000000)⟩, ⟨areaIndex (0,8,9),false,(5465502333/10000000000)⟩, ⟨areaIndex (0,5,9),false,(852743/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(50397160691/62500000000)⟩, ⟨areaIndex (0,3,9),false,(518051/1000000)⟩, ⟨areaIndex (0,3,5),false,(852743/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(743701865497/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(122371/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(743397354203/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(11268931367/31250000000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(178776491361/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(79516041787/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(2768465627/20000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(13515035729/125000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(126853377959/500000000000)⟩,
   ⟨areaIndex (0,2,5),true,(141050352151/500000000000)⟩, ⟨areaIndex (0,1,9),true,(79515824531/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(110097659571/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(121262629361/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(208529727029/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) true false
      [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (14811441393/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (105131322043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (793037379109/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (605088299091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953427739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (954927769303/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (858707629523/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (461552875991/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (315677/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (286319039/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (5465502333/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (852743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (50397160691/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (518051/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (852743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (743701865497/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (122371/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (743397354203/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (11268931367/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (178776491361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (79516041787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (2768465627/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (13515035729/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (126853377959/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (141050352151/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (79515824531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (110097659571/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (121262629361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (208529727029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,5,7) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,8,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,4,5,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 5 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 9 1 2 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 1 2 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 9 1 4 5 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 0 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 4 0 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 1 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 9 0 1 3 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 7 0 4 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 0 4 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 1 3 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,5,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,5,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (1,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,2,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,5,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 4 5 7 8 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,3,5,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,7,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,8,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,8,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,3,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,5,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (0,3,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (1,3,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,7,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 48, 19],⟨areaIndex (0,4,7),false,(124071/200000)⟩⟩, .regular ⟨.polynomial 1,[52, 50, 19],⟨areaIndex (0,5,7),true,(324423/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 50, 19],⟨areaIndex (0,5,7),false,(666743/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 51, 19],⟨areaIndex (0,7,8),false,(360551/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 40, 43, 41, 10],⟨areaIndex (1,5,8),true,(133247/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 31, 36, 35, 9],⟨areaIndex (2,4,9),true,(289699/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 38, 61, 52, 21],⟨areaIndex (1,3,8),true,(56559/500000)⟩⟩, .regular ⟨.polynomial 7,[50, 40, 49, 41, 16],⟨areaIndex (3,5,7),true,(249871/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 2, 46, 37, 16],⟨areaIndex (4,8,9),true,(144901/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 1, 37, 33, 13],⟨areaIndex (4,5,7),true,(100333/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 32, 36, 34, 14],⟨areaIndex (4,5,9),true,(103503/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 29, 38, 3, 14],⟨areaIndex (3,5,8),true,(152661/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(152661/1000000)⟩, ⟨areaIndex (4,5,9),true,(103503/1000000)⟩, ⟨areaIndex (4,5,7),true,(100333/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(144901/1000000)⟩, ⟨areaIndex (3,5,7),true,(249871/1000000)⟩, ⟨areaIndex (1,3,8),true,(56559/500000)⟩,
   ⟨areaIndex (2,4,9),true,(289699/1000000)⟩, ⟨areaIndex (1,5,8),true,(133247/1000000)⟩, ⟨areaIndex (0,7,8),false,(360551/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(666743/1000000)⟩, ⟨areaIndex (0,5,7),true,(324423/1000000)⟩, ⟨areaIndex (0,4,7),false,(124071/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 29, 38, 30, 15],⟨areaIndex (5,8,9),true,(120959/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 29, 61, 31, 9],⟨areaIndex (5,7,9),true,(107669/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 30, 50, 32, 14],⟨areaIndex (1,7,8),true,(51769/500000)⟩⟩, .regular ⟨.polynomial 15,[42, 31, 40, 33, 15],⟨areaIndex (2,7,8),true,(9343/100000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 2, 64, 42, 27],⟨areaIndex (2,7,9),true,(107721/1000000)⟩⟩, .regular ⟨.polynomial 17,[69, 33, 65, 8, 27],⟨areaIndex (4,7,9),true,(28549/200000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 34, 1, 5, 19],⟨areaIndex (5,7,9),true,(147571/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 71, 35, 73, 0, 72, 18],⟨areaIndex (5,8,9),true,(35593/250000)⟩⟩,
   .regular ⟨.polynomial 20,[66, 68, 53, 78, 62, 76, 33],⟨areaIndex (1,2,7),true,(6209/50000)⟩⟩, .regular ⟨.polynomial 21,[66, 68, 50, 79, 60, 77, 33],⟨areaIndex (1,2,8),true,(144137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 69, 42, 80, 61, 72, 34],⟨areaIndex (1,5,8),true,(2003/12500)⟩⟩, .regular ⟨.polynomial 23,[39, 86, 70, 65, 71, 16, 30],⟨areaIndex (0,7,8),true,(60513/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(60513/500000)⟩, ⟨areaIndex (1,5,8),true,(2003/12500)⟩, ⟨areaIndex (1,2,8),true,(144137/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(6209/50000)⟩, ⟨areaIndex (5,8,9),true,(35593/250000)⟩, ⟨areaIndex (5,7,9),true,(147571/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(28549/200000)⟩, ⟨areaIndex (2,7,9),true,(107721/1000000)⟩, ⟨areaIndex (2,7,8),true,(9343/100000)⟩,
   ⟨areaIndex (1,7,8),true,(51769/500000)⟩, ⟨areaIndex (5,7,9),true,(107669/1000000)⟩, ⟨areaIndex (5,8,9),true,(120959/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 86, 71, 64, 74, 63, 30],⟨areaIndex (0,5,8),true,(19169/125000)⟩⟩, .regular ⟨.polynomial 25,[86, 16, 75, 64, 83, 45, 30],⟨areaIndex (0,4,8),true,(24297/250000)⟩⟩,
   .regular ⟨.polynomial 26,[89, 8, 68, 78, 86, 49, 32],⟨areaIndex (0,3,7),true,(487/4000)⟩⟩, .regular ⟨.polynomial 27,[1, 8, 74, 17, 79, 45, 24],⟨areaIndex (4,8,9),true,(160297/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[82, 44, 17, 4, 80, 46, 39],⟨areaIndex (4,7,8),true,(12771/125000)⟩⟩, .regular ⟨.polynomial 29,[72, 45, 51, 14, 70, 47, 34],⟨areaIndex (3,7,8),true,(2947/25000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 6, 1],⟨areaIndex (0,4,7),true,(160191/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 7, 49],⟨areaIndex (0,5,7),true,(183689/500000)⟩⟩,
   .regular ⟨.polynomial 32,[43, 80, 13],⟨areaIndex (0,5,7),false,(153043/250000)⟩⟩, .regular ⟨.polynomial 33,[9, 81, 49],⟨areaIndex (0,8,9),true,(153513/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 76, 67],⟨areaIndex (1,2,3),true,(15509/50000)⟩⟩, .regular ⟨.polynomial 35,[13, 74, 64],⟨areaIndex (1,2,4),true,(330137/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(330137/1000000)⟩, ⟨areaIndex (1,2,3),true,(15509/50000)⟩, ⟨areaIndex (0,8,9),true,(153513/500000)⟩,
   ⟨areaIndex (0,5,7),false,(153043/250000)⟩, ⟨areaIndex (0,5,7),true,(183689/500000)⟩, ⟨areaIndex (0,4,7),true,(160191/500000)⟩,
   ⟨areaIndex (3,7,8),true,(2947/25000)⟩, ⟨areaIndex (4,7,8),true,(12771/125000)⟩, ⟨areaIndex (4,8,9),true,(160297/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(487/4000)⟩, ⟨areaIndex (0,4,8),true,(24297/250000)⟩, ⟨areaIndex (0,5,8),true,(19169/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[13, 21, 54],⟨areaIndex (1,5,7),true,(178389/500000)⟩⟩, .regular ⟨.polynomial 37,[70, 21, 7],⟨areaIndex (2,3,8),true,(30431/100000)⟩⟩,
   .regular ⟨.polynomial 38,[65, 22, 56],⟨areaIndex (2,5,7),true,(27943/100000)⟩⟩, .regular ⟨.polynomial 39,[41, 22, 20],⟨areaIndex (2,5,7),false,(268873/500000)⟩⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (1,2,5),true,(15509/50000)⟩⟩, .regular ⟨.polynomial 41,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[56, 30, 17, 97, 102, 84, 5],⟨areaIndex (1,7,8),true,(31207/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[56, 64, 91, 16, 107, 8, 87],⟨areaIndex (1,2,7),true,(131987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[56, 26, 92, 13, 102, 82],⟨areaIndex (1,7,9),true,(54097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[57, 17, 11, 19, 109, 9, 89],⟨areaIndex (1,2,8),true,(183291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[58, 18, 12, 20, 104, 84],⟨areaIndex (1,8,9),true,(14793/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[14, 65, 23, 22, 104, 7],⟨areaIndex (2,5,8),false,(61377/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(61377/200000)⟩, ⟨areaIndex (1,8,9),true,(14793/50000)⟩, ⟨areaIndex (1,2,8),true,(183291/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(54097/500000)⟩, ⟨areaIndex (1,2,7),true,(131987/1000000)⟩, ⟨areaIndex (1,7,8),true,(31207/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(15509/50000)⟩, ⟨areaIndex (2,5,7),false,(268873/500000)⟩,
   ⟨areaIndex (2,5,7),true,(27943/100000)⟩, ⟨areaIndex (2,3,8),true,(30431/100000)⟩, ⟨areaIndex (1,5,7),true,(178389/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[15, 66, 24, 23, 100, 37, 30],⟨areaIndex (4,8,9),true,(1269/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[60, 30, 97, 17, 111, 89, 55],⟨areaIndex (1,4,7),false,(143993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[61, 31, 98, 18, 111, 55],⟨areaIndex (1,5,7),false,(133887/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[62, 32, 99, 19, 107, 77],⟨areaIndex (2,7,9),true,(14949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[61, 85, 94, 8, 92, 82, 76],⟨areaIndex (4,5,7),true,(68569/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[60, 74, 8, 95, 112, 108, 19],⟨areaIndex (0,7,8),true,(34031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[60, 5, 7, 93, 115, 108, 104],⟨areaIndex (0,5,8),true,(163299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[61, 6, 8, 94, 113, 67],⟨areaIndex (0,8,9),false,(490761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[62, 7, 9, 95, 62],⟨areaIndex (1,8,9),false,(140667/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[6, 75, 14, 34, 100, 49],⟨areaIndex (3,5,8),true,(42569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,5, false⟩,[1, 74, 13, 15, 17, 10, 60],⟨areaIndex (2,5,7),false,(517213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[2, 75, 14, 16, 97, 10],⟨areaIndex (4,7,9),true,(153749/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(153749/1000000)⟩, ⟨areaIndex (2,5,7),false,(517213/1000000)⟩, ⟨areaIndex (3,5,8),true,(42569/250000)⟩,
   ⟨areaIndex (1,8,9),false,(140667/250000)⟩, ⟨areaIndex (0,8,9),false,(490761/1000000)⟩, ⟨areaIndex (0,5,8),true,(163299/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(34031/250000)⟩, ⟨areaIndex (4,5,7),true,(68569/500000)⟩, ⟨areaIndex (2,7,9),true,(14949/125000)⟩,
   ⟨areaIndex (1,5,7),false,(133887/200000)⟩, ⟨areaIndex (1,4,7),false,(143993/250000)⟩, ⟨areaIndex (4,8,9),true,(1269/6250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 52, 21, 93, 124, 123, 121],⟨areaIndex (0,1,7),true,(8037/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 3, 88, 23, 125, 124, 122],⟨areaIndex (0,1,8),true,(20969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 80, 46, 89, 88, 43],⟨areaIndex (5,8,9),true,(75661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[64, 79, 11, 47, 89, 0],⟨areaIndex (5,7,9),true,(15721/100000)⟩⟩,
   .regular ⟨.polynomial 42,[35, 80],⟨areaIndex (0,4,9),true,(351009/500000)⟩⟩, .regular ⟨.polynomial 43,[36, 81],⟨areaIndex (1,4,9),true,(351009/500000)⟩⟩,
   .regular ⟨.polynomial 0,[78, 114, 6],⟨areaIndex (0,4,7),false,(279803/500000)⟩⟩, .regular ⟨.polynomial 1,[12, 13, 85],⟨areaIndex (0,5,7),true,(392423/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[79, 116, 4],⟨areaIndex (0,5,7),false,(602533/1000000)⟩⟩, .regular ⟨.polynomial 2,[80, 1, 117],⟨areaIndex (5,7,9),false,(9183/25000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 118, 86],⟨areaIndex (0,8,9),true,(80531/250000)⟩⟩, .regular ⟨.polynomial 44,[27, 113, 104],⟨areaIndex (1,2,3),true,(317987/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(317987/1000000)⟩, ⟨areaIndex (0,8,9),true,(80531/250000)⟩, ⟨areaIndex (5,7,9),false,(9183/25000)⟩,
   ⟨areaIndex (0,5,7),false,(602533/1000000)⟩, ⟨areaIndex (0,5,7),true,(392423/1000000)⟩, ⟨areaIndex (0,4,7),false,(279803/500000)⟩,
   ⟨areaIndex (1,4,9),true,(351009/500000)⟩, ⟨areaIndex (0,4,9),true,(351009/500000)⟩, ⟨areaIndex (5,7,9),true,(15721/100000)⟩,
   ⟨areaIndex (5,8,9),true,(75661/500000)⟩, ⟨areaIndex (0,1,8),true,(20969/200000)⟩, ⟨areaIndex (0,1,7),true,(8037/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[26, 111, 101],⟨areaIndex (1,2,4),true,(369291/1000000)⟩⟩, .regular ⟨.polynomial 46,[115, 28, 94],⟨areaIndex (1,3,9),true,(147097/500000)⟩⟩,
   .regular ⟨.polynomial 47,[76, 22, 10],⟨areaIndex (2,5,7),false,(129059/250000)⟩⟩, .regular ⟨.polynomial 48,[137, 26, 10, 114, 81],⟨areaIndex (0,4,8),true,(52351/500000)⟩⟩,
   .regular ⟨.polynomial 49,[137, 102, 126, 35, 81],⟨areaIndex (0,2,5),true,(293013/1000000)⟩⟩, .regular ⟨.polynomial 10,[107, 99, 103, 101, 35],⟨areaIndex (4,5,9),true,(54401/500000)⟩⟩,
   .regular ⟨.polynomial 11,[112, 96, 105, 70, 3],⟨areaIndex (3,5,8),true,(178937/1000000)⟩⟩, .regular ⟨.polynomial 12,[106, 15, 105, 97, 4],⟨areaIndex (5,8,9),true,(30669/200000)⟩⟩,
   .regular ⟨.polynomial 50,[41, 96, 28, 98, 10],⟨areaIndex (2,7,8),true,(50513/500000)⟩⟩, .regular ⟨.polynomial 51,[139, 21, 129, 15, 93],⟨areaIndex (1,7,9),true,(111289/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[138, 18, 130, 108, 93],⟨areaIndex (2,7,9),true,(6123/50000)⟩⟩, .regular ⟨.polynomial 17,[18, 99, 131, 34, 27],⟨areaIndex (4,7,9),true,(171509/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(171509/1000000)⟩, ⟨areaIndex (2,7,9),true,(6123/50000)⟩, ⟨areaIndex (1,7,9),true,(111289/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50513/500000)⟩, ⟨areaIndex (5,8,9),true,(30669/200000)⟩, ⟨areaIndex (3,5,8),true,(178937/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(54401/500000)⟩, ⟨areaIndex (0,2,5),true,(293013/1000000)⟩, ⟨areaIndex (0,4,8),true,(52351/500000)⟩,
   ⟨areaIndex (2,5,7),false,(129059/250000)⟩, ⟨areaIndex (1,3,9),true,(147097/500000)⟩, ⟨areaIndex (1,2,4),true,(369291/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[134, 100, 132, 4, 28],⟨areaIndex (5,7,9),true,(160573/1000000)⟩⟩, .regular ⟨.polynomial 19,[103, 20, 101, 139, 0, 9, 18],⟨areaIndex (5,8,9),true,(82339/500000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 15, 115, 144, 125, 142, 98],⟨areaIndex (1,2,8),true,(195127/1000000)⟩⟩, .regular ⟨.polynomial 22,[127, 16, 107, 145, 126, 137, 99],⟨areaIndex (1,5,8),true,(169801/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 150, 17, 128, 138, 127, 94],⟨areaIndex (0,5,8),true,(4137/25000)⟩⟩, .regular ⟨.polynomial 53,[107, 23, 105, 129, 4, 128, 39],⟨areaIndex (5,8,9),true,(33629/200000)⟩⟩,
   .regular ⟨.polynomial 26,[153, 6, 132, 25, 29, 113, 96],⟨areaIndex (0,3,7),true,(65803/500000)⟩⟩, .regular ⟨.polynomial 27,[15, 6, 20, 38, 26, 109, 22],⟨areaIndex (4,8,9),true,(104787/500000)⟩⟩,
   .regular ⟨.polynomial 28,[146, 108, 14, 38, 27, 110, 103],⟨areaIndex (4,7,8),true,(105721/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 39, 0],⟨areaIndex (0,4,7),true,(346547/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 40, 112],⟨areaIndex (0,5,7),true,(98651/250000)⟩⟩, .regular ⟨.polynomial 32,[106, 143, 10],⟨areaIndex (0,5,7),false,(59917/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(59917/100000)⟩, ⟨areaIndex (0,5,7),true,(98651/250000)⟩, ⟨areaIndex (0,4,7),true,(346547/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(105721/1000000)⟩, ⟨areaIndex (4,8,9),true,(104787/500000)⟩, ⟨areaIndex (0,3,7),true,(65803/500000)⟩,
   ⟨areaIndex (5,8,9),true,(33629/200000)⟩, ⟨areaIndex (0,5,8),true,(4137/25000)⟩, ⟨areaIndex (1,5,8),true,(169801/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(195127/1000000)⟩, ⟨areaIndex (5,8,9),true,(82339/500000)⟩, ⟨areaIndex (5,7,9),true,(160573/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[9, 135, 125],⟨areaIndex (1,2,4),true,(381127/1000000)⟩⟩, .regular ⟨.polynomial 54,[140, 23, 102],⟨areaIndex (3,5,9),true,(67213/500000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 55, 116],⟨areaIndex (1,5,7),true,(387629/1000000)⟩⟩, .regular ⟨.polynomial 55,[56, 17, 115],⟨areaIndex (1,8,9),true,(329117/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[127, 19, 118],⟨areaIndex (2,5,7),true,(143513/500000)⟩⟩, .regular ⟨.polynomial 39,[103, 18, 16],⟨areaIndex (2,5,7),false,(102001/200000)⟩⟩,
   .regular ⟨.polynomial 40,[30],⟨areaIndex (1,2,5),true,(317987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[117, 24, 14, 158, 42, 145, 4],⟨areaIndex (1,7,8),true,(663/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[117, 125, 152, 13, 168, 32, 148],⟨areaIndex (1,2,7),true,(133389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[117, 21, 153, 11, 167, 111],⟨areaIndex (1,4,7),false,(275617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[118, 22, 154, 12, 164, 40],⟨areaIndex (1,7,9),true,(114791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[119, 15, 36, 31, 171, 10, 151],⟨areaIndex (1,2,8),true,(208101/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(208101/1000000)⟩, ⟨areaIndex (1,7,9),true,(114791/1000000)⟩, ⟨areaIndex (1,4,7),false,(275617/500000)⟩,
   ⟨areaIndex (1,2,7),true,(133389/1000000)⟩, ⟨areaIndex (1,7,8),true,(663/5000)⟩, ⟨areaIndex (1,2,5),true,(317987/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(102001/200000)⟩, ⟨areaIndex (2,5,7),true,(143513/500000)⟩, ⟨areaIndex (1,8,9),true,(329117/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(387629/1000000)⟩, ⟨areaIndex (3,5,9),true,(67213/500000)⟩, ⟨areaIndex (1,2,4),true,(381127/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[120, 16, 37, 32, 119, 30],⟨areaIndex (5,8,9),false,(178949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[13, 127, 55, 20, 32, 7],⟨areaIndex (2,5,8),false,(134749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[14, 128, 56, 21, 45, 32, 26],⟨areaIndex (4,8,9),true,(54549/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[122, 26, 159, 16, 167, 137],⟨areaIndex (2,7,9),true,(6173/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[123, 22, 41, 23, 173, 117],⟨areaIndex (1,5,8),false,(96893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,5, false⟩,[57, 129, 161, 59, 174, 0, 118],⟨areaIndex (1,5,7),false,(648829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[58, 130, 162, 60, 37, 4, 116],⟨areaIndex (2,5,7),false,(244009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[59, 131, 163, 61, 50, 4],⟨areaIndex (4,7,9),true,(87191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[123, 137, 9, 158, 54, 171, 45],⟨areaIndex (0,7,8),true,(141553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[123, 6, 17, 156, 175, 129],⟨areaIndex (0,8,9),false,(236861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[124, 7, 18, 157, 124],⟨areaIndex (1,8,9),false,(68439/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[5, 137, 15, 31, 162, 111],⟨areaIndex (3,5,8),true,(89683/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(89683/500000)⟩, ⟨areaIndex (1,8,9),false,(68439/125000)⟩, ⟨areaIndex (0,8,9),false,(236861/500000)⟩,
   ⟨areaIndex (0,7,8),true,(141553/1000000)⟩, ⟨areaIndex (4,7,9),true,(87191/500000)⟩, ⟨areaIndex (2,5,7),false,(244009/500000)⟩,
   ⟨areaIndex (1,5,7),false,(648829/1000000)⟩, ⟨areaIndex (1,5,8),false,(96893/250000)⟩, ⟨areaIndex (2,7,9),true,(6173/50000)⟩,
   ⟨areaIndex (4,8,9),true,(54549/250000)⟩, ⟨areaIndex (2,5,8),false,(134749/500000)⟩, ⟨areaIndex (5,8,9),false,(178949/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[1, 136, 13, 16, 163, 0, 22],⟨areaIndex (3,5,7),true,(256079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[79, 0, 20, 154, 185, 184, 182],⟨areaIndex (0,1,7),true,(3239/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 140, 41, 149, 156, 1],⟨areaIndex (3,5,8),true,(95233/500000)⟩⟩, .regular ⟨.polynomial 42,[30, 139],⟨areaIndex (0,4,9),true,(705571/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 140],⟨areaIndex (1,4,9),true,(705571/1000000)⟩⟩, .regular ⟨.polynomial 0,[137, 173, 9],⟨areaIndex (0,4,7),false,(538973/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 174, 142],⟨areaIndex (0,8,9),true,(327553/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 169, 160],⟨areaIndex (1,2,3),true,(319389/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 167, 157],⟨areaIndex (1,2,4),true,(394101/1000000)⟩⟩, .regular ⟨.polynomial 46,[171, 22, 150],⟨areaIndex (1,3,9),true,(300791/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[49, 18, 146],⟨areaIndex (2,8,9),true,(158743/500000)⟩⟩, .regular ⟨.polynomial 57,[3, 30, 28, 164, 89],⟨areaIndex (1,2,7),true,(133677/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(133677/1000000)⟩, ⟨areaIndex (2,8,9),true,(158743/500000)⟩, ⟨areaIndex (1,3,9),true,(300791/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(394101/1000000)⟩, ⟨areaIndex (1,2,3),true,(319389/1000000)⟩, ⟨areaIndex (0,8,9),true,(327553/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(538973/1000000)⟩, ⟨areaIndex (1,4,9),true,(705571/1000000)⟩, ⟨areaIndex (0,4,9),true,(705571/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95233/500000)⟩, ⟨areaIndex (0,1,7),true,(3239/25000)⟩, ⟨areaIndex (3,5,7),true,(256079/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 48,[194, 21, 8, 171, 138],⟨areaIndex (0,4,8),true,(107227/1000000)⟩⟩, .regular ⟨.polynomial 49,[194, 159, 183, 30, 138],⟨areaIndex (0,2,5),true,(298687/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[164, 36, 160, 158, 92],⟨areaIndex (4,5,9),true,(11251/100000)⟩⟩, .regular ⟨.polynomial 15,[162, 151, 4, 153, 26],⟨areaIndex (2,7,8),true,(21333/200000)⟩⟩,
   .regular ⟨.polynomial 51,[194, 20, 184, 11, 148],⟨areaIndex (1,7,9),true,(14471/125000)⟩⟩, .regular ⟨.polynomial 17,[13, 153, 185, 26, 19],⟨areaIndex (4,7,9),true,(181351/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[188, 154, 186, 48, 20],⟨areaIndex (5,7,9),true,(84627/500000)⟩⟩, .regular ⟨.polynomial 19,[157, 15, 155, 193, 0, 6, 13],⟨areaIndex (5,8,9),true,(6963/40000)⟩⟩,
   .regular ⟨.polynomial 22,[180, 13, 160, 198, 179, 190, 152],⟨areaIndex (1,5,8),true,(34201/200000)⟩⟩, .regular ⟨.polynomial 24,[1, 203, 14, 181, 191, 180, 147],⟨areaIndex (0,5,8),true,(167937/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[160, 17, 158, 182, 3, 181, 36],⟨areaIndex (5,8,9),true,(35551/200000)⟩⟩, .regular ⟨.polynomial 28,[197, 159, 8, 26, 19, 161, 154],⟨areaIndex (4,7,8),true,(107417/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(107417/1000000)⟩, ⟨areaIndex (5,8,9),true,(35551/200000)⟩, ⟨areaIndex (0,5,8),true,(167937/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(34201/200000)⟩, ⟨areaIndex (5,8,9),true,(6963/40000)⟩, ⟨areaIndex (5,7,9),true,(84627/500000)⟩,
   ⟨areaIndex (4,7,9),true,(181351/1000000)⟩, ⟨areaIndex (1,7,9),true,(14471/125000)⟩, ⟨areaIndex (2,7,8),true,(21333/200000)⟩,
   ⟨areaIndex (4,5,9),true,(11251/100000)⟩, ⟨areaIndex (0,2,5),true,(298687/1000000)⟩, ⟨areaIndex (0,4,8),true,(107227/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[11, 27, 0],⟨areaIndex (0,4,7),true,(356197/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 28, 163],⟨areaIndex (0,5,7),true,(40249/100000)⟩⟩,
   .regular ⟨.polynomial 32,[157, 194, 7],⟨areaIndex (0,5,7),false,(590489/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 189, 180],⟨areaIndex (1,2,3),true,(319677/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[191, 18, 153],⟨areaIndex (3,5,9),true,(141023/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 45, 167],⟨areaIndex (1,5,7),true,(79321/200000)⟩⟩,
   .regular ⟨.polynomial 55,[46, 13, 166],⟨areaIndex (1,8,9),true,(42671/125000)⟩⟩, .regular ⟨.polynomial 38,[178, 15, 169],⟨areaIndex (2,5,7),true,(58533/200000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (1,2,5),true,(319677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[167, 30, 11, 208, 31, 195, 3],⟨areaIndex (1,7,8),true,(134277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[166, 16, 202, 9, 216, 160],⟨areaIndex (1,4,7),false,(67409/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[167, 17, 203, 10, 213, 30],⟨areaIndex (1,7,9),true,(58571/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(58571/500000)⟩, ⟨areaIndex (1,4,7),false,(67409/125000)⟩, ⟨areaIndex (1,7,8),true,(134277/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(319677/1000000)⟩, ⟨areaIndex (2,5,7),true,(58533/200000)⟩, ⟨areaIndex (1,8,9),true,(42671/125000)⟩,
   ⟨areaIndex (1,5,7),true,(79321/200000)⟩, ⟨areaIndex (3,5,9),true,(141023/1000000)⟩, ⟨areaIndex (1,2,3),true,(319677/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(590489/1000000)⟩, ⟨areaIndex (0,5,7),true,(40249/100000)⟩, ⟨areaIndex (0,4,7),true,(356197/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[168, 45, 29, 23, 220, 27, 200],⟨areaIndex (1,2,8),true,(215311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[169, 46, 30, 24, 168, 22],⟨areaIndex (5,8,9),false,(21703/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[11, 176, 41, 16, 24, 43],⟨areaIndex (2,5,8),false,(247127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 177, 42, 17, 35, 24, 21],⟨areaIndex (4,8,9),true,(225493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[171, 21, 208, 14, 216, 186],⟨areaIndex (2,7,9),true,(126043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[43, 177, 209, 44, 27, 2, 163],⟨areaIndex (2,5,7),false,(471541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[44, 178, 210, 45, 38, 2],⟨areaIndex (4,7,9),true,(2856/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[170, 184, 7, 205, 101, 218, 36],⟨areaIndex (0,7,8),true,(142647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[170, 4, 13, 203, 222, 176],⟨areaIndex (0,8,9),false,(465519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[171, 5, 14, 204, 171],⟨areaIndex (1,8,9),false,(108043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 182, 10, 12, 209, 43, 17],⟨areaIndex (3,5,7),true,(66089/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[125, 0, 15, 200, 231, 230, 228],⟨areaIndex (0,1,7),true,(65139/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(65139/500000)⟩, ⟨areaIndex (3,5,7),true,(66089/250000)⟩, ⟨areaIndex (1,8,9),false,(108043/200000)⟩,
   ⟨areaIndex (0,8,9),false,(465519/1000000)⟩, ⟨areaIndex (0,7,8),true,(142647/1000000)⟩, ⟨areaIndex (4,7,9),true,(2856/15625)⟩,
   ⟨areaIndex (2,5,7),false,(471541/1000000)⟩, ⟨areaIndex (2,7,9),true,(126043/1000000)⟩, ⟨areaIndex (4,8,9),true,(225493/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(247127/1000000)⟩, ⟨areaIndex (5,8,9),false,(21703/62500)⟩, ⟨areaIndex (1,2,8),true,(215311/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[126, 1, 16, 201, 20, 15],⟨areaIndex (1,2,7),true,(135929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 187, 33, 196, 203, 2],⟨areaIndex (3,5,8),true,(99377/500000)⟩⟩,
   .regular ⟨.polynomial 42,[26, 186],⟨areaIndex (0,4,9),true,(707267/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 187],⟨areaIndex (1,4,9),true,(707267/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[184, 220, 9],⟨areaIndex (0,4,7),false,(530571/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 221, 189],⟨areaIndex (0,8,9),true,(328647/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 216, 207],⟨areaIndex (1,2,3),true,(321929/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 214, 204],⟨areaIndex (1,2,4),true,(401311/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[218, 20, 197],⟨areaIndex (1,3,9),true,(151571/500000)⟩⟩, .regular ⟨.polynomial 58,[23, 21, 193],⟨areaIndex (1,8,9),true,(344419/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 17, 194],⟨areaIndex (2,8,9),true,(81427/250000)⟩⟩, .regular ⟨.polynomial 57,[4, 27, 26, 212, 137],⟨areaIndex (1,2,7),true,(8541/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(8541/62500)⟩, ⟨areaIndex (2,8,9),true,(81427/250000)⟩, ⟨areaIndex (1,8,9),true,(344419/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(151571/500000)⟩, ⟨areaIndex (1,2,4),true,(401311/1000000)⟩, ⟨areaIndex (1,2,3),true,(321929/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(328647/1000000)⟩, ⟨areaIndex (0,4,7),false,(530571/1000000)⟩, ⟨areaIndex (1,4,9),true,(707267/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(707267/1000000)⟩, ⟨areaIndex (3,5,8),true,(99377/500000)⟩, ⟨areaIndex (1,2,7),true,(135929/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[242, 20, 9, 219, 186],⟨areaIndex (0,4,8),true,(108441/1000000)⟩⟩, .regular ⟨.polynomial 49,[242, 207, 231, 28, 186],⟨areaIndex (0,2,5),true,(59983/200000)⟩⟩,
   .regular ⟨.polynomial 10,[212, 33, 208, 206, 140],⟨areaIndex (4,5,9),true,(114539/1000000)⟩⟩, .regular ⟨.polynomial 14,[42, 199, 5, 201, 25],⟨areaIndex (1,7,8),true,(3451/25000)⟩⟩,
   .regular ⟨.polynomial 15,[211, 200, 5, 202, 26],⟨areaIndex (2,7,8),true,(56069/500000)⟩⟩, .regular ⟨.polynomial 51,[243, 22, 233, 13, 197],⟨areaIndex (1,7,9),true,(117621/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 202, 234, 26, 21],⟨areaIndex (4,7,9),true,(23293/125000)⟩⟩, .regular ⟨.polynomial 52,[237, 203, 235, 44, 22],⟨areaIndex (5,7,9),true,(43539/250000)⟩⟩,
   .regular ⟨.polynomial 19,[206, 17, 204, 242, 0, 7, 15],⟨areaIndex (5,8,9),true,(89259/500000)⟩⟩, .regular ⟨.polynomial 22,[229, 15, 209, 247, 228, 239, 201],⟨areaIndex (1,5,8),true,(171247/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 252, 16, 230, 240, 229, 196],⟨areaIndex (0,5,8),true,(168793/1000000)⟩⟩, .regular ⟨.polynomial 53,[209, 19, 207, 231, 3, 230, 36],⟨areaIndex (5,8,9),true,(45709/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(45709/250000)⟩, ⟨areaIndex (0,5,8),true,(168793/1000000)⟩, ⟨areaIndex (1,5,8),true,(171247/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(89259/500000)⟩, ⟨areaIndex (5,7,9),true,(43539/250000)⟩, ⟨areaIndex (4,7,9),true,(23293/125000)⟩,
   ⟨areaIndex (1,7,9),true,(117621/1000000)⟩, ⟨areaIndex (2,7,8),true,(56069/500000)⟩, ⟨areaIndex (1,7,8),true,(3451/25000)⟩,
   ⟨areaIndex (4,5,9),true,(114539/1000000)⟩, ⟨areaIndex (0,2,5),true,(59983/200000)⟩, ⟨areaIndex (0,4,8),true,(108441/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[255, 5, 234, 21, 24, 215, 198],⟨areaIndex (0,3,7),true,(3399/25000)⟩⟩, .regular ⟨.polynomial 28,[247, 209, 10, 29, 22, 211, 204],⟨areaIndex (4,7,8),true,(54043/500000)⟩⟩,
   .regular ⟨.polynomial 59,[1, 242, 215],⟨areaIndex (0,3,9),true,(8049/25000)⟩⟩, .regular ⟨.polynomial 30,[14, 31, 1],⟨areaIndex (0,4,7),true,(179587/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 32, 214],⟨areaIndex (0,5,7),true,(10111/25000)⟩⟩, .regular ⟨.polynomial 32,[208, 245, 9],⟨areaIndex (0,5,7),false,(585587/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[209, 24, 6],⟨areaIndex (0,5,8),false,(17063/50000)⟩⟩, .regular ⟨.polynomial 34,[19, 241, 232],⟨areaIndex (1,2,3),true,(10083/31250)⟩⟩,
   .regular ⟨.polynomial 54,[243, 23, 205],⟨areaIndex (3,5,9),true,(71687/500000)⟩⟩, .regular ⟨.polynomial 55,[17, 15, 217],⟨areaIndex (1,8,9),true,(348661/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[229, 17, 220],⟨areaIndex (2,5,7),true,(149069/500000)⟩⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (1,2,5),true,(10083/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(10083/31250)⟩, ⟨areaIndex (2,5,7),true,(149069/500000)⟩, ⟨areaIndex (1,8,9),true,(348661/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(71687/500000)⟩, ⟨areaIndex (1,2,3),true,(10083/31250)⟩, ⟨areaIndex (0,5,8),false,(17063/50000)⟩,
   ⟨areaIndex (0,5,7),false,(585587/1000000)⟩, ⟨areaIndex (0,5,7),true,(10111/25000)⟩, ⟨areaIndex (0,4,7),true,(179587/500000)⟩,
   ⟨areaIndex (0,3,9),true,(8049/25000)⟩, ⟨areaIndex (4,7,8),true,(54043/500000)⟩, ⟨areaIndex (0,3,7),true,(3399/25000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[216, 17, 252, 8, 266, 210],⟨areaIndex (1,4,7),false,(133301/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[217, 18, 253, 9, 263, 33],⟨areaIndex (1,7,9),true,(118323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[218, 46, 32, 25, 270, 30, 250],⟨areaIndex (1,2,8),true,(109329/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[219, 47, 33, 26, 218, 24],⟨areaIndex (5,8,9),false,(85957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[10, 226, 44, 17, 26, 46],⟨areaIndex (2,5,8),false,(234157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[11, 227, 45, 18, 14, 8, 230],⟨areaIndex (3,8,9),true,(141633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 228, 46, 19, 39, 27, 23],⟨areaIndex (4,8,9),true,(22937/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[222, 23, 259, 14, 267, 237],⟨areaIndex (2,7,9),true,(63751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,5, false⟩,[47, 228, 260, 48, 13, 223],⟨areaIndex (0,5,7),false,(290101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[48, 229, 261, 49, 31, 4, 215],⟨areaIndex (2,5,7),false,(1447/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[49, 230, 262, 50, 43, 3],⟨areaIndex (4,7,9),true,(93559/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[222, 236, 9, 257, 153, 270, 41],⟨areaIndex (0,7,8),true,(35717/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(35717/250000)⟩, ⟨areaIndex (4,7,9),true,(93559/500000)⟩, ⟨areaIndex (2,5,7),false,(1447/3125)⟩,
   ⟨areaIndex (0,5,7),false,(290101/500000)⟩, ⟨areaIndex (2,7,9),true,(63751/500000)⟩, ⟨areaIndex (4,8,9),true,(22937/100000)⟩,
   ⟨areaIndex (3,8,9),true,(141633/1000000)⟩, ⟨areaIndex (2,5,8),false,(234157/1000000)⟩, ⟨areaIndex (5,8,9),false,(85957/250000)⟩,
   ⟨areaIndex (1,2,8),true,(109329/500000)⟩, ⟨areaIndex (1,7,9),true,(118323/1000000)⟩, ⟨areaIndex (1,4,7),false,(133301/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[222, 5, 14, 255, 274, 228],⟨areaIndex (0,8,9),false,(11529/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[223, 6, 15, 256, 223],⟨areaIndex (1,8,9),false,(268169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 234, 12, 34, 261, 48, 17],⟨areaIndex (3,5,7),true,(26861/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[177, 0, 16, 252, 283, 282, 280],⟨areaIndex (0,1,7),true,(5239/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[178, 1, 17, 253, 20, 16],⟨areaIndex (1,2,7),true,(139143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 239, 36, 248, 255, 2],⟨areaIndex (3,5,8),true,(101629/500000)⟩⟩,
   .regular ⟨.polynomial 42,[28, 238],⟨areaIndex (0,4,9),true,(22123/31250)⟩⟩, .regular ⟨.polynomial 43,[29, 239],⟨areaIndex (1,4,9),true,(22123/31250)⟩⟩,
   .regular ⟨.polynomial 3,[8, 272, 240],⟨areaIndex (0,8,9),true,(82217/250000)⟩⟩, .regular ⟨.polynomial 44,[4, 267, 258],⟨areaIndex (1,2,3),true,(325143/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 265, 255],⟨areaIndex (1,2,4),true,(202329/500000)⟩⟩, .regular ⟨.polynomial 46,[269, 21, 248],⟨areaIndex (1,3,9),true,(304323/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(304323/1000000)⟩, ⟨areaIndex (1,2,4),true,(202329/500000)⟩, ⟨areaIndex (1,2,3),true,(325143/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(82217/250000)⟩, ⟨areaIndex (1,4,9),true,(22123/31250)⟩, ⟨areaIndex (0,4,9),true,(22123/31250)⟩,
   ⟨areaIndex (3,5,8),true,(101629/500000)⟩, ⟨areaIndex (1,2,7),true,(139143/1000000)⟩, ⟨areaIndex (0,1,7),true,(5239/40000)⟩,
   ⟨areaIndex (3,5,7),true,(26861/100000)⟩, ⟨areaIndex (1,8,9),false,(268169/500000)⟩, ⟨areaIndex (0,8,9),false,(11529/25000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 58,[44, 22, 244],⟨areaIndex (1,8,9),true,(349363/1000000)⟩⟩, .regular ⟨.polynomial 56,[44, 17, 245],⟨areaIndex (2,8,9),true,(2079/6250)⟩⟩,
   .regular ⟨.polynomial 57,[4, 27, 26, 263, 188],⟨areaIndex (1,2,7),true,(3499/25000)⟩⟩, .regular ⟨.polynomial 48,[293, 20, 8, 270, 237],⟨areaIndex (0,4,8),true,(109061/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[293, 258, 282, 28, 237],⟨areaIndex (0,2,5),true,(944/3125)⟩⟩, .regular ⟨.polynomial 10,[263, 32, 259, 257, 191],⟨areaIndex (4,5,9),true,(57631/500000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 250, 5, 252, 26],⟨areaIndex (1,7,8),true,(8801/62500)⟩⟩, .regular ⟨.polynomial 15,[262, 251, 5, 253, 27],⟨areaIndex (2,7,8),true,(14391/125000)⟩⟩,
   .regular ⟨.polynomial 51,[294, 21, 284, 12, 248],⟨areaIndex (1,7,9),true,(14819/125000)⟩⟩, .regular ⟨.polynomial 61,[42, 253, 285, 27, 20],⟨areaIndex (3,7,9),true,(9349/100000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 254, 286, 27, 21],⟨areaIndex (4,7,9),true,(94511/500000)⟩⟩, .regular ⟨.polynomial 52,[289, 255, 287, 47, 22],⟨areaIndex (5,7,9),true,(176827/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(176827/1000000)⟩, ⟨areaIndex (4,7,9),true,(94511/500000)⟩, ⟨areaIndex (3,7,9),true,(9349/100000)⟩,
   ⟨areaIndex (1,7,9),true,(14819/125000)⟩, ⟨areaIndex (2,7,8),true,(14391/125000)⟩, ⟨areaIndex (1,7,8),true,(8801/62500)⟩,
   ⟨areaIndex (4,5,9),true,(57631/500000)⟩, ⟨areaIndex (0,2,5),true,(944/3125)⟩, ⟨areaIndex (0,4,8),true,(109061/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3499/25000)⟩, ⟨areaIndex (2,8,9),true,(2079/6250)⟩, ⟨areaIndex (1,8,9),true,(349363/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[280, 15, 260, 298, 279, 290, 252],⟨areaIndex (1,5,8),true,(5353/31250)⟩⟩, .regular ⟨.polynomial 24,[49, 303, 16, 281, 291, 280, 247],⟨areaIndex (0,5,8),true,(21181/125000)⟩⟩,
   .regular ⟨.polynomial 53,[260, 18, 258, 282, 2, 281, 37],⟨areaIndex (5,8,9),true,(185499/1000000)⟩⟩, .regular ⟨.polynomial 26,[306, 4, 285, 20, 23, 266, 249],⟨areaIndex (0,3,7),true,(68379/500000)⟩⟩,
   .regular ⟨.polynomial 28,[298, 260, 10, 28, 21, 262, 255],⟨areaIndex (4,7,8),true,(108309/1000000)⟩⟩, .regular ⟨.polynomial 59,[1, 293, 7],⟨areaIndex (0,3,9),true,(20203/62500)⟩⟩,
   .regular ⟨.polynomial 30,[14, 30, 1],⟨areaIndex (0,4,7),true,(180119/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 31, 265],⟨areaIndex (0,5,7),true,(101329/250000)⟩⟩,
   .regular ⟨.polynomial 60,[259, 23, 5],⟨areaIndex (0,5,8),false,(42297/125000)⟩⟩, .regular ⟨.polynomial 34,[18, 291, 282],⟨areaIndex (1,2,3),true,(8149/25000)⟩⟩,
   .regular ⟨.polynomial 54,[293, 22, 255],⟨areaIndex (3,5,9),true,(28911/200000)⟩⟩, .regular ⟨.polynomial 55,[16, 14, 267],⟨areaIndex (1,8,9),true,(22023/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(22023/62500)⟩, ⟨areaIndex (3,5,9),true,(28911/200000)⟩, ⟨areaIndex (1,2,3),true,(8149/25000)⟩,
   ⟨areaIndex (0,5,8),false,(42297/125000)⟩, ⟨areaIndex (0,5,7),true,(101329/250000)⟩, ⟨areaIndex (0,4,7),true,(180119/500000)⟩,
   ⟨areaIndex (0,3,9),true,(20203/62500)⟩, ⟨areaIndex (4,7,8),true,(108309/1000000)⟩, ⟨areaIndex (0,3,7),true,(68379/500000)⟩,
   ⟨areaIndex (5,8,9),true,(185499/1000000)⟩, ⟨areaIndex (0,5,8),true,(21181/125000)⟩, ⟨areaIndex (1,5,8),true,(5353/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[279, 16, 270],⟨areaIndex (2,5,7),true,(37641/125000)⟩⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (1,2,5),true,(8149/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[266, 15, 302, 7, 316, 260],⟨areaIndex (1,4,7),false,(10599/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[267, 16, 303, 8, 313, 31],⟨areaIndex (1,7,9),true,(7433/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[268, 45, 31, 24, 320, 29, 300],⟨areaIndex (1,2,8),true,(55027/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[269, 46, 32, 25, 268, 23],⟨areaIndex (5,8,9),false,(85653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[45, 276, 42, 16, 25, 44],⟨areaIndex (2,5,8),false,(113191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[46, 277, 43, 17, 13, 8, 21],⟨areaIndex (3,8,9),true,(142891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[47, 278, 44, 18, 37, 26, 21],⟨areaIndex (4,8,9),true,(115901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[272, 21, 309, 13, 317, 287],⟨areaIndex (2,7,9),true,(16037/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,5, false⟩,[45, 278, 310, 46, 13, 273],⟨areaIndex (0,5,7),false,(115409/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[46, 279, 311, 47, 30, 4, 265],⟨areaIndex (2,5,7),false,(114479/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(114479/250000)⟩, ⟨areaIndex (0,5,7),false,(115409/200000)⟩, ⟨areaIndex (2,7,9),true,(16037/125000)⟩,
   ⟨areaIndex (4,8,9),true,(115901/500000)⟩, ⟨areaIndex (3,8,9),true,(142891/1000000)⟩, ⟨areaIndex (2,5,8),false,(113191/500000)⟩,
   ⟨areaIndex (5,8,9),false,(85653/250000)⟩, ⟨areaIndex (1,2,8),true,(55027/250000)⟩, ⟨areaIndex (1,7,9),true,(7433/62500)⟩,
   ⟨areaIndex (1,4,7),false,(10599/20000)⟩, ⟨areaIndex (1,2,5),true,(8149/25000)⟩, ⟨areaIndex (2,5,7),true,(37641/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[47, 280, 312, 48, 18, 4],⟨areaIndex (3,7,9),true,(23501/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[48, 281, 313, 49, 42, 4],⟨areaIndex (4,7,9),true,(23689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[273, 1, 10, 308, 204, 321, 41],⟨areaIndex (0,7,8),true,(71469/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[273, 6, 15, 306, 325, 279],⟨areaIndex (0,8,9),false,(229213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[274, 7, 16, 307, 274],⟨areaIndex (1,8,9),false,(266953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 285, 13, 34, 312, 47, 18],⟨areaIndex (3,5,7),true,(135479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[228, 0, 17, 303, 334, 333, 331],⟨areaIndex (0,1,7),true,(32839/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[229, 1, 18, 304, 21, 17],⟨areaIndex (1,2,7),true,(70821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 290, 36, 299, 306, 2],⟨areaIndex (3,5,8),true,(206009/1000000)⟩⟩, .regular ⟨.polynomial 42,[28, 289],⟨areaIndex (0,4,9),true,(708159/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 290],⟨areaIndex (1,4,9),true,(708159/1000000)⟩⟩, .regular ⟨.polynomial 62,[31, 323, 10],⟨areaIndex (0,3,9),true,(161881/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(161881/500000)⟩, ⟨areaIndex (1,4,9),true,(708159/1000000)⟩, ⟨areaIndex (0,4,9),true,(708159/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(206009/1000000)⟩, ⟨areaIndex (1,2,7),true,(70821/500000)⟩, ⟨areaIndex (0,1,7),true,(32839/250000)⟩,
   ⟨areaIndex (3,5,7),true,(135479/500000)⟩, ⟨areaIndex (1,8,9),false,(266953/500000)⟩, ⟨areaIndex (0,8,9),false,(229213/500000)⟩,
   ⟨areaIndex (0,7,8),true,(71469/500000)⟩, ⟨areaIndex (4,7,9),true,(23689/125000)⟩, ⟨areaIndex (3,7,9),true,(23501/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 3,[9, 324, 292],⟨areaIndex (0,8,9),true,(164469/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 319, 310],⟨areaIndex (1,2,3),true,(163821/500000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 317, 307],⟨areaIndex (1,2,4),true,(101527/250000)⟩⟩, .regular ⟨.polynomial 46,[321, 23, 14],⟨areaIndex (1,3,9),true,(76483/250000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 24, 296],⟨areaIndex (1,8,9),true,(44093/125000)⟩⟩, .regular ⟨.polynomial 56,[45, 19, 297],⟨areaIndex (2,8,9),true,(42053/125000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 29, 28, 315, 240],⟨areaIndex (1,2,7),true,(142201/1000000)⟩⟩, .regular ⟨.polynomial 48,[345, 22, 9, 322, 289],⟨areaIndex (0,4,8),true,(109429/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[345, 310, 334, 30, 289],⟨areaIndex (0,2,5),true,(304481/1000000)⟩⟩, .regular ⟨.polynomial 10,[315, 34, 311, 309, 243],⟨areaIndex (4,5,9),true,(57813/500000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 302, 5, 304, 28],⟨areaIndex (1,7,8),true,(142247/1000000)⟩⟩, .regular ⟨.polynomial 15,[314, 303, 5, 305, 29],⟨areaIndex (2,7,8),true,(29141/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(29141/250000)⟩, ⟨areaIndex (1,7,8),true,(142247/1000000)⟩, ⟨areaIndex (4,5,9),true,(57813/500000)⟩,
   ⟨areaIndex (0,2,5),true,(304481/1000000)⟩, ⟨areaIndex (0,4,8),true,(109429/1000000)⟩, ⟨areaIndex (1,2,7),true,(142201/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(42053/125000)⟩, ⟨areaIndex (1,8,9),true,(44093/125000)⟩, ⟨areaIndex (1,3,9),true,(76483/250000)⟩,
   ⟨areaIndex (1,2,4),true,(101527/250000)⟩, ⟨areaIndex (1,2,3),true,(163821/500000)⟩, ⟨areaIndex (0,8,9),true,(164469/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 51,[346, 22, 336, 13, 300],⟨areaIndex (1,7,9),true,(2381/20000)⟩⟩, .regular ⟨.polynomial 61,[13, 305, 337, 29, 21],⟨areaIndex (3,7,9),true,(23667/250000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 306, 338, 29, 22],⟨areaIndex (4,7,9),true,(5959/31250)⟩⟩, .regular ⟨.polynomial 52,[341, 307, 339, 48, 23],⟨areaIndex (5,7,9),true,(89211/500000)⟩⟩,
   .regular ⟨.polynomial 22,[332, 15, 312, 350, 331, 342, 304],⟨areaIndex (1,5,8),true,(10707/62500)⟩⟩, .regular ⟨.polynomial 24,[50, 355, 16, 333, 343, 332, 299],⟨areaIndex (0,5,8),true,(169839/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[312, 19, 310, 334, 2, 333, 39],⟨areaIndex (5,8,9),true,(186957/1000000)⟩⟩, .regular ⟨.polynomial 26,[358, 4, 337, 21, 24, 318, 301],⟨areaIndex (0,3,7),true,(34307/250000)⟩⟩,
   .regular ⟨.polynomial 28,[350, 312, 10, 29, 22, 314, 307],⟨areaIndex (4,7,8),true,(27101/250000)⟩⟩, .regular ⟨.polynomial 59,[1, 345, 7],⟨areaIndex (0,3,9),true,(10153/31250)⟩⟩,
   .regular ⟨.polynomial 30,[14, 31, 1],⟨areaIndex (0,4,7),true,(360771/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 32, 317],⟨areaIndex (0,5,7),true,(405777/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(405777/1000000)⟩, ⟨areaIndex (0,4,7),true,(360771/1000000)⟩, ⟨areaIndex (0,3,9),true,(10153/31250)⟩,
   ⟨areaIndex (4,7,8),true,(27101/250000)⟩, ⟨areaIndex (0,3,7),true,(34307/250000)⟩, ⟨areaIndex (5,8,9),true,(186957/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(169839/1000000)⟩, ⟨areaIndex (1,5,8),true,(10707/62500)⟩, ⟨areaIndex (5,7,9),true,(89211/500000)⟩,
   ⟨areaIndex (4,7,9),true,(5959/31250)⟩, ⟨areaIndex (3,7,9),true,(23667/250000)⟩, ⟨areaIndex (1,7,9),true,(2381/20000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 60,[311, 23, 5],⟨areaIndex (0,5,8),false,(21053/62500)⟩⟩, .regular ⟨.polynomial 34,[18, 343, 334],⟨areaIndex (1,2,3),true,(328201/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[345, 22, 307],⟨areaIndex (3,5,9),true,(36541/250000)⟩⟩, .regular ⟨.polynomial 55,[16, 14, 319],⟨areaIndex (1,8,9),true,(354297/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[331, 16, 322],⟨areaIndex (2,5,7),true,(75641/250000)⟩⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (1,2,5),true,(328201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[318, 15, 354, 7, 368, 312],⟨areaIndex (1,4,7),false,(21117/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[319, 16, 355, 8, 365, 32],⟨areaIndex (1,7,9),true,(59641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[320, 47, 31, 24, 372, 29, 352],⟨areaIndex (1,2,8),true,(110363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[321, 48, 32, 25, 320, 23],⟨areaIndex (5,8,9),false,(34199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[47, 328, 43, 16, 25, 46],⟨areaIndex (2,5,8),false,(44323/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[48, 329, 44, 17, 13, 8, 21],⟨areaIndex (3,8,9),true,(9033/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(9033/62500)⟩, ⟨areaIndex (2,5,8),false,(44323/200000)⟩, ⟨areaIndex (5,8,9),false,(34199/100000)⟩,
   ⟨areaIndex (1,2,8),true,(110363/500000)⟩, ⟨areaIndex (1,7,9),true,(59641/500000)⟩, ⟨areaIndex (1,4,7),false,(21117/40000)⟩,
   ⟨areaIndex (1,2,5),true,(328201/1000000)⟩, ⟨areaIndex (2,5,7),true,(75641/250000)⟩, ⟨areaIndex (1,8,9),true,(354297/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(36541/250000)⟩, ⟨areaIndex (1,2,3),true,(328201/1000000)⟩, ⟨areaIndex (0,5,8),false,(21053/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[49, 330, 45, 18, 38, 26, 21],⟨areaIndex (4,8,9),true,(116607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[324, 21, 361, 13, 369, 339],⟨areaIndex (2,7,9),true,(128771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,5, false⟩,[46, 330, 362, 47, 13, 325],⟨areaIndex (0,5,7),false,(575091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[47, 331, 363, 48, 30, 4, 317],⟨areaIndex (2,5,7),false,(454463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[48, 332, 364, 49, 18, 4],⟨areaIndex (3,7,9),true,(95231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[49, 333, 365, 50, 43, 4],⟨areaIndex (4,7,9),true,(95487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[325, 1, 10, 360, 256, 373, 41],⟨areaIndex (0,7,8),true,(142983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[325, 6, 15, 358, 377, 331],⟨areaIndex (0,8,9),false,(228419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[326, 7, 16, 359, 326],⟨areaIndex (1,8,9),false,(266247/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 337, 13, 34, 364, 48, 18],⟨areaIndex (3,5,7),true,(68229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[280, 0, 17, 355, 386, 385, 383],⟨areaIndex (0,1,7),true,(131539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[281, 1, 18, 356, 21, 17],⟨areaIndex (1,2,7),true,(4473/31250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4473/31250)⟩, ⟨areaIndex (0,1,7),true,(131539/1000000)⟩, ⟨areaIndex (3,5,7),true,(68229/250000)⟩,
   ⟨areaIndex (1,8,9),false,(266247/500000)⟩, ⟨areaIndex (0,8,9),false,(228419/500000)⟩, ⟨areaIndex (0,7,8),true,(142983/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(95487/500000)⟩, ⟨areaIndex (3,7,9),true,(95231/1000000)⟩, ⟨areaIndex (2,5,7),false,(454463/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(575091/1000000)⟩, ⟨areaIndex (2,7,9),true,(128771/1000000)⟩, ⟨areaIndex (4,8,9),true,(116607/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 342, 36, 351, 358, 2],⟨areaIndex (3,5,8),true,(8319/40000)⟩⟩, .regular ⟨.polynomial 42,[28, 341],⟨areaIndex (0,4,9),true,(354127/500000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 342],⟨areaIndex (1,4,9),true,(354127/500000)⟩⟩, .regular ⟨.polynomial 62,[31, 375, 10],⟨areaIndex (0,3,9),true,(325459/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 376, 344],⟨areaIndex (0,8,9),true,(328983/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 371, 362],⟨areaIndex (1,2,3),true,(20571/62500)⟩⟩,
   .regular ⟨.polynomial 45,[21, 369, 359],⟨areaIndex (1,2,4),true,(203363/500000)⟩⟩, .regular ⟨.polynomial 46,[373, 23, 14],⟨areaIndex (1,3,9),true,(307513/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 24, 348],⟨areaIndex (1,8,9),true,(354529/1000000)⟩⟩, .regular ⟨.polynomial 56,[45, 19, 349],⟨areaIndex (2,8,9),true,(67667/200000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 29, 28, 367, 292],⟨areaIndex (1,2,7),true,(17931/125000)⟩⟩, .regular ⟨.polynomial 48,[397, 22, 9, 374, 341],⟨areaIndex (0,4,8),true,(54819/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(54819/500000)⟩, ⟨areaIndex (1,2,7),true,(17931/125000)⟩, ⟨areaIndex (2,8,9),true,(67667/200000)⟩,
   ⟨areaIndex (1,8,9),true,(354529/1000000)⟩, ⟨areaIndex (1,3,9),true,(307513/1000000)⟩, ⟨areaIndex (1,2,4),true,(203363/500000)⟩,
   ⟨areaIndex (1,2,3),true,(20571/62500)⟩, ⟨areaIndex (0,8,9),true,(328983/1000000)⟩, ⟨areaIndex (0,3,9),true,(325459/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(354127/500000)⟩, ⟨areaIndex (0,4,9),true,(354127/500000)⟩, ⟨areaIndex (3,5,8),true,(8319/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 49,[397, 362, 386, 30, 341],⟨areaIndex (0,2,5),true,(30611/100000)⟩⟩, .regular ⟨.polynomial 10,[367, 34, 363, 361, 295],⟨areaIndex (4,5,9),true,(116121/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 354, 5, 356, 28],⟨areaIndex (1,7,8),true,(35749/250000)⟩⟩, .regular ⟨.polynomial 15,[366, 355, 5, 357, 29],⟨areaIndex (2,7,8),true,(7331/62500)⟩⟩,
   .regular ⟨.polynomial 51,[398, 22, 388, 13, 352],⟨areaIndex (1,7,9),true,(2387/20000)⟩⟩, .regular ⟨.polynomial 61,[13, 357, 389, 29, 21],⟨areaIndex (3,7,9),true,(23919/250000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 358, 390, 29, 22],⟨areaIndex (4,7,9),true,(191657/1000000)⟩⟩, .regular ⟨.polynomial 52,[393, 359, 391, 48, 23],⟨areaIndex (5,7,9),true,(179339/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[384, 15, 364, 402, 383, 394, 356],⟨areaIndex (1,5,8),true,(85661/500000)⟩⟩, .regular ⟨.polynomial 24,[50, 407, 16, 385, 395, 384, 351],⟨areaIndex (0,5,8),true,(85027/500000)⟩⟩,
   .regular ⟨.polynomial 53,[364, 19, 362, 386, 2, 385, 39],⟨areaIndex (5,8,9),true,(187853/1000000)⟩⟩, .regular ⟨.polynomial 26,[410, 4, 389, 21, 24, 370, 353],⟨areaIndex (0,3,7),true,(137493/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(137493/1000000)⟩, ⟨areaIndex (5,8,9),true,(187853/1000000)⟩, ⟨areaIndex (0,5,8),true,(85027/500000)⟩,
   ⟨areaIndex (1,5,8),true,(85661/500000)⟩, ⟨areaIndex (5,7,9),true,(179339/1000000)⟩, ⟨areaIndex (4,7,9),true,(191657/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(23919/250000)⟩, ⟨areaIndex (1,7,9),true,(2387/20000)⟩, ⟨areaIndex (2,7,8),true,(7331/62500)⟩,
   ⟨areaIndex (1,7,8),true,(35749/250000)⟩, ⟨areaIndex (4,5,9),true,(116121/1000000)⟩, ⟨areaIndex (0,2,5),true,(30611/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[402, 364, 10, 29, 22, 366, 359],⟨areaIndex (4,7,8),true,(13563/125000)⟩⟩, .regular ⟨.polynomial 59,[1, 397, 7],⟨areaIndex (0,3,9),true,(326169/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 31, 1],⟨areaIndex (0,4,7),true,(2889/8000)⟩⟩, .regular ⟨.polynomial 31,[5, 32, 369],⟨areaIndex (0,5,7),true,(406037/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[363, 23, 5],⟨areaIndex (0,5,8),false,(335907/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 395, 386],⟨areaIndex (1,2,3),true,(41181/125000)⟩⟩,
   .regular ⟨.polynomial 54,[397, 22, 359],⟨areaIndex (3,5,9),true,(29549/200000)⟩⟩, .regular ⟨.polynomial 55,[16, 14, 371],⟨areaIndex (1,8,9),true,(177673/500000)⟩⟩,
   .regular ⟨.polynomial 38,[383, 16, 374],⟨areaIndex (2,5,7),true,(4739/15625)⟩⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (1,2,5),true,(41181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[370, 15, 406, 7, 420, 364],⟨areaIndex (1,4,7),false,(131687/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[371, 16, 407, 8, 417, 32],⟨areaIndex (1,7,9),true,(29871/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(29871/250000)⟩, ⟨areaIndex (1,4,7),false,(131687/250000)⟩, ⟨areaIndex (1,2,5),true,(41181/125000)⟩,
   ⟨areaIndex (2,5,7),true,(4739/15625)⟩, ⟨areaIndex (1,8,9),true,(177673/500000)⟩, ⟨areaIndex (3,5,9),true,(29549/200000)⟩,
   ⟨areaIndex (1,2,3),true,(41181/125000)⟩, ⟨areaIndex (0,5,8),false,(335907/1000000)⟩, ⟨areaIndex (0,5,7),true,(406037/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(2889/8000)⟩, ⟨areaIndex (0,3,9),true,(326169/1000000)⟩, ⟨areaIndex (4,7,8),true,(13563/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[372, 47, 31, 24, 424, 29, 404],⟨areaIndex (1,2,8),true,(55249/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[373, 48, 32, 25, 372, 23],⟨areaIndex (5,8,9),false,(341513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[47, 380, 43, 16, 25, 46],⟨areaIndex (2,5,8),false,(218477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[48, 381, 44, 17, 13, 8, 21],⟨areaIndex (3,8,9),true,(29179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[49, 382, 45, 18, 38, 26, 21],⟨areaIndex (4,8,9),true,(58553/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[376, 21, 413, 13, 421, 391],⟨areaIndex (2,7,9),true,(32261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,5, false⟩,[46, 382, 414, 47, 13, 377],⟨areaIndex (0,5,7),false,(286967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[47, 383, 415, 48, 30, 4, 369],⟨areaIndex (2,5,7),false,(113079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[48, 384, 416, 49, 18, 4],⟨areaIndex (3,7,9),true,(96099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[49, 385, 417, 50, 43, 4],⟨areaIndex (4,7,9),true,(9593/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[377, 1, 10, 412, 308, 425, 41],⟨areaIndex (0,7,8),true,(28603/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[377, 6, 15, 410, 429, 383],⟨areaIndex (0,8,9),false,(455717/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(455717/1000000)⟩, ⟨areaIndex (0,7,8),true,(28603/200000)⟩, ⟨areaIndex (4,7,9),true,(9593/50000)⟩,
   ⟨areaIndex (3,7,9),true,(96099/1000000)⟩, ⟨areaIndex (2,5,7),false,(113079/250000)⟩, ⟨areaIndex (0,5,7),false,(286967/500000)⟩,
   ⟨areaIndex (2,7,9),true,(32261/250000)⟩, ⟨areaIndex (4,8,9),true,(58553/250000)⟩, ⟨areaIndex (3,8,9),true,(29179/200000)⟩,
   ⟨areaIndex (2,5,8),false,(218477/1000000)⟩, ⟨areaIndex (5,8,9),false,(341513/1000000)⟩, ⟨areaIndex (1,2,8),true,(55249/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[378, 7, 16, 411, 378],⟨areaIndex (1,8,9),false,(66437/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 389, 13, 34, 416, 48, 18],⟨areaIndex (3,5,7),true,(34321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[332, 0, 17, 407, 438, 437, 435],⟨areaIndex (0,1,7),true,(8227/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[333, 1, 18, 408, 21, 17],⟨areaIndex (1,2,7),true,(28789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 394, 36, 403, 410, 2],⟨areaIndex (3,5,8),true,(104651/500000)⟩⟩, .regular ⟨.polynomial 42,[28, 393],⟨areaIndex (0,4,9),true,(354177/500000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 394],⟨areaIndex (1,4,9),true,(354177/500000)⟩⟩, .regular ⟨.polynomial 62,[31, 427, 10],⟨areaIndex (0,3,9),true,(5103/15625)⟩⟩,
   .regular ⟨.polynomial 3,[9, 428, 396],⟨areaIndex (0,8,9),true,(65803/200000)⟩⟩, .regular ⟨.polynomial 44,[5, 423, 414],⟨areaIndex (1,2,3),true,(65989/200000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 421, 411],⟨areaIndex (1,2,4),true,(101749/250000)⟩⟩, .regular ⟨.polynomial 46,[425, 23, 14],⟨areaIndex (1,3,9),true,(308583/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(308583/1000000)⟩, ⟨areaIndex (1,2,4),true,(101749/250000)⟩, ⟨areaIndex (1,2,3),true,(65989/200000)⟩,
   ⟨areaIndex (0,8,9),true,(65803/200000)⟩, ⟨areaIndex (0,3,9),true,(5103/15625)⟩, ⟨areaIndex (1,4,9),true,(354177/500000)⟩,
   ⟨areaIndex (0,4,9),true,(354177/500000)⟩, ⟨areaIndex (3,5,8),true,(104651/500000)⟩, ⟨areaIndex (1,2,7),true,(28789/200000)⟩,
   ⟨areaIndex (0,1,7),true,(8227/62500)⟩, ⟨areaIndex (3,5,7),true,(34321/125000)⟩, ⟨areaIndex (1,8,9),false,(66437/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 58,[45, 24, 400],⟨areaIndex (1,8,9),true,(8887/25000)⟩⟩, .regular ⟨.polynomial 56,[45, 19, 401],⟨areaIndex (2,8,9),true,(16967/50000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 29, 28, 419, 344],⟨areaIndex (1,2,7),true,(9007/62500)⟩⟩, .regular ⟨.polynomial 48,[449, 22, 9, 426, 393],⟨areaIndex (0,4,8),true,(10979/100000)⟩⟩,
   .regular ⟨.polynomial 49,[449, 414, 438, 30, 393],⟨areaIndex (0,2,5),true,(38377/125000)⟩⟩, .regular ⟨.polynomial 10,[419, 34, 415, 413, 347],⟨areaIndex (4,5,9),true,(116607/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 406, 5, 408, 28],⟨areaIndex (1,7,8),true,(143457/1000000)⟩⟩, .regular ⟨.polynomial 15,[418, 407, 5, 409, 29],⟨areaIndex (2,7,8),true,(117733/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[450, 22, 440, 13, 404],⟨areaIndex (1,7,9),true,(7471/62500)⟩⟩, .regular ⟨.polynomial 61,[13, 409, 441, 29, 21],⟨areaIndex (3,7,9),true,(48211/500000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 410, 442, 29, 22],⟨areaIndex (4,7,9),true,(192353/1000000)⟩⟩, .regular ⟨.polynomial 52,[445, 411, 443, 48, 23],⟨areaIndex (5,7,9),true,(179963/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(179963/1000000)⟩, ⟨areaIndex (4,7,9),true,(192353/1000000)⟩, ⟨areaIndex (3,7,9),true,(48211/500000)⟩,
   ⟨areaIndex (1,7,9),true,(7471/62500)⟩, ⟨areaIndex (2,7,8),true,(117733/1000000)⟩, ⟨areaIndex (1,7,8),true,(143457/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(116607/1000000)⟩, ⟨areaIndex (0,2,5),true,(38377/125000)⟩, ⟨areaIndex (0,4,8),true,(10979/100000)⟩,
   ⟨areaIndex (1,2,7),true,(9007/62500)⟩, ⟨areaIndex (2,8,9),true,(16967/50000)⟩, ⟨areaIndex (1,8,9),true,(8887/25000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 22,[436, 15, 416, 454, 435, 446, 408],⟨areaIndex (1,5,8),true,(171329/1000000)⟩⟩, .regular ⟨.polynomial 24,[50, 459, 16, 437, 447, 436, 403],⟨areaIndex (0,5,8),true,(170187/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[416, 19, 414, 438, 2, 437, 39],⟨areaIndex (5,8,9),true,(471/2500)⟩⟩, .regular ⟨.polynomial 26,[462, 4, 441, 21, 24, 422, 405],⟨areaIndex (0,3,7),true,(137683/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[454, 416, 10, 29, 22, 418, 411],⟨areaIndex (4,7,8),true,(543/5000)⟩⟩, .regular ⟨.polynomial 59,[1, 449, 7],⟨areaIndex (0,3,9),true,(65421/200000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 31, 1],⟨areaIndex (0,4,7),true,(72281/200000)⟩⟩, .regular ⟨.polynomial 31,[5, 32, 421],⟨areaIndex (0,5,7),true,(203101/500000)⟩⟩,
   .regular ⟨.polynomial 60,[415, 23, 5],⟨areaIndex (0,5,8),false,(10479/31250)⟩⟩, .regular ⟨.polynomial 34,[18, 447, 438],⟨areaIndex (1,2,3),true,(5158/15625)⟩⟩,
   .regular ⟨.polynomial 54,[449, 22, 411],⟨areaIndex (3,5,9),true,(29763/200000)⟩⟩, .regular ⟨.polynomial 55,[16, 14, 423],⟨areaIndex (1,8,9),true,(355993/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(355993/1000000)⟩, ⟨areaIndex (3,5,9),true,(29763/200000)⟩, ⟨areaIndex (1,2,3),true,(5158/15625)⟩,
   ⟨areaIndex (0,5,8),false,(10479/31250)⟩, ⟨areaIndex (0,5,7),true,(203101/500000)⟩, ⟨areaIndex (0,4,7),true,(72281/200000)⟩,
   ⟨areaIndex (0,3,9),true,(65421/200000)⟩, ⟨areaIndex (4,7,8),true,(543/5000)⟩, ⟨areaIndex (0,3,7),true,(137683/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(471/2500)⟩, ⟨areaIndex (0,5,8),true,(170187/1000000)⟩, ⟨areaIndex (1,5,8),true,(171329/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 38,[435, 16, 426],⟨areaIndex (2,5,7),true,(303733/1000000)⟩⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (1,2,5),true,(5158/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[422, 15, 458, 7, 472, 416],⟨areaIndex (1,4,7),false,(262951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[423, 16, 459, 8, 469, 32],⟨areaIndex (1,7,9),true,(119633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[424, 47, 31, 24, 476, 29, 456],⟨areaIndex (1,2,8),true,(221119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[425, 48, 32, 25, 424, 23],⟨areaIndex (5,8,9),false,(85279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[47, 432, 43, 16, 25, 46],⟨areaIndex (2,5,8),false,(43313/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[48, 433, 44, 17, 13, 8, 21],⟨areaIndex (3,8,9),true,(146857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[49, 434, 45, 18, 38, 26, 21],⟨areaIndex (4,8,9),true,(117477/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[428, 21, 465, 13, 473, 443],⟨areaIndex (2,7,9),true,(129229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,5, false⟩,[46, 434, 466, 47, 13, 429],⟨areaIndex (0,5,7),false,(57313/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[47, 435, 467, 48, 30, 4, 421],⟨areaIndex (2,5,7),false,(450903/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(450903/1000000)⟩, ⟨areaIndex (0,5,7),false,(57313/100000)⟩, ⟨areaIndex (2,7,9),true,(129229/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(117477/500000)⟩, ⟨areaIndex (3,8,9),true,(146857/1000000)⟩, ⟨areaIndex (2,5,8),false,(43313/200000)⟩,
   ⟨areaIndex (5,8,9),false,(85279/250000)⟩, ⟨areaIndex (1,2,8),true,(221119/1000000)⟩, ⟨areaIndex (1,7,9),true,(119633/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(262951/500000)⟩, ⟨areaIndex (1,2,5),true,(5158/15625)⟩, ⟨areaIndex (2,5,7),true,(303733/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[48, 436, 468, 49, 18, 4],⟨areaIndex (3,7,9),true,(96723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[49, 437, 469, 50, 43, 4],⟨areaIndex (4,7,9),true,(24063/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[429, 1, 10, 464, 360, 477, 41],⟨areaIndex (0,7,8),true,(143037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[429, 6, 15, 462, 481, 435],⟨areaIndex (0,8,9),false,(227441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[430, 7, 16, 463, 430],⟨areaIndex (1,8,9),false,(265377/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 441, 13, 34, 468, 48, 18],⟨areaIndex (3,5,7),true,(275703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[384, 0, 17, 459, 490, 489, 487],⟨areaIndex (0,1,7),true,(16461/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[385, 1, 18, 460, 21, 17],⟨areaIndex (1,2,7),true,(28879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 446, 36, 455, 462, 2],⟨areaIndex (3,5,8),true,(13137/62500)⟩⟩, .regular ⟨.polynomial 42,[28, 445],⟨areaIndex (0,4,9),true,(14169/20000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 446],⟨areaIndex (1,4,9),true,(14169/20000)⟩⟩, .regular ⟨.polynomial 62,[31, 479, 10],⟨areaIndex (0,3,9),true,(163703/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(163703/500000)⟩, ⟨areaIndex (1,4,9),true,(14169/20000)⟩, ⟨areaIndex (0,4,9),true,(14169/20000)⟩,
   ⟨areaIndex (3,5,8),true,(13137/62500)⟩, ⟨areaIndex (1,2,7),true,(28879/200000)⟩, ⟨areaIndex (0,1,7),true,(16461/125000)⟩,
   ⟨areaIndex (3,5,7),true,(275703/1000000)⟩, ⟨areaIndex (1,8,9),false,(265377/500000)⟩, ⟨areaIndex (0,8,9),false,(227441/500000)⟩,
   ⟨areaIndex (0,7,8),true,(143037/1000000)⟩, ⟨areaIndex (4,7,9),true,(24063/125000)⟩, ⟨areaIndex (3,7,9),true,(96723/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 3,[9, 480, 448],⟨areaIndex (0,8,9),true,(329037/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 475, 466],⟨areaIndex (1,2,3),true,(66079/200000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 473, 463],⟨areaIndex (1,2,4),true,(407119/1000000)⟩⟩, .regular ⟨.polynomial 46,[477, 23, 14],⟨areaIndex (1,3,9),true,(77339/250000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 24, 452],⟨areaIndex (1,8,9),true,(35609/100000)⟩⟩, .regular ⟨.polynomial 56,[45, 19, 453],⟨areaIndex (2,8,9),true,(169981/500000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 29, 28, 471, 396],⟨areaIndex (1,2,7),true,(144489/1000000)⟩⟩, .regular ⟨.polynomial 48,[501, 22, 9, 478, 445],⟨areaIndex (0,4,8),true,(21981/200000)⟩⟩,
   .regular ⟨.polynomial 49,[501, 466, 490, 30, 445],⟨areaIndex (0,2,5),true,(307499/1000000)⟩⟩, .regular ⟨.polynomial 10,[471, 34, 467, 465, 399],⟨areaIndex (4,5,9),true,(14617/125000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 458, 5, 460, 28],⟨areaIndex (1,7,8),true,(8987/62500)⟩⟩, .regular ⟨.polynomial 15,[470, 459, 5, 461, 29],⟨areaIndex (2,7,8),true,(2951/25000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(2951/25000)⟩, ⟨areaIndex (1,7,8),true,(8987/62500)⟩, ⟨areaIndex (4,5,9),true,(14617/125000)⟩,
   ⟨areaIndex (0,2,5),true,(307499/1000000)⟩, ⟨areaIndex (0,4,8),true,(21981/200000)⟩, ⟨areaIndex (1,2,7),true,(144489/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(169981/500000)⟩, ⟨areaIndex (1,8,9),true,(35609/100000)⟩, ⟨areaIndex (1,3,9),true,(77339/250000)⟩,
   ⟨areaIndex (1,2,4),true,(407119/1000000)⟩, ⟨areaIndex (1,2,3),true,(66079/200000)⟩, ⟨areaIndex (0,8,9),true,(329037/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[502, 22, 492, 13, 456],⟨areaIndex (1,7,9),true,(59837/500000)⟩⟩, .regular ⟨.polynomial 61,[13, 461, 493, 29, 21],⟨areaIndex (3,7,9),true,(48481/500000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 462, 494, 29, 22],⟨areaIndex (4,7,9),true,(192877/1000000)⟩⟩, .regular ⟨.polynomial 52,[497, 463, 495, 48, 23],⟨areaIndex (5,7,9),true,(36081/200000)⟩⟩,
   .regular ⟨.polynomial 24,[49, 510, 15, 488, 498, 487, 454],⟨areaIndex (0,5,8),true,(170269/1000000)⟩⟩, .regular ⟨.polynomial 53,[467, 18, 465, 489, 1, 488, 38],⟨areaIndex (5,8,9),true,(94399/500000)⟩⟩,
   .regular ⟨.polynomial 26,[513, 3, 492, 20, 23, 473, 456],⟨areaIndex (0,3,7),true,(137827/1000000)⟩⟩, .regular ⟨.polynomial 28,[505, 467, 9, 28, 21, 469, 462],⟨areaIndex (4,7,8),true,(108669/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[1, 500, 6],⟨areaIndex (0,3,9),true,(327789/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 30, 1],⟨areaIndex (0,4,7),true,(361611/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 31, 472],⟨areaIndex (0,5,7),true,(203153/500000)⟩⟩, .regular ⟨.polynomial 60,[466, 22, 5],⟨areaIndex (0,5,8),false,(83727/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(83727/250000)⟩, ⟨areaIndex (0,5,7),true,(203153/500000)⟩, ⟨areaIndex (0,4,7),true,(361611/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(327789/1000000)⟩, ⟨areaIndex (4,7,8),true,(108669/1000000)⟩, ⟨areaIndex (0,3,7),true,(137827/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(94399/500000)⟩, ⟨areaIndex (0,5,8),true,(170269/1000000)⟩, ⟨areaIndex (5,7,9),true,(36081/200000)⟩,
   ⟨areaIndex (4,7,9),true,(192877/1000000)⟩, ⟨areaIndex (3,7,9),true,(48481/500000)⟩, ⟨areaIndex (1,7,9),true,(59837/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 34,[17, 498, 489],⟨areaIndex (1,2,3),true,(330489/1000000)⟩⟩, .regular ⟨.polynomial 54,[500, 21, 462],⟨areaIndex (3,5,9),true,(37397/250000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 13, 474],⟨areaIndex (1,8,9),true,(178233/500000)⟩⟩, .regular ⟨.polynomial 38,[486, 15, 477],⟨areaIndex (2,5,7),true,(7601/25000)⟩⟩,
   .regular ⟨.polynomial 40,[3],⟨areaIndex (1,2,5),true,(330489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[473, 14, 509, 7, 523, 467],⟨areaIndex (1,4,7),false,(105053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[474, 15, 510, 8, 520, 31],⟨areaIndex (1,7,9),true,(29937/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[475, 46, 30, 23, 527, 28, 507],⟨areaIndex (1,2,8),true,(221177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[476, 47, 31, 24, 475, 22],⟨areaIndex (5,8,9),false,(340833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[46, 483, 42, 16, 24, 45],⟨areaIndex (2,5,8),false,(215307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[47, 484, 43, 17, 13, 8, 20],⟨areaIndex (3,8,9),true,(147551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[48, 485, 44, 18, 37, 25, 20],⟨areaIndex (4,8,9),true,(5887/25000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(5887/25000)⟩, ⟨areaIndex (3,8,9),true,(147551/1000000)⟩, ⟨areaIndex (2,5,8),false,(215307/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(340833/1000000)⟩, ⟨areaIndex (1,2,8),true,(221177/1000000)⟩, ⟨areaIndex (1,7,9),true,(29937/250000)⟩,
   ⟨areaIndex (1,4,7),false,(105053/200000)⟩, ⟨areaIndex (1,2,5),true,(330489/1000000)⟩, ⟨areaIndex (2,5,7),true,(7601/25000)⟩,
   ⟨areaIndex (1,8,9),true,(178233/500000)⟩, ⟨areaIndex (3,5,9),true,(37397/250000)⟩, ⟨areaIndex (1,2,3),true,(330489/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[479, 20, 516, 13, 524, 494],⟨areaIndex (2,7,9),true,(129361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,5, false⟩,[45, 485, 517, 46, 13, 480],⟨areaIndex (0,5,7),false,(572531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[46, 486, 518, 47, 29, 4, 472],⟨areaIndex (2,5,7),false,(449919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[47, 487, 519, 48, 18, 4],⟨areaIndex (3,7,9),true,(48591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[48, 488, 520, 49, 42, 4],⟨areaIndex (4,7,9),true,(38597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[49, 489, 521, 50, 523, 23],⟨areaIndex (5,7,9),true,(90243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[481, 2, 11, 516, 412, 529, 41],⟨areaIndex (0,7,8),true,(143053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[481, 7, 16, 514, 533, 487],⟨areaIndex (0,8,9),false,(454291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[482, 8, 17, 515, 482],⟨areaIndex (1,8,9),false,(132557/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[0, 493, 14, 34, 520, 48, 19],⟨areaIndex (3,5,7),true,(55301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[436, 0, 18, 511, 542, 541, 539],⟨areaIndex (0,1,7),true,(131727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[437, 1, 19, 512, 22, 18],⟨areaIndex (1,2,7),true,(144671/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(144671/1000000)⟩, ⟨areaIndex (0,1,7),true,(131727/1000000)⟩, ⟨areaIndex (3,5,7),true,(55301/200000)⟩,
   ⟨areaIndex (1,8,9),false,(132557/250000)⟩, ⟨areaIndex (0,8,9),false,(454291/1000000)⟩, ⟨areaIndex (0,7,8),true,(143053/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(90243/500000)⟩, ⟨areaIndex (4,7,9),true,(38597/200000)⟩, ⟨areaIndex (3,7,9),true,(48591/500000)⟩,
   ⟨areaIndex (2,5,7),false,(449919/1000000)⟩, ⟨areaIndex (0,5,7),false,(572531/1000000)⟩, ⟨areaIndex (2,7,9),true,(129361/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 42,[28, 496],⟨areaIndex (0,4,9),true,(708519/1000000)⟩⟩, .regular ⟨.polynomial 43,[29, 497],⟨areaIndex (1,4,9),true,(708519/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[31, 530, 10],⟨areaIndex (0,3,9),true,(328009/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 531, 499],⟨areaIndex (0,8,9),true,(329053/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 526, 517],⟨areaIndex (1,2,3),true,(330671/1000000)⟩⟩, .regular ⟨.polynomial 45,[21, 524, 514],⟨areaIndex (1,2,4),true,(407177/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[528, 23, 14],⟨areaIndex (1,3,9),true,(30993/100000)⟩⟩, .regular ⟨.polynomial 56,[43, 18, 503],⟨areaIndex (2,8,9),true,(340401/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 28, 27, 521, 446],⟨areaIndex (1,2,7),true,(36183/250000)⟩⟩, .regular ⟨.polynomial 49,[550, 515, 539, 28, 494],⟨areaIndex (0,2,5),true,(307773/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[520, 32, 516, 514, 448],⟨areaIndex (4,5,9),true,(58587/500000)⟩⟩, .regular ⟨.polynomial 15,[518, 507, 3, 509, 26],⟨areaIndex (2,7,8),true,(59129/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(59129/500000)⟩, ⟨areaIndex (4,5,9),true,(58587/500000)⟩, ⟨areaIndex (0,2,5),true,(307773/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(36183/250000)⟩, ⟨areaIndex (2,8,9),true,(340401/1000000)⟩, ⟨areaIndex (1,3,9),true,(30993/100000)⟩,
   ⟨areaIndex (1,2,4),true,(407177/1000000)⟩, ⟨areaIndex (1,2,3),true,(330671/1000000)⟩, ⟨areaIndex (0,8,9),true,(329053/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(328009/1000000)⟩, ⟨areaIndex (1,4,9),true,(708519/1000000)⟩, ⟨areaIndex (0,4,9),true,(708519/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 51,[550, 19, 540, 10, 504],⟨areaIndex (1,7,9),true,(119777/1000000)⟩⟩, .regular ⟨.polynomial 16,[549, 19, 541, 519, 504],⟨areaIndex (2,7,9),true,(25877/200000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 510, 542, 27, 18],⟨areaIndex (3,7,9),true,(48677/500000)⟩⟩, .regular ⟨.polynomial 17,[14, 511, 543, 27, 19],⟨areaIndex (4,7,9),true,(773/4000)⟩⟩,
   .regular ⟨.polynomial 52,[546, 512, 544, 46, 20],⟨areaIndex (5,7,9),true,(180721/1000000)⟩⟩, .regular ⟨.polynomial 24,[47, 559, 13, 537, 547, 536, 503],⟨areaIndex (0,5,8),true,(170329/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[516, 16, 514, 538, 1, 537, 36],⟨areaIndex (5,8,9),true,(23637/125000)⟩⟩, .regular ⟨.polynomial 26,[562, 3, 541, 18, 20, 522, 505],⟨areaIndex (0,3,7),true,(137929/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 548, 5],⟨areaIndex (0,3,9),true,(328283/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 543, 534],⟨areaIndex (1,2,3),true,(82683/250000)⟩⟩,
   .regular ⟨.polynomial 54,[545, 15, 507],⟨areaIndex (3,5,9),true,(75081/500000)⟩⟩, .regular ⟨.polynomial 63,[545, 10, 8],⟨areaIndex (1,3,9),true,(310131/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(310131/1000000)⟩, ⟨areaIndex (3,5,9),true,(75081/500000)⟩, ⟨areaIndex (1,2,3),true,(82683/250000)⟩,
   ⟨areaIndex (0,3,9),true,(328283/1000000)⟩, ⟨areaIndex (0,3,7),true,(137929/1000000)⟩, ⟨areaIndex (5,8,9),true,(23637/125000)⟩,
   ⟨areaIndex (0,5,8),true,(170329/1000000)⟩, ⟨areaIndex (5,7,9),true,(180721/1000000)⟩, ⟨areaIndex (4,7,9),true,(773/4000)⟩,
   ⟨areaIndex (3,7,9),true,(48677/500000)⟩, ⟨areaIndex (2,7,9),true,(25877/200000)⟩, ⟨areaIndex (1,7,9),true,(119777/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 64,[12, 10, 520],⟨areaIndex (2,8,9),true,(340643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,5, false⟩,[35, 523, 30, 7, 15, 34],⟨areaIndex (2,5,8),false,(8577/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[36, 524, 31, 8, 5, 3, 11],⟨areaIndex (3,8,9),true,(148059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[37, 525, 32, 9, 26, 16, 11],⟨areaIndex (4,8,9),true,(117931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[32, 524, 556, 33, 7, 1],⟨areaIndex (3,7,9),true,(48757/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(48757/500000)⟩, ⟨areaIndex (4,8,9),true,(117931/500000)⟩, ⟨areaIndex (3,8,9),true,(148059/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(8577/40000)⟩, ⟨areaIndex (2,8,9),true,(340643/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(328283/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(708519/1000000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(329053/1000000)⟩, ⟨areaIndex (1,2,3),true,(82683/250000)⟩, ⟨areaIndex (1,2,4),true,(407177/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(310131/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(708519/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),false,(8577/40000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(340643/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(48757/500000)⟩, ⟨areaIndex (4,8,9),true,(117931/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(23637/125000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpmmStage1
