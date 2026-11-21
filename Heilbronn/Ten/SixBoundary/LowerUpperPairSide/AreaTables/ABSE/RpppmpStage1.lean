module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rpppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RpppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((130961/250000),(790583/1000000)), ((97657/500000),(221409/500000)), ((699939/1000000),(879387/1000000)), ((829623/1000000),(907/1000)), ((699939/1000000),(879387/1000000)), ((829623/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((260149/1000000),(89559/200000)), ((426609/1000000),(643103/1000000)), ((297417/500000),(786423/1000000)), ((573851/1000000),(21921/31250)), ((84591/100000),(1)), ((6797/50000),(213/1000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(604217194963/1000000000000)⟩, ⟨areaIndex (3,7,9),false,(28523475603/50000000000)⟩, ⟨areaIndex (2,5,9),false,(449148007/1000000000)⟩,
   ⟨areaIndex (2,5,8),false,(18045987819/31250000000)⟩, ⟨areaIndex (2,4,5),false,(879387/1000000)⟩, ⟨areaIndex (1,8,9),false,(7971155453/15625000000)⟩,
   ⟨areaIndex (1,4,5),false,(879387/1000000)⟩, ⟨areaIndex (1,3,9),false,(15511529679/25000000000)⟩, ⟨areaIndex (1,3,7),false,(262003099373/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(490917899/500000000)⟩, ⟨areaIndex (1,2,3),false,(620454211/1000000000)⟩, ⟨areaIndex (0,8,9),false,(7541947303/15625000000)⟩,
   ⟨areaIndex (0,4,9),false,(12769902107/15625000000)⟩, ⟨areaIndex (0,4,8),false,(14211265947/40000000000)⟩, ⟨areaIndex (0,3,9),false,(38553/50000)⟩,
   ⟨areaIndex (0,3,8),false,(308285006391/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(35510420253/62500000000)⟩, ⟨areaIndex (0,2,4),false,(879387/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(892958596379/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(338886476969/500000000000)⟩, ⟨areaIndex (0,1,4),false,(787962029727/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(421067271553/500000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(4663/25000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(829623/1000000)⟩, ⟨areaIndex (2,3,4),true,(120613/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(829623/1000000)⟩, ⟨areaIndex (1,3,4),true,(161213917/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(213313495383/1000000000000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(107041403621/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(139837172469/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(737870647481/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(33919250571/125000000000)⟩, ⟨areaIndex (0,1,8),true,(160683644547/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(33672823281/250000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (604217194963/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (28523475603/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (449148007/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (18045987819/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (879387/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (7971155453/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (879387/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (15511529679/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (262003099373/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (490917899/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (620454211/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (7541947303/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (12769902107/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (14211265947/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (38553/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) false false
      [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10])] (308285006391/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (35510420253/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (879387/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (892958596379/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (338886476969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (787962029727/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (421067271553/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,7) true true
      [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (4663/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (829623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (120613/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (829623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (161213917/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (213313495383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (107041403621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (139837172469/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (737870647481/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (33919250571/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (160683644547/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (33672823281/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 2 3 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 0 2 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 3 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 7 0 4 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 8 0 2 3 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 9 0 3 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 3 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,3,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,3,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,3,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (0,2,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,5,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,4,9) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (3,7,9) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 46, 54, 49, 20],⟨areaIndex (0,3,5),true,(94543/1000000)⟩⟩, .regular ⟨.polynomial 1,[49, 43, 48, 44, 12],⟨areaIndex (0,3,7),true,(151633/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 34, 41, 35, 4],⟨areaIndex (1,2,3),true,(215949/1000000)⟩⟩, .regular ⟨.polynomial 3,[37, 32, 36, 34, 7],⟨areaIndex (2,3,8),true,(126003/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 36, 51, 1, 22],⟨areaIndex (1,3,9),true,(15007/62500)⟩⟩, .regular ⟨.polynomial 5,[60, 27, 3, 40, 13],⟨areaIndex (0,3,8),true,(150081/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 1, 53, 41, 27],⟨areaIndex (3,8,9),true,(14929/125000)⟩⟩, .regular ⟨.polynomial 7,[44, 29, 42, 30, 15],⟨areaIndex (3,5,8),true,(180343/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 41, 7, 48, 17],⟨areaIndex (0,2,5),true,(49561/500000)⟩⟩, .regular ⟨.polynomial 9,[0, 36, 55, 42, 13],⟨areaIndex (0,3,5),true,(98219/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 32, 53, 45, 25],⟨areaIndex (1,7,8),true,(125001/1000000)⟩⟩, .regular ⟨.polynomial 11,[61, 33, 54, 7, 26],⟨areaIndex (2,7,8),true,(6119/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(6119/50000)⟩, ⟨areaIndex (1,7,8),true,(125001/1000000)⟩, ⟨areaIndex (0,3,5),true,(98219/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(49561/500000)⟩, ⟨areaIndex (3,5,8),true,(180343/1000000)⟩, ⟨areaIndex (3,8,9),true,(14929/125000)⟩,
   ⟨areaIndex (0,3,8),true,(150081/1000000)⟩, ⟨areaIndex (1,3,9),true,(15007/62500)⟩, ⟨areaIndex (2,3,8),true,(126003/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(215949/1000000)⟩, ⟨areaIndex (0,3,7),true,(151633/1000000)⟩, ⟨areaIndex (0,3,5),true,(94543/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 5, 53, 34, 27],⟨areaIndex (7,8,9),true,(60097/500000)⟩⟩, .regular ⟨.polynomial 13,[65, 45, 60, 52, 20],⟨areaIndex (0,2,9),true,(28939/200000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 38, 59, 46, 28],⟨areaIndex (2,4,9),true,(101157/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 62, 43, 64, 0, 9, 33],⟨areaIndex (4,8,9),true,(25107/250000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 57, 41, 2, 47, 63, 28],⟨areaIndex (2,3,8),true,(34153/250000)⟩⟩, .regular ⟨.polynomial 17,[8, 53, 47, 72, 61, 14, 26],⟨areaIndex (0,2,7),true,(114357/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 3, 59, 52, 65, 49, 35],⟨areaIndex (3,8,9),true,(32231/250000)⟩⟩, .regular ⟨.polynomial 19,[41, 10, 62, 52, 13, 49, 22],⟨areaIndex (0,3,7),true,(173741/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 0, 61, 46, 65, 42, 21],⟨areaIndex (0,4,8),true,(23651/125000)⟩⟩, .regular ⟨.polynomial 21,[53, 0, 68, 52, 7, 46, 39],⟨areaIndex (4,8,9),true,(53527/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 0, 44, 67, 65, 46, 22],⟨areaIndex (0,3,8),true,(37979/250000)⟩⟩, .regular ⟨.polynomial 23,[60, 66, 13, 12, 77, 45, 44],⟨areaIndex (5,7,8),true,(116467/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(116467/1000000)⟩, ⟨areaIndex (0,3,8),true,(37979/250000)⟩, ⟨areaIndex (4,8,9),true,(53527/500000)⟩,
   ⟨areaIndex (0,4,8),true,(23651/125000)⟩, ⟨areaIndex (0,3,7),true,(173741/1000000)⟩, ⟨areaIndex (3,8,9),true,(32231/250000)⟩,
   ⟨areaIndex (0,2,7),true,(114357/1000000)⟩, ⟨areaIndex (2,3,8),true,(34153/250000)⟩, ⟨areaIndex (4,8,9),true,(25107/250000)⟩,
   ⟨areaIndex (2,4,9),true,(101157/1000000)⟩, ⟨areaIndex (0,2,9),true,(28939/200000)⟩, ⟨areaIndex (7,8,9),true,(60097/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 11, 48, 67, 69, 46, 38],⟨areaIndex (4,7,8),true,(13951/125000)⟩⟩, .regular ⟨.polynomial 25,[7, 68, 13],⟨areaIndex (0,2,8),true,(329737/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 40, 68],⟨areaIndex (3,7,9),false,(504319/1000000)⟩⟩, .regular ⟨.polynomial 27,[70, 69, 14],⟨areaIndex (0,8,9),true,(153097/500000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 16, 50],⟨areaIndex (2,3,7),true,(43999/125000)⟩⟩, .regular ⟨.polynomial 29,[51, 10, 16],⟨areaIndex (3,7,9),true,(171059/500000)⟩⟩,
   .regular ⟨.polynomial 30,[27],⟨areaIndex (1,2,5),true,(215949/1000000)⟩⟩, .regular ⟨.polynomial 31,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[49, 63, 11, 6, 79, 64, 56],⟨areaIndex (3,8,9),true,(156559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[49, 21, 76, 15, 23, 66, 25],⟨areaIndex (3,5,7),true,(234467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[48, 4, 76, 14, 85, 20],⟨areaIndex (0,2,7),true,(76/625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[49, 5, 77, 15, 56, 30],⟨areaIndex (1,3,7),false,(496703/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(496703/1000000)⟩, ⟨areaIndex (0,2,7),true,(76/625)⟩, ⟨areaIndex (3,5,7),true,(234467/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(156559/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(215949/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(171059/500000)⟩, ⟨areaIndex (2,3,7),true,(43999/125000)⟩, ⟨areaIndex (0,8,9),true,(153097/500000)⟩,
   ⟨areaIndex (3,7,9),false,(504319/1000000)⟩, ⟨areaIndex (0,2,8),true,(329737/1000000)⟩, ⟨areaIndex (4,7,8),true,(13951/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[50, 3, 8, 13, 50],⟨areaIndex (0,8,9),false,(92517/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[0, 24, 79, 80, 16, 82],⟨areaIndex (0,4,7),true,(177563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[1, 25, 80, 81, 57, 43],⟨areaIndex (1,7,9),false,(126953/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[3, 61, 28, 74, 76, 5],⟨areaIndex (3,5,8),true,(99617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 6, 70, 11, 96, 95, 94],⟨areaIndex (0,1,7),true,(165401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[14, 28, 8, 63, 21, 88],⟨areaIndex (0,3,8),true,(90957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[15, 29, 9, 64, 91, 4, 87],⟨areaIndex (0,4,8),true,(237173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,9, true⟩,[16, 30, 10, 65, 50, 4],⟨areaIndex (1,8,9),false,(235537/500000)⟩⟩,
   .regular ⟨.polynomial 32,[87, 19],⟨areaIndex (0,4,9),true,(355729/500000)⟩⟩, .regular ⟨.polynomial 33,[20, 21],⟨areaIndex (2,4,5),true,(29397/40000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 89, 35],⟨areaIndex (0,1,8),true,(191701/500000)⟩⟩, .regular ⟨.polynomial 35,[12, 90, 35],⟨areaIndex (0,2,8),true,(16849/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(16849/50000)⟩, ⟨areaIndex (0,1,8),true,(191701/500000)⟩, ⟨areaIndex (2,4,5),true,(29397/40000)⟩,
   ⟨areaIndex (0,4,9),true,(355729/500000)⟩, ⟨areaIndex (1,8,9),false,(235537/500000)⟩, ⟨areaIndex (0,4,8),true,(237173/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(90957/500000)⟩, ⟨areaIndex (0,1,7),true,(165401/1000000)⟩, ⟨areaIndex (3,5,8),true,(99617/500000)⟩,
   ⟨areaIndex (1,7,9),false,(126953/250000)⟩, ⟨areaIndex (0,4,7),true,(177563/1000000)⟩, ⟨areaIndex (0,8,9),false,(92517/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 36,[62, 6, 15],⟨areaIndex (0,8,9),false,(432587/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 91, 96, 92, 0],⟨areaIndex (0,3,7),true,(47077/250000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 82, 89, 83, 52],⟨areaIndex (1,2,3),true,(108247/500000)⟩⟩, .regular ⟨.polynomial 4,[106, 83, 98, 0, 69],⟨areaIndex (1,3,9),true,(30067/125000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 19, 99, 74, 25],⟨areaIndex (0,3,8),true,(46609/250000)⟩⟩, .regular ⟨.polynomial 38,[107, 7, 99, 22, 59],⟨areaIndex (0,2,5),true,(1257/12500)⟩⟩,
   .regular ⟨.polynomial 9,[0, 81, 100, 87, 58],⟨areaIndex (0,3,5),true,(98371/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 77, 98, 90, 70],⟨areaIndex (1,7,8),true,(28743/200000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 81, 3, 87, 69],⟨areaIndex (2,3,8),true,(137011/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 79, 100, 0, 72],⟨areaIndex (2,7,8),true,(35747/250000)⟩⟩,
   .regular ⟨.polynomial 12,[101, 25, 30, 80, 73],⟨areaIndex (7,8,9),true,(69799/500000)⟩⟩, .regular ⟨.polynomial 16,[93, 31, 84, 45, 90, 106, 71],⟨areaIndex (2,3,8),true,(9/64)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(9/64)⟩, ⟨areaIndex (7,8,9),true,(69799/500000)⟩, ⟨areaIndex (2,7,8),true,(35747/250000)⟩,
   ⟨areaIndex (2,3,8),true,(137011/1000000)⟩, ⟨areaIndex (1,7,8),true,(28743/200000)⟩, ⟨areaIndex (0,3,5),true,(98371/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(1257/12500)⟩, ⟨areaIndex (0,3,8),true,(46609/250000)⟩, ⟨areaIndex (1,3,9),true,(30067/125000)⟩,
   ⟨areaIndex (1,2,3),true,(108247/500000)⟩, ⟨areaIndex (0,3,7),true,(47077/250000)⟩, ⟨areaIndex (0,8,9),false,(432587/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[92, 17, 107, 91, 46, 85, 78],⟨areaIndex (4,8,9),true,(112049/1000000)⟩⟩, .regular ⟨.polynomial 23,[98, 104, 6, 5, 115, 83, 82],⟨areaIndex (5,7,8),true,(29669/250000)⟩⟩,
   .regular ⟨.polynomial 24,[111, 3, 86, 105, 17, 84, 76],⟨areaIndex (4,7,8),true,(116407/1000000)⟩⟩, .regular ⟨.polynomial 40,[84, 10, 98],⟨areaIndex (0,1,8),false,(562699/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 78, 106],⟨areaIndex (3,7,9),false,(61219/125000)⟩⟩, .regular ⟨.polynomial 41,[12, 79, 32],⟨areaIndex (0,8,9),false,(85613/200000)⟩⟩,
   .regular ⟨.polynomial 27,[109, 108, 7],⟨areaIndex (0,8,9),true,(162799/500000)⟩⟩, .regular ⟨.polynomial 42,[102, 11, 89],⟨areaIndex (1,3,7),true,(65943/200000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 10, 90],⟨areaIndex (2,3,7),true,(376613/1000000)⟩⟩, .regular ⟨.polynomial 29,[91, 36, 10],⟨areaIndex (3,7,9),true,(389157/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19],⟨areaIndex (1,2,5),true,(108247/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[7, 15, 114, 30, 120, 109, 96],⟨areaIndex (3,4,7),true,(5393/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5393/50000)⟩, ⟨areaIndex (1,2,5),true,(108247/500000)⟩, ⟨areaIndex (3,7,9),true,(389157/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(376613/1000000)⟩, ⟨areaIndex (1,3,7),true,(65943/200000)⟩, ⟨areaIndex (0,8,9),true,(162799/500000)⟩,
   ⟨areaIndex (0,8,9),false,(85613/200000)⟩, ⟨areaIndex (3,7,9),false,(61219/125000)⟩, ⟨areaIndex (0,1,8),false,(562699/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(116407/1000000)⟩, ⟨areaIndex (5,7,8),true,(29669/250000)⟩, ⟨areaIndex (4,8,9),true,(112049/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[8, 16, 115, 31, 17, 109, 32],⟨areaIndex (3,5,7),true,(62219/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[87, 3, 115, 23, 124, 59],⟨areaIndex (0,2,7),true,(62167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[88, 4, 116, 24, 88],⟨areaIndex (0,3,7),false,(288903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[89, 42, 8, 22, 89],⟨areaIndex (0,3,8),false,(288903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[90, 43, 9, 23, 97, 24],⟨areaIndex (1,3,8),false,(224743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[11, 18, 119, 120, 24, 124],⟨areaIndex (0,3,7),true,(2391/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,3, true⟩,[12, 19, 120, 121, 99, 1, 26],⟨areaIndex (1,3,7),false,(94557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[13, 20, 121, 122, 98, 35],⟨areaIndex (1,7,9),false,(30351/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[1, 102, 24, 115, 117, 7],⟨areaIndex (3,5,8),true,(53037/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[49, 8, 111, 12, 137, 136, 135],⟨areaIndex (0,1,7),true,(166063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[17, 23, 49, 104, 4, 129],⟨areaIndex (0,3,8),true,(192931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,9, true⟩,[18, 24, 50, 105, 90, 3],⟨areaIndex (1,8,9),false,(91907/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(91907/200000)⟩, ⟨areaIndex (0,3,8),true,(192931/1000000)⟩, ⟨areaIndex (0,1,7),true,(166063/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(53037/250000)⟩, ⟨areaIndex (1,7,9),false,(30351/62500)⟩, ⟨areaIndex (1,3,7),false,(94557/200000)⟩,
   ⟨areaIndex (0,3,7),true,(2391/12500)⟩, ⟨areaIndex (1,3,8),false,(224743/1000000)⟩, ⟨areaIndex (0,3,8),false,(288903/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(288903/1000000)⟩, ⟨areaIndex (0,2,7),true,(62167/500000)⟩, ⟨areaIndex (3,5,7),true,(62219/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 32,[127, 21],⟨areaIndex (0,4,9),true,(716257/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 23],⟨areaIndex (2,4,5),true,(741933/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 129, 28],⟨areaIndex (0,2,8),true,(180161/500000)⟩⟩, .regular ⟨.polynomial 43,[101, 9, 129],⟨areaIndex (3,7,9),false,(24339/50000)⟩⟩,
   .regular ⟨.polynomial 36,[102, 5, 55],⟨areaIndex (0,8,9),false,(42157/100000)⟩⟩, .regular ⟨.polynomial 44,[140, 131, 75, 11, 103],⟨areaIndex (0,2,7),true,(31223/250000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 132, 137, 133, 1],⟨areaIndex (0,3,7),true,(9783/50000)⟩⟩, .regular ⟨.polynomial 2,[20, 123, 130, 124, 93],⟨areaIndex (1,2,3),true,(216607/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[147, 124, 139, 0, 110],⟨areaIndex (1,3,9),true,(240623/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 60, 140, 115, 5],⟨areaIndex (0,3,8),true,(97759/500000)⟩⟩,
   .regular ⟨.polynomial 38,[148, 8, 140, 23, 100],⟨areaIndex (0,2,5),true,(50679/500000)⟩⟩, .regular ⟨.polynomial 9,[0, 122, 141, 128, 99],⟨areaIndex (0,3,5),true,(12307/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(12307/125000)⟩, ⟨areaIndex (0,2,5),true,(50679/500000)⟩, ⟨areaIndex (0,3,8),true,(97759/500000)⟩,
   ⟨areaIndex (1,3,9),true,(240623/1000000)⟩, ⟨areaIndex (1,2,3),true,(216607/1000000)⟩, ⟨areaIndex (0,3,7),true,(9783/50000)⟩,
   ⟨areaIndex (0,2,7),true,(31223/250000)⟩, ⟨areaIndex (0,8,9),false,(42157/100000)⟩, ⟨areaIndex (3,7,9),false,(24339/50000)⟩,
   ⟨areaIndex (0,2,8),true,(180161/500000)⟩, ⟨areaIndex (2,4,5),true,(741933/1000000)⟩, ⟨areaIndex (0,4,9),true,(716257/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 45,[14, 118, 139, 28, 21],⟨areaIndex (1,7,8),true,(79797/500000)⟩⟩, .regular ⟨.polynomial 46,[140, 27, 139, 119, 22],⟨areaIndex (7,8,9),true,(155209/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 123, 4, 129, 111],⟨areaIndex (2,3,8),true,(72749/500000)⟩⟩, .regular ⟨.polynomial 11,[12, 121, 142, 0, 23],⟨areaIndex (2,7,8),true,(162827/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[39, 9, 33, 28, 15, 122, 12],⟨areaIndex (0,4,8),true,(10161/40000)⟩⟩, .regular ⟨.polynomial 21,[133, 0, 148, 132, 87, 126, 119],⟨areaIndex (4,8,9),true,(28451/250000)⟩⟩,
   .regular ⟨.polynomial 24,[151, 4, 126, 145, 17, 124, 116],⟨areaIndex (4,7,8),true,(119153/1000000)⟩⟩, .regular ⟨.polynomial 40,[124, 9, 138],⟨areaIndex (0,1,8),false,(553617/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 147, 4],⟨areaIndex (0,2,8),true,(380719/1000000)⟩⟩, .regular ⟨.polynomial 26,[14, 119, 147],⟨areaIndex (3,7,9),false,(603/1250)⟩⟩,
   .regular ⟨.polynomial 41,[12, 120, 73],⟨areaIndex (0,8,9),false,(418983/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 121, 40],⟨areaIndex (3,8,9),false,(31243/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(31243/125000)⟩, ⟨areaIndex (0,8,9),false,(418983/1000000)⟩, ⟨areaIndex (3,7,9),false,(603/1250)⟩,
   ⟨areaIndex (0,2,8),true,(380719/1000000)⟩, ⟨areaIndex (0,1,8),false,(553617/1000000)⟩, ⟨areaIndex (4,7,8),true,(119153/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(28451/250000)⟩, ⟨areaIndex (0,4,8),true,(10161/40000)⟩, ⟨areaIndex (2,7,8),true,(162827/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(72749/500000)⟩, ⟨areaIndex (7,8,9),true,(155209/1000000)⟩, ⟨areaIndex (1,7,8),true,(79797/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[151, 150, 10],⟨areaIndex (0,8,9),true,(341209/1000000)⟩⟩, .regular ⟨.polynomial 42,[144, 12, 131],⟨areaIndex (1,3,7),true,(172797/500000)⟩⟩,
   .regular ⟨.polynomial 47,[145, 26, 2],⟨areaIndex (1,3,9),false,(616479/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 11, 133],⟨areaIndex (2,3,7),true,(16053/40000)⟩⟩,
   .regular ⟨.polynomial 29,[134, 6, 14],⟨areaIndex (3,8,9),false,(234191/1000000)⟩⟩, .regular ⟨.polynomial 29,[135, 80, 15],⟨areaIndex (3,7,9),true,(12649/31250)⟩⟩,
   .regular ⟨.polynomial 30,[22],⟨areaIndex (1,2,5),true,(216607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[11, 18, 158, 33, 164, 153, 140],⟨areaIndex (3,4,7),true,(54253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[12, 19, 159, 34, 20, 153, 35],⟨areaIndex (3,5,7),true,(51077/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[134, 148, 16, 12, 22, 121],⟨areaIndex (2,5,8),false,(521643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[132, 4, 160, 27, 169, 104],⟨areaIndex (0,2,7),true,(125713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[133, 5, 161, 28, 133],⟨areaIndex (0,3,7),false,(68323/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(68323/250000)⟩, ⟨areaIndex (0,2,7),true,(125713/1000000)⟩, ⟨areaIndex (2,5,8),false,(521643/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(51077/200000)⟩, ⟨areaIndex (3,4,7),true,(54253/500000)⟩, ⟨areaIndex (1,2,5),true,(216607/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12649/31250)⟩, ⟨areaIndex (3,8,9),false,(234191/1000000)⟩, ⟨areaIndex (2,3,7),true,(16053/40000)⟩,
   ⟨areaIndex (1,3,9),false,(616479/1000000)⟩, ⟨areaIndex (1,3,7),true,(172797/500000)⟩, ⟨areaIndex (0,8,9),true,(341209/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,3, true⟩,[134, 87, 11, 26, 141, 27],⟨areaIndex (1,3,8),false,(194919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[14, 23, 163, 164, 27, 168],⟨areaIndex (0,3,7),true,(98721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[15, 24, 164, 165, 21, 37],⟨areaIndex (0,4,7),true,(215369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,3, true⟩,[16, 25, 165, 166, 144, 2, 30],⟨areaIndex (1,3,7),false,(22907/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[17, 26, 166, 167, 138, 11],⟨areaIndex (3,7,9),false,(96149/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[1, 147, 28, 160, 162, 8],⟨areaIndex (3,5,8),true,(881/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[94, 9, 156, 14, 182, 181, 180],⟨areaIndex (0,1,7),true,(166363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[95, 10, 157, 15, 12, 164],⟨areaIndex (1,5,7),true,(18257/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[96, 11, 158, 16, 96],⟨areaIndex (3,5,7),false,(16507/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[4, 31, 96, 151, 7, 176],⟨areaIndex (0,3,8),true,(24819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[5, 32, 97, 152, 179, 7, 45],⟨areaIndex (0,4,8),true,(260171/1000000)⟩⟩, .regular ⟨.polynomial 32,[174, 28],⟨areaIndex (0,4,9),true,(719003/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(719003/1000000)⟩, ⟨areaIndex (0,4,8),true,(260171/1000000)⟩, ⟨areaIndex (0,3,8),true,(24819/125000)⟩,
   ⟨areaIndex (3,5,7),false,(16507/40000)⟩, ⟨areaIndex (1,5,7),true,(18257/125000)⟩, ⟨areaIndex (0,1,7),true,(166363/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(881/4000)⟩, ⟨areaIndex (3,7,9),false,(96149/200000)⟩, ⟨areaIndex (1,3,7),false,(22907/50000)⟩,
   ⟨areaIndex (0,4,7),true,(215369/1000000)⟩, ⟨areaIndex (0,3,7),true,(98721/500000)⟩, ⟨areaIndex (1,3,8),false,(194919/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 48,[27, 1, 163],⟨areaIndex (0,2,4),true,(73389/100000)⟩⟩, .regular ⟨.polynomial 35,[14, 176, 33],⟨areaIndex (0,2,8),true,(19077/50000)⟩⟩,
   .regular ⟨.polynomial 43,[148, 12, 176],⟨areaIndex (3,7,9),false,(240309/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 26, 102],⟨areaIndex (0,3,9),true,(2176/3125)⟩⟩,
   .regular ⟨.polynomial 36,[150, 6, 103],⟨areaIndex (0,8,9),false,(415949/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 180, 179],⟨areaIndex (7,8,9),false,(229949/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[194, 184, 192, 5, 158],⟨areaIndex (0,2,5),true,(20503/200000)⟩⟩, .regular ⟨.polynomial 1,[9, 181, 3, 182, 2],⟨areaIndex (0,3,7),true,(2501/12500)⟩⟩,
   .regular ⟨.polynomial 2,[25, 172, 179, 173, 150],⟨areaIndex (2,5,9),true,(156819/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 108, 5, 163, 6],⟨areaIndex (0,3,8),true,(199913/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 169, 188, 175, 146],⟨areaIndex (0,3,5),true,(49289/500000)⟩⟩, .regular ⟨.polynomial 45,[16, 165, 186, 33, 23],⟨areaIndex (1,7,8),true,(21777/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(21777/125000)⟩, ⟨areaIndex (0,3,5),true,(49289/500000)⟩, ⟨areaIndex (0,3,8),true,(199913/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(156819/1000000)⟩, ⟨areaIndex (0,3,7),true,(2501/12500)⟩, ⟨areaIndex (0,2,5),true,(20503/200000)⟩,
   ⟨areaIndex (7,8,9),false,(229949/1000000)⟩, ⟨areaIndex (0,8,9),false,(415949/1000000)⟩, ⟨areaIndex (0,3,9),true,(2176/3125)⟩,
   ⟨areaIndex (3,7,9),false,(240309/500000)⟩, ⟨areaIndex (0,2,8),true,(19077/50000)⟩, ⟨areaIndex (0,2,4),true,(73389/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[4, 174, 188, 32, 15],⟨areaIndex (0,2,7),true,(135531/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 167, 188, 33, 25],⟨areaIndex (2,7,8),true,(182689/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[189, 32, 188, 168, 26],⟨areaIndex (7,8,9),true,(42347/250000)⟩⟩, .regular ⟨.polynomial 39,[13, 172, 5, 178, 160],⟨areaIndex (2,3,8),true,(152203/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[191, 115, 39, 170, 10],⟨areaIndex (0,3,8),true,(50329/250000)⟩⟩, .regular ⟨.polynomial 13,[201, 181, 13, 188, 38],⟨areaIndex (0,2,9),true,(7299/50000)⟩⟩,
   .regular ⟨.polynomial 19,[172, 11, 193, 183, 1, 180, 32],⟨areaIndex (0,3,7),true,(8083/40000)⟩⟩, .regular ⟨.polynomial 20,[49, 0, 42, 35, 19, 173, 16],⟨areaIndex (0,4,8),true,(33001/125000)⟩⟩,
   .regular ⟨.polynomial 21,[184, 0, 16, 183, 2, 177, 170],⟨areaIndex (4,8,9),true,(115219/1000000)⟩⟩, .regular ⟨.polynomial 23,[190, 196, 10, 9, 207, 175, 174],⟨areaIndex (5,7,8),true,(122281/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[171, 2, 185],⟨areaIndex (0,2,8),false,(522379/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 198, 9],⟨areaIndex (0,2,8),true,(20561/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(20561/50000)⟩, ⟨areaIndex (0,2,8),false,(522379/1000000)⟩, ⟨areaIndex (5,7,8),true,(122281/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(115219/1000000)⟩, ⟨areaIndex (0,4,8),true,(33001/125000)⟩, ⟨areaIndex (0,3,7),true,(8083/40000)⟩,
   ⟨areaIndex (0,2,9),true,(7299/50000)⟩, ⟨areaIndex (0,3,8),true,(50329/250000)⟩, ⟨areaIndex (2,3,8),true,(152203/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(42347/250000)⟩, ⟨areaIndex (2,7,8),true,(182689/1000000)⟩, ⟨areaIndex (0,2,7),true,(135531/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[5, 198, 42],⟨areaIndex (0,3,9),true,(699843/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 171, 199],⟨areaIndex (3,7,9),false,(95197/200000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 49, 5],⟨areaIndex (0,4,9),true,(180109/250000)⟩⟩, .regular ⟨.polynomial 27,[202, 201, 12],⟨areaIndex (0,8,9),true,(88847/250000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 16, 6],⟨areaIndex (1,5,8),true,(442553/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 15, 183],⟨areaIndex (2,3,7),true,(106973/250000)⟩⟩,
   .regular ⟨.polynomial 29,[184, 4, 15],⟨areaIndex (3,8,9),false,(213597/1000000)⟩⟩, .regular ⟨.polynomial 29,[185, 130, 16],⟨areaIndex (3,7,9),true,(418947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[181, 195, 12, 8, 7, 196, 188],⟨areaIndex (3,8,9),true,(19647/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[10, 19, 208, 20, 22, 198, 39],⟨areaIndex (3,5,7),true,(130147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[180, 2, 208, 15, 180],⟨areaIndex (0,3,7),false,(259113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[181, 2, 7, 18, 181],⟨areaIndex (0,3,8),false,(4039/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(4039/15625)⟩, ⟨areaIndex (0,3,7),false,(259113/1000000)⟩, ⟨areaIndex (3,5,7),true,(130147/500000)⟩,
   ⟨areaIndex (3,8,9),true,(19647/125000)⟩, ⟨areaIndex (3,7,9),true,(418947/1000000)⟩, ⟨areaIndex (3,8,9),false,(213597/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(106973/250000)⟩, ⟨areaIndex (1,5,8),true,(442553/1000000)⟩, ⟨areaIndex (0,8,9),true,(88847/250000)⟩,
   ⟨areaIndex (0,4,9),true,(180109/250000)⟩, ⟨areaIndex (3,7,9),false,(95197/200000)⟩, ⟨areaIndex (0,3,9),true,(699843/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[182, 3, 8, 19, 182],⟨areaIndex (0,8,9),false,(51571/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[183, 4, 9, 20, 187, 201],⟨areaIndex (2,3,8),false,(223963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[182, 17, 10, 18, 182],⟨areaIndex (0,4,8),false,(346667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[2, 24, 213, 214, 22, 14],⟨areaIndex (0,3,7),true,(3174/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[3, 25, 214, 215, 20, 13],⟨areaIndex (0,4,7),true,(22191/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,3, true⟩,[4, 26, 215, 216, 191, 3, 205],⟨areaIndex (2,3,7),false,(16247/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[5, 27, 216, 217, 188, 11],⟨areaIndex (3,7,9),false,(117897/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[6, 28, 217, 218, 4, 22],⟨areaIndex (4,7,8),false,(82203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[185, 50, 15, 211, 215, 208, 35],⟨areaIndex (2,8,9),true,(24761/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[145, 11, 207, 15, 145],⟨areaIndex (3,5,7),false,(96527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[3, 31, 13, 200, 6, 21],⟨areaIndex (0,3,8),true,(51429/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[4, 32, 14, 201, 228, 6, 20],⟨areaIndex (0,4,8),true,(266291/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(266291/1000000)⟩, ⟨areaIndex (0,3,8),true,(51429/250000)⟩, ⟨areaIndex (3,5,7),false,(96527/250000)⟩,
   ⟨areaIndex (2,8,9),true,(24761/250000)⟩, ⟨areaIndex (4,7,8),false,(82203/500000)⟩, ⟨areaIndex (3,7,9),false,(117897/250000)⟩,
   ⟨areaIndex (2,3,7),false,(16247/31250)⟩, ⟨areaIndex (0,4,7),true,(22191/100000)⟩, ⟨areaIndex (0,3,7),true,(3174/15625)⟩,
   ⟨areaIndex (0,4,8),false,(346667/1000000)⟩, ⟨areaIndex (2,3,8),false,(223963/1000000)⟩, ⟨areaIndex (0,8,9),false,(51571/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,2,3, true⟩,[5, 33, 15, 202, 6, 212],⟨areaIndex (2,3,8),false,(106147/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,7,9, true⟩,[6, 34, 16, 203, 6],⟨areaIndex (7,8,9),false,(55353/250000)⟩⟩,
   .regular ⟨.polynomial 48,[199, 2, 213],⟨areaIndex (0,2,8),false,(16253/31250)⟩⟩, .regular ⟨.polynomial 36,[4, 23, 18],⟨areaIndex (0,3,9),true,(17957/25000)⟩⟩,
   .regular ⟨.polynomial 36,[198, 5, 19],⟨areaIndex (0,8,9),false,(51021/125000)⟩⟩, .regular ⟨.polynomial 56,[5, 25, 32],⟨areaIndex (0,4,9),true,(368449/500000)⟩⟩,
   .regular ⟨.polynomial 57,[208, 21, 39],⟨areaIndex (3,7,9),true,(104891/250000)⟩⟩, .regular ⟨.polynomial 1,[8, 229, 3, 230, 2],⟨areaIndex (0,3,7),true,(21053/100000)⟩⟩,
   .regular ⟨.polynomial 58,[237, 210, 0, 213, 20],⟨areaIndex (3,4,7),true,(114253/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 24, 5, 211, 14],⟨areaIndex (0,3,8),true,(26477/125000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 220, 234, 28, 12],⟨areaIndex (0,2,7),true,(153773/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 213, 234, 29, 24],⟨areaIndex (2,7,8),true,(208769/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(208769/1000000)⟩, ⟨areaIndex (0,2,7),true,(153773/1000000)⟩, ⟨areaIndex (0,3,8),true,(26477/125000)⟩,
   ⟨areaIndex (3,4,7),true,(114253/1000000)⟩, ⟨areaIndex (0,3,7),true,(21053/100000)⟩, ⟨areaIndex (3,7,9),true,(104891/250000)⟩,
   ⟨areaIndex (0,4,9),true,(368449/500000)⟩, ⟨areaIndex (0,8,9),false,(51021/125000)⟩, ⟨areaIndex (0,3,9),true,(17957/25000)⟩,
   ⟨areaIndex (0,2,8),false,(16253/31250)⟩, ⟨areaIndex (7,8,9),false,(55353/250000)⟩, ⟨areaIndex (2,3,8),false,(106147/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[235, 5, 234, 214, 10],⟨areaIndex (0,3,7),true,(53823/250000)⟩⟩, .regular ⟨.polynomial 39,[37, 218, 3, 224, 12],⟨areaIndex (0,4,8),true,(136467/500000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 17, 34, 225, 11],⟨areaIndex (4,8,9),true,(115523/1000000)⟩⟩, .regular ⟨.polynomial 60,[5, 0, 35, 220, 24],⟨areaIndex (3,8,9),true,(41481/250000)⟩⟩,
   .regular ⟨.polynomial 12,[239, 0, 36, 218, 28],⟨areaIndex (7,8,9),true,(93777/500000)⟩⟩, .regular ⟨.polynomial 61,[228, 219, 5, 222, 21],⟨areaIndex (2,3,8),true,(85351/500000)⟩⟩,
   .regular ⟨.polynomial 62,[229, 2, 21, 223, 17],⟨areaIndex (4,8,9),true,(58037/500000)⟩⟩, .regular ⟨.polynomial 63,[224, 2, 221, 0, 23],⟨areaIndex (3,8,9),true,(85877/500000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 7, 40, 11, 14, 222, 25],⟨areaIndex (0,4,8),true,(71103/250000)⟩⟩, .regular ⟨.polynomial 53,[218, 0, 232],⟨areaIndex (0,2,8),false,(20079/40000)⟩⟩,
   .regular ⟨.polynomial 41,[216, 42, 2],⟨areaIndex (0,3,8),false,(121959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,8, false⟩,[1, 11, 246, 12, 0, 5],⟨areaIndex (3,7,8),false,(46191/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(46191/500000)⟩, ⟨areaIndex (0,3,8),false,(121959/500000)⟩, ⟨areaIndex (0,2,8),false,(20079/40000)⟩,
   ⟨areaIndex (0,4,8),true,(71103/250000)⟩, ⟨areaIndex (3,8,9),true,(85877/500000)⟩, ⟨areaIndex (4,8,9),true,(58037/500000)⟩,
   ⟨areaIndex (2,3,8),true,(85351/500000)⟩, ⟨areaIndex (7,8,9),true,(93777/500000)⟩, ⟨areaIndex (3,8,9),true,(41481/250000)⟩,
   ⟨areaIndex (4,8,9),true,(115523/1000000)⟩, ⟨areaIndex (0,4,8),true,(136467/500000)⟩, ⟨areaIndex (0,3,7),true,(53823/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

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
  exact false_of_endpoints (l := 226) (u := 0)
    (index := areaIndex (3,7,8)) (low := (93/1000))
    (high := (46191/500000)) hb17
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RpppmpStage1
