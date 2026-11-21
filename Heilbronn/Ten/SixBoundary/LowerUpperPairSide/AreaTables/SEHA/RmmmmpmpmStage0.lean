module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmmmmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121723/1000000),(633923/1000000)), ((105889/1000000),(67703/200000)), ((135627/250000),(869853/1000000)), ((203903/250000),(907/1000)), ((172523/1000000),(368889/500000)), ((203903/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((127793/250000),(106453/125000)), ((293997/1000000),(293741/500000)), ((43689/200000),(631051/1000000)), ((73371/250000),(356653/500000)), ((810979/1000000),(1)), ((60863/500000),(213/1000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(174080456327/250000000000)⟩, ⟨areaIndex (3,5,9),false,(802852953/1000000000)⟩, ⟨areaIndex (3,4,5),false,(46097/250000)⟩,
   ⟨areaIndex (2,3,5),false,(237386689/250000000)⟩, ⟨areaIndex (1,4,9),false,(221499977429/250000000000)⟩, ⟨areaIndex (1,3,9),false,(351061060707/500000000000)⟩,
   ⟨areaIndex (0,4,9),false,(878276482431/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(392637/500000)⟩, ⟨areaIndex (0,3,7),false,(71560615881/125000000000)⟩,
   ⟨areaIndex (0,3,5),false,(878277/1000000)⟩, ⟨areaIndex (0,2,3),false,(871459847681/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(145272732131/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(150653/250000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(203903/250000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(213276692429/500000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(203903/250000)⟩, ⟨areaIndex (1,3,4),true,(299353459/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(181689/1000000)⟩, ⟨areaIndex (0,3,4),true,(82303398547/500000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(56999945191/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (174080456327/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (802852953/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (46097/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237386689/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (221499977429/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (351061060707/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (878276482431/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (392637/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (71560615881/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878277/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (871459847681/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (145272732131/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (150653/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (203903/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (213276692429/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (203903/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (299353459/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (181689/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (82303398547/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (56999945191/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 2 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 4 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 1 4 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 1 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 1 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 2 3 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,5)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,3,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,5,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (3,7,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,5,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,4,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 3 0 7 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 8 0 1 2 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 12],⟨areaIndex (1,7,8),false,(5723/20000)⟩⟩, .regular ⟨.polynomial 1,[8, 50, 42],⟨areaIndex (3,8,9),false,(299637/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 35, 17],⟨areaIndex (1,8,9),false,(257/500)⟩⟩, .regular ⟨.polynomial 3,[6, 31, 26],⟨areaIndex (3,5,7),false,(577547/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 55, 59, 58, 15],⟨areaIndex (0,2,5),true,(56059/500000)⟩⟩, .regular ⟨.polynomial 5,[63, 53, 62, 58, 15],⟨areaIndex (0,1,9),true,(25959/250000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 48, 54, 49, 14],⟨areaIndex (0,8,9),true,(127847/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 30, 2, 35, 10],⟨areaIndex (0,2,7),true,(42979/200000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 36, 58, 38, 18],⟨areaIndex (3,4,7),true,(13361/125000)⟩⟩, .regular ⟨.polynomial 9,[60, 37, 59, 38, 19],⟨areaIndex (3,5,7),true,(280509/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 37, 58, 38, 20],⟨areaIndex (3,7,9),true,(25959/250000)⟩⟩, .regular ⟨.polynomial 11,[5, 38, 59, 49, 16],⟨areaIndex (0,2,9),true,(105677/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(105677/1000000)⟩, ⟨areaIndex (3,7,9),true,(25959/250000)⟩, ⟨areaIndex (3,5,7),true,(280509/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(13361/125000)⟩, ⟨areaIndex (0,2,7),true,(42979/200000)⟩, ⟨areaIndex (0,8,9),true,(127847/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(25959/250000)⟩, ⟨areaIndex (0,2,5),true,(56059/500000)⟩, ⟨areaIndex (3,5,7),false,(577547/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(257/500)⟩, ⟨areaIndex (3,8,9),false,(299637/500000)⟩, ⟨areaIndex (1,7,8),false,(5723/20000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 24, 5, 1, 10],⟨areaIndex (0,7,9),true,(32463/250000)⟩⟩, .regular ⟨.polynomial 13,[51, 31, 44, 37, 17],⟨areaIndex (2,5,9),true,(81803/500000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 27, 45, 30, 14],⟨areaIndex (1,7,9),true,(149659/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 58, 38, 64, 43, 59, 11],⟨areaIndex (0,2,8),true,(47809/250000)⟩⟩,
   .regular ⟨.polynomial 16,[29, 53, 32, 52, 34, 51, 21],⟨areaIndex (4,5,7),true,(92319/500000)⟩⟩, .regular ⟨.polynomial 17,[50, 37, 32, 53, 14, 19, 21],⟨areaIndex (3,5,8),true,(106559/500000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 31, 46, 49, 53, 4, 19],⟨areaIndex (1,2,7),true,(2517/25000)⟩⟩, .regular ⟨.polynomial 19,[75, 31, 51, 62, 13, 36, 25],⟨areaIndex (1,7,8),true,(96553/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 32, 47, 63, 8, 39, 27],⟨areaIndex (2,7,8),true,(105719/1000000)⟩⟩, .regular ⟨.polynomial 21,[32, 76, 57],⟨areaIndex (0,3,5),true,(22781/125000)⟩⟩,
   .regular ⟨.polynomial 22,[32, 6, 71],⟨areaIndex (2,3,8),false,(73403/125000)⟩⟩, .regular ⟨.polynomial 23,[30, 10, 12],⟨areaIndex (0,3,7),false,(275793/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(275793/500000)⟩, ⟨areaIndex (2,3,8),false,(73403/125000)⟩, ⟨areaIndex (0,3,5),true,(22781/125000)⟩,
   ⟨areaIndex (2,7,8),true,(105719/1000000)⟩, ⟨areaIndex (1,7,8),true,(96553/1000000)⟩, ⟨areaIndex (1,2,7),true,(2517/25000)⟩,
   ⟨areaIndex (3,5,8),true,(106559/500000)⟩, ⟨areaIndex (4,5,7),true,(92319/500000)⟩, ⟨areaIndex (0,2,8),true,(47809/250000)⟩,
   ⟨areaIndex (1,7,9),true,(149659/1000000)⟩, ⟨areaIndex (2,5,9),true,(81803/500000)⟩, ⟨areaIndex (0,7,9),true,(32463/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5, 59, 52],⟨areaIndex (1,2,3),true,(7167/25000)⟩⟩, .regular ⟨.polynomial 25,[29, 10, 41],⟨areaIndex (1,4,7),false,(643341/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 52, 17],⟨areaIndex (2,3,4),true,(36611/125000)⟩⟩, .regular ⟨.polynomial 27,[30, 55, 17],⟨areaIndex (2,5,7),false,(288019/500000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 7, 47],⟨areaIndex (2,3,8),true,(291719/1000000)⟩⟩, .regular ⟨.polynomial 29,[51, 8, 43],⟨areaIndex (2,5,7),true,(291719/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[49, 19, 42],⟨areaIndex (3,8,9),true,(72459/250000)⟩⟩, .regular ⟨.polynomial 31,[14, 47, 44],⟨areaIndex (4,5,9),true,(185319/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [77, 4] ⟨areaIndex (0,2,5),true,(60949/500000)⟩, .regular ⟨.polynomial 33,[8],⟨areaIndex (1,2,5),true,(7167/25000)⟩⟩,
   .regular ⟨.polynomial 34,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[45, 63, 85, 27, 2, 0],⟨areaIndex (2,5,7),false,(506821/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(506821/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(7167/25000)⟩,
   ⟨areaIndex (0,2,5),true,(60949/500000)⟩, ⟨areaIndex (4,5,9),true,(185319/500000)⟩, ⟨areaIndex (3,8,9),true,(72459/250000)⟩,
   ⟨areaIndex (2,5,7),true,(291719/1000000)⟩, ⟨areaIndex (2,3,8),true,(291719/1000000)⟩, ⟨areaIndex (2,5,7),false,(288019/500000)⟩,
   ⟨areaIndex (2,3,4),true,(36611/125000)⟩, ⟨areaIndex (1,4,7),false,(643341/1000000)⟩, ⟨areaIndex (1,2,3),true,(7167/25000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[46, 64, 86, 28, 88, 9],⟨areaIndex (3,4,7),true,(22267/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[47, 65, 87, 29, 15, 66],⟨areaIndex (3,5,7),true,(280569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[14, 57, 81, 87, 86, 25],⟨areaIndex (0,8,9),true,(27781/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[46, 28, 26, 89, 86, 60, 7],⟨areaIndex (4,5,7),true,(95821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[47, 9, 1, 89, 92, 86],⟨areaIndex (0,4,8),true,(111307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[48, 10, 2, 90, 99, 16, 79],⟨areaIndex (1,2,8),true,(127259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[49, 11, 3, 91, 49],⟨areaIndex (3,8,9),false,(553369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[17, 60, 23, 76, 98, 90, 88],⟨areaIndex (0,5,8),true,(119887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[9, 6, 14, 72, 54, 22],⟨areaIndex (0,3,7),false,(483129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[10, 7, 15, 73, 10],⟨areaIndex (3,5,7),false,(522281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 28, 68, 17, 104, 103, 101],⟨areaIndex (0,1,8),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 61, 26, 69, 20, 68, 10],⟨areaIndex (3,4,8),true,(133043/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(133043/1000000)⟩, ⟨areaIndex (0,1,8),true,(112071/1000000)⟩, ⟨areaIndex (3,5,7),false,(522281/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(483129/1000000)⟩, ⟨areaIndex (0,5,8),true,(119887/1000000)⟩, ⟨areaIndex (3,8,9),false,(553369/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(127259/1000000)⟩, ⟨areaIndex (0,4,8),true,(111307/1000000)⟩, ⟨areaIndex (4,5,7),true,(95821/500000)⟩,
   ⟨areaIndex (0,8,9),true,(27781/200000)⟩, ⟨areaIndex (3,5,7),true,(280569/1000000)⟩, ⟨areaIndex (3,4,7),true,(22267/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[5, 60, 37, 67, 96, 9],⟨areaIndex (0,7,9),true,(142699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[49, 62, 65, 9, 88, 15, 87],⟨areaIndex (1,2,7),true,(143709/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[93, 29],⟨areaIndex (0,2,3),true,(705569/1000000)⟩⟩, .regular ⟨.polynomial 0,[31, 63],⟨areaIndex (1,4,9),true,(696403/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 101, 86],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 96, 70],⟨areaIndex (0,4,7),true,(297307/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 97, 68],⟨areaIndex (0,5,7),true,(305887/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 90, 83],⟨areaIndex (1,2,3),true,(329709/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 89, 81],⟨areaIndex (1,2,4),true,(313259/1000000)⟩⟩, .regular ⟨.polynomial 41,[91, 90, 9],⟨areaIndex (1,3,4),true,(319043/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[86, 84, 21],⟨areaIndex (2,3,4),true,(59467/200000)⟩⟩, .regular ⟨.polynomial 43,[19, 75, 72],⟨areaIndex (4,5,9),true,(188821/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(188821/500000)⟩, ⟨areaIndex (2,3,4),true,(59467/200000)⟩, ⟨areaIndex (1,3,4),true,(319043/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(313259/1000000)⟩, ⟨areaIndex (1,2,3),true,(329709/1000000)⟩, ⟨areaIndex (0,5,7),true,(305887/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(297307/1000000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (1,4,9),true,(696403/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(705569/1000000)⟩, ⟨areaIndex (1,2,7),true,(143709/1000000)⟩, ⟨areaIndex (0,7,9),true,(142699/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[118, 108, 7, 48, 70],⟨areaIndex (0,1,9),true,(110207/1000000)⟩⟩, .regular ⟨.polynomial 6,[110, 12, 109, 104, 16],⟨areaIndex (0,8,9),true,(8053/50000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 32, 29, 90, 27],⟨areaIndex (0,2,7),true,(239431/1000000)⟩⟩, .regular ⟨.polynomial 8,[115, 91, 113, 4, 73],⟨areaIndex (3,4,7),true,(56379/500000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 88, 110, 102, 68],⟨areaIndex (0,2,9),true,(2151/20000)⟩⟩, .regular ⟨.polynomial 15,[94, 108, 35, 114, 93, 21, 19],⟨areaIndex (0,2,8),true,(54631/250000)⟩⟩,
   .regular ⟨.polynomial 16,[79, 8, 82, 102, 6, 101, 71],⟨areaIndex (4,5,7),true,(25039/125000)⟩⟩, .regular ⟨.polynomial 45,[110, 94, 79, 16, 5, 95, 44],⟨areaIndex (0,7,9),true,(75989/500000)⟩⟩,
   .regular ⟨.polynomial 46,[126, 82, 34, 111, 123, 47, 67],⟨areaIndex (0,2,5),true,(39439/250000)⟩⟩, .regular ⟨.polynomial 19,[125, 81, 17, 112, 8, 86, 75],⟨areaIndex (1,7,8),true,(48741/500000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 82, 97, 113, 5, 89, 77],⟨areaIndex (2,7,8),true,(107311/1000000)⟩⟩, .regular ⟨.polynomial 22,[81, 5, 120],⟨areaIndex (2,3,8),false,(8749/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(8749/15625)⟩, ⟨areaIndex (2,7,8),true,(107311/1000000)⟩, ⟨areaIndex (1,7,8),true,(48741/500000)⟩,
   ⟨areaIndex (0,2,5),true,(39439/250000)⟩, ⟨areaIndex (0,7,9),true,(75989/500000)⟩, ⟨areaIndex (4,5,7),true,(25039/125000)⟩,
   ⟨areaIndex (0,2,8),true,(54631/250000)⟩, ⟨areaIndex (0,2,9),true,(2151/20000)⟩, ⟨areaIndex (3,4,7),true,(56379/500000)⟩,
   ⟨areaIndex (0,2,7),true,(239431/1000000)⟩, ⟨areaIndex (0,8,9),true,(8053/50000)⟩, ⟨areaIndex (0,1,9),true,(110207/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[100, 98, 8],⟨areaIndex (2,3,4),true,(149379/500000)⟩⟩, .regular ⟨.polynomial 28,[101, 2, 92],⟨areaIndex (2,3,8),true,(293311/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[96, 3, 88],⟨areaIndex (2,5,7),true,(293311/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 91, 88],⟨areaIndex (4,5,9),true,(48289/125000)⟩⟩,
   .regular ⟨.polynomial 33,[20],⟨areaIndex (1,2,5),true,(329709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[87, 105, 127, 14, 8, 42],⟨areaIndex (2,5,7),false,(251497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[88, 106, 128, 15, 130, 5],⟨areaIndex (3,4,7),true,(56607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[34, 98, 122, 128, 127, 11],⟨areaIndex (0,8,9),true,(81423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[35, 99, 123, 129, 138, 24, 30],⟨areaIndex (1,2,8),true,(74163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[88, 50, 1, 130, 133, 127],⟨areaIndex (0,4,8),true,(4653/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[89, 51, 2, 131, 89],⟨areaIndex (3,8,9),false,(132357/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[89, 99, 15, 29, 139, 87],⟨areaIndex (1,4,7),false,(626797/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(626797/1000000)⟩, ⟨areaIndex (3,8,9),false,(132357/250000)⟩, ⟨areaIndex (0,4,8),true,(4653/40000)⟩,
   ⟨areaIndex (1,2,8),true,(74163/500000)⟩, ⟨areaIndex (0,8,9),true,(81423/500000)⟩, ⟨areaIndex (3,4,7),true,(56607/500000)⟩,
   ⟨areaIndex (2,5,7),false,(251497/500000)⟩, ⟨areaIndex (1,2,5),true,(329709/1000000)⟩, ⟨areaIndex (4,5,9),true,(48289/125000)⟩,
   ⟨areaIndex (2,5,7),true,(293311/1000000)⟩, ⟨areaIndex (2,3,8),true,(293311/1000000)⟩, ⟨areaIndex (2,3,4),true,(149379/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 101, 14, 117, 139, 131, 29],⟨areaIndex (0,5,8),true,(62293/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[50, 47, 10, 113, 95, 63],⟨areaIndex (0,3,7),false,(301/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[51, 48, 11, 114, 51],⟨areaIndex (3,5,7),false,(520689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[52, 69, 109, 13, 145, 34, 142],⟨areaIndex (0,1,8),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 102, 17, 110, 15, 109, 9],⟨areaIndex (3,4,8),true,(6739/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[6, 101, 78, 108, 137, 9],⟨areaIndex (0,7,9),true,(153847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[90, 103, 106, 23, 33, 13, 128],⟨areaIndex (1,2,7),true,(9627/62500)⟩⟩, .regular ⟨.polynomial 35,[134, 20],⟨areaIndex (0,2,3),true,(707161/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 104],⟨areaIndex (1,4,9),true,(174333/250000)⟩⟩, .regular ⟨.polynomial 36,[5, 142, 127],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 137, 111],⟨areaIndex (0,4,7),true,(12093/40000)⟩⟩, .regular ⟨.polynomial 38,[10, 138, 109],⟨areaIndex (0,5,7),true,(155293/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(155293/500000)⟩, ⟨areaIndex (0,4,7),true,(12093/40000)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(174333/250000)⟩, ⟨areaIndex (0,2,3),true,(707161/1000000)⟩, ⟨areaIndex (1,2,7),true,(9627/62500)⟩,
   ⟨areaIndex (0,7,9),true,(153847/1000000)⟩, ⟨areaIndex (3,4,8),true,(6739/50000)⟩, ⟨areaIndex (0,1,8),true,(114027/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(520689/1000000)⟩, ⟨areaIndex (0,3,7),false,(301/625)⟩, ⟨areaIndex (0,5,8),true,(62293/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[5, 131, 124],⟨areaIndex (1,2,3),true,(5313/15625)⟩⟩, .regular ⟨.polynomial 40,[16, 130, 122],⟨areaIndex (1,2,4),true,(167163/500000)⟩⟩,
   .regular ⟨.polynomial 41,[132, 131, 9],⟨areaIndex (1,3,4),true,(16039/50000)⟩⟩, .regular ⟨.polynomial 42,[127, 125, 20],⟨areaIndex (2,3,4),true,(149607/500000)⟩⟩,
   .regular ⟨.polynomial 5,[158, 148, 6, 35, 110],⟨areaIndex (0,1,9),true,(111089/1000000)⟩⟩, .regular ⟨.polynomial 6,[150, 11, 149, 144, 15],⟨areaIndex (0,8,9),true,(40931/250000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 27, 33, 130, 67],⟨areaIndex (0,2,7),true,(244861/1000000)⟩⟩, .regular ⟨.polynomial 8,[155, 131, 153, 3, 113],⟨areaIndex (3,4,7),true,(1417/12500)⟩⟩,
   .regular ⟨.polynomial 44,[3, 128, 150, 142, 108],⟨areaIndex (0,2,9),true,(26957/250000)⟩⟩, .regular ⟨.polynomial 15,[134, 148, 30, 154, 133, 20, 18],⟨areaIndex (0,2,8),true,(55079/250000)⟩⟩,
   .regular ⟨.polynomial 16,[119, 7, 122, 142, 30, 141, 111],⟨areaIndex (4,5,7),true,(20169/100000)⟩⟩, .regular ⟨.polynomial 45,[150, 134, 119, 15, 5, 135, 35],⟨areaIndex (0,7,9),true,(40023/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(40023/250000)⟩, ⟨areaIndex (4,5,7),true,(20169/100000)⟩, ⟨areaIndex (0,2,8),true,(55079/250000)⟩,
   ⟨areaIndex (0,2,9),true,(26957/250000)⟩, ⟨areaIndex (3,4,7),true,(1417/12500)⟩, ⟨areaIndex (0,2,7),true,(244861/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(40931/250000)⟩, ⟨areaIndex (0,1,9),true,(111089/1000000)⟩, ⟨areaIndex (2,3,4),true,(149607/500000)⟩,
   ⟨areaIndex (1,3,4),true,(16039/50000)⟩, ⟨areaIndex (1,2,4),true,(167163/500000)⟩, ⟨areaIndex (1,2,3),true,(5313/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 46,[166, 122, 31, 151, 163, 37, 107],⟨areaIndex (0,2,5),true,(86129/500000)⟩⟩, .regular ⟨.polynomial 19,[165, 121, 16, 152, 8, 126, 115],⟨areaIndex (1,7,8),true,(48837/500000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 122, 137, 153, 5, 129, 117],⟨areaIndex (2,7,8),true,(107533/1000000)⟩⟩, .regular ⟨.polynomial 22,[121, 5, 160],⟨areaIndex (2,3,8),false,(8721/15625)⟩⟩,
   .regular ⟨.polynomial 26,[140, 138, 8],⟨areaIndex (2,3,4),true,(1871/6250)⟩⟩, .regular ⟨.polynomial 28,[141, 2, 132],⟨areaIndex (2,3,8),true,(293533/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[136, 3, 128],⟨areaIndex (2,5,7),true,(293533/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 131, 128],⟨areaIndex (4,5,9),true,(38769/100000)⟩⟩,
   .regular ⟨.polynomial 33,[19],⟨areaIndex (1,2,5),true,(5313/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[127, 145, 167, 14, 8, 82],⟨areaIndex (2,5,7),false,(501447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[128, 146, 168, 15, 170, 5],⟨areaIndex (3,4,7),true,(113407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[33, 138, 162, 168, 167, 11],⟨areaIndex (0,8,9),true,(16493/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(16493/100000)⟩, ⟨areaIndex (3,4,7),true,(113407/1000000)⟩, ⟨areaIndex (2,5,7),false,(501447/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5313/15625)⟩, ⟨areaIndex (4,5,9),true,(38769/100000)⟩, ⟨areaIndex (2,5,7),true,(293533/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(293533/1000000)⟩, ⟨areaIndex (2,3,4),true,(1871/6250)⟩, ⟨areaIndex (2,3,8),false,(8721/15625)⟩,
   ⟨areaIndex (2,7,8),true,(107533/1000000)⟩, ⟨areaIndex (1,7,8),true,(48837/500000)⟩, ⟨areaIndex (0,2,5),true,(86129/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[34, 139, 163, 169, 178, 23, 29],⟨areaIndex (1,2,8),true,(152489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[128, 90, 1, 170, 173, 167],⟨areaIndex (0,4,8),true,(58381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[128, 138, 14, 27, 178, 126],⟨areaIndex (1,4,7),false,(618611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 140, 13, 156, 178, 170, 27],⟨areaIndex (0,5,8),true,(125711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[89, 86, 9, 152, 134, 102],⟨areaIndex (0,3,7),false,(240693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[90, 87, 10, 153, 90],⟨areaIndex (3,5,7),false,(520467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[91, 108, 148, 12, 184, 32, 181],⟨areaIndex (0,1,8),true,(114227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 141, 16, 149, 14, 148, 8],⟨areaIndex (3,4,8),true,(8441/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[128, 141, 144, 21, 30, 11, 166],⟨areaIndex (1,2,7),true,(9889/62500)⟩⟩, .regular ⟨.polynomial 35,[172, 18],⟨areaIndex (0,2,3),true,(707383/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 142],⟨areaIndex (1,4,9),true,(174381/250000)⟩⟩, .regular ⟨.polynomial 36,[4, 180, 165],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (1,4,9),true,(174381/250000)⟩, ⟨areaIndex (0,2,3),true,(707383/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9889/62500)⟩, ⟨areaIndex (3,4,8),true,(8441/62500)⟩, ⟨areaIndex (0,1,8),true,(114227/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(520467/1000000)⟩, ⟨areaIndex (0,3,7),false,(240693/500000)⟩, ⟨areaIndex (0,5,8),true,(125711/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(618611/1000000)⟩, ⟨areaIndex (0,4,8),true,(58381/500000)⟩, ⟨areaIndex (1,2,8),true,(152489/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[10, 175, 149],⟨areaIndex (0,4,7),true,(151381/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 176, 147],⟨areaIndex (0,5,7),true,(311711/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 169, 162],⟨areaIndex (1,2,3),true,(10757/31250)⟩⟩, .regular ⟨.polynomial 40,[14, 168, 160],⟨areaIndex (1,2,4),true,(338489/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[170, 169, 8],⟨areaIndex (1,3,4),true,(10033/31250)⟩⟩, .regular ⟨.polynomial 42,[165, 163, 18],⟨areaIndex (2,3,4),true,(299407/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[196, 186, 6, 33, 148],⟨areaIndex (0,1,9),true,(111209/1000000)⟩⟩, .regular ⟨.polynomial 6,[188, 31, 187, 182, 14],⟨areaIndex (0,8,9),true,(165003/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 25, 31, 168, 105],⟨areaIndex (0,2,7),true,(246593/1000000)⟩⟩, .regular ⟨.polynomial 8,[193, 169, 191, 3, 151],⟨areaIndex (3,4,7),true,(56711/500000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 166, 188, 180, 146],⟨areaIndex (0,2,9),true,(53933/500000)⟩⟩, .regular ⟨.polynomial 15,[172, 186, 28, 192, 171, 19, 17],⟨areaIndex (0,2,8),true,(220651/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(220651/1000000)⟩, ⟨areaIndex (0,2,9),true,(53933/500000)⟩, ⟨areaIndex (3,4,7),true,(56711/500000)⟩,
   ⟨areaIndex (0,2,7),true,(246593/1000000)⟩, ⟨areaIndex (0,8,9),true,(165003/1000000)⟩, ⟨areaIndex (0,1,9),true,(111209/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(299407/1000000)⟩, ⟨areaIndex (1,3,4),true,(10033/31250)⟩, ⟨areaIndex (1,2,4),true,(338489/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(10757/31250)⟩, ⟨areaIndex (0,5,7),true,(311711/1000000)⟩, ⟨areaIndex (0,4,7),true,(151381/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[157, 7, 160, 180, 28, 179, 149],⟨areaIndex (4,5,7),true,(201909/1000000)⟩⟩, .regular ⟨.polynomial 45,[188, 172, 157, 15, 5, 173, 33],⟨areaIndex (0,7,9),true,(20107/125000)⟩⟩,
   .regular ⟨.polynomial 46,[204, 160, 29, 189, 201, 35, 145],⟨areaIndex (0,2,5),true,(35137/200000)⟩⟩, .regular ⟨.polynomial 19,[203, 159, 16, 190, 8, 164, 153],⟨areaIndex (1,7,8),true,(97707/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 160, 175, 191, 5, 167, 155],⟨areaIndex (2,7,8),true,(107563/1000000)⟩⟩, .regular ⟨.polynomial 22,[159, 5, 198],⟨areaIndex (2,3,8),false,(557809/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[178, 176, 8],⟨areaIndex (2,3,4),true,(149711/500000)⟩⟩, .regular ⟨.polynomial 28,[179, 2, 170],⟨areaIndex (2,3,8),true,(293563/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[174, 3, 166],⟨areaIndex (2,5,7),true,(293563/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 169, 166],⟨areaIndex (4,5,9),true,(387909/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19],⟨areaIndex (1,2,5),true,(10757/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[165, 183, 205, 14, 8, 120],⟨areaIndex (2,5,7),false,(501081/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(501081/1000000)⟩, ⟨areaIndex (1,2,5),true,(10757/31250)⟩, ⟨areaIndex (4,5,9),true,(387909/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(293563/1000000)⟩, ⟨areaIndex (2,3,8),true,(293563/1000000)⟩, ⟨areaIndex (2,3,4),true,(149711/500000)⟩,
   ⟨areaIndex (2,3,8),false,(557809/1000000)⟩, ⟨areaIndex (2,7,8),true,(107563/1000000)⟩, ⟨areaIndex (1,7,8),true,(97707/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(35137/200000)⟩, ⟨areaIndex (0,7,9),true,(20107/125000)⟩, ⟨areaIndex (4,5,7),true,(201909/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[166, 184, 206, 15, 208, 5],⟨areaIndex (3,4,7),true,(113427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[32, 176, 200, 206, 205, 11],⟨areaIndex (0,8,9),true,(165151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[33, 177, 201, 207, 216, 23, 29],⟨areaIndex (1,2,8),true,(30827/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[166, 128, 1, 208, 211, 205],⟨areaIndex (0,4,8),true,(14601/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[166, 176, 14, 27, 216, 164],⟨areaIndex (1,4,7),false,(617841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 178, 13, 194, 216, 208, 27],⟨areaIndex (0,5,8),true,(125921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[127, 124, 9, 190, 172, 140],⟨areaIndex (0,3,7),false,(240679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[128, 125, 10, 191, 128],⟨areaIndex (3,5,7),false,(520437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[129, 146, 186, 12, 222, 32, 219],⟨areaIndex (0,1,8),true,(14281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 179, 16, 187, 14, 186, 8],⟨areaIndex (3,4,8),true,(67551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[166, 179, 182, 21, 30, 11, 204],⟨areaIndex (1,2,7),true,(7967/50000)⟩⟩, .regular ⟨.polynomial 35,[210, 18],⟨areaIndex (0,2,3),true,(707413/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(707413/1000000)⟩, ⟨areaIndex (1,2,7),true,(7967/50000)⟩, ⟨areaIndex (3,4,8),true,(67551/500000)⟩,
   ⟨areaIndex (0,1,8),true,(14281/125000)⟩, ⟨areaIndex (3,5,7),false,(520437/1000000)⟩, ⟨areaIndex (0,3,7),false,(240679/500000)⟩,
   ⟨areaIndex (0,5,8),true,(125921/1000000)⟩, ⟨areaIndex (1,4,7),false,(617841/1000000)⟩, ⟨areaIndex (0,4,8),true,(14601/125000)⟩,
   ⟨areaIndex (1,2,8),true,(30827/200000)⟩, ⟨areaIndex (0,8,9),true,(165151/1000000)⟩, ⟨areaIndex (3,4,7),true,(113427/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[20, 180],⟨areaIndex (1,4,9),true,(697557/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 218, 203],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 213, 187],⟨areaIndex (0,4,7),true,(37851/125000)⟩⟩, .regular ⟨.polynomial 38,[9, 214, 185],⟨areaIndex (0,5,7),true,(311921/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 207, 200],⟨areaIndex (1,2,3),true,(17267/50000)⟩⟩, .regular ⟨.polynomial 40,[14, 206, 198],⟨areaIndex (1,2,4),true,(68027/200000)⟩⟩,
   .regular ⟨.polynomial 41,[208, 207, 8],⟨areaIndex (1,3,4),true,(160551/500000)⟩⟩, .regular ⟨.polynomial 42,[203, 201, 18],⟨areaIndex (2,3,4),true,(299427/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[234, 224, 6, 33, 186],⟨areaIndex (0,1,9),true,(4449/40000)⟩⟩, .regular ⟨.polynomial 6,[226, 31, 225, 220, 14],⟨areaIndex (0,8,9),true,(165161/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 25, 31, 206, 143],⟨areaIndex (0,2,7),true,(246977/1000000)⟩⟩, .regular ⟨.polynomial 8,[231, 207, 229, 3, 189],⟨areaIndex (3,4,7),true,(28357/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(28357/250000)⟩, ⟨areaIndex (0,2,7),true,(246977/1000000)⟩, ⟨areaIndex (0,8,9),true,(165161/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(4449/40000)⟩, ⟨areaIndex (2,3,4),true,(299427/1000000)⟩, ⟨areaIndex (1,3,4),true,(160551/500000)⟩,
   ⟨areaIndex (1,2,4),true,(68027/200000)⟩, ⟨areaIndex (1,2,3),true,(17267/50000)⟩, ⟨areaIndex (0,5,7),true,(311921/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(37851/125000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (1,4,9),true,(697557/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 44,[3, 204, 226, 218, 184],⟨areaIndex (0,2,9),true,(107871/1000000)⟩⟩, .regular ⟨.polynomial 15,[210, 224, 28, 230, 209, 19, 17],⟨areaIndex (0,2,8),true,(110353/500000)⟩⟩,
   .regular ⟨.polynomial 16,[195, 7, 198, 218, 28, 217, 187],⟨areaIndex (4,5,7),true,(25243/125000)⟩⟩, .regular ⟨.polynomial 45,[226, 210, 195, 15, 5, 211, 33],⟨areaIndex (0,7,9),true,(20123/125000)⟩⟩,
   .regular ⟨.polynomial 46,[242, 198, 29, 227, 239, 35, 183],⟨areaIndex (0,2,5),true,(88529/500000)⟩⟩, .regular ⟨.polynomial 19,[241, 197, 16, 228, 8, 202, 191],⟨areaIndex (1,7,8),true,(6107/62500)⟩⟩,
   .regular ⟨.polynomial 20,[18, 198, 213, 229, 5, 205, 193],⟨areaIndex (2,7,8),true,(6723/62500)⟩⟩, .regular ⟨.polynomial 22,[197, 5, 236],⟨areaIndex (2,3,8),false,(278877/500000)⟩⟩,
   .regular ⟨.polynomial 26,[216, 214, 8],⟨areaIndex (2,3,4),true,(74857/250000)⟩⟩, .regular ⟨.polynomial 28,[217, 2, 208],⟨areaIndex (2,3,8),true,(4587/15625)⟩⟩,
   .regular ⟨.polynomial 29,[212, 3, 204],⟨areaIndex (2,5,7),true,(4587/15625)⟩⟩, .regular ⟨.polynomial 31,[8, 207, 204],⟨areaIndex (4,5,9),true,(48493/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(48493/125000)⟩, ⟨areaIndex (2,5,7),true,(4587/15625)⟩, ⟨areaIndex (2,3,8),true,(4587/15625)⟩,
   ⟨areaIndex (2,3,4),true,(74857/250000)⟩, ⟨areaIndex (2,3,8),false,(278877/500000)⟩, ⟨areaIndex (2,7,8),true,(6723/62500)⟩,
   ⟨areaIndex (1,7,8),true,(6107/62500)⟩, ⟨areaIndex (0,2,5),true,(88529/500000)⟩, ⟨areaIndex (0,7,9),true,(20123/125000)⟩,
   ⟨areaIndex (4,5,7),true,(25243/125000)⟩, ⟨areaIndex (0,2,8),true,(110353/500000)⟩, ⟨areaIndex (0,2,9),true,(107871/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[19],⟨areaIndex (1,2,5),true,(17267/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[203, 221, 243, 14, 8, 158],⟨areaIndex (2,5,7),false,(250467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[204, 222, 244, 15, 246, 5],⟨areaIndex (3,4,7),true,(113429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[32, 214, 238, 244, 243, 11],⟨areaIndex (0,8,9),true,(33037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[203, 165, 0, 245, 248, 242],⟨areaIndex (0,4,8),true,(7301/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[203, 213, 13, 26, 253, 201],⟨areaIndex (1,4,7),false,(38607/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 215, 12, 231, 253, 245, 26],⟨areaIndex (0,5,8),true,(125959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[164, 161, 8, 227, 209, 177],⟨areaIndex (0,3,7),false,(481353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[165, 162, 9, 228, 165],⟨areaIndex (3,5,7),false,(32527/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[166, 183, 223, 11, 259, 31, 256],⟨areaIndex (0,1,8),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[167, 184, 224, 12, 167],⟨areaIndex (3,5,8),false,(32527/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 217, 16, 225, 14, 224, 8],⟨areaIndex (3,4,8),true,(33779/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(33779/250000)⟩, ⟨areaIndex (3,5,8),false,(32527/62500)⟩, ⟨areaIndex (0,1,8),true,(457/4000)⟩,
   ⟨areaIndex (3,5,7),false,(32527/62500)⟩, ⟨areaIndex (0,3,7),false,(481353/1000000)⟩, ⟨areaIndex (0,5,8),true,(125959/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(38607/62500)⟩, ⟨areaIndex (0,4,8),true,(7301/62500)⟩, ⟨areaIndex (0,8,9),true,(33037/200000)⟩,
   ⟨areaIndex (3,4,7),true,(113429/1000000)⟩, ⟨areaIndex (2,5,7),false,(250467/500000)⟩, ⟨areaIndex (1,2,5),true,(17267/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[204, 217, 220, 21, 30, 11, 242],⟨areaIndex (1,2,7),true,(159709/1000000)⟩⟩, .regular ⟨.polynomial 35,[248, 18],⟨areaIndex (0,2,3),true,(353709/500000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 218],⟨areaIndex (1,4,9),true,(348781/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 256, 241],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 251, 225],⟨areaIndex (0,4,7),true,(9463/31250)⟩⟩, .regular ⟨.polynomial 38,[10, 252, 223],⟨areaIndex (0,5,7),true,(311959/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 245, 238],⟨areaIndex (1,2,3),true,(345709/1000000)⟩⟩, .regular ⟨.polynomial 41,[245, 244, 7],⟨areaIndex (1,3,4),true,(80279/250000)⟩⟩,
   .regular ⟨.polynomial 42,[240, 238, 17],⟨areaIndex (2,3,4),true,(299429/1000000)⟩⟩, .regular ⟨.polynomial 5,[271, 261, 5, 32, 223],⟨areaIndex (0,1,9),true,(111227/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[263, 30, 262, 257, 14],⟨areaIndex (0,8,9),true,(165187/1000000)⟩⟩, .regular ⟨.polynomial 7,[9, 24, 30, 243, 180],⟨areaIndex (0,2,7),true,(61781/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(61781/250000)⟩, ⟨areaIndex (0,8,9),true,(165187/1000000)⟩, ⟨areaIndex (0,1,9),true,(111227/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(299429/1000000)⟩, ⟨areaIndex (1,3,4),true,(80279/250000)⟩, ⟨areaIndex (1,2,3),true,(345709/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(311959/1000000)⟩, ⟨areaIndex (0,4,7),true,(9463/31250)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩,
   ⟨areaIndex (1,4,9),true,(348781/500000)⟩, ⟨areaIndex (0,2,3),true,(353709/500000)⟩, ⟨areaIndex (1,2,7),true,(159709/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[245, 259, 25, 265, 244, 17, 15],⟨areaIndex (0,2,8),true,(55179/250000)⟩⟩, .regular ⟨.polynomial 16,[230, 5, 233, 253, 25, 252, 222],⟨areaIndex (4,5,7),true,(201951/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[261, 245, 230, 12, 3, 246, 30],⟨areaIndex (0,7,9),true,(32201/200000)⟩⟩, .regular ⟨.polynomial 46,[277, 233, 26, 262, 274, 32, 218],⟨areaIndex (0,2,5),true,(88711/500000)⟩⟩,
   .regular ⟨.polynomial 19,[276, 232, 13, 263, 6, 237, 226],⟨areaIndex (1,7,8),true,(97713/1000000)⟩⟩, .regular ⟨.polynomial 22,[231, 4, 270],⟨areaIndex (2,3,8),false,(34859/62500)⟩⟩,
   .regular ⟨.polynomial 31,[4, 238, 235],⟨areaIndex (4,5,9),true,(387951/1000000)⟩⟩, .regular ⟨.polynomial 33,[12],⟨areaIndex (1,2,5),true,(345709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[234, 252, 274, 8, 4, 189],⟨areaIndex (2,5,7),false,(100179/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[25, 244, 268, 274, 273, 6],⟨areaIndex (0,8,9),true,(165191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[233, 195, 0, 275, 278, 272],⟨areaIndex (0,4,8),true,(116817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,4,5, false⟩,[234, 196, 1, 276, 274, 248, 4],⟨areaIndex (4,5,8),true,(127931/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(127931/1000000)⟩, ⟨areaIndex (0,4,8),true,(116817/1000000)⟩, ⟨areaIndex (0,8,9),true,(165191/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(100179/200000)⟩, ⟨areaIndex (1,2,5),true,(345709/1000000)⟩, ⟨areaIndex (4,5,9),true,(387951/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(34859/62500)⟩, ⟨areaIndex (1,7,8),true,(97713/1000000)⟩, ⟨areaIndex (0,2,5),true,(88711/500000)⟩,
   ⟨areaIndex (0,7,9),true,(32201/200000)⟩, ⟨areaIndex (4,5,7),true,(201951/1000000)⟩, ⟨areaIndex (0,2,8),true,(55179/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[234, 244, 9, 19, 284, 232],⟨areaIndex (1,4,7),false,(61769/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 246, 8, 262, 284, 276, 19],⟨areaIndex (0,5,8),true,(62983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[195, 192, 39, 258, 24, 10],⟨areaIndex (0,2,7),true,(247161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 245, 44, 253, 18, 252, 36],⟨areaIndex (3,4,8),true,(1689/12500)⟩⟩,
   .regular ⟨.polynomial 0,[11, 244],⟨areaIndex (1,4,9),true,(697563/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 276, 250],⟨areaIndex (0,4,7),true,(302817/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 277, 248],⟨areaIndex (0,5,7),true,(155983/500000)⟩⟩, .regular ⟨.polynomial 41,[269, 268, 3],⟨areaIndex (1,3,4),true,(2007/6250)⟩⟩,
   .regular ⟨.polynomial 47,[261, 258, 8],⟨areaIndex (2,4,5),true,(313931/1000000)⟩⟩, .regular ⟨.polynomial 15,[266, 280, 46, 286, 265, 7, 36],⟨areaIndex (0,2,8),true,(220717/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[251, 2, 254, 274, 15, 273, 243],⟨areaIndex (4,5,7),true,(6311/31250)⟩⟩, .regular ⟨.polynomial 45,[282, 266, 251, 33, 13, 267, 17],⟨areaIndex (0,7,9),true,(10063/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(10063/62500)⟩, ⟨areaIndex (4,5,7),true,(6311/31250)⟩, ⟨areaIndex (0,2,8),true,(220717/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(313931/1000000)⟩, ⟨areaIndex (1,3,4),true,(2007/6250)⟩, ⟨areaIndex (0,5,7),true,(155983/500000)⟩,
   ⟨areaIndex (0,4,7),true,(302817/1000000)⟩, ⟨areaIndex (1,4,9),true,(697563/1000000)⟩, ⟨areaIndex (3,4,8),true,(1689/12500)⟩,
   ⟨areaIndex (0,2,7),true,(247161/1000000)⟩, ⟨areaIndex (0,5,8),true,(62983/500000)⟩, ⟨areaIndex (1,4,7),false,(61769/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[298, 254, 16, 283, 295, 53, 239],⟨areaIndex (0,2,5),true,(88771/500000)⟩⟩, .regular ⟨.polynomial 22,[251, 3, 290],⟨areaIndex (2,3,8),false,(557743/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 258, 255],⟨areaIndex (4,5,9),true,(24247/62500)⟩⟩, .regular ⟨.polynomial 48,[6],⟨areaIndex (2,3,4),false,(686069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[254, 272, 294, 13, 3, 209],⟨areaIndex (2,5,7),false,(500883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[45, 264, 288, 294, 293, 5],⟨areaIndex (0,8,9),true,(20649/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[252, 262, 6, 12, 302, 250],⟨areaIndex (1,4,7),false,(617687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 264, 26, 280, 302, 294, 12],⟨areaIndex (0,5,8),true,(125967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 262, 61, 270, 35, 269, 53],⟨areaIndex (3,4,8),true,(135121/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 292, 263],⟨areaIndex (0,5,7),true,(311967/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[284, 283, 1],⟨areaIndex (1,3,4),true,(321121/1000000)⟩⟩, .regular ⟨.polynomial 16,[264, 0, 267, 287, 8, 286, 256],⟨areaIndex (4,5,7),true,(201953/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(201953/1000000)⟩, ⟨areaIndex (1,3,4),true,(321121/1000000)⟩, ⟨areaIndex (0,5,7),true,(311967/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(135121/1000000)⟩, ⟨areaIndex (0,5,8),true,(125967/1000000)⟩, ⟨areaIndex (1,4,7),false,(617687/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(20649/125000)⟩, ⟨areaIndex (2,5,7),false,(500883/1000000)⟩, ⟨areaIndex (2,3,4),false,(686069/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(24247/62500)⟩, ⟨areaIndex (2,3,8),false,(557743/1000000)⟩, ⟨areaIndex (0,2,5),true,(88771/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[295, 279, 264, 46, 6, 280, 10],⟨areaIndex (0,7,9),true,(161009/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 269, 266],⟨areaIndex (4,5,9),true,(387953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[260, 270, 1, 20, 310, 258],⟨areaIndex (1,4,7),false,(308843/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 272, 34, 288, 310, 302, 5],⟨areaIndex (0,5,8),true,(7873/62500)⟩⟩,
   .regular ⟨.polynomial 38,[0, 299, 270],⟨areaIndex (0,5,7),true,(9749/31250)⟩⟩, .regular ⟨.polynomial 15,[286, 300, 66, 306, 285, 1, 56],⟨areaIndex (0,2,8),true,(110359/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(110359/500000)⟩, ⟨areaIndex (0,5,7),true,(9749/31250)⟩, ⟨areaIndex (0,5,8),true,(7873/62500)⟩,
   ⟨areaIndex (1,4,7),false,(308843/500000)⟩, ⟨areaIndex (4,5,9),true,(387953/1000000)⟩, ⟨areaIndex (0,7,9),true,(161009/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(110359/500000)⟩,
   ⟨areaIndex (0,3,5),false,(878277/1000000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(9749/31250)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(697563/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(299429/1000000)⟩, ⟨areaIndex (2,3,4),false,(686069/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(4587/15625)⟩, ⟨areaIndex (3,5,7),false,(32527/62500)⟩,
   ⟨areaIndex (3,5,8),false,(32527/62500)⟩, ⟨areaIndex (3,8,9),true,(72459/250000)⟩, ⟨areaIndex (4,5,9),true,(387953/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmpmStage0
