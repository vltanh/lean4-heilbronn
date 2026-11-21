module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((202391/1000000),(134151/200000)), ((58861/500000),(144489/500000)), ((236217/500000),(881577/1000000)), ((348561/500000),(907/1000)), ((58861/500000),(144489/500000)), ((348561/500000),(9923/10000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((18607/50000),(80619/100000)), ((7609/62500),(54473/100000)), ((532513/1000000),(441481/500000)), ((46163/125000),(786351/1000000)), ((645421/1000000),(1)), ((7609/62500),(354073/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(214513997291/250000000000)⟩, ⟨areaIndex (2,4,9),false,(48672117747/62500000000)⟩, ⟨areaIndex (2,3,5),false,(4760006899/5000000000)⟩,
   ⟨areaIndex (2,3,4),false,(106161223/125000000)⟩, ⟨areaIndex (1,5,9),false,(239712205703/250000000000)⟩, ⟨areaIndex (1,4,9),false,(441139/500000)⟩,
   ⟨areaIndex (1,4,5),false,(144489/500000)⟩, ⟨areaIndex (1,3,9),false,(43300880823/62500000000)⟩, ⟨areaIndex (1,3,4),false,(441139/500000)⟩,
   ⟨areaIndex (1,2,3),false,(138563297/200000000)⟩, ⟨areaIndex (0,2,3),false,(175804631673/200000000000)⟩, ⟨areaIndex (0,1,4),false,(144489/500000)⟩,
   ⟨areaIndex (0,1,3),false,(73902460761/100000000000)⟩, ⟨areaIndex (0,1,2),false,(20494382421/40000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(150566603/1250000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(348561/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(58861/500000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(348561/500000)⟩,
   ⟨areaIndex (1,3,4),true,(355511/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(5733/31250)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(26097539239/100000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(5862728811/25000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(127425170769/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(58861/500000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (214513997291/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (48672117747/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (4760006899/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (106161223/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (239712205703/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (441139/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (144489/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (43300880823/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (441139/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (138563297/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (175804631673/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (144489/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (73902460761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (20494382421/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (150566603/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (348561/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (58861/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (348561/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (355511/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (5733/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (26097539239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5862728811/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (127425170769/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (58861/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,1,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 2 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 4 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 2 4 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 1 3 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 7 1 3 4 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 7 1 3 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 8 0 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 1 3 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 2 3 4 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,3,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,4,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,3,4)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,3,4,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,3,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,4,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (4,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,2,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,2,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,4,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,2,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,3,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,4,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 1 5 0 2 4 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 7 1 4 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 7 1 4 8 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 4 8 1 2 3 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 4 9 2 3 7 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,2,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,2,8,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,3,7) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (3,5,7) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 5 1 3 7 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 3 7 2 4 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 4 7 1 2 3 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def terms78 : SignedPoly := [((1),[(1,3,9),(1,8,9)]), ((2697/5000),[(1,3,9)]), ((2697/5000),[(3,8,9)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 9) (b := 1) (c := 8) (d := 3) (sg := false) (ps := [7]) (i := 0) (by decide +kernel)
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms79 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation80 : Relation := .fan (2,3,4) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (2,3,5) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (4,7,9) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 2 4 0 3 7 8

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 3 8 0 1 4 5

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (1,4,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (3,5,7,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (0,2,3) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (0,2,3) 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .fan (2,5,8) 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause110 : Clause := [(relation110.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   clause78_holds S hs,
   clause79_holds S hs,
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 35],⟨areaIndex (4,7,8),false,(70607/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 22],⟨areaIndex (7,8,9),false,(22363/125000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 51, 41],⟨areaIndex (0,1,3),true,(12537/40000)⟩⟩, .regular ⟨.polynomial 3,[8, 36, 17],⟨areaIndex (1,4,8),false,(255139/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 24, 18],⟨areaIndex (2,4,8),false,(296377/500000)⟩⟩, .regular ⟨.polynomial 4,[6, 30, 19],⟨areaIndex (2,8,9),false,(203377/500000)⟩⟩,
   .regular ⟨.polynomial 5,[63, 54, 61, 58, 17],⟨areaIndex (0,2,5),true,(527/5000)⟩⟩, .regular ⟨.polynomial 6,[60, 33, 59, 37, 10],⟨areaIndex (0,2,7),true,(50837/500000)⟩⟩,
   .regular ⟨.polynomial 7,[40, 29, 37, 34, 3],⟨areaIndex (2,3,7),true,(30869/250000)⟩⟩, .regular ⟨.polynomial 8,[38, 33, 37, 34, 12],⟨areaIndex (2,8,9),true,(53273/500000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 0, 34, 31, 5],⟨areaIndex (2,7,9),true,(125601/1000000)⟩⟩, .regular ⟨.polynomial 10,[61, 50, 60, 53, 23],⟨areaIndex (3,4,8),true,(122317/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(122317/1000000)⟩, ⟨areaIndex (2,7,9),true,(125601/1000000)⟩, ⟨areaIndex (2,8,9),true,(53273/500000)⟩,
   ⟨areaIndex (2,3,7),true,(30869/250000)⟩, ⟨areaIndex (0,2,7),true,(50837/500000)⟩, ⟨areaIndex (0,2,5),true,(527/5000)⟩,
   ⟨areaIndex (2,8,9),false,(203377/500000)⟩, ⟨areaIndex (2,4,8),false,(296377/500000)⟩, ⟨areaIndex (1,4,8),false,(255139/500000)⟩,
   ⟨areaIndex (0,1,3),true,(12537/40000)⟩, ⟨areaIndex (7,8,9),false,(22363/125000)⟩, ⟨areaIndex (4,7,8),false,(70607/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[68, 31, 60, 54, 18],⟨areaIndex (0,3,4),true,(266709/1000000)⟩⟩, .regular ⟨.polynomial 12,[58, 27, 49, 38, 14],⟨areaIndex (1,4,8),true,(16909/62500)⟩⟩,
   .regular ⟨.polynomial 13,[69, 33, 62, 55, 20],⟨areaIndex (0,3,5),true,(6357/25000)⟩⟩, .regular ⟨.polynomial 14,[50, 4, 49, 36, 13],⟨areaIndex (1,2,7),true,(22727/200000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 30, 49, 41, 12],⟨areaIndex (2,8,9),true,(40679/200000)⟩⟩, .regular ⟨.polynomial 16,[38, 33, 0, 34, 15],⟨areaIndex (2,3,8),true,(6163/40000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 57, 39, 15, 69, 58, 27],⟨areaIndex (0,7,8),true,(23293/250000)⟩⟩, .regular ⟨.polynomial 18,[45, 58, 40, 61, 44, 59, 28],⟨areaIndex (4,7,8),true,(145379/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 59, 41, 62, 45, 60, 19],⟨areaIndex (1,2,3),true,(2853/8000)⟩⟩, .regular ⟨.polynomial 19,[44, 60, 42, 62, 43, 61, 30],⟨areaIndex (5,7,8),true,(143513/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 56, 36, 6, 46, 57, 16],⟨areaIndex (1,4,7),true,(248447/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 48, 62, 75, 72, 68, 26],⟨areaIndex (0,1,8),true,(148731/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(148731/1000000)⟩, ⟨areaIndex (1,4,7),true,(248447/1000000)⟩, ⟨areaIndex (5,7,8),true,(143513/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2853/8000)⟩, ⟨areaIndex (4,7,8),true,(145379/1000000)⟩, ⟨areaIndex (0,7,8),true,(23293/250000)⟩,
   ⟨areaIndex (2,3,8),true,(6163/40000)⟩, ⟨areaIndex (2,8,9),true,(40679/200000)⟩, ⟨areaIndex (1,2,7),true,(22727/200000)⟩,
   ⟨areaIndex (0,3,5),true,(6357/25000)⟩, ⟨areaIndex (1,4,8),true,(16909/62500)⟩, ⟨areaIndex (0,3,4),true,(266709/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[43, 8, 61, 15, 65, 50, 32],⟨areaIndex (2,5,7),true,(6371/62500)⟩⟩, .regular ⟨.polynomial 23,[67, 46, 13, 9, 64, 51, 21],⟨areaIndex (2,3,7),true,(86887/500000)⟩⟩,
   .regular ⟨.polynomial 24,[79, 41, 11, 51, 19, 14, 28],⟨areaIndex (0,4,8),true,(155859/1000000)⟩⟩, .regular ⟨.polynomial 25,[67, 41, 61, 15, 65, 7, 23],⟨areaIndex (3,7,9),true,(118729/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[46, 49, 52, 45, 56, 8, 31],⟨areaIndex (7,8,9),true,(51049/500000)⟩⟩, .regular ⟨.polynomial 27,[5, 78, 68],⟨areaIndex (0,1,3),true,(334731/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[79, 11, 47],⟨areaIndex (0,3,7),true,(69793/250000)⟩⟩, .regular ⟨.polynomial 29,[4, 77, 45],⟨areaIndex (0,4,9),true,(341859/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 74, 35],⟨areaIndex (1,2,4),true,(218357/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 73, 7],⟨areaIndex (1,2,3),true,(380409/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 69, 55],⟨areaIndex (1,2,8),true,(59927/200000)⟩⟩, .regular ⟨.polynomial 33,[77, 73, 40],⟨areaIndex (3,4,9),true,(3367/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(3367/31250)⟩, ⟨areaIndex (1,2,8),true,(59927/200000)⟩, ⟨areaIndex (1,2,3),true,(380409/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(218357/1000000)⟩, ⟨areaIndex (0,4,9),true,(341859/1000000)⟩, ⟨areaIndex (0,3,7),true,(69793/250000)⟩,
   ⟨areaIndex (0,1,3),true,(334731/1000000)⟩, ⟨areaIndex (7,8,9),true,(51049/500000)⟩, ⟨areaIndex (3,7,9),true,(118729/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(155859/1000000)⟩, ⟨areaIndex (2,3,7),true,(86887/500000)⟩, ⟨areaIndex (2,5,7),true,(6371/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[76, 70, 8],⟨areaIndex (1,3,9),true,(304729/1000000)⟩⟩, .regular ⟨.polynomial 35,[72, 71, 8],⟨areaIndex (1,8,9),true,(144049/500000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 12, 64],⟨areaIndex (3,4,7),false,(145629/250000)⟩⟩, .regular ⟨.polynomial 37,[65, 60, 19],⟨areaIndex (2,4,8),true,(331379/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 41, 54],⟨areaIndex (2,8,9),false,(567/1600)⟩⟩, .regular ⟨.polynomial 39,[16, 62, 19],⟨areaIndex (2,5,8),true,(338449/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[30, 59, 22],⟨areaIndex (3,4,7),true,(45087/125000)⟩⟩, .regular ⟨.polynomial 40,[4, 60, 23],⟨areaIndex (3,4,8),false,(344137/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 58, 15],⟨areaIndex (4,7,9),true,(340477/1000000)⟩⟩, .regular ⟨.polynomial 42,[11],⟨areaIndex (1,2,5),true,(380409/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 44,[79],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(380409/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(340477/1000000)⟩, ⟨areaIndex (3,4,8),false,(344137/1000000)⟩, ⟨areaIndex (3,4,7),true,(45087/125000)⟩,
   ⟨areaIndex (2,5,8),true,(338449/1000000)⟩, ⟨areaIndex (2,8,9),false,(567/1600)⟩, ⟨areaIndex (2,4,8),true,(331379/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(145629/250000)⟩, ⟨areaIndex (1,8,9),true,(144049/500000)⟩, ⟨areaIndex (1,3,9),true,(304729/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[60, 87, 97, 24, 61, 57],⟨areaIndex (1,2,8),false,(582923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[61, 88, 98, 25, 36, 91],⟨areaIndex (3,4,8),true,(123039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[62, 89, 99, 26, 98, 87, 69],⟨areaIndex (4,5,8),true,(96111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[2, 72, 86, 35, 14, 79, 67],⟨areaIndex (3,7,9),true,(126779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[59, 0, 86, 92, 108, 39, 20],⟨areaIndex (0,4,7),true,(2622/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[58, 8, 87, 30, 58],⟨areaIndex (1,4,7),false,(448801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, true⟩,[59, 9, 88, 31, 17, 18],⟨areaIndex (3,7,9),true,(64477/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[60, 69, 17, 41, 60],⟨areaIndex (1,4,8),false,(25059/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[61, 70, 18, 42, 23, 57],⟨areaIndex (2,4,8),false,(419357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[62, 71, 19, 43, 11, 9, 57],⟨areaIndex (2,5,8),false,(547243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, false⟩,[63, 72, 20, 44, 101, 82],⟨areaIndex (2,8,9),true,(11821/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[62, 16, 85, 33, 112, 111],⟨areaIndex (0,2,7),true,(61989/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(61989/500000)⟩, ⟨areaIndex (2,8,9),true,(11821/50000)⟩, ⟨areaIndex (2,5,8),false,(547243/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(419357/1000000)⟩, ⟨areaIndex (1,4,8),false,(25059/50000)⟩, ⟨areaIndex (3,7,9),true,(64477/500000)⟩,
   ⟨areaIndex (1,4,7),false,(448801/1000000)⟩, ⟨areaIndex (0,4,7),true,(2622/15625)⟩, ⟨areaIndex (3,7,9),true,(126779/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(96111/1000000)⟩, ⟨areaIndex (3,4,8),true,(123039/1000000)⟩, ⟨areaIndex (1,2,8),false,(582923/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[63, 10, 20, 42, 117, 30, 116],⟨areaIndex (0,1,8),true,(47951/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, false⟩,[64, 11, 21, 43, 71, 48],⟨areaIndex (0,3,8),false,(328189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[65, 12, 22, 44, 16, 103, 99],⟨areaIndex (1,5,8),true,(7637/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[66, 13, 23, 45, 16, 82],⟨areaIndex (3,5,8),false,(46461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[7, 44, 85, 90, 74, 51, 2],⟨areaIndex (0,3,7),false,(502779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 45, 86, 91, 97, 47],⟨areaIndex (2,3,7),true,(7523/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[9, 46, 87, 92, 90, 7],⟨areaIndex (2,7,9),true,(206337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[10, 47, 88, 93, 70, 23],⟨areaIndex (3,4,7),false,(274459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[11, 48, 89, 94, 21, 87, 4],⟨areaIndex (3,5,7),false,(566517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,8, false⟩,[12, 49, 90, 95, 12],⟨areaIndex (4,7,8),false,(233357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[13, 50, 91, 96, 29, 84],⟨areaIndex (7,8,9),false,(176573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[72, 26, 4, 97, 72],⟨areaIndex (4,7,9),false,(479417/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(479417/1000000)⟩, ⟨areaIndex (7,8,9),false,(176573/1000000)⟩, ⟨areaIndex (4,7,8),false,(233357/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(566517/1000000)⟩, ⟨areaIndex (3,4,7),false,(274459/500000)⟩, ⟨areaIndex (2,7,9),true,(206337/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(7523/40000)⟩, ⟨areaIndex (0,3,7),false,(502779/1000000)⟩, ⟨areaIndex (3,5,8),false,(46461/125000)⟩,
   ⟨areaIndex (1,5,8),true,(7637/20000)⟩, ⟨areaIndex (0,3,8),false,(328189/1000000)⟩, ⟨areaIndex (0,1,8),true,(47951/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[73, 86, 13, 32, 124, 40],⟨areaIndex (0,4,8),true,(86737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[74, 87, 14, 33, 116, 78],⟨areaIndex (1,8,9),false,(195189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[75, 88, 15, 34, 106, 38],⟨areaIndex (3,4,8),true,(64363/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[17, 53, 96, 50, 29, 40],⟨areaIndex (1,2,7),true,(120461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[8, 56, 93, 1, 63, 11],⟨areaIndex (0,3,8),false,(957/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[9, 57, 94, 2, 46, 24],⟨areaIndex (0,7,8),true,(3199/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[10, 58, 95, 3, 97, 9],⟨areaIndex (3,5,8),false,(304739/1000000)⟩⟩, .regular ⟨.polynomial 0,[114, 59],⟨areaIndex (1,4,9),true,(745229/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[101, 51],⟨areaIndex (2,4,9),true,(175487/250000)⟩⟩, .regular ⟨.polynomial 2,[20, 130, 120],⟨areaIndex (0,1,3),true,(94451/250000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 4, 103],⟨areaIndex (0,2,8),true,(159673/500000)⟩⟩, .regular ⟨.polynomial 46,[23, 130, 16],⟨areaIndex (0,2,9),true,(84663/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(84663/200000)⟩, ⟨areaIndex (0,2,8),true,(159673/500000)⟩, ⟨areaIndex (0,1,3),true,(94451/250000)⟩,
   ⟨areaIndex (2,4,9),true,(175487/250000)⟩, ⟨areaIndex (1,4,9),true,(745229/1000000)⟩, ⟨areaIndex (3,5,8),false,(304739/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(3199/31250)⟩, ⟨areaIndex (0,3,8),false,(957/4000)⟩, ⟨areaIndex (1,2,7),true,(120461/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64363/500000)⟩, ⟨areaIndex (1,8,9),false,(195189/500000)⟩, ⟨areaIndex (0,4,8),true,(86737/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 47,[11, 130, 98],⟨areaIndex (0,4,9),true,(179737/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 125, 19],⟨areaIndex (1,2,3),true,(6274/15625)⟩⟩,
   .regular ⟨.polynomial 49,[10, 121, 107],⟨areaIndex (1,2,8),true,(306461/1000000)⟩⟩, .regular ⟨.polynomial 50,[127, 121, 32],⟨areaIndex (1,3,9),true,(157477/500000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 105, 68],⟨areaIndex (3,4,7),true,(73421/200000)⟩⟩, .regular ⟨.polynomial 6,[142, 115, 141, 23, 92],⟨areaIndex (0,2,7),true,(127927/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 117, 44, 122, 43],⟨areaIndex (1,2,4),true,(344399/1000000)⟩⟩, .regular ⟨.polynomial 53,[122, 117, 25, 118, 94],⟨areaIndex (2,5,7),true,(103011/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[118, 33, 11, 113, 35],⟨areaIndex (2,7,9),true,(2081/10000)⟩⟩, .regular ⟨.polynomial 54,[145, 112, 141, 125, 45],⟨areaIndex (0,3,4),true,(282193/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 43, 131, 54, 38],⟨areaIndex (2,4,5),true,(71941/500000)⟩⟩, .regular ⟨.polynomial 56,[150, 0, 143, 49, 101],⟨areaIndex (0,2,5),true,(168729/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(168729/1000000)⟩, ⟨areaIndex (2,4,5),true,(71941/500000)⟩, ⟨areaIndex (0,3,4),true,(282193/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2081/10000)⟩, ⟨areaIndex (2,5,7),true,(103011/1000000)⟩, ⟨areaIndex (1,2,4),true,(344399/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(127927/1000000)⟩, ⟨areaIndex (3,4,7),true,(73421/200000)⟩, ⟨areaIndex (1,3,9),true,(157477/500000)⟩,
   ⟨areaIndex (1,2,8),true,(306461/1000000)⟩, ⟨areaIndex (1,2,3),true,(6274/15625)⟩, ⟨areaIndex (0,4,9),true,(179737/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[0, 115, 144, 127, 48],⟨areaIndex (0,3,5),true,(5263/20000)⟩⟩, .regular ⟨.polynomial 14,[132, 4, 131, 118, 26],⟨areaIndex (1,2,7),true,(158587/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[138, 53, 132, 9, 44],⟨areaIndex (3,7,9),true,(2291/15625)⟩⟩, .regular ⟨.polynomial 15,[12, 113, 61, 59, 43],⟨areaIndex (2,8,9),true,(247357/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[60, 117, 121, 25, 30],⟨areaIndex (2,3,8),true,(91683/500000)⟩⟩, .regular ⟨.polynomial 60,[0, 115, 61, 117, 60],⟨areaIndex (3,4,8),true,(67543/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 141, 123, 20, 19, 142, 111],⟨areaIndex (0,7,8),true,(110753/1000000)⟩⟩, .regular ⟨.polynomial 18,[129, 142, 124, 145, 63, 143, 112],⟨areaIndex (4,7,8),true,(15241/100000)⟩⟩,
   .regular ⟨.polynomial 18,[130, 143, 125, 146, 64, 144, 34],⟨areaIndex (1,2,3),true,(113123/250000)⟩⟩, .regular ⟨.polynomial 19,[13, 144, 126, 146, 63, 145, 114],⟨areaIndex (5,7,8),true,(152837/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 161, 21, 60, 22, 143, 110],⟨areaIndex (0,2,4),true,(262671/1000000)⟩⟩, .regular ⟨.polynomial 20,[67, 141, 121, 9, 26, 142, 66],⟨areaIndex (1,4,7),true,(156399/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(156399/500000)⟩, ⟨areaIndex (0,2,4),true,(262671/1000000)⟩, ⟨areaIndex (5,7,8),true,(152837/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(113123/250000)⟩, ⟨areaIndex (4,7,8),true,(15241/100000)⟩, ⟨areaIndex (0,7,8),true,(110753/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(67543/500000)⟩, ⟨areaIndex (2,3,8),true,(91683/500000)⟩, ⟨areaIndex (2,8,9),true,(247357/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2291/15625)⟩, ⟨areaIndex (1,2,7),true,(158587/1000000)⟩, ⟨areaIndex (0,3,5),true,(5263/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[26, 68, 147, 1, 157, 17, 111],⟨areaIndex (0,1,8),true,(213889/1000000)⟩⟩, .regular ⟨.polynomial 23,[151, 130, 7, 11, 148, 135, 53],⟨areaIndex (2,3,7),true,(9597/50000)⟩⟩,
   .regular ⟨.polynomial 62,[147, 131, 59, 12, 47, 136, 54],⟨areaIndex (2,5,7),true,(123113/1000000)⟩⟩, .regular ⟨.polynomial 63,[125, 13, 73, 137, 31, 132, 55],⟨areaIndex (2,7,9),true,(110587/500000)⟩⟩,
   .regular ⟨.polynomial 24,[165, 61, 15, 72, 16, 10, 65],⟨areaIndex (0,4,8),true,(97407/500000)⟩⟩, .regular ⟨.polynomial 64,[8, 62, 154, 73, 67, 11, 66],⟨areaIndex (1,4,8),true,(44913/125000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 128, 131, 33, 135, 78, 42],⟨areaIndex (2,3,8),true,(97151/500000)⟩⟩, .regular ⟨.polynomial 26,[79, 136, 34, 132, 143, 11, 118],⟨areaIndex (7,8,9),true,(105353/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 165, 155],⟨areaIndex (0,1,3),true,(399889/1000000)⟩⟩, .regular ⟨.polynomial 66,[27, 14, 138],⟨areaIndex (0,2,8),true,(2073/6250)⟩⟩,
   .regular ⟨.polynomial 28,[167, 15, 135],⟨areaIndex (0,3,7),true,(296753/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 165, 133],⟨areaIndex (0,4,9),true,(190407/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(190407/500000)⟩, ⟨areaIndex (0,3,7),true,(296753/1000000)⟩, ⟨areaIndex (0,2,8),true,(2073/6250)⟩,
   ⟨areaIndex (0,1,3),true,(399889/1000000)⟩, ⟨areaIndex (7,8,9),true,(105353/1000000)⟩, ⟨areaIndex (2,3,8),true,(97151/500000)⟩,
   ⟨areaIndex (1,4,8),true,(44913/125000)⟩, ⟨areaIndex (0,4,8),true,(97407/500000)⟩, ⟨areaIndex (2,7,9),true,(110587/500000)⟩,
   ⟨areaIndex (2,5,7),true,(123113/1000000)⟩, ⟨areaIndex (2,3,7),true,(9597/50000)⟩, ⟨areaIndex (0,1,8),true,(213889/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[22, 155, 141],⟨areaIndex (1,2,8),true,(344587/1000000)⟩⟩, .regular ⟨.polynomial 67,[0, 47, 21],⟨areaIndex (1,2,9),true,(100783/500000)⟩⟩,
   .regular ⟨.polynomial 33,[164, 34, 127],⟨areaIndex (3,4,9),true,(71849/500000)⟩⟩, .regular ⟨.polynomial 34,[163, 157, 24],⟨areaIndex (1,3,9),true,(20789/62500)⟩⟩,
   .regular ⟨.polynomial 35,[159, 158, 8],⟨areaIndex (1,8,9),true,(291353/1000000)⟩⟩, .regular ⟨.polynomial 37,[151, 146, 21],⟨areaIndex (2,4,8),true,(33841/100000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 127, 140],⟨areaIndex (2,8,9),false,(21709/62500)⟩⟩, .regular ⟨.polynomial 38,[1, 128, 27],⟨areaIndex (4,8,9),false,(192987/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 149, 22],⟨areaIndex (2,5,8),true,(7379/20000)⟩⟩, .regular ⟨.polynomial 40,[61, 146, 25],⟨areaIndex (3,4,8),false,(75877/250000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 144, 14],⟨areaIndex (4,7,9),true,(350763/1000000)⟩⟩, .regular ⟨.polynomial 42,[26],⟨areaIndex (1,2,5),true,(113123/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(113123/250000)⟩, ⟨areaIndex (4,7,9),true,(350763/1000000)⟩, ⟨areaIndex (3,4,8),false,(75877/250000)⟩,
   ⟨areaIndex (2,5,8),true,(7379/20000)⟩, ⟨areaIndex (4,8,9),false,(192987/1000000)⟩, ⟨areaIndex (2,8,9),false,(21709/62500)⟩,
   ⟨areaIndex (2,4,8),true,(33841/100000)⟩, ⟨areaIndex (1,8,9),true,(291353/1000000)⟩, ⟨areaIndex (1,3,9),true,(20789/62500)⟩,
   ⟨areaIndex (3,4,9),true,(71849/500000)⟩, ⟨areaIndex (1,2,9),true,(100783/500000)⟩, ⟨areaIndex (1,2,8),true,(344587/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[142, 22, 13, 42, 180, 37, 151],⟨areaIndex (4,5,7),true,(110177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[143, 18, 182, 15, 39, 165],⟨areaIndex (3,4,8),true,(135801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[144, 19, 183, 16, 37, 165],⟨areaIndex (3,5,8),true,(65961/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[145, 20, 184, 17, 183, 40, 154],⟨areaIndex (4,5,8),true,(98383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[141, 5, 170, 28, 141],⟨areaIndex (1,4,7),false,(87703/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, true⟩,[142, 6, 171, 29, 13, 14],⟨areaIndex (3,7,9),true,(73693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[143, 152, 13, 24, 143],⟨areaIndex (1,4,8),false,(19917/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[144, 153, 14, 25, 48, 140],⟨areaIndex (2,4,8),false,(201599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, false⟩,[145, 154, 15, 26, 18, 59],⟨areaIndex (2,8,9),true,(253049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[67, 25, 175, 176, 197, 28, 21],⟨areaIndex (0,4,7),true,(49691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[145, 8, 16, 27, 199, 25, 198],⟨areaIndex (0,1,8),true,(220939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, false⟩,[146, 9, 17, 28, 196, 36],⟨areaIndex (0,2,8),true,(336627/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(336627/1000000)⟩, ⟨areaIndex (0,1,8),true,(220939/1000000)⟩, ⟨areaIndex (0,4,7),true,(49691/250000)⟩,
   ⟨areaIndex (2,8,9),true,(253049/1000000)⟩, ⟨areaIndex (2,4,8),false,(201599/500000)⟩, ⟨areaIndex (1,4,8),false,(19917/40000)⟩,
   ⟨areaIndex (3,7,9),true,(73693/500000)⟩, ⟨areaIndex (1,4,7),false,(87703/200000)⟩, ⟨areaIndex (4,5,8),true,(98383/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(65961/500000)⟩, ⟨areaIndex (3,4,8),true,(135801/1000000)⟩, ⟨areaIndex (4,5,7),true,(110177/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[147, 10, 18, 29, 12, 185, 181],⟨areaIndex (1,5,8),true,(10053/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[5, 41, 166, 171, 38, 1],⟨areaIndex (0,2,7),true,(138231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[6, 42, 167, 172, 156, 52, 69],⟨areaIndex (0,3,7),false,(92723/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[7, 43, 168, 173, 56, 26],⟨areaIndex (1,2,7),true,(79459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 44, 169, 174, 180, 33],⟨areaIndex (2,3,7),true,(51223/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[9, 45, 170, 175, 152, 19],⟨areaIndex (3,4,7),false,(527509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[10, 46, 171, 176, 103, 169, 71],⟨areaIndex (3,5,7),false,(53743/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,8, false⟩,[11, 47, 172, 177, 11],⟨areaIndex (4,7,8),false,(108599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,9, false⟩,[12, 48, 173, 178, 153, 24],⟨areaIndex (4,7,9),false,(23201/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[13, 49, 174, 179, 26, 167],⟨areaIndex (7,8,9),false,(8283/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[155, 168, 13, 28, 47, 34],⟨areaIndex (0,4,8),true,(49213/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[156, 169, 14, 29, 33, 160],⟨areaIndex (1,8,9),false,(369447/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(369447/1000000)⟩, ⟨areaIndex (0,4,8),true,(49213/250000)⟩, ⟨areaIndex (7,8,9),false,(8283/50000)⟩,
   ⟨areaIndex (4,7,9),false,(23201/50000)⟩, ⟨areaIndex (4,7,8),false,(108599/500000)⟩, ⟨areaIndex (3,5,7),false,(53743/100000)⟩,
   ⟨areaIndex (3,4,7),false,(527509/1000000)⟩, ⟨areaIndex (2,3,7),true,(51223/250000)⟩, ⟨areaIndex (1,2,7),true,(79459/500000)⟩,
   ⟨areaIndex (0,3,7),false,(92723/200000)⟩, ⟨areaIndex (0,2,7),true,(138231/1000000)⟩, ⟨areaIndex (1,5,8),true,(10053/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[157, 170, 15, 30, 188, 33],⟨areaIndex (3,4,8),true,(72661/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[7, 53, 174, 0, 63, 10],⟨areaIndex (0,3,8),false,(9909/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[8, 54, 175, 1, 39, 16],⟨areaIndex (0,7,8),true,(120781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[9, 55, 176, 2, 178, 8],⟨areaIndex (3,5,8),false,(271009/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[181, 44],⟨areaIndex (2,4,9),true,(705203/1000000)⟩⟩, .regular ⟨.polynomial 2,[18, 210, 200],⟨areaIndex (0,1,3),true,(406939/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 3, 183],⟨areaIndex (0,2,8),true,(88003/250000)⟩⟩, .regular ⟨.polynomial 46,[17, 210, 51],⟨areaIndex (0,2,9),true,(90481/200000)⟩⟩,
   .regular ⟨.polynomial 68,[213, 5, 181],⟨areaIndex (0,3,7),true,(306781/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 211, 179],⟨areaIndex (0,4,9),true,(95713/250000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 206, 17],⟨areaIndex (1,2,3),true,(45681/100000)⟩⟩, .regular ⟨.polynomial 50,[207, 201, 29],⟨areaIndex (1,3,9),true,(166693/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(166693/500000)⟩, ⟨areaIndex (1,2,3),true,(45681/100000)⟩, ⟨areaIndex (0,4,9),true,(95713/250000)⟩,
   ⟨areaIndex (0,3,7),true,(306781/1000000)⟩, ⟨areaIndex (0,2,9),true,(90481/200000)⟩, ⟨areaIndex (0,2,8),true,(88003/250000)⟩,
   ⟨areaIndex (0,1,3),true,(406939/1000000)⟩, ⟨areaIndex (2,4,9),true,(705203/1000000)⟩, ⟨areaIndex (3,5,8),false,(271009/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(120781/1000000)⟩, ⟨areaIndex (0,3,8),false,(9909/50000)⟩, ⟨areaIndex (3,4,8),true,(72661/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[11, 185, 64],⟨areaIndex (3,4,7),true,(97683/250000)⟩⟩, .regular ⟨.polynomial 69,[34, 186, 63],⟨areaIndex (3,5,7),true,(377759/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[63, 191, 7, 196, 30],⟨areaIndex (0,2,7),true,(7089/50000)⟩⟩, .regular ⟨.polynomial 52,[4, 76, 39, 203, 124],⟨areaIndex (1,2,4),true,(209347/500000)⟩⟩,
   .regular ⟨.polynomial 71,[228, 11, 6, 0, 177],⟨areaIndex (0,2,4),true,(275781/1000000)⟩⟩, .regular ⟨.polynomial 54,[0, 192, 221, 205, 125],⟨areaIndex (0,3,4),true,(294737/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 38, 211, 48, 35],⟨areaIndex (2,4,5),true,(10171/62500)⟩⟩, .regular ⟨.polynomial 56,[230, 0, 223, 43, 181],⟨areaIndex (0,2,5),true,(39599/200000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 195, 224, 207, 128],⟨areaIndex (0,3,5),true,(54409/200000)⟩⟩, .regular ⟨.polynomial 72,[12, 73, 35, 194, 27],⟨areaIndex (0,7,8),true,(61839/500000)⟩⟩,
   .regular ⟨.polynomial 14,[213, 66, 212, 199, 24],⟨areaIndex (1,2,7),true,(88187/500000)⟩⟩, .regular ⟨.polynomial 58,[219, 48, 213, 10, 42],⟨areaIndex (3,7,9),true,(31451/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31451/200000)⟩, ⟨areaIndex (1,2,7),true,(88187/500000)⟩, ⟨areaIndex (0,7,8),true,(61839/500000)⟩,
   ⟨areaIndex (0,3,5),true,(54409/200000)⟩, ⟨areaIndex (0,2,5),true,(39599/200000)⟩, ⟨areaIndex (2,4,5),true,(10171/62500)⟩,
   ⟨areaIndex (0,3,4),true,(294737/1000000)⟩, ⟨areaIndex (0,2,4),true,(275781/1000000)⟩, ⟨areaIndex (1,2,4),true,(209347/500000)⟩,
   ⟨areaIndex (0,2,7),true,(7089/50000)⟩, ⟨areaIndex (3,5,7),true,(377759/1000000)⟩, ⟨areaIndex (3,4,7),true,(97683/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 73,[201, 0, 68, 197, 26],⟨areaIndex (2,3,7),true,(106223/500000)⟩⟩, .regular ⟨.polynomial 59,[55, 198, 202, 24, 29],⟨areaIndex (2,3,8),true,(51781/250000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 196, 56, 198, 55],⟨areaIndex (3,4,8),true,(9129/62500)⟩⟩, .regular ⟨.polynomial 18,[209, 222, 204, 225, 57, 223, 192],⟨areaIndex (4,7,8),true,(153353/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[210, 223, 205, 226, 58, 224, 32],⟨areaIndex (1,2,3),true,(489167/1000000)⟩⟩, .regular ⟨.polynomial 19,[74, 224, 206, 226, 56, 225, 194],⟨areaIndex (5,7,8),true,(159629/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 241, 20, 54, 22, 223, 190],⟨areaIndex (0,2,4),true,(152307/500000)⟩⟩, .regular ⟨.polynomial 21,[25, 61, 226, 0, 236, 15, 190],⟨areaIndex (0,1,8),true,(120677/500000)⟩⟩,
   .regular ⟨.polynomial 74,[228, 59, 205, 56, 227, 77, 141],⟨areaIndex (1,7,8),true,(1937/20000)⟩⟩, .regular ⟨.polynomial 62,[226, 210, 53, 10, 44, 215, 50],⟨areaIndex (2,5,7),true,(65971/500000)⟩⟩,
   .regular ⟨.polynomial 75,[64, 10, 204, 9, 29, 207, 40],⟨areaIndex (2,8,9),true,(32833/125000)⟩⟩, .regular ⟨.polynomial 75,[65, 11, 205, 10, 30, 208, 64],⟨areaIndex (3,4,7),true,(398907/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(398907/1000000)⟩, ⟨areaIndex (2,8,9),true,(32833/125000)⟩, ⟨areaIndex (2,5,7),true,(65971/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1937/20000)⟩, ⟨areaIndex (0,1,8),true,(120677/500000)⟩, ⟨areaIndex (0,2,4),true,(152307/500000)⟩,
   ⟨areaIndex (5,7,8),true,(159629/1000000)⟩, ⟨areaIndex (1,2,3),true,(489167/1000000)⟩, ⟨areaIndex (4,7,8),true,(153353/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(9129/62500)⟩, ⟨areaIndex (2,3,8),true,(51781/250000)⟩, ⟨areaIndex (2,3,7),true,(106223/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 76,[7, 59, 233, 218, 60, 0, 145],⟨areaIndex (1,4,7),true,(329911/1000000)⟩⟩, .regular ⟨.polynomial 24,[246, 57, 16, 67, 17, 10, 146],⟨areaIndex (0,4,8),true,(104333/500000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 58, 235, 68, 62, 11, 147],⟨areaIndex (1,4,8),true,(24127/62500)⟩⟩, .regular ⟨.polynomial 65,[14, 209, 212, 34, 216, 72, 42],⟨areaIndex (2,3,8),true,(212717/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[73, 217, 35, 213, 224, 12, 199],⟨areaIndex (7,8,9),true,(439/4000)⟩⟩, .regular ⟨.polynomial 66,[26, 19, 218],⟨areaIndex (0,2,8),true,(179229/500000)⟩⟩,
   .regular ⟨.polynomial 28,[247, 20, 215],⟨areaIndex (0,3,7),true,(154839/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 245, 213],⟨areaIndex (0,4,9),true,(197333/500000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 11, 221],⟨areaIndex (1,2,8),true,(22889/62500)⟩⟩, .regular ⟨.polynomial 67,[0, 45, 10],⟨areaIndex (1,2,9),true,(259441/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[244, 34, 207],⟨areaIndex (3,4,9),true,(16213/100000)⟩⟩, .regular ⟨.polynomial 34,[243, 237, 23],⟨areaIndex (1,3,9),true,(68651/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(68651/200000)⟩, ⟨areaIndex (3,4,9),true,(16213/100000)⟩, ⟨areaIndex (1,2,9),true,(259441/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(22889/62500)⟩, ⟨areaIndex (0,4,9),true,(197333/500000)⟩, ⟨areaIndex (0,3,7),true,(154839/500000)⟩,
   ⟨areaIndex (0,2,8),true,(179229/500000)⟩, ⟨areaIndex (7,8,9),true,(439/4000)⟩, ⟨areaIndex (2,3,8),true,(212717/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(24127/62500)⟩, ⟨areaIndex (0,4,8),true,(104333/500000)⟩, ⟨areaIndex (1,4,7),true,(329911/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[15, 238, 7],⟨areaIndex (1,8,9),true,(749/2500)⟩⟩, .regular ⟨.polynomial 36,[24, 231, 13],⟨areaIndex (2,3,4),true,(704353/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[25, 16, 36],⟨areaIndex (2,3,5),true,(722147/1000000)⟩⟩, .regular ⟨.polynomial 37,[233, 228, 23],⟨areaIndex (2,4,8),true,(339353/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 209, 222],⟨areaIndex (2,8,9),false,(346401/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 210, 18],⟨areaIndex (4,8,9),false,(176737/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 231, 24],⟨areaIndex (2,5,8),true,(384571/1000000)⟩⟩, .regular ⟨.polynomial 40,[61, 228, 27],⟨areaIndex (3,4,8),false,(70289/250000)⟩⟩,
   .regular ⟨.polynomial 41,[28, 226, 15],⟨areaIndex (4,7,9),true,(356103/1000000)⟩⟩, .support 78 ⟨areaIndex (1,3,9), areaIndex (1,8,9), areaIndex (3,8,9), (2697/5000)⟩ [9, 57] ⟨areaIndex (3,8,9),true,(13519/125000)⟩,
   .support 79 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [26, 75] ⟨areaIndex (0,1,4),true,(123879/1000000)⟩, .regular ⟨.polynomial 42,[30],⟨areaIndex (1,2,5),true,(489167/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(489167/1000000)⟩, ⟨areaIndex (0,1,4),true,(123879/1000000)⟩, ⟨areaIndex (3,8,9),true,(13519/125000)⟩,
   ⟨areaIndex (4,7,9),true,(356103/1000000)⟩, ⟨areaIndex (3,4,8),false,(70289/250000)⟩, ⟨areaIndex (2,5,8),true,(384571/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(176737/1000000)⟩, ⟨areaIndex (2,8,9),false,(346401/1000000)⟩, ⟨areaIndex (2,4,8),true,(339353/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(722147/1000000)⟩, ⟨areaIndex (2,3,4),true,(704353/1000000)⟩, ⟨areaIndex (1,8,9),true,(749/2500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[10],⟨areaIndex (2,4,5),false,(295647/1000000)⟩⟩, .regular ⟨.polynomial 44,[42],⟨areaIndex (2,3,4),false,(52329/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[228, 37, 19, 47, 266, 43, 237],⟨areaIndex (4,5,7),true,(117567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[229, 23, 268, 21, 42, 12],⟨areaIndex (3,5,8),true,(28447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[230, 24, 269, 22, 268, 45, 239],⟨areaIndex (4,5,8),true,(50189/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[226, 8, 255, 28, 226],⟨areaIndex (1,4,7),false,(17327/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[227, 236, 17, 27, 227],⟨areaIndex (1,4,8),false,(244839/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[228, 237, 18, 28, 51, 224],⟨areaIndex (2,4,8),false,(388087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, false⟩,[229, 238, 19, 29, 22, 63],⟨areaIndex (2,8,9),true,(266817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[69, 28, 259, 36, 10, 31, 25],⟨areaIndex (0,4,7),true,(13513/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 34, 252, 45, 10, 267, 263],⟨areaIndex (1,5,7),true,(359051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, false⟩,[9, 44, 19, 31, 280, 40],⟨areaIndex (0,2,8),true,(358677/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(358677/1000000)⟩, ⟨areaIndex (1,5,7),true,(359051/1000000)⟩, ⟨areaIndex (0,4,7),true,(13513/62500)⟩,
   ⟨areaIndex (2,8,9),true,(266817/1000000)⟩, ⟨areaIndex (2,4,8),false,(388087/1000000)⟩, ⟨areaIndex (1,4,8),false,(244839/500000)⟩,
   ⟨areaIndex (1,4,7),false,(17327/40000)⟩, ⟨areaIndex (4,5,8),true,(50189/500000)⟩, ⟨areaIndex (3,5,8),true,(28447/200000)⟩,
   ⟨areaIndex (4,5,7),true,(117567/1000000)⟩, ⟨areaIndex (2,3,4),false,(52329/62500)⟩, ⟨areaIndex (2,4,5),false,(295647/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[10, 45, 20, 32, 12, 269, 265],⟨areaIndex (1,5,8),true,(417359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[5, 45, 250, 255, 42, 1],⟨areaIndex (0,2,7),true,(158949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[6, 46, 251, 256, 240, 56, 72],⟨areaIndex (0,3,7),false,(13581/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[7, 47, 252, 257, 59, 30],⟨areaIndex (1,2,7),true,(37619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 48, 253, 258, 26, 36],⟨areaIndex (2,3,7),true,(219763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,4, false⟩,[9, 49, 254, 259, 9],⟨areaIndex (2,4,7),false,(70867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[10, 50, 255, 260, 73, 9],⟨areaIndex (2,7,9),true,(232931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[11, 51, 256, 261, 17, 23],⟨areaIndex (3,4,7),false,(503361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[12, 52, 257, 262, 189, 255, 76],⟨areaIndex (3,5,7),false,(514957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,8, false⟩,[13, 53, 258, 263, 13],⟨areaIndex (4,7,8),false,(202087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,9, false⟩,[14, 54, 259, 264, 239, 28],⟨areaIndex (4,7,9),false,(447871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[15, 55, 260, 265, 30, 253],⟨areaIndex (7,8,9),false,(79047/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(79047/500000)⟩, ⟨areaIndex (4,7,9),false,(447871/1000000)⟩, ⟨areaIndex (4,7,8),false,(202087/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(514957/1000000)⟩, ⟨areaIndex (3,4,7),false,(503361/1000000)⟩, ⟨areaIndex (2,7,9),true,(232931/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(70867/500000)⟩, ⟨areaIndex (2,3,7),true,(219763/1000000)⟩, ⟨areaIndex (1,2,7),true,(37619/200000)⟩,
   ⟨areaIndex (0,3,7),false,(13581/31250)⟩, ⟨areaIndex (0,2,7),true,(158949/1000000)⟩, ⟨areaIndex (1,5,8),true,(417359/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[241, 254, 15, 32, 34, 37],⟨areaIndex (3,4,8),true,(30953/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[5, 57, 258, 0, 67, 10],⟨areaIndex (0,3,8),false,(167441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[6, 58, 259, 1, 43, 16],⟨areaIndex (0,7,8),true,(33573/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[7, 59, 260, 2, 262, 6],⟨areaIndex (3,5,8),false,(245747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, false⟩,[8, 60, 261, 3, 64, 31],⟨areaIndex (7,8,9),true,(113701/1000000)⟩⟩, .regular ⟨.polynomial 1,[266, 0],⟨areaIndex (2,4,9),true,(713551/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 3, 267],⟨areaIndex (0,2,8),true,(386241/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 294, 12],⟨areaIndex (0,2,9),true,(6061/12500)⟩⟩,
   .regular ⟨.polynomial 68,[297, 5, 265],⟨areaIndex (0,3,7),true,(80073/250000)⟩⟩, .regular ⟨.polynomial 48,[17, 289, 16],⟨areaIndex (1,2,3),true,(250429/500000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 61, 271],⟨areaIndex (1,2,8),true,(75589/200000)⟩⟩, .regular ⟨.polynomial 80,[18, 277, 59],⟨areaIndex (2,3,4),true,(71167/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(71167/100000)⟩, ⟨areaIndex (1,2,8),true,(75589/200000)⟩, ⟨areaIndex (1,2,3),true,(250429/500000)⟩,
   ⟨areaIndex (0,3,7),true,(80073/250000)⟩, ⟨areaIndex (0,2,9),true,(6061/12500)⟩, ⟨areaIndex (0,2,8),true,(386241/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(713551/1000000)⟩, ⟨areaIndex (7,8,9),true,(113701/1000000)⟩, ⟨areaIndex (3,5,8),false,(245747/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(33573/250000)⟩, ⟨areaIndex (0,3,8),false,(167441/1000000)⟩, ⟨areaIndex (3,4,8),true,(30953/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 81,[56, 41, 32],⟨areaIndex (2,3,5),true,(739523/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 270, 69],⟨areaIndex (3,4,7),true,(200559/500000)⟩⟩,
   .regular ⟨.polynomial 82,[70, 268, 9],⟨areaIndex (4,7,9),true,(180027/500000)⟩⟩, .regular ⟨.polynomial 70,[68, 276, 8, 281, 31],⟨areaIndex (0,2,7),true,(82777/500000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 81, 40, 4, 209],⟨areaIndex (1,2,4),true,(94737/200000)⟩⟩, .regular ⟨.polynomial 83,[0, 278, 6, 283, 33],⟨areaIndex (1,2,7),true,(102041/500000)⟩⟩,
   .regular ⟨.polynomial 9,[284, 33, 12, 279, 34],⟨areaIndex (2,7,9),true,(58733/250000)⟩⟩, .regular ⟨.polynomial 84,[82, 63, 308, 6, 269],⟨areaIndex (3,5,8),true,(144073/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[45, 14, 60, 3, 265],⟨areaIndex (0,2,4),true,(3901/12500)⟩⟩, .regular ⟨.polynomial 54,[0, 280, 309, 9, 44],⟨areaIndex (0,3,4),true,(64407/200000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 41, 299, 54, 39],⟨areaIndex (2,4,5),true,(89341/500000)⟩⟩, .regular ⟨.polynomial 55,[40, 46, 6, 42, 55],⟨areaIndex (1,4,5),false,(286499/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(286499/1000000)⟩, ⟨areaIndex (2,4,5),true,(89341/500000)⟩, ⟨areaIndex (0,3,4),true,(64407/200000)⟩,
   ⟨areaIndex (0,2,4),true,(3901/12500)⟩, ⟨areaIndex (3,5,8),true,(144073/1000000)⟩, ⟨areaIndex (2,7,9),true,(58733/250000)⟩,
   ⟨areaIndex (1,2,7),true,(102041/500000)⟩, ⟨areaIndex (1,2,4),true,(94737/200000)⟩, ⟨areaIndex (0,2,7),true,(82777/500000)⟩,
   ⟨areaIndex (4,7,9),true,(180027/500000)⟩, ⟨areaIndex (3,4,7),true,(200559/500000)⟩, ⟨areaIndex (2,3,5),true,(739523/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 85,[12, 278, 56, 61, 265],⟨areaIndex (3,4,8),true,(155639/1000000)⟩⟩, .regular ⟨.polynomial 56,[320, 2, 313, 49, 1],⟨areaIndex (0,2,5),true,(216789/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 285, 314, 13, 49],⟨areaIndex (0,3,5),true,(300821/1000000)⟩⟩, .regular ⟨.polynomial 86,[9, 48, 40, 293, 45],⟨areaIndex (2,5,7),true,(5299/40000)⟩⟩,
   .regular ⟨.polynomial 58,[308, 13, 302, 14, 46],⟨areaIndex (3,7,9),true,(81709/500000)⟩⟩, .regular ⟨.polynomial 73,[290, 0, 10, 286, 29],⟨areaIndex (2,3,7),true,(58583/250000)⟩⟩,
   .regular ⟨.polynomial 87,[287, 15, 1, 86, 34],⟨areaIndex (7,8,9),true,(116309/1000000)⟩⟩, .regular ⟨.polynomial 59,[63, 288, 292, 6, 33],⟨areaIndex (2,3,8),true,(113897/500000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 286, 64, 58, 63],⟨areaIndex (3,4,8),true,(41777/250000)⟩⟩, .regular ⟨.polynomial 18,[299, 312, 294, 315, 65, 313, 282],⟨areaIndex (4,7,8),true,(3837/25000)⟩⟩,
   .regular ⟨.polynomial 18,[300, 313, 295, 316, 66, 314, 36],⟨areaIndex (1,2,3),true,(263089/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 314, 296, 316, 64, 315, 284],⟨areaIndex (5,7,8),true,(162983/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(162983/1000000)⟩, ⟨areaIndex (1,2,3),true,(263089/500000)⟩, ⟨areaIndex (4,7,8),true,(3837/25000)⟩,
   ⟨areaIndex (3,4,8),true,(41777/250000)⟩, ⟨areaIndex (2,3,8),true,(113897/500000)⟩, ⟨areaIndex (7,8,9),true,(116309/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(58583/250000)⟩, ⟨areaIndex (3,7,9),true,(81709/500000)⟩, ⟨areaIndex (2,5,7),true,(5299/40000)⟩,
   ⟨areaIndex (0,3,5),true,(300821/1000000)⟩, ⟨areaIndex (0,2,5),true,(216789/1000000)⟩, ⟨areaIndex (3,4,8),true,(155639/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 61,[30, 331, 76, 60, 28, 313, 280],⟨areaIndex (0,2,4),true,(165041/500000)⟩⟩, .regular ⟨.polynomial 88,[28, 69, 294, 0, 35, 43, 59],⟨areaIndex (0,7,8),true,(138137/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[318, 67, 295, 62, 317, 10, 231],⟨areaIndex (1,7,8),true,(25793/250000)⟩⟩, .regular ⟨.polynomial 62,[316, 300, 58, 21, 50, 305, 56],⟨areaIndex (2,5,7),true,(143457/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[72, 11, 294, 10, 34, 297, 71],⟨areaIndex (3,4,7),true,(16583/40000)⟩⟩, .regular ⟨.polynomial 89,[318, 330, 329, 320, 336, 8, 37],⟨areaIndex (0,1,4),true,(28597/200000)⟩⟩,
   .regular ⟨.polynomial 76,[7, 63, 323, 308, 66, 1, 235],⟨areaIndex (1,4,7),true,(181637/500000)⟩⟩, .regular ⟨.polynomial 64,[8, 62, 324, 75, 67, 10, 236],⟨areaIndex (1,4,8),true,(81837/200000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 298, 301, 38, 305, 81, 45],⟨areaIndex (2,3,8),true,(230493/1000000)⟩⟩, .regular ⟨.polynomial 66,[29, 7, 306],⟨areaIndex (0,2,8),true,(396691/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[335, 8, 303],⟨areaIndex (0,3,7),true,(324137/1000000)⟩⟩, .regular ⟨.polynomial 31,[29, 327, 17],⟨areaIndex (1,2,3),true,(265707/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(265707/500000)⟩, ⟨areaIndex (0,3,7),true,(324137/1000000)⟩, ⟨areaIndex (0,2,8),true,(396691/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(230493/1000000)⟩, ⟨areaIndex (1,4,8),true,(81837/200000)⟩, ⟨areaIndex (1,4,7),true,(181637/500000)⟩,
   ⟨areaIndex (0,1,4),true,(28597/200000)⟩, ⟨areaIndex (3,4,7),true,(16583/40000)⟩, ⟨areaIndex (2,5,7),true,(143457/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(25793/250000)⟩, ⟨areaIndex (0,7,8),true,(138137/1000000)⟩, ⟨areaIndex (0,2,4),true,(165041/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[328, 322, 19],⟨areaIndex (1,3,9),true,(174709/500000)⟩⟩, .regular ⟨.polynomial 90,[6, 323, 34],⟨areaIndex (1,4,9),true,(102041/125000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 324, 19],⟨areaIndex (1,8,9),true,(312481/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 317, 10],⟨areaIndex (2,3,4),true,(741907/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[318, 313, 18],⟨areaIndex (2,4,8),true,(8487/25000)⟩⟩, .regular ⟨.polynomial 39,[13, 314, 17],⟨areaIndex (2,5,8),true,(4993/12500)⟩⟩,
   .regular ⟨.polynomial 91,[34, 311, 18],⟨areaIndex (3,5,7),true,(50007/125000)⟩⟩, .regular ⟨.polynomial 42,[7],⟨areaIndex (1,2,5),true,(265707/500000)⟩⟩,
   .regular ⟨.polynomial 44,[4],⟨areaIndex (2,4,5),false,(258093/1000000)⟩⟩, .regular ⟨.polynomial 44,[34],⟨areaIndex (2,3,4),false,(410659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[308, 13, 347, 12, 346, 35, 317],⟨areaIndex (4,5,8),true,(20413/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[304, 313, 8, 15, 42, 300],⟨areaIndex (2,4,8),false,(370921/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(370921/1000000)⟩, ⟨areaIndex (4,5,8),true,(20413/200000)⟩, ⟨areaIndex (2,3,4),false,(410659/500000)⟩,
   ⟨areaIndex (2,4,5),false,(258093/1000000)⟩, ⟨areaIndex (1,2,5),true,(265707/500000)⟩, ⟨areaIndex (3,5,7),true,(50007/125000)⟩,
   ⟨areaIndex (2,5,8),true,(4993/12500)⟩, ⟨areaIndex (2,4,8),true,(8487/25000)⟩, ⟨areaIndex (2,3,4),true,(741907/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(312481/1000000)⟩, ⟨areaIndex (1,4,9),true,(102041/125000)⟩, ⟨areaIndex (1,3,9),true,(174709/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[305, 314, 9, 16, 4, 3, 300],⟨areaIndex (2,5,8),false,(249551/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[3, 28, 8, 16, 3],⟨areaIndex (3,4,8),false,(50269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[255, 7, 22, 32, 14, 6],⟨areaIndex (1,2,7),true,(221347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[3, 29, 324, 329, 26, 17],⟨areaIndex (0,2,7),true,(182221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[4, 30, 325, 330, 314, 42, 62],⟨areaIndex (0,3,7),false,(399473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[5, 31, 326, 331, 13, 20],⟨areaIndex (2,3,7),true,(243807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,5, true⟩,[6, 32, 327, 332, 43, 12],⟨areaIndex (2,5,7),true,(2899/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[7, 33, 328, 333, 9, 5],⟨areaIndex (3,4,7),false,(118121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[8, 34, 329, 334, 261, 327, 64],⟨areaIndex (3,5,7),false,(490479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[1, 35, 326, 36, 20, 19, 343],⟨areaIndex (1,8,9),true,(79667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[2, 36, 327, 37, 18, 4],⟨areaIndex (2,3,8),true,(11613/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[3, 37, 328, 38, 3],⟨areaIndex (3,4,8),false,(56501/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(56501/250000)⟩, ⟨areaIndex (2,3,8),true,(11613/50000)⟩, ⟨areaIndex (1,8,9),true,(79667/250000)⟩,
   ⟨areaIndex (3,5,7),false,(490479/1000000)⟩, ⟨areaIndex (3,4,7),false,(118121/250000)⟩, ⟨areaIndex (2,5,7),true,(2899/20000)⟩,
   ⟨areaIndex (2,3,7),true,(243807/1000000)⟩, ⟨areaIndex (0,3,7),false,(399473/1000000)⟩, ⟨areaIndex (0,2,7),true,(182221/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(221347/1000000)⟩, ⟨areaIndex (3,4,8),false,(50269/200000)⟩, ⟨areaIndex (2,5,8),false,(249551/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[4, 38, 329, 39, 331, 3],⟨areaIndex (3,5,8),false,(216307/1000000)⟩⟩, .regular ⟨.polynomial 92,[9, 26, 7],⟨areaIndex (0,2,3),true,(150033/200000)⟩⟩,
   .regular ⟨.polynomial 93,[324, 363, 3],⟨areaIndex (0,2,8),false,(138441/250000)⟩⟩, .regular ⟨.polynomial 68,[10, 364, 332],⟨areaIndex (0,7,8),false,(213473/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 356, 10],⟨areaIndex (1,2,3),true,(279077/500000)⟩⟩, .regular ⟨.polynomial 3,[322, 7, 331],⟨areaIndex (1,4,8),false,(47061/100000)⟩⟩,
   .regular ⟨.polynomial 80,[12, 344, 37],⟨areaIndex (2,3,4),true,(375691/500000)⟩⟩, .regular ⟨.polynomial 94,[12, 340, 43],⟨areaIndex (2,5,8),true,(400933/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[3, 57, 24, 1, 273],⟨areaIndex (1,2,4),true,(110039/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 342, 10, 347, 21],⟨areaIndex (2,3,7),true,(1973/8000)⟩⟩,
   .regular ⟨.polynomial 95,[8, 341, 55, 3, 275],⟨areaIndex (0,3,4),true,(163063/500000)⟩⟩, .regular ⟨.polynomial 96,[333, 11, 372, 4, 12],⟨areaIndex (0,3,4),false,(138621/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(138621/250000)⟩, ⟨areaIndex (0,3,4),true,(163063/500000)⟩, ⟨areaIndex (2,3,7),true,(1973/8000)⟩,
   ⟨areaIndex (1,2,4),true,(110039/200000)⟩, ⟨areaIndex (2,5,8),true,(400933/1000000)⟩, ⟨areaIndex (2,3,4),true,(375691/500000)⟩,
   ⟨areaIndex (1,4,8),false,(47061/100000)⟩, ⟨areaIndex (1,2,3),true,(279077/500000)⟩, ⟨areaIndex (0,7,8),false,(213473/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(138441/250000)⟩, ⟨areaIndex (0,2,3),true,(150033/200000)⟩, ⟨areaIndex (3,5,8),false,(216307/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 97,[1, 341, 373, 43, 19],⟨areaIndex (3,4,8),true,(4311/25000)⟩⟩, .regular ⟨.polynomial 98,[6, 342, 3, 0, 17],⟨areaIndex (2,3,8),true,(47581/200000)⟩⟩,
   .regular ⟨.polynomial 11,[44, 345, 374, 368, 2],⟨areaIndex (1,4,5),true,(143237/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 28, 0, 34, 9],⟨areaIndex (2,4,5),true,(4453/20000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 31, 7, 29, 35],⟨areaIndex (1,4,5),false,(19237/100000)⟩⟩, .regular ⟨.polynomial 56,[384, 1, 377, 33, 0],⟨areaIndex (0,2,5),true,(364547/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 31, 378, 10, 33],⟨areaIndex (0,5,8),true,(288633/1000000)⟩⟩, .regular ⟨.polynomial 100,[380, 11, 0, 5, 18],⟨areaIndex (0,2,8),true,(489831/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[17, 19, 381, 12, 1],⟨areaIndex (2,3,8),false,(142909/500000)⟩⟩, .regular ⟨.polynomial 101,[1, 350, 382, 354, 0],⟨areaIndex (0,7,8),true,(94821/500000)⟩⟩,
   .regular ⟨.polynomial 101,[2, 351, 383, 355, 18],⟨areaIndex (2,3,8),true,(253911/1000000)⟩⟩, .regular ⟨.polynomial 102,[3, 36, 4, 42, 34],⟨areaIndex (0,4,8),true,(296491/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(296491/1000000)⟩, ⟨areaIndex (2,3,8),true,(253911/1000000)⟩, ⟨areaIndex (0,7,8),true,(94821/500000)⟩,
   ⟨areaIndex (2,3,8),false,(142909/500000)⟩, ⟨areaIndex (0,2,8),true,(489831/1000000)⟩, ⟨areaIndex (0,5,8),true,(288633/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(364547/1000000)⟩, ⟨areaIndex (1,4,5),false,(19237/100000)⟩, ⟨areaIndex (2,4,5),true,(4453/20000)⟩,
   ⟨areaIndex (1,4,5),true,(143237/1000000)⟩, ⟨areaIndex (2,3,8),true,(47581/200000)⟩, ⟨areaIndex (3,4,8),true,(4311/25000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 103,[0, 357, 2, 43, 21],⟨areaIndex (4,7,8),true,(166051/1000000)⟩⟩, .regular ⟨.polynomial 104,[6, 358, 3, 17, 22],⟨areaIndex (5,7,8),true,(11611/62500)⟩⟩,
   .regular ⟨.polynomial 105,[22, 26, 387, 1, 355],⟨areaIndex (0,4,8),false,(352721/1000000)⟩⟩, .regular ⟨.polynomial 106,[388, 1, 8, 356, 26],⟨areaIndex (0,7,8),true,(203969/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[389, 2, 9, 357, 24],⟨areaIndex (3,5,8),true,(206677/1000000)⟩⟩, .regular ⟨.polynomial 106,[25, 28, 10, 358, 390],⟨areaIndex (5,7,8),false,(5197/25000)⟩⟩,
   .regular ⟨.polynomial 107,[3, 0, 2, 43, 11],⟨areaIndex (4,7,8),false,(22739/125000)⟩⟩, .regular ⟨.polynomial 108,[8, 44, 50, 2, 31],⟨areaIndex (2,5,8),true,(106279/250000)⟩⟩,
   .regular ⟨.polynomial 109,[0, 361, 365, 3, 11],⟨areaIndex (5,7,8),true,(205573/1000000)⟩⟩, .regular ⟨.polynomial 109,[12, 3, 366, 4, 362],⟨areaIndex (2,5,8),false,(108051/250000)⟩⟩,
   .regular ⟨.polynomial 110,[53, 1, 367, 47, 3],⟨areaIndex (2,5,8),true,(217907/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(217907/500000)⟩, ⟨areaIndex (2,5,8),false,(108051/250000)⟩, ⟨areaIndex (5,7,8),true,(205573/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(106279/250000)⟩, ⟨areaIndex (4,7,8),false,(22739/125000)⟩, ⟨areaIndex (5,7,8),false,(5197/25000)⟩,
   ⟨areaIndex (3,5,8),true,(206677/1000000)⟩, ⟨areaIndex (0,7,8),true,(203969/1000000)⟩, ⟨areaIndex (0,4,8),false,(352721/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(11611/62500)⟩, ⟨areaIndex (4,7,8),true,(166051/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (2,5,8)) (low := (217907/500000))
    (high := (108051/250000)) hb29
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmmpStage0
