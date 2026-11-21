module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmppStage0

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
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(214513997291/250000000000)⟩, ⟨areaIndex (2,4,9),false,(48672117747/62500000000)⟩, ⟨areaIndex (2,3,5),false,(4760006899/5000000000)⟩,
   ⟨areaIndex (2,3,4),false,(106161223/125000000)⟩, ⟨areaIndex (1,4,9),false,(441139/500000)⟩, ⟨areaIndex (1,4,5),false,(144489/500000)⟩,
   ⟨areaIndex (1,3,4),false,(441139/500000)⟩, ⟨areaIndex (1,2,9),false,(54092086283/100000000000)⟩, ⟨areaIndex (1,2,3),false,(138563297/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(410457104383/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(175804631673/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(144489/500000)⟩, ⟨areaIndex (0,1,3),false,(73902460761/100000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(150566603/1250000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(348561/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(58861/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(348561/500000)⟩, ⟨areaIndex (1,3,4),true,(355511/500000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(1998300213/15625000000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(26097539239/100000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(5862728811/25000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(127425170769/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(58861/500000)⟩,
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (441139/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (54092086283/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (410457104383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (58861/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (1998300213/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (58861/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,4,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 2 1 3 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 0 2 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 0 2 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 8 2 3 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 9 2 4 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 0 1 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 1 3 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 7 1 3 4 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 7 2 4 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 8 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 9 2 3 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 2 3 4 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 0 1 2 3

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 9 1 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,1,3,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,2,3,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,3,4,7)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,4,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (4,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,2,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,2,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,2,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,2,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 1 2 3 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 8 1 2 7 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 3 2 4 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 8 0 2 3 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 4 1 3 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 4 1 7 8 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 4 8 1 2 3 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,2,4,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,4,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,4,8) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (4,7,9) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,1,2,3,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 3 8 1 2 4 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (2,4,7,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def terms78 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   clause78_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 25],⟨areaIndex (7,8,9),false,(22363/125000)⟩⟩, .regular ⟨.polynomial 1,[54, 49, 39],⟨areaIndex (0,1,3),true,(12537/40000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 40, 23],⟨areaIndex (1,4,8),false,(348139/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 35, 31],⟨areaIndex (3,4,7),false,(66329/100000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 32, 28],⟨areaIndex (4,7,9),false,(296377/500000)⟩⟩, .regular ⟨.polynomial 5,[6, 28, 19],⟨areaIndex (2,4,8),false,(296377/500000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 52, 61, 57, 18],⟨areaIndex (0,2,5),true,(527/5000)⟩⟩, .regular ⟨.polynomial 7,[64, 44, 5, 48, 15],⟨areaIndex (0,1,9),true,(138701/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 34, 59, 49, 18],⟨areaIndex (1,2,4),true,(46819/250000)⟩⟩, .regular ⟨.polynomial 9,[61, 37, 60, 41, 12],⟨areaIndex (0,2,7),true,(50837/500000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 35, 41, 38, 4],⟨areaIndex (2,3,7),true,(30869/250000)⟩⟩, .regular ⟨.polynomial 11,[42, 37, 41, 38, 14],⟨areaIndex (2,8,9),true,(53273/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(53273/500000)⟩, ⟨areaIndex (2,3,7),true,(30869/250000)⟩, ⟨areaIndex (0,2,7),true,(50837/500000)⟩,
   ⟨areaIndex (1,2,4),true,(46819/250000)⟩, ⟨areaIndex (0,1,9),true,(138701/1000000)⟩, ⟨areaIndex (0,2,5),true,(527/5000)⟩,
   ⟨areaIndex (2,4,8),false,(296377/500000)⟩, ⟨areaIndex (4,7,9),false,(296377/500000)⟩, ⟨areaIndex (3,4,7),false,(66329/100000)⟩,
   ⟨areaIndex (1,4,8),false,(348139/500000)⟩, ⟨areaIndex (0,1,3),true,(12537/40000)⟩, ⟨areaIndex (7,8,9),false,(22363/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 0, 38, 37, 6],⟨areaIndex (2,7,9),true,(125601/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 51, 61, 53, 26],⟨areaIndex (3,4,8),true,(122317/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 36, 60, 54, 19],⟨areaIndex (0,3,4),true,(266709/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 1, 55, 42, 18],⟨areaIndex (1,4,8),true,(260549/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 36, 56, 42, 19],⟨areaIndex (1,4,9),true,(601521/1000000)⟩⟩, .regular ⟨.polynomial 17,[72, 39, 63, 56, 22],⟨areaIndex (0,3,5),true,(6357/25000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 48, 65, 59, 28],⟨areaIndex (1,3,9),true,(130749/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 76, 54, 71, 0, 9, 29],⟨areaIndex (1,3,7),true,(124617/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 58, 45, 18, 70, 0, 28],⟨areaIndex (0,7,8),true,(6619/62500)⟩⟩, .regular ⟨.polynomial 21,[73, 56, 51, 75, 68, 64, 31],⟨areaIndex (1,3,7),true,(2857/20000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 64, 48, 60, 52, 6, 25],⟨areaIndex (1,8,9),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 23,[51, 0, 48, 6, 50, 58, 30],⟨areaIndex (4,7,8),true,(17461/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(17461/100000)⟩, ⟨areaIndex (1,8,9),true,(135077/1000000)⟩, ⟨areaIndex (1,3,7),true,(2857/20000)⟩,
   ⟨areaIndex (0,7,8),true,(6619/62500)⟩, ⟨areaIndex (1,3,7),true,(124617/1000000)⟩, ⟨areaIndex (1,3,9),true,(130749/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(6357/25000)⟩, ⟨areaIndex (1,4,9),true,(601521/1000000)⟩, ⟨areaIndex (1,4,8),true,(260549/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(266709/1000000)⟩, ⟨areaIndex (3,4,8),true,(122317/1000000)⟩, ⟨areaIndex (2,7,9),true,(125601/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[22, 51, 62, 75, 72, 15, 27],⟨areaIndex (0,1,8),true,(2983/20000)⟩⟩, .regular ⟨.polynomial 25,[47, 68, 61, 14, 64, 53, 31],⟨areaIndex (2,5,7),true,(99761/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[66, 51, 12, 69, 64, 54, 23],⟨areaIndex (2,3,7),true,(7733/62500)⟩⟩, .regular ⟨.polynomial 27,[54, 45, 41, 0, 53, 46, 23],⟨areaIndex (2,8,9),true,(38443/250000)⟩⟩,
   .regular ⟨.polynomial 28,[80, 44, 10, 55, 21, 14, 30],⟨areaIndex (0,4,8),true,(155859/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 43, 48, 55, 54, 49, 24],⟨areaIndex (2,3,8),true,(17861/125000)⟩⟩,
   .regular ⟨.polynomial 30,[50, 55, 56, 49, 60, 6, 33],⟨areaIndex (7,8,9),true,(105299/1000000)⟩⟩, .regular ⟨.polynomial 31,[88, 49, 83, 66, 29, 18, 39],⟨areaIndex (0,7,9),true,(162463/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[65, 67, 71, 19, 76, 50, 40],⟨areaIndex (5,7,9),true,(118563/500000)⟩⟩, .regular ⟨.polynomial 33,[8, 81, 71],⟨areaIndex (0,1,3),true,(6703/20000)⟩⟩,
   .regular ⟨.polynomial 34,[45, 82, 4],⟨areaIndex (0,2,8),false,(10049/15625)⟩⟩, .regular ⟨.polynomial 35,[25, 14, 60],⟨areaIndex (0,2,8),true,(150289/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(150289/500000)⟩, ⟨areaIndex (0,2,8),false,(10049/15625)⟩, ⟨areaIndex (0,1,3),true,(6703/20000)⟩,
   ⟨areaIndex (5,7,9),true,(118563/500000)⟩, ⟨areaIndex (0,7,9),true,(162463/1000000)⟩, ⟨areaIndex (7,8,9),true,(105299/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(17861/125000)⟩, ⟨areaIndex (0,4,8),true,(155859/1000000)⟩, ⟨areaIndex (2,8,9),true,(38443/250000)⟩,
   ⟨areaIndex (2,3,7),true,(7733/62500)⟩, ⟨areaIndex (2,5,7),true,(99761/1000000)⟩, ⟨areaIndex (0,1,8),true,(2983/20000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[79, 14, 9],⟨areaIndex (1,2,3),true,(179789/500000)⟩⟩, .regular ⟨.polynomial 37,[80, 72, 24],⟨areaIndex (1,2,9),true,(311601/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[78, 16, 34],⟨areaIndex (1,4,7),true,(95291/500000)⟩⟩, .regular ⟨.polynomial 39,[67, 64, 15],⟨areaIndex (2,4,8),true,(36061/100000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 12, 54],⟨areaIndex (2,4,8),false,(265991/500000)⟩⟩, .regular ⟨.polynomial 40,[1, 42, 55],⟨areaIndex (2,8,9),false,(40643/125000)⟩⟩,
   .regular ⟨.polynomial 41,[28, 61, 18],⟨areaIndex (3,4,7),true,(389927/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 57, 12],⟨areaIndex (4,7,9),true,(372909/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7],⟨areaIndex (1,2,5),true,(179789/500000)⟩⟩, .regular ⟨.polynomial 44,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[59, 84, 94, 21, 31, 86],⟨areaIndex (3,4,8),true,(123039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[60, 85, 95, 22, 93, 83, 69],⟨areaIndex (4,5,8),true,(96111/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(96111/1000000)⟩, ⟨areaIndex (3,4,8),true,(123039/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(179789/500000)⟩, ⟨areaIndex (4,7,9),true,(372909/1000000)⟩, ⟨areaIndex (3,4,7),true,(389927/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(40643/125000)⟩, ⟨areaIndex (2,4,8),false,(265991/500000)⟩, ⟨areaIndex (2,4,8),true,(36061/100000)⟩,
   ⟨areaIndex (1,4,7),true,(95291/500000)⟩, ⟨areaIndex (1,2,9),true,(311601/1000000)⟩, ⟨areaIndex (1,2,3),true,(179789/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[13, 73, 27, 38, 95, 78, 65],⟨areaIndex (3,7,9),true,(14987/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,7, false⟩,[58, 63, 94, 20, 103, 10, 84],⟨areaIndex (1,7,8),true,(52027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[57, 37, 85, 93, 25, 14, 95],⟨areaIndex (0,7,8),true,(70863/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[58, 38, 86, 94, 89, 21, 68],⟨areaIndex (3,7,8),true,(101577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[58, 5, 36, 90, 14, 82, 78],⟨areaIndex (2,8,9),true,(46709/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[59, 6, 37, 91, 88, 4, 9],⟨areaIndex (7,8,9),true,(130447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[57, 11, 82, 27, 111, 20, 110],⟨areaIndex (0,1,7),true,(123117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[58, 12, 83, 28, 107, 106],⟨areaIndex (0,2,7),true,(110159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[59, 9, 16, 26, 113, 22, 112],⟨areaIndex (0,1,8),true,(24997/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[60, 10, 17, 27, 60],⟨areaIndex (3,4,8),false,(5403/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[17, 34, 83, 86, 92, 28],⟨areaIndex (2,3,7),true,(146303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[18, 35, 84, 87, 85, 6],⟨areaIndex (2,7,9),true,(30797/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30797/200000)⟩, ⟨areaIndex (2,3,7),true,(146303/1000000)⟩, ⟨areaIndex (3,4,8),false,(5403/15625)⟩,
   ⟨areaIndex (0,1,8),true,(24997/125000)⟩, ⟨areaIndex (0,2,7),true,(110159/1000000)⟩, ⟨areaIndex (0,1,7),true,(123117/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(130447/1000000)⟩, ⟨areaIndex (2,8,9),true,(46709/250000)⟩, ⟨areaIndex (3,7,8),true,(101577/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(70863/500000)⟩, ⟨areaIndex (1,7,8),true,(52027/500000)⟩, ⟨areaIndex (3,7,9),true,(14987/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[19, 36, 85, 88, 63, 2],⟨areaIndex (3,4,7),false,(612799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[62, 17, 1, 89, 62],⟨areaIndex (4,7,9),false,(531769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[63, 76, 9, 22, 96, 82],⟨areaIndex (3,4,8),true,(125943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[63, 30, 3, 37, 18, 25],⟨areaIndex (1,2,7),true,(100757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 40, 12, 1, 94, 90, 4],⟨areaIndex (2,8,9),true,(102577/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,7, true⟩,[3, 11, 79, 41, 3],⟨areaIndex (4,7,8),false,(154161/500000)⟩⟩,
   .regular ⟨.polynomial 45,[91, 14],⟨areaIndex (0,2,3),true,(701427/1000000)⟩⟩, .regular ⟨.polynomial 46,[92, 15],⟨areaIndex (2,3,4),true,(701427/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[93, 16],⟨areaIndex (2,3,5),true,(701427/1000000)⟩⟩, .regular ⟨.polynomial 0,[94, 15],⟨areaIndex (2,4,9),true,(730297/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 118, 108],⟨areaIndex (0,1,3),true,(48247/125000)⟩⟩, .regular ⟨.polynomial 48,[15, 20, 96],⟨areaIndex (0,2,8),true,(68977/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(68977/200000)⟩, ⟨areaIndex (0,1,3),true,(48247/125000)⟩, ⟨areaIndex (2,4,9),true,(730297/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(701427/1000000)⟩, ⟨areaIndex (2,3,4),true,(701427/1000000)⟩, ⟨areaIndex (0,2,3),true,(701427/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(154161/500000)⟩, ⟨areaIndex (2,8,9),true,(102577/500000)⟩, ⟨areaIndex (1,2,7),true,(100757/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(125943/1000000)⟩, ⟨areaIndex (4,7,9),false,(531769/1000000)⟩, ⟨areaIndex (3,4,7),false,(612799/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[16, 40, 12],⟨areaIndex (0,2,9),true,(426607/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 23, 98],⟨areaIndex (1,2,8),true,(297811/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 109, 14],⟨areaIndex (1,2,9),true,(173871/500000)⟩⟩, .regular ⟨.polynomial 3,[78, 16, 103],⟨areaIndex (3,4,7),false,(609987/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[77, 11, 90],⟨areaIndex (2,4,8),false,(2403/5000)⟩⟩, .regular ⟨.polynomial 52,[134, 124, 6, 4, 88],⟨areaIndex (0,1,9),true,(216839/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 106, 129, 19, 81],⟨areaIndex (0,2,7),true,(58603/500000)⟩⟩, .regular ⟨.polynomial 53,[34, 9, 4, 108, 79],⟨areaIndex (1,2,4),true,(177427/500000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 105, 6, 108, 3],⟨areaIndex (1,2,7),true,(25259/200000)⟩⟩, .regular ⟨.polynomial 12,[109, 16, 11, 106, 4],⟨areaIndex (2,7,9),true,(181017/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 102, 122, 12, 85],⟨areaIndex (1,4,9),true,(650259/1000000)⟩⟩, .regular ⟨.polynomial 55,[3, 98, 119, 13, 87],⟨areaIndex (2,4,5),true,(2107/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(2107/15625)⟩, ⟨areaIndex (1,4,9),true,(650259/1000000)⟩, ⟨areaIndex (2,7,9),true,(181017/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(25259/200000)⟩, ⟨areaIndex (1,2,4),true,(177427/500000)⟩, ⟨areaIndex (0,2,7),true,(58603/500000)⟩,
   ⟨areaIndex (0,1,9),true,(216839/1000000)⟩, ⟨areaIndex (2,4,8),false,(2403/5000)⟩, ⟨areaIndex (3,4,7),false,(609987/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(173871/500000)⟩, ⟨areaIndex (1,2,8),true,(297811/1000000)⟩, ⟨areaIndex (0,2,9),true,(426607/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[16, 98, 44, 104, 85],⟨areaIndex (3,4,8),true,(12683/100000)⟩⟩, .regular ⟨.polynomial 57,[110, 36, 3, 33, 84],⟨areaIndex (2,3,7),true,(82551/500000)⟩⟩,
   .regular ⟨.polynomial 58,[46, 34, 111, 1, 20],⟨areaIndex (2,3,8),true,(157059/1000000)⟩⟩, .regular ⟨.polynomial 59,[0, 101, 47, 104, 45],⟨areaIndex (3,4,8),true,(148067/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[113, 105, 23, 36, 87],⟨areaIndex (2,3,8),true,(6593/40000)⟩⟩, .regular ⟨.polynomial 18,[11, 119, 136, 14, 99],⟨areaIndex (1,3,9),true,(33771/200000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 147, 50, 19, 1, 146, 93],⟨areaIndex (0,1,8),true,(101473/500000)⟩⟩, .regular ⟨.polynomial 62,[10, 136, 9, 0, 126, 19, 98],⟨areaIndex (0,7,8),true,(37231/250000)⟩⟩,
   .regular ⟨.polynomial 63,[120, 130, 117, 132, 52, 70, 26],⟨areaIndex (1,2,3),true,(81919/200000)⟩⟩, .regular ⟨.polynomial 21,[26, 128, 123, 38, 140, 12, 103],⟨areaIndex (1,3,7),true,(80633/500000)⟩⟩,
   .regular ⟨.polynomial 64,[124, 3, 141, 20, 21, 132, 105],⟨areaIndex (1,8,9),true,(16113/100000)⟩⟩, .regular ⟨.polynomial 23,[123, 0, 120, 12, 55, 130, 102],⟨areaIndex (4,7,8),true,(403/2000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(403/2000)⟩, ⟨areaIndex (1,8,9),true,(16113/100000)⟩, ⟨areaIndex (1,3,7),true,(80633/500000)⟩,
   ⟨areaIndex (1,2,3),true,(81919/200000)⟩, ⟨areaIndex (0,7,8),true,(37231/250000)⟩, ⟨areaIndex (0,1,8),true,(101473/500000)⟩,
   ⟨areaIndex (1,3,9),true,(33771/200000)⟩, ⟨areaIndex (2,3,8),true,(6593/40000)⟩, ⟨areaIndex (3,4,8),true,(148067/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(157059/1000000)⟩, ⟨areaIndex (2,3,7),true,(82551/500000)⟩, ⟨areaIndex (3,4,8),true,(12683/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[134, 26, 113, 16, 6, 56, 99],⟨areaIndex (1,8,9),true,(190523/1000000)⟩⟩, .regular ⟨.polynomial 66,[43, 17, 0, 125, 132, 57, 98],⟨areaIndex (1,7,8),true,(125257/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[120, 17, 134, 12, 137, 126, 104],⟨areaIndex (2,5,7),true,(4353/40000)⟩⟩, .regular ⟨.polynomial 27,[59, 50, 113, 13, 29, 47, 23],⟨areaIndex (2,8,9),true,(108831/500000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 52, 139, 60, 55, 12, 54],⟨areaIndex (1,4,8),true,(379269/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 115, 49, 31, 126, 121, 39],⟨areaIndex (2,3,8),true,(92319/500000)⟩⟩,
   .regular ⟨.polynomial 32,[33, 137, 141, 20, 57, 53, 110],⟨areaIndex (5,7,9),true,(84631/250000)⟩⟩, .regular ⟨.polynomial 34,[114, 151, 1],⟨areaIndex (0,2,8),false,(300693/500000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 12, 129],⟨areaIndex (0,2,8),true,(35913/100000)⟩⟩, .regular ⟨.polynomial 36,[24, 11, 19],⟨areaIndex (1,2,3),true,(452663/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[113, 110, 36],⟨areaIndex (1,2,4),false,(346451/500000)⟩⟩, .regular ⟨.polynomial 37,[26, 142, 25],⟨areaIndex (1,2,9),true,(50039/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(50039/125000)⟩, ⟨areaIndex (1,2,4),false,(346451/500000)⟩, ⟨areaIndex (1,2,3),true,(452663/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(35913/100000)⟩, ⟨areaIndex (0,2,8),false,(300693/500000)⟩, ⟨areaIndex (5,7,9),true,(84631/250000)⟩,
   ⟨areaIndex (2,3,8),true,(92319/500000)⟩, ⟨areaIndex (1,4,8),true,(379269/1000000)⟩, ⟨areaIndex (2,8,9),true,(108831/500000)⟩,
   ⟨areaIndex (2,5,7),true,(4353/40000)⟩, ⟨areaIndex (1,7,8),true,(125257/1000000)⟩, ⟨areaIndex (1,8,9),true,(190523/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 69,[112, 11, 122],⟨areaIndex (1,4,8),false,(119751/200000)⟩⟩, .regular ⟨.polynomial 39,[137, 134, 13],⟨areaIndex (2,4,8),true,(31/80)⟩⟩,
   .regular ⟨.polynomial 40,[111, 10, 124],⟨areaIndex (2,4,8),false,(117023/250000)⟩⟩, .regular ⟨.polynomial 40,[1, 112, 125],⟨areaIndex (2,8,9),false,(149127/500000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 126, 58],⟨areaIndex (4,7,9),true,(424947/1000000)⟩⟩, .regular ⟨.polynomial 43,[7],⟨areaIndex (1,2,5),true,(452663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[125, 12, 162, 9, 160, 30, 136],⟨areaIndex (4,5,8),true,(97427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[11, 140, 23, 36, 162, 145, 132],⟨areaIndex (3,7,9),true,(121763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[123, 34, 151, 35, 154, 14, 133],⟨areaIndex (3,7,8),true,(21751/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[123, 29, 16, 155, 152, 1, 4],⟨areaIndex (7,8,9),true,(70177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,4, false⟩,[7, 22, 143, 146, 11, 9],⟨areaIndex (1,4,7),false,(134133/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[8, 23, 144, 147, 49, 19],⟨areaIndex (2,7,9),true,(188339/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(188339/1000000)⟩, ⟨areaIndex (1,4,7),false,(134133/250000)⟩, ⟨areaIndex (7,8,9),true,(70177/500000)⟩,
   ⟨areaIndex (3,7,8),true,(21751/200000)⟩, ⟨areaIndex (3,7,9),true,(121763/1000000)⟩, ⟨areaIndex (4,5,8),true,(97427/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(452663/1000000)⟩, ⟨areaIndex (4,7,9),true,(424947/1000000)⟩, ⟨areaIndex (2,8,9),false,(149127/500000)⟩,
   ⟨areaIndex (2,4,8),false,(117023/250000)⟩, ⟨areaIndex (2,4,8),true,(31/80)⟩, ⟨areaIndex (1,4,8),false,(119751/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[9, 24, 145, 148, 8, 134],⟨areaIndex (7,8,9),false,(10079/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[122, 8, 1, 149, 122],⟨areaIndex (2,4,7),false,(41367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[123, 9, 2, 150, 123],⟨areaIndex (4,7,9),false,(99483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[124, 137, 23, 13, 15, 127],⟨areaIndex (1,8,9),false,(290097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[125, 138, 24, 14, 127, 154],⟨areaIndex (2,3,8),false,(278993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[125, 22, 5, 26, 11, 17],⟨areaIndex (1,2,7),true,(150127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, false⟩,[3, 8, 140, 30, 7, 130],⟨areaIndex (1,4,8),false,(284343/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, false⟩,[4, 9, 141, 31, 5, 128],⟨areaIndex (2,4,8),false,(6943/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,9, false⟩,[5, 10, 142, 32, 58, 8],⟨areaIndex (2,8,9),true,(120639/500000)⟩⟩, .regular ⟨.polynomial 0,[154, 11],⟨areaIndex (2,4,9),true,(185051/250000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 32, 155],⟨areaIndex (1,2,8),true,(5756/15625)⟩⟩, .regular ⟨.polynomial 51,[5, 166, 11],⟨areaIndex (1,2,9),true,(215733/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(215733/500000)⟩, ⟨areaIndex (1,2,8),true,(5756/15625)⟩, ⟨areaIndex (2,4,9),true,(185051/250000)⟩,
   ⟨areaIndex (2,8,9),true,(120639/500000)⟩, ⟨areaIndex (2,4,8),false,(6943/15625)⟩, ⟨areaIndex (1,4,8),false,(284343/500000)⟩,
   ⟨areaIndex (1,2,7),true,(150127/1000000)⟩, ⟨areaIndex (2,3,8),false,(278993/1000000)⟩, ⟨areaIndex (1,8,9),false,(290097/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(99483/200000)⟩, ⟨areaIndex (2,4,7),false,(41367/250000)⟩, ⟨areaIndex (7,8,9),false,(10079/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 70,[4, 160, 157],⟨areaIndex (4,7,8),false,(16147/62500)⟩⟩, .regular ⟨.polynomial 71,[37, 147, 15],⟨areaIndex (4,7,9),true,(217427/500000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 4, 2, 50, 134],⟨areaIndex (1,2,4),true,(458297/1000000)⟩⟩, .regular ⟨.polynomial 54,[0, 160, 4, 163, 7],⟨areaIndex (1,2,7),true,(86509/500000)⟩⟩,
   .regular ⟨.polynomial 12,[164, 7, 6, 161, 8],⟨areaIndex (2,7,9),true,(205417/1000000)⟩⟩, .regular ⟨.polynomial 15,[2, 49, 177, 27, 140],⟨areaIndex (1,4,8),true,(404313/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 158, 178, 8, 141],⟨areaIndex (1,4,9),true,(16747/25000)⟩⟩, .regular ⟨.polynomial 72,[4, 24, 175, 29, 12],⟨areaIndex (2,4,5),true,(15873/100000)⟩⟩,
   .regular ⟨.polynomial 57,[165, 24, 3, 23, 19],⟨areaIndex (2,3,7),true,(208751/1000000)⟩⟩, .regular ⟨.polynomial 73,[169, 23, 166, 7, 8],⟨areaIndex (2,7,9),true,(207059/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[11, 159, 180, 13, 17],⟨areaIndex (1,8,9),true,(8129/40000)⟩⟩, .regular ⟨.polynomial 75,[181, 157, 5, 160, 19],⟨areaIndex (3,4,8),true,(159429/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(159429/1000000)⟩, ⟨areaIndex (1,8,9),true,(8129/40000)⟩, ⟨areaIndex (2,7,9),true,(207059/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(208751/1000000)⟩, ⟨areaIndex (2,4,5),true,(15873/100000)⟩, ⟨areaIndex (1,4,9),true,(16747/25000)⟩,
   ⟨areaIndex (1,4,8),true,(404313/1000000)⟩, ⟨areaIndex (2,7,9),true,(205417/1000000)⟩, ⟨areaIndex (1,2,7),true,(86509/500000)⟩,
   ⟨areaIndex (1,2,4),true,(458297/1000000)⟩, ⟨areaIndex (4,7,9),true,(217427/500000)⟩, ⟨areaIndex (4,7,8),false,(16147/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 58,[34, 27, 169, 0, 11],⟨areaIndex (2,3,8),true,(220511/1000000)⟩⟩, .regular ⟨.polynomial 59,[0, 159, 35, 162, 33],⟨areaIndex (3,4,8),true,(94793/500000)⟩⟩,
   .regular ⟨.polynomial 23,[174, 3, 171, 7, 36, 181, 153],⟨areaIndex (4,7,8),true,(108367/500000)⟩⟩, .regular ⟨.polynomial 23,[175, 4, 172, 8, 37, 182, 14],⟨areaIndex (1,2,9),true,(90757/200000)⟩⟩,
   .regular ⟨.polynomial 76,[13, 165, 18, 186, 0, 2, 152],⟨areaIndex (2,3,8),true,(223843/1000000)⟩⟩, .regular ⟨.polynomial 77,[177, 150, 7],⟨areaIndex (4,7,9),false,(95739/200000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 33, 3],⟨areaIndex (3,4,7),true,(20603/40000)⟩⟩, .regular ⟨.polynomial 42,[1, 165, 33],⟨areaIndex (4,7,8),false,(245341/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[12],⟨areaIndex (2,3,4),false,(84127/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[160, 11, 188, 17, 191, 4, 170],⟨areaIndex (3,7,8),true,(23099/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23099/200000)⟩, ⟨areaIndex (2,3,4),false,(84127/100000)⟩, ⟨areaIndex (4,7,8),false,(245341/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(20603/40000)⟩, ⟨areaIndex (4,7,9),false,(95739/200000)⟩, ⟨areaIndex (2,3,8),true,(223843/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(90757/200000)⟩, ⟨areaIndex (4,7,8),true,(108367/500000)⟩, ⟨areaIndex (3,4,8),true,(94793/500000)⟩,
   ⟨areaIndex (2,3,8),true,(220511/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,3,4), 7,7,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,3,4),false,(84127/100000)⟩, ⟨areaIndex (3,4,7),true,(20603/40000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(208751/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(23099/200000)⟩,
   ⟨areaIndex (4,7,8),false,(245341/1000000)⟩]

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
  have hsub : zeroInputs.all (state12.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-286143101/168254000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmppStage0
