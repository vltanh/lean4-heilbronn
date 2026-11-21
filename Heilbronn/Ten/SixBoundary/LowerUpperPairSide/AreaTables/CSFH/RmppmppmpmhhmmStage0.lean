module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHHmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((192061/500000),(298083/500000)), ((75499/500000),(201211/500000)), ((103/160),(880703/1000000)), ((638401/1000000),(907/1000)), ((103/160),(880703/1000000)), ((196989/250000),(1)), ((220539/1000000),(533817/1000000)), ((129217/1000000),(170641/500000)), ((4369/8000),(787703/1000000)), ((266041/1000000),(28533/50000)), ((70551/200000),(270413/500000)), ((736401/1000000),(437097/500000)), ((405953/500000),(1)), ((127439/1000000),(453611/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) false, Bracket.fact (1,4,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (0,6,9) true,
   Bracket.fact (1,5,6) false, Bracket.fact (1,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(131987/250000)⟩, ⟨areaIndex (1,8,9),false,(143296148813/200000000000)⟩, ⟨areaIndex (1,5,9),false,(458748176889/500000000000)⟩,
   ⟨areaIndex (1,4,9),false,(49137886117/62500000000)⟩, ⟨areaIndex (1,4,8),false,(233888690257/500000000000)⟩, ⟨areaIndex (1,3,4),false,(33401789403/62500000000)⟩,
   ⟨areaIndex (1,2,9),false,(66200442951/200000000000)⟩, ⟨areaIndex (1,2,8),false,(63790373277/100000000000)⟩, ⟨areaIndex (1,2,5),false,(145941/200000)⟩,
   ⟨areaIndex (1,2,4),false,(145941/200000)⟩, ⟨areaIndex (1,2,3),false,(132368487/200000000)⟩, ⟨areaIndex (0,4,9),false,(841939488149/1000000000000)⟩,
   ⟨areaIndex (0,4,8),false,(107176918363/500000000000)⟩, ⟨areaIndex (0,2,4),false,(880703/1000000)⟩, ⟨areaIndex (0,1,9),false,(57464048011/100000000000)⟩,
   ⟨areaIndex (0,1,2),false,(43502531103/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(279/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(119297/1000000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(123338481611/500000000000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(8426013983/15625000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(15028840929/50000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(103/160)⟩, ⟨areaIndex (0,2,3),true,(87650257/160000000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(10633590117/31250000000)⟩,
   ⟨areaIndex (0,1,3),true,(211258810221/500000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (131987/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (143296148813/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (458748176889/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (49137886117/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (233888690257/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (33401789403/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (66200442951/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (63790373277/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (145941/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (145941/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (132368487/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (841939488149/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) true false
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (107176918363/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (57464048011/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (43502531103/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119297/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (123338481611/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (8426013983/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (15028840929/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (103/160) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (87650257/160000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10633590117/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (211258810221/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,2,4)]), ((1),[(1,6,7)]), ((1),[(2,6,7)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 2 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,8,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 8 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,1,2) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,9) 6

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,2,4,6,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,2,4,6,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,2,4,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,1,4,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,1,6,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,1,6,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,1,6,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨2,4,6,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨4,1,2,6,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨6,0,2,7,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨6,1,2,3,4⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨6,1,2,4,7⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨6,1,2,7,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨6,1,4,8,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨6,1,7,8,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨7,0,6,8,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨7,1,2,6,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨7,2,4,6,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨7,2,4,6,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨9,0,1,6,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨9,0,2,6,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨9,0,6,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 2 1 3 4 6

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 0 2 1 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 2 1 4 6 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 5 1 3 4 6

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 6 1 2 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 6 1 2 5 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 6 1 2 8 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 6 1 5 8 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 7 1 2 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 8 4 6 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 9 1 2 6 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 9 2 4 6 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 2 0 4 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 2 0 4 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 3 0 2 4 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 3 0 2 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 3 0 4 6 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 3 0 4 7 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 31],⟨areaIndex (2,6,7),false,(25971/200000)⟩⟩, .regular ⟨.polynomial 1,[32, 2],⟨areaIndex (6,7,9),false,(116631/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 53, 49],⟨areaIndex (1,2,6),false,(124513/500000)⟩⟩, .regular ⟨.polynomial 3,[8, 39, 36],⟨areaIndex (3,4,6),false,(348429/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 37, 34],⟨areaIndex (4,6,9),false,(600207/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 38, 58, 41, 10],⟨areaIndex (0,1,6),true,(132739/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 39, 45, 42, 11],⟨areaIndex (1,2,6),true,(169319/1000000)⟩⟩, .regular ⟨.polynomial 6,[47, 40, 46, 43, 4],⟨areaIndex (1,3,4),true,(363371/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 39, 46, 41, 5],⟨areaIndex (1,4,7),true,(293909/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 12, 46, 42, 48],⟨areaIndex (1,6,9),false,(5393/20000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 39, 16, 14, 13],⟨areaIndex (1,2,8),true,(415667/1000000)⟩⟩, .regular ⟨.polynomial 10,[59, 4, 58, 50, 26],⟨areaIndex (2,4,6),true,(398921/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(398921/1000000)⟩, ⟨areaIndex (1,2,8),true,(415667/1000000)⟩, ⟨areaIndex (1,6,9),false,(5393/20000)⟩,
   ⟨areaIndex (1,4,7),true,(293909/1000000)⟩, ⟨areaIndex (1,3,4),true,(363371/1000000)⟩, ⟨areaIndex (1,2,6),true,(169319/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(132739/1000000)⟩, ⟨areaIndex (4,6,9),false,(600207/1000000)⟩, ⟨areaIndex (3,4,6),false,(348429/1000000)⟩,
   ⟨areaIndex (1,2,6),false,(124513/500000)⟩, ⟨areaIndex (6,7,9),false,(116631/1000000)⟩, ⟨areaIndex (2,6,7),false,(25971/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[59, 1, 58, 5, 27],⟨areaIndex (2,6,8),true,(205851/1000000)⟩⟩, .regular ⟨.polynomial 12,[61, 36, 59, 37, 13],⟨areaIndex (0,2,7),true,(83173/500000)⟩⟩,
   .regular ⟨.polynomial 13,[53, 40, 51, 42, 24],⟨areaIndex (2,4,9),true,(114281/1000000)⟩⟩, .regular ⟨.polynomial 14,[54, 38, 4, 39, 15],⟨areaIndex (1,2,7),true,(195471/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 39, 0, 3, 15],⟨areaIndex (1,2,8),true,(431131/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 38, 54, 4, 24],⟨areaIndex (2,6,9),true,(52033/500000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 41, 42, 5, 17],⟨areaIndex (2,4,8),true,(433127/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 42, 43, 6, 19],⟨areaIndex (2,6,7),true,(26633/250000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 1, 63, 59, 33],⟨areaIndex (1,4,8),true,(24063/100000)⟩⟩, .regular ⟨.polynomial 19,[54, 2, 0, 9, 30],⟨areaIndex (4,6,8),true,(186751/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 40, 64, 4, 21],⟨areaIndex (0,6,9),true,(28227/200000)⟩⟩, .regular ⟨.polynomial 21,[59, 11, 56, 50, 19],⟨areaIndex (1,2,6),true,(36189/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(36189/200000)⟩, ⟨areaIndex (0,6,9),true,(28227/200000)⟩, ⟨areaIndex (4,6,8),true,(186751/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(24063/100000)⟩, ⟨areaIndex (2,6,7),true,(26633/250000)⟩, ⟨areaIndex (2,4,8),true,(433127/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(52033/500000)⟩, ⟨areaIndex (1,2,8),true,(431131/1000000)⟩, ⟨areaIndex (1,2,7),true,(195471/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(114281/1000000)⟩, ⟨areaIndex (0,2,7),true,(83173/500000)⟩, ⟨areaIndex (2,6,8),true,(205851/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[57, 4, 55, 12, 21],⟨areaIndex (4,6,7),true,(188763/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 43, 56, 7, 24],⟨areaIndex (1,6,9),true,(5103/25000)⟩⟩,
   .regular ⟨.polynomial 24,[59, 43, 0, 4, 21],⟨areaIndex (1,6,8),true,(5337/50000)⟩⟩, .regular ⟨.polynomial 25,[58, 44, 0, 45, 17],⟨areaIndex (6,7,8),true,(66519/500000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 44, 69, 0, 26],⟨areaIndex (0,7,8),true,(180239/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 47, 60, 51, 28],⟨areaIndex (1,7,9),true,(103299/500000)⟩⟩,
   .regular ⟨.polynomial 28,[54, 2, 53, 5, 29],⟨areaIndex (4,7,8),true,(57617/250000)⟩⟩, .regular ⟨.polynomial 29,[55, 49, 53, 6, 30],⟨areaIndex (4,7,9),true,(201793/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 51, 64, 53, 33],⟨areaIndex (2,5,8),true,(76009/500000)⟩⟩, .regular ⟨.polynomial 31,[47, 31, 74, 7, 3],⟨areaIndex (0,6,9),false,(116259/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 56, 75, 16, 32],⟨areaIndex (0,2,9),true,(195519/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 51, 76, 52, 33],⟨areaIndex (0,8,9),true,(33501/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(33501/100000)⟩, ⟨areaIndex (0,2,9),true,(195519/1000000)⟩, ⟨areaIndex (0,6,9),false,(116259/500000)⟩,
   ⟨areaIndex (2,5,8),true,(76009/500000)⟩, ⟨areaIndex (4,7,9),true,(201793/1000000)⟩, ⟨areaIndex (4,7,8),true,(57617/250000)⟩,
   ⟨areaIndex (1,7,9),true,(103299/500000)⟩, ⟨areaIndex (0,7,8),true,(180239/1000000)⟩, ⟨areaIndex (6,7,8),true,(66519/500000)⟩,
   ⟨areaIndex (1,6,8),true,(5337/50000)⟩, ⟨areaIndex (1,6,9),true,(5103/25000)⟩, ⟨areaIndex (4,6,7),true,(188763/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[32, 51, 69, 85, 72, 84, 83],⟨areaIndex (1,3,4),false,(10957/25000)⟩⟩, .regular ⟨.polynomial 34,[29, 84, 70, 86, 73, 85, 52],⟨areaIndex (3,4,6),true,(66483/200000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 85, 71, 87, 74, 86, 34],⟨areaIndex (0,1,2),true,(415031/1000000)⟩⟩, .regular ⟨.polynomial 34,[35, 54, 31, 86, 75, 87, 72],⟨areaIndex (0,2,3),false,(622723/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[36, 55, 32, 87, 73, 89, 76],⟨areaIndex (0,2,4),false,(718659/1000000)⟩⟩, .regular ⟨.polynomial 35,[44, 1, 33, 6, 61, 2, 89],⟨areaIndex (1,3,9),false,(295103/500000)⟩⟩,
   .regular ⟨.polynomial 36,[75, 28, 73, 90, 33, 89, 57],⟨areaIndex (4,6,7),true,(118007/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 95, 76, 88, 79, 87, 6],⟨areaIndex (0,5,6),true,(188939/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[83, 0, 69, 38, 78, 91, 52],⟨areaIndex (0,4,6),true,(187333/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 39, 77, 92, 28, 1, 53],⟨areaIndex (0,6,8),true,(85361/500000)⟩⟩,
   .regular ⟨.polynomial 40,[67, 40, 75, 93, 83, 0, 12],⟨areaIndex (1,2,8),true,(31571/62500)⟩⟩, .regular ⟨.polynomial 40,[68, 41, 76, 94, 84, 1, 54],⟨areaIndex (0,6,9),true,(184123/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(184123/1000000)⟩, ⟨areaIndex (1,2,8),true,(31571/62500)⟩, ⟨areaIndex (0,6,8),true,(85361/500000)⟩,
   ⟨areaIndex (0,4,6),true,(187333/500000)⟩, ⟨areaIndex (0,5,6),true,(188939/1000000)⟩, ⟨areaIndex (4,6,7),true,(118007/500000)⟩,
   ⟨areaIndex (1,3,9),false,(295103/500000)⟩, ⟨areaIndex (0,2,4),false,(718659/1000000)⟩, ⟨areaIndex (0,2,3),false,(622723/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(415031/1000000)⟩, ⟨areaIndex (3,4,6),true,(66483/200000)⟩, ⟨areaIndex (1,3,4),false,(10957/25000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 41,[80, 0, 67, 42, 77, 4, 50],⟨areaIndex (0,6,8),true,(12867/62500)⟩⟩, .regular ⟨.polynomial 42,[2, 90, 70, 99, 86, 20, 50],⟨areaIndex (0,2,7),true,(39521/200000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 14, 68, 93, 18, 1, 45],⟨areaIndex (0,7,8),true,(107679/500000)⟩⟩, .regular ⟨.polynomial 44,[50, 65, 27, 92, 82, 16, 3],⟨areaIndex (1,2,7),false,(107561/500000)⟩⟩,
   .regular ⟨.polynomial 45,[51, 63, 40, 93, 76, 4, 9],⟨areaIndex (0,2,9),false,(233491/1000000)⟩⟩, .regular ⟨.polynomial 46,[22, 14, 2, 92, 65, 1, 60],⟨areaIndex (0,4,7),true,(62391/200000)⟩⟩,
   .regular ⟨.polynomial 47,[65, 2, 22, 15, 95, 93, 91],⟨areaIndex (0,4,7),false,(352983/1000000)⟩⟩, .regular ⟨.polynomial 47,[1, 92, 23, 16, 96, 94, 3],⟨areaIndex (0,4,9),true,(412101/500000)⟩⟩,
   .regular ⟨.polynomial 48,[104, 91, 80, 110, 6, 48, 1],⟨areaIndex (1,2,3),true,(121087/250000)⟩⟩, .regular ⟨.polynomial 49,[42, 111, 1, 0, 4, 20, 16],⟨areaIndex (1,3,9),true,(30017/62500)⟩⟩,
   .regular ⟨.polynomial 50,[13, 0, 10, 50, 2, 94, 53],⟨areaIndex (0,1,3),true,(16843/31250)⟩⟩, .regular ⟨.polynomial 51,[27, 0, 100, 51, 3, 94, 17],⟨areaIndex (0,4,7),true,(74281/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(74281/200000)⟩, ⟨areaIndex (0,1,3),true,(16843/31250)⟩, ⟨areaIndex (1,3,9),true,(30017/62500)⟩,
   ⟨areaIndex (1,2,3),true,(121087/250000)⟩, ⟨areaIndex (0,4,9),true,(412101/500000)⟩, ⟨areaIndex (0,4,7),false,(352983/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(62391/200000)⟩, ⟨areaIndex (0,2,9),false,(233491/1000000)⟩, ⟨areaIndex (1,2,7),false,(107561/500000)⟩,
   ⟨areaIndex (0,7,8),true,(107679/500000)⟩, ⟨areaIndex (0,2,7),true,(39521/200000)⟩, ⟨areaIndex (0,6,8),true,(12867/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (0,4,7)) (low := (74281/200000))
    (high := (352983/1000000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmmStage0
