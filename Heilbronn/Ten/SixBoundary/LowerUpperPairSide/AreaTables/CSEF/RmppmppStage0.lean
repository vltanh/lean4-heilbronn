module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((100411/500000),(104701/200000)), ((145433/1000000),(18341/62500)), ((93/250),(869359/1000000)), ((108827/250000),(209981/250000)), ((145433/1000000),(18341/62500)), ((258803/500000),(209981/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((446847/1000000),(720909/1000000)), ((112979/500000),(543153/1000000)), ((320843/1000000),(69809/100000)), ((552709/1000000),(431229/500000)), ((741601/1000000),(1)), ((25683/200000),(672723/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(70353110017/125000000000)⟩, ⟨areaIndex (3,4,5),false,(15829526309/31250000000)⟩, ⟨areaIndex (2,8,9),false,(576038114511/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(194431307/250000000)⟩, ⟨areaIndex (2,4,9),false,(780416831941/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(146147904017/250000000000)⟩,
   ⟨areaIndex (2,3,4),false,(204574765227/250000000000)⟩, ⟨areaIndex (1,4,9),false,(854567/1000000)⟩, ⟨areaIndex (1,4,5),false,(18341/62500)⟩,
   ⟨areaIndex (1,3,8),false,(330335384703/500000000000)⟩, ⟨areaIndex (1,3,4),false,(854567/1000000)⟩, ⟨areaIndex (0,3,4),false,(382537998781/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(326614505631/500000000000)⟩, ⟨areaIndex (0,1,9),false,(17727934919/31250000000)⟩, ⟨areaIndex (0,1,4),false,(18341/62500)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(45425234773/250000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(153391/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(145433/1000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(15420473691/31250000000)⟩, ⟨areaIndex (1,3,4),true,(44159/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(207154537777/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(50678208533/200000000000)⟩,
   ⟨areaIndex (0,1,7),true,(46696156061/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(145433/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (70353110017/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (15829526309/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (576038114511/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (194431307/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (780416831941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (146147904017/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (204574765227/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (854567/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (18341/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (330335384703/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (854567/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (382537998781/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (326614505631/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (17727934919/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (18341/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (45425234773/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,7) false true
      [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1])] (153391/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (145433/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (15420473691/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (44159/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (207154537777/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (50678208533/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (46696156061/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (145433/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 2 4 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 2 7 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 7 2 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 0 1 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 1 3 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 3 5 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 7 1 3 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 8 1 4 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 9 1 3 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 5 0 1 7 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 5 4 7 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 7 1 2 4 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 8 0 1 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 8 0 1 7 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 1 2 4 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 0 1 4 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 3 4 5 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (3,4,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,4,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,5,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (4,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (1,5,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,3,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,4,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,4,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,5,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (3,4,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,4,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (4,7,9) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨9,2,3,5,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 1 2 4 7 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 4 0 3 7 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 7 0 1 4 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 7 1 4 5 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 3 5 1 2 4 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 3 8 0 2 4 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 8 9 0 2 4 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,4,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,5,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,3,4,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (2,4,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,5,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((1),[(4,5,9),(4,7,9)]), ((-1023/1000),[(4,5,9)]), ((1023/1000),[(4,5,7)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms76 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation77 : Relation := .fan (0,1,3) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,4,9) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (1,3,8) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (4,5,9) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 2 7 1 5 8 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 3 7 0 1 4 5

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (0,1,3,4)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (0,1,3,7)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,1,4,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (0,2,7,9)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (1,4,7,9)

def clause95 : Clause := [(relation95.index facts true).getD []]

def terms96 : SignedPoly := [((1),[(0,1,3),(1,3,8)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,8)])]

def clause96 : Clause := [(terms96.index facts).getD []]

theorem clause96_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause96).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms96 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 3) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms96,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation97 : Relation := .fan (0,3,4) 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .fan (1,4,9) 7

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 0 9 2 3 5 8

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 2 7 0 1 8 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 3 5 0 2 8 9

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (2,4,5,9)

def clause108 : Clause := [(relation108.index facts true).getD []]

def terms109 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause109 : Clause := [(terms109.index facts).getD []]

theorem clause109_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause109).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms109 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms109,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation110 : Relation := .fan (0,2,9) 7

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .fan (2,3,4) 8

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .six 0 9 2 3 4 5

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .six 1 4 2 3 5 9

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 2 8 0 1 4 9

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 2 8 0 3 7 9

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 2 8 1 3 7 9

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 2 8 1 4 5 9

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .six 2 8 3 5 7 9

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .six 8 9 0 1 2 4

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .affine (2,3,5,7)

def clause123 : Clause := [(relation123.index facts true).getD []]

def terms124 : SignedPoly := [((-1),[(2,3,4),(2,4,9)]), ((-897/1000),[(2,3,4)]), ((897/1000),[(3,4,9)])]

def clause124 : Clause := [(terms124.index facts).getD []]

theorem clause124_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause124).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms124 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 4) (b := 2) (c := 9) (d := 3) (sg := true) (ps := [7, 8]) (i := 2) (by decide +kernel)
  norm_num [terms124,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation125 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .plucker ⟨4,2,3,7,9⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hs,
   clause76_holds S hs,
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   clause96_holds S hs,
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   clause109_holds S hs,
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   clause124_holds S hs,
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[51, 47, 36],⟨areaIndex (0,1,9),true,(8731/31250)⟩⟩, .regular ⟨.polynomial 1,[11, 42, 39],⟨areaIndex (3,4,7),false,(38011/62500)⟩⟩,
   .regular ⟨.polynomial 2,[56, 51, 54, 52, 16],⟨areaIndex (0,2,5),true,(4391/40000)⟩⟩, .regular ⟨.polynomial 3,[57, 40, 56, 47, 16],⟨areaIndex (1,2,4),true,(137613/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 37, 48, 39, 8],⟨areaIndex (1,2,3),true,(991/10000)⟩⟩, .regular ⟨.polynomial 5,[40, 34, 39, 36, 10],⟨areaIndex (2,4,7),true,(313/2500)⟩⟩,
   .regular ⟨.polynomial 6,[40, 36, 39, 0, 12],⟨areaIndex (2,7,9),true,(46551/500000)⟩⟩, .regular ⟨.polynomial 7,[38, 0, 37, 36, 9],⟨areaIndex (2,4,7),true,(5083/40000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 35, 49, 43, 18],⟨areaIndex (2,3,7),true,(2697/25000)⟩⟩, .regular ⟨.polynomial 9,[62, 28, 58, 46, 17],⟨areaIndex (0,4,9),true,(179103/500000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 26, 0, 28, 10],⟨areaIndex (0,4,8),true,(46709/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 28, 48, 3, 15],⟨areaIndex (1,4,7),true,(811/5000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(811/5000)⟩, ⟨areaIndex (0,4,8),true,(46709/500000)⟩, ⟨areaIndex (0,4,9),true,(179103/500000)⟩,
   ⟨areaIndex (2,3,7),true,(2697/25000)⟩, ⟨areaIndex (2,4,7),true,(5083/40000)⟩, ⟨areaIndex (2,7,9),true,(46551/500000)⟩,
   ⟨areaIndex (2,4,7),true,(313/2500)⟩, ⟨areaIndex (1,2,3),true,(991/10000)⟩, ⟨areaIndex (1,2,4),true,(137613/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4391/40000)⟩, ⟨areaIndex (3,4,7),false,(38011/62500)⟩, ⟨areaIndex (0,1,9),true,(8731/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 28, 49, 30, 12],⟨areaIndex (1,4,8),true,(35369/250000)⟩⟩, .regular ⟨.polynomial 13,[48, 31, 5, 39, 11],⟨areaIndex (2,4,8),true,(25111/200000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 30, 0, 39, 18],⟨areaIndex (3,4,8),true,(97663/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 31, 45, 33, 15],⟨areaIndex (2,4,8),true,(16959/125000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 44, 65, 58, 24],⟨areaIndex (0,3,5),true,(244801/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 42, 54, 50, 21],⟨areaIndex (1,3,9),true,(11723/125000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 13, 47, 61, 2, 59, 27],⟨areaIndex (2,4,7),true,(26501/200000)⟩⟩, .regular ⟨.polynomial 19,[0, 1, 36, 14, 49, 60, 29],⟨areaIndex (2,7,9),true,(122421/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 57, 35, 16, 0, 7, 22],⟨areaIndex (1,4,7),true,(20541/125000)⟩⟩, .regular ⟨.polynomial 21,[46, 67, 51, 62, 54, 0, 27],⟨areaIndex (1,7,9),true,(54059/500000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 72, 69, 18, 21, 3, 26],⟨areaIndex (0,1,7),true,(4947/50000)⟩⟩, .regular ⟨.polynomial 23,[64, 53, 45, 19, 5, 4, 29],⟨areaIndex (1,7,9),true,(109699/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(109699/1000000)⟩, ⟨areaIndex (0,1,7),true,(4947/50000)⟩, ⟨areaIndex (1,7,9),true,(54059/500000)⟩,
   ⟨areaIndex (1,4,7),true,(20541/125000)⟩, ⟨areaIndex (2,7,9),true,(122421/1000000)⟩, ⟨areaIndex (2,4,7),true,(26501/200000)⟩,
   ⟨areaIndex (1,3,9),true,(11723/125000)⟩, ⟨areaIndex (0,3,5),true,(244801/1000000)⟩, ⟨areaIndex (2,4,8),true,(16959/125000)⟩,
   ⟨areaIndex (3,4,8),true,(97663/1000000)⟩, ⟨areaIndex (2,4,8),true,(25111/200000)⟩, ⟨areaIndex (1,4,8),true,(35369/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48, 54, 45, 56, 47, 8, 30],⟨areaIndex (5,8,9),true,(57471/500000)⟩⟩, .regular ⟨.polynomial 25,[53, 71, 64, 16, 67, 6, 35],⟨areaIndex (2,5,7),true,(62617/500000)⟩⟩,
   .regular ⟨.polynomial 26,[43, 71, 2, 10, 63, 55, 28],⟨areaIndex (1,4,7),true,(7317/40000)⟩⟩, .regular ⟨.polynomial 27,[54, 71, 0, 60, 68, 57, 37],⟨areaIndex (2,7,9),true,(25159/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 51, 4, 11, 75, 70, 41],⟨areaIndex (3,5,7),true,(36113/250000)⟩⟩, .regular ⟨.polynomial 29,[47, 52, 45, 0, 46, 53, 30],⟨areaIndex (7,8,9),true,(47409/500000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 52, 60, 71, 74, 57, 37],⟨areaIndex (2,3,7),true,(3777/31250)⟩⟩, .regular ⟨.polynomial 31,[84, 55, 80, 71, 83, 16, 39],⟨areaIndex (0,3,8),true,(82729/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 53, 8, 0, 79, 72, 45],⟨areaIndex (3,7,8),true,(93953/1000000)⟩⟩, .regular ⟨.polynomial 33,[29, 3, 70, 62, 77, 51, 37],⟨areaIndex (1,7,8),true,(13813/125000)⟩⟩,
   .regular ⟨.polynomial 34,[73, 81, 83, 10, 86, 51, 48],⟨areaIndex (5,7,9),true,(169273/1000000)⟩⟩, .regular ⟨.polynomial 35,[55, 57, 59, 52, 20, 0, 36],⟨areaIndex (7,8,9),true,(50467/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(50467/500000)⟩, ⟨areaIndex (5,7,9),true,(169273/1000000)⟩, ⟨areaIndex (1,7,8),true,(13813/125000)⟩,
   ⟨areaIndex (3,7,8),true,(93953/1000000)⟩, ⟨areaIndex (0,3,8),true,(82729/500000)⟩, ⟨areaIndex (2,3,7),true,(3777/31250)⟩,
   ⟨areaIndex (7,8,9),true,(47409/500000)⟩, ⟨areaIndex (3,5,7),true,(36113/250000)⟩, ⟨areaIndex (2,7,9),true,(25159/200000)⟩,
   ⟨areaIndex (1,4,7),true,(7317/40000)⟩, ⟨areaIndex (2,5,7),true,(62617/500000)⟩, ⟨areaIndex (5,8,9),true,(57471/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[13, 83, 12],⟨areaIndex (0,1,9),true,(301639/1000000)⟩⟩, .regular ⟨.polynomial 37,[78, 3, 4],⟨areaIndex (1,3,8),true,(297457/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 7, 19],⟨areaIndex (3,4,7),false,(564931/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 68, 6],⟨areaIndex (2,3,8),true,(307817/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 44, 56],⟨areaIndex (2,8,9),false,(110349/200000)⟩⟩, .regular ⟨.polynomial 41,[70, 13, 5],⟨areaIndex (2,8,9),true,(319729/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 66, 62],⟨areaIndex (3,4,5),true,(283663/1000000)⟩⟩, .regular ⟨.polynomial 43,[28, 10, 61],⟨areaIndex (3,4,7),true,(35577/125000)⟩⟩,
   .regular ⟨.polynomial 44,[64, 60, 19],⟨areaIndex (4,5,9),true,(150471/500000)⟩⟩, .regular ⟨.polynomial 45,[63, 61, 9],⟨areaIndex (4,7,9),true,(143467/500000)⟩⟩,
   .regular ⟨.polynomial 46,[41],⟨areaIndex (1,2,5),true,(991/10000)⟩⟩, .regular ⟨.polynomial 47,[4],⟨areaIndex (2,3,5),false,(716337/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(716337/1000000)⟩, ⟨areaIndex (1,2,5),true,(991/10000)⟩, ⟨areaIndex (4,7,9),true,(143467/500000)⟩,
   ⟨areaIndex (4,5,9),true,(150471/500000)⟩, ⟨areaIndex (3,4,7),true,(35577/125000)⟩, ⟨areaIndex (3,4,5),true,(283663/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(319729/1000000)⟩, ⟨areaIndex (2,8,9),false,(110349/200000)⟩, ⟨areaIndex (2,3,8),true,(307817/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(564931/1000000)⟩, ⟨areaIndex (1,3,8),true,(297457/1000000)⟩, ⟨areaIndex (0,1,9),true,(301639/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[83],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[62, 25, 96, 26, 17, 11, 70],⟨areaIndex (3,7,8),true,(140529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[61, 35, 39, 18, 97, 72, 4],⟨areaIndex (7,8,9),true,(6747/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[61, 7, 24, 92, 95, 84, 81],⟨areaIndex (2,7,9),true,(31681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[58, 37, 36, 12, 5, 94, 91],⟨areaIndex (1,5,8),true,(22739/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[58, 3, 82, 22, 6, 95, 0],⟨areaIndex (1,5,7),true,(178957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[59, 4, 83, 23, 89, 38],⟨areaIndex (2,4,7),true,(27691/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[59, 9, 3, 0, 59],⟨areaIndex (4,7,9),false,(483557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[60, 72, 14, 40, 110, 109, 19],⟨areaIndex (0,1,8),true,(4711/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[61, 73, 15, 41, 92, 82],⟨areaIndex (3,4,8),true,(98869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[17, 7, 6, 87, 112, 1, 21],⟨areaIndex (0,1,7),true,(144747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[18, 8, 7, 88, 55, 46, 96],⟨areaIndex (1,4,7),true,(29063/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(29063/125000)⟩, ⟨areaIndex (0,1,7),true,(144747/1000000)⟩, ⟨areaIndex (3,4,8),true,(98869/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4711/31250)⟩, ⟨areaIndex (4,7,9),false,(483557/1000000)⟩, ⟨areaIndex (2,4,7),true,(27691/200000)⟩,
   ⟨areaIndex (1,5,7),true,(178957/1000000)⟩, ⟨areaIndex (1,5,8),true,(22739/125000)⟩, ⟨areaIndex (2,7,9),true,(31681/200000)⟩,
   ⟨areaIndex (7,8,9),true,(6747/50000)⟩, ⟨areaIndex (3,7,8),true,(140529/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[19, 9, 8, 89, 44, 90],⟨areaIndex (2,4,7),true,(155929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[62, 81, 85, 3, 83, 15, 26],⟨areaIndex (7,8,9),true,(35873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[23, 80, 12, 4, 104, 101, 8],⟨areaIndex (1,5,8),true,(13037/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[7, 1, 79, 81, 2, 93],⟨areaIndex (2,4,8),true,(81731/500000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 82],⟨areaIndex (1,4,9),true,(355177/500000)⟩⟩, .regular ⟨.polynomial 0,[6, 112, 41],⟨areaIndex (0,1,9),true,(173723/500000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 42, 31],⟨areaIndex (1,5,9),true,(457929/1000000)⟩⟩, .regular ⟨.polynomial 51,[36, 96, 17],⟨areaIndex (2,3,8),true,(354393/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[72, 7, 16],⟨areaIndex (4,7,9),false,(466083/1000000)⟩⟩, .regular ⟨.polynomial 53,[73, 5, 85],⟨areaIndex (2,8,9),false,(104791/200000)⟩⟩,
   .regular ⟨.polynomial 54,[44, 18, 35],⟨areaIndex (2,5,9),true,(28307/62500)⟩⟩, .regular ⟨.polynomial 55,[100, 19, 9],⟨areaIndex (2,8,9),true,(394897/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(394897/1000000)⟩, ⟨areaIndex (2,5,9),true,(28307/62500)⟩, ⟨areaIndex (2,8,9),false,(104791/200000)⟩,
   ⟨areaIndex (4,7,9),false,(466083/1000000)⟩, ⟨areaIndex (2,3,8),true,(354393/1000000)⟩, ⟨areaIndex (1,5,9),true,(457929/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(173723/500000)⟩, ⟨areaIndex (1,4,9),true,(355177/500000)⟩, ⟨areaIndex (2,4,8),true,(81731/500000)⟩,
   ⟨areaIndex (1,5,8),true,(13037/62500)⟩, ⟨areaIndex (7,8,9),true,(35873/250000)⟩, ⟨areaIndex (2,4,7),true,(155929/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 56,[14, 96, 92],⟨areaIndex (3,4,5),true,(284869/1000000)⟩⟩, .regular ⟨.polynomial 57,[15, 23, 91],⟨areaIndex (3,4,7),true,(166199/500000)⟩⟩,
   .regular ⟨.polynomial 58,[92, 90, 12],⟨areaIndex (4,7,9),true,(82373/250000)⟩⟩, .regular ⟨.polynomial 3,[129, 10, 128, 119, 88],⟨areaIndex (1,2,4),true,(70147/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 109, 120, 111, 80],⟨areaIndex (1,2,3),true,(4971/50000)⟩⟩, .regular ⟨.polynomial 7,[13, 25, 107, 106, 7],⟨areaIndex (2,4,7),true,(172601/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[128, 33, 127, 108, 29],⟨areaIndex (0,4,9),true,(115031/250000)⟩⟩, .regular ⟨.polynomial 60,[129, 4, 0, 1, 83],⟨areaIndex (0,4,7),true,(41749/200000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 96, 1, 98, 11],⟨areaIndex (0,4,8),true,(66731/500000)⟩⟩, .regular ⟨.polynomial 12,[21, 97, 16, 99, 12],⟨areaIndex (1,4,8),true,(188133/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[117, 98, 18, 107, 86],⟨areaIndex (3,4,8),true,(102181/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 99, 113, 101, 14],⟨areaIndex (2,4,8),true,(172917/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(172917/1000000)⟩, ⟨areaIndex (3,4,8),true,(102181/1000000)⟩, ⟨areaIndex (1,4,8),true,(188133/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(66731/500000)⟩, ⟨areaIndex (0,4,7),true,(41749/200000)⟩, ⟨areaIndex (0,4,9),true,(115031/250000)⟩,
   ⟨areaIndex (2,4,7),true,(172601/1000000)⟩, ⟨areaIndex (1,2,3),true,(4971/50000)⟩, ⟨areaIndex (1,2,4),true,(70147/500000)⟩,
   ⟨areaIndex (4,7,9),true,(82373/250000)⟩, ⟨areaIndex (3,4,7),true,(166199/500000)⟩, ⟨areaIndex (3,4,5),true,(284869/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 61,[5, 106, 131, 109, 15],⟨areaIndex (0,3,9),true,(110367/1000000)⟩⟩, .regular ⟨.polynomial 17,[129, 110, 20, 118, 89],⟨areaIndex (1,3,9),true,(95733/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[119, 61, 15, 107, 16],⟨areaIndex (3,5,9),true,(100791/1000000)⟩⟩, .regular ⟨.polynomial 63,[9, 21, 12, 141, 35, 140, 91],⟨areaIndex (0,1,7),true,(72813/500000)⟩⟩,
   .regular ⟨.polynomial 21,[113, 134, 118, 129, 121, 28, 94],⟨areaIndex (1,7,9),true,(115867/1000000)⟩⟩, .regular ⟨.polynomial 64,[111, 139, 136, 124, 4, 11, 93],⟨areaIndex (0,3,7),true,(137307/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[114, 120, 111, 122, 3, 6, 96],⟨areaIndex (5,8,9),true,(60411/500000)⟩⟩, .regular ⟨.polynomial 65,[144, 39, 12, 137, 25, 13, 98],⟨areaIndex (0,2,7),true,(147207/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[131, 40, 47, 138, 25, 14, 99],⟨areaIndex (2,5,7),true,(76099/500000)⟩⟩, .regular ⟨.polynomial 67,[100, 45, 17, 6, 137, 20, 123],⟨areaIndex (1,3,5),false,(823523/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 116, 124, 135, 138, 20, 101],⟨areaIndex (2,3,7),true,(126967/1000000)⟩⟩, .regular ⟨.polynomial 68,[145, 119, 144, 27, 92, 12, 46],⟨areaIndex (0,3,8),true,(1771/8000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(1771/8000)⟩, ⟨areaIndex (2,3,7),true,(126967/1000000)⟩, ⟨areaIndex (1,3,5),false,(823523/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(76099/500000)⟩, ⟨areaIndex (0,2,7),true,(147207/1000000)⟩, ⟨areaIndex (5,8,9),true,(60411/500000)⟩,
   ⟨areaIndex (0,3,7),true,(137307/1000000)⟩, ⟨areaIndex (1,7,9),true,(115867/1000000)⟩, ⟨areaIndex (0,1,7),true,(72813/500000)⟩,
   ⟨areaIndex (3,5,9),true,(100791/1000000)⟩, ⟨areaIndex (1,3,9),true,(95733/1000000)⟩, ⟨areaIndex (0,3,9),true,(110367/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[20, 34, 31, 125, 140, 114, 100],⟨areaIndex (1,7,8),true,(15191/125000)⟩⟩, .regular ⟨.polynomial 34,[136, 144, 146, 8, 149, 22, 111],⟨areaIndex (5,7,9),true,(187229/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[148, 7, 147, 26, 95, 114, 49],⟨areaIndex (0,8,9),true,(25343/100000)⟩⟩, .regular ⟨.polynomial 36,[11, 146, 10],⟨areaIndex (0,1,9),true,(354493/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[19, 1, 116],⟨areaIndex (0,4,9),true,(119973/250000)⟩⟩, .regular ⟨.polynomial 71,[47, 12, 3],⟨areaIndex (1,5,9),true,(482053/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[108, 18, 19],⟨areaIndex (2,3,8),false,(271601/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 132, 53],⟨areaIndex (2,3,8),true,(22531/62500)⟩⟩,
   .regular ⟨.polynomial 73,[26, 108, 52],⟨areaIndex (4,7,9),false,(449411/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 109, 121],⟨areaIndex (2,8,9),false,(1029/2000)⟩⟩,
   .regular ⟨.polynomial 74,[13, 54, 8],⟨areaIndex (2,5,9),true,(62229/125000)⟩⟩, .regular ⟨.polynomial 42,[24, 131, 127],⟨areaIndex (3,4,5),true,(288181/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(288181/1000000)⟩, ⟨areaIndex (2,5,9),true,(62229/125000)⟩, ⟨areaIndex (2,8,9),false,(1029/2000)⟩,
   ⟨areaIndex (4,7,9),false,(449411/1000000)⟩, ⟨areaIndex (2,3,8),true,(22531/62500)⟩, ⟨areaIndex (2,3,8),false,(271601/500000)⟩,
   ⟨areaIndex (1,5,9),true,(482053/1000000)⟩, ⟨areaIndex (0,4,9),true,(119973/250000)⟩, ⟨areaIndex (0,1,9),true,(354493/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(25343/100000)⟩, ⟨areaIndex (5,7,9),true,(187229/1000000)⟩, ⟨areaIndex (1,7,8),true,(15191/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[128, 124, 17],⟨areaIndex (4,5,9),true,(153411/500000)⟩⟩, .support 75 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [0, 4] ⟨areaIndex (4,5,7),true,(2688/15625)⟩,
   .regular ⟨.polynomial 46,[33],⟨areaIndex (1,2,5),true,(4971/50000)⟩⟩, .regular ⟨.polynomial 47,[3],⟨areaIndex (2,3,5),false,(711819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[124, 60, 159, 20, 16, 8, 133],⟨areaIndex (3,7,8),true,(162213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[124, 30, 32, 17, 160, 135, 38],⟨areaIndex (7,8,9),true,(161429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[11, 1, 143, 19, 2, 138],⟨areaIndex (3,5,7),false,(200917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[119, 131, 43, 31, 169, 168, 15],⟨areaIndex (0,1,8),true,(17747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[120, 132, 44, 32, 166, 15],⟨areaIndex (0,4,8),true,(5461/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[121, 133, 45, 33, 40, 127, 31],⟨areaIndex (1,3,8),false,(265163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[122, 134, 46, 34, 162, 125],⟨areaIndex (1,8,9),false,(276151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[123, 135, 47, 35, 125, 152],⟨areaIndex (2,3,8),false,(518869/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(518869/1000000)⟩, ⟨areaIndex (1,8,9),false,(276151/500000)⟩, ⟨areaIndex (1,3,8),false,(265163/500000)⟩,
   ⟨areaIndex (0,4,8),true,(5461/40000)⟩, ⟨areaIndex (0,1,8),true,(17747/100000)⟩, ⟨areaIndex (3,5,7),false,(200917/500000)⟩,
   ⟨areaIndex (7,8,9),true,(161429/1000000)⟩, ⟨areaIndex (3,7,8),true,(162213/1000000)⟩, ⟨areaIndex (2,3,5),false,(711819/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(4971/50000)⟩, ⟨areaIndex (4,5,7),true,(2688/15625)⟩, ⟨areaIndex (4,5,9),true,(153411/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[124, 136, 48, 36, 152, 13],⟨areaIndex (2,5,8),true,(101123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[125, 137, 49, 37, 156, 146],⟨areaIndex (3,4,8),true,(103307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[16, 8, 70, 151, 176, 6, 22],⟨areaIndex (0,1,7),true,(166273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[17, 9, 71, 152, 173, 6, 22],⟨areaIndex (0,4,7),true,(235259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,3, true⟩,[18, 10, 72, 153, 47, 6, 38],⟨areaIndex (1,3,7),false,(219573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[19, 11, 73, 154, 49, 43, 60],⟨areaIndex (1,4,7),true,(51613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[20, 12, 74, 155, 15, 63, 24],⟨areaIndex (1,5,7),true,(50549/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[21, 13, 75, 156, 7, 160],⟨areaIndex (2,3,7),false,(245469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[22, 14, 76, 157, 44, 158],⟨areaIndex (2,4,7),true,(178683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[23, 15, 77, 158, 8, 22],⟨areaIndex (2,5,7),true,(76127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, false⟩,[24, 16, 78, 159, 133, 39],⟨areaIndex (5,7,9),false,(721/2000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,3, true⟩,[26, 17, 147, 149, 142, 41, 46],⟨areaIndex (0,3,8),false,(198589/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(198589/500000)⟩, ⟨areaIndex (5,7,9),false,(721/2000)⟩, ⟨areaIndex (2,5,7),true,(76127/500000)⟩,
   ⟨areaIndex (2,4,7),true,(178683/1000000)⟩, ⟨areaIndex (2,3,7),false,(245469/1000000)⟩, ⟨areaIndex (1,5,7),true,(50549/250000)⟩,
   ⟨areaIndex (1,4,7),true,(51613/200000)⟩, ⟨areaIndex (1,3,7),false,(219573/1000000)⟩, ⟨areaIndex (0,4,7),true,(235259/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(166273/1000000)⟩, ⟨areaIndex (3,4,8),true,(103307/1000000)⟩, ⟨areaIndex (2,5,8),true,(101123/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[27, 18, 148, 150, 8, 31],⟨areaIndex (0,4,8),true,(147991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,3, true⟩,[28, 19, 149, 151, 143, 8, 47],⟨areaIndex (1,3,8),false,(526511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[29, 20, 150, 152, 173, 7, 32],⟨areaIndex (1,5,8),true,(113419/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,3, true⟩,[30, 21, 151, 153, 141, 7, 168],⟨areaIndex (2,3,8),false,(255589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[31, 22, 152, 154, 7, 166],⟨areaIndex (2,4,8),true,(18059/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[32, 23, 153, 155, 27, 28],⟨areaIndex (4,5,8),true,(24773/250000)⟩⟩,
   .regular ⟨.polynomial 76,[41, 156],⟨areaIndex (1,3,4),true,(360689/500000)⟩⟩, .regular ⟨.polynomial 49,[42, 157],⟨areaIndex (1,4,9),true,(360689/500000)⟩⟩,
   .regular ⟨.polynomial 77,[17, 50, 181],⟨areaIndex (0,1,3),true,(19829/50000)⟩⟩, .regular ⟨.polynomial 0,[18, 188, 52],⟨areaIndex (0,1,9),true,(18757/50000)⟩⟩,
   .regular ⟨.polynomial 78,[9, 43, 158],⟨areaIndex (0,4,9),true,(494421/1000000)⟩⟩, .regular ⟨.polynomial 79,[184, 46, 30],⟨areaIndex (1,3,8),true,(376741/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(376741/1000000)⟩, ⟨areaIndex (0,4,9),true,(494421/1000000)⟩, ⟨areaIndex (0,1,9),true,(18757/50000)⟩,
   ⟨areaIndex (0,1,3),true,(19829/50000)⟩, ⟨areaIndex (1,4,9),true,(360689/500000)⟩, ⟨areaIndex (1,3,4),true,(360689/500000)⟩,
   ⟨areaIndex (4,5,8),true,(24773/250000)⟩, ⟨areaIndex (2,4,8),true,(18059/100000)⟩, ⟨areaIndex (2,3,8),false,(255589/500000)⟩,
   ⟨areaIndex (1,5,8),true,(113419/500000)⟩, ⟨areaIndex (1,3,8),false,(526511/1000000)⟩, ⟨areaIndex (0,4,8),true,(147991/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[17, 55, 46],⟨areaIndex (1,5,9),true,(126323/250000)⟩⟩, .regular ⟨.polynomial 51,[50, 174, 32],⟨areaIndex (2,3,8),true,(19109/50000)⟩⟩,
   .regular ⟨.polynomial 52,[150, 17, 94],⟨areaIndex (4,7,9),false,(443329/1000000)⟩⟩, .regular ⟨.polynomial 53,[151, 10, 163],⟨areaIndex (2,8,9),false,(506827/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 96, 50],⟨areaIndex (2,5,9),true,(15559/31250)⟩⟩, .regular ⟨.polynomial 55,[178, 97, 35],⟨areaIndex (2,8,9),true,(206417/500000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 179, 98],⟨areaIndex (7,8,9),false,(127711/500000)⟩⟩, .regular ⟨.polynomial 56,[29, 175, 13],⟨areaIndex (3,4,5),true,(295399/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[30, 39, 170],⟨areaIndex (3,4,7),true,(8963/25000)⟩⟩, .regular ⟨.polynomial 80,[15, 169, 62],⟨areaIndex (4,5,9),true,(156457/500000)⟩⟩,
   .regular ⟨.polynomial 58,[172, 170, 40],⟨areaIndex (4,7,9),true,(347429/1000000)⟩⟩, .regular ⟨.polynomial 81,[207, 12, 13, 204, 169],⟨areaIndex (0,5,9),true,(11023/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(11023/40000)⟩, ⟨areaIndex (4,7,9),true,(347429/1000000)⟩, ⟨areaIndex (4,5,9),true,(156457/500000)⟩,
   ⟨areaIndex (3,4,7),true,(8963/25000)⟩, ⟨areaIndex (3,4,5),true,(295399/1000000)⟩, ⟨areaIndex (7,8,9),false,(127711/500000)⟩,
   ⟨areaIndex (2,8,9),true,(206417/500000)⟩, ⟨areaIndex (2,5,9),true,(15559/31250)⟩, ⟨areaIndex (2,8,9),false,(506827/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(443329/1000000)⟩, ⟨areaIndex (2,3,8),true,(19109/50000)⟩, ⟨areaIndex (1,5,9),true,(126323/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[210, 16, 209, 200, 169],⟨areaIndex (1,2,4),true,(142101/1000000)⟩⟩, .regular ⟨.polynomial 82,[16, 196, 209, 18, 63],⟨areaIndex (0,1,4),true,(303/2000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 191, 202, 193, 162],⟨areaIndex (1,2,3),true,(19927/200000)⟩⟩, .regular ⟨.polynomial 83,[1, 7, 208, 20, 170],⟨areaIndex (1,4,5),true,(73091/500000)⟩⟩,
   .regular ⟨.polynomial 84,[210, 8, 209, 195, 171],⟨areaIndex (2,4,5),true,(36439/200000)⟩⟩, .regular ⟨.polynomial 10,[37, 177, 18, 179, 14],⟨areaIndex (0,4,8),true,(153069/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 178, 22, 180, 15],⟨areaIndex (1,4,8),true,(25683/125000)⟩⟩, .regular ⟨.polynomial 14,[198, 179, 26, 188, 167],⟨areaIndex (3,4,8),true,(52111/500000)⟩⟩,
   .regular ⟨.polynomial 85,[54, 180, 10, 182, 17],⟨areaIndex (4,5,8),true,(10173/100000)⟩⟩, .regular ⟨.polynomial 86,[194, 10, 113, 183, 14],⟨areaIndex (2,4,7),true,(7367/40000)⟩⟩,
   .regular ⟨.polynomial 87,[195, 182, 16, 184, 15],⟨areaIndex (2,4,8),true,(7367/40000)⟩⟩, .regular ⟨.polynomial 88,[214, 188, 68, 189, 16],⟨areaIndex (0,3,9),true,(15767/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(15767/125000)⟩, ⟨areaIndex (2,4,8),true,(7367/40000)⟩, ⟨areaIndex (2,4,7),true,(7367/40000)⟩,
   ⟨areaIndex (4,5,8),true,(10173/100000)⟩, ⟨areaIndex (3,4,8),true,(52111/500000)⟩, ⟨areaIndex (1,4,8),true,(25683/125000)⟩,
   ⟨areaIndex (0,4,8),true,(153069/1000000)⟩, ⟨areaIndex (2,4,5),true,(36439/200000)⟩, ⟨areaIndex (1,4,5),true,(73091/500000)⟩,
   ⟨areaIndex (1,2,3),true,(19927/200000)⟩, ⟨areaIndex (0,1,4),true,(303/2000)⟩, ⟨areaIndex (1,2,4),true,(142101/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[201, 77, 19, 189, 20],⟨areaIndex (3,5,9),true,(113529/1000000)⟩⟩, .regular ⟨.polynomial 21,[194, 215, 199, 210, 202, 43, 175],⟨areaIndex (1,7,9),true,(29693/250000)⟩⟩,
   .regular ⟨.polynomial 64,[192, 220, 217, 205, 2, 4, 174],⟨areaIndex (0,3,7),true,(28533/200000)⟩⟩, .regular ⟨.polynomial 24,[195, 201, 192, 10, 2, 4, 177],⟨areaIndex (5,8,9),true,(125131/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 120, 29, 218, 30, 6, 179],⟨areaIndex (0,2,7),true,(81369/500000)⟩⟩, .regular ⟨.polynomial 89,[38, 121, 1, 219, 28, 202, 54],⟨areaIndex (2,5,7),true,(171213/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[181, 62, 17, 5, 218, 22, 204],⟨areaIndex (1,3,5),false,(406839/500000)⟩⟩, .regular ⟨.polynomial 90,[15, 4, 224, 216, 227, 22, 60],⟨areaIndex (0,1,4),true,(78199/500000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 198, 206, 217, 220, 23, 183],⟨areaIndex (2,3,7),true,(130007/1000000)⟩⟩, .regular ⟨.polynomial 31,[1, 201, 226, 33, 229, 13, 45],⟨areaIndex (1,4,5),true,(149239/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[228, 202, 227, 32, 175, 14, 129],⟨areaIndex (0,3,8),true,(28819/125000)⟩⟩, .regular ⟨.polynomial 33,[22, 65, 39, 208, 223, 197, 183],⟨areaIndex (1,7,8),true,(3161/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(3161/25000)⟩, ⟨areaIndex (0,3,8),true,(28819/125000)⟩, ⟨areaIndex (1,4,5),true,(149239/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(130007/1000000)⟩, ⟨areaIndex (0,1,4),true,(78199/500000)⟩, ⟨areaIndex (1,3,5),false,(406839/500000)⟩,
   ⟨areaIndex (2,5,7),true,(171213/1000000)⟩, ⟨areaIndex (0,2,7),true,(81369/500000)⟩, ⟨areaIndex (5,8,9),true,(125131/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(28533/200000)⟩, ⟨areaIndex (1,7,9),true,(29693/250000)⟩, ⟨areaIndex (3,5,9),true,(113529/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[2, 227, 229, 10, 232, 25, 49],⟨areaIndex (0,1,4),true,(9923/62500)⟩⟩, .regular ⟨.polynomial 34,[3, 228, 230, 11, 233, 26, 195],⟨areaIndex (5,7,9),true,(1219/6250)⟩⟩,
   .regular ⟨.polynomial 69,[232, 10, 231, 32, 179, 198, 133],⟨areaIndex (0,8,9),true,(5249/20000)⟩⟩, .regular ⟨.polynomial 91,[42, 197, 193],⟨areaIndex (0,3,4),false,(751443/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[61, 13, 225],⟨areaIndex (0,1,3),true,(200969/500000)⟩⟩, .regular ⟨.polynomial 93,[199, 43, 192],⟨areaIndex (0,4,9),false,(772883/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[63, 233, 16],⟨areaIndex (0,1,9),true,(75609/200000)⟩⟩, .regular ⟨.polynomial 94,[14, 234, 135],⟨areaIndex (0,2,9),true,(414143/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[26, 5, 204],⟨areaIndex (0,4,9),true,(508519/1000000)⟩⟩, .regular ⟨.polynomial 37,[230, 9, 76],⟨areaIndex (1,3,8),true,(381653/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[197, 20, 35],⟨areaIndex (1,4,7),false,(194183/500000)⟩⟩, .regular ⟨.polynomial 95,[65, 21, 36],⟨areaIndex (1,4,9),true,(362133/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(362133/500000)⟩, ⟨areaIndex (1,4,7),false,(194183/500000)⟩, ⟨areaIndex (1,3,8),true,(381653/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(508519/1000000)⟩, ⟨areaIndex (0,2,9),true,(414143/1000000)⟩, ⟨areaIndex (0,1,9),true,(75609/200000)⟩,
   ⟨areaIndex (0,4,9),false,(772883/1000000)⟩, ⟨areaIndex (0,1,3),true,(200969/500000)⟩, ⟨areaIndex (0,3,4),false,(751443/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(5249/20000)⟩, ⟨areaIndex (5,7,9),true,(1219/6250)⟩, ⟨areaIndex (0,1,4),true,(9923/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 71,[65, 22, 10],⟨areaIndex (1,5,9),true,(64501/125000)⟩⟩, .regular ⟨.polynomial 73,[197, 141, 38],⟨areaIndex (2,4,7),false,(274583/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[28, 198, 142],⟨areaIndex (4,7,9),false,(437837/1000000)⟩⟩, .regular ⟨.polynomial 40,[28, 199, 211],⟨areaIndex (2,8,9),false,(251621/500000)⟩⟩,
   .regular ⟨.polynomial 74,[22, 144, 14],⟨areaIndex (2,5,9),true,(262329/500000)⟩⟩, .regular ⟨.polynomial 42,[33, 221, 32],⟨areaIndex (3,4,5),true,(37369/125000)⟩⟩,
   .regular ⟨.polynomial 44,[33, 214, 26],⟨areaIndex (4,5,9),true,(319861/1000000)⟩⟩, .support 96 ⟨areaIndex (0,1,3), areaIndex (1,3,8), areaIndex (0,1,8), (1023/1000)⟩ [14, 65] ⟨areaIndex (0,1,8),true,(195071/1000000)⟩,
   .support 75 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [1, 5] ⟨areaIndex (4,5,7),true,(91481/500000)⟩, .regular ⟨.polynomial 46,[42],⟨areaIndex (1,2,5),true,(19927/200000)⟩⟩,
   .regular ⟨.polynomial 47,[4],⟨areaIndex (2,3,5),false,(87631/125000)⟩⟩, .regular ⟨.polynomial 48,[42],⟨areaIndex (2,3,4),false,(163561/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(163561/200000)⟩, ⟨areaIndex (2,3,5),false,(87631/125000)⟩, ⟨areaIndex (1,2,5),true,(19927/200000)⟩,
   ⟨areaIndex (4,5,7),true,(91481/500000)⟩, ⟨areaIndex (0,1,8),true,(195071/1000000)⟩, ⟨areaIndex (4,5,9),true,(319861/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(37369/125000)⟩, ⟨areaIndex (2,5,9),true,(262329/500000)⟩, ⟨areaIndex (2,8,9),false,(251621/500000)⟩,
   ⟨areaIndex (4,7,9),false,(437837/1000000)⟩, ⟨areaIndex (2,4,7),false,(274583/1000000)⟩, ⟨areaIndex (1,5,9),true,(64501/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[217, 34, 251, 81, 25, 14, 225],⟨areaIndex (3,7,8),true,(169119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[21, 41, 43, 26, 252, 227, 50],⟨areaIndex (7,8,9),true,(171061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[70, 1, 235, 29, 3, 230],⟨areaIndex (3,5,7),false,(92889/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[211, 223, 57, 40, 251, 214],⟨areaIndex (1,8,9),false,(21599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[212, 224, 58, 41, 4, 241],⟨areaIndex (2,3,8),false,(126351/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[213, 225, 59, 42, 244, 234],⟨areaIndex (3,4,8),true,(104649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[14, 4, 158, 239, 264, 10, 23],⟨areaIndex (0,1,7),true,(35561/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[15, 5, 159, 240, 261, 49, 22],⟨areaIndex (0,4,7),true,(126429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[16, 6, 160, 241, 55, 49, 20],⟨areaIndex (1,4,7),true,(26963/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[17, 7, 161, 242, 11, 78, 20],⟨areaIndex (1,5,7),true,(216621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[18, 8, 162, 243, 258, 6],⟨areaIndex (1,7,9),false,(56257/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[19, 9, 163, 244, 6, 248],⟨areaIndex (2,3,7),false,(111511/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(111511/500000)⟩, ⟨areaIndex (1,7,9),false,(56257/250000)⟩, ⟨areaIndex (1,5,7),true,(216621/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(26963/100000)⟩, ⟨areaIndex (0,4,7),true,(126429/500000)⟩, ⟨areaIndex (0,1,7),true,(35561/200000)⟩,
   ⟨areaIndex (3,4,8),true,(104649/1000000)⟩, ⟨areaIndex (2,3,8),false,(126351/250000)⟩, ⟨areaIndex (1,8,9),false,(21599/40000)⟩,
   ⟨areaIndex (3,5,7),false,(92889/250000)⟩, ⟨areaIndex (7,8,9),true,(171061/1000000)⟩, ⟨areaIndex (3,7,8),true,(169119/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[20, 10, 164, 245, 49, 246],⟨areaIndex (2,4,7),true,(11639/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[21, 11, 165, 246, 21],⟨areaIndex (2,7,9),false,(239181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,1, false⟩,[23, 12, 234, 236, 37, 7, 31],⟨areaIndex (0,1,8),true,(209387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,2, false⟩,[24, 13, 235, 237, 269, 46, 31],⟨areaIndex (0,2,8),true,(62889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,3, true⟩,[25, 14, 236, 238, 36, 49, 52],⟨areaIndex (0,3,8),false,(375123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[26, 15, 237, 239, 9, 32],⟨areaIndex (0,4,8),true,(80861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,9, true⟩,[27, 16, 238, 240, 36, 269],⟨areaIndex (0,8,9),false,(424797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,5, true⟩,[28, 17, 239, 241, 45, 9, 30],⟨areaIndex (1,5,8),true,(15091/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[29, 18, 240, 242, 231, 9],⟨areaIndex (1,8,9),false,(134833/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,3, true⟩,[30, 19, 241, 243, 21, 9, 258],⟨areaIndex (2,3,8),false,(498007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[31, 20, 242, 244, 9, 256],⟨areaIndex (2,4,8),true,(93483/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[32, 21, 243, 245, 66, 53, 30],⟨areaIndex (2,5,8),true,(125289/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(125289/500000)⟩, ⟨areaIndex (2,4,8),true,(93483/500000)⟩, ⟨areaIndex (2,3,8),false,(498007/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(134833/250000)⟩, ⟨areaIndex (1,5,8),true,(15091/62500)⟩, ⟨areaIndex (0,8,9),false,(424797/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(80861/500000)⟩, ⟨areaIndex (0,3,8),false,(375123/1000000)⟩, ⟨areaIndex (0,2,8),true,(62889/250000)⟩,
   ⟨areaIndex (0,1,8),true,(209387/1000000)⟩, ⟨areaIndex (2,7,9),false,(239181/1000000)⟩, ⟨areaIndex (2,4,7),true,(11639/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,9, true⟩,[33, 22, 244, 246, 232, 10],⟨areaIndex (2,8,9),false,(62461/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[34, 23, 245, 247, 28, 30],⟨areaIndex (4,5,8),true,(106803/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[50, 248],⟨areaIndex (1,3,4),true,(72629/100000)⟩⟩, .regular ⟨.polynomial 77,[20, 60, 272],⟨areaIndex (0,1,3),true,(41347/100000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 279, 62],⟨areaIndex (0,1,9),true,(389577/1000000)⟩⟩, .regular ⟨.polynomial 97,[54, 11, 23],⟨areaIndex (0,3,4),true,(496923/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[12, 51, 250],⟨areaIndex (0,4,9),true,(129293/250000)⟩⟩, .regular ⟨.polynomial 79,[276, 55, 30],⟨areaIndex (1,3,8),true,(388559/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[23, 66, 81],⟨areaIndex (1,4,9),true,(735831/1000000)⟩⟩, .regular ⟨.polynomial 50,[23, 67, 55],⟨areaIndex (1,5,9),true,(530433/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[61, 267, 33],⟨areaIndex (2,3,8),true,(196063/500000)⟩⟩, .regular ⟨.polynomial 52,[243, 22, 187],⟨areaIndex (4,7,9),false,(108947/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(108947/250000)⟩, ⟨areaIndex (2,3,8),true,(196063/500000)⟩, ⟨areaIndex (1,5,9),true,(530433/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(735831/1000000)⟩, ⟨areaIndex (1,3,8),true,(388559/1000000)⟩, ⟨areaIndex (0,4,9),true,(129293/250000)⟩,
   ⟨areaIndex (0,3,4),true,(496923/1000000)⟩, ⟨areaIndex (0,1,9),true,(389577/1000000)⟩, ⟨areaIndex (0,1,3),true,(41347/100000)⟩,
   ⟨areaIndex (1,3,4),true,(72629/100000)⟩, ⟨areaIndex (4,5,8),true,(106803/1000000)⟩, ⟨areaIndex (2,8,9),false,(62461/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 55,[269, 188, 34],⟨areaIndex (2,8,9),true,(211233/500000)⟩⟩, .regular ⟨.polynomial 55,[12, 270, 189],⟨areaIndex (7,8,9),false,(248283/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[32, 266, 12],⟨areaIndex (3,4,5),true,(76113/250000)⟩⟩, .regular ⟨.polynomial 57,[33, 38, 261],⟨areaIndex (3,4,7),true,(22923/62500)⟩⟩,
   .regular ⟨.polynomial 80,[14, 260, 72],⟨areaIndex (4,5,9),true,(162467/500000)⟩⟩, .regular ⟨.polynomial 58,[263, 261, 39],⟨areaIndex (4,7,9),true,(357061/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[300, 90, 298, 58, 259],⟨areaIndex (0,2,5),true,(113069/1000000)⟩⟩, .regular ⟨.polynomial 100,[15, 296, 299, 13, 261],⟨areaIndex (0,3,5),true,(57703/200000)⟩⟩,
   .regular ⟨.polynomial 81,[300, 13, 15, 297, 262],⟨areaIndex (0,5,9),true,(898/3125)⟩⟩, .regular ⟨.polynomial 3,[303, 12, 68, 293, 262],⟨areaIndex (1,2,4),true,(146657/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[18, 72, 302, 19, 75],⟨areaIndex (0,1,4),true,(158847/1000000)⟩⟩, .regular ⟨.polynomial 7,[24, 199, 281, 280, 22],⟨areaIndex (2,4,7),true,(94217/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(94217/500000)⟩, ⟨areaIndex (0,1,4),true,(158847/1000000)⟩, ⟨areaIndex (1,2,4),true,(146657/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(898/3125)⟩, ⟨areaIndex (0,3,5),true,(57703/200000)⟩, ⟨areaIndex (0,2,5),true,(113069/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(357061/1000000)⟩, ⟨areaIndex (4,5,9),true,(162467/500000)⟩, ⟨areaIndex (3,4,7),true,(22923/62500)⟩,
   ⟨areaIndex (3,4,5),true,(76113/250000)⟩, ⟨areaIndex (7,8,9),false,(248283/1000000)⟩, ⟨areaIndex (2,8,9),true,(211233/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[1, 7, 301, 15, 66],⟨areaIndex (1,4,5),true,(155323/1000000)⟩⟩, .regular ⟨.polynomial 59,[303, 8, 302, 283, 67],⟨areaIndex (2,4,5),true,(95019/500000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 270, 19, 272, 14],⟨areaIndex (0,4,8),true,(164329/1000000)⟩⟩, .regular ⟨.polynomial 12,[42, 271, 18, 273, 15],⟨areaIndex (1,4,8),true,(214571/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 272, 286, 274, 16],⟨areaIndex (2,4,8),true,(188317/1000000)⟩⟩, .regular ⟨.polynomial 85,[56, 273, 12, 275, 17],⟨areaIndex (4,5,8),true,(27097/250000)⟩⟩,
   .regular ⟨.polynomial 101,[304, 14, 299, 6, 67],⟨areaIndex (2,3,7),true,(132951/1000000)⟩⟩, .regular ⟨.polynomial 102,[0, 277, 288, 15, 65],⟨areaIndex (3,7,8),true,(42313/250000)⟩⟩,
   .regular ⟨.polynomial 86,[289, 14, 208, 278, 18],⟨areaIndex (2,4,7),true,(193079/1000000)⟩⟩, .regular ⟨.polynomial 86,[290, 15, 209, 279, 67],⟨areaIndex (7,8,9),true,(34917/200000)⟩⟩,
   .regular ⟨.polynomial 103,[23, 278, 5, 283, 33],⟨areaIndex (3,4,8),true,(108029/1000000)⟩⟩, .regular ⟨.polynomial 104,[35, 284, 22, 287, 37],⟨areaIndex (5,8,9),true,(125687/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(125687/1000000)⟩, ⟨areaIndex (3,4,8),true,(108029/1000000)⟩, ⟨areaIndex (7,8,9),true,(34917/200000)⟩,
   ⟨areaIndex (2,4,7),true,(193079/1000000)⟩, ⟨areaIndex (3,7,8),true,(42313/250000)⟩, ⟨areaIndex (2,3,7),true,(132951/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27097/250000)⟩, ⟨areaIndex (2,4,8),true,(188317/1000000)⟩, ⟨areaIndex (1,4,8),true,(214571/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(164329/1000000)⟩, ⟨areaIndex (2,4,5),true,(95019/500000)⟩, ⟨areaIndex (1,4,5),true,(155323/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 87,[293, 280, 23, 282, 22],⟨areaIndex (2,4,8),true,(193079/1000000)⟩⟩, .regular ⟨.polynomial 88,[312, 286, 82, 287, 23],⟨areaIndex (0,3,9),true,(133141/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[299, 2, 69, 287, 37],⟨areaIndex (3,5,9),true,(121039/1000000)⟩⟩, .regular ⟨.polynomial 105,[291, 79, 39, 1, 28, 18, 64],⟨areaIndex (0,8,9),true,(263261/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[293, 314, 298, 309, 301, 55, 64],⟨areaIndex (1,7,9),true,(60079/500000)⟩⟩, .regular ⟨.polynomial 64,[291, 319, 316, 304, 3, 8, 273],⟨areaIndex (0,3,7),true,(145837/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[294, 300, 291, 16, 3, 5, 66],⟨areaIndex (5,8,9),true,(32277/250000)⟩⟩, .regular ⟨.polynomial 106,[52, 219, 3, 317, 38, 300, 46],⟨areaIndex (0,2,7),true,(17407/100000)⟩⟩,
   .regular ⟨.polynomial 89,[48, 220, 1, 318, 34, 301, 47],⟨areaIndex (2,5,7),true,(36929/200000)⟩⟩, .regular ⟨.polynomial 107,[53, 6, 32, 25, 85, 297, 70],⟨areaIndex (0,8,9),true,(68059/250000)⟩⟩,
   .regular ⟨.polynomial 67,[281, 71, 24, 7, 318, 31, 304],⟨areaIndex (1,3,5),false,(79687/100000)⟩⟩, .regular ⟨.polynomial 90,[22, 5, 324, 316, 327, 31, 68],⟨areaIndex (0,1,4),true,(44011/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(44011/250000)⟩, ⟨areaIndex (1,3,5),false,(79687/100000)⟩, ⟨areaIndex (0,8,9),true,(68059/250000)⟩,
   ⟨areaIndex (2,5,7),true,(36929/200000)⟩, ⟨areaIndex (0,2,7),true,(17407/100000)⟩, ⟨areaIndex (5,8,9),true,(32277/250000)⟩,
   ⟨areaIndex (0,3,7),true,(145837/1000000)⟩, ⟨areaIndex (1,7,9),true,(60079/500000)⟩, ⟨areaIndex (0,8,9),true,(263261/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(121039/1000000)⟩, ⟨areaIndex (0,3,9),true,(133141/1000000)⟩, ⟨areaIndex (2,4,8),true,(193079/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[0, 300, 325, 40, 328, 13, 55],⟨areaIndex (1,4,5),true,(83379/500000)⟩⟩, .regular ⟨.polynomial 68,[327, 301, 326, 38, 30, 14, 228],⟨areaIndex (0,3,8),true,(236103/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[28, 16, 41, 307, 322, 296, 282],⟨areaIndex (1,7,8),true,(131577/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 326, 328, 10, 331, 33, 293],⟨areaIndex (5,7,9),true,(51021/250000)⟩⟩,
   .regular ⟨.polynomial 69,[330, 9, 329, 39, 33, 296, 57],⟨areaIndex (2,4,5),true,(12141/62500)⟩⟩, .regular ⟨.polynomial 91,[49, 295, 291],⟨areaIndex (0,3,4),false,(734553/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[296, 49, 289],⟨areaIndex (0,4,9),false,(379223/500000)⟩⟩, .regular ⟨.polynomial 36,[72, 330, 14],⟨areaIndex (0,1,9),true,(390963/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[29, 10, 300],⟨areaIndex (0,4,9),true,(105913/200000)⟩⟩, .regular ⟨.polynomial 37,[326, 6, 25],⟨areaIndex (1,3,8),true,(393829/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[73, 17, 40],⟨areaIndex (1,4,9),true,(746849/1000000)⟩⟩, .regular ⟨.polynomial 71,[73, 18, 7],⟨areaIndex (1,5,9),true,(540863/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(540863/1000000)⟩, ⟨areaIndex (1,4,9),true,(746849/1000000)⟩, ⟨areaIndex (1,3,8),true,(393829/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(105913/200000)⟩, ⟨areaIndex (0,1,9),true,(390963/1000000)⟩, ⟨areaIndex (0,4,9),false,(379223/500000)⟩,
   ⟨areaIndex (0,3,4),false,(734553/1000000)⟩, ⟨areaIndex (2,4,5),true,(12141/62500)⟩, ⟨areaIndex (5,7,9),true,(51021/250000)⟩,
   ⟨areaIndex (1,7,8),true,(131577/1000000)⟩, ⟨areaIndex (0,3,8),true,(236103/1000000)⟩, ⟨areaIndex (1,4,5),true,(83379/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[29, 317, 28],⟨areaIndex (2,3,8),true,(395203/1000000)⟩⟩, .regular ⟨.polynomial 108,[240, 293, 44],⟨areaIndex (2,5,9),false,(761483/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[29, 238, 44],⟨areaIndex (2,4,9),true,(141709/200000)⟩⟩, .regular ⟨.polynomial 73,[30, 295, 239],⟨areaIndex (4,7,9),false,(428933/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[27, 296, 308],⟨areaIndex (2,8,9),false,(247169/500000)⟩⟩, .regular ⟨.polynomial 74,[20, 241, 13],⟨areaIndex (2,5,9),true,(273567/500000)⟩⟩,
   .regular ⟨.polynomial 41,[323, 242, 32],⟨areaIndex (2,8,9),true,(42599/100000)⟩⟩, .regular ⟨.polynomial 42,[32, 319, 37],⟨areaIndex (3,4,5),true,(309417/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[33, 36, 314],⟨areaIndex (3,4,7),true,(370281/1000000)⟩⟩, .regular ⟨.polynomial 44,[39, 313, 26],⟨areaIndex (4,5,9),true,(5164/15625)⟩⟩,
   .regular ⟨.polynomial 45,[316, 314, 36],⟨areaIndex (4,7,9),true,(72117/200000)⟩⟩, .support 109 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [49, 250] ⟨areaIndex (1,2,5),true,(25697/250000)⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(25697/250000)⟩, ⟨areaIndex (4,7,9),true,(72117/200000)⟩, ⟨areaIndex (4,5,9),true,(5164/15625)⟩,
   ⟨areaIndex (3,4,7),true,(370281/1000000)⟩, ⟨areaIndex (3,4,5),true,(309417/1000000)⟩, ⟨areaIndex (2,8,9),true,(42599/100000)⟩,
   ⟨areaIndex (2,5,9),true,(273567/500000)⟩, ⟨areaIndex (2,8,9),false,(247169/500000)⟩, ⟨areaIndex (4,7,9),false,(428933/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(141709/200000)⟩, ⟨areaIndex (2,5,9),false,(761483/1000000)⟩, ⟨areaIndex (2,3,8),true,(395203/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.support 75 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [2, 8] ⟨areaIndex (4,5,7),true,(95961/500000)⟩, .regular ⟨.polynomial 47,[5],⟨areaIndex (2,3,5),false,(690583/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[21],⟨areaIndex (2,3,4),false,(50359/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[316, 34, 350, 92, 25, 17, 324],⟨areaIndex (3,7,8),true,(172627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[22, 41, 49, 26, 351, 326, 5],⟨areaIndex (7,8,9),true,(2797/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[315, 8, 92, 346, 349, 338, 14],⟨areaIndex (2,7,9),true,(159987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[313, 7, 37, 93, 313],⟨areaIndex (1,4,7),false,(5841/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[81, 3, 336, 48, 5, 331],⟨areaIndex (3,5,7),false,(352431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[312, 9, 2, 47, 312],⟨areaIndex (2,4,7),false,(51969/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[313, 10, 3, 48, 313],⟨areaIndex (4,7,9),false,(427351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[314, 326, 15, 45, 364, 34, 26],⟨areaIndex (0,1,8),true,(212047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[315, 327, 16, 46, 11, 34, 23],⟨areaIndex (1,5,8),true,(246087/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(246087/1000000)⟩, ⟨areaIndex (0,1,8),true,(212047/1000000)⟩, ⟨areaIndex (4,7,9),false,(427351/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(51969/200000)⟩, ⟨areaIndex (3,5,7),false,(352431/1000000)⟩, ⟨areaIndex (1,4,7),false,(5841/15625)⟩,
   ⟨areaIndex (2,7,9),true,(159987/1000000)⟩, ⟨areaIndex (7,8,9),true,(2797/15625)⟩, ⟨areaIndex (3,7,8),true,(172627/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(50359/62500)⟩, ⟨areaIndex (2,3,5),false,(690583/1000000)⟩, ⟨areaIndex (4,5,7),true,(95961/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[316, 328, 17, 47, 356, 319],⟨areaIndex (1,8,9),false,(21209/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[317, 329, 18, 48, 10, 346],⟨areaIndex (2,3,8),false,(487373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[24, 34, 8, 41, 25, 338, 335],⟨areaIndex (3,7,8),true,(173993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[22, 10, 9, 344, 369, 4, 31],⟨areaIndex (0,1,7),true,(2931/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[23, 11, 10, 345, 366, 61, 31],⟨areaIndex (0,4,7),true,(265291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[24, 12, 11, 346, 67, 61, 30],⟨areaIndex (1,4,7),true,(5631/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[25, 13, 12, 347, 18, 6, 30],⟨areaIndex (1,5,7),true,(11579/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[26, 14, 13, 348, 363, 6],⟨areaIndex (1,7,9),false,(102397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[27, 15, 14, 349, 6, 353],⟨areaIndex (2,3,7),false,(100851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[28, 16, 15, 350, 56, 30],⟨areaIndex (2,4,7),true,(97893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[29, 17, 16, 351, 29],⟨areaIndex (2,7,9),false,(22233/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,3, true⟩,[13, 18, 339, 341, 41, 53, 57],⟨areaIndex (0,3,8),false,(44267/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(44267/125000)⟩, ⟨areaIndex (2,7,9),false,(22233/100000)⟩, ⟨areaIndex (2,4,7),true,(97893/500000)⟩,
   ⟨areaIndex (2,3,7),false,(100851/500000)⟩, ⟨areaIndex (1,7,9),false,(102397/500000)⟩, ⟨areaIndex (1,5,7),true,(11579/50000)⟩,
   ⟨areaIndex (1,4,7),true,(5631/20000)⟩, ⟨areaIndex (0,4,7),true,(265291/1000000)⟩, ⟨areaIndex (0,1,7),true,(2931/15625)⟩,
   ⟨areaIndex (3,7,8),true,(173993/1000000)⟩, ⟨areaIndex (2,3,8),false,(487373/1000000)⟩, ⟨areaIndex (1,8,9),false,(21209/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[14, 19, 340, 342, 7, 39],⟨areaIndex (0,4,8),true,(10811/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,9, true⟩,[15, 20, 341, 343, 42, 372],⟨areaIndex (0,8,9),false,(204051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[16, 21, 342, 344, 333, 6],⟨areaIndex (1,8,9),false,(527193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,3, true⟩,[17, 22, 343, 345, 24, 6, 360],⟨areaIndex (2,3,8),false,(478709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[18, 23, 344, 346, 6, 37],⟨areaIndex (2,4,8),true,(123/625)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[19, 24, 345, 347, 48, 56, 35],⟨areaIndex (2,5,8),true,(53511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,9, true⟩,[20, 25, 346, 348, 334, 7],⟨areaIndex (2,8,9),false,(489133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[21, 26, 347, 349, 30, 33],⟨areaIndex (4,5,8),true,(14211/125000)⟩⟩,
   .regular ⟨.polynomial 77,[16, 62, 373],⟨areaIndex (0,1,3),true,(426421/1000000)⟩⟩, .regular ⟨.polynomial 0,[17, 380, 64],⟨areaIndex (0,1,9),true,(200371/500000)⟩⟩,
   .regular ⟨.polynomial 110,[62, 381, 28],⟨areaIndex (0,2,9),true,(427057/1000000)⟩⟩, .regular ⟨.polynomial 97,[57, 10, 72],⟨areaIndex (0,3,4),true,(129277/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(129277/250000)⟩, ⟨areaIndex (0,2,9),true,(427057/1000000)⟩, ⟨areaIndex (0,1,9),true,(200371/500000)⟩,
   ⟨areaIndex (0,1,3),true,(426421/1000000)⟩, ⟨areaIndex (4,5,8),true,(14211/125000)⟩, ⟨areaIndex (2,8,9),false,(489133/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(53511/200000)⟩, ⟨areaIndex (2,4,8),true,(123/625)⟩, ⟨areaIndex (2,3,8),false,(478709/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(527193/1000000)⟩, ⟨areaIndex (0,8,9),false,(204051/500000)⟩, ⟨areaIndex (0,4,8),true,(10811/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 78,[11, 62, 352],⟨areaIndex (0,4,9),true,(134553/250000)⟩⟩, .regular ⟨.polynomial 1,[378, 19, 40],⟨areaIndex (1,3,4),true,(744831/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[379, 59, 23],⟨areaIndex (1,3,8),true,(39857/100000)⟩⟩, .regular ⟨.polynomial 98,[21, 70, 40],⟨areaIndex (1,4,9),true,(762293/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 71, 60],⟨areaIndex (1,5,9),true,(277911/500000)⟩⟩, .regular ⟨.polynomial 111,[52, 12, 78],⟨areaIndex (2,3,4),true,(10938/15625)⟩⟩,
   .regular ⟨.polynomial 51,[83, 371, 27],⟨areaIndex (2,3,8),true,(49993/125000)⟩⟩, .regular ⟨.polynomial 52,[21, 37, 44],⟨areaIndex (2,4,9),true,(358179/500000)⟩⟩,
   .regular ⟨.polynomial 52,[348, 22, 38],⟨areaIndex (4,7,9),false,(106161/250000)⟩⟩, .regular ⟨.polynomial 55,[374, 39, 40],⟨areaIndex (2,8,9),true,(86399/200000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 375, 40],⟨areaIndex (7,8,9),false,(118073/500000)⟩⟩, .regular ⟨.polynomial 56,[84, 371, 15],⟨areaIndex (3,4,5),true,(314717/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(314717/1000000)⟩, ⟨areaIndex (7,8,9),false,(118073/500000)⟩, ⟨areaIndex (2,8,9),true,(86399/200000)⟩,
   ⟨areaIndex (4,7,9),false,(106161/250000)⟩, ⟨areaIndex (2,4,9),true,(358179/500000)⟩, ⟨areaIndex (2,3,8),true,(49993/125000)⟩,
   ⟨areaIndex (2,3,4),true,(10938/15625)⟩, ⟨areaIndex (1,5,9),true,(277911/500000)⟩, ⟨areaIndex (1,4,9),true,(762293/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(39857/100000)⟩, ⟨areaIndex (1,3,4),true,(744831/1000000)⟩, ⟨areaIndex (0,4,9),true,(134553/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 57,[85, 33, 366],⟨areaIndex (3,4,7),true,(187511/500000)⟩⟩, .regular ⟨.polynomial 80,[17, 365, 78],⟨areaIndex (4,5,9),true,(83949/250000)⟩⟩,
   .regular ⟨.polynomial 58,[368, 366, 45],⟨areaIndex (4,7,9),true,(22813/62500)⟩⟩, .regular ⟨.polynomial 99,[405, 102, 403, 16, 364],⟨areaIndex (0,2,5),true,(58559/500000)⟩⟩,
   .regular ⟨.polynomial 100,[19, 401, 404, 16, 366],⟨areaIndex (0,3,5),true,(37377/125000)⟩⟩, .regular ⟨.polynomial 81,[405, 16, 19, 402, 367],⟨areaIndex (0,5,9),true,(148783/500000)⟩⟩,
   .regular ⟨.polynomial 3,[408, 14, 78, 398, 367],⟨areaIndex (1,2,4),true,(153827/1000000)⟩⟩, .regular ⟨.polynomial 82,[22, 78, 407, 17, 80],⟨areaIndex (0,1,4),true,(88081/500000)⟩⟩,
   .regular ⟨.polynomial 112,[1, 385, 402, 27, 47],⟨areaIndex (1,2,8),true,(125491/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 51, 13, 386, 26],⟨areaIndex (2,4,7),true,(50143/250000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 8, 407, 18, 75],⟨areaIndex (1,4,5),true,(85733/500000)⟩⟩, .regular ⟨.polynomial 113,[4, 9, 0, 15, 366],⟨areaIndex (2,4,5),true,(10209/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(10209/50000)⟩, ⟨areaIndex (1,4,5),true,(85733/500000)⟩, ⟨areaIndex (2,4,7),true,(50143/250000)⟩,
   ⟨areaIndex (1,2,8),true,(125491/1000000)⟩, ⟨areaIndex (0,1,4),true,(88081/500000)⟩, ⟨areaIndex (1,2,4),true,(153827/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(148783/500000)⟩, ⟨areaIndex (0,3,5),true,(37377/125000)⟩, ⟨areaIndex (0,2,5),true,(58559/500000)⟩,
   ⟨areaIndex (4,7,9),true,(22813/62500)⟩, ⟨areaIndex (4,5,9),true,(83949/250000)⟩, ⟨areaIndex (3,4,7),true,(187511/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 15,[2, 376, 16, 378, 15],⟨areaIndex (2,4,8),true,(100407/500000)⟩⟩, .regular ⟨.polynomial 85,[60, 377, 11, 379, 16],⟨areaIndex (4,5,8),true,(115573/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[408, 13, 403, 4, 55],⟨areaIndex (2,3,7),true,(35799/250000)⟩⟩, .regular ⟨.polynomial 102,[0, 381, 392, 14, 54],⟨areaIndex (3,7,8),true,(185473/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[393, 13, 58, 382, 17],⟨areaIndex (2,4,7),true,(41351/200000)⟩⟩, .regular ⟨.polynomial 86,[394, 14, 59, 383, 56],⟨areaIndex (7,8,9),true,(93949/500000)⟩⟩,
   .regular ⟨.polynomial 103,[23, 382, 5, 387, 35],⟨areaIndex (3,4,8),true,(114223/1000000)⟩⟩, .regular ⟨.polynomial 104,[37, 388, 21, 391, 39],⟨areaIndex (5,8,9),true,(135903/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[397, 384, 22, 386, 21],⟨areaIndex (2,4,8),true,(41351/200000)⟩⟩, .regular ⟨.polynomial 88,[416, 390, 95, 391, 22],⟨areaIndex (0,3,9),true,(71919/500000)⟩⟩,
   .regular ⟨.polynomial 17,[414, 395, 30, 403, 374],⟨areaIndex (1,3,9),true,(50961/500000)⟩⟩, .regular ⟨.polynomial 114,[393, 3, 392, 91, 24],⟨areaIndex (3,5,9),true,(26779/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(26779/200000)⟩, ⟨areaIndex (1,3,9),true,(50961/500000)⟩, ⟨areaIndex (0,3,9),true,(71919/500000)⟩,
   ⟨areaIndex (2,4,8),true,(41351/200000)⟩, ⟨areaIndex (5,8,9),true,(135903/1000000)⟩, ⟨areaIndex (3,4,8),true,(114223/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93949/500000)⟩, ⟨areaIndex (2,4,7),true,(41351/200000)⟩, ⟨areaIndex (3,7,8),true,(185473/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(35799/250000)⟩, ⟨areaIndex (4,5,8),true,(115573/1000000)⟩, ⟨areaIndex (2,4,8),true,(100407/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 115,[30, 18, 24, 37, 12, 2, 70],⟨areaIndex (0,4,9),true,(269393/500000)⟩⟩, .regular ⟨.polynomial 116,[71, 380, 1, 18, 406, 14, 35],⟨areaIndex (2,5,9),false,(148653/200000)⟩⟩,
   .regular ⟨.polynomial 24,[398, 30, 395, 14, 2, 5, 71],⟨areaIndex (5,8,9),true,(140607/1000000)⟩⟩, .regular ⟨.polynomial 66,[16, 69, 25, 421, 34, 10, 382],⟨areaIndex (2,5,7),true,(2539/12500)⟩⟩,
   .regular ⟨.polynomial 117,[20, 30, 3, 19, 42, 7, 383],⟨areaIndex (0,2,8),true,(265127/1000000)⟩⟩, .regular ⟨.polynomial 118,[399, 0, 424, 34, 7, 406, 46],⟨areaIndex (0,3,7),true,(153799/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[419, 32, 400, 21, 7, 407, 50],⟨areaIndex (1,7,9),true,(16013/125000)⟩⟩, .regular ⟨.polynomial 120,[20, 33, 29, 22, 38, 10, 386],⟨areaIndex (2,5,8),true,(54093/200000)⟩⟩,
   .regular ⟨.polynomial 26,[29, 23, 1, 11, 40, 409, 49],⟨areaIndex (1,4,7),true,(292731/1000000)⟩⟩, .regular ⟨.polynomial 121,[101, 38, 403, 1, 9, 410, 50],⟨areaIndex (3,5,7),true,(243753/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[5, 10, 36, 29, 47, 406, 80],⟨areaIndex (0,8,9),true,(59193/200000)⟩⟩, .regular ⟨.polynomial 90,[24, 5, 432, 424, 435, 34, 75],⟨areaIndex (0,1,4),true,(198329/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(198329/1000000)⟩, ⟨areaIndex (0,8,9),true,(59193/200000)⟩, ⟨areaIndex (3,5,7),true,(243753/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(292731/1000000)⟩, ⟨areaIndex (2,5,8),true,(54093/200000)⟩, ⟨areaIndex (1,7,9),true,(16013/125000)⟩,
   ⟨areaIndex (0,3,7),true,(153799/1000000)⟩, ⟨areaIndex (0,2,8),true,(265127/1000000)⟩, ⟨areaIndex (2,5,7),true,(2539/12500)⟩,
   ⟨areaIndex (5,8,9),true,(140607/1000000)⟩, ⟨areaIndex (2,5,9),false,(148653/200000)⟩, ⟨areaIndex (0,4,9),true,(269393/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[0, 408, 433, 45, 436, 17, 60],⟨areaIndex (1,4,5),true,(46687/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 432, 434, 6, 437, 34, 399],⟨areaIndex (5,7,9),true,(6733/31250)⟩⟩,
   .regular ⟨.polynomial 122,[440, 402, 31, 3, 2, 40, 59],⟨areaIndex (0,2,4),true,(265279/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 12, 436, 41, 35, 403, 61],⟨areaIndex (2,4,5),true,(216533/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 23, 39],⟨areaIndex (2,3,4),true,(724973/1000000)⟩⟩, .regular ⟨.polynomial 123,[26, 13, 7],⟨areaIndex (2,3,5),true,(590069/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 419, 26],⟨areaIndex (2,3,8),true,(421669/1000000)⟩⟩, .regular ⟨.polynomial 73,[26, 85, 40],⟨areaIndex (2,4,9),true,(2927/4000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 396, 408],⟨areaIndex (2,8,9),false,(240331/500000)⟩⟩, .regular ⟨.polynomial 41,[422, 87, 27],⟨areaIndex (2,8,9),true,(88177/200000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 30, 412],⟨areaIndex (3,4,7),true,(49087/125000)⟩⟩, .regular ⟨.polynomial 44,[33, 411, 20],⟨areaIndex (4,5,9),true,(17459/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(17459/50000)⟩, ⟨areaIndex (3,4,7),true,(49087/125000)⟩, ⟨areaIndex (2,8,9),true,(88177/200000)⟩,
   ⟨areaIndex (2,8,9),false,(240331/500000)⟩, ⟨areaIndex (2,4,9),true,(2927/4000)⟩, ⟨areaIndex (2,3,8),true,(421669/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(590069/1000000)⟩, ⟨areaIndex (2,3,4),true,(724973/1000000)⟩, ⟨areaIndex (2,4,5),true,(216533/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(265279/1000000)⟩, ⟨areaIndex (5,7,9),true,(6733/31250)⟩, ⟨areaIndex (1,4,5),true,(46687/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[414, 412, 30],⟨areaIndex (4,7,9),true,(186949/500000)⟩⟩, .support 124 ⟨areaIndex (2,3,4), areaIndex (2,4,9), areaIndex (3,4,9), (897/1000)⟩ [8, 401] ⟨areaIndex (3,4,9),true,(5889/62500)⟩,
   .regular ⟨.polynomial 47,[8],⟨areaIndex (3,4,5),false,(409931/1000000)⟩⟩, .regular ⟨.polynomial 48,[11],⟨areaIndex (2,3,4),false,(783467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[410, 5, 19, 441, 444, 433, 8],⟨areaIndex (2,7,9),true,(162513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[408, 4, 22, 20, 408],⟨areaIndex (1,4,7),false,(70513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 35, 33, 11, 2],⟨areaIndex (2,3,8),false,(462489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,9, false⟩,[3, 36, 34, 12, 407, 5],⟨areaIndex (4,8,9),false,(64787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 40, 433, 41, 15, 35],⟨areaIndex (2,4,7),true,(209797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[2, 41, 434, 42, 409, 7, 1],⟨areaIndex (4,7,9),false,(16121/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[410, 9, 5, 1, 410],⟨areaIndex (2,7,9),false,(98361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[411, 423, 13, 38, 7, 440],⟨areaIndex (2,3,8),false,(457903/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(457903/1000000)⟩, ⟨areaIndex (2,7,9),false,(98361/500000)⟩, ⟨areaIndex (4,7,9),false,(16121/40000)⟩,
   ⟨areaIndex (2,4,7),true,(209797/1000000)⟩, ⟨areaIndex (4,8,9),false,(64787/500000)⟩, ⟨areaIndex (2,3,8),false,(462489/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(70513/200000)⟩, ⟨areaIndex (2,7,9),true,(162513/1000000)⟩, ⟨areaIndex (2,3,4),false,(783467/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(409931/1000000)⟩, ⟨areaIndex (3,4,9),true,(5889/62500)⟩, ⟨areaIndex (4,7,9),true,(186949/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[412, 424, 14, 39, 20, 12],⟨areaIndex (4,5,8),true,(118311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[35, 23, 8, 33, 18, 433, 430],⟨areaIndex (3,7,8),true,(188273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[17, 44, 9, 439, 2, 443],⟨areaIndex (2,3,7),false,(21539/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[18, 45, 10, 440, 42, 19],⟨areaIndex (2,4,7),true,(42297/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[13, 3, 436, 45, 434, 15, 26],⟨areaIndex (7,8,9),true,(190847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,3, true⟩,[7, 0, 429, 431, 13, 2, 446],⟨areaIndex (2,3,8),false,(440191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[8, 1, 430, 432, 2, 22],⟨areaIndex (2,4,8),true,(27207/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,9, true⟩,[9, 2, 431, 433, 419, 8],⟨areaIndex (2,8,9),false,(232821/500000)⟩⟩,
   .regular ⟨.polynomial 111,[25, 1, 49],⟨areaIndex (2,3,4),true,(188387/250000)⟩⟩, .regular ⟨.polynomial 111,[17, 26, 2],⟨areaIndex (3,4,8),false,(72071/500000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 447, 8],⟨areaIndex (2,3,7),false,(79459/500000)⟩⟩, .regular ⟨.polynomial 53,[4, 25, 435],⟨areaIndex (2,4,9),true,(751541/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(751541/1000000)⟩, ⟨areaIndex (2,3,7),false,(79459/500000)⟩, ⟨areaIndex (3,4,8),false,(72071/500000)⟩,
   ⟨areaIndex (2,3,4),true,(188387/250000)⟩, ⟨areaIndex (2,8,9),false,(232821/500000)⟩, ⟨areaIndex (2,4,8),true,(27207/125000)⟩,
   ⟨areaIndex (2,3,8),false,(440191/1000000)⟩, ⟨areaIndex (7,8,9),true,(190847/1000000)⟩, ⟨areaIndex (2,4,7),true,(42297/200000)⟩,
   ⟨areaIndex (2,3,7),false,(21539/125000)⟩, ⟨areaIndex (3,7,8),true,(188273/1000000)⟩, ⟨areaIndex (4,5,8),true,(118311/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 55,[4, 449, 7],⟨areaIndex (2,7,9),false,(36359/200000)⟩⟩, .regular ⟨.polynomial 58,[439, 437, 8],⟨areaIndex (4,7,9),true,(376847/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 451, 59, 7, 8],⟨areaIndex (2,4,7),true,(230007/1000000)⟩⟩, .regular ⟨.polynomial 6,[23, 2, 60, 3, 0],⟨areaIndex (2,3,9),false,(37839/250000)⟩⟩,
   .regular ⟨.polynomial 125,[7, 445, 0, 6, 10],⟨areaIndex (3,4,9),true,(109641/1000000)⟩⟩, .regular ⟨.polynomial 126,[8, 3, 2, 0, 429],⟨areaIndex (3,4,7),true,(198093/500000)⟩⟩,
   .regular ⟨.polynomial 101,[472, 0, 467, 3, 7],⟨areaIndex (1,4,7),true,(91613/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(91613/250000)⟩, ⟨areaIndex (3,4,7),true,(198093/500000)⟩, ⟨areaIndex (3,4,9),true,(109641/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(37839/250000)⟩, ⟨areaIndex (2,4,7),true,(230007/1000000)⟩, ⟨areaIndex (4,7,9),true,(376847/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(36359/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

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
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  exact false_of_endpoints (l := 0) (u := 25)
    (index := areaIndex (1,4,7)) (low := (91613/250000))
    (high := (70513/200000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmppStage0
