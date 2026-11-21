module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((63021/500000),(25881/50000)), ((65587/500000),(292961/1000000)), ((93/250),(868823/1000000)), ((111569/250000),(52177/62500)), ((65587/500000),(292961/1000000)), ((111569/250000),(52177/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((416549/1000000),(79033/100000)), ((136087/500000),(156307/250000)), ((330971/1000000),(778147/1000000)), ((539009/1000000),(859657/1000000)), ((44543/62500),(1)), ((126059/1000000),(480897/1000000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(647535092537/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(708773/1000000)⟩, ⟨areaIndex (3,4,9),false,(331627579457/500000000000)⟩,
   ⟨areaIndex (3,4,7),false,(146304833569/250000000000)⟩, ⟨areaIndex (3,4,5),false,(138431/250000)⟩, ⟨areaIndex (2,8,9),false,(559595319013/1000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(371906250461/500000000000)⟩, ⟨areaIndex (2,3,8),false,(35882307383/62500000000)⟩, ⟨areaIndex (2,3,4),false,(25907789101/31250000000)⟩,
   ⟨areaIndex (1,4,9),false,(434413/500000)⟩, ⟨areaIndex (1,4,5),false,(292961/1000000)⟩, ⟨areaIndex (1,3,9),false,(307900205249/500000000000)⟩,
   ⟨areaIndex (1,3,8),false,(65772774671/100000000000)⟩, ⟨areaIndex (1,3,5),false,(52177/62500)⟩, ⟨areaIndex (1,3,4),false,(434413/500000)⟩,
   ⟨areaIndex (1,2,5),false,(38488311873/62500000000)⟩, ⟨areaIndex (1,2,3),false,(38488311873/62500000000)⟩, ⟨areaIndex (0,5,9),false,(70879/100000)⟩,
   ⟨areaIndex (0,4,9),false,(436977885021/500000000000)⟩, ⟨areaIndex (0,3,9),false,(708773/1000000)⟩, ⟨areaIndex (0,2,9),false,(125989761/250000000)⟩,
   ⟨areaIndex (0,1,4),false,(292961/1000000)⟩, ⟨areaIndex (0,1,3),false,(152637686183/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(12036895041/125000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(5342210899/31250000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(111569/250000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(224244457351/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(419727/1000000)⟩, ⟨areaIndex (1,4,5),true,(65587/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(111569/250000)⟩, ⟨areaIndex (1,3,4),true,(707039/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(42352489833/250000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(97362313817/250000000000)⟩, ⟨areaIndex (0,2,4),true,(6183591147/25000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(65587/500000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (647535092537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (708773/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (331627579457/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (146304833569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (138431/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (559595319013/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (371906250461/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (35882307383/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (25907789101/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (434413/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (292961/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (307900205249/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (65772774671/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (52177/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (434413/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (38488311873/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (38488311873/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (70879/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (436977885021/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (708773/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (125989761/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (292961/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (152637686183/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (12036895041/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (5342210899/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (111569/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (224244457351/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (419727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (65587/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (111569/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (707039/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (42352489833/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (97362313817/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (6183591147/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (65587/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,8,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (3,4,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (4,5,9) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 4 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 7 0 1 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 8 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 7 0 1 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 1 2 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 1 2 3 4

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 2 3 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 0 1 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,4,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,5,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (5,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (5,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 7 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 0 2 4 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 1 2 4 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .fan (1,4,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 8 0 2 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,4,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 1 2 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,1,3,4)

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 27],⟨areaIndex (1,7,8),false,(16811/62500)⟩⟩, .regular ⟨.polynomial 1,[59, 56, 27],⟨areaIndex (0,4,9),true,(355409/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 50, 36],⟨areaIndex (1,4,7),false,(248413/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 44, 36],⟨areaIndex (2,4,8),false,(9141/20000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 41, 27],⟨areaIndex (2,7,9),false,(93399/250000)⟩⟩, .regular ⟨.polynomial 5,[7, 38, 30],⟨areaIndex (3,8,9),false,(59657/125000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 32, 30],⟨areaIndex (4,5,9),true,(56459/200000)⟩⟩, .regular ⟨.polynomial 7,[74, 66, 71, 69, 28],⟨areaIndex (0,2,5),true,(108041/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 58, 73, 62, 30],⟨areaIndex (1,2,4),true,(127677/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 49, 60, 52, 15],⟨areaIndex (1,2,3),true,(20547/200000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 44, 58, 53, 24],⟨areaIndex (2,3,7),true,(107277/1000000)⟩⟩, .regular ⟨.polynomial 11,[72, 36, 9, 44, 13],⟨areaIndex (0,4,8),true,(52221/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(52221/500000)⟩, ⟨areaIndex (2,3,7),true,(107277/1000000)⟩, ⟨areaIndex (1,2,3),true,(20547/200000)⟩,
   ⟨areaIndex (1,2,4),true,(127677/1000000)⟩, ⟨areaIndex (0,2,5),true,(108041/1000000)⟩, ⟨areaIndex (4,5,9),true,(56459/200000)⟩,
   ⟨areaIndex (3,8,9),false,(59657/125000)⟩, ⟨areaIndex (2,7,9),false,(93399/250000)⟩, ⟨areaIndex (2,4,8),false,(9141/20000)⟩,
   ⟨areaIndex (1,4,7),false,(248413/500000)⟩, ⟨areaIndex (0,4,9),true,(355409/1000000)⟩, ⟨areaIndex (1,7,8),false,(16811/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 37, 58, 45, 14],⟨areaIndex (1,4,8),true,(19749/125000)⟩⟩, .regular ⟨.polynomial 13,[56, 38, 51, 46, 15],⟨areaIndex (2,4,8),true,(136431/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[78, 49, 73, 63, 24],⟨areaIndex (0,3,5),true,(230237/1000000)⟩⟩, .regular ⟨.polynomial 15,[79, 8, 74, 60, 25],⟨areaIndex (0,5,9),true,(201/1250)⟩⟩,
   .regular ⟨.polynomial 16,[57, 41, 52, 49, 12],⟨areaIndex (3,8,9),true,(113541/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 78, 43, 2, 10, 77, 36],⟨areaIndex (4,5,7),true,(118351/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 8, 55, 68, 4, 66, 30],⟨areaIndex (2,4,7),true,(133789/1000000)⟩⟩, .regular ⟨.polynomial 19,[85, 0, 80, 72, 84, 8, 33],⟨areaIndex (0,2,7),true,(50423/500000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 57, 54, 72, 68, 6, 27],⟨areaIndex (1,4,7),true,(90913/500000)⟩⟩, .regular ⟨.polynomial 21,[68, 81, 80, 69, 85, 55, 42],⟨areaIndex (3,5,7),true,(159731/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 45, 73, 78, 85, 59, 21],⟨areaIndex (0,2,9),true,(19293/200000)⟩⟩, .regular ⟨.polynomial 23,[13, 50, 73, 60, 14, 54, 31],⟨areaIndex (1,7,8),true,(2629/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(2629/25000)⟩, ⟨areaIndex (0,2,9),true,(19293/200000)⟩, ⟨areaIndex (3,5,7),true,(159731/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(90913/500000)⟩, ⟨areaIndex (0,2,7),true,(50423/500000)⟩, ⟨areaIndex (2,4,7),true,(133789/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(118351/1000000)⟩, ⟨areaIndex (3,8,9),true,(113541/1000000)⟩, ⟨areaIndex (0,5,9),true,(201/1250)⟩,
   ⟨areaIndex (0,3,5),true,(230237/1000000)⟩, ⟨areaIndex (2,4,8),true,(136431/1000000)⟩, ⟨areaIndex (1,4,8),true,(19749/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[59, 61, 63, 55, 66, 51, 32],⟨areaIndex (5,7,8),true,(20107/200000)⟩⟩, .regular ⟨.polynomial 25,[90, 49, 84, 69, 89, 51, 35],⟨areaIndex (0,7,9),true,(50343/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 86, 15],⟨areaIndex (0,2,3),true,(301123/1000000)⟩⟩, .regular ⟨.polynomial 27,[87, 1, 57],⟨areaIndex (0,3,9),true,(143343/500000)⟩⟩,
   .regular ⟨.polynomial 28,[42, 15, 61],⟨areaIndex (1,3,8),false,(308917/500000)⟩⟩, .regular ⟨.polynomial 29,[77, 5, 60],⟨areaIndex (1,3,8),true,(7279/25000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 67, 61],⟨areaIndex (2,3,8),true,(293277/1000000)⟩⟩, .regular ⟨.polynomial 31,[64, 14, 56],⟨areaIndex (3,4,9),true,(299541/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 58, 56],⟨areaIndex (4,5,9),true,(304351/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 57, 56],⟨areaIndex (5,8,9),true,(57307/200000)⟩⟩,
   .support 34 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [6, 56] ⟨areaIndex (1,3,9),true,(1806/15625)⟩, .regular ⟨.polynomial 35,[25],⟨areaIndex (1,2,5),true,(20547/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(20547/200000)⟩, ⟨areaIndex (1,3,9),true,(1806/15625)⟩, ⟨areaIndex (5,8,9),true,(57307/200000)⟩,
   ⟨areaIndex (4,5,9),true,(304351/1000000)⟩, ⟨areaIndex (3,4,9),true,(299541/1000000)⟩, ⟨areaIndex (2,3,8),true,(293277/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7279/25000)⟩, ⟨areaIndex (1,3,8),false,(308917/500000)⟩, ⟨areaIndex (0,3,9),true,(143343/500000)⟩,
   ⟨areaIndex (0,2,3),true,(301123/1000000)⟩, ⟨areaIndex (0,7,9),true,(50343/500000)⟩, ⟨areaIndex (5,7,8),true,(20107/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[71],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 37,[80],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[57, 68, 12, 98, 97, 73, 5],⟨areaIndex (4,5,7),true,(73577/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[58, 69, 13, 99, 96, 71, 5],⟨areaIndex (5,7,8),true,(59197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,1, true⟩,[54, 74, 19, 88, 62, 61],⟨areaIndex (0,1,7),false,(190247/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[55, 74, 28, 11, 105, 26, 100],⟨areaIndex (0,5,8),true,(23591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[13, 73, 18, 90, 93, 82, 78],⟨areaIndex (2,7,9),true,(120997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[51, 77, 24, 32, 5, 47],⟨areaIndex (4,5,7),false,(398707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[52, 77, 30, 13, 111, 110, 109],⟨areaIndex (0,1,8),true,(17139/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[53, 78, 31, 14, 53],⟨areaIndex (2,4,8),false,(442773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[54, 79, 32, 15, 86, 14],⟨areaIndex (3,8,9),true,(23279/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[54, 78, 84, 36, 114, 113, 2],⟨areaIndex (0,1,7),true,(32843/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(32843/250000)⟩, ⟨areaIndex (3,8,9),true,(23279/200000)⟩, ⟨areaIndex (2,4,8),false,(442773/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(17139/125000)⟩, ⟨areaIndex (4,5,7),false,(398707/1000000)⟩, ⟨areaIndex (2,7,9),true,(120997/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23591/200000)⟩, ⟨areaIndex (0,1,7),false,(190247/500000)⟩, ⟨areaIndex (5,7,8),true,(59197/500000)⟩,
   ⟨areaIndex (4,5,7),true,(73577/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[55, 79, 85, 37, 110, 109, 36],⟨areaIndex (0,4,7),true,(86879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[56, 80, 86, 38, 41, 34, 7],⟨areaIndex (0,5,7),true,(129687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[57, 81, 87, 39, 41, 100, 37],⟨areaIndex (1,4,7),true,(227191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[58, 82, 88, 40, 94, 37],⟨areaIndex (2,4,7),true,(17239/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[56, 80, 84, 85, 112, 3, 2],⟨areaIndex (0,7,8),true,(4509/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[57, 81, 85, 86, 54, 53],⟨areaIndex (5,8,9),false,(579447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[57, 81, 85, 87, 120, 119, 6],⟨areaIndex (0,1,8),true,(154697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[57, 80, 8, 88, 40, 114, 39],⟨areaIndex (0,5,8),true,(121749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,9, true⟩,[58, 81, 9, 89, 75, 74],⟨areaIndex (0,8,9),false,(728251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[59, 82, 10, 90, 71, 22],⟨areaIndex (1,3,8),false,(60897/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[59, 82, 88, 36, 31, 50, 35],⟨areaIndex (0,2,7),true,(124837/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 119, 107],⟨areaIndex (0,1,3),true,(79343/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(79343/250000)⟩, ⟨areaIndex (0,2,7),true,(124837/1000000)⟩, ⟨areaIndex (1,3,8),false,(60897/100000)⟩,
   ⟨areaIndex (0,8,9),false,(728251/1000000)⟩, ⟨areaIndex (0,5,8),true,(121749/1000000)⟩, ⟨areaIndex (0,1,8),true,(154697/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(579447/1000000)⟩, ⟨areaIndex (0,7,8),true,(4509/40000)⟩, ⟨areaIndex (2,4,7),true,(17239/125000)⟩,
   ⟨areaIndex (1,4,7),true,(227191/1000000)⟩, ⟨areaIndex (0,5,7),true,(129687/1000000)⟩, ⟨areaIndex (0,4,7),true,(86879/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[74, 108, 9],⟨areaIndex (3,4,7),false,(109727/200000)⟩⟩, .regular ⟨.polynomial 39,[9, 18, 87],⟨areaIndex (2,4,9),true,(351909/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[99, 19, 85],⟨areaIndex (2,8,9),true,(306997/1000000)⟩⟩, .regular ⟨.polynomial 6,[24, 89, 87],⟨areaIndex (4,5,9),true,(166577/500000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 88, 87],⟨areaIndex (5,8,9),true,(152197/500000)⟩⟩, .regular ⟨.polynomial 8,[132, 115, 130, 55, 87],⟨areaIndex (1,2,4),true,(129769/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 106, 117, 109, 72],⟨areaIndex (1,2,3),true,(102997/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 101, 115, 110, 81],⟨areaIndex (2,3,7),true,(107361/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[130, 103, 127, 111, 30],⟨areaIndex (0,3,4),true,(10911/25000)⟩⟩, .regular ⟨.polynomial 42,[119, 96, 18, 102, 8],⟨areaIndex (1,4,8),true,(79181/500000)⟩⟩,
   .regular ⟨.polynomial 13,[113, 95, 8, 103, 72],⟨areaIndex (2,4,8),true,(73327/500000)⟩⟩, .regular ⟨.polynomial 15,[135, 7, 130, 116, 81],⟨areaIndex (0,5,9),true,(35389/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(35389/200000)⟩, ⟨areaIndex (2,4,8),true,(73327/500000)⟩, ⟨areaIndex (1,4,8),true,(79181/500000)⟩,
   ⟨areaIndex (0,3,4),true,(10911/25000)⟩, ⟨areaIndex (2,3,7),true,(107361/1000000)⟩, ⟨areaIndex (1,2,3),true,(102997/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(129769/1000000)⟩, ⟨areaIndex (5,8,9),true,(152197/500000)⟩, ⟨areaIndex (4,5,9),true,(166577/500000)⟩,
   ⟨areaIndex (2,8,9),true,(306997/1000000)⟩, ⟨areaIndex (2,4,9),true,(351909/1000000)⟩, ⟨areaIndex (3,4,7),false,(109727/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[64, 107, 131, 114, 34],⟨areaIndex (0,3,5),true,(11707/50000)⟩⟩, .regular ⟨.polynomial 44,[107, 97, 51, 99, 29],⟨areaIndex (3,7,9),true,(20467/200000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 99, 11, 107, 28],⟨areaIndex (3,8,9),true,(126081/1000000)⟩⟩, .regular ⟨.polynomial 45,[118, 25, 110, 16, 114, 135, 38],⟨areaIndex (0,4,7),true,(48797/250000)⟩⟩,
   .regular ⟨.polynomial 18,[103, 9, 113, 126, 5, 124, 18],⟨areaIndex (2,4,7),true,(73051/500000)⟩⟩, .regular ⟨.polynomial 22,[144, 100, 128, 24, 140, 114, 76],⟨areaIndex (0,2,9),true,(20657/200000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 105, 128, 115, 12, 109, 86],⟨areaIndex (1,7,8),true,(6589/62500)⟩⟩, .regular ⟨.polynomial 46,[141, 103, 138, 36, 71, 105, 41],⟨areaIndex (0,7,9),true,(72391/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 104, 127, 37, 44, 106, 42],⟨areaIndex (1,7,9),true,(122531/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 141, 13],⟨areaIndex (0,2,3),true,(162599/500000)⟩⟩,
   .regular ⟨.polynomial 27,[142, 2, 8],⟨areaIndex (0,3,9),true,(340117/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 120, 114],⟨areaIndex (2,3,8),true,(293361/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(293361/1000000)⟩, ⟨areaIndex (0,3,9),true,(340117/1000000)⟩, ⟨areaIndex (0,2,3),true,(162599/500000)⟩,
   ⟨areaIndex (1,7,9),true,(122531/1000000)⟩, ⟨areaIndex (0,7,9),true,(72391/500000)⟩, ⟨areaIndex (1,7,8),true,(6589/62500)⟩,
   ⟨areaIndex (0,2,9),true,(20657/200000)⟩, ⟨areaIndex (2,4,7),true,(73051/500000)⟩, ⟨areaIndex (0,4,7),true,(48797/250000)⟩,
   ⟨areaIndex (3,8,9),true,(126081/1000000)⟩, ⟨areaIndex (3,7,9),true,(20467/200000)⟩, ⟨areaIndex (0,3,5),true,(11707/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 48 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [24, 103] ⟨areaIndex (0,1,9),true,(24371/250000)⟩, .support 34 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [2, 107] ⟨areaIndex (1,3,9),true,(137127/1000000)⟩,
   .regular ⟨.polynomial 35,[19],⟨areaIndex (1,2,5),true,(102997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[106, 13, 7, 147, 146, 122, 23],⟨areaIndex (4,5,7),true,(32501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[107, 14, 8, 148, 32, 120, 23],⟨areaIndex (5,7,8),true,(15611/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[31, 120, 10, 137, 140, 129, 26],⟨areaIndex (2,7,9),true,(1571/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[98, 124, 13, 22, 52, 94],⟨areaIndex (4,5,7),false,(398651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[99, 124, 20, 7, 99],⟨areaIndex (2,4,8),false,(442689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[99, 123, 129, 24, 159, 32, 37],⟨areaIndex (0,1,7),true,(140883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[100, 124, 130, 25, 85, 20, 37],⟨areaIndex (0,5,7),true,(13103/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[101, 125, 131, 26, 28, 144, 24],⟨areaIndex (1,4,7),true,(114313/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[99, 123, 127, 128, 155, 19, 1],⟨areaIndex (0,7,8),true,(2331/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2331/20000)⟩, ⟨areaIndex (1,4,7),true,(114313/500000)⟩, ⟨areaIndex (0,5,7),true,(13103/100000)⟩,
   ⟨areaIndex (0,1,7),true,(140883/1000000)⟩, ⟨areaIndex (2,4,8),false,(442689/1000000)⟩, ⟨areaIndex (4,5,7),false,(398651/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1571/12500)⟩, ⟨areaIndex (5,7,8),true,(15611/125000)⟩, ⟨areaIndex (4,5,7),true,(32501/200000)⟩,
   ⟨areaIndex (1,2,5),true,(102997/1000000)⟩, ⟨areaIndex (1,3,9),true,(137127/1000000)⟩, ⟨areaIndex (0,1,9),true,(24371/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[35, 123, 127, 129, 36, 161, 3],⟨areaIndex (0,1,8),true,(82191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[99, 122, 22, 130, 24, 156, 25],⟨areaIndex (0,5,8),true,(1557/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[100, 123, 23, 131, 112, 12],⟨areaIndex (1,3,8),false,(12119/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[100, 123, 25, 77, 17, 91, 21],⟨areaIndex (0,2,7),true,(133089/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 160, 148],⟨areaIndex (0,1,3),true,(326883/1000000)⟩⟩, .regular ⟨.polynomial 2,[115, 149, 6],⟨areaIndex (3,4,7),false,(342/625)⟩⟩,
   .regular ⟨.polynomial 49,[7, 21, 128],⟨areaIndex (1,4,9),true,(444157/1000000)⟩⟩, .regular ⟨.polynomial 39,[26, 13, 129],⟨areaIndex (2,4,9),true,(182391/500000)⟩⟩,
   .regular ⟨.polynomial 4,[141, 14, 127],⟨areaIndex (2,8,9),true,(974/3125)⟩⟩, .regular ⟨.polynomial 6,[17, 131, 129],⟨areaIndex (4,5,9),true,(69701/200000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 130, 129],⟨areaIndex (5,8,9),true,(38861/125000)⟩⟩, .regular ⟨.polynomial 50,[6, 166, 171, 38, 128],⟨areaIndex (0,3,5),true,(48463/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(48463/200000)⟩, ⟨areaIndex (5,8,9),true,(38861/125000)⟩, ⟨areaIndex (4,5,9),true,(69701/200000)⟩,
   ⟨areaIndex (2,8,9),true,(974/3125)⟩, ⟨areaIndex (2,4,9),true,(182391/500000)⟩, ⟨areaIndex (1,4,9),true,(444157/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(342/625)⟩, ⟨areaIndex (0,1,3),true,(326883/1000000)⟩, ⟨areaIndex (0,2,7),true,(133089/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(12119/20000)⟩, ⟨areaIndex (0,5,8),true,(1557/12500)⟩, ⟨areaIndex (0,1,8),true,(82191/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[175, 158, 173, 41, 130],⟨areaIndex (1,2,4),true,(5193/40000)⟩⟩, .regular ⟨.polynomial 9,[0, 149, 160, 152, 115],⟨areaIndex (1,2,3),true,(25751/250000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 144, 158, 153, 124],⟨areaIndex (2,3,7),true,(107363/1000000)⟩⟩, .regular ⟨.polynomial 12,[161, 136, 8, 144, 113],⟨areaIndex (1,4,8),true,(161417/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[155, 137, 8, 145, 114],⟨areaIndex (2,4,8),true,(148459/1000000)⟩⟩, .regular ⟨.polynomial 15,[177, 7, 172, 158, 123],⟨areaIndex (0,5,9),true,(90909/500000)⟩⟩,
   .regular ⟨.polynomial 44,[148, 138, 92, 140, 23],⟨areaIndex (3,7,9),true,(2047/20000)⟩⟩, .regular ⟨.polynomial 16,[31, 140, 10, 148, 23],⟨areaIndex (3,8,9),true,(63553/500000)⟩⟩,
   .regular ⟨.polynomial 45,[159, 22, 151, 16, 155, 176, 79],⟨areaIndex (0,4,7),true,(99837/500000)⟩⟩, .regular ⟨.polynomial 18,[144, 7, 154, 167, 4, 165, 18],⟨areaIndex (2,4,7),true,(36777/250000)⟩⟩,
   .regular ⟨.polynomial 22,[185, 141, 169, 22, 33, 155, 117],⟨areaIndex (0,2,9),true,(53079/500000)⟩⟩, .regular ⟨.polynomial 23,[9, 146, 169, 156, 10, 150, 127],⟨areaIndex (1,7,8),true,(105431/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(105431/1000000)⟩, ⟨areaIndex (0,2,9),true,(53079/500000)⟩, ⟨areaIndex (2,4,7),true,(36777/250000)⟩,
   ⟨areaIndex (0,4,7),true,(99837/500000)⟩, ⟨areaIndex (3,8,9),true,(63553/500000)⟩, ⟨areaIndex (3,7,9),true,(2047/20000)⟩,
   ⟨areaIndex (0,5,9),true,(90909/500000)⟩, ⟨areaIndex (2,4,8),true,(148459/1000000)⟩, ⟨areaIndex (1,4,8),true,(161417/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(107363/1000000)⟩, ⟨areaIndex (1,2,3),true,(25751/250000)⟩, ⟨areaIndex (1,2,4),true,(5193/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[182, 144, 179, 30, 112, 146, 82],⟨areaIndex (0,7,9),true,(29241/200000)⟩⟩, .regular ⟨.polynomial 47,[12, 145, 168, 31, 34, 147, 83],⟨areaIndex (1,7,9),true,(24927/200000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 182, 11],⟨areaIndex (0,2,3),true,(83363/250000)⟩⟩, .regular ⟨.polynomial 29,[171, 3, 154],⟨areaIndex (1,3,8),true,(291431/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 161, 155],⟨areaIndex (2,3,8),true,(293363/1000000)⟩⟩, .support 48 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [24, 144] ⟨areaIndex (0,1,9),true,(50203/500000)⟩,
   .regular ⟨.polynomial 35,[16],⟨areaIndex (1,2,5),true,(25751/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[146, 12, 6, 187, 186, 162, 21],⟨areaIndex (4,5,7),true,(164893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[147, 13, 7, 188, 30, 160, 21],⟨areaIndex (5,7,8),true,(126147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[30, 160, 9, 177, 180, 169, 24],⟨areaIndex (2,7,9),true,(63281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[138, 164, 12, 19, 92, 134],⟨areaIndex (4,5,7),false,(7973/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[139, 164, 18, 6, 21, 145],⟨areaIndex (1,3,8),false,(151057/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(151057/250000)⟩, ⟨areaIndex (4,5,7),false,(7973/20000)⟩, ⟨areaIndex (2,7,9),true,(63281/500000)⟩,
   ⟨areaIndex (5,7,8),true,(126147/1000000)⟩, ⟨areaIndex (4,5,7),true,(164893/1000000)⟩, ⟨areaIndex (1,2,5),true,(25751/250000)⟩,
   ⟨areaIndex (0,1,9),true,(50203/500000)⟩, ⟨areaIndex (2,3,8),true,(293363/1000000)⟩, ⟨areaIndex (1,3,8),true,(291431/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(83363/250000)⟩, ⟨areaIndex (1,7,9),true,(24927/200000)⟩, ⟨areaIndex (0,7,9),true,(29241/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[140, 165, 19, 7, 140],⟨areaIndex (2,4,8),false,(442687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[140, 164, 170, 22, 200, 32, 36],⟨areaIndex (0,1,7),true,(28847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[141, 165, 171, 23, 126, 26, 36],⟨areaIndex (0,5,7),true,(1661/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[142, 166, 172, 24, 26, 185, 23],⟨areaIndex (1,4,7),true,(114617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[140, 164, 168, 169, 196, 19, 1],⟨areaIndex (0,7,8),true,(58807/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[35, 164, 168, 170, 36, 202, 3],⟨areaIndex (0,1,8),true,(33331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[140, 163, 22, 171, 30, 197, 24],⟨areaIndex (0,5,8),true,(12639/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[140, 163, 24, 117, 16, 131, 20],⟨areaIndex (0,2,7),true,(136253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[140, 164, 166, 12, 31, 13, 191],⟨areaIndex (1,2,7),true,(3989/40000)⟩⟩, .regular ⟨.polynomial 38,[7, 201, 189],⟨areaIndex (0,1,3),true,(66047/200000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 202, 31],⟨areaIndex (0,2,3),true,(42077/125000)⟩⟩, .regular ⟨.polynomial 2,[157, 191, 7],⟨areaIndex (3,4,7),false,(17081/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(17081/31250)⟩, ⟨areaIndex (0,2,3),true,(42077/125000)⟩, ⟨areaIndex (0,1,3),true,(66047/200000)⟩,
   ⟨areaIndex (1,2,7),true,(3989/40000)⟩, ⟨areaIndex (0,2,7),true,(136253/1000000)⟩, ⟨areaIndex (0,5,8),true,(12639/100000)⟩,
   ⟨areaIndex (0,1,8),true,(33331/200000)⟩, ⟨areaIndex (0,7,8),true,(58807/500000)⟩, ⟨areaIndex (1,4,7),true,(114617/500000)⟩,
   ⟨areaIndex (0,5,7),true,(1661/12500)⟩, ⟨areaIndex (0,1,7),true,(28847/200000)⟩, ⟨areaIndex (2,4,8),false,(442687/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[8, 22, 170],⟨areaIndex (1,4,9),true,(446869/1000000)⟩⟩, .regular ⟨.polynomial 39,[27, 15, 171],⟨areaIndex (2,4,9),true,(36667/100000)⟩⟩,
   .regular ⟨.polynomial 4,[183, 16, 169],⟨areaIndex (2,8,9),true,(156281/500000)⟩⟩, .regular ⟨.polynomial 6,[19, 173, 171],⟨areaIndex (4,5,9),true,(350893/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 172, 171],⟨areaIndex (5,8,9),true,(312147/1000000)⟩⟩, .regular ⟨.polynomial 50,[7, 208, 213, 80, 170],⟨areaIndex (0,3,5),true,(243379/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[217, 200, 215, 40, 172],⟨areaIndex (1,2,4),true,(129827/1000000)⟩⟩, .regular ⟨.polynomial 12,[201, 176, 6, 184, 153],⟨areaIndex (1,4,8),true,(80899/500000)⟩⟩,
   .regular ⟨.polynomial 13,[195, 177, 6, 185, 154],⟨areaIndex (2,4,8),true,(37181/250000)⟩⟩, .regular ⟨.polynomial 15,[217, 5, 212, 198, 163],⟨areaIndex (0,5,9),true,(11411/62500)⟩⟩,
   .regular ⟨.polynomial 16,[29, 179, 7, 187, 21],⟨areaIndex (3,8,9),true,(127293/1000000)⟩⟩, .regular ⟨.polynomial 45,[198, 20, 190, 15, 194, 215, 118],⟨areaIndex (0,4,7),true,(202679/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(202679/1000000)⟩, ⟨areaIndex (3,8,9),true,(127293/1000000)⟩, ⟨areaIndex (0,5,9),true,(11411/62500)⟩,
   ⟨areaIndex (2,4,8),true,(37181/250000)⟩, ⟨areaIndex (1,4,8),true,(80899/500000)⟩, ⟨areaIndex (1,2,4),true,(129827/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(243379/1000000)⟩, ⟨areaIndex (5,8,9),true,(312147/1000000)⟩, ⟨areaIndex (4,5,9),true,(350893/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(156281/500000)⟩, ⟨areaIndex (2,4,9),true,(36667/100000)⟩, ⟨areaIndex (1,4,9),true,(446869/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[183, 46, 193, 206, 3, 204, 24],⟨areaIndex (2,4,7),true,(147569/1000000)⟩⟩, .regular ⟨.polynomial 52,[219, 189, 216, 32, 149, 190, 119],⟨areaIndex (0,3,8),true,(12323/62500)⟩⟩,
   .regular ⟨.polynomial 22,[225, 181, 209, 21, 32, 195, 157],⟨areaIndex (0,2,9),true,(6721/62500)⟩⟩, .regular ⟨.polynomial 46,[221, 183, 218, 29, 151, 185, 121],⟨areaIndex (0,7,9),true,(146473/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 184, 207, 30, 33, 186, 122],⟨areaIndex (1,7,9),true,(15627/125000)⟩⟩, .support 48 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 180] ⟨areaIndex (0,1,9),true,(20287/200000)⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[181, 47, 2, 222, 221, 197, 14],⟨areaIndex (4,5,7),true,(165277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[182, 48, 3, 223, 24, 195, 14],⟨areaIndex (5,7,8),true,(7911/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,4, false⟩,[178, 198, 28, 212, 13, 172],⟨areaIndex (2,4,7),false,(43239/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[33, 196, 45, 213, 216, 205, 18],⟨areaIndex (2,7,9),true,(126793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[174, 199, 13, 41, 56, 180],⟨areaIndex (1,3,8),false,(12079/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[174, 198, 204, 56, 234, 25, 29],⟨areaIndex (0,1,7),true,(145203/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(145203/1000000)⟩, ⟨areaIndex (1,3,8),false,(12079/20000)⟩, ⟨areaIndex (2,7,9),true,(126793/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(43239/100000)⟩, ⟨areaIndex (5,7,8),true,(7911/62500)⟩, ⟨areaIndex (4,5,7),true,(165277/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(20287/200000)⟩, ⟨areaIndex (1,7,9),true,(15627/125000)⟩, ⟨areaIndex (0,7,9),true,(146473/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(6721/62500)⟩, ⟨areaIndex (0,3,8),true,(12323/62500)⟩, ⟨areaIndex (2,4,7),true,(147569/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[175, 199, 205, 57, 160, 18, 29],⟨areaIndex (0,5,7),true,(26679/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[176, 200, 206, 58, 18, 219, 17],⟨areaIndex (1,4,7),true,(229307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[174, 198, 202, 203, 230, 14, 1],⟨areaIndex (0,7,8),true,(23641/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[175, 199, 203, 204, 61, 20, 44],⟨areaIndex (1,2,8),true,(107509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[28, 199, 203, 205, 30, 237, 4],⟨areaIndex (0,1,8),true,(16743/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[175, 198, 18, 206, 23, 232, 19],⟨areaIndex (0,5,8),true,(25329/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[175, 198, 59, 152, 31, 166, 15],⟨areaIndex (0,2,7),true,(137667/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 235, 223],⟨areaIndex (0,1,3),true,(331203/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 236, 65],⟨areaIndex (0,2,3),true,(33803/100000)⟩⟩, .regular ⟨.polynomial 2,[191, 225, 7],⟨areaIndex (3,4,7),false,(546519/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 17, 204],⟨areaIndex (1,4,9),true,(447323/1000000)⟩⟩, .regular ⟨.polynomial 39,[22, 13, 205],⟨areaIndex (2,4,9),true,(183681/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(183681/500000)⟩, ⟨areaIndex (1,4,9),true,(447323/1000000)⟩, ⟨areaIndex (3,4,7),false,(546519/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(33803/100000)⟩, ⟨areaIndex (0,1,3),true,(331203/1000000)⟩, ⟨areaIndex (0,2,7),true,(137667/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25329/200000)⟩, ⟨areaIndex (0,1,8),true,(16743/100000)⟩, ⟨areaIndex (1,2,8),true,(107509/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(23641/200000)⟩, ⟨areaIndex (1,4,7),true,(229307/1000000)⟩, ⟨areaIndex (0,5,7),true,(26679/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 4,[217, 14, 203],⟨areaIndex (2,8,9),true,(312793/1000000)⟩⟩, .regular ⟨.polynomial 6,[18, 207, 205],⟨areaIndex (4,5,9),true,(351277/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 206, 205],⟨areaIndex (5,8,9),true,(4884/15625)⟩⟩, .regular ⟨.polynomial 50,[7, 242, 247, 114, 204],⟨areaIndex (0,3,5),true,(243687/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[234, 209, 5, 217, 186],⟨areaIndex (1,4,8),true,(161861/1000000)⟩⟩, .regular ⟨.polynomial 13,[228, 210, 5, 218, 187],⟨areaIndex (2,4,8),true,(148821/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[250, 4, 245, 231, 196],⟨areaIndex (0,5,9),true,(91349/500000)⟩⟩, .regular ⟨.polynomial 16,[62, 212, 6, 220, 54],⟨areaIndex (3,8,9),true,(127341/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[231, 19, 223, 13, 227, 248, 151],⟨areaIndex (0,4,7),true,(101861/500000)⟩⟩, .regular ⟨.polynomial 18,[216, 79, 226, 239, 3, 237, 22],⟨areaIndex (2,4,7),true,(147651/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[257, 213, 241, 19, 28, 227, 189],⟨areaIndex (0,2,9),true,(108097/1000000)⟩⟩, .regular ⟨.polynomial 46,[253, 215, 250, 25, 183, 217, 153],⟨areaIndex (0,7,9),true,(9159/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(9159/62500)⟩, ⟨areaIndex (0,2,9),true,(108097/1000000)⟩, ⟨areaIndex (2,4,7),true,(147651/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(101861/500000)⟩, ⟨areaIndex (3,8,9),true,(127341/1000000)⟩, ⟨areaIndex (0,5,9),true,(91349/500000)⟩,
   ⟨areaIndex (2,4,8),true,(148821/1000000)⟩, ⟨areaIndex (1,4,8),true,(161861/1000000)⟩, ⟨areaIndex (0,3,5),true,(243687/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(4884/15625)⟩, ⟨areaIndex (4,5,9),true,(351277/1000000)⟩, ⟨areaIndex (2,8,9),true,(312793/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[41, 216, 239, 26, 65, 218, 154],⟨areaIndex (1,7,9),true,(25023/200000)⟩⟩, .support 48 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [17, 212] ⟨areaIndex (0,1,9),true,(101733/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[213, 79, 2, 254, 253, 229, 12],⟨areaIndex (4,5,7),true,(82673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[214, 80, 3, 255, 21, 227, 12],⟨areaIndex (5,7,8),true,(126669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[29, 227, 76, 244, 247, 236, 15],⟨areaIndex (2,7,9),true,(25369/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[205, 230, 11, 72, 87, 211],⟨areaIndex (1,3,8),false,(603849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[205, 229, 235, 87, 265, 22, 25],⟨areaIndex (0,1,7),true,(4547/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[206, 230, 236, 88, 191, 15, 25],⟨areaIndex (0,5,7),true,(133493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[207, 231, 237, 89, 49, 250, 15],⟨areaIndex (1,4,7),true,(114659/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[205, 229, 233, 234, 261, 12, 1],⟨areaIndex (0,7,8),true,(118397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[24, 229, 233, 235, 26, 267, 3],⟨areaIndex (0,1,8),true,(167651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[205, 228, 15, 236, 19, 262, 16],⟨areaIndex (0,5,8),true,(63353/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(63353/500000)⟩, ⟨areaIndex (0,1,8),true,(167651/1000000)⟩, ⟨areaIndex (0,7,8),true,(118397/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(114659/500000)⟩, ⟨areaIndex (0,5,7),true,(133493/1000000)⟩, ⟨areaIndex (0,1,7),true,(4547/31250)⟩,
   ⟨areaIndex (1,3,8),false,(603849/1000000)⟩, ⟨areaIndex (2,7,9),true,(25369/200000)⟩, ⟨areaIndex (5,7,8),true,(126669/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(82673/500000)⟩, ⟨areaIndex (0,1,9),true,(101733/1000000)⟩, ⟨areaIndex (1,7,9),true,(25023/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[205, 228, 89, 182, 27, 196, 13],⟨areaIndex (0,2,7),true,(138231/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 265, 253],⟨areaIndex (0,1,3),true,(20719/62500)⟩⟩,
   .regular ⟨.polynomial 51,[1, 266, 95],⟨areaIndex (0,2,3),true,(169297/500000)⟩⟩, .regular ⟨.polynomial 2,[221, 255, 6],⟨areaIndex (3,4,7),false,(136627/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 15, 234],⟨areaIndex (1,4,9),true,(447433/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 12, 235],⟨areaIndex (2,4,9),true,(45937/125000)⟩⟩,
   .regular ⟨.polynomial 4,[247, 13, 233],⟨areaIndex (2,8,9),true,(62569/200000)⟩⟩, .regular ⟨.polynomial 6,[16, 237, 235],⟨areaIndex (4,5,9),true,(175673/500000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 236, 235],⟨areaIndex (5,8,9),true,(312669/1000000)⟩⟩, .regular ⟨.polynomial 50,[7, 272, 277, 144, 234],⟨areaIndex (0,3,5),true,(121891/500000)⟩⟩,
   .regular ⟨.polynomial 12,[264, 239, 5, 247, 216],⟨areaIndex (1,4,8),true,(161877/1000000)⟩⟩, .regular ⟨.polynomial 13,[258, 240, 5, 248, 217],⟨areaIndex (2,4,8),true,(3721/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(3721/25000)⟩, ⟨areaIndex (1,4,8),true,(161877/1000000)⟩, ⟨areaIndex (0,3,5),true,(121891/500000)⟩,
   ⟨areaIndex (5,8,9),true,(312669/1000000)⟩, ⟨areaIndex (4,5,9),true,(175673/500000)⟩, ⟨areaIndex (2,8,9),true,(62569/200000)⟩,
   ⟨areaIndex (2,4,9),true,(45937/125000)⟩, ⟨areaIndex (1,4,9),true,(447433/1000000)⟩, ⟨areaIndex (3,4,7),false,(136627/250000)⟩,
   ⟨areaIndex (0,2,3),true,(169297/500000)⟩, ⟨areaIndex (0,1,3),true,(20719/62500)⟩, ⟨areaIndex (0,2,7),true,(138231/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[280, 4, 275, 261, 226],⟨areaIndex (0,5,9),true,(571/3125)⟩⟩, .regular ⟨.polynomial 16,[92, 242, 6, 250, 84],⟨areaIndex (3,8,9),true,(15919/125000)⟩⟩,
   .regular ⟨.polynomial 45,[261, 18, 253, 13, 257, 278, 181],⟨areaIndex (0,4,7),true,(102017/500000)⟩⟩, .regular ⟨.polynomial 18,[246, 109, 256, 269, 3, 267, 21],⟨areaIndex (2,4,7),true,(147679/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[287, 243, 271, 18, 26, 257, 219],⟨areaIndex (0,2,9),true,(54133/500000)⟩⟩, .regular ⟨.polynomial 46,[283, 245, 280, 24, 213, 247, 183],⟨areaIndex (0,7,9),true,(146559/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[71, 246, 269, 25, 95, 248, 184],⟨areaIndex (1,7,9),true,(125137/1000000)⟩⟩, .regular ⟨.polynomial 53,[22, 0, 249],⟨areaIndex (1,4,9),true,(89491/200000)⟩⟩,
   .support 48 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 243] ⟨areaIndex (0,1,9),true,(4073/40000)⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[244, 110, 3, 285, 284, 260, 13],⟨areaIndex (4,5,7),true,(165359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[245, 111, 4, 286, 22, 258, 13],⟨areaIndex (5,7,8),true,(12669/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[29, 258, 107, 275, 278, 267, 16],⟨areaIndex (2,7,9),true,(63429/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(63429/500000)⟩, ⟨areaIndex (5,7,8),true,(12669/100000)⟩, ⟨areaIndex (4,5,7),true,(165359/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(4073/40000)⟩, ⟨areaIndex (1,4,9),true,(89491/200000)⟩, ⟨areaIndex (1,7,9),true,(125137/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(146559/1000000)⟩, ⟨areaIndex (0,2,9),true,(54133/500000)⟩, ⟨areaIndex (2,4,7),true,(147679/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(102017/500000)⟩, ⟨areaIndex (3,8,9),true,(15919/125000)⟩, ⟨areaIndex (0,5,9),true,(571/3125)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[236, 261, 12, 103, 118, 242],⟨areaIndex (1,3,8),false,(603829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[236, 260, 266, 118, 296, 23, 26],⟨areaIndex (0,1,7),true,(72797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[237, 261, 267, 119, 222, 16, 26],⟨areaIndex (0,5,7),true,(133519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[238, 262, 268, 120, 80, 281, 16],⟨areaIndex (1,4,7),true,(229321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[236, 260, 264, 265, 292, 13, 1],⟨areaIndex (0,7,8),true,(118453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[25, 260, 264, 266, 27, 298, 3],⟨areaIndex (0,1,8),true,(83859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[236, 259, 16, 267, 20, 293, 17],⟨areaIndex (0,5,8),true,(63361/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[237, 260, 17, 268, 285, 11],⟨areaIndex (1,4,8),true,(4047/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[237, 260, 121, 214, 29, 228, 15],⟨areaIndex (0,2,7),true,(138343/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 297, 285],⟨areaIndex (0,1,3),true,(165797/500000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 298, 127],⟨areaIndex (0,2,3),true,(169353/500000)⟩⟩, .regular ⟨.polynomial 2,[253, 287, 7],⟨areaIndex (3,4,7),false,(109301/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(109301/200000)⟩, ⟨areaIndex (0,2,3),true,(169353/500000)⟩, ⟨areaIndex (0,1,3),true,(165797/500000)⟩,
   ⟨areaIndex (0,2,7),true,(138343/1000000)⟩, ⟨areaIndex (1,4,8),true,(4047/25000)⟩, ⟨areaIndex (0,5,8),true,(63361/500000)⟩,
   ⟨areaIndex (0,1,8),true,(83859/500000)⟩, ⟨areaIndex (0,7,8),true,(118453/1000000)⟩, ⟨areaIndex (1,4,7),true,(229321/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(133519/1000000)⟩, ⟨areaIndex (0,1,7),true,(72797/500000)⟩, ⟨areaIndex (1,3,8),false,(603829/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[20, 12, 266],⟨areaIndex (2,4,9),true,(367537/1000000)⟩⟩, .regular ⟨.polynomial 4,[278, 13, 264],⟨areaIndex (2,8,9),true,(156429/500000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 268, 266],⟨areaIndex (4,5,9),true,(351359/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 267, 266],⟨areaIndex (5,8,9),true,(31269/100000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 303, 308, 175, 265],⟨areaIndex (0,3,5),true,(243811/1000000)⟩⟩, .regular ⟨.polynomial 13,[288, 270, 4, 278, 247],⟨areaIndex (2,4,8),true,(74423/500000)⟩⟩,
   .regular ⟨.polynomial 15,[310, 3, 305, 291, 256],⟨areaIndex (0,5,9),true,(45681/250000)⟩⟩, .regular ⟨.polynomial 16,[122, 272, 5, 280, 114],⟨areaIndex (3,8,9),true,(25471/200000)⟩⟩,
   .regular ⟨.polynomial 45,[291, 17, 283, 11, 287, 308, 211],⟨areaIndex (0,4,7),true,(204103/1000000)⟩⟩, .regular ⟨.polynomial 18,[276, 139, 286, 299, 3, 297, 20],⟨areaIndex (2,4,7),true,(29537/200000)⟩⟩,
   .regular ⟨.polynomial 22,[317, 273, 301, 17, 25, 287, 249],⟨areaIndex (0,2,9),true,(108317/1000000)⟩⟩, .regular ⟨.polynomial 46,[313, 275, 310, 23, 243, 277, 213],⟨areaIndex (0,7,9),true,(146563/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(146563/1000000)⟩, ⟨areaIndex (0,2,9),true,(108317/1000000)⟩, ⟨areaIndex (2,4,7),true,(29537/200000)⟩,
   ⟨areaIndex (0,4,7),true,(204103/1000000)⟩, ⟨areaIndex (3,8,9),true,(25471/200000)⟩, ⟨areaIndex (0,5,9),true,(45681/250000)⟩,
   ⟨areaIndex (2,4,8),true,(74423/500000)⟩, ⟨areaIndex (0,3,5),true,(243811/1000000)⟩, ⟨areaIndex (5,8,9),true,(31269/100000)⟩,
   ⟨areaIndex (4,5,9),true,(351359/1000000)⟩, ⟨areaIndex (2,8,9),true,(156429/500000)⟩, ⟨areaIndex (2,4,9),true,(367537/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[101, 276, 299, 24, 125, 278, 214],⟨areaIndex (1,7,9),true,(62571/500000)⟩⟩, .regular ⟨.polynomial 53,[21, 0, 279],⟨areaIndex (1,4,9),true,(447463/1000000)⟩⟩,
   .support 48 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [16, 273] ⟨areaIndex (0,1,9),true,(101853/1000000)⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[274, 140, 3, 315, 314, 290, 12],⟨areaIndex (4,5,7),true,(165361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[275, 141, 4, 316, 21, 288, 12],⟨areaIndex (5,7,8),true,(25339/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[28, 288, 137, 305, 308, 297, 15],⟨areaIndex (2,7,9),true,(126861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[266, 291, 12, 133, 148, 272],⟨areaIndex (1,3,8),false,(301911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[266, 290, 296, 148, 326, 21, 25],⟨areaIndex (0,1,7),true,(72811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[267, 291, 297, 149, 252, 15, 25],⟨areaIndex (0,5,7),true,(133527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[268, 292, 298, 150, 110, 311, 25],⟨areaIndex (1,4,7),true,(114661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[266, 290, 294, 295, 322, 13, 1],⟨areaIndex (0,7,8),true,(59233/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[23, 290, 294, 296, 25, 328, 3],⟨areaIndex (0,1,8),true,(83869/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(83869/500000)⟩, ⟨areaIndex (0,7,8),true,(59233/500000)⟩, ⟨areaIndex (1,4,7),true,(114661/500000)⟩,
   ⟨areaIndex (0,5,7),true,(133527/1000000)⟩, ⟨areaIndex (0,1,7),true,(72811/500000)⟩, ⟨areaIndex (1,3,8),false,(301911/500000)⟩,
   ⟨areaIndex (2,7,9),true,(126861/1000000)⟩, ⟨areaIndex (5,7,8),true,(25339/200000)⟩, ⟨areaIndex (4,5,7),true,(165361/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(101853/1000000)⟩, ⟨areaIndex (1,4,9),true,(447463/1000000)⟩, ⟨areaIndex (1,7,9),true,(62571/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[266, 289, 16, 297, 19, 323, 17],⟨areaIndex (0,5,8),true,(126727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[267, 290, 17, 298, 315, 11],⟨areaIndex (1,4,8),true,(161881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[267, 290, 151, 244, 27, 258, 15],⟨areaIndex (0,2,7),true,(138369/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 327, 315],⟨areaIndex (0,1,3),true,(165811/500000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 328, 157],⟨areaIndex (0,2,3),true,(84683/250000)⟩⟩, .regular ⟨.polynomial 2,[283, 317, 7],⟨areaIndex (3,4,7),false,(68313/125000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 12, 296],⟨areaIndex (2,4,9),true,(183773/500000)⟩⟩, .regular ⟨.polynomial 4,[308, 13, 294],⟨areaIndex (2,8,9),true,(312861/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 298, 296],⟨areaIndex (4,5,9),true,(351361/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 297, 296],⟨areaIndex (5,8,9),true,(62539/200000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 333, 338, 205, 295],⟨areaIndex (0,3,5),true,(12191/50000)⟩⟩, .regular ⟨.polynomial 13,[318, 300, 4, 308, 277],⟨areaIndex (2,4,8),true,(148847/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(148847/1000000)⟩, ⟨areaIndex (0,3,5),true,(12191/50000)⟩, ⟨areaIndex (5,8,9),true,(62539/200000)⟩,
   ⟨areaIndex (4,5,9),true,(351361/1000000)⟩, ⟨areaIndex (2,8,9),true,(312861/1000000)⟩, ⟨areaIndex (2,4,9),true,(183773/500000)⟩,
   ⟨areaIndex (3,4,7),false,(68313/125000)⟩, ⟨areaIndex (0,2,3),true,(84683/250000)⟩, ⟨areaIndex (0,1,3),true,(165811/500000)⟩,
   ⟨areaIndex (0,2,7),true,(138369/1000000)⟩, ⟨areaIndex (1,4,8),true,(161881/1000000)⟩, ⟨areaIndex (0,5,8),true,(126727/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 15,[340, 3, 335, 321, 286],⟨areaIndex (0,5,9),true,(7309/40000)⟩⟩, .regular ⟨.polynomial 45,[320, 16, 312, 10, 316, 337, 240],⟨areaIndex (0,4,7),true,(5103/25000)⟩⟩,
   .regular ⟨.polynomial 18,[305, 168, 315, 328, 2, 326, 19],⟨areaIndex (2,4,7),true,(147687/1000000)⟩⟩, .regular ⟨.polynomial 22,[346, 302, 330, 16, 24, 316, 278],⟨areaIndex (0,2,9),true,(108331/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[153, 303, 325, 317, 331, 23, 279],⟨areaIndex (2,5,9),true,(156953/1000000)⟩⟩, .regular ⟨.polynomial 46,[343, 305, 340, 23, 273, 307, 243],⟨areaIndex (0,7,9),true,(36641/250000)⟩⟩,
   .support 48 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [14, 301] ⟨areaIndex (0,1,9),true,(101861/1000000)⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[302, 168, 1, 343, 342, 318, 10],⟨areaIndex (4,5,7),true,(82681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[303, 169, 2, 344, 19, 316, 10],⟨areaIndex (5,7,8),true,(126697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[26, 316, 165, 333, 336, 325, 13],⟨areaIndex (2,7,9),true,(63431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[294, 319, 10, 161, 176, 300],⟨areaIndex (1,3,8),false,(603821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[294, 318, 324, 176, 354, 19, 23],⟨areaIndex (0,1,7),true,(14563/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(14563/100000)⟩, ⟨areaIndex (1,3,8),false,(603821/1000000)⟩, ⟨areaIndex (2,7,9),true,(63431/500000)⟩,
   ⟨areaIndex (5,7,8),true,(126697/1000000)⟩, ⟨areaIndex (4,5,7),true,(82681/500000)⟩, ⟨areaIndex (0,1,9),true,(101861/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(36641/250000)⟩, ⟨areaIndex (2,5,9),true,(156953/1000000)⟩, ⟨areaIndex (0,2,9),true,(108331/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(147687/1000000)⟩, ⟨areaIndex (0,4,7),true,(5103/25000)⟩, ⟨areaIndex (0,5,9),true,(7309/40000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[295, 319, 325, 177, 280, 13, 23],⟨areaIndex (0,5,7),true,(133529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[293, 317, 321, 322, 349, 11, 0],⟨areaIndex (0,7,8),true,(11847/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[20, 317, 321, 323, 22, 355, 2],⟨areaIndex (0,1,8),true,(2621/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[293, 316, 43, 324, 16, 350, 14],⟨areaIndex (0,5,8),true,(15841/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[293, 316, 177, 270, 23, 284, 12],⟨areaIndex (0,2,7),true,(1107/8000)⟩⟩, .regular ⟨.polynomial 38,[5, 353, 341],⟨areaIndex (0,1,3),true,(33163/100000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 354, 183],⟨areaIndex (0,2,3),true,(169369/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 9, 321],⟨areaIndex (2,4,9),true,(367549/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[333, 10, 319],⟨areaIndex (2,8,9),true,(156431/500000)⟩⟩, .regular ⟨.polynomial 6,[13, 323, 321],⟨areaIndex (4,5,9),true,(175681/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 322, 321],⟨areaIndex (5,8,9),true,(312697/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 358, 363, 230, 320],⟨areaIndex (0,3,5),true,(121911/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(121911/500000)⟩, ⟨areaIndex (5,8,9),true,(312697/1000000)⟩, ⟨areaIndex (4,5,9),true,(175681/500000)⟩,
   ⟨areaIndex (2,8,9),true,(156431/500000)⟩, ⟨areaIndex (2,4,9),true,(367549/1000000)⟩, ⟨areaIndex (0,2,3),true,(169369/500000)⟩,
   ⟨areaIndex (0,1,3),true,(33163/100000)⟩, ⟨areaIndex (0,2,7),true,(1107/8000)⟩, ⟨areaIndex (0,5,8),true,(15841/125000)⟩,
   ⟨areaIndex (0,1,8),true,(2621/15625)⟩, ⟨areaIndex (0,7,8),true,(11847/100000)⟩, ⟨areaIndex (0,5,7),true,(133529/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 55,[318, 262, 359, 4, 2],⟨areaIndex (0,2,4),false,(663841/1000000)⟩⟩, .regular ⟨.polynomial 56,[310, 263, 348, 5, 3],⟨areaIndex (1,2,4),false,(619441/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[319, 264, 361, 21, 4],⟨areaIndex (0,2,5),false,(28787/50000)⟩⟩, .regular ⟨.polynomial 16,[178, 328, 6, 336, 170],⟨areaIndex (3,8,9),true,(31839/250000)⟩⟩,
   .regular ⟨.polynomial 45,[347, 15, 339, 11, 343, 364, 267],⟨areaIndex (0,4,7),true,(1633/8000)⟩⟩, .regular ⟨.polynomial 22,[372, 328, 356, 15, 22, 342, 304],⟨areaIndex (0,2,9),true,(21667/200000)⟩⟩,
   .regular ⟨.polynomial 46,[368, 330, 365, 20, 298, 332, 268],⟨areaIndex (0,7,9),true,(29313/200000)⟩⟩, .regular ⟨.polynomial 27,[367, 0, 192],⟨areaIndex (0,3,9),true,(68383/200000)⟩⟩,
   .regular ⟨.polynomial 58,[3, 1, 334],⟨areaIndex (0,4,9),true,(44369/100000)⟩⟩, .regular ⟨.polynomial 31,[342, 5, 334],⟨areaIndex (3,4,9),true,(78339/250000)⟩⟩,
   .support 48 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [16, 329] ⟨areaIndex (0,1,9),true,(12733/125000)⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[319, 345, 32, 200, 327, 9],⟨areaIndex (1,2,7),false,(82067/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(82067/200000)⟩, ⟨areaIndex (0,1,9),true,(12733/125000)⟩, ⟨areaIndex (3,4,9),true,(78339/250000)⟩,
   ⟨areaIndex (0,4,9),true,(44369/100000)⟩, ⟨areaIndex (0,3,9),true,(68383/200000)⟩, ⟨areaIndex (0,7,9),true,(29313/200000)⟩,
   ⟨areaIndex (0,2,9),true,(21667/200000)⟩, ⟨areaIndex (0,4,7),true,(1633/8000)⟩, ⟨areaIndex (3,8,9),true,(31839/250000)⟩,
   ⟨areaIndex (0,2,5),false,(28787/50000)⟩, ⟨areaIndex (1,2,4),false,(619441/1000000)⟩, ⟨areaIndex (0,2,4),false,(663841/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[319, 343, 349, 201, 379, 18, 21],⟨areaIndex (0,1,7),true,(4551/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[320, 344, 350, 202, 305, 13, 21],⟨areaIndex (0,5,7),true,(13353/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,9, true⟩,[319, 337, 28, 351, 8, 257],⟨areaIndex (0,7,9),false,(468189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[319, 343, 347, 348, 375, 10, 1],⟨areaIndex (0,7,8),true,(118471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[318, 341, 12, 349, 247, 7],⟨areaIndex (0,4,8),true,(123409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[318, 341, 202, 295, 22, 309, 11],⟨areaIndex (0,2,7),true,(138377/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 378, 366],⟨areaIndex (0,1,3),true,(20727/62500)⟩⟩, .regular ⟨.polynomial 51,[1, 379, 208],⟨areaIndex (0,2,3),true,(16937/50000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 379, 384, 251, 341],⟨areaIndex (0,3,5),true,(243823/1000000)⟩⟩, .regular ⟨.polynomial 45,[364, 7, 356, 3, 360, 381, 284],⟨areaIndex (0,4,7),true,(102063/500000)⟩⟩,
   .regular ⟨.polynomial 22,[389, 345, 373, 6, 11, 359, 321],⟨areaIndex (0,2,9),true,(108337/1000000)⟩⟩, .regular ⟨.polynomial 59,[4, 344, 337],⟨areaIndex (0,3,4),false,(166031/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(166031/200000)⟩, ⟨areaIndex (0,2,9),true,(108337/1000000)⟩, ⟨areaIndex (0,4,7),true,(102063/500000)⟩,
   ⟨areaIndex (0,3,5),true,(243823/1000000)⟩, ⟨areaIndex (0,2,3),true,(16937/50000)⟩, ⟨areaIndex (0,1,3),true,(20727/62500)⟩,
   ⟨areaIndex (0,2,7),true,(138377/1000000)⟩, ⟨areaIndex (0,4,8),true,(123409/1000000)⟩, ⟨areaIndex (0,7,8),true,(118471/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(468189/1000000)⟩, ⟨areaIndex (0,5,7),true,(13353/100000)⟩, ⟨areaIndex (0,1,7),true,(4551/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 58,[2, 17, 350],⟨areaIndex (0,4,9),true,(443691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[339, 359, 63, 373, 346, 1],⟨areaIndex (0,4,7),false,(56879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, false⟩,[340, 359, 60, 202, 347, 2],⟨areaIndex (0,4,8),false,(247097/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(247097/500000)⟩, ⟨areaIndex (0,4,7),false,(56879/100000)⟩, ⟨areaIndex (0,4,9),true,(443691/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(20727/62500)⟩, ⟨areaIndex (0,1,3),false,(152637686183/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(292961/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),false,(190247/500000)⟩,
   ⟨areaIndex (0,2,3),true,(16937/50000)⟩, ⟨areaIndex (0,2,4),true,(6183591147/25000000000)⟩, ⟨areaIndex (0,2,4),false,(663841/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(108041/1000000)⟩, ⟨areaIndex (0,2,5),false,(28787/50000)⟩, ⟨areaIndex (0,2,9),true,(108337/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(125989761/250000000)⟩, ⟨areaIndex (0,3,4),true,(10911/25000)⟩, ⟨areaIndex (0,3,4),false,(166031/200000)⟩,
   ⟨areaIndex (0,3,5),true,(243823/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(12323/62500)⟩,
   ⟨areaIndex (0,3,9),true,(68383/200000)⟩, ⟨areaIndex (0,3,9),false,(708773/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(56879/100000)⟩, ⟨areaIndex (0,4,8),true,(123409/1000000)⟩, ⟨areaIndex (0,4,8),false,(247097/500000)⟩,
   ⟨areaIndex (0,4,9),true,(443691/1000000)⟩, ⟨areaIndex (0,7,9),true,(29313/200000)⟩, ⟨areaIndex (0,7,9),false,(468189/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(25751/250000)⟩, ⟨areaIndex (1,2,3),false,(38488311873/62500000000)⟩, ⟨areaIndex (1,2,4),true,(129827/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(38488311873/62500000000)⟩, ⟨areaIndex (1,2,7),true,(3989/40000)⟩, ⟨areaIndex (1,2,7),false,(82067/200000)⟩,
   ⟨areaIndex (1,2,8),true,(107509/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(707039/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(434413/500000)⟩, ⟨areaIndex (1,3,5),true,(111569/250000)⟩, ⟨areaIndex (1,3,5),false,(52177/62500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),false,(603821/1000000)⟩, ⟨areaIndex (1,3,9),false,(307900205249/500000000000)⟩,
   ⟨areaIndex (1,4,5),true,(65587/500000)⟩, ⟨areaIndex (1,4,5),false,(292961/1000000)⟩, ⟨areaIndex (1,4,7),true,(114661/500000)⟩,
   ⟨areaIndex (1,4,7),false,(248413/500000)⟩, ⟨areaIndex (1,4,9),false,(434413/500000)⟩, ⟨areaIndex (1,5,9),true,(224244457351/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,5),true,(111569/250000)⟩, ⟨areaIndex (2,3,7),true,(107363/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(293363/1000000)⟩, ⟨areaIndex (2,3,8),false,(35882307383/62500000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(147687/1000000)⟩, ⟨areaIndex (2,4,7),false,(43239/100000)⟩,
   ⟨areaIndex (2,4,8),true,(148847/1000000)⟩, ⟨areaIndex (2,4,8),false,(442687/1000000)⟩, ⟨areaIndex (2,4,9),true,(367549/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(371906250461/500000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(63431/500000)⟩,
   ⟨areaIndex (2,7,9),false,(93399/250000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),false,(68313/125000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(78339/250000)⟩,
   ⟨areaIndex (3,4,9),false,(331627579457/500000000000)⟩, ⟨areaIndex (3,5,7),true,(159731/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(31839/250000)⟩, ⟨areaIndex (3,8,9),false,(59657/125000)⟩,
   ⟨areaIndex (4,5,7),true,(82681/500000)⟩, ⟨areaIndex (4,5,7),false,(7973/20000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(175681/500000)⟩, ⟨areaIndex (4,5,9),false,(647535092537/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(126697/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(312697/1000000)⟩, ⟨areaIndex (5,8,9),false,(579447/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmmStage2
