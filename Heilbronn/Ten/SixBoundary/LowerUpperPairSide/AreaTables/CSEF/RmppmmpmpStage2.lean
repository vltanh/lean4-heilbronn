module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmmpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1761/12500),(482671/1000000)), ((33489/250000),(5623/20000)), ((93/250),(434019/500000)), ((429539/1000000),(83501/100000)), ((33489/250000),(5623/20000)), ((246671/500000),(83501/100000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((91943/200000),(353279/500000)), ((47211/200000),(534873/1000000)), ((339179/1000000),(702909/1000000)), ((108293/200000),(857419/1000000)), ((369361/500000),(1)), ((12667/100000),(29959/62500))]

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
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(762184791/1250000000)⟩, ⟨areaIndex (3,7,9),false,(3827054769/10000000000)⟩, ⟨areaIndex (3,4,9),false,(32828093209/50000000000)⟩,
   ⟨areaIndex (3,4,5),false,(10491924269/20000000000)⟩, ⟨areaIndex (2,8,9),false,(34636980089/62500000000)⟩, ⟨areaIndex (2,7,9),false,(6495787699/20000000000)⟩,
   ⟨areaIndex (2,5,9),false,(87837781/125000000)⟩, ⟨areaIndex (2,4,9),false,(11595390049/15625000000)⟩, ⟨areaIndex (2,3,9),false,(5560469/12500000)⟩,
   ⟨areaIndex (2,3,8),false,(56586499521/100000000000)⟩, ⟨areaIndex (2,3,5),false,(83501/100000)⟩, ⟨areaIndex (2,3,4),false,(20669228011/25000000000)⟩,
   ⟨areaIndex (1,5,9),false,(98420800663/125000000000)⟩, ⟨areaIndex (1,4,9),false,(216511/250000)⟩, ⟨areaIndex (1,4,5),false,(5623/20000)⟩,
   ⟨areaIndex (1,3,9),false,(7668170087/12500000000)⟩, ⟨areaIndex (1,3,8),false,(654411298239/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(83501/100000)⟩,
   ⟨areaIndex (1,3,4),false,(216511/250000)⟩, ⟨areaIndex (1,2,3),false,(30648290541/50000000000)⟩, ⟨areaIndex (0,5,9),false,(69413/100000)⟩,
   ⟨areaIndex (0,4,9),false,(1726230283/2000000000)⟩, ⟨areaIndex (0,1,4),false,(5623/20000)⟩, ⟨areaIndex (0,1,3),false,(11634622197/20000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(4330771989/25000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(3861511937/25000000000)⟩,
   ⟨areaIndex (1,4,9),true,(114393/250000)⟩, ⟨areaIndex (1,4,5),true,(33489/250000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(9508075731/20000000000)⟩, ⟨areaIndex (1,3,4),true,(14377/20000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),true,(44629461787/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(8365377803/20000000000)⟩, ⟨areaIndex (0,2,4),true,(64275766119/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(33489/250000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (762184791/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (3827054769/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (32828093209/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (10491924269/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (34636980089/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (6495787699/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (87837781/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (11595390049/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (5560469/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (56586499521/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (83501/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (20669228011/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (98420800663/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (216511/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (5623/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (7668170087/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (654411298239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (83501/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (216511/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (30648290541/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (69413/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1726230283/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (5623/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (11634622197/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (4330771989/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (3861511937/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (114393/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (33489/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (9508075731/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (14377/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (44629461787/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (8365377803/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (64275766119/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (33489/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 8 1 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 8 0 1 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 1 2 3 4

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,8,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 7 0 1 3 4

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,5,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (2,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 7 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,2,3,7)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,1,3,4)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,3,4,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 7 0 1 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 8 0 2 3 4

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,3,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 7 8 0 1 2 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 8 9 2 3 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,3,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,4,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,4,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,5,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((1),[(3,4,9),(3,4,5)]), ((-1156/625),[(3,4,9)]), ((1156/625),[(3,5,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 5)
        (c := 0) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[44, 43, 25],⟨areaIndex (1,5,9),true,(17023/50000)⟩⟩, .regular ⟨.polynomial 1,[12, 42, 33],⟨areaIndex (2,4,8),false,(45477/100000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 34, 28],⟨areaIndex (3,8,9),false,(235281/500000)⟩⟩, .regular ⟨.polynomial 3,[69, 61, 66, 65, 25],⟨areaIndex (0,2,5),true,(3619/31250)⟩⟩,
   .regular ⟨.polynomial 4,[70, 54, 68, 58, 27],⟨areaIndex (1,2,4),true,(8521/62500)⟩⟩, .regular ⟨.polynomial 5,[0, 45, 56, 47, 12],⟨areaIndex (1,2,3),true,(104057/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 39, 54, 48, 24],⟨areaIndex (2,3,7),true,(108047/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 33, 52, 39, 9],⟨areaIndex (1,4,8),true,(41659/250000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 34, 46, 40, 10],⟨areaIndex (2,4,8),true,(68911/500000)⟩⟩, .regular ⟨.polynomial 9,[72, 43, 67, 58, 23],⟨areaIndex (0,3,5),true,(31193/125000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 36, 45, 42, 8],⟨areaIndex (3,8,9),true,(11411/100000)⟩⟩, .regular ⟨.polynomial 11,[38, 5, 48, 61, 2, 59, 27],⟨areaIndex (2,4,7),true,(136531/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(136531/1000000)⟩, ⟨areaIndex (3,8,9),true,(11411/100000)⟩, ⟨areaIndex (0,3,5),true,(31193/125000)⟩,
   ⟨areaIndex (2,4,8),true,(68911/500000)⟩, ⟨areaIndex (1,4,8),true,(41659/250000)⟩, ⟨areaIndex (2,3,7),true,(108047/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(104057/1000000)⟩, ⟨areaIndex (1,2,4),true,(8521/62500)⟩, ⟨areaIndex (0,2,5),true,(3619/31250)⟩,
   ⟨areaIndex (3,8,9),false,(235281/500000)⟩, ⟨areaIndex (2,4,8),false,(45477/100000)⟩, ⟨areaIndex (1,5,9),true,(17023/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 74, 67, 51, 68, 0, 19],⟨areaIndex (0,5,7),true,(52629/500000)⟩⟩, .regular ⟨.polynomial 13,[47, 66, 59, 6, 62, 1, 31],⟨areaIndex (2,5,7),true,(121619/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 51, 47, 66, 62, 5, 23],⟨areaIndex (1,4,7),true,(186647/1000000)⟩⟩, .regular ⟨.polynomial 15,[79, 46, 73, 62, 78, 47, 29],⟨areaIndex (0,3,8),true,(83681/500000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 43, 66, 53, 11, 46, 27],⟨areaIndex (1,7,8),true,(107901/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 42, 51, 53, 56, 46, 27],⟨areaIndex (4,7,9),true,(63831/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 73, 43],⟨areaIndex (0,5,9),true,(145629/500000)⟩⟩, .regular ⟨.polynomial 19,[37, 11, 51],⟨areaIndex (1,3,8),false,(75801/125000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 3, 50],⟨areaIndex (1,3,8),true,(293901/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 58, 51],⟨areaIndex (2,3,8),true,(294047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 58, 4],⟨areaIndex (2,4,9),true,(357193/1000000)⟩⟩, .regular ⟨.polynomial 23,[55, 12, 49],⟨areaIndex (3,4,9),true,(30011/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(30011/100000)⟩, ⟨areaIndex (2,4,9),true,(357193/1000000)⟩, ⟨areaIndex (2,3,8),true,(294047/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(293901/1000000)⟩, ⟨areaIndex (1,3,8),false,(75801/125000)⟩, ⟨areaIndex (0,5,9),true,(145629/500000)⟩,
   ⟨areaIndex (4,7,9),true,(63831/500000)⟩, ⟨areaIndex (1,7,8),true,(107901/1000000)⟩, ⟨areaIndex (0,3,8),true,(83681/500000)⟩,
   ⟨areaIndex (1,4,7),true,(186647/1000000)⟩, ⟨areaIndex (2,5,7),true,(121619/1000000)⟩, ⟨areaIndex (0,5,7),true,(52629/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [83, 47] ⟨areaIndex (1,3,9),true,(60173/500000)⟩, .regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(104057/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[60],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[69],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[49, 10, 83, 85, 94, 23, 79],⟨areaIndex (1,2,7),true,(97669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[49, 54, 84, 16, 90, 63, 5],⟨areaIndex (3,4,7),true,(15043/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[50, 55, 85, 17, 14, 61, 19],⟨areaIndex (3,7,8),true,(26541/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[49, 1, 16, 79, 25, 73],⟨areaIndex (2,3,7),true,(55337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[50, 64, 24, 11, 95, 22, 90],⟨areaIndex (0,5,8),true,(1539/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[51, 65, 25, 12, 8, 9],⟨areaIndex (3,8,9),true,(7173/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 3, 17, 82, 85, 74, 69],⟨areaIndex (2,7,9),true,(4861/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[47, 60, 78, 79, 85, 69, 11],⟨areaIndex (3,4,7),true,(167547/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(167547/500000)⟩, ⟨areaIndex (2,7,9),true,(4861/40000)⟩, ⟨areaIndex (3,8,9),true,(7173/62500)⟩,
   ⟨areaIndex (0,5,8),true,(1539/12500)⟩, ⟨areaIndex (2,3,7),true,(55337/500000)⟩, ⟨areaIndex (3,7,8),true,(26541/250000)⟩,
   ⟨areaIndex (3,4,7),true,(15043/50000)⟩, ⟨areaIndex (1,2,7),true,(97669/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(104057/1000000)⟩, ⟨areaIndex (1,3,9),true,(60173/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[48, 61, 79, 80, 15, 67, 2],⟨areaIndex (3,7,8),true,(120999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[49, 62, 80, 81, 29, 65, 63],⟨areaIndex (4,7,8),true,(101697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[49, 2, 26, 6, 49],⟨areaIndex (3,4,7),false,(115913/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[50, 71, 30, 17, 105, 104, 103],⟨areaIndex (0,1,8),true,(34643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[51, 72, 31, 18, 14, 89, 86],⟨areaIndex (1,5,8),true,(88297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[52, 73, 32, 19, 52],⟨areaIndex (2,4,8),false,(439723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[53, 74, 33, 20, 82, 18],⟨areaIndex (3,8,9),true,(117197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[52, 6, 80, 11, 109, 108, 3],⟨areaIndex (0,1,7),true,(66241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[53, 7, 81, 12, 39, 94, 36],⟨areaIndex (1,4,7),true,(118999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[54, 8, 82, 13, 19, 94, 4],⟨areaIndex (1,5,7),true,(89637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[55, 9, 83, 14, 88, 37],⟨areaIndex (2,4,7),true,(70507/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[53, 72, 12, 33, 89, 81, 23],⟨areaIndex (3,4,7),true,(337577/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(337577/1000000)⟩, ⟨areaIndex (2,4,7),true,(70507/500000)⟩, ⟨areaIndex (1,5,7),true,(89637/500000)⟩,
   ⟨areaIndex (1,4,7),true,(118999/500000)⟩, ⟨areaIndex (0,1,7),true,(66241/500000)⟩, ⟨areaIndex (3,8,9),true,(117197/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(439723/1000000)⟩, ⟨areaIndex (1,5,8),true,(88297/500000)⟩, ⟨areaIndex (0,1,8),true,(34643/250000)⟩,
   ⟨areaIndex (3,4,7),false,(115913/200000)⟩, ⟨areaIndex (4,7,8),true,(101697/1000000)⟩, ⟨areaIndex (3,7,8),true,(120999/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[54, 73, 13, 34, 26, 79, 5],⟨areaIndex (3,7,8),true,(24759/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[53, 73, 14, 86, 45, 16, 30],⟨areaIndex (0,5,7),true,(73427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[53, 78, 81, 82, 79, 32, 75],⟨areaIndex (7,8,9),true,(12393/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[12, 13, 2, 83, 116, 115, 7],⟨areaIndex (0,1,8),true,(79253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[54, 78, 9, 84, 70, 27],⟨areaIndex (1,3,8),false,(603653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[55, 79, 10, 85, 102, 99, 52],⟨areaIndex (1,5,8),true,(211571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[56, 80, 11, 86, 96, 31],⟨areaIndex (2,4,8),true,(74449/500000)⟩⟩, .regular ⟨.polynomial 28,[92, 17],⟨areaIndex (2,3,4),true,(701547/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 116, 104],⟨areaIndex (0,1,3),true,(159241/500000)⟩⟩, .regular ⟨.polynomial 30,[7, 112, 82],⟨areaIndex (0,5,9),true,(166427/500000)⟩⟩,
   .regular ⟨.polynomial 31,[76, 106, 13],⟨areaIndex (3,4,7),false,(267523/500000)⟩⟩, .regular ⟨.polynomial 32,[27, 96, 10],⟨areaIndex (2,3,8),true,(327469/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(327469/1000000)⟩, ⟨areaIndex (3,4,7),false,(267523/500000)⟩, ⟨areaIndex (0,5,9),true,(166427/500000)⟩,
   ⟨areaIndex (0,1,3),true,(159241/500000)⟩, ⟨areaIndex (2,3,4),true,(701547/1000000)⟩, ⟨areaIndex (2,4,8),true,(74449/500000)⟩,
   ⟨areaIndex (1,5,8),true,(211571/1000000)⟩, ⟨areaIndex (1,3,8),false,(603653/1000000)⟩, ⟨areaIndex (0,1,8),true,(79253/500000)⟩,
   ⟨areaIndex (7,8,9),true,(12393/125000)⟩, ⟨areaIndex (0,5,7),true,(73427/500000)⟩, ⟨areaIndex (3,7,8),true,(24759/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[13, 25, 42],⟨areaIndex (2,4,9),true,(390201/1000000)⟩⟩, .regular ⟨.polynomial 34,[98, 26, 10],⟨areaIndex (2,8,9),true,(313669/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[94, 19, 88],⟨areaIndex (3,4,9),true,(303197/1000000)⟩⟩, .regular ⟨.polynomial 4,[129, 113, 127, 57, 86],⟨areaIndex (1,2,4),true,(69441/500000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 104, 115, 8, 71],⟨areaIndex (1,2,3),true,(105321/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 102, 33, 10, 74],⟨areaIndex (2,4,7),true,(144421/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 18, 114, 10, 84],⟨areaIndex (2,3,7),true,(29097/250000)⟩⟩, .regular ⟨.polynomial 36,[129, 101, 125, 11, 39],⟨areaIndex (0,3,4),true,(27977/62500)⟩⟩,
   .regular ⟨.polynomial 37,[86, 40, 114, 12, 102],⟨areaIndex (1,2,4),false,(306511/500000)⟩⟩, .regular ⟨.polynomial 38,[119, 31, 24, 101, 10],⟨areaIndex (1,4,8),true,(89/500)⟩⟩,
   .regular ⟨.polynomial 39,[14, 32, 4, 102, 11],⟨areaIndex (2,4,8),true,(79223/500000)⟩⟩, .regular ⟨.polynomial 10,[11, 97, 9, 103, 29],⟨areaIndex (3,8,9),true,(67799/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(67799/500000)⟩, ⟨areaIndex (2,4,8),true,(79223/500000)⟩, ⟨areaIndex (1,4,8),true,(89/500)⟩,
   ⟨areaIndex (1,2,4),false,(306511/500000)⟩, ⟨areaIndex (0,3,4),true,(27977/62500)⟩, ⟨areaIndex (2,3,7),true,(29097/250000)⟩,
   ⟨areaIndex (2,4,7),true,(144421/1000000)⟩, ⟨areaIndex (1,2,3),true,(105321/1000000)⟩, ⟨areaIndex (1,2,4),true,(69441/500000)⟩,
   ⟨areaIndex (3,4,9),true,(303197/1000000)⟩, ⟨areaIndex (2,8,9),true,(313669/1000000)⟩, ⟨areaIndex (2,4,9),true,(390201/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[34, 7, 109, 122, 1, 120, 19],⟨areaIndex (2,4,7),true,(152901/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 44, 12, 121, 113, 28, 84],⟨areaIndex (1,7,9),true,(106481/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 1, 6, 45, 138, 7, 92],⟨areaIndex (0,2,7),true,(15589/125000)⟩⟩, .regular ⟨.polynomial 13,[109, 46, 121, 8, 124, 2, 93],⟨areaIndex (2,5,7),true,(133399/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 38, 126, 113, 12, 27, 87],⟨areaIndex (1,7,8),true,(11461/100000)⟩⟩, .regular ⟨.polynomial 17,[21, 102, 111, 42, 116, 106, 50],⟨areaIndex (4,7,9),true,(159861/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[126, 1, 29],⟨areaIndex (1,3,8),true,(66281/200000)⟩⟩, .regular ⟨.polynomial 42,[33, 5, 104],⟨areaIndex (1,5,9),true,(75751/200000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 117, 31],⟨areaIndex (2,3,8),true,(333183/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 46, 3],⟨areaIndex (2,4,9),true,(434287/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[114, 10, 108],⟨areaIndex (3,4,9),true,(160799/500000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (1,2,5),true,(105321/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(105321/1000000)⟩, ⟨areaIndex (3,4,9),true,(160799/500000)⟩, ⟨areaIndex (2,4,9),true,(434287/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(333183/1000000)⟩, ⟨areaIndex (1,5,9),true,(75751/200000)⟩, ⟨areaIndex (1,3,8),true,(66281/200000)⟩,
   ⟨areaIndex (4,7,9),true,(159861/1000000)⟩, ⟨areaIndex (1,7,8),true,(11461/100000)⟩, ⟨areaIndex (2,5,7),true,(133399/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(15589/125000)⟩, ⟨areaIndex (1,7,9),true,(106481/1000000)⟩, ⟨areaIndex (2,4,7),true,(152901/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[28],⟨areaIndex (2,4,5),false,(298453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[106, 7, 140, 142, 151, 21, 136],⟨areaIndex (1,2,7),true,(97943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[104, 38, 41, 134, 137, 126, 4],⟨areaIndex (2,7,9),true,(129649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[105, 119, 17, 8, 62, 4],⟨areaIndex (3,8,9),true,(135987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[101, 10, 14, 43, 151, 146, 30],⟨areaIndex (0,5,7),true,(79457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[101, 114, 15, 43, 139, 123, 6],⟨areaIndex (3,4,7),true,(85163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[102, 115, 16, 44, 11, 121, 2],⟨areaIndex (3,7,8),true,(65473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[103, 116, 17, 45, 21, 119, 117],⟨areaIndex (4,7,8),true,(103039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[103, 2, 19, 25, 111, 23],⟨areaIndex (1,2,7),false,(36043/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[104, 125, 22, 12, 28, 111],⟨areaIndex (1,3,8),false,(590807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[105, 126, 23, 13, 105],⟨areaIndex (2,4,8),false,(400587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[106, 127, 24, 14, 135, 12],⟨areaIndex (3,8,9),true,(140063/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(140063/1000000)⟩, ⟨areaIndex (2,4,8),false,(400587/1000000)⟩, ⟨areaIndex (1,3,8),false,(590807/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(36043/100000)⟩, ⟨areaIndex (4,7,8),true,(103039/1000000)⟩, ⟨areaIndex (3,7,8),true,(65473/500000)⟩,
   ⟨areaIndex (3,4,7),true,(85163/250000)⟩, ⟨areaIndex (0,5,7),true,(79457/500000)⟩, ⟨areaIndex (3,8,9),true,(135987/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(129649/1000000)⟩, ⟨areaIndex (1,2,7),true,(97943/1000000)⟩, ⟨areaIndex (2,4,5),false,(298453/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[105, 5, 133, 29, 162, 39, 44],⟨areaIndex (0,1,7),true,(143531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[106, 6, 134, 30, 33, 147, 27],⟨areaIndex (1,4,7),true,(48449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[107, 7, 135, 31, 14, 147, 44],⟨areaIndex (1,5,7),true,(187997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[105, 124, 12, 23, 43, 133, 16],⟨areaIndex (3,4,7),true,(343009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[106, 125, 13, 24, 19, 131, 4],⟨areaIndex (3,7,8),true,(133721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[104, 129, 132, 133, 130, 23, 126],⟨areaIndex (7,8,9),true,(104853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[43, 10, 1, 134, 45, 166, 5],⟨areaIndex (0,1,8),true,(42789/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[105, 129, 7, 135, 152, 149, 23],⟨areaIndex (1,5,8),true,(54249/250000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 12],⟨areaIndex (1,3,4),true,(724499/1000000)⟩⟩, .regular ⟨.polynomial 28,[142, 13],⟨areaIndex (2,3,4),true,(702889/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 166, 154],⟨areaIndex (0,1,3),true,(329531/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 162, 132],⟨areaIndex (0,5,9),true,(172457/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(172457/500000)⟩, ⟨areaIndex (0,1,3),true,(329531/1000000)⟩, ⟨areaIndex (2,3,4),true,(702889/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(724499/1000000)⟩, ⟨areaIndex (1,5,8),true,(54249/250000)⟩, ⟨areaIndex (0,1,8),true,(42789/250000)⟩,
   ⟨areaIndex (7,8,9),true,(104853/1000000)⟩, ⟨areaIndex (3,7,8),true,(133721/1000000)⟩, ⟨areaIndex (3,4,7),true,(343009/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(187997/1000000)⟩, ⟨areaIndex (1,4,7),true,(48449/200000)⟩, ⟨areaIndex (0,1,7),true,(143531/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[126, 156, 10],⟨areaIndex (3,4,7),false,(530799/1000000)⟩⟩, .regular ⟨.polynomial 44,[120, 36, 9],⟨areaIndex (2,3,7),false,(16543/50000)⟩⟩,
   .regular ⟨.polynomial 32,[43, 147, 9],⟨areaIndex (2,3,8),true,(343109/1000000)⟩⟩, .regular ⟨.polynomial 33,[38, 24, 33],⟨areaIndex (2,4,9),true,(442411/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[149, 25, 10],⟨areaIndex (2,8,9),true,(163751/500000)⟩⟩, .regular ⟨.polynomial 2,[145, 17, 139],⟨areaIndex (3,4,9),true,(326063/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[180, 9, 178, 49, 137],⟨areaIndex (1,2,4),true,(35019/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 155, 166, 9, 122],⟨areaIndex (1,2,3),true,(105639/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 16, 164, 10, 134],⟨areaIndex (2,3,7),true,(117319/1000000)⟩⟩, .regular ⟨.polynomial 36,[179, 151, 175, 11, 32],⟨areaIndex (0,3,4),true,(45937/100000)⟩⟩,
   .regular ⟨.polynomial 37,[136, 33, 164, 12, 152],⟨areaIndex (1,2,4),false,(588951/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 27, 21, 151, 10],⟨areaIndex (1,4,8),true,(183083/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(183083/1000000)⟩, ⟨areaIndex (1,2,4),false,(588951/1000000)⟩, ⟨areaIndex (0,3,4),true,(45937/100000)⟩,
   ⟨areaIndex (2,3,7),true,(117319/1000000)⟩, ⟨areaIndex (1,2,3),true,(105639/1000000)⟩, ⟨areaIndex (1,2,4),true,(35019/250000)⟩,
   ⟨areaIndex (3,4,9),true,(326063/1000000)⟩, ⟨areaIndex (2,8,9),true,(163751/500000)⟩, ⟨areaIndex (2,4,9),true,(442411/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(343109/1000000)⟩, ⟨areaIndex (2,3,7),false,(16543/50000)⟩, ⟨areaIndex (3,4,7),false,(530799/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[14, 28, 47, 152, 11],⟨areaIndex (2,4,8),true,(81617/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 147, 8, 153, 26],⟨areaIndex (3,8,9),true,(19461/125000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 33, 156, 47, 161, 182, 95],⟨areaIndex (0,4,7),true,(9021/40000)⟩⟩, .regular ⟨.polynomial 11,[31, 7, 160, 18, 2, 171, 29],⟨areaIndex (2,4,7),true,(158163/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 38, 12, 172, 164, 26, 135],⟨areaIndex (1,7,9),true,(115641/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 1, 7, 39, 189, 8, 143],⟨areaIndex (0,2,7),true,(65139/500000)⟩⟩,
   .regular ⟨.polynomial 13,[160, 40, 172, 9, 175, 2, 144],⟨areaIndex (2,5,7),true,(3413/25000)⟩⟩, .regular ⟨.polynomial 16,[11, 35, 22, 164, 12, 26, 138],⟨areaIndex (1,7,8),true,(117317/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 153, 162, 41, 167, 157, 101],⟨areaIndex (4,7,9),true,(163177/1000000)⟩⟩, .regular ⟨.polynomial 46,[36, 177, 19],⟨areaIndex (1,2,3),false,(59829/100000)⟩⟩,
   .regular ⟨.polynomial 20,[178, 2, 29],⟨areaIndex (1,3,8),true,(172019/500000)⟩⟩, .regular ⟨.polynomial 42,[32, 6, 156],⟨areaIndex (1,5,9),true,(198319/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(198319/500000)⟩, ⟨areaIndex (1,3,8),true,(172019/500000)⟩, ⟨areaIndex (1,2,3),false,(59829/100000)⟩,
   ⟨areaIndex (4,7,9),true,(163177/1000000)⟩, ⟨areaIndex (1,7,8),true,(117317/1000000)⟩, ⟨areaIndex (2,5,7),true,(3413/25000)⟩,
   ⟨areaIndex (0,2,7),true,(65139/500000)⟩, ⟨areaIndex (1,7,9),true,(115641/1000000)⟩, ⟨areaIndex (2,4,7),true,(158163/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(9021/40000)⟩, ⟨areaIndex (3,8,9),true,(19461/125000)⟩, ⟨areaIndex (2,4,8),true,(81617/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[15, 169, 31],⟨areaIndex (2,3,8),true,(8601/25000)⟩⟩, .regular ⟨.polynomial 22,[9, 46, 4],⟨areaIndex (2,4,9),true,(450989/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[166, 12, 160],⟨areaIndex (3,4,9),true,(42711/125000)⟩⟩, .regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(105639/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[30],⟨areaIndex (2,4,5),false,(297111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[158, 8, 192, 14, 203, 22, 188],⟨areaIndex (1,2,7),true,(12259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[156, 38, 40, 186, 189, 178, 4],⟨areaIndex (2,7,9),true,(65721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[152, 10, 14, 41, 202, 197, 31],⟨areaIndex (0,5,7),true,(163463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[152, 165, 15, 41, 35, 174, 5],⟨areaIndex (3,4,7),true,(86647/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[153, 166, 16, 42, 10, 172, 19],⟨areaIndex (3,7,8),true,(137619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[154, 167, 17, 43, 22, 170, 168],⟨areaIndex (4,7,8),true,(2591/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[154, 2, 19, 26, 13, 24],⟨areaIndex (1,2,7),false,(173079/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(173079/500000)⟩, ⟨areaIndex (4,7,8),true,(2591/25000)⟩, ⟨areaIndex (3,7,8),true,(137619/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(86647/250000)⟩, ⟨areaIndex (0,5,7),true,(163463/1000000)⟩, ⟨areaIndex (2,7,9),true,(65721/500000)⟩,
   ⟨areaIndex (1,2,7),true,(12259/125000)⟩, ⟨areaIndex (2,4,5),false,(297111/1000000)⟩, ⟨areaIndex (1,2,5),true,(105639/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(42711/125000)⟩, ⟨areaIndex (2,4,9),true,(450989/1000000)⟩, ⟨areaIndex (2,3,8),true,(8601/25000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[155, 176, 23, 11, 28, 162],⟨areaIndex (1,3,8),false,(117151/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[156, 177, 24, 12, 156],⟨areaIndex (2,4,8),false,(38973/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[155, 4, 183, 29, 212, 39, 43],⟨areaIndex (0,1,7),true,(148077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[156, 5, 184, 30, 32, 42, 27],⟨areaIndex (1,4,7),true,(122521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[157, 6, 185, 31, 12, 197, 44],⟨areaIndex (1,5,7),true,(189497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[155, 174, 10, 22, 43, 183, 14],⟨areaIndex (3,4,7),true,(347279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[156, 175, 11, 23, 17, 181, 28],⟨areaIndex (3,7,8),true,(138403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[154, 179, 182, 183, 180, 22, 176],⟨areaIndex (7,8,9),true,(659/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[43, 9, 1, 184, 45, 216, 5],⟨areaIndex (0,1,8),true,(21827/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[155, 179, 31, 185, 202, 199, 21],⟨areaIndex (1,5,8),true,(219529/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[26, 11],⟨areaIndex (1,3,4),true,(727807/1000000)⟩⟩, .regular ⟨.polynomial 28,[192, 12],⟨areaIndex (2,3,4),true,(70349/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(70349/100000)⟩, ⟨areaIndex (1,3,4),true,(727807/1000000)⟩, ⟨areaIndex (1,5,8),true,(219529/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(21827/125000)⟩, ⟨areaIndex (7,8,9),true,(659/6250)⟩, ⟨areaIndex (3,7,8),true,(138403/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(347279/1000000)⟩, ⟨areaIndex (1,5,7),true,(189497/1000000)⟩, ⟨areaIndex (1,4,7),true,(122521/500000)⟩,
   ⟨areaIndex (0,1,7),true,(148077/1000000)⟩, ⟨areaIndex (2,4,8),false,(38973/100000)⟩, ⟨areaIndex (1,3,8),false,(117151/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[9, 216, 204],⟨areaIndex (0,1,3),true,(334077/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 212, 182],⟨areaIndex (0,5,9),true,(349463/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[176, 206, 10],⟨areaIndex (3,4,7),false,(264001/500000)⟩⟩, .regular ⟨.polynomial 44,[170, 35, 9],⟨areaIndex (2,3,7),false,(20083/62500)⟩⟩,
   .regular ⟨.polynomial 32,[43, 197, 9],⟨areaIndex (2,3,8),true,(174361/500000)⟩⟩, .regular ⟨.polynomial 33,[37, 22, 32],⟨areaIndex (2,4,9),true,(226391/500000)⟩⟩,
   .regular ⟨.polynomial 34,[199, 23, 10],⟨areaIndex (2,8,9),true,(164941/500000)⟩⟩, .regular ⟨.polynomial 4,[229, 8, 227, 47, 186],⟨areaIndex (1,2,4),true,(70339/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 210, 227, 9, 181],⟨areaIndex (0,1,4),true,(67327/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 205, 216, 9, 172],⟨areaIndex (1,2,3),true,(10579/100000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 16, 214, 10, 184],⟨areaIndex (2,3,7),true,(23593/200000)⟩⟩, .regular ⟨.polynomial 36,[229, 201, 225, 11, 30],⟨areaIndex (0,3,4),true,(461633/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(461633/1000000)⟩, ⟨areaIndex (2,3,7),true,(23593/200000)⟩, ⟨areaIndex (1,2,3),true,(10579/100000)⟩,
   ⟨areaIndex (0,1,4),true,(67327/500000)⟩, ⟨areaIndex (1,2,4),true,(70339/500000)⟩, ⟨areaIndex (2,8,9),true,(164941/500000)⟩,
   ⟨areaIndex (2,4,9),true,(226391/500000)⟩, ⟨areaIndex (2,3,8),true,(174361/500000)⟩, ⟨areaIndex (2,3,7),false,(20083/62500)⟩,
   ⟨areaIndex (3,4,7),false,(264001/500000)⟩, ⟨areaIndex (0,5,9),true,(349463/1000000)⟩, ⟨areaIndex (0,1,3),true,(334077/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[186, 31, 214, 12, 202],⟨areaIndex (1,2,4),false,(584497/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 26, 21, 201, 10],⟨areaIndex (1,4,8),true,(186019/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 27, 46, 202, 11],⟨areaIndex (2,4,8),true,(20743/125000)⟩⟩, .regular ⟨.polynomial 10,[10, 197, 8, 203, 25],⟨areaIndex (3,8,9),true,(161933/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 32, 206, 46, 211, 232, 145],⟨areaIndex (0,4,7),true,(929/4000)⟩⟩, .regular ⟨.polynomial 11,[30, 7, 210, 18, 2, 221, 28],⟨areaIndex (2,4,7),true,(80309/500000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 36, 12, 222, 214, 26, 185],⟨areaIndex (1,7,9),true,(59513/500000)⟩⟩, .regular ⟨.polynomial 41,[18, 1, 7, 37, 10, 8, 193],⟨areaIndex (0,2,7),true,(5303/40000)⟩⟩,
   .regular ⟨.polynomial 13,[210, 38, 222, 9, 225, 2, 194],⟨areaIndex (2,5,7),true,(138009/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 34, 22, 214, 13, 26, 188],⟨areaIndex (1,7,8),true,(118679/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 203, 212, 39, 217, 207, 151],⟨areaIndex (4,7,9),true,(163949/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 201, 197],⟨areaIndex (0,3,4),false,(813117/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(813117/1000000)⟩, ⟨areaIndex (4,7,9),true,(163949/1000000)⟩, ⟨areaIndex (1,7,8),true,(118679/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(138009/1000000)⟩, ⟨areaIndex (0,2,7),true,(5303/40000)⟩, ⟨areaIndex (1,7,9),true,(59513/500000)⟩,
   ⟨areaIndex (2,4,7),true,(80309/500000)⟩, ⟨areaIndex (0,4,7),true,(929/4000)⟩, ⟨areaIndex (3,8,9),true,(161933/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(20743/125000)⟩, ⟨areaIndex (1,4,8),true,(186019/1000000)⟩, ⟨areaIndex (1,2,4),false,(584497/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[36, 228, 20],⟨areaIndex (1,2,3),false,(287243/500000)⟩⟩, .regular ⟨.polynomial 20,[229, 3, 30],⟨areaIndex (1,3,8),true,(175041/500000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 7, 207],⟨areaIndex (1,5,9),true,(401523/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 220, 32],⟨areaIndex (2,3,8),true,(43671/125000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 45, 5],⟨areaIndex (2,4,9),true,(456009/1000000)⟩⟩, .regular ⟨.polynomial 23,[217, 13, 211],⟨areaIndex (3,4,9),true,(347933/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20],⟨areaIndex (1,2,5),true,(10579/100000)⟩⟩, .regular ⟨.polynomial 27,[31],⟨areaIndex (2,4,5),false,(29651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[209, 9, 243, 15, 254, 24, 239],⟨areaIndex (1,2,7),true,(98137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[207, 39, 41, 237, 211, 9],⟨areaIndex (0,4,7),false,(102497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[208, 40, 42, 238, 241, 230, 5],⟨areaIndex (2,7,9),true,(131981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[204, 12, 16, 43, 254, 249, 33],⟨areaIndex (0,5,7),true,(41391/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(41391/250000)⟩, ⟨areaIndex (2,7,9),true,(131981/1000000)⟩, ⟨areaIndex (0,4,7),false,(102497/200000)⟩,
   ⟨areaIndex (1,2,7),true,(98137/1000000)⟩, ⟨areaIndex (2,4,5),false,(29651/100000)⟩, ⟨areaIndex (1,2,5),true,(10579/100000)⟩,
   ⟨areaIndex (3,4,9),true,(347933/1000000)⟩, ⟨areaIndex (2,4,9),true,(456009/1000000)⟩, ⟨areaIndex (2,3,8),true,(43671/125000)⟩,
   ⟨areaIndex (1,5,9),true,(401523/1000000)⟩, ⟨areaIndex (1,3,8),true,(175041/500000)⟩, ⟨areaIndex (1,2,3),false,(287243/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[204, 217, 17, 43, 37, 226, 6],⟨areaIndex (3,4,7),true,(348601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[205, 218, 18, 44, 11, 224, 21],⟨areaIndex (3,7,8),true,(27991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[206, 219, 19, 45, 24, 222, 220],⟨areaIndex (4,7,8),true,(51993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[206, 2, 21, 28, 14, 26],⟨areaIndex (1,2,7),false,(42013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[207, 228, 25, 12, 30, 214],⟨areaIndex (1,3,8),false,(5829/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[208, 229, 26, 13, 208],⟨areaIndex (2,4,8),false,(192201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[207, 4, 235, 31, 264, 41, 45],⟨areaIndex (0,1,7),true,(29927/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[208, 5, 236, 32, 35, 44, 29],⟨areaIndex (1,4,7),true,(7707/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[209, 6, 237, 33, 13, 249, 46],⟨areaIndex (1,5,7),true,(190247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[207, 226, 10, 24, 45, 235, 15],⟨areaIndex (3,4,7),true,(348717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[208, 227, 11, 25, 18, 233, 30],⟨areaIndex (3,7,8),true,(140467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[206, 231, 234, 235, 232, 24, 228],⟨areaIndex (7,8,9),true,(105577/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(105577/1000000)⟩, ⟨areaIndex (3,7,8),true,(140467/1000000)⟩, ⟨areaIndex (3,4,7),true,(348717/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(190247/1000000)⟩, ⟨areaIndex (1,4,7),true,(7707/31250)⟩, ⟨areaIndex (0,1,7),true,(29927/200000)⟩,
   ⟨areaIndex (2,4,8),false,(192201/500000)⟩, ⟨areaIndex (1,3,8),false,(5829/10000)⟩, ⟨areaIndex (1,2,7),false,(42013/125000)⟩,
   ⟨areaIndex (4,7,8),true,(51993/500000)⟩, ⟨areaIndex (3,7,8),true,(27991/200000)⟩, ⟨areaIndex (3,4,7),true,(348601/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[45, 9, 1, 236, 47, 39, 5],⟨areaIndex (0,1,8),true,(176567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[207, 231, 33, 237, 254, 251, 22],⟨areaIndex (1,5,8),true,(220221/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[28, 11],⟨areaIndex (1,3,4),true,(145903/200000)⟩⟩, .regular ⟨.polynomial 28,[244, 12],⟨areaIndex (2,3,4),true,(175959/250000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 268, 256],⟨areaIndex (0,1,3),true,(67127/200000)⟩⟩, .regular ⟨.polynomial 30,[17, 264, 234],⟨areaIndex (0,5,9),true,(87891/250000)⟩⟩,
   .regular ⟨.polynomial 31,[228, 258, 10],⟨areaIndex (3,4,7),false,(26321/50000)⟩⟩, .regular ⟨.polynomial 44,[222, 37, 9],⟨areaIndex (2,3,7),false,(63487/200000)⟩⟩,
   .regular ⟨.polynomial 32,[45, 249, 9],⟨areaIndex (2,3,8),true,(43929/125000)⟩⟩, .regular ⟨.polynomial 33,[39, 22, 34],⟨areaIndex (2,4,9),true,(114137/250000)⟩⟩,
   .regular ⟨.polynomial 34,[251, 23, 10],⟨areaIndex (2,8,9),true,(165279/500000)⟩⟩, .regular ⟨.polynomial 4,[281, 8, 50, 49, 238],⟨areaIndex (1,2,4),true,(141113/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(141113/1000000)⟩, ⟨areaIndex (2,8,9),true,(165279/500000)⟩, ⟨areaIndex (2,4,9),true,(114137/250000)⟩,
   ⟨areaIndex (2,3,8),true,(43929/125000)⟩, ⟨areaIndex (2,3,7),false,(63487/200000)⟩, ⟨areaIndex (3,4,7),false,(26321/50000)⟩,
   ⟨areaIndex (0,5,9),true,(87891/250000)⟩, ⟨areaIndex (0,1,3),true,(67127/200000)⟩, ⟨areaIndex (2,3,4),true,(175959/250000)⟩,
   ⟨areaIndex (1,3,4),true,(145903/200000)⟩, ⟨areaIndex (1,5,8),true,(220221/1000000)⟩, ⟨areaIndex (0,1,8),true,(176567/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[7, 262, 279, 9, 233],⟨areaIndex (0,1,4),true,(67547/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 257, 268, 9, 224],⟨areaIndex (1,2,3),true,(3309/31250)⟩⟩,
   .regular ⟨.polynomial 6,[0, 16, 266, 10, 236],⟨areaIndex (2,3,7),true,(118217/1000000)⟩⟩, .regular ⟨.polynomial 36,[281, 253, 277, 11, 31],⟨areaIndex (0,3,4),true,(462677/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[238, 32, 266, 12, 254],⟨areaIndex (1,2,4),false,(116493/200000)⟩⟩, .regular ⟨.polynomial 38,[14, 26, 21, 253, 10],⟨areaIndex (1,4,8),true,(93837/500000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 27, 48, 254, 11],⟨areaIndex (2,4,8),true,(167407/1000000)⟩⟩, .regular ⟨.polynomial 49,[283, 44, 278, 21, 33],⟨areaIndex (3,7,9),true,(11629/125000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 250, 9, 256, 26],⟨areaIndex (3,8,9),true,(41249/250000)⟩⟩, .regular ⟨.polynomial 45,[17, 33, 259, 49, 264, 285, 198],⟨areaIndex (0,4,7),true,(58817/250000)⟩⟩,
   .regular ⟨.polynomial 11,[31, 8, 263, 19, 3, 274, 29],⟨areaIndex (2,4,7),true,(161991/1000000)⟩⟩, .regular ⟨.polynomial 40,[41, 38, 13, 275, 267, 27, 238],⟨areaIndex (1,7,9),true,(30099/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(30099/250000)⟩, ⟨areaIndex (2,4,7),true,(161991/1000000)⟩, ⟨areaIndex (0,4,7),true,(58817/250000)⟩,
   ⟨areaIndex (3,8,9),true,(41249/250000)⟩, ⟨areaIndex (3,7,9),true,(11629/125000)⟩, ⟨areaIndex (2,4,8),true,(167407/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93837/500000)⟩, ⟨areaIndex (1,2,4),false,(116493/200000)⟩, ⟨areaIndex (0,3,4),true,(462677/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(118217/1000000)⟩, ⟨areaIndex (1,2,3),true,(3309/31250)⟩, ⟨areaIndex (0,1,4),true,(67547/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[19, 1, 8, 39, 11, 9, 246],⟨areaIndex (0,2,7),true,(133649/1000000)⟩⟩, .regular ⟨.polynomial 13,[263, 40, 275, 10, 278, 2, 247],⟨areaIndex (2,5,7),true,(138823/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 35, 23, 267, 14, 27, 241],⟨areaIndex (1,7,8),true,(119353/1000000)⟩⟩, .regular ⟨.polynomial 17,[23, 256, 265, 40, 270, 7, 204],⟨areaIndex (4,7,9),true,(16421/100000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 254, 250],⟨areaIndex (0,3,4),false,(811559/1000000)⟩⟩, .regular ⟨.polynomial 46,[37, 281, 21],⟨areaIndex (1,2,3),false,(560539/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[282, 3, 31],⟨areaIndex (1,3,8),true,(17641/50000)⟩⟩, .regular ⟨.polynomial 42,[34, 7, 260],⟨areaIndex (1,5,9),true,(403643/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 273, 33],⟨areaIndex (2,3,8),true,(87921/250000)⟩⟩, .regular ⟨.polynomial 22,[10, 46, 5],⟨areaIndex (2,4,9),true,(229091/500000)⟩⟩,
   .regular ⟨.polynomial 23,[270, 13, 264],⟨areaIndex (3,4,9),true,(87749/250000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (1,2,5),true,(3309/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(3309/31250)⟩, ⟨areaIndex (3,4,9),true,(87749/250000)⟩, ⟨areaIndex (2,4,9),true,(229091/500000)⟩,
   ⟨areaIndex (2,3,8),true,(87921/250000)⟩, ⟨areaIndex (1,5,9),true,(403643/1000000)⟩, ⟨areaIndex (1,3,8),true,(17641/50000)⟩,
   ⟨areaIndex (1,2,3),false,(560539/1000000)⟩, ⟨areaIndex (0,3,4),false,(811559/1000000)⟩, ⟨areaIndex (4,7,9),true,(16421/100000)⟩,
   ⟨areaIndex (1,7,8),true,(119353/1000000)⟩, ⟨areaIndex (2,5,7),true,(138823/1000000)⟩, ⟨areaIndex (0,2,7),true,(133649/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[32],⟨areaIndex (2,4,5),false,(74041/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[262, 9, 296, 15, 307, 25, 292],⟨areaIndex (1,2,7),true,(12273/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[260, 40, 42, 290, 264, 9],⟨areaIndex (0,4,7),false,(255419/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[261, 41, 43, 291, 294, 283, 5],⟨areaIndex (2,7,9),true,(26443/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[257, 12, 16, 44, 307, 302, 34],⟨areaIndex (0,5,7),true,(166631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[257, 270, 17, 44, 38, 279, 6],⟨areaIndex (3,4,7),true,(43701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[258, 271, 18, 45, 11, 277, 21],⟨areaIndex (3,7,8),true,(35271/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[259, 272, 19, 46, 25, 275, 273],⟨areaIndex (4,7,8),true,(52091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[259, 2, 21, 29, 14, 27],⟨areaIndex (1,2,7),false,(82967/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[260, 3, 22, 30, 260],⟨areaIndex (2,3,7),false,(315171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[261, 282, 27, 13, 32, 268],⟨areaIndex (1,3,8),false,(145339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[262, 283, 28, 14, 262],⟨areaIndex (2,4,8),false,(191043/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(191043/500000)⟩, ⟨areaIndex (1,3,8),false,(145339/250000)⟩, ⟨areaIndex (2,3,7),false,(315171/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(82967/250000)⟩, ⟨areaIndex (4,7,8),true,(52091/500000)⟩, ⟨areaIndex (3,7,8),true,(35271/250000)⟩,
   ⟨areaIndex (3,4,7),true,(43701/125000)⟩, ⟨areaIndex (0,5,7),true,(166631/1000000)⟩, ⟨areaIndex (2,7,9),true,(26443/200000)⟩,
   ⟨areaIndex (0,4,7),false,(255419/500000)⟩, ⟨areaIndex (1,2,7),true,(12273/125000)⟩, ⟨areaIndex (2,4,5),false,(74041/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[261, 5, 289, 33, 318, 43, 47],⟨areaIndex (0,1,7),true,(30067/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[262, 6, 290, 34, 37, 46, 31],⟨areaIndex (1,4,7),true,(30943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[263, 7, 291, 35, 14, 303, 48],⟨areaIndex (1,5,7),true,(190503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[261, 280, 11, 25, 18, 286, 30],⟨areaIndex (3,7,8),true,(141459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[259, 284, 287, 288, 32, 24, 281],⟨areaIndex (7,8,9),true,(105629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[46, 9, 1, 289, 48, 40, 4],⟨areaIndex (0,1,8),true,(88737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[260, 284, 33, 290, 307, 304, 22],⟨areaIndex (1,5,8),true,(220521/1000000)⟩⟩, .regular ⟨.polynomial 43,[28, 11],⟨areaIndex (1,3,4),true,(146077/200000)⟩⟩,
   .regular ⟨.polynomial 28,[297, 12],⟨areaIndex (2,3,4),true,(22001/31250)⟩⟩, .regular ⟨.polynomial 29,[8, 321, 309],⟨areaIndex (0,1,3),true,(67267/200000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 317, 287],⟨areaIndex (0,5,9),true,(352631/1000000)⟩⟩, .regular ⟨.polynomial 31,[281, 311, 9],⟨areaIndex (3,4,7),false,(1051/2000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(1051/2000)⟩, ⟨areaIndex (0,5,9),true,(352631/1000000)⟩, ⟨areaIndex (0,1,3),true,(67267/200000)⟩,
   ⟨areaIndex (2,3,4),true,(22001/31250)⟩, ⟨areaIndex (1,3,4),true,(146077/200000)⟩, ⟨areaIndex (1,5,8),true,(220521/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(88737/500000)⟩, ⟨areaIndex (7,8,9),true,(105629/1000000)⟩, ⟨areaIndex (3,7,8),true,(141459/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(190503/1000000)⟩, ⟨areaIndex (1,4,7),true,(30943/125000)⟩, ⟨areaIndex (0,1,7),true,(30067/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[45, 301, 8],⟨areaIndex (2,3,8),true,(88169/250000)⟩⟩, .regular ⟨.polynomial 33,[38, 21, 33],⟨areaIndex (2,4,9),true,(28651/62500)⟩⟩,
   .regular ⟨.polynomial 34,[303, 22, 9],⟨areaIndex (2,8,9),true,(82711/250000)⟩⟩, .regular ⟨.polynomial 4,[333, 7, 50, 49, 290],⟨areaIndex (1,2,4),true,(28271/200000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 314, 331, 8, 285],⟨areaIndex (0,1,4),true,(135303/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 309, 320, 8, 276],⟨areaIndex (1,2,3),true,(105943/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 24, 318, 9, 288],⟨areaIndex (2,3,7),true,(118369/1000000)⟩⟩, .regular ⟨.polynomial 36,[333, 305, 329, 10, 30],⟨areaIndex (0,3,4),true,(463279/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[290, 31, 318, 11, 306],⟨areaIndex (1,2,4),false,(581297/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 25, 19, 305, 9],⟨areaIndex (1,4,8),true,(18861/100000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 26, 47, 306, 10],⟨areaIndex (2,4,8),true,(42061/250000)⟩⟩, .regular ⟨.polynomial 49,[335, 43, 330, 29, 32],⟨areaIndex (3,7,9),true,(46771/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(46771/500000)⟩, ⟨areaIndex (2,4,8),true,(42061/250000)⟩, ⟨areaIndex (1,4,8),true,(18861/100000)⟩,
   ⟨areaIndex (1,2,4),false,(581297/1000000)⟩, ⟨areaIndex (0,3,4),true,(463279/1000000)⟩, ⟨areaIndex (2,3,7),true,(118369/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(105943/1000000)⟩, ⟨areaIndex (0,1,4),true,(135303/1000000)⟩, ⟨areaIndex (1,2,4),true,(28271/200000)⟩,
   ⟨areaIndex (2,8,9),true,(82711/250000)⟩, ⟨areaIndex (2,4,9),true,(28651/62500)⟩, ⟨areaIndex (2,3,8),true,(88169/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 10,[11, 302, 9, 308, 24],⟨areaIndex (3,8,9),true,(166369/1000000)⟩⟩, .regular ⟨.polynomial 45,[16, 32, 311, 48, 316, 337, 250],⟨areaIndex (0,4,7),true,(236771/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[30, 8, 315, 18, 3, 326, 27],⟨areaIndex (2,4,7),true,(162739/1000000)⟩⟩, .regular ⟨.polynomial 40,[40, 37, 13, 327, 319, 25, 290],⟨areaIndex (1,7,9),true,(121093/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 1, 8, 38, 11, 9, 298],⟨areaIndex (0,2,7),true,(16777/125000)⟩⟩, .regular ⟨.polynomial 13,[315, 39, 327, 10, 330, 2, 299],⟨areaIndex (2,5,7),true,(17409/125000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 34, 22, 319, 14, 26, 293],⟨areaIndex (1,7,8),true,(119693/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 308, 317, 39, 322, 7, 256],⟨areaIndex (4,7,9),true,(5139/31250)⟩⟩,
   .regular ⟨.polynomial 48,[22, 306, 302],⟨areaIndex (0,3,4),false,(810859/1000000)⟩⟩, .regular ⟨.polynomial 46,[36, 333, 35],⟨areaIndex (1,2,3),false,(554039/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[334, 3, 30],⟨areaIndex (1,3,8),true,(44269/125000)⟩⟩, .regular ⟨.polynomial 42,[32, 7, 312],⟨areaIndex (1,5,9),true,(101149/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(101149/250000)⟩, ⟨areaIndex (1,3,8),true,(44269/125000)⟩, ⟨areaIndex (1,2,3),false,(554039/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(810859/1000000)⟩, ⟨areaIndex (4,7,9),true,(5139/31250)⟩, ⟨areaIndex (1,7,8),true,(119693/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(17409/125000)⟩, ⟨areaIndex (0,2,7),true,(16777/125000)⟩, ⟨areaIndex (1,7,9),true,(121093/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(162739/1000000)⟩, ⟨areaIndex (0,4,7),true,(236771/1000000)⟩, ⟨areaIndex (3,8,9),true,(166369/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[299, 13, 320],⟨areaIndex (2,3,8),false,(282763/500000)⟩⟩, .regular ⟨.polynomial 21,[18, 326, 33],⟨areaIndex (2,3,8),true,(88207/250000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 46, 6],⟨areaIndex (2,4,9),true,(229701/500000)⟩⟩, .regular ⟨.polynomial 23,[323, 14, 317],⟨areaIndex (3,4,9),true,(352369/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22],⟨areaIndex (1,2,5),true,(105943/1000000)⟩⟩, .regular ⟨.polynomial 27,[32],⟨areaIndex (2,4,5),false,(9249/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[315, 10, 349, 16, 360, 26, 345],⟨areaIndex (1,2,7),true,(9821/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[313, 49, 41, 343, 317, 10],⟨areaIndex (0,4,7),false,(509951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[314, 50, 42, 344, 347, 336, 5],⟨areaIndex (2,7,9),true,(66173/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[310, 13, 17, 43, 360, 355, 34],⟨areaIndex (0,5,7),true,(167211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[310, 323, 18, 43, 38, 332, 6],⟨areaIndex (3,4,7),true,(350067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[311, 324, 19, 44, 12, 330, 22],⟨areaIndex (3,7,8),true,(141597/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(141597/1000000)⟩, ⟨areaIndex (3,4,7),true,(350067/1000000)⟩, ⟨areaIndex (0,5,7),true,(167211/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(66173/500000)⟩, ⟨areaIndex (0,4,7),false,(509951/1000000)⟩, ⟨areaIndex (1,2,7),true,(9821/100000)⟩,
   ⟨areaIndex (2,4,5),false,(9249/31250)⟩, ⟨areaIndex (1,2,5),true,(105943/1000000)⟩, ⟨areaIndex (3,4,9),true,(352369/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(229701/500000)⟩, ⟨areaIndex (2,3,8),true,(88207/250000)⟩, ⟨areaIndex (2,3,8),false,(282763/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[312, 325, 20, 45, 26, 328, 326],⟨areaIndex (4,7,8),true,(104293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[312, 2, 22, 30, 15, 28],⟨areaIndex (1,2,7),false,(164901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[313, 3, 23, 31, 313],⟨areaIndex (2,3,7),false,(78491/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[314, 335, 28, 13, 33, 321],⟨areaIndex (1,3,8),false,(580473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[315, 336, 29, 14, 315],⟨areaIndex (2,4,8),false,(190471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[16, 5, 342, 34, 371, 43, 47],⟨areaIndex (0,1,7),true,(150697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[17, 6, 343, 35, 38, 46, 32],⟨areaIndex (1,4,7),true,(248111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[18, 7, 344, 36, 14, 356, 48],⟨areaIndex (1,5,7),true,(95341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[314, 333, 11, 26, 18, 339, 31],⟨areaIndex (3,7,8),true,(17741/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[312, 337, 340, 341, 33, 25, 334],⟨areaIndex (7,8,9),true,(52881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[46, 9, 1, 342, 48, 41, 4],⟨areaIndex (0,1,8),true,(7117/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[313, 337, 34, 343, 360, 357, 23],⟨areaIndex (1,5,8),true,(13791/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(13791/62500)⟩, ⟨areaIndex (0,1,8),true,(7117/40000)⟩, ⟨areaIndex (7,8,9),true,(52881/500000)⟩,
   ⟨areaIndex (3,7,8),true,(17741/125000)⟩, ⟨areaIndex (1,5,7),true,(95341/500000)⟩, ⟨areaIndex (1,4,7),true,(248111/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(150697/1000000)⟩, ⟨areaIndex (2,4,8),false,(190471/500000)⟩, ⟨areaIndex (1,3,8),false,(580473/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(78491/250000)⟩, ⟨areaIndex (1,2,7),false,(164901/500000)⟩, ⟨areaIndex (4,7,8),true,(104293/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[29, 11],⟨areaIndex (1,3,4),true,(182709/250000)⟩⟩, .regular ⟨.polynomial 28,[350, 12],⟨areaIndex (2,3,4),true,(704143/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 374, 362],⟨areaIndex (0,1,3),true,(336697/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 370, 340],⟨areaIndex (0,5,9),true,(353211/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[334, 364, 9],⟨areaIndex (3,4,7),false,(524933/1000000)⟩⟩, .regular ⟨.polynomial 32,[46, 354, 8],⟨areaIndex (2,3,8),true,(353297/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[39, 21, 34],⟨areaIndex (2,4,9),true,(459533/1000000)⟩⟩, .regular ⟨.polynomial 34,[356, 22, 9],⟨areaIndex (2,8,9),true,(82777/250000)⟩⟩,
   .regular ⟨.polynomial 4,[386, 7, 51, 50, 343],⟨areaIndex (1,2,4),true,(141477/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 367, 384, 8, 338],⟨areaIndex (0,1,4),true,(135411/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 362, 373, 8, 329],⟨areaIndex (1,2,3),true,(26493/250000)⟩⟩, .regular ⟨.polynomial 6,[0, 24, 371, 9, 341],⟨areaIndex (2,3,7),true,(118449/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(118449/1000000)⟩, ⟨areaIndex (1,2,3),true,(26493/250000)⟩, ⟨areaIndex (0,1,4),true,(135411/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(141477/1000000)⟩, ⟨areaIndex (2,8,9),true,(82777/250000)⟩, ⟨areaIndex (2,4,9),true,(459533/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(353297/1000000)⟩, ⟨areaIndex (3,4,7),false,(524933/1000000)⟩, ⟨areaIndex (0,5,9),true,(353211/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(336697/1000000)⟩, ⟨areaIndex (2,3,4),true,(704143/1000000)⟩, ⟨areaIndex (1,3,4),true,(182709/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[386, 358, 382, 10, 30],⟨areaIndex (0,3,4),true,(463621/1000000)⟩⟩, .regular ⟨.polynomial 37,[343, 31, 371, 11, 359],⟨areaIndex (1,2,4),false,(116127/200000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 25, 19, 358, 9],⟨areaIndex (1,4,8),true,(94579/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 26, 48, 359, 10],⟨areaIndex (2,4,8),true,(168729/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[388, 44, 383, 29, 32],⟨areaIndex (3,7,9),true,(11729/125000)⟩⟩, .regular ⟨.polynomial 10,[11, 355, 9, 361, 24],⟨areaIndex (3,8,9),true,(41771/250000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 32, 364, 49, 369, 390, 303],⟨areaIndex (0,4,7),true,(118791/500000)⟩⟩, .regular ⟨.polynomial 11,[30, 8, 368, 18, 3, 379, 27],⟨areaIndex (2,4,7),true,(81581/500000)⟩⟩,
   .regular ⟨.polynomial 40,[40, 37, 13, 380, 372, 25, 343],⟨areaIndex (1,7,9),true,(121457/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 1, 8, 38, 11, 9, 351],⟨areaIndex (0,2,7),true,(2102/15625)⟩⟩,
   .regular ⟨.polynomial 13,[368, 39, 380, 10, 383, 2, 352],⟨areaIndex (2,5,7),true,(5581/40000)⟩⟩, .regular ⟨.polynomial 16,[12, 34, 22, 372, 14, 26, 346],⟨areaIndex (1,7,8),true,(119863/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(119863/1000000)⟩, ⟨areaIndex (2,5,7),true,(5581/40000)⟩, ⟨areaIndex (0,2,7),true,(2102/15625)⟩,
   ⟨areaIndex (1,7,9),true,(121457/1000000)⟩, ⟨areaIndex (2,4,7),true,(81581/500000)⟩, ⟨areaIndex (0,4,7),true,(118791/500000)⟩,
   ⟨areaIndex (3,8,9),true,(41771/250000)⟩, ⟨areaIndex (3,7,9),true,(11729/125000)⟩, ⟨areaIndex (2,4,8),true,(168729/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(94579/500000)⟩, ⟨areaIndex (1,2,4),false,(116127/200000)⟩, ⟨areaIndex (0,3,4),true,(463621/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 17,[22, 361, 370, 39, 375, 7, 309],⟨areaIndex (4,7,9),true,(164583/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 359, 355],⟨areaIndex (0,3,4),false,(810497/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[36, 386, 35],⟨areaIndex (1,2,3),false,(275383/500000)⟩⟩, .regular ⟨.polynomial 42,[31, 6, 364],⟨areaIndex (1,5,9),true,(405139/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[351, 12, 372],⟨areaIndex (2,3,8),false,(565041/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 378, 32],⟨areaIndex (2,3,8),true,(353377/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 45, 5],⟨areaIndex (2,4,9),true,(460091/1000000)⟩⟩, .regular ⟨.polynomial 23,[375, 13, 369],⟨areaIndex (3,4,9),true,(88271/250000)⟩⟩,
   .regular ⟨.polynomial 25,[21],⟨areaIndex (1,2,5),true,(26493/250000)⟩⟩, .regular ⟨.polynomial 27,[31],⟨areaIndex (2,4,5),false,(295857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[367, 9, 401, 15, 412, 25, 397],⟨areaIndex (1,2,7),true,(98223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[365, 48, 40, 395, 369, 9],⟨areaIndex (0,4,7),false,(509493/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(509493/1000000)⟩, ⟨areaIndex (1,2,7),true,(98223/1000000)⟩, ⟨areaIndex (2,4,5),false,(295857/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(26493/250000)⟩, ⟨areaIndex (3,4,9),true,(88271/250000)⟩, ⟨areaIndex (2,4,9),true,(460091/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(353377/1000000)⟩, ⟨areaIndex (2,3,8),false,(565041/1000000)⟩, ⟨areaIndex (1,5,9),true,(405139/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(275383/500000)⟩, ⟨areaIndex (0,3,4),false,(810497/1000000)⟩, ⟨areaIndex (4,7,9),true,(164583/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[366, 49, 41, 396, 399, 388, 5],⟨areaIndex (2,7,9),true,(6621/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[362, 12, 16, 42, 412, 407, 33],⟨areaIndex (0,5,7),true,(167547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[362, 375, 17, 42, 37, 384, 6],⟨areaIndex (3,4,7),true,(35031/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[363, 376, 18, 43, 24, 379, 377],⟨areaIndex (4,7,8),true,(104357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[363, 1, 20, 28, 13, 26],⟨areaIndex (1,2,7),false,(4109/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[364, 2, 21, 29, 364],⟨areaIndex (2,3,7),false,(156649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[365, 386, 26, 12, 31, 372],⟨areaIndex (1,3,8),false,(289981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[366, 387, 27, 13, 366],⟨areaIndex (2,4,8),false,(380393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[15, 47, 393, 32, 422, 41, 45],⟨areaIndex (0,1,7),true,(2358/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[16, 48, 394, 33, 36, 44, 30],⟨areaIndex (1,4,7),true,(124237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[17, 49, 395, 34, 13, 407, 46],⟨areaIndex (1,5,7),true,(190817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[365, 384, 10, 24, 17, 390, 29],⟨areaIndex (3,7,8),true,(142169/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(142169/1000000)⟩, ⟨areaIndex (1,5,7),true,(190817/1000000)⟩, ⟨areaIndex (1,4,7),true,(124237/500000)⟩,
   ⟨areaIndex (0,1,7),true,(2358/15625)⟩, ⟨areaIndex (2,4,8),false,(380393/1000000)⟩, ⟨areaIndex (1,3,8),false,(289981/500000)⟩,
   ⟨areaIndex (2,3,7),false,(156649/500000)⟩, ⟨areaIndex (1,2,7),false,(4109/12500)⟩, ⟨areaIndex (4,7,8),true,(104357/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(35031/100000)⟩, ⟨areaIndex (0,5,7),true,(167547/1000000)⟩, ⟨areaIndex (2,7,9),true,(6621/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[363, 388, 391, 392, 31, 23, 385],⟨areaIndex (7,8,9),true,(105837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[44, 9, 1, 393, 46, 39, 4],⟨areaIndex (0,1,8),true,(178173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[364, 388, 32, 394, 411, 408, 22],⟨areaIndex (1,5,8),true,(220733/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 11],⟨areaIndex (1,3,4),true,(73107/100000)⟩⟩,
   .regular ⟨.polynomial 28,[401, 12],⟨areaIndex (2,3,4),true,(704207/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 425, 413],⟨areaIndex (0,1,3),true,(21057/62500)⟩⟩,
   .regular ⟨.polynomial 30,[16, 421, 391],⟨areaIndex (0,5,9),true,(353547/1000000)⟩⟩, .regular ⟨.polynomial 31,[385, 415, 9],⟨areaIndex (3,4,7),false,(52457/100000)⟩⟩,
   .regular ⟨.polynomial 32,[44, 405, 8],⟨areaIndex (2,3,8),true,(176809/500000)⟩⟩, .regular ⟨.polynomial 33,[37, 20, 32],⟨areaIndex (2,4,9),true,(92033/200000)⟩⟩,
   .regular ⟨.polynomial 34,[407, 21, 9],⟨areaIndex (2,8,9),true,(331257/1000000)⟩⟩, .regular ⟨.polynomial 4,[437, 7, 49, 48, 394],⟨areaIndex (1,2,4),true,(141541/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(141541/1000000)⟩, ⟨areaIndex (2,8,9),true,(331257/1000000)⟩, ⟨areaIndex (2,4,9),true,(92033/200000)⟩,
   ⟨areaIndex (2,3,8),true,(176809/500000)⟩, ⟨areaIndex (3,4,7),false,(52457/100000)⟩, ⟨areaIndex (0,5,9),true,(353547/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(21057/62500)⟩, ⟨areaIndex (2,3,4),true,(704207/1000000)⟩, ⟨areaIndex (1,3,4),true,(73107/100000)⟩,
   ⟨areaIndex (1,5,8),true,(220733/1000000)⟩, ⟨areaIndex (0,1,8),true,(178173/1000000)⟩, ⟨areaIndex (7,8,9),true,(105837/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 47,[6, 418, 435, 8, 389],⟨areaIndex (0,1,4),true,(8467/62500)⟩⟩, .regular ⟨.polynomial 5,[1, 413, 424, 8, 380],⟨areaIndex (1,2,3),true,(26497/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 23, 422, 9, 392],⟨areaIndex (2,3,7),true,(29623/250000)⟩⟩, .regular ⟨.polynomial 36,[437, 409, 433, 10, 29],⟨areaIndex (0,3,4),true,(92763/200000)⟩⟩,
   .regular ⟨.polynomial 37,[394, 30, 422, 11, 410],⟨areaIndex (1,2,4),false,(29013/50000)⟩⟩, .regular ⟨.polynomial 38,[13, 25, 19, 409, 9],⟨areaIndex (1,4,8),true,(189489/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 26, 46, 410, 10],⟨areaIndex (2,4,8),true,(8451/50000)⟩⟩, .regular ⟨.polynomial 49,[439, 42, 434, 28, 31],⟨areaIndex (3,7,9),true,(18797/200000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 406, 9, 412, 24],⟨areaIndex (3,8,9),true,(2093/12500)⟩⟩, .regular ⟨.polynomial 45,[16, 31, 415, 47, 420, 441, 354],⟨areaIndex (0,4,7),true,(119023/500000)⟩⟩,
   .regular ⟨.polynomial 11,[30, 8, 419, 18, 3, 430, 27],⟨areaIndex (2,4,7),true,(32681/200000)⟩⟩, .regular ⟨.polynomial 40,[39, 36, 13, 431, 423, 25, 394],⟨areaIndex (1,7,9),true,(121659/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(121659/1000000)⟩, ⟨areaIndex (2,4,7),true,(32681/200000)⟩, ⟨areaIndex (0,4,7),true,(119023/500000)⟩,
   ⟨areaIndex (3,8,9),true,(2093/12500)⟩, ⟨areaIndex (3,7,9),true,(18797/200000)⟩, ⟨areaIndex (2,4,8),true,(8451/50000)⟩,
   ⟨areaIndex (1,4,8),true,(189489/1000000)⟩, ⟨areaIndex (1,2,4),false,(29013/50000)⟩, ⟨areaIndex (0,3,4),true,(92763/200000)⟩,
   ⟨areaIndex (2,3,7),true,(29623/250000)⟩, ⟨areaIndex (1,2,3),true,(26497/250000)⟩, ⟨areaIndex (0,1,4),true,(8467/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 41,[18, 1, 8, 37, 11, 9, 402],⟨areaIndex (0,2,7),true,(134707/1000000)⟩⟩, .regular ⟨.polynomial 13,[419, 38, 431, 10, 434, 2, 403],⟨areaIndex (2,5,7),true,(139669/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 34, 22, 423, 14, 26, 397],⟨areaIndex (1,7,8),true,(7497/62500)⟩⟩, .regular ⟨.polynomial 17,[22, 412, 421, 38, 426, 7, 360],⟨areaIndex (4,7,9),true,(10291/62500)⟩⟩,
   .regular ⟨.polynomial 48,[22, 410, 406],⟨areaIndex (0,3,4),false,(405141/500000)⟩⟩, .regular ⟨.polynomial 51,[4, 449, 14],⟨areaIndex (0,2,3),true,(346199/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[37, 438, 36],⟨areaIndex (1,2,3),false,(274509/500000)⟩⟩, .regular ⟨.polynomial 42,[32, 7, 416],⟨areaIndex (1,5,9),true,(101369/250000)⟩⟩,
   .regular ⟨.polynomial 50,[403, 13, 424],⟨areaIndex (2,3,8),false,(2259/4000)⟩⟩, .regular ⟨.polynomial 21,[18, 430, 33],⟨areaIndex (2,3,8),true,(353661/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 45, 6],⟨areaIndex (2,4,9),true,(460481/1000000)⟩⟩, .regular ⟨.polynomial 23,[427, 14, 421],⟨areaIndex (3,4,9),true,(2209/6250)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(2209/6250)⟩, ⟨areaIndex (2,4,9),true,(460481/1000000)⟩, ⟨areaIndex (2,3,8),true,(353661/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(2259/4000)⟩, ⟨areaIndex (1,5,9),true,(101369/250000)⟩, ⟨areaIndex (1,2,3),false,(274509/500000)⟩,
   ⟨areaIndex (0,2,3),true,(346199/1000000)⟩, ⟨areaIndex (0,3,4),false,(405141/500000)⟩, ⟨areaIndex (4,7,9),true,(10291/62500)⟩,
   ⟨areaIndex (1,7,8),true,(7497/62500)⟩, ⟨areaIndex (2,5,7),true,(139669/1000000)⟩, ⟨areaIndex (0,2,7),true,(134707/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 25,[22],⟨areaIndex (1,2,5),true,(26497/250000)⟩⟩, .regular ⟨.polynomial 27,[32],⟨areaIndex (2,4,5),false,(295793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[419, 10, 453, 16, 464, 26, 449],⟨areaIndex (1,2,7),true,(9823/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[417, 48, 41, 447, 421, 10],⟨areaIndex (0,4,7),false,(12731/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[418, 49, 42, 448, 451, 440, 5],⟨areaIndex (2,7,9),true,(132461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[414, 13, 17, 43, 464, 459, 34],⟨areaIndex (0,5,7),true,(20969/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[414, 427, 18, 43, 38, 436, 6],⟨areaIndex (3,4,7),true,(87609/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[415, 428, 19, 44, 25, 431, 429],⟨areaIndex (4,7,8),true,(26099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[415, 1, 21, 29, 13, 27],⟨areaIndex (1,2,7),false,(41017/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[416, 2, 22, 30, 416],⟨areaIndex (2,3,7),false,(312929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[417, 438, 27, 12, 32, 424],⟨areaIndex (1,3,8),false,(115931/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[418, 439, 28, 13, 418],⟨areaIndex (2,4,8),false,(380109/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(380109/1000000)⟩, ⟨areaIndex (1,3,8),false,(115931/200000)⟩, ⟨areaIndex (2,3,7),false,(312929/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(41017/125000)⟩, ⟨areaIndex (4,7,8),true,(26099/250000)⟩, ⟨areaIndex (3,4,7),true,(87609/250000)⟩,
   ⟨areaIndex (0,5,7),true,(20969/125000)⟩, ⟨areaIndex (2,7,9),true,(132461/1000000)⟩, ⟨areaIndex (0,4,7),false,(12731/25000)⟩,
   ⟨areaIndex (1,2,7),true,(9823/100000)⟩, ⟨areaIndex (2,4,5),false,(295793/1000000)⟩, ⟨areaIndex (1,2,5),true,(26497/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[15, 48, 445, 33, 474, 42, 46],⟨areaIndex (0,1,7),true,(37759/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[16, 49, 446, 34, 37, 45, 31],⟨areaIndex (1,4,7),true,(248681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[17, 50, 447, 35, 13, 459, 47],⟨areaIndex (1,5,7),true,(11931/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[417, 436, 10, 25, 17, 442, 30],⟨areaIndex (3,7,8),true,(142293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[415, 440, 443, 444, 32, 24, 437],⟨areaIndex (7,8,9),true,(105877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[45, 9, 1, 445, 47, 40, 4],⟨areaIndex (0,1,8),true,(2229/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[46, 10, 2, 446, 49, 31],⟨areaIndex (2,4,8),true,(33823/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[417, 441, 34, 447, 464, 461, 23],⟨areaIndex (1,5,8),true,(220781/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 12],⟨areaIndex (1,3,4),true,(365599/500000)⟩⟩, .regular ⟨.polynomial 28,[454, 13],⟨areaIndex (2,3,4),true,(352123/500000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 478, 466],⟨areaIndex (0,1,3),true,(84259/250000)⟩⟩, .regular ⟨.polynomial 30,[17, 474, 444],⟨areaIndex (0,5,9),true,(44219/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(44219/125000)⟩, ⟨areaIndex (0,1,3),true,(84259/250000)⟩, ⟨areaIndex (2,3,4),true,(352123/500000)⟩,
   ⟨areaIndex (1,3,4),true,(365599/500000)⟩, ⟨areaIndex (1,5,8),true,(220781/1000000)⟩, ⟨areaIndex (2,4,8),true,(33823/200000)⟩,
   ⟨areaIndex (0,1,8),true,(2229/12500)⟩, ⟨areaIndex (7,8,9),true,(105877/1000000)⟩, ⟨areaIndex (3,7,8),true,(142293/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(11931/62500)⟩, ⟨areaIndex (1,4,7),true,(248681/1000000)⟩, ⟨areaIndex (0,1,7),true,(37759/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 31,[438, 468, 17],⟨areaIndex (1,4,7),false,(26413/62500)⟩⟩, .regular ⟨.polynomial 31,[439, 469, 11],⟨areaIndex (3,4,7),false,(524363/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[433, 7, 454],⟨areaIndex (2,3,8),false,(112931/200000)⟩⟩, .regular ⟨.polynomial 32,[48, 460, 11],⟨areaIndex (2,3,8),true,(70757/200000)⟩⟩,
   .regular ⟨.polynomial 33,[41, 23, 36],⟨areaIndex (2,4,9),true,(230261/500000)⟩⟩, .regular ⟨.polynomial 34,[462, 24, 12],⟨areaIndex (2,8,9),true,(165669/500000)⟩⟩,
   .regular ⟨.polynomial 4,[492, 9, 53, 52, 449],⟨areaIndex (1,2,4),true,(141577/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 473, 490, 10, 444],⟨areaIndex (0,1,4),true,(67753/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 468, 479, 10, 435],⟨areaIndex (1,2,3),true,(105997/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 26, 477, 11, 447],⟨areaIndex (2,3,7),true,(23703/200000)⟩⟩,
   .regular ⟨.polynomial 36,[492, 464, 488, 12, 32],⟨areaIndex (0,3,4),true,(463927/1000000)⟩⟩, .regular ⟨.polynomial 37,[449, 33, 477, 13, 465],⟨areaIndex (1,2,4),false,(580043/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(580043/1000000)⟩, ⟨areaIndex (0,3,4),true,(463927/1000000)⟩, ⟨areaIndex (2,3,7),true,(23703/200000)⟩,
   ⟨areaIndex (1,2,3),true,(105997/1000000)⟩, ⟨areaIndex (0,1,4),true,(67753/500000)⟩, ⟨areaIndex (1,2,4),true,(141577/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(165669/500000)⟩, ⟨areaIndex (2,4,9),true,(230261/500000)⟩, ⟨areaIndex (2,3,8),true,(70757/200000)⟩,
   ⟨areaIndex (2,3,8),false,(112931/200000)⟩, ⟨areaIndex (3,4,7),false,(524363/1000000)⟩, ⟨areaIndex (1,4,7),false,(26413/62500)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 38,[15, 28, 22, 464, 10],⟨areaIndex (1,4,8),true,(2371/12500)⟩⟩, .regular ⟨.polynomial 39,[15, 29, 50, 465, 11],⟨areaIndex (2,4,8),true,(16919/100000)⟩⟩,
   .regular ⟨.polynomial 49,[494, 46, 489, 31, 34],⟨areaIndex (3,7,9),true,(23517/250000)⟩⟩, .regular ⟨.polynomial 10,[11, 461, 9, 467, 27],⟨areaIndex (3,8,9),true,(83813/500000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 34, 470, 51, 475, 496, 409],⟨areaIndex (0,4,7),true,(9533/40000)⟩⟩, .regular ⟨.polynomial 11,[33, 8, 474, 20, 3, 485, 30],⟨areaIndex (2,4,7),true,(40887/250000)⟩⟩,
   .regular ⟨.polynomial 40,[42, 39, 13, 486, 478, 28, 449],⟨areaIndex (1,7,9),true,(15221/125000)⟩⟩, .regular ⟨.polynomial 41,[20, 1, 8, 40, 11, 9, 457],⟨areaIndex (0,2,7),true,(134811/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[474, 41, 486, 10, 489, 2, 458],⟨areaIndex (2,5,7),true,(69877/500000)⟩⟩, .regular ⟨.polynomial 14,[20, 18, 24, 478, 489, 7, 38],⟨areaIndex (1,2,8),false,(441997/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[488, 502, 500, 490, 505, 39, 464],⟨areaIndex (3,5,7),true,(11937/62500)⟩⟩, .regular ⟨.polynomial 53,[53, 39, 12, 480, 505, 31, 454],⟨areaIndex (0,7,8),true,(140149/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(140149/1000000)⟩, ⟨areaIndex (3,5,7),true,(11937/62500)⟩, ⟨areaIndex (1,2,8),false,(441997/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(69877/500000)⟩, ⟨areaIndex (0,2,7),true,(134811/1000000)⟩, ⟨areaIndex (1,7,9),true,(15221/125000)⟩,
   ⟨areaIndex (2,4,7),true,(40887/250000)⟩, ⟨areaIndex (0,4,7),true,(9533/40000)⟩, ⟨areaIndex (3,8,9),true,(83813/500000)⟩,
   ⟨areaIndex (3,7,9),true,(23517/250000)⟩, ⟨areaIndex (2,4,8),true,(16919/100000)⟩, ⟨areaIndex (1,4,8),true,(2371/12500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 16,[15, 40, 27, 481, 17, 32, 455],⟨areaIndex (1,7,8),true,(3/25)⟩⟩, .regular ⟨.polynomial 17,[27, 470, 479, 44, 484, 10, 418],⟨areaIndex (4,7,9),true,(164697/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[27, 468, 464],⟨areaIndex (0,3,4),false,(405079/500000)⟩⟩, .regular ⟨.polynomial 46,[42, 495, 41],⟨areaIndex (1,2,3),false,(109613/200000)⟩⟩,
   .regular ⟨.polynomial 50,[459, 14, 480],⟨areaIndex (2,3,8),false,(28229/50000)⟩⟩, .regular ⟨.polynomial 54,[19, 8, 6],⟨areaIndex (2,3,5),true,(449261/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 487, 38],⟨areaIndex (2,3,8),true,(22113/62500)⟩⟩, .regular ⟨.polynomial 22,[13, 50, 5],⟨areaIndex (2,4,9),true,(230353/500000)⟩⟩,
   .regular ⟨.polynomial 23,[484, 16, 478],⟨areaIndex (3,4,9),true,(176813/500000)⟩⟩, .regular ⟨.polynomial 25,[24],⟨areaIndex (1,2,5),true,(105997/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[36],⟨areaIndex (2,4,5),false,(147877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[476, 9, 510, 18, 521, 28, 506],⟨areaIndex (1,2,7),true,(49117/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(49117/500000)⟩, ⟨areaIndex (2,4,5),false,(147877/500000)⟩, ⟨areaIndex (1,2,5),true,(105997/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(176813/500000)⟩, ⟨areaIndex (2,4,9),true,(230353/500000)⟩, ⟨areaIndex (2,3,8),true,(22113/62500)⟩,
   ⟨areaIndex (2,3,5),true,(449261/1000000)⟩, ⟨areaIndex (2,3,8),false,(28229/50000)⟩, ⟨areaIndex (1,2,3),false,(109613/200000)⟩,
   ⟨areaIndex (0,3,4),false,(405079/500000)⟩, ⟨areaIndex (4,7,9),true,(164697/1000000)⟩, ⟨areaIndex (1,7,8),true,(3/25)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[474, 53, 46, 504, 478, 9],⟨areaIndex (0,4,7),false,(254551/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[475, 54, 47, 505, 508, 497, 5],⟨areaIndex (2,7,9),true,(66243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[471, 12, 19, 48, 521, 516, 38],⟨areaIndex (0,5,7),true,(167873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[471, 484, 20, 48, 42, 493, 6],⟨areaIndex (3,4,7),true,(43813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[472, 485, 21, 49, 27, 488, 486],⟨areaIndex (4,7,8),true,(104419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[472, 1, 23, 31, 13, 29],⟨areaIndex (1,2,7),false,(81953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[473, 2, 24, 32, 473],⟨areaIndex (2,3,7),false,(156359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[474, 495, 29, 12, 34, 481],⟨areaIndex (1,3,8),false,(144869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[475, 496, 30, 13, 475],⟨areaIndex (2,4,8),false,(189981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[16, 53, 502, 35, 531, 46, 51],⟨areaIndex (0,1,7),true,(37777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[17, 54, 503, 36, 39, 49, 33],⟨areaIndex (1,4,7),true,(248799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[18, 55, 504, 37, 13, 516, 51],⟨areaIndex (1,5,7),true,(95471/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(95471/500000)⟩, ⟨areaIndex (1,4,7),true,(248799/1000000)⟩, ⟨areaIndex (0,1,7),true,(37777/250000)⟩,
   ⟨areaIndex (2,4,8),false,(189981/500000)⟩, ⟨areaIndex (1,3,8),false,(144869/250000)⟩, ⟨areaIndex (2,3,7),false,(156359/500000)⟩,
   ⟨areaIndex (1,2,7),false,(81953/250000)⟩, ⟨areaIndex (4,7,8),true,(104419/1000000)⟩, ⟨areaIndex (3,4,7),true,(43813/125000)⟩,
   ⟨areaIndex (0,5,7),true,(167873/1000000)⟩, ⟨areaIndex (2,7,9),true,(66243/500000)⟩, ⟨areaIndex (0,4,7),false,(254551/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[474, 493, 10, 27, 17, 499, 32],⟨areaIndex (3,7,8),true,(71179/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[472, 497, 500, 501, 34, 23, 494],⟨areaIndex (7,8,9),true,(105899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[48, 9, 1, 502, 51, 42, 4],⟨areaIndex (0,1,8),true,(44601/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,7, true⟩,[49, 10, 2, 503, 519, 50],⟨areaIndex (1,7,8),false,(12249/50000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 11],⟨areaIndex (1,3,4),true,(731269/1000000)⟩⟩, .regular ⟨.polynomial 28,[510, 12],⟨areaIndex (2,3,4),true,(704269/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 529, 499],⟨areaIndex (0,5,9),true,(353873/1000000)⟩⟩, .regular ⟨.polynomial 31,[493, 523, 15],⟨areaIndex (1,4,7),false,(21127/50000)⟩⟩,
   .regular ⟨.polynomial 31,[494, 524, 9],⟨areaIndex (3,4,7),false,(104849/200000)⟩⟩, .regular ⟨.polynomial 55,[32, 38, 7],⟨areaIndex (1,8,9),true,(347667/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[48, 515, 9],⟨areaIndex (2,3,8),true,(353873/1000000)⟩⟩, .regular ⟨.polynomial 33,[41, 21, 33],⟨areaIndex (2,4,9),true,(460731/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(460731/1000000)⟩, ⟨areaIndex (2,3,8),true,(353873/1000000)⟩, ⟨areaIndex (1,8,9),true,(347667/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(104849/200000)⟩, ⟨areaIndex (1,4,7),false,(21127/50000)⟩, ⟨areaIndex (0,5,9),true,(353873/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(704269/1000000)⟩, ⟨areaIndex (1,3,4),true,(731269/1000000)⟩, ⟨areaIndex (1,7,8),false,(12249/50000)⟩,
   ⟨areaIndex (0,1,8),true,(44601/250000)⟩, ⟨areaIndex (7,8,9),true,(105899/1000000)⟩, ⟨areaIndex (3,7,8),true,(71179/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 34,[517, 22, 10],⟨areaIndex (2,8,9),true,(66277/200000)⟩⟩, .regular ⟨.polynomial 4,[547, 8, 53, 52, 504],⟨areaIndex (1,2,4),true,(35399/250000)⟩⟩,
   .regular ⟨.polynomial 56,[548, 4, 11, 533, 40],⟨areaIndex (0,1,9),true,(110689/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 523, 534, 9, 490],⟨areaIndex (1,2,3),true,(106003/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 24, 532, 10, 502],⟨areaIndex (2,3,7),true,(118529/1000000)⟩⟩, .regular ⟨.polynomial 57,[1, 32, 12, 525, 496],⟨areaIndex (1,3,9),true,(127597/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[504, 31, 532, 12, 520],⟨areaIndex (1,2,4),false,(579911/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 26, 20, 519, 10],⟨areaIndex (1,4,8),true,(18979/100000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 27, 50, 520, 11],⟨areaIndex (2,4,8),true,(169289/1000000)⟩⟩, .regular ⟨.polynomial 49,[549, 43, 544, 29, 32],⟨areaIndex (3,7,9),true,(47057/500000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 516, 9, 522, 25],⟨areaIndex (3,8,9),true,(41931/250000)⟩⟩, .regular ⟨.polynomial 45,[17, 32, 525, 51, 530, 551, 464],⟨areaIndex (0,4,7),true,(29811/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(29811/125000)⟩, ⟨areaIndex (3,8,9),true,(41931/250000)⟩, ⟨areaIndex (3,7,9),true,(47057/500000)⟩,
   ⟨areaIndex (2,4,8),true,(169289/1000000)⟩, ⟨areaIndex (1,4,8),true,(18979/100000)⟩, ⟨areaIndex (1,2,4),false,(579911/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(127597/1000000)⟩, ⟨areaIndex (2,3,7),true,(118529/1000000)⟩, ⟨areaIndex (1,2,3),true,(106003/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(110689/1000000)⟩, ⟨areaIndex (1,2,4),true,(35399/250000)⟩, ⟨areaIndex (2,8,9),true,(66277/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 11,[31, 8, 529, 19, 3, 540, 28],⟨areaIndex (2,4,7),true,(163631/1000000)⟩⟩, .regular ⟨.polynomial 40,[40, 37, 13, 541, 533, 26, 504],⟨areaIndex (1,7,9),true,(30457/250000)⟩⟩,
   .regular ⟨.polynomial 13,[528, 38, 540, 9, 543, 1, 512],⟨areaIndex (2,5,7),true,(139803/1000000)⟩⟩, .regular ⟨.polynomial 58,[561, 25, 546, 51, 12, 532, 23],⟨areaIndex (0,2,9),true,(5417/40000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 35, 23, 533, 14, 27, 507],⟨areaIndex (1,7,8),true,(60013/500000)⟩⟩, .regular ⟨.polynomial 17,[23, 522, 531, 39, 536, 7, 470],⟨areaIndex (4,7,9),true,(164721/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[532, 17, 537, 7, 48, 524, 509],⟨areaIndex (5,8,9),true,(98753/500000)⟩⟩, .regular ⟨.polynomial 60,[559, 554, 9],⟨areaIndex (0,3,9),true,(140057/500000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 555, 2],⟨areaIndex (0,4,9),true,(496209/1000000)⟩⟩, .regular ⟨.polynomial 46,[39, 549, 38],⟨areaIndex (1,2,3),false,(54753/100000)⟩⟩,
   .regular ⟨.polynomial 20,[550, 5, 33],⟨areaIndex (1,3,8),true,(44423/125000)⟩⟩, .regular ⟨.polynomial 62,[36, 9, 5],⟨areaIndex (1,4,9),true,(133837/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(133837/250000)⟩, ⟨areaIndex (1,3,8),true,(44423/125000)⟩, ⟨areaIndex (1,2,3),false,(54753/100000)⟩,
   ⟨areaIndex (0,4,9),true,(496209/1000000)⟩, ⟨areaIndex (0,3,9),true,(140057/500000)⟩, ⟨areaIndex (5,8,9),true,(98753/500000)⟩,
   ⟨areaIndex (4,7,9),true,(164721/1000000)⟩, ⟨areaIndex (1,7,8),true,(60013/500000)⟩, ⟨areaIndex (0,2,9),true,(5417/40000)⟩,
   ⟨areaIndex (2,5,7),true,(139803/1000000)⟩, ⟨areaIndex (1,7,9),true,(30457/250000)⟩, ⟨areaIndex (2,4,7),true,(163631/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 50,[515, 15, 536],⟨areaIndex (2,3,8),false,(564481/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 542, 36],⟨areaIndex (2,3,8),true,(353887/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 48, 8],⟨areaIndex (2,4,9),true,(230419/500000)⟩⟩, .regular ⟨.polynomial 63,[12, 49, 532],⟨areaIndex (2,5,9),true,(365289/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[540, 17, 534],⟨areaIndex (3,4,9),true,(88431/250000)⟩⟩, .regular ⟨.polynomial 27,[35],⟨areaIndex (2,4,5),false,(295731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[531, 12, 565, 18, 576, 28, 561],⟨areaIndex (1,2,7),true,(24559/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[529, 51, 44, 559, 562, 551, 4],⟨areaIndex (2,7,9),true,(53/400)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[530, 544, 24, 9, 530],⟨areaIndex (1,4,8),false,(20883/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[525, 538, 19, 45, 40, 547, 4],⟨areaIndex (3,4,7),true,(17527/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[526, 539, 20, 46, 26, 542, 540],⟨areaIndex (4,7,8),true,(6527/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[526, 1, 22, 30, 13, 28],⟨areaIndex (1,2,7),false,(81907/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(81907/250000)⟩, ⟨areaIndex (4,7,8),true,(6527/62500)⟩, ⟨areaIndex (3,4,7),true,(17527/50000)⟩,
   ⟨areaIndex (1,4,8),false,(20883/50000)⟩, ⟨areaIndex (2,7,9),true,(53/400)⟩, ⟨areaIndex (1,2,7),true,(24559/250000)⟩,
   ⟨areaIndex (2,4,5),false,(295731/1000000)⟩, ⟨areaIndex (3,4,9),true,(88431/250000)⟩, ⟨areaIndex (2,5,9),true,(365289/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(230419/500000)⟩, ⟨areaIndex (2,3,8),true,(353887/1000000)⟩, ⟨areaIndex (2,3,8),false,(564481/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[527, 2, 23, 31, 567, 531, 529],⟨areaIndex (1,7,9),false,(40943/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[528, 549, 28, 11, 33, 535],⟨areaIndex (1,3,8),false,(144843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[529, 550, 29, 12, 529],⟨areaIndex (2,4,8),false,(379883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[530, 551, 30, 13, 9, 522],⟨areaIndex (4,5,8),false,(137153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[15, 51, 557, 35, 38, 47, 32],⟨areaIndex (1,4,7),true,(124433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[16, 52, 558, 36, 528, 12, 547],⟨areaIndex (4,7,9),false,(38621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[528, 547, 10, 27, 16, 553, 31],⟨areaIndex (3,7,8),true,(142393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[526, 551, 554, 555, 33, 25, 548],⟨areaIndex (7,8,9),true,(13239/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[47, 9, 1, 556, 51, 3],⟨areaIndex (1,4,8),true,(9491/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,7, true⟩,[48, 10, 2, 557, 573, 49],⟨areaIndex (1,7,8),false,(48977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[49, 11, 3, 558, 52, 33],⟨areaIndex (2,4,8),true,(169321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, true⟩,[50, 12, 4, 559, 528, 5],⟨areaIndex (7,8,9),false,(317/1000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(317/1000)⟩, ⟨areaIndex (2,4,8),true,(169321/1000000)⟩, ⟨areaIndex (1,7,8),false,(48977/200000)⟩,
   ⟨areaIndex (1,4,8),true,(9491/50000)⟩, ⟨areaIndex (7,8,9),true,(13239/125000)⟩, ⟨areaIndex (3,7,8),true,(142393/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(38621/100000)⟩, ⟨areaIndex (1,4,7),true,(124433/500000)⟩, ⟨areaIndex (4,5,8),false,(137153/500000)⟩,
   ⟨areaIndex (2,4,8),false,(379883/1000000)⟩, ⟨areaIndex (1,3,8),false,(144843/250000)⟩, ⟨areaIndex (1,7,9),false,(40943/100000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.support 64 ⟨areaIndex (3,4,9), areaIndex (3,4,5), areaIndex (3,5,9), (1156/625)⟩ [19, 531] ⟨areaIndex (3,5,9),true,(126699/500000)⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(126699/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(3619/31250)⟩, ⟨areaIndex (0,2,9),true,(5417/40000)⟩,
   ⟨areaIndex (0,3,9),true,(140057/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(496209/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(1726230283/2000000000)⟩, ⟨areaIndex (0,5,9),true,(353873/1000000)⟩, ⟨areaIndex (0,5,9),false,(69413/100000)⟩,
   ⟨areaIndex (1,2,3),true,(106003/1000000)⟩, ⟨areaIndex (1,2,3),false,(54753/100000)⟩, ⟨areaIndex (1,2,7),true,(24559/250000)⟩,
   ⟨areaIndex (1,2,7),false,(81907/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(731269/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(216511/250000)⟩, ⟨areaIndex (1,3,5),true,(9508075731/20000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(44423/125000)⟩, ⟨areaIndex (1,3,8),false,(144843/250000)⟩, ⟨areaIndex (1,3,9),true,(127597/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(7668170087/12500000000)⟩, ⟨areaIndex (1,4,7),true,(124433/500000)⟩, ⟨areaIndex (1,4,7),false,(21127/50000)⟩,
   ⟨areaIndex (1,4,8),true,(9491/50000)⟩, ⟨areaIndex (1,4,8),false,(20883/50000)⟩, ⟨areaIndex (1,4,9),true,(133837/250000)⟩,
   ⟨areaIndex (1,4,9),false,(216511/250000)⟩, ⟨areaIndex (1,7,8),true,(60013/500000)⟩, ⟨areaIndex (1,7,8),false,(48977/200000)⟩,
   ⟨areaIndex (1,7,9),false,(40943/100000)⟩, ⟨areaIndex (2,3,4),true,(704269/1000000)⟩, ⟨areaIndex (2,3,4),false,(20669228011/25000000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(118529/1000000)⟩, ⟨areaIndex (2,3,8),true,(353887/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(564481/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(5560469/12500000)⟩,
   ⟨areaIndex (2,4,5),true,(4330771989/25000000000)⟩, ⟨areaIndex (2,4,5),false,(295731/1000000)⟩, ⟨areaIndex (2,4,7),true,(163631/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(169321/1000000)⟩, ⟨areaIndex (2,4,8),false,(379883/1000000)⟩, ⟨areaIndex (2,4,9),true,(230419/500000)⟩,
   ⟨areaIndex (2,5,9),true,(365289/1000000)⟩, ⟨areaIndex (2,5,9),false,(87837781/125000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(53/400)⟩, ⟨areaIndex (2,7,9),false,(6495787699/20000000000)⟩, ⟨areaIndex (2,8,9),true,(66277/200000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(17527/50000)⟩, ⟨areaIndex (3,4,7),false,(104849/200000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(88431/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(126699/500000)⟩, ⟨areaIndex (3,7,8),true,(142393/1000000)⟩, ⟨areaIndex (3,7,9),true,(47057/500000)⟩,
   ⟨areaIndex (3,7,9),false,(3827054769/10000000000)⟩, ⟨areaIndex (3,8,9),false,(235281/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),false,(137153/500000)⟩, ⟨areaIndex (4,5,9),false,(762184791/1250000000)⟩, ⟨areaIndex (4,7,8),true,(6527/62500)⟩,
   ⟨areaIndex (4,7,9),true,(164721/1000000)⟩, ⟨areaIndex (4,7,9),false,(38621/100000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(98753/500000)⟩, ⟨areaIndex (7,8,9),true,(13239/125000)⟩,
   ⟨areaIndex (7,8,9),false,(317/1000)⟩]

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
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmpStage2
