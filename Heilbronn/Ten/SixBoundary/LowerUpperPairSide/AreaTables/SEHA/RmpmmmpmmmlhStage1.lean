module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmLH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmlhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((182493/500000),(598261/1000000)), ((29849/200000),(2163/6250)), ((68393/100000),(3523/4000)), ((31553/40000),(907/1000)), ((48627/250000),(25139/62500)), ((104303/125000),(986517/1000000)), ((82181/500000),(495169/1000000)), ((25427/200000),(104379/200000)), ((94237/125000),(216027/250000)), ((124161/250000),(65281/100000)), ((268067/1000000),(257377/500000)), ((114099/200000),(388263/500000)), ((104951/125000),(1)), ((31783/250000),(226151/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,8) true, Bracket.fact (6,7,9) false, Bracket.fact (6,8,9) false,
   Bracket.fact (3,6,8) false, Bracket.fact (4,8,9) true, Bracket.fact (2,6,8) false,
   Bracket.fact (1,5,6) false, Bracket.fact (0,6,7) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (1,4,6) true, Bracket.fact (1,6,8) false,
   Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(115604596681/250000000000)⟩, ⟨areaIndex (3,5,9),false,(99077736333/125000000000)⟩, ⟨areaIndex (3,4,5),false,(11494813261/62500000000)⟩,
   ⟨areaIndex (1,5,7),false,(802653130621/1000000000000)⟩, ⟨areaIndex (1,4,7),false,(173095850657/250000000000)⟩, ⟨areaIndex (1,4,5),false,(25091688153/62500000000)⟩,
   ⟨areaIndex (1,3,5),false,(194929897067/200000000000)⟩, ⟨areaIndex (1,3,4),false,(32602016561/40000000000)⟩, ⟨areaIndex (1,2,5),false,(144328423617/200000000000)⟩,
   ⟨areaIndex (1,2,3),false,(132695007/200000000)⟩, ⟨areaIndex (0,3,5),false,(621531/1000000)⟩, ⟨areaIndex (0,3,4),false,(138143480947/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(176523677341/250000000000)⟩, ⟨areaIndex (0,1,7),false,(133960108527/250000000000)⟩, ⟨areaIndex (0,1,5),false,(1344371553/6250000000)⟩,
   ⟨areaIndex (0,1,4),false,(23729297849/62500000000)⟩, ⟨areaIndex (0,1,3),false,(4406933707/6250000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,8),true,(54911935537/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(3177050723/4000000000)⟩, ⟨areaIndex (2,3,4),true,(9934465439/20000000000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(5116519363/6250000000)⟩,
   ⟨areaIndex (1,3,4),true,(37687337/62500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(704775371/2500000000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(65486220727/100000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(85648370311/200000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (115604596681/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (99077736333/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (11494813261/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (802653130621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (173095850657/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (25091688153/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (194929897067/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (32602016561/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (144328423617/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (132695007/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (621531/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (138143480947/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (176523677341/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (133960108527/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (1344371553/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (23729297849/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4406933707/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (54911935537/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (3177050723/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (9934465439/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (5116519363/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (37687337/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (704775371/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (65486220727/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85648370311/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,7) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,5,7) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,3,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,4,5,6,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 3 1 5 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 4 1 3 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 6 1 3 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 7 1 4 5 6

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 8 1 2 3 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 8 1 3 5 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 4 0 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 4 0 5 6 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 4 0 5 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 7 0 3 5 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 4 0 3 6 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 4 1 5 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 7 1 4 5 6

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 3 8 1 4 5 6

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 5 7 0 1 3 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 7 0 1 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 6 7 0 1 3 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 1 3 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 8 1 4 5 6

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,1,6,7)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,4,5,6)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,5,6,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,5,6,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (4,6,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (5,6,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[(1,4,5),(0,1,4)]), ((-2697/5000),[(1,4,5)]), ((2697/5000),[(0,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 4) (b := 1) (c := 0) (d := 5) (sg := false) (ps := [6]) (i := 0) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,7)]), ((1),[(1,6,8)]), ((-1),[(6,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 7 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,1,8) 6

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,5,7) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,3,5) 6

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,5,8) 6

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (4,6,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (5,6,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨1,0,5,6,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨6,0,1,4,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨6,0,1,5,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨6,0,3,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨6,1,4,5,7⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨6,1,4,5,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,0,1,5,6⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,0,1,6,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,0,3,5,6⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨7,3,5,6,8⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,0,3,6,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 0 3 1 5 6 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 3 4 5 6 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 4 3 5 6 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 0 7 4 5 6 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 54, 46],⟨areaIndex (1,6,7),false,(349841/1000000)⟩⟩, .regular ⟨.polynomial 1,[52, 50, 26],⟨areaIndex (0,3,4),true,(295823/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 40, 38],⟨areaIndex (4,5,6),false,(53867/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 37, 22],⟨areaIndex (1,7,8),false,(215327/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 26, 22],⟨areaIndex (3,5,7),false,(210311/500000)⟩⟩, .regular ⟨.polynomial 5,[47, 41, 46, 43, 10],⟨areaIndex (1,3,6),true,(329323/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 41, 46, 45, 12],⟨areaIndex (1,4,7),true,(227993/500000)⟩⟩, .regular ⟨.polynomial 7,[13, 3, 47, 41, 42],⟨areaIndex (1,3,8),false,(567421/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 43, 1, 44, 7],⟨areaIndex (1,4,5),true,(152853/500000)⟩⟩, .regular ⟨.polynomial 8,[47, 44, 2, 45, 14],⟨areaIndex (1,6,7),true,(133197/500000)⟩⟩,
   .regular ⟨.polynomial 9,[54, 39, 53, 41, 19],⟨areaIndex (2,5,9),true,(2357/15625)⟩⟩, .regular ⟨.polynomial 10,[68, 41, 63, 51, 20],⟨areaIndex (0,3,7),true,(151819/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(151819/1000000)⟩, ⟨areaIndex (2,5,9),true,(2357/15625)⟩, ⟨areaIndex (1,6,7),true,(133197/500000)⟩,
   ⟨areaIndex (1,4,5),true,(152853/500000)⟩, ⟨areaIndex (1,3,8),false,(567421/1000000)⟩, ⟨areaIndex (1,4,7),true,(227993/500000)⟩,
   ⟨areaIndex (1,3,6),true,(329323/1000000)⟩, ⟨areaIndex (3,5,7),false,(210311/500000)⟩, ⟨areaIndex (1,7,8),false,(215327/500000)⟩,
   ⟨areaIndex (4,5,6),false,(53867/250000)⟩, ⟨areaIndex (0,3,4),true,(295823/1000000)⟩, ⟨areaIndex (1,6,7),false,(349841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[54, 42, 52, 44, 21],⟨areaIndex (3,4,7),true,(154149/1000000)⟩⟩, .regular ⟨.polynomial 12,[54, 43, 53, 44, 8],⟨areaIndex (1,2,3),true,(71323/200000)⟩⟩,
   .regular ⟨.polynomial 12,[55, 44, 54, 45, 23],⟨areaIndex (3,5,7),true,(113041/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 0, 50, 41, 21],⟨areaIndex (4,5,7),true,(137133/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 35, 50, 1, 19],⟨areaIndex (3,5,8),true,(86719/500000)⟩⟩, .regular ⟨.polynomial 15,[48, 35, 6, 2, 18],⟨areaIndex (2,5,7),true,(80651/250000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 35, 7, 1, 19],⟨areaIndex (2,5,8),true,(631/5000)⟩⟩, .regular ⟨.polynomial 17,[4, 36, 43, 38, 19],⟨areaIndex (3,5,8),true,(185043/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 2, 55, 50, 15],⟨areaIndex (1,2,7),true,(56193/250000)⟩⟩, .regular ⟨.polynomial 19,[74, 1, 72, 55, 13],⟨areaIndex (0,5,8),true,(136713/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 73, 41, 79, 56, 10, 18],⟨areaIndex (0,3,5),true,(68141/200000)⟩⟩, .regular ⟨.polynomial 21,[8, 79, 58, 21, 63, 73, 29],⟨areaIndex (0,4,7),true,(35529/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(35529/125000)⟩, ⟨areaIndex (0,3,5),true,(68141/200000)⟩, ⟨areaIndex (0,5,8),true,(136713/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(56193/250000)⟩, ⟨areaIndex (3,5,8),true,(185043/1000000)⟩, ⟨areaIndex (2,5,8),true,(631/5000)⟩,
   ⟨areaIndex (2,5,7),true,(80651/250000)⟩, ⟨areaIndex (3,5,8),true,(86719/500000)⟩, ⟨areaIndex (4,5,7),true,(137133/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(113041/500000)⟩, ⟨areaIndex (1,2,3),true,(71323/200000)⟩, ⟨areaIndex (3,4,7),true,(154149/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[65, 70, 9, 78, 64, 72, 27],⟨areaIndex (0,3,6),true,(131823/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 71, 61, 1, 63, 72, 38],⟨areaIndex (4,5,6),true,(37703/250000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 72, 62, 2, 64, 73, 23],⟨areaIndex (0,1,7),true,(375049/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 5, 58, 80, 71, 78, 33],⟨areaIndex (0,2,8),true,(76071/250000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 81, 63, 79, 68, 6, 34],⟨areaIndex (0,7,8),true,(143983/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 66, 9, 85, 80, 20, 36],⟨areaIndex (0,5,8),true,(137099/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[78, 67, 75, 21, 0, 68, 45],⟨areaIndex (5,6,8),true,(26249/200000)⟩⟩, .regular ⟨.polynomial 28,[78, 68, 50, 87, 2, 22, 35],⟨areaIndex (0,5,8),true,(69261/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 5, 0, 72, 83, 67, 42],⟨areaIndex (1,7,8),true,(23623/100000)⟩⟩, .regular ⟨.polynomial 30,[8, 60, 78, 65, 84, 61, 45],⟨areaIndex (3,6,8),true,(119533/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[53, 76, 1, 60, 68, 21, 37],⟨areaIndex (3,4,8),true,(150819/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 75, 71, 22, 73, 20, 40],⟨areaIndex (3,6,7),true,(15377/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(15377/125000)⟩, ⟨areaIndex (3,4,8),true,(150819/1000000)⟩, ⟨areaIndex (3,6,8),true,(119533/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(23623/100000)⟩, ⟨areaIndex (0,5,8),true,(69261/500000)⟩, ⟨areaIndex (5,6,8),true,(26249/200000)⟩,
   ⟨areaIndex (0,5,8),true,(137099/1000000)⟩, ⟨areaIndex (0,7,8),true,(143983/1000000)⟩, ⟨areaIndex (0,2,8),true,(76071/250000)⟩,
   ⟨areaIndex (0,1,7),true,(375049/1000000)⟩, ⟨areaIndex (4,5,6),true,(37703/250000)⟩, ⟨areaIndex (0,3,6),true,(131823/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[27, 2, 72, 1, 74, 16, 33],⟨areaIndex (1,3,8),true,(314557/1000000)⟩⟩, .regular ⟨.polynomial 34,[94, 56, 88, 72, 90, 22, 29],⟨areaIndex (0,5,7),true,(295099/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[94, 57, 75, 0, 91, 22, 41],⟨areaIndex (0,4,8),true,(22837/200000)⟩⟩, .regular ⟨.polynomial 36,[2, 85, 90, 29, 92, 3, 55],⟨areaIndex (6,7,8),true,(125299/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[82, 59, 66, 7, 31, 63, 46],⟨areaIndex (4,7,8),true,(1707/15625)⟩⟩, .regular ⟨.polynomial 38,[32, 1, 77, 0, 79, 60, 38],⟨areaIndex (1,7,8),true,(66267/250000)⟩⟩,
   .regular ⟨.polynomial 39,[96, 88, 32],⟨areaIndex (0,1,7),true,(226197/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 14, 62],⟨areaIndex (0,5,7),true,(75101/200000)⟩⟩,
   .regular ⟨.polynomial 41,[82, 80, 18],⟨areaIndex (1,4,5),true,(84203/250000)⟩⟩, .regular ⟨.polynomial 42,[82, 3, 4],⟨areaIndex (1,4,7),true,(116829/250000)⟩⟩,
   .regular ⟨.polynomial 43,[82, 79, 15],⟨areaIndex (1,5,8),true,(63449/200000)⟩⟩, .regular ⟨.polynomial 44,[74, 28, 68],⟨areaIndex (2,4,5),true,(1561/5000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(1561/5000)⟩, ⟨areaIndex (1,5,8),true,(63449/200000)⟩, ⟨areaIndex (1,4,7),true,(116829/250000)⟩,
   ⟨areaIndex (1,4,5),true,(84203/250000)⟩, ⟨areaIndex (0,5,7),true,(75101/200000)⟩, ⟨areaIndex (0,1,7),true,(226197/500000)⟩,
   ⟨areaIndex (1,7,8),true,(66267/250000)⟩, ⟨areaIndex (4,7,8),true,(1707/15625)⟩, ⟨areaIndex (6,7,8),true,(125299/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(22837/200000)⟩, ⟨areaIndex (0,5,7),true,(295099/1000000)⟩, ⟨areaIndex (1,3,8),true,(314557/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[28, 14, 17],⟨areaIndex (3,5,6),true,(435821/1000000)⟩⟩, .regular ⟨.polynomial 46,[69, 8, 9],⟨areaIndex (4,6,7),true,(327547/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 69, 10],⟨areaIndex (5,6,7),true,(43693/125000)⟩⟩, .support 48 ⟨areaIndex (1,4,5), areaIndex (0,1,4), areaIndex (0,4,5), (2697/5000)⟩ [6, 66] ⟨areaIndex (0,4,5),true,(99739/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,3,8, false⟩,[65, 42, 98, 106, 103, 15, 75],⟨areaIndex (3,6,8),true,(131453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[64, 18, 14, 104, 99, 17, 3],⟨areaIndex (6,7,8),true,(138677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[64, 34, 22, 105, 11, 94, 89],⟨areaIndex (1,7,8),true,(289927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[64, 85, 95, 34, 108, 27, 106],⟨areaIndex (0,7,8),true,(148687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[65, 86, 96, 35, 64, 62],⟨areaIndex (1,5,7),false,(100321/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[66, 87, 97, 36, 12, 9, 83],⟨areaIndex (4,5,7),true,(1579/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,4,5, false⟩,[64, 9, 94, 52, 13, 84],⟨areaIndex (4,5,6),true,(159481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,0,4, false⟩,[64, 0, 95, 97, 74, 7],⟨areaIndex (0,4,6),false,(22583/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,6),false,(22583/125000)⟩, ⟨areaIndex (4,5,6),true,(159481/1000000)⟩, ⟨areaIndex (4,5,7),true,(1579/10000)⟩,
   ⟨areaIndex (1,5,7),false,(100321/125000)⟩, ⟨areaIndex (0,7,8),true,(148687/1000000)⟩, ⟨areaIndex (1,7,8),true,(289927/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(138677/1000000)⟩, ⟨areaIndex (3,6,8),true,(131453/1000000)⟩, ⟨areaIndex (0,4,5),true,(99739/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(43693/125000)⟩, ⟨areaIndex (4,6,7),true,(327547/1000000)⟩, ⟨areaIndex (3,5,6),true,(435821/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,1,5, false⟩,[65, 1, 96, 98, 65],⟨areaIndex (1,5,6),false,(148987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,1,7, false⟩,[66, 2, 97, 99, 15, 96],⟨areaIndex (1,6,7),true,(269019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,8, false⟩,[67, 3, 98, 100, 99, 15],⟨areaIndex (1,6,8),true,(95033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,5, true⟩,[68, 4, 99, 101, 69, 89],⟨areaIndex (3,5,6),false,(501551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[69, 5, 100, 102, 104, 51, 49],⟨areaIndex (3,6,7),true,(137993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,5,7, false⟩,[70, 6, 101, 103, 8, 7],⟨areaIndex (5,6,7),false,(4927/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[9, 15, 4, 102, 21, 8],⟨areaIndex (4,5,6),true,(164989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,0,5, true⟩,[10, 86, 12, 20, 122, 23],⟨areaIndex (0,5,8),true,(159209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,7, true⟩,[11, 87, 13, 21, 11],⟨areaIndex (1,7,8),false,(392323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,6, false⟩,[12, 88, 14, 22, 63, 5, 4],⟨areaIndex (3,6,8),false,(38117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,6,7, true⟩,[13, 89, 15, 23, 8, 4],⟨areaIndex (6,7,8),false,(80753/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,1,5, false⟩,[5, 17, 90, 40, 10, 14],⟨areaIndex (1,5,8),false,(365993/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(365993/1000000)⟩, ⟨areaIndex (6,7,8),false,(80753/500000)⟩, ⟨areaIndex (3,6,8),false,(38117/250000)⟩,
   ⟨areaIndex (1,7,8),false,(392323/1000000)⟩, ⟨areaIndex (0,5,8),true,(159209/1000000)⟩, ⟨areaIndex (4,5,6),true,(164989/1000000)⟩,
   ⟨areaIndex (5,6,7),false,(4927/12500)⟩, ⟨areaIndex (3,6,7),true,(137993/1000000)⟩, ⟨areaIndex (3,5,6),false,(501551/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(95033/1000000)⟩, ⟨areaIndex (1,6,7),true,(269019/1000000)⟩, ⟨areaIndex (1,5,6),false,(148987/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,7), 8,1,6, false⟩,[6, 18, 91, 41, 108, 71],⟨areaIndex (1,6,8),false,(55747/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,4,7, true⟩,[7, 19, 92, 42, 15, 23],⟨areaIndex (4,7,8),true,(33209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,5,6, true⟩,[8, 20, 93, 43, 8],⟨areaIndex (5,6,8),false,(162483/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 21],⟨areaIndex (1,5,7),true,(9257/12500)⟩⟩,
   .regular ⟨.polynomial 50,[130, 121, 13],⟨areaIndex (0,1,8),true,(281033/1000000)⟩⟩, .regular ⟨.polynomial 51,[128, 9, 57],⟨areaIndex (0,3,5),true,(109313/250000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 22, 97],⟨areaIndex (0,5,7),true,(6264/15625)⟩⟩, .regular ⟨.polynomial 53,[73, 115, 30],⟨areaIndex (1,3,5),true,(26817/31250)⟩⟩,
   .regular ⟨.polynomial 2,[118, 116, 13],⟨areaIndex (1,4,5),true,(350989/1000000)⟩⟩, .regular ⟨.polynomial 54,[117, 18, 50],⟨areaIndex (1,5,8),true,(159639/500000)⟩⟩,
   .regular ⟨.polynomial 55,[102, 8, 28],⟨areaIndex (4,6,7),true,(364513/1000000)⟩⟩, .regular ⟨.polynomial 56,[52, 102, 29],⟨areaIndex (5,6,7),true,(181461/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(181461/500000)⟩, ⟨areaIndex (4,6,7),true,(364513/1000000)⟩, ⟨areaIndex (1,5,8),true,(159639/500000)⟩,
   ⟨areaIndex (1,4,5),true,(350989/1000000)⟩, ⟨areaIndex (1,3,5),true,(26817/31250)⟩, ⟨areaIndex (0,5,7),true,(6264/15625)⟩,
   ⟨areaIndex (0,3,5),true,(109313/250000)⟩, ⟨areaIndex (0,1,8),true,(281033/1000000)⟩, ⟨areaIndex (1,5,7),true,(9257/12500)⟩,
   ⟨areaIndex (5,6,8),false,(162483/1000000)⟩, ⟨areaIndex (4,7,8),true,(33209/250000)⟩, ⟨areaIndex (1,6,8),false,(55747/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[139, 21, 7, 120, 12],⟨areaIndex (0,1,6),true,(95559/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 115, 125, 116, 94],⟨areaIndex (3,5,7),true,(231619/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 5, 100, 88, 92],⟨areaIndex (0,4,5),true,(14609/125000)⟩⟩, .regular ⟨.polynomial 59,[6, 106, 5, 29, 30],⟨areaIndex (4,5,8),true,(103487/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 108, 133, 126, 15],⟨areaIndex (0,4,6),true,(157281/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 109, 134, 127, 29],⟨areaIndex (1,6,8),true,(12133/125000)⟩⟩,
   .regular ⟨.polynomial 60,[30, 17, 135, 128, 110],⟨areaIndex (0,1,6),false,(123591/1000000)⟩⟩, .regular ⟨.polynomial 61,[139, 1, 136, 127, 0],⟨areaIndex (5,6,8),true,(143019/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[138, 39, 137, 27, 21],⟨areaIndex (0,3,6),true,(31031/200000)⟩⟩, .regular ⟨.polynomial 63,[131, 9, 129, 10, 90],⟨areaIndex (1,6,7),true,(156987/500000)⟩⟩,
   .regular ⟨.polynomial 64,[132, 2, 130, 114, 91],⟨areaIndex (1,6,8),true,(10187/100000)⟩⟩, .regular ⟨.polynomial 64,[133, 3, 131, 115, 22],⟨areaIndex (4,5,6),true,(196869/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(196869/1000000)⟩, ⟨areaIndex (1,6,8),true,(10187/100000)⟩, ⟨areaIndex (1,6,7),true,(156987/500000)⟩,
   ⟨areaIndex (0,3,6),true,(31031/200000)⟩, ⟨areaIndex (5,6,8),true,(143019/1000000)⟩, ⟨areaIndex (0,1,6),false,(123591/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(12133/125000)⟩, ⟨areaIndex (0,4,6),true,(157281/1000000)⟩, ⟨areaIndex (4,5,8),true,(103487/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(14609/125000)⟩, ⟨areaIndex (3,5,7),true,(231619/1000000)⟩, ⟨areaIndex (0,1,6),true,(95559/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[17, 2, 142, 20, 30],⟨areaIndex (0,1,7),true,(49407/100000)⟩⟩, .regular ⟨.polynomial 65,[18, 3, 143, 21, 110],⟨areaIndex (5,6,7),true,(181717/500000)⟩⟩,
   .regular ⟨.polynomial 65,[111, 32, 144, 22, 4],⟨areaIndex (0,5,7),false,(226667/500000)⟩⟩, .regular ⟨.polynomial 66,[2, 118, 43, 23, 0],⟨areaIndex (1,7,8),true,(344249/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[146, 0, 44, 6, 113],⟨areaIndex (6,7,8),true,(14687/100000)⟩⟩, .regular ⟨.polynomial 68,[22, 36, 147, 15, 35],⟨areaIndex (0,3,7),true,(39/200)⟩⟩,
   .regular ⟨.polynomial 69,[16, 1, 37, 121, 36],⟨areaIndex (3,7,8),true,(118863/1000000)⟩⟩, .regular ⟨.polynomial 70,[154, 2, 148, 0, 33],⟨areaIndex (0,7,8),true,(162087/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[140, 155, 9, 26, 22, 11, 29],⟨areaIndex (0,1,3),true,(632247/1000000)⟩⟩, .regular ⟨.polynomial 20,[29, 156, 124, 0, 23, 3, 36],⟨areaIndex (0,3,5),true,(484117/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[10, 157, 126, 0, 18, 13, 31],⟨areaIndex (0,3,4),true,(244297/500000)⟩⟩, .regular ⟨.polynomial 73,[9, 0, 42, 20, 21, 18, 43],⟨areaIndex (0,4,7),true,(458833/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(458833/1000000)⟩, ⟨areaIndex (0,3,4),true,(244297/500000)⟩, ⟨areaIndex (0,3,5),true,(484117/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(632247/1000000)⟩, ⟨areaIndex (0,7,8),true,(162087/1000000)⟩, ⟨areaIndex (3,7,8),true,(118863/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(39/200)⟩, ⟨areaIndex (6,7,8),true,(14687/100000)⟩, ⟨areaIndex (1,7,8),true,(344249/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(226667/500000)⟩, ⟨areaIndex (5,6,7),true,(181717/500000)⟩, ⟨areaIndex (0,1,7),true,(49407/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[27, 154, 144, 0, 146, 29, 121],⟨areaIndex (4,5,6),true,(210131/1000000)⟩⟩, .regular ⟨.polynomial 23,[106, 122, 28, 155, 147, 30, 145],⟨areaIndex (0,4,7),false,(489583/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[35, 0, 130, 31, 22, 156, 6],⟨areaIndex (4,5,6),false,(100691/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(100691/500000)⟩, ⟨areaIndex (0,4,7),false,(489583/1000000)⟩, ⟨areaIndex (4,5,6),true,(210131/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (4,5,6)) (low := (210131/1000000))
    (high := (100691/500000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmlhStage1
