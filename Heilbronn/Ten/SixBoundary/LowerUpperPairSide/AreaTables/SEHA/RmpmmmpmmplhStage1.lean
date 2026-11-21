module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((377123/1000000),(153737/250000)), ((149307/1000000),(78551/200000)), ((148573/250000),(220187/250000)), ((159283/250000),(907/1000)), ((149307/1000000),(78551/200000)), ((823401/1000000),(1)), ((42133/250000),(567987/1000000)), ((63571/500000),(247041/500000)), ((93007/125000),(174323/200000)), ((163757/500000),(132159/200000)), ((242307/1000000),(527587/1000000)), ((853/1600),(154727/200000)), ((388089/500000),(1)), ((63571/500000),(281/625))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true, Bracket.fact (6,7,8) true,
   Bracket.fact (3,6,8) false, Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(295446473797/500000000000)⟩, ⟨areaIndex (3,5,9),false,(400336723/500000000)⟩, ⟨areaIndex (3,4,9),false,(342117593797/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(13142611/19531250)⟩, ⟨areaIndex (2,3,5),false,(236182711/250000000)⟩, ⟨areaIndex (2,3,4),false,(161861879/200000000)⟩,
   ⟨areaIndex (1,5,9),false,(71704799/78125000)⟩, ⟨areaIndex (1,4,9),false,(850693/1000000)⟩, ⟨areaIndex (1,4,7),false,(180577/250000)⟩,
   ⟨areaIndex (1,3,5),false,(986114449/1000000000)⟩, ⟨areaIndex (1,3,4),false,(850693/1000000)⟩, ⟨areaIndex (1,2,5),false,(731441/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(731441/1000000)⟩, ⟨areaIndex (1,2,3),false,(663416987/1000000000)⟩, ⟨areaIndex (0,5,9),false,(622877/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(108581787271/200000000000)⟩, ⟨areaIndex (0,3,5),false,(622877/1000000)⟩, ⟨areaIndex (0,3,4),false,(584055836237/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(147565096541/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(107541989019/250000000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(149307/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(150048583781/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(171911061/1600000000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(80889126273/250000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(132911067157/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(917373867/8000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(149307/1000000)⟩, ⟨areaIndex (0,1,3),true,(415944163763/1000000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (295446473797/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (400336723/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (342117593797/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (13142611/19531250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236182711/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (161861879/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (71704799/78125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (850693/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (180577/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986114449/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (850693/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (731441/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (731441/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (663416987/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (622877/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (108581787271/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (622877/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (584055836237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (147565096541/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (107541989019/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (149307/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (150048583781/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (171911061/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (80889126273/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (132911067157/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (917373867/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (149307/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (415944163763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 1 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 6 1 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 6 1 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 0 2 3 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 0 3 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 4 3 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 3 0 4 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 3 1 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 7 0 1 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 9 2 3 6 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 8 9 2 3 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,1,6,7)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,2,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,6,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,4,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (3,5,7,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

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

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,1,7) 6

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,1,9) 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,4,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,4,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,3,6) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,5,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,8,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (5,6,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 8 1 2 3 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 8 1 3 5 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 5 8 1 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 5 9 0 1 3 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,3,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 3 2 5 7 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 4 8 0 1 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (2,5,7) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,5,8,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 54, 42],⟨areaIndex (1,2,7),false,(477417/1000000)⟩⟩, .regular ⟨.polynomial 1,[60, 52, 39],⟨areaIndex (1,2,4),true,(73361/250000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 57, 52],⟨areaIndex (3,5,6),false,(160023/200000)⟩⟩, .regular ⟨.polynomial 3,[7, 45, 39],⟨areaIndex (3,5,7),false,(572731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 53, 58, 56, 13],⟨areaIndex (1,4,7),true,(441443/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 53, 58, 57, 14],⟨areaIndex (1,4,9),true,(93921/200000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 43, 49, 45, 10],⟨areaIndex (2,4,6),true,(6237/50000)⟩⟩, .regular ⟨.polynomial 7,[84, 49, 78, 61, 20],⟨areaIndex (0,3,7),true,(33209/250000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 50, 62, 53, 21],⟨areaIndex (3,4,7),true,(145427/1000000)⟩⟩, .regular ⟨.polynomial 9,[65, 51, 63, 53, 22],⟨areaIndex (3,5,7),true,(101229/500000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 48, 61, 55, 22],⟨areaIndex (3,4,8),true,(131903/1000000)⟩⟩, .regular ⟨.polynomial 11,[63, 1, 60, 43, 20],⟨areaIndex (4,5,7),true,(12013/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(12013/125000)⟩, ⟨areaIndex (3,4,8),true,(131903/1000000)⟩, ⟨areaIndex (3,5,7),true,(101229/500000)⟩,
   ⟨areaIndex (3,4,7),true,(145427/1000000)⟩, ⟨areaIndex (0,3,7),true,(33209/250000)⟩, ⟨areaIndex (2,4,6),true,(6237/50000)⟩,
   ⟨areaIndex (1,4,9),true,(93921/200000)⟩, ⟨areaIndex (1,4,7),true,(441443/1000000)⟩, ⟨areaIndex (3,5,7),false,(572731/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(160023/200000)⟩, ⟨areaIndex (1,2,4),true,(73361/250000)⟩, ⟨areaIndex (1,2,7),false,(477417/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 48, 61, 54, 8],⟨areaIndex (1,2,7),true,(31599/200000)⟩⟩, .regular ⟨.polynomial 13,[67, 33, 62, 41, 9],⟨areaIndex (1,7,9),true,(7987/62500)⟩⟩,
   .regular ⟨.polynomial 14,[63, 39, 0, 2, 22],⟨areaIndex (5,7,9),true,(53179/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 85, 53, 92, 66, 86, 32],⟨areaIndex (1,2,8),true,(197611/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 85, 35, 87, 50, 86, 32],⟨areaIndex (2,8,9),true,(162691/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 78, 48, 91, 70, 81, 23],⟨areaIndex (0,3,6),true,(1657/12500)⟩⟩,
   .regular ⟨.polynomial 18,[67, 79, 3, 92, 4, 82, 24],⟨areaIndex (0,6,7),true,(47023/500000)⟩⟩, .regular ⟨.polynomial 19,[90, 70, 60, 95, 89, 17, 29],⟨areaIndex (0,2,8),true,(4349/31250)⟩⟩,
   .regular ⟨.polynomial 20,[90, 14, 47, 96, 89, 71, 30],⟨areaIndex (0,8,9),true,(130807/1000000)⟩⟩, .regular ⟨.polynomial 21,[40, 78, 48, 73, 52, 72, 28],⟨areaIndex (3,5,8),true,(72927/500000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 62, 47, 93, 87, 64, 27],⟨areaIndex (0,7,9),true,(65167/500000)⟩⟩, .regular ⟨.polynomial 23,[72, 63, 8, 83, 71, 65, 27],⟨areaIndex (1,7,9),true,(33609/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(33609/200000)⟩, ⟨areaIndex (0,7,9),true,(65167/500000)⟩, ⟨areaIndex (3,5,8),true,(72927/500000)⟩,
   ⟨areaIndex (0,8,9),true,(130807/1000000)⟩, ⟨areaIndex (0,2,8),true,(4349/31250)⟩, ⟨areaIndex (0,6,7),true,(47023/500000)⟩,
   ⟨areaIndex (0,3,6),true,(1657/12500)⟩, ⟨areaIndex (2,8,9),true,(162691/1000000)⟩, ⟨areaIndex (1,2,8),true,(197611/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(53179/500000)⟩, ⟨areaIndex (1,7,9),true,(7987/62500)⟩, ⟨areaIndex (1,2,7),true,(31599/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[101, 45, 94, 73, 97, 14, 39],⟨areaIndex (1,3,8),true,(46579/200000)⟩⟩, .regular ⟨.polynomial 25,[68, 10, 55, 59, 67, 47, 26],⟨areaIndex (2,6,7),true,(50937/500000)⟩⟩,
   .regular ⟨.polynomial 26,[58, 59, 65, 54, 70, 51, 31],⟨areaIndex (5,7,9),true,(122497/1000000)⟩⟩, .regular ⟨.polynomial 27,[72, 46, 59, 10, 66, 54, 31],⟨areaIndex (4,8,9),true,(35189/250000)⟩⟩,
   .regular ⟨.polynomial 28,[102, 9, 75],⟨areaIndex (0,1,7),true,(140023/500000)⟩⟩, .regular ⟨.polynomial 29,[99, 95, 18],⟨areaIndex (0,3,4),true,(317903/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[100, 93, 8],⟨areaIndex (0,3,5),true,(165927/500000)⟩⟩, .regular ⟨.polynomial 31,[23, 8, 59],⟨areaIndex (0,3,9),true,(35617/100000)⟩⟩,
   .regular ⟨.polynomial 32,[98, 11, 4],⟨areaIndex (0,4,9),true,(364563/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 87, 75],⟨areaIndex (1,2,3),true,(68799/200000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 85, 72],⟨areaIndex (1,2,4),true,(383611/1000000)⟩⟩, .regular ⟨.polynomial 35,[89, 11, 63],⟨areaIndex (1,3,9),true,(70809/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(70809/200000)⟩, ⟨areaIndex (1,2,4),true,(383611/1000000)⟩, ⟨areaIndex (1,2,3),true,(68799/200000)⟩,
   ⟨areaIndex (0,4,9),true,(364563/1000000)⟩, ⟨areaIndex (0,3,9),true,(35617/100000)⟩, ⟨areaIndex (0,3,5),true,(165927/500000)⟩,
   ⟨areaIndex (0,3,4),true,(317903/1000000)⟩, ⟨areaIndex (0,1,7),true,(140023/500000)⟩, ⟨areaIndex (4,8,9),true,(35189/250000)⟩,
   ⟨areaIndex (5,7,9),true,(122497/1000000)⟩, ⟨areaIndex (2,6,7),true,(50937/500000)⟩, ⟨areaIndex (1,3,8),true,(46579/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[78, 10, 66],⟨areaIndex (2,3,6),true,(143937/500000)⟩⟩, .regular ⟨.polynomial 37,[72, 20, 56],⟨areaIndex (2,5,9),true,(348691/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 66, 63],⟨areaIndex (3,4,9),true,(331427/1000000)⟩⟩, .regular ⟨.polynomial 39,[29, 67, 12],⟨areaIndex (3,5,9),true,(83591/200000)⟩⟩,
   .regular ⟨.polynomial 40,[6],⟨areaIndex (1,2,5),true,(68799/200000)⟩⟩, .regular ⟨.polynomial 41,[73],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 42,[81],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[61, 89, 104, 117, 12, 99, 3],⟨areaIndex (3,5,6),true,(20567/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,8, false⟩,[62, 90, 105, 118, 114, 19, 71],⟨areaIndex (3,6,8),true,(144347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[61, 23, 108, 115, 16, 99, 94],⟨areaIndex (1,7,8),true,(56633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[62, 24, 109, 116, 118, 10, 94],⟨areaIndex (1,8,9),true,(352167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[63, 25, 110, 117, 28, 77, 71],⟨areaIndex (6,7,8),true,(15127/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(15127/125000)⟩, ⟨areaIndex (1,8,9),true,(352167/1000000)⟩, ⟨areaIndex (1,7,8),true,(56633/250000)⟩,
   ⟨areaIndex (3,6,8),true,(144347/1000000)⟩, ⟨areaIndex (3,5,6),true,(20567/50000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(68799/200000)⟩, ⟨areaIndex (3,5,9),true,(83591/200000)⟩,
   ⟨areaIndex (3,4,9),true,(331427/1000000)⟩, ⟨areaIndex (2,5,9),true,(348691/1000000)⟩, ⟨areaIndex (2,3,6),true,(143937/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[62, 67, 27, 111, 18, 80, 9],⟨areaIndex (3,4,8),true,(81089/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[62, 91, 103, 36, 122, 29, 119],⟨areaIndex (0,7,8),true,(102509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[63, 92, 104, 37, 61, 59],⟨areaIndex (1,5,7),false,(812177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[64, 93, 105, 38, 10, 9],⟨areaIndex (2,5,7),false,(302243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[65, 94, 106, 39, 104, 91, 84],⟨areaIndex (4,5,7),true,(126967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[65, 91, 104, 37, 29, 86, 78],⟨areaIndex (7,8,9),true,(102541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[64, 5, 105, 29, 129, 23, 122],⟨areaIndex (0,5,8),true,(14889/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, false⟩,[64, 11, 105, 110, 19, 103],⟨areaIndex (1,6,9),true,(2471/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[63, 28, 9, 107, 108, 104],⟨areaIndex (1,5,8),true,(137679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[6, 81, 104, 107, 115, 19, 90],⟨areaIndex (2,6,9),true,(61139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[7, 79, 12, 1, 116, 20, 91],⟨areaIndex (2,8,9),true,(164317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[65, 78, 12, 2, 116, 91, 20],⟨areaIndex (3,4,8),true,(22609/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(22609/125000)⟩, ⟨areaIndex (2,8,9),true,(164317/1000000)⟩, ⟨areaIndex (2,6,9),true,(61139/500000)⟩,
   ⟨areaIndex (1,5,8),true,(137679/1000000)⟩, ⟨areaIndex (1,6,9),true,(2471/25000)⟩, ⟨areaIndex (0,5,8),true,(14889/125000)⟩,
   ⟨areaIndex (7,8,9),true,(102541/1000000)⟩, ⟨areaIndex (4,5,7),true,(126967/1000000)⟩, ⟨areaIndex (2,5,7),false,(302243/500000)⟩,
   ⟨areaIndex (1,5,7),false,(812177/1000000)⟩, ⟨areaIndex (0,7,8),true,(102509/1000000)⟩, ⟨areaIndex (3,4,8),true,(81089/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[66, 79, 13, 3, 55, 7, 85],⟨areaIndex (4,7,8),true,(141339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[64, 80, 2, 96, 105, 21],⟨areaIndex (3,5,8),true,(1921/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[64, 87, 90, 53, 28, 27, 120],⟨areaIndex (1,2,7),true,(83307/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[65, 88, 91, 54, 107, 102, 25],⟨areaIndex (2,5,7),true,(175109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[66, 89, 92, 55, 27, 57, 6],⟨areaIndex (2,6,7),true,(907/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[67, 90, 93, 56, 3, 91, 84],⟨areaIndex (5,7,8),true,(101247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[63, 89, 21, 4, 143, 141, 140],⟨areaIndex (0,1,8),true,(16317/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,6, false⟩,[67, 13, 95, 96, 49, 129, 128],⟨areaIndex (0,6,7),true,(19973/200000)⟩⟩,
   .regular ⟨.polynomial 43,[97, 2],⟨areaIndex (2,3,5),true,(701097/1000000)⟩⟩, .regular ⟨.polynomial 44,[143, 1, 116],⟨areaIndex (0,1,7),true,(57173/200000)⟩⟩,
   .regular ⟨.polynomial 45,[144, 131, 14],⟨areaIndex (0,1,9),true,(7121/25000)⟩⟩, .regular ⟨.polynomial 46,[137, 21, 10],⟨areaIndex (0,4,7),true,(21053/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(21053/62500)⟩, ⟨areaIndex (0,1,9),true,(7121/25000)⟩, ⟨areaIndex (0,1,7),true,(57173/200000)⟩,
   ⟨areaIndex (2,3,5),true,(701097/1000000)⟩, ⟨areaIndex (0,6,7),true,(19973/200000)⟩, ⟨areaIndex (0,1,8),true,(16317/125000)⟩,
   ⟨areaIndex (5,7,8),true,(101247/1000000)⟩, ⟨areaIndex (2,6,7),true,(907/6250)⟩, ⟨areaIndex (2,5,7),true,(175109/500000)⟩,
   ⟨areaIndex (1,2,7),true,(83307/500000)⟩, ⟨areaIndex (3,5,8),true,(1921/12500)⟩, ⟨areaIndex (4,7,8),true,(141339/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[9, 126, 114],⟨areaIndex (1,2,3),true,(176307/500000)⟩⟩, .regular ⟨.polynomial 47,[124, 27, 12],⟨areaIndex (1,4,7),true,(460871/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[32, 116, 10],⟨areaIndex (3,5,7),false,(231891/500000)⟩⟩, .regular ⟨.polynomial 48,[117, 10, 105],⟨areaIndex (2,3,6),true,(4139/12500)⟩⟩,
   .regular ⟨.polynomial 49,[111, 17, 95],⟨areaIndex (2,5,9),true,(350317/1000000)⟩⟩, .regular ⟨.polynomial 50,[106, 105, 23],⟨areaIndex (3,8,9),true,(288541/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[101, 12, 30],⟨areaIndex (5,6,7),true,(315263/1000000)⟩⟩, .regular ⟨.polynomial 6,[124, 116, 3, 118, 37],⟨areaIndex (2,4,6),true,(72981/500000)⟩⟩,
   .regular ⟨.polynomial 9,[136, 122, 134, 11, 93],⟨areaIndex (3,5,7),true,(203453/1000000)⟩⟩, .regular ⟨.polynomial 52,[40, 15, 130, 116, 29],⟨areaIndex (1,5,8),true,(41097/250000)⟩⟩,
   .regular ⟨.polynomial 12,[136, 18, 131, 124, 7],⟨areaIndex (1,2,7),true,(13087/62500)⟩⟩, .regular ⟨.polynomial 15,[48, 153, 121, 160, 134, 154, 100],⟨areaIndex (1,2,8),true,(3312/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(3312/15625)⟩, ⟨areaIndex (1,2,7),true,(13087/62500)⟩, ⟨areaIndex (1,5,8),true,(41097/250000)⟩,
   ⟨areaIndex (3,5,7),true,(203453/1000000)⟩, ⟨areaIndex (2,4,6),true,(72981/500000)⟩, ⟨areaIndex (5,6,7),true,(315263/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(288541/1000000)⟩, ⟨areaIndex (2,5,9),true,(350317/1000000)⟩, ⟨areaIndex (2,3,6),true,(4139/12500)⟩,
   ⟨areaIndex (3,5,7),false,(231891/500000)⟩, ⟨areaIndex (1,4,7),true,(460871/1000000)⟩, ⟨areaIndex (1,2,3),true,(176307/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[119, 52, 103, 155, 7, 154, 100],⟨areaIndex (2,8,9),true,(184861/1000000)⟩⟩, .regular ⟨.polynomial 17,[141, 146, 45, 159, 49, 149, 91],⟨areaIndex (0,3,6),true,(38561/250000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 31, 17, 19, 45, 156, 95],⟨areaIndex (0,2,8),true,(167841/1000000)⟩⟩, .regular ⟨.polynomial 54,[47, 20, 135, 157, 51, 32, 96],⟨areaIndex (0,8,9),true,(81771/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 128, 113, 159, 55, 130, 45],⟨areaIndex (0,7,9),true,(19881/125000)⟩⟩, .regular ⟨.polynomial 23,[138, 129, 62, 16, 137, 131, 47],⟨areaIndex (1,7,9),true,(94971/500000)⟩⟩,
   .regular ⟨.polynomial 55,[147, 109, 51, 8, 54, 116, 97],⟨areaIndex (3,5,8),true,(33827/200000)⟩⟩, .regular ⟨.polynomial 56,[168, 110, 161, 139, 24, 51, 105],⟨areaIndex (1,3,8),true,(253313/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[124, 125, 131, 120, 23, 117, 49],⟨areaIndex (5,7,9),true,(8651/62500)⟩⟩, .regular ⟨.polynomial 27,[138, 112, 125, 8, 132, 15, 51],⟨areaIndex (4,8,9),true,(151819/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[164, 39, 3],⟨areaIndex (0,3,5),true,(381247/1000000)⟩⟩, .regular ⟨.polynomial 31,[87, 6, 123],⟨areaIndex (0,3,9),true,(96221/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(96221/250000)⟩, ⟨areaIndex (0,3,5),true,(381247/1000000)⟩, ⟨areaIndex (4,8,9),true,(151819/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(8651/62500)⟩, ⟨areaIndex (1,3,8),true,(253313/1000000)⟩, ⟨areaIndex (3,5,8),true,(33827/200000)⟩,
   ⟨areaIndex (1,7,9),true,(94971/500000)⟩, ⟨areaIndex (0,7,9),true,(19881/125000)⟩, ⟨areaIndex (0,8,9),true,(81771/500000)⟩,
   ⟨areaIndex (0,2,8),true,(167841/1000000)⟩, ⟨areaIndex (0,3,6),true,(38561/250000)⟩, ⟨areaIndex (2,8,9),true,(184861/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[162, 8, 2],⟨areaIndex (0,4,9),true,(408361/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 151, 139],⟨areaIndex (1,2,3),true,(6178/15625)⟩⟩,
   .regular ⟨.polynomial 34,[14, 149, 136],⟨areaIndex (1,2,4),true,(24873/62500)⟩⟩, .regular ⟨.polynomial 35,[153, 9, 127],⟨areaIndex (1,3,9),true,(187971/500000)⟩⟩,
   .regular ⟨.polynomial 37,[135, 15, 119],⟨areaIndex (2,5,9),true,(370861/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 129, 8],⟨areaIndex (3,5,9),true,(434869/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (1,2,5),true,(6178/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[119, 12, 48, 173, 33, 157, 152],⟨areaIndex (1,7,8),true,(235103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[120, 13, 49, 174, 33, 4, 152],⟨areaIndex (1,8,9),true,(363351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[121, 14, 50, 175, 37, 135, 26],⟨areaIndex (6,7,8),true,(128049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[119, 148, 160, 23, 39, 19, 176],⟨areaIndex (0,7,8),true,(108753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[120, 149, 161, 24, 4, 65],⟨areaIndex (2,5,7),false,(597281/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(597281/1000000)⟩, ⟨areaIndex (0,7,8),true,(108753/1000000)⟩, ⟨areaIndex (6,7,8),true,(128049/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(363351/1000000)⟩, ⟨areaIndex (1,7,8),true,(235103/1000000)⟩, ⟨areaIndex (1,2,5),true,(6178/15625)⟩,
   ⟨areaIndex (3,5,9),true,(434869/1000000)⟩, ⟨areaIndex (2,5,9),true,(370861/1000000)⟩, ⟨areaIndex (1,3,9),true,(187971/500000)⟩,
   ⟨areaIndex (1,2,4),true,(24873/62500)⟩, ⟨areaIndex (1,2,3),true,(6178/15625)⟩, ⟨areaIndex (0,4,9),true,(408361/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[120, 146, 159, 24, 18, 141, 133],⟨areaIndex (7,8,9),true,(4213/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[119, 49, 160, 17, 184, 14, 177],⟨areaIndex (0,5,8),true,(124511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[59, 31, 157, 160, 158, 20],⟨areaIndex (1,6,9),true,(101217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[60, 32, 158, 161, 169, 10, 144],⟨areaIndex (2,6,9),true,(124817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[118, 131, 7, 30, 169, 144, 73],⟨areaIndex (3,4,8),true,(18781/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[119, 132, 8, 31, 39, 60, 138],⟨areaIndex (4,7,8),true,(71861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[116, 139, 142, 105, 45, 153, 13],⟨areaIndex (2,5,7),true,(177947/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[117, 140, 143, 106, 39, 35, 3],⟨areaIndex (2,6,7),true,(155731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[118, 141, 144, 107, 25, 142, 135],⟨areaIndex (5,7,8),true,(25837/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,6, false⟩,[117, 8, 145, 146, 31, 179, 178],⟨areaIndex (0,6,7),true,(25979/250000)⟩⟩,
   .regular ⟨.polynomial 43,[147, 1],⟨areaIndex (2,3,5),true,(351599/500000)⟩⟩, .regular ⟨.polynomial 44,[193, 1, 166],⟨areaIndex (0,1,7),true,(72479/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(72479/250000)⟩, ⟨areaIndex (2,3,5),true,(351599/500000)⟩, ⟨areaIndex (0,6,7),true,(25979/250000)⟩,
   ⟨areaIndex (5,7,8),true,(25837/250000)⟩, ⟨areaIndex (2,6,7),true,(155731/1000000)⟩, ⟨areaIndex (2,5,7),true,(177947/500000)⟩,
   ⟨areaIndex (4,7,8),true,(71861/500000)⟩, ⟨areaIndex (3,4,8),true,(18781/100000)⟩, ⟨areaIndex (2,6,9),true,(124817/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(101217/1000000)⟩, ⟨areaIndex (0,5,8),true,(124511/1000000)⟩, ⟨areaIndex (7,8,9),true,(4213/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[194, 181, 9],⟨areaIndex (0,1,9),true,(287217/1000000)⟩⟩, .regular ⟨.polynomial 57,[191, 11, 30],⟨areaIndex (0,3,5),true,(193323/500000)⟩⟩,
   .regular ⟨.polynomial 46,[188, 15, 8],⟨areaIndex (0,4,7),true,(13819/40000)⟩⟩, .regular ⟨.polynomial 47,[174, 19, 9],⟨areaIndex (1,4,7),true,(18873/40000)⟩⟩,
   .regular ⟨.polynomial 3,[82, 166, 9],⟨areaIndex (3,5,7),false,(229053/500000)⟩⟩, .regular ⟨.polynomial 48,[167, 9, 155],⟨areaIndex (2,3,6),true,(341731/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[155, 154, 17],⟨areaIndex (3,8,9),true,(11653/40000)⟩⟩, .regular ⟨.polynomial 51,[150, 10, 21],⟨areaIndex (5,6,7),true,(324397/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[173, 165, 2, 167, 86],⟨areaIndex (2,4,6),true,(74613/500000)⟩⟩, .regular ⟨.polynomial 52,[26, 12, 178, 164, 21],⟨areaIndex (1,5,8),true,(88237/500000)⟩⟩,
   .regular ⟨.polynomial 12,[184, 15, 179, 172, 5],⟨areaIndex (1,2,7),true,(106569/500000)⟩⟩, .regular ⟨.polynomial 12,[185, 16, 180, 173, 130],⟨areaIndex (3,5,7),true,(204517/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(204517/1000000)⟩, ⟨areaIndex (1,2,7),true,(106569/500000)⟩, ⟨areaIndex (1,5,8),true,(88237/500000)⟩,
   ⟨areaIndex (2,4,6),true,(74613/500000)⟩, ⟨areaIndex (5,6,7),true,(324397/1000000)⟩, ⟨areaIndex (3,8,9),true,(11653/40000)⟩,
   ⟨areaIndex (2,3,6),true,(341731/1000000)⟩, ⟨areaIndex (3,5,7),false,(229053/500000)⟩, ⟨areaIndex (1,4,7),true,(18873/40000)⟩,
   ⟨areaIndex (0,4,7),true,(13819/40000)⟩, ⟨areaIndex (0,3,5),true,(193323/500000)⟩, ⟨areaIndex (0,1,9),true,(287217/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[33, 202, 170, 209, 183, 203, 149],⟨areaIndex (1,2,8),true,(107127/500000)⟩⟩, .regular ⟨.polynomial 58,[18, 203, 16, 204, 168, 125, 149],⟨areaIndex (2,7,8),true,(161181/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[169, 38, 153, 205, 33, 204, 150],⟨areaIndex (2,8,9),true,(24027/125000)⟩⟩, .regular ⟨.polynomial 53,[37, 25, 16, 68, 32, 205, 144],⟨areaIndex (0,2,8),true,(90149/500000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 69, 184, 206, 36, 26, 145],⟨areaIndex (0,8,9),true,(42621/250000)⟩⟩, .regular ⟨.polynomial 22,[14, 177, 162, 208, 40, 179, 94],⟨areaIndex (0,7,9),true,(16581/100000)⟩⟩,
   .regular ⟨.polynomial 23,[187, 178, 45, 40, 186, 180, 96],⟨areaIndex (1,7,9),true,(202659/1000000)⟩⟩, .regular ⟨.polynomial 59,[216, 165, 17, 190, 214, 26, 148],⟨areaIndex (0,4,8),true,(23351/250000)⟩⟩,
   .regular ⟨.polynomial 55,[197, 159, 101, 10, 40, 166, 147],⟨areaIndex (3,5,8),true,(88119/500000)⟩⟩, .regular ⟨.polynomial 56,[218, 160, 211, 189, 74, 39, 155],⟨areaIndex (1,3,8),true,(256857/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[174, 175, 181, 170, 23, 167, 99],⟨areaIndex (5,7,9),true,(138687/1000000)⟩⟩, .regular ⟨.polynomial 27,[188, 162, 175, 8, 182, 16, 101],⟨areaIndex (4,8,9),true,(15343/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(15343/100000)⟩, ⟨areaIndex (5,7,9),true,(138687/1000000)⟩, ⟨areaIndex (1,3,8),true,(256857/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(88119/500000)⟩, ⟨areaIndex (0,4,8),true,(23351/250000)⟩, ⟨areaIndex (1,7,9),true,(202659/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(16581/100000)⟩, ⟨areaIndex (0,8,9),true,(42621/250000)⟩, ⟨areaIndex (0,2,8),true,(90149/500000)⟩,
   ⟨areaIndex (2,8,9),true,(24027/125000)⟩, ⟨areaIndex (2,7,8),true,(161181/1000000)⟩, ⟨areaIndex (1,2,8),true,(107127/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[214, 34, 3],⟨areaIndex (0,3,5),true,(393749/1000000)⟩⟩, .regular ⟨.polynomial 31,[137, 7, 173],⟨areaIndex (0,3,9),true,(195823/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 9, 2],⟨areaIndex (0,4,9),true,(208659/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 201, 189],⟨areaIndex (1,2,3),true,(199569/500000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 199, 186],⟨areaIndex (1,2,4),true,(200127/500000)⟩⟩, .regular ⟨.polynomial 35,[203, 10, 177],⟨areaIndex (1,3,9),true,(388659/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[185, 15, 169],⟨areaIndex (2,5,9),true,(47277/125000)⟩⟩, .regular ⟨.polynomial 39,[19, 179, 8],⟨areaIndex (3,5,9),true,(109051/250000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (1,2,5),true,(199569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[169, 12, 43, 223, 33, 207, 202],⟨areaIndex (1,7,8),true,(238449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[170, 13, 44, 224, 33, 4, 202],⟨areaIndex (1,8,9),true,(36823/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[171, 14, 45, 225, 37, 185, 27],⟨areaIndex (6,7,8),true,(130637/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(130637/1000000)⟩, ⟨areaIndex (1,8,9),true,(36823/100000)⟩, ⟨areaIndex (1,7,8),true,(238449/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(199569/500000)⟩, ⟨areaIndex (3,5,9),true,(109051/250000)⟩, ⟨areaIndex (2,5,9),true,(47277/125000)⟩,
   ⟨areaIndex (1,3,9),true,(388659/1000000)⟩, ⟨areaIndex (1,2,4),true,(200127/500000)⟩, ⟨areaIndex (1,2,3),true,(199569/500000)⟩,
   ⟨areaIndex (0,4,9),true,(208659/500000)⟩, ⟨areaIndex (0,3,9),true,(195823/500000)⟩, ⟨areaIndex (0,3,5),true,(393749/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[169, 198, 210, 25, 89, 20, 226],⟨areaIndex (0,7,8),true,(110499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[170, 199, 211, 26, 4, 115],⟨areaIndex (2,5,7),false,(119351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[170, 196, 209, 25, 19, 191, 183],⟨areaIndex (7,8,9),true,(53471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[169, 46, 210, 17, 234, 14, 227],⟨areaIndex (0,5,8),true,(62939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[109, 32, 207, 210, 208, 21],⟨areaIndex (1,6,9),true,(102673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[110, 33, 208, 211, 219, 10, 194],⟨areaIndex (2,6,9),true,(125659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[168, 181, 7, 32, 219, 194, 123],⟨areaIndex (3,4,8),true,(3819/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[169, 182, 8, 33, 39, 110, 188],⟨areaIndex (4,7,8),true,(36253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[166, 189, 192, 155, 45, 203, 13],⟨areaIndex (2,5,7),true,(357743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[167, 190, 193, 156, 39, 36, 3],⟨areaIndex (2,6,7),true,(15823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[168, 191, 194, 157, 25, 192, 185],⟨areaIndex (5,7,8),true,(104313/1000000)⟩⟩, .regular ⟨.polynomial 43,[196, 0],⟨areaIndex (2,3,5),true,(704163/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(704163/1000000)⟩, ⟨areaIndex (5,7,8),true,(104313/1000000)⟩, ⟨areaIndex (2,6,7),true,(15823/100000)⟩,
   ⟨areaIndex (2,5,7),true,(357743/1000000)⟩, ⟨areaIndex (4,7,8),true,(36253/250000)⟩, ⟨areaIndex (3,4,8),true,(3819/20000)⟩,
   ⟨areaIndex (2,6,9),true,(125659/1000000)⟩, ⟨areaIndex (1,6,9),true,(102673/1000000)⟩, ⟨areaIndex (0,5,8),true,(62939/500000)⟩,
   ⟨areaIndex (7,8,9),true,(53471/500000)⟩, ⟨areaIndex (2,5,7),false,(119351/200000)⟩, ⟨areaIndex (0,7,8),true,(110499/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[242, 229, 7],⟨areaIndex (0,1,9),true,(288673/1000000)⟩⟩, .regular ⟨.polynomial 57,[239, 9, 28],⟨areaIndex (0,3,5),true,(98779/250000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 13, 6],⟨areaIndex (0,4,7),true,(69783/200000)⟩⟩, .regular ⟨.polynomial 47,[222, 17, 7],⟨areaIndex (1,4,7),true,(476461/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[130, 214, 7],⟨areaIndex (3,5,7),false,(456257/1000000)⟩⟩, .regular ⟨.polynomial 48,[215, 7, 203],⟨areaIndex (2,3,6),true,(34423/100000)⟩⟩,
   .regular ⟨.polynomial 60,[209, 40, 7],⟨areaIndex (2,5,7),true,(179247/500000)⟩⟩, .regular ⟨.polynomial 50,[204, 203, 16],⟨areaIndex (3,8,9),true,(146471/500000)⟩⟩,
   .regular ⟨.polynomial 51,[199, 9, 20],⟨areaIndex (5,6,7),true,(6559/20000)⟩⟩, .regular ⟨.polynomial 6,[222, 214, 3, 216, 135],⟨areaIndex (2,4,6),true,(29999/200000)⟩⟩,
   .regular ⟨.polynomial 52,[25, 11, 227, 213, 20],⟨areaIndex (1,5,8),true,(44481/250000)⟩⟩, .regular ⟨.polynomial 12,[233, 4, 228, 221, 6],⟨areaIndex (1,2,7),true,(53633/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(53633/250000)⟩, ⟨areaIndex (1,5,8),true,(44481/250000)⟩, ⟨areaIndex (2,4,6),true,(29999/200000)⟩,
   ⟨areaIndex (5,6,7),true,(6559/20000)⟩, ⟨areaIndex (3,8,9),true,(146471/500000)⟩, ⟨areaIndex (2,5,7),true,(179247/500000)⟩,
   ⟨areaIndex (2,3,6),true,(34423/100000)⟩, ⟨areaIndex (3,5,7),false,(456257/1000000)⟩, ⟨areaIndex (1,4,7),true,(476461/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(69783/200000)⟩, ⟨areaIndex (0,3,5),true,(98779/250000)⟩, ⟨areaIndex (0,1,9),true,(288673/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[234, 5, 229, 222, 179],⟨areaIndex (3,5,7),true,(205023/1000000)⟩⟩, .regular ⟨.polynomial 15,[32, 251, 219, 258, 232, 252, 198],⟨areaIndex (1,2,8),true,(107309/500000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 252, 15, 253, 217, 174, 198],⟨areaIndex (2,7,8),true,(162393/1000000)⟩⟩, .regular ⟨.polynomial 16,[218, 37, 202, 254, 32, 253, 199],⟨areaIndex (2,8,9),true,(48581/250000)⟩⟩,
   .regular ⟨.polynomial 17,[240, 245, 32, 258, 34, 248, 190],⟨areaIndex (0,3,6),true,(399/2500)⟩⟩, .regular ⟨.polynomial 18,[234, 246, 42, 259, 46, 249, 191],⟨areaIndex (0,6,7),true,(26227/250000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 26, 18, 119, 33, 256, 195],⟨areaIndex (0,2,8),true,(36361/200000)⟩⟩, .regular ⟨.polynomial 54,[35, 120, 235, 257, 37, 27, 196],⟨areaIndex (0,8,9),true,(34561/200000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 228, 213, 259, 41, 230, 145],⟨areaIndex (0,7,9),true,(167409/1000000)⟩⟩, .regular ⟨.polynomial 23,[238, 229, 46, 41, 237, 231, 147],⟨areaIndex (1,7,9),true,(4067/20000)⟩⟩,
   .regular ⟨.polynomial 59,[267, 216, 20, 241, 265, 27, 199],⟨areaIndex (0,4,8),true,(94499/1000000)⟩⟩, .regular ⟨.polynomial 55,[248, 210, 152, 12, 41, 217, 198],⟨areaIndex (3,5,8),true,(178193/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(178193/1000000)⟩, ⟨areaIndex (0,4,8),true,(94499/1000000)⟩, ⟨areaIndex (1,7,9),true,(4067/20000)⟩,
   ⟨areaIndex (0,7,9),true,(167409/1000000)⟩, ⟨areaIndex (0,8,9),true,(34561/200000)⟩, ⟨areaIndex (0,2,8),true,(36361/200000)⟩,
   ⟨areaIndex (0,6,7),true,(26227/250000)⟩, ⟨areaIndex (0,3,6),true,(399/2500)⟩, ⟨areaIndex (2,8,9),true,(48581/250000)⟩,
   ⟨areaIndex (2,7,8),true,(162393/1000000)⟩, ⟨areaIndex (1,2,8),true,(107309/500000)⟩, ⟨areaIndex (3,5,7),true,(205023/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 56,[269, 211, 262, 240, 125, 40, 206],⟨areaIndex (1,3,8),true,(257137/1000000)⟩⟩, .regular ⟨.polynomial 26,[225, 226, 232, 221, 25, 218, 150],⟨areaIndex (5,7,9),true,(138811/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[239, 213, 226, 10, 233, 18, 152],⟨areaIndex (4,8,9),true,(154143/1000000)⟩⟩, .regular ⟨.polynomial 28,[269, 9, 242],⟨areaIndex (0,1,7),true,(72727/250000)⟩⟩,
   .regular ⟨.polynomial 30,[266, 36, 4],⟨areaIndex (0,3,5),true,(397071/1000000)⟩⟩, .regular ⟨.polynomial 31,[189, 8, 225],⟨areaIndex (0,3,9),true,(78649/200000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 10, 3],⟨areaIndex (0,4,9),true,(421447/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 253, 241],⟨areaIndex (1,2,3),true,(100133/250000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 251, 238],⟨areaIndex (1,2,4),true,(200309/500000)⟩⟩, .regular ⟨.polynomial 35,[255, 11, 229],⟨areaIndex (1,3,9),true,(7787/20000)⟩⟩,
   .regular ⟨.polynomial 61,[237, 19, 35],⟨areaIndex (2,5,7),true,(179853/500000)⟩⟩, .regular ⟨.polynomial 37,[238, 19, 222],⟨areaIndex (2,5,9),true,(95081/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(95081/250000)⟩, ⟨areaIndex (2,5,7),true,(179853/500000)⟩, ⟨areaIndex (1,3,9),true,(7787/20000)⟩,
   ⟨areaIndex (1,2,4),true,(200309/500000)⟩, ⟨areaIndex (1,2,3),true,(100133/250000)⟩, ⟨areaIndex (0,4,9),true,(421447/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(78649/200000)⟩, ⟨areaIndex (0,3,5),true,(397071/1000000)⟩, ⟨areaIndex (0,1,7),true,(72727/250000)⟩,
   ⟨areaIndex (4,8,9),true,(154143/1000000)⟩, ⟨areaIndex (5,7,9),true,(138811/1000000)⟩, ⟨areaIndex (1,3,8),true,(257137/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[23, 232, 10],⟨areaIndex (3,5,9),true,(218417/500000)⟩⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (1,2,5),true,(100133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[222, 14, 46, 276, 10, 260, 255],⟨areaIndex (1,7,8),true,(239351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[223, 15, 47, 277, 38, 5, 255],⟨areaIndex (1,8,9),true,(369537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[224, 16, 48, 278, 22, 238, 31],⟨areaIndex (6,7,8),true,(65743/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[222, 251, 263, 29, 142, 22, 279],⟨areaIndex (0,7,8),true,(11071/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[223, 252, 264, 30, 4, 168],⟨areaIndex (2,5,7),false,(7457/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[223, 249, 262, 29, 21, 244, 236],⟨areaIndex (7,8,9),true,(10703/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[222, 49, 263, 19, 287, 15, 280],⟨areaIndex (0,5,8),true,(126241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[162, 36, 260, 263, 261, 23],⟨areaIndex (1,6,9),true,(3211/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[163, 37, 261, 264, 272, 10, 247],⟨areaIndex (2,6,9),true,(1259/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[221, 234, 7, 36, 272, 247, 176],⟨areaIndex (3,4,8),true,(191327/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(191327/1000000)⟩, ⟨areaIndex (2,6,9),true,(1259/10000)⟩, ⟨areaIndex (1,6,9),true,(3211/31250)⟩,
   ⟨areaIndex (0,5,8),true,(126241/1000000)⟩, ⟨areaIndex (7,8,9),true,(10703/100000)⟩, ⟨areaIndex (2,5,7),false,(7457/12500)⟩,
   ⟨areaIndex (0,7,8),true,(11071/100000)⟩, ⟨areaIndex (6,7,8),true,(65743/500000)⟩, ⟨areaIndex (1,8,9),true,(369537/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(239351/1000000)⟩, ⟨areaIndex (1,2,5),true,(100133/250000)⟩, ⟨areaIndex (3,5,9),true,(218417/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[222, 235, 8, 37, 44, 163, 241],⟨areaIndex (4,7,8),true,(14553/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[175, 36, 14, 259, 175],⟨areaIndex (3,5,7),false,(227147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[220, 243, 246, 209, 44, 40, 3],⟨areaIndex (2,6,7),true,(158849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[221, 244, 247, 210, 27, 245, 238],⟨areaIndex (5,7,8),true,(104579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,6, false⟩,[220, 8, 248, 249, 35, 282, 281],⟨areaIndex (0,6,7),true,(105063/1000000)⟩⟩, .regular ⟨.polynomial 43,[250, 1],⟨areaIndex (2,3,5),true,(704429/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[296, 1, 269],⟨areaIndex (0,1,7),true,(291063/1000000)⟩⟩, .regular ⟨.polynomial 45,[297, 284, 9],⟨areaIndex (0,1,9),true,(18047/62500)⟩⟩,
   .regular ⟨.polynomial 57,[294, 11, 32],⟨areaIndex (0,3,5),true,(198717/500000)⟩⟩, .regular ⟨.polynomial 46,[34, 15, 8],⟨areaIndex (0,4,7),true,(350739/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[277, 19, 9],⟨areaIndex (1,4,7),true,(477881/1000000)⟩⟩, .regular ⟨.polynomial 48,[269, 8, 257],⟨areaIndex (2,3,6),true,(344849/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(344849/1000000)⟩, ⟨areaIndex (1,4,7),true,(477881/1000000)⟩, ⟨areaIndex (0,4,7),true,(350739/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(198717/500000)⟩, ⟨areaIndex (0,1,9),true,(18047/62500)⟩, ⟨areaIndex (0,1,7),true,(291063/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(704429/1000000)⟩, ⟨areaIndex (0,6,7),true,(105063/1000000)⟩, ⟨areaIndex (5,7,8),true,(104579/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(158849/1000000)⟩, ⟨areaIndex (3,5,7),false,(227147/500000)⟩, ⟨areaIndex (4,7,8),true,(14553/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 60,[263, 45, 8],⟨areaIndex (2,5,7),true,(89993/250000)⟩⟩, .regular ⟨.polynomial 50,[258, 257, 17],⟨areaIndex (3,8,9),true,(29303/100000)⟩⟩,
   .regular ⟨.polynomial 51,[253, 10, 21],⟨areaIndex (5,6,7),true,(65813/200000)⟩⟩, .regular ⟨.polynomial 6,[276, 268, 3, 270, 189],⟨areaIndex (2,4,6),true,(30037/200000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 12, 281, 267, 21],⟨areaIndex (1,5,8),true,(44601/250000)⟩⟩, .regular ⟨.polynomial 12,[287, 4, 282, 275, 15],⟨areaIndex (1,2,7),true,(107881/500000)⟩⟩,
   .regular ⟨.polynomial 12,[288, 5, 283, 276, 233],⟨areaIndex (3,5,7),true,(205311/1000000)⟩⟩, .regular ⟨.polynomial 15,[34, 305, 273, 312, 286, 306, 252],⟨areaIndex (1,2,8),true,(53669/250000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 306, 16, 307, 271, 228, 252],⟨areaIndex (2,7,8),true,(162841/1000000)⟩⟩, .regular ⟨.polynomial 16,[272, 39, 256, 308, 33, 307, 253],⟨areaIndex (2,8,9),true,(194877/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[294, 299, 33, 312, 36, 302, 244],⟨areaIndex (0,3,6),true,(79867/500000)⟩⟩, .regular ⟨.polynomial 53,[39, 26, 17, 172, 33, 309, 248],⟨areaIndex (0,2,8),true,(182297/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(182297/1000000)⟩, ⟨areaIndex (0,3,6),true,(79867/500000)⟩, ⟨areaIndex (2,8,9),true,(194877/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(162841/1000000)⟩, ⟨areaIndex (1,2,8),true,(53669/250000)⟩, ⟨areaIndex (3,5,7),true,(205311/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(107881/500000)⟩, ⟨areaIndex (1,5,8),true,(44601/250000)⟩, ⟨areaIndex (2,4,6),true,(30037/200000)⟩,
   ⟨areaIndex (5,6,7),true,(65813/200000)⟩, ⟨areaIndex (3,8,9),true,(29303/100000)⟩, ⟨areaIndex (2,5,7),true,(89993/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 54,[35, 173, 288, 310, 38, 27, 249],⟨areaIndex (0,8,9),true,(541/3125)⟩⟩, .regular ⟨.polynomial 22,[15, 281, 266, 312, 42, 283, 198],⟨areaIndex (0,7,9),true,(168177/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[291, 282, 48, 42, 290, 284, 200],⟨areaIndex (1,7,9),true,(101809/500000)⟩⟩, .regular ⟨.polynomial 59,[320, 269, 18, 294, 318, 27, 252],⟨areaIndex (0,4,8),true,(94753/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[301, 263, 205, 11, 42, 270, 251],⟨areaIndex (3,5,8),true,(35691/200000)⟩⟩, .regular ⟨.polynomial 56,[322, 264, 315, 293, 178, 40, 259],⟨areaIndex (1,3,8),true,(257269/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[278, 279, 285, 274, 24, 271, 203],⟨areaIndex (5,7,9),true,(27769/200000)⟩⟩, .regular ⟨.polynomial 27,[292, 266, 279, 9, 286, 17, 205],⟨areaIndex (4,8,9),true,(154227/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[318, 35, 3],⟨areaIndex (0,3,5),true,(6214/15625)⟩⟩, .regular ⟨.polynomial 31,[241, 7, 277],⟨areaIndex (0,3,9),true,(394013/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 9, 2],⟨areaIndex (0,4,9),true,(4221/10000)⟩⟩, .regular ⟨.polynomial 33,[17, 305, 293],⟨areaIndex (1,2,3),true,(200881/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(200881/500000)⟩, ⟨areaIndex (0,4,9),true,(4221/10000)⟩, ⟨areaIndex (0,3,9),true,(394013/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(6214/15625)⟩, ⟨areaIndex (4,8,9),true,(154227/1000000)⟩, ⟨areaIndex (5,7,9),true,(27769/200000)⟩,
   ⟨areaIndex (1,3,8),true,(257269/1000000)⟩, ⟨areaIndex (3,5,8),true,(35691/200000)⟩, ⟨areaIndex (0,4,8),true,(94753/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(101809/500000)⟩, ⟨areaIndex (0,7,9),true,(168177/1000000)⟩, ⟨areaIndex (0,8,9),true,(541/3125)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[16, 303, 290],⟨areaIndex (1,2,4),true,(100169/250000)⟩⟩, .regular ⟨.polynomial 35,[307, 10, 281],⟨areaIndex (1,3,9),true,(194809/500000)⟩⟩,
   .regular ⟨.polynomial 61,[289, 17, 34],⟨areaIndex (2,5,7),true,(18021/50000)⟩⟩, .regular ⟨.polynomial 37,[290, 17, 274],⟨areaIndex (2,5,9),true,(380877/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 284, 9],⟨areaIndex (3,5,9),true,(109289/250000)⟩⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (1,2,5),true,(200881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[274, 13, 45, 328, 35, 312, 307],⟨areaIndex (1,7,8),true,(119739/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[275, 14, 46, 329, 35, 5, 307],⟨areaIndex (1,8,9),true,(369701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[276, 15, 47, 330, 39, 290, 29],⟨areaIndex (6,7,8),true,(65851/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[274, 303, 315, 27, 194, 21, 331],⟨areaIndex (0,7,8),true,(110779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[275, 304, 316, 28, 4, 220],⟨areaIndex (2,5,7),false,(149097/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[275, 301, 314, 27, 20, 296, 288],⟨areaIndex (7,8,9),true,(13383/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(13383/125000)⟩, ⟨areaIndex (2,5,7),false,(149097/250000)⟩, ⟨areaIndex (0,7,8),true,(110779/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(65851/500000)⟩, ⟨areaIndex (1,8,9),true,(369701/1000000)⟩, ⟨areaIndex (1,7,8),true,(119739/500000)⟩,
   ⟨areaIndex (1,2,5),true,(200881/500000)⟩, ⟨areaIndex (3,5,9),true,(109289/250000)⟩, ⟨areaIndex (2,5,9),true,(380877/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(18021/50000)⟩, ⟨areaIndex (1,3,9),true,(194809/500000)⟩, ⟨areaIndex (1,2,4),true,(100169/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[274, 48, 315, 18, 339, 15, 332],⟨areaIndex (0,5,8),true,(12631/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[214, 34, 312, 315, 313, 22],⟨areaIndex (1,6,9),true,(102783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[215, 35, 313, 316, 324, 10, 299],⟨areaIndex (2,6,9),true,(125963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[273, 286, 7, 34, 324, 299, 228],⟨areaIndex (3,4,8),true,(191451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[274, 287, 8, 35, 41, 215, 293],⟨areaIndex (4,7,8),true,(1821/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[227, 34, 14, 311, 227],⟨areaIndex (3,5,7),false,(22679/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[272, 295, 298, 261, 42, 38, 3],⟨areaIndex (2,6,7),true,(31801/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[273, 296, 299, 262, 26, 297, 290],⟨areaIndex (5,7,8),true,(52307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,6, false⟩,[272, 8, 300, 301, 33, 334, 333],⟨areaIndex (0,6,7),true,(105091/1000000)⟩⟩, .regular ⟨.polynomial 43,[302, 1],⟨areaIndex (2,3,5),true,(44029/62500)⟩⟩,
   .regular ⟨.polynomial 44,[348, 1, 321],⟨areaIndex (0,1,7),true,(291091/1000000)⟩⟩, .regular ⟨.polynomial 45,[349, 336, 9],⟨areaIndex (0,1,9),true,(288783/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(288783/1000000)⟩, ⟨areaIndex (0,1,7),true,(291091/1000000)⟩, ⟨areaIndex (2,3,5),true,(44029/62500)⟩,
   ⟨areaIndex (0,6,7),true,(105091/1000000)⟩, ⟨areaIndex (5,7,8),true,(52307/500000)⟩, ⟨areaIndex (2,6,7),true,(31801/200000)⟩,
   ⟨areaIndex (3,5,7),false,(22679/50000)⟩, ⟨areaIndex (4,7,8),true,(1821/12500)⟩, ⟨areaIndex (3,4,8),true,(191451/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(125963/1000000)⟩, ⟨areaIndex (1,6,9),true,(102783/1000000)⟩, ⟨areaIndex (0,5,8),true,(12631/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 57,[346, 11, 31],⟨areaIndex (0,3,5),true,(79553/200000)⟩⟩, .regular ⟨.polynomial 46,[33, 15, 8],⟨areaIndex (0,4,7),true,(87803/250000)⟩⟩,
   .regular ⟨.polynomial 47,[329, 19, 9],⟨areaIndex (1,4,7),true,(239079/500000)⟩⟩, .regular ⟨.polynomial 48,[321, 8, 309],⟨areaIndex (2,3,6),true,(69001/200000)⟩⟩,
   .regular ⟨.polynomial 60,[315, 43, 8],⟨areaIndex (2,5,7),true,(72091/200000)⟩⟩, .regular ⟨.polynomial 50,[310, 309, 17],⟨areaIndex (3,8,9),true,(36633/125000)⟩⟩,
   .regular ⟨.polynomial 51,[305, 10, 21],⟨areaIndex (5,6,7),true,(82329/250000)⟩⟩, .regular ⟨.polynomial 6,[328, 320, 3, 322, 241],⟨areaIndex (2,4,6),true,(150233/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 12, 333, 319, 21],⟨areaIndex (1,5,8),true,(35739/200000)⟩⟩, .regular ⟨.polynomial 12,[339, 4, 334, 327, 15],⟨areaIndex (1,2,7),true,(1081/5000)⟩⟩,
   .regular ⟨.polynomial 12,[340, 5, 335, 328, 285],⟨areaIndex (3,5,7),true,(41081/200000)⟩⟩, .regular ⟨.polynomial 15,[34, 357, 325, 364, 338, 358, 304],⟨areaIndex (1,2,8),true,(42937/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(42937/200000)⟩, ⟨areaIndex (3,5,7),true,(41081/200000)⟩, ⟨areaIndex (1,2,7),true,(1081/5000)⟩,
   ⟨areaIndex (1,5,8),true,(35739/200000)⟩, ⟨areaIndex (2,4,6),true,(150233/1000000)⟩, ⟨areaIndex (5,6,7),true,(82329/250000)⟩,
   ⟨areaIndex (3,8,9),true,(36633/125000)⟩, ⟨areaIndex (2,5,7),true,(72091/200000)⟩, ⟨areaIndex (2,3,6),true,(69001/200000)⟩,
   ⟨areaIndex (1,4,7),true,(239079/500000)⟩, ⟨areaIndex (0,4,7),true,(87803/250000)⟩, ⟨areaIndex (0,3,5),true,(79553/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 58,[7, 358, 16, 359, 323, 280, 304],⟨areaIndex (2,7,8),true,(162943/1000000)⟩⟩, .regular ⟨.polynomial 16,[324, 39, 308, 360, 33, 359, 305],⟨areaIndex (2,8,9),true,(97537/500000)⟩⟩,
   .regular ⟨.polynomial 17,[346, 351, 33, 364, 36, 354, 296],⟨areaIndex (0,3,6),true,(79897/500000)⟩⟩, .regular ⟨.polynomial 53,[39, 26, 17, 224, 33, 361, 300],⟨areaIndex (0,2,8),true,(182603/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[35, 225, 340, 362, 38, 27, 301],⟨areaIndex (0,8,9),true,(21653/125000)⟩⟩, .regular ⟨.polynomial 22,[15, 333, 318, 364, 42, 335, 250],⟨areaIndex (0,7,9),true,(168323/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[343, 334, 47, 42, 342, 336, 252],⟨areaIndex (1,7,9),true,(101911/500000)⟩⟩, .regular ⟨.polynomial 59,[372, 321, 18, 346, 370, 27, 304],⟨areaIndex (0,4,8),true,(23699/250000)⟩⟩,
   .regular ⟨.polynomial 55,[353, 315, 257, 11, 42, 322, 303],⟨areaIndex (3,5,8),true,(89299/500000)⟩⟩, .regular ⟨.polynomial 56,[374, 316, 367, 345, 230, 40, 311],⟨areaIndex (1,3,8),true,(257337/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[330, 331, 337, 326, 24, 323, 255],⟨areaIndex (5,7,9),true,(2777/20000)⟩⟩, .regular ⟨.polynomial 27,[344, 318, 331, 9, 338, 17, 257],⟨areaIndex (4,8,9),true,(77129/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(77129/500000)⟩, ⟨areaIndex (5,7,9),true,(2777/20000)⟩, ⟨areaIndex (1,3,8),true,(257337/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(89299/500000)⟩, ⟨areaIndex (0,4,8),true,(23699/250000)⟩, ⟨areaIndex (1,7,9),true,(101911/500000)⟩,
   ⟨areaIndex (0,7,9),true,(168323/1000000)⟩, ⟨areaIndex (0,8,9),true,(21653/125000)⟩, ⟨areaIndex (0,2,8),true,(182603/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(79897/500000)⟩, ⟨areaIndex (2,8,9),true,(97537/500000)⟩, ⟨areaIndex (2,7,8),true,(162943/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[370, 35, 3],⟨areaIndex (0,3,5),true,(99477/250000)⟩⟩, .regular ⟨.polynomial 31,[293, 7, 329],⟨areaIndex (0,3,9),true,(394159/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 9, 2],⟨areaIndex (0,4,9),true,(211139/500000)⟩⟩, .regular ⟨.polynomial 33,[17, 357, 345],⟨areaIndex (1,2,3),true,(2011/5000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 355, 342],⟨areaIndex (1,2,4),true,(80137/200000)⟩⟩, .regular ⟨.polynomial 35,[359, 10, 333],⟨areaIndex (1,3,9),true,(194911/500000)⟩⟩,
   .regular ⟨.polynomial 61,[341, 17, 34],⟨areaIndex (2,5,7),true,(360557/1000000)⟩⟩, .regular ⟨.polynomial 37,[342, 17, 326],⟨areaIndex (2,5,9),true,(190537/500000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 336, 9],⟨areaIndex (3,5,9),true,(87451/200000)⟩⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (1,2,5),true,(2011/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[326, 13, 45, 380, 35, 364, 359],⟨areaIndex (1,7,8),true,(59883/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[327, 14, 46, 381, 35, 5, 359],⟨areaIndex (1,8,9),true,(369773/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(369773/1000000)⟩, ⟨areaIndex (1,7,8),true,(59883/250000)⟩, ⟨areaIndex (1,2,5),true,(2011/5000)⟩,
   ⟨areaIndex (3,5,9),true,(87451/200000)⟩, ⟨areaIndex (2,5,9),true,(190537/500000)⟩, ⟨areaIndex (2,5,7),true,(360557/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(194911/500000)⟩, ⟨areaIndex (1,2,4),true,(80137/200000)⟩, ⟨areaIndex (1,2,3),true,(2011/5000)⟩,
   ⟨areaIndex (0,4,9),true,(211139/500000)⟩, ⟨areaIndex (0,3,9),true,(394159/1000000)⟩, ⟨areaIndex (0,3,5),true,(99477/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[328, 15, 47, 382, 39, 342, 29],⟨areaIndex (6,7,8),true,(527/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[326, 355, 367, 27, 246, 21, 383],⟨areaIndex (0,7,8),true,(55411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[327, 356, 368, 28, 4, 272],⟨areaIndex (2,5,7),false,(298163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[327, 353, 366, 27, 20, 348, 340],⟨areaIndex (7,8,9),true,(10709/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[326, 48, 367, 18, 391, 15, 384],⟨areaIndex (0,5,8),true,(126333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[266, 34, 364, 367, 365, 22],⟨areaIndex (1,6,9),true,(51403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[267, 35, 365, 368, 376, 10, 351],⟨areaIndex (2,6,9),true,(62993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[325, 338, 7, 34, 376, 351, 280],⟨areaIndex (3,4,8),true,(191527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[326, 339, 8, 35, 41, 267, 345],⟨areaIndex (4,7,8),true,(145711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[279, 34, 14, 363, 279],⟨areaIndex (3,5,7),false,(453443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[324, 347, 350, 313, 42, 38, 3],⟨areaIndex (2,6,7),true,(3181/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[325, 348, 351, 314, 26, 349, 342],⟨areaIndex (5,7,8),true,(52317/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(52317/500000)⟩, ⟨areaIndex (2,6,7),true,(3181/20000)⟩, ⟨areaIndex (3,5,7),false,(453443/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(145711/1000000)⟩, ⟨areaIndex (3,4,8),true,(191527/1000000)⟩, ⟨areaIndex (2,6,9),true,(62993/500000)⟩,
   ⟨areaIndex (1,6,9),true,(51403/500000)⟩, ⟨areaIndex (0,5,8),true,(126333/1000000)⟩, ⟨areaIndex (7,8,9),true,(10709/100000)⟩,
   ⟨areaIndex (2,5,7),false,(298163/500000)⟩, ⟨areaIndex (0,7,8),true,(55411/500000)⟩, ⟨areaIndex (6,7,8),true,(527/4000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,0,6, false⟩,[324, 8, 352, 353, 33, 386, 385],⟨areaIndex (0,6,7),true,(21021/200000)⟩⟩, .regular ⟨.polynomial 43,[354, 1],⟨areaIndex (2,3,5),true,(176121/250000)⟩⟩,
   .regular ⟨.polynomial 45,[400, 387, 8],⟨areaIndex (0,1,9),true,(144403/500000)⟩⟩, .regular ⟨.polynomial 57,[397, 10, 30],⟨areaIndex (0,3,5),true,(397931/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[32, 14, 7],⟨areaIndex (0,4,7),true,(351329/1000000)⟩⟩, .regular ⟨.polynomial 47,[380, 18, 8],⟨areaIndex (1,4,7),true,(478243/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[372, 7, 360],⟨areaIndex (2,3,6),true,(6901/20000)⟩⟩, .regular ⟨.polynomial 60,[366, 42, 7],⟨areaIndex (2,5,7),true,(360577/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[361, 360, 16],⟨areaIndex (3,8,9),true,(29309/100000)⟩⟩, .regular ⟨.polynomial 51,[356, 9, 20],⟨areaIndex (5,6,7),true,(41173/125000)⟩⟩,
   .regular ⟨.polynomial 6,[379, 371, 3, 373, 292],⟨areaIndex (2,4,6),true,(150247/1000000)⟩⟩, .regular ⟨.polynomial 52,[25, 11, 384, 370, 20],⟨areaIndex (1,5,8),true,(44701/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(44701/250000)⟩, ⟨areaIndex (2,4,6),true,(150247/1000000)⟩, ⟨areaIndex (5,6,7),true,(41173/125000)⟩,
   ⟨areaIndex (3,8,9),true,(29309/100000)⟩, ⟨areaIndex (2,5,7),true,(360577/1000000)⟩, ⟨areaIndex (2,3,6),true,(6901/20000)⟩,
   ⟨areaIndex (1,4,7),true,(478243/1000000)⟩, ⟨areaIndex (0,4,7),true,(351329/1000000)⟩, ⟨areaIndex (0,3,5),true,(397931/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(144403/500000)⟩, ⟨areaIndex (2,3,5),true,(176121/250000)⟩, ⟨areaIndex (0,6,7),true,(21021/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 12,[390, 4, 385, 378, 14],⟨areaIndex (1,2,7),true,(216291/1000000)⟩⟩, .regular ⟨.polynomial 12,[391, 5, 386, 379, 336],⟨areaIndex (3,5,7),true,(205429/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[33, 408, 376, 415, 389, 409, 355],⟨areaIndex (1,2,8),true,(214687/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 409, 15, 410, 374, 331, 355],⟨areaIndex (2,7,8),true,(81489/500000)⟩⟩,
   .regular ⟨.polynomial 16,[375, 38, 359, 411, 32, 410, 356],⟨areaIndex (2,8,9),true,(97563/500000)⟩⟩, .regular ⟨.polynomial 17,[397, 402, 32, 415, 35, 405, 347],⟨areaIndex (0,3,6),true,(9989/62500)⟩⟩,
   .regular ⟨.polynomial 53,[38, 25, 16, 275, 32, 412, 351],⟨areaIndex (0,2,8),true,(182713/1000000)⟩⟩, .regular ⟨.polynomial 54,[34, 276, 391, 413, 37, 26, 352],⟨areaIndex (0,8,9),true,(21659/125000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 384, 369, 415, 41, 386, 301],⟨areaIndex (0,7,9),true,(168361/1000000)⟩⟩, .regular ⟨.polynomial 23,[394, 385, 46, 41, 393, 387, 303],⟨areaIndex (1,7,9),true,(203891/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[423, 372, 18, 397, 421, 26, 355],⟨areaIndex (0,4,8),true,(94819/1000000)⟩⟩, .regular ⟨.polynomial 55,[404, 366, 308, 11, 41, 373, 354],⟨areaIndex (3,5,8),true,(178663/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(178663/1000000)⟩, ⟨areaIndex (0,4,8),true,(94819/1000000)⟩, ⟨areaIndex (1,7,9),true,(203891/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(168361/1000000)⟩, ⟨areaIndex (0,8,9),true,(21659/125000)⟩, ⟨areaIndex (0,2,8),true,(182713/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(9989/62500)⟩, ⟨areaIndex (2,8,9),true,(97563/500000)⟩, ⟨areaIndex (2,7,8),true,(81489/500000)⟩,
   ⟨areaIndex (1,2,8),true,(214687/1000000)⟩, ⟨areaIndex (3,5,7),true,(205429/1000000)⟩, ⟨areaIndex (1,2,7),true,(216291/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 56,[425, 367, 418, 396, 281, 39, 362],⟨areaIndex (1,3,8),true,(257357/1000000)⟩⟩, .regular ⟨.polynomial 26,[381, 382, 388, 377, 23, 374, 306],⟨areaIndex (5,7,9),true,(34713/250000)⟩⟩,
   .regular ⟨.polynomial 27,[395, 369, 382, 9, 389, 17, 308],⟨areaIndex (4,8,9),true,(154271/1000000)⟩⟩, .regular ⟨.polynomial 30,[421, 34, 3],⟨areaIndex (0,3,5),true,(99499/250000)⟩⟩,
   .regular ⟨.polynomial 31,[344, 7, 380],⟨areaIndex (0,3,9),true,(394197/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 9, 2],⟨areaIndex (0,4,9),true,(211181/500000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 408, 396],⟨areaIndex (1,2,3),true,(402291/1000000)⟩⟩, .regular ⟨.polynomial 35,[409, 9, 383],⟨areaIndex (1,3,9),true,(389891/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[391, 16, 32],⟨areaIndex (2,5,7),true,(90153/250000)⟩⟩, .regular ⟨.polynomial 37,[392, 16, 376],⟨areaIndex (2,5,9),true,(190563/500000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 386, 8],⟨areaIndex (3,5,9),true,(437281/1000000)⟩⟩, .regular ⟨.polynomial 40,[4],⟨areaIndex (1,2,5),true,(402291/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(402291/1000000)⟩, ⟨areaIndex (3,5,9),true,(437281/1000000)⟩, ⟨areaIndex (2,5,9),true,(190563/500000)⟩,
   ⟨areaIndex (2,5,7),true,(90153/250000)⟩, ⟨areaIndex (1,3,9),true,(389891/1000000)⟩, ⟨areaIndex (1,2,3),true,(402291/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(211181/500000)⟩, ⟨areaIndex (0,3,9),true,(394197/1000000)⟩, ⟨areaIndex (0,3,5),true,(99499/250000)⟩,
   ⟨areaIndex (4,8,9),true,(154271/1000000)⟩, ⟨areaIndex (5,7,9),true,(34713/250000)⟩, ⟨areaIndex (1,3,8),true,(257357/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[376, 12, 43, 430, 33, 4, 408],⟨areaIndex (1,8,9),true,(184903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[377, 13, 44, 431, 36, 391, 27],⟨areaIndex (6,7,8),true,(26353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[375, 404, 416, 25, 295, 19, 432],⟨areaIndex (0,7,8),true,(55419/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[376, 405, 417, 26, 3, 321],⟨areaIndex (2,5,7),false,(596313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[376, 402, 415, 25, 18, 397, 389],⟨areaIndex (7,8,9),true,(107099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[375, 45, 416, 16, 440, 13, 433],⟨areaIndex (0,5,8),true,(63171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[315, 32, 413, 416, 414, 20],⟨areaIndex (1,6,9),true,(51407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[316, 33, 414, 417, 425, 9, 400],⟨areaIndex (2,6,9),true,(15749/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[374, 387, 7, 32, 425, 400, 329],⟨areaIndex (3,4,8),true,(38311/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[375, 388, 8, 33, 39, 316, 394],⟨areaIndex (4,7,8),true,(145721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[328, 32, 13, 412, 328],⟨areaIndex (3,5,7),false,(113347/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[373, 396, 399, 362, 40, 36, 3],⟨areaIndex (2,6,7),true,(79531/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(79531/500000)⟩, ⟨areaIndex (3,5,7),false,(113347/250000)⟩, ⟨areaIndex (4,7,8),true,(145721/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(38311/200000)⟩, ⟨areaIndex (2,6,9),true,(15749/125000)⟩, ⟨areaIndex (1,6,9),true,(51407/500000)⟩,
   ⟨areaIndex (0,5,8),true,(63171/500000)⟩, ⟨areaIndex (7,8,9),true,(107099/1000000)⟩, ⟨areaIndex (2,5,7),false,(596313/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(55419/500000)⟩, ⟨areaIndex (6,7,8),true,(26353/200000)⟩, ⟨areaIndex (1,8,9),true,(184903/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[374, 397, 400, 363, 24, 398, 391],⟨areaIndex (5,7,8),true,(104643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,6, false⟩,[373, 8, 401, 402, 31, 435, 434],⟨areaIndex (0,6,7),true,(105111/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[403, 1],⟨areaIndex (2,3,5),true,(704493/1000000)⟩⟩, .regular ⟨.polynomial 45,[449, 436, 8],⟨areaIndex (0,1,9),true,(144407/500000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 13, 6],⟨areaIndex (0,4,7),true,(175689/500000)⟩⟩, .regular ⟨.polynomial 48,[419, 5, 407],⟨areaIndex (2,3,6),true,(172531/500000)⟩⟩,
   .regular ⟨.polynomial 60,[413, 38, 5],⟨areaIndex (2,5,7),true,(360621/1000000)⟩⟩, .regular ⟨.polynomial 51,[402, 6, 17],⟨areaIndex (5,6,7),true,(5147/15625)⟩⟩,
   .regular ⟨.polynomial 6,[425, 417, 2, 419, 338],⟨areaIndex (2,4,6),true,(150251/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 8, 430, 416, 17],⟨areaIndex (1,5,8),true,(17883/100000)⟩⟩,
   .regular ⟨.polynomial 12,[436, 3, 431, 424, 11],⟨areaIndex (1,2,7),true,(108163/500000)⟩⟩, .regular ⟨.polynomial 12,[437, 4, 432, 425, 382],⟨areaIndex (3,5,7),true,(102719/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(102719/500000)⟩, ⟨areaIndex (1,2,7),true,(108163/500000)⟩, ⟨areaIndex (1,5,8),true,(17883/100000)⟩,
   ⟨areaIndex (2,4,6),true,(150251/1000000)⟩, ⟨areaIndex (5,6,7),true,(5147/15625)⟩, ⟨areaIndex (2,5,7),true,(360621/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(172531/500000)⟩, ⟨areaIndex (0,4,7),true,(175689/500000)⟩, ⟨areaIndex (0,1,9),true,(144407/500000)⟩,
   ⟨areaIndex (2,3,5),true,(704493/1000000)⟩, ⟨areaIndex (0,6,7),true,(105111/1000000)⟩, ⟨areaIndex (5,7,8),true,(104643/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 58,[5, 454, 11, 455, 419, 376, 400],⟨areaIndex (2,7,8),true,(10187/62500)⟩⟩, .regular ⟨.polynomial 16,[420, 32, 404, 456, 27, 455, 401],⟨areaIndex (2,8,9),true,(195139/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 426, 411, 457, 32, 428, 343],⟨areaIndex (0,7,9),true,(84189/500000)⟩⟩, .regular ⟨.polynomial 23,[436, 427, 37, 32, 435, 429, 345],⟨areaIndex (1,7,9),true,(101953/500000)⟩⟩,
   .regular ⟨.polynomial 55,[445, 407, 349, 6, 32, 414, 395],⟨areaIndex (3,5,8),true,(178681/1000000)⟩⟩, .regular ⟨.polynomial 56,[466, 408, 459, 437, 322, 30, 403],⟨areaIndex (1,3,8),true,(257363/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[422, 423, 429, 418, 15, 415, 347],⟨areaIndex (5,7,9),true,(69427/500000)⟩⟩, .regular ⟨.polynomial 30,[461, 25, 2],⟨areaIndex (0,3,5),true,(398023/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[384, 5, 420],⟨areaIndex (0,3,9),true,(197107/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 447, 435],⟨areaIndex (1,2,3),true,(201163/500000)⟩⟩,
   .regular ⟨.polynomial 35,[448, 6, 422],⟨areaIndex (1,3,9),true,(194953/500000)⟩⟩, .regular ⟨.polynomial 61,[430, 10, 22],⟨areaIndex (2,5,7),true,(72127/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(72127/200000)⟩, ⟨areaIndex (1,3,9),true,(194953/500000)⟩, ⟨areaIndex (1,2,3),true,(201163/500000)⟩,
   ⟨areaIndex (0,3,9),true,(197107/500000)⟩, ⟨areaIndex (0,3,5),true,(398023/1000000)⟩, ⟨areaIndex (5,7,9),true,(69427/500000)⟩,
   ⟨areaIndex (1,3,8),true,(257363/1000000)⟩, ⟨areaIndex (3,5,8),true,(178681/1000000)⟩, ⟨areaIndex (1,7,9),true,(101953/500000)⟩,
   ⟨areaIndex (0,7,9),true,(84189/500000)⟩, ⟨areaIndex (2,8,9),true,(195139/1000000)⟩, ⟨areaIndex (2,7,8),true,(10187/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 37,[431, 10, 415],⟨areaIndex (2,5,9),true,(381139/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 425, 6],⟨areaIndex (3,5,9),true,(109323/250000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (1,2,5),true,(201163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[415, 10, 33, 469, 23, 4, 447],⟨areaIndex (1,8,9),true,(46227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[416, 11, 34, 470, 26, 430, 20],⟨areaIndex (6,7,8),true,(131771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[414, 443, 455, 18, 2, 359],⟨areaIndex (2,5,7),false,(596309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[412, 33, 453, 12, 477, 10, 470],⟨areaIndex (0,5,8),true,(25269/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[352, 23, 450, 453, 461, 6, 436],⟨areaIndex (2,6,9),true,(125993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[410, 423, 4, 22, 461, 436, 365],⟨areaIndex (3,4,8),true,(95781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[363, 21, 9, 447, 363],⟨areaIndex (3,5,7),false,(90673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[408, 431, 434, 397, 28, 25, 2],⟨areaIndex (2,6,7),true,(31813/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[409, 432, 435, 398, 18, 433, 426],⟨areaIndex (5,7,8),true,(20929/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20929/200000)⟩, ⟨areaIndex (2,6,7),true,(31813/200000)⟩, ⟨areaIndex (3,5,7),false,(90673/200000)⟩,
   ⟨areaIndex (3,4,8),true,(95781/500000)⟩, ⟨areaIndex (2,6,9),true,(125993/1000000)⟩, ⟨areaIndex (0,5,8),true,(25269/200000)⟩,
   ⟨areaIndex (2,5,7),false,(596309/1000000)⟩, ⟨areaIndex (6,7,8),true,(131771/1000000)⟩, ⟨areaIndex (1,8,9),true,(46227/125000)⟩,
   ⟨areaIndex (1,2,5),true,(201163/500000)⟩, ⟨areaIndex (3,5,9),true,(109323/250000)⟩, ⟨areaIndex (2,5,9),true,(381139/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 48,[450, 1, 438],⟨areaIndex (2,3,6),true,(69013/200000)⟩⟩, .regular ⟨.polynomial 60,[444, 24, 1],⟨areaIndex (2,5,7),true,(360637/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[433, 2, 9],⟨areaIndex (5,6,7),true,(41177/125000)⟩⟩, .regular ⟨.polynomial 6,[456, 448, 2, 450, 369],⟨areaIndex (2,4,6),true,(37563/250000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 4, 461, 447, 10],⟨areaIndex (1,5,8),true,(178839/1000000)⟩⟩, .regular ⟨.polynomial 12,[467, 3, 462, 455, 7],⟨areaIndex (1,2,7),true,(10817/50000)⟩⟩,
   .regular ⟨.polynomial 12,[468, 4, 463, 456, 413],⟨areaIndex (3,5,7),true,(205441/1000000)⟩⟩, .regular ⟨.polynomial 58,[5, 485, 7, 486, 450, 407, 431],⟨areaIndex (2,7,8),true,(40749/250000)⟩⟩,
   .regular ⟨.polynomial 16,[451, 23, 435, 487, 19, 486, 432],⟨areaIndex (2,8,9),true,(24393/125000)⟩⟩, .regular ⟨.polynomial 23,[466, 457, 26, 23, 465, 459, 375],⟨areaIndex (1,7,9),true,(25489/125000)⟩⟩,
   .regular ⟨.polynomial 55,[475, 437, 379, 5, 23, 444, 425],⟨areaIndex (3,5,8),true,(89343/500000)⟩⟩, .regular ⟨.polynomial 56,[496, 438, 489, 467, 352, 21, 433],⟨areaIndex (1,3,8),true,(51473/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(51473/200000)⟩, ⟨areaIndex (3,5,8),true,(89343/500000)⟩, ⟨areaIndex (1,7,9),true,(25489/125000)⟩,
   ⟨areaIndex (2,8,9),true,(24393/125000)⟩, ⟨areaIndex (2,7,8),true,(40749/250000)⟩, ⟨areaIndex (3,5,7),true,(205441/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(10817/50000)⟩, ⟨areaIndex (1,5,8),true,(178839/1000000)⟩, ⟨areaIndex (2,4,6),true,(37563/250000)⟩,
   ⟨areaIndex (5,6,7),true,(41177/125000)⟩, ⟨areaIndex (2,5,7),true,(360637/1000000)⟩, ⟨areaIndex (2,3,6),true,(69013/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 30,[490, 17, 1],⟨areaIndex (0,3,5),true,(398031/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 475, 463],⟨areaIndex (1,2,3),true,(20117/50000)⟩⟩,
   .regular ⟨.polynomial 35,[476, 4, 450],⟨areaIndex (1,3,9),true,(48739/125000)⟩⟩, .regular ⟨.polynomial 61,[458, 7, 15],⟨areaIndex (2,5,7),true,(360641/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[459, 7, 443],⟨areaIndex (2,5,9),true,(47643/125000)⟩⟩, .regular ⟨.polynomial 39,[10, 453, 34],⟨areaIndex (3,5,9),true,(87459/200000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (1,2,5),true,(20117/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[440, 469, 481, 13, 0, 385],⟨areaIndex (2,5,7),false,(596307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[438, 23, 479, 8, 503, 7, 496],⟨areaIndex (0,5,8),true,(63173/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[378, 18, 476, 479, 487, 4, 462],⟨areaIndex (2,6,9),true,(62997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[388, 15, 6, 472, 388],⟨areaIndex (3,5,7),false,(453359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 23, 15, 466, 4, 480],⟨areaIndex (1,5,8),true,(89421/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(89421/500000)⟩, ⟨areaIndex (3,5,7),false,(453359/1000000)⟩, ⟨areaIndex (2,6,9),true,(62997/500000)⟩,
   ⟨areaIndex (0,5,8),true,(63173/500000)⟩, ⟨areaIndex (2,5,7),false,(596307/1000000)⟩, ⟨areaIndex (1,2,5),true,(20117/50000)⟩,
   ⟨areaIndex (3,5,9),true,(87459/200000)⟩, ⟨areaIndex (2,5,9),true,(47643/125000)⟩, ⟨areaIndex (2,5,7),true,(360641/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(48739/125000)⟩, ⟨areaIndex (1,2,3),true,(20117/50000)⟩, ⟨areaIndex (0,3,5),true,(398031/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[434, 457, 460, 423, 23, 20, 2],⟨areaIndex (2,6,7),true,(79533/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[435, 458, 461, 424, 14, 459, 452],⟨areaIndex (5,7,8),true,(52323/500000)⟩⟩,
   .regular ⟨.polynomial 43,[463, 0],⟨areaIndex (2,3,5),true,(44031/62500)⟩⟩, .regular ⟨.polynomial 48,[477, 2, 465],⟨areaIndex (2,3,6),true,(172533/500000)⟩⟩,
   .regular ⟨.polynomial 60,[471, 20, 2],⟨areaIndex (2,5,7),true,(180321/500000)⟩⟩, .regular ⟨.polynomial 12,[491, 0, 486, 479, 6],⟨areaIndex (1,2,7),true,(27043/125000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 9, 3, 371, 11, 508, 447],⟨areaIndex (0,2,8),true,(182751/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 372, 487, 509, 16, 10, 448],⟨areaIndex (0,8,9),true,(86647/500000)⟩⟩,
   .regular ⟨.polynomial 23,[489, 480, 49, 18, 488, 482, 398],⟨areaIndex (1,7,9),true,(101957/500000)⟩⟩, .regular ⟨.polynomial 55,[498, 460, 402, 9, 18, 467, 448],⟨areaIndex (3,5,8),true,(2792/15625)⟩⟩,
   .regular ⟨.polynomial 30,[512, 13, 0],⟨areaIndex (0,3,5),true,(199017/500000)⟩⟩, .regular ⟨.polynomial 62,[14, 3, 462],⟨areaIndex (0,5,9),true,(1227/3125)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(1227/3125)⟩, ⟨areaIndex (0,3,5),true,(199017/500000)⟩, ⟨areaIndex (3,5,8),true,(2792/15625)⟩,
   ⟨areaIndex (1,7,9),true,(101957/500000)⟩, ⟨areaIndex (0,8,9),true,(86647/500000)⟩, ⟨areaIndex (0,2,8),true,(182751/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(27043/125000)⟩, ⟨areaIndex (2,5,7),true,(180321/500000)⟩, ⟨areaIndex (2,3,6),true,(172533/500000)⟩,
   ⟨areaIndex (2,3,5),true,(44031/62500)⟩, ⟨areaIndex (5,7,8),true,(52323/500000)⟩, ⟨areaIndex (2,6,7),true,(79533/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 35,[498, 3, 472],⟨areaIndex (1,3,9),true,(194957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[458, 487, 499, 7, 378, 6, 515],⟨areaIndex (0,7,8),true,(110843/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(110843/1000000)⟩, ⟨areaIndex (1,3,9),true,(194957/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(199017/500000)⟩, ⟨areaIndex (0,3,5),false,(622877/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(1227/3125)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(110843/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(194957/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(101957/500000)⟩, ⟨areaIndex (2,3,6),true,(172533/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(52323/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhStage1
