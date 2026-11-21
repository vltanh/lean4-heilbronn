module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmpppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((78601/200000),(7689/10000)), ((153213/1000000),(201211/500000)), ((233287/500000),(2752/3125)), ((366727/500000),(907/1000)), ((221049/500000),(699693/1000000)), ((366727/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((136901/250000),(42123/50000)), ((69/400),(97801/200000)), ((265301/1000000),(532217/1000000)), ((452999/1000000),(749467/1000000)), ((378659/500000),(1)), ((63923/500000),(462889/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(400861713/500000000)⟩, ⟨areaIndex (2,8,9),false,(492952241639/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(207662408029/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(136188917791/250000000000)⟩, ⟨areaIndex (2,4,5),false,(373961849531/500000000000)⟩, ⟨areaIndex (2,3,5),false,(478304309/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(138906433/250000000)⟩, ⟨areaIndex (1,8,9),false,(620308910081/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(80985420829/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(699693/1000000)⟩, ⟨areaIndex (1,3,9),false,(329888739099/500000000000)⟩, ⟨areaIndex (1,3,5),false,(985751191/1000000000)⟩,
   ⟨areaIndex (1,2,3),false,(659776289/1000000000)⟩, ⟨areaIndex (0,3,9),false,(389577/500000)⟩, ⟨areaIndex (0,2,9),false,(313061611843/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(161905384853/200000000000)⟩, ⟨areaIndex (0,2,3),false,(27828637/31250000)⟩, ⟨areaIndex (0,1,9),false,(722015136657/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(6309936719/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(115401402683/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(221049/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(366727/500000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(43975528407/250000000000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(36509685879/100000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(366727/500000)⟩, ⟨areaIndex (1,3,4),true,(327953203/1000000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(155151520439/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1344723967/10000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(1119386009/2500000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(12647504691/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(445166212637/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (400861713/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (492952241639/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (207662408029/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (136188917791/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (373961849531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478304309/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (138906433/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (620308910081/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (80985420829/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (699693/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (329888739099/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (985751191/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (659776289/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (389577/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (313061611843/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (161905384853/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (27828637/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (722015136657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (6309936719/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (115401402683/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (221049/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (366727/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (43975528407/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (36509685879/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (366727/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (327953203/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (155151520439/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1344723967/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1119386009/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (12647504691/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (445166212637/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 2 1 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 2 5 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 2 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 0 3 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 3 0 4 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 1 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 1 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 7 1 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 8 0 1 2 3

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 0 1 3 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 1 2 3 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 9 0 1 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 8 9 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,2,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,4,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-1),[(0,1,9),(1,8,9)]), ((-1023/1000),[(0,1,9)]), ((1023/1000),[(0,1,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((-1),[(0,2,9),(2,8,9)]), ((-1023/1000),[(0,2,9)]), ((1023/1000),[(0,2,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,3,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (0,3,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,8,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,5,9) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (4,5,7) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (4,5,9) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,0,1,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 3 1 2 4 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 3 2 5 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 8 2 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 3 0 5 8 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 3 4 5 7 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 4 3 5 8 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,1,3,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,2,4,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,3,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,4,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (2,4,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,1,3) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (0,2,4) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (2,4,5) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 1 4 0 3 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 7 0 1 3 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (3,5,7,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (4,5,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (1,2,3) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (3,5,7) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 1 8 2 3 4 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 2 4 0 5 8 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 2 4 3 5 7 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 5 9 2 3 4 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (1,2,3,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def terms85 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation86 : Relation := .fan (0,4,7) 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (1,3,9) 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (2,3,5) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (2,5,9) 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨9,0,1,3,7⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 5 8 2 3 4 7

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (1,3,7,9)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (2,3,5,8)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (2,3,8) 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 0 3 1 4 7 8

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 5 7 0 2 3 8

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .affine (0,2,3,8)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (1,4,5,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (2,3,7,8)

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .affine (4,5,7,8)

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .fan (0,2,3) 8

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 0 8 3 4 5 7

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 1 8 2 4 5 7

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 2 4 0 5 7 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .affine (0,1,7,8)

def clause113 : Clause := [(relation113.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hbox hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   clause85_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[67, 52, 41],⟨areaIndex (0,1,9),true,(12499/40000)⟩⟩, .regular ⟨.polynomial 1,[15, 53, 32],⟨areaIndex (0,2,7),false,(110031/250000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 43, 24],⟨areaIndex (1,5,9),true,(180951/500000)⟩⟩, .regular ⟨.polynomial 3,[41, 37, 31],⟨areaIndex (2,3,4),true,(301401/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 63, 68, 67, 19],⟨areaIndex (0,3,5),true,(11897/125000)⟩⟩, .regular ⟨.polynomial 5,[75, 53, 73, 56, 24],⟨areaIndex (1,2,5),true,(114203/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[76, 2, 71, 57, 22],⟨areaIndex (1,2,4),true,(85879/500000)⟩⟩, .regular ⟨.polynomial 7,[73, 41, 72, 45, 13],⟨areaIndex (0,2,7),true,(38221/200000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 42, 46, 43, 14],⟨areaIndex (2,5,7),true,(98381/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 46, 70, 48, 25],⟨areaIndex (3,5,8),true,(6651/62500)⟩⟩,
   .regular ⟨.polynomial 10,[78, 39, 69, 58, 19],⟨areaIndex (0,3,5),true,(13731/125000)⟩⟩, .regular ⟨.polynomial 11,[73, 45, 69, 49, 9],⟨areaIndex (3,4,7),true,(117907/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(117907/1000000)⟩, ⟨areaIndex (0,3,5),true,(13731/125000)⟩, ⟨areaIndex (3,5,8),true,(6651/62500)⟩,
   ⟨areaIndex (2,5,7),true,(98381/500000)⟩, ⟨areaIndex (0,2,7),true,(38221/200000)⟩, ⟨areaIndex (1,2,4),true,(85879/500000)⟩,
   ⟨areaIndex (1,2,5),true,(114203/1000000)⟩, ⟨areaIndex (0,3,5),true,(11897/125000)⟩, ⟨areaIndex (2,3,4),true,(301401/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(180951/500000)⟩, ⟨areaIndex (0,2,7),false,(110031/250000)⟩, ⟨areaIndex (0,1,9),true,(12499/40000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 33, 42, 2, 14],⟨areaIndex (3,8,9),true,(3349/25000)⟩⟩, .regular ⟨.polynomial 13,[62, 5, 1, 83, 60, 78, 29],⟨areaIndex (1,4,7),true,(32363/250000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 74, 54, 77, 57, 75, 33],⟨areaIndex (4,8,9),true,(108447/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 84, 55, 4, 12, 76, 28],⟨areaIndex (1,5,8),true,(67833/500000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 82, 46, 5, 49, 77, 29],⟨areaIndex (2,5,8),true,(155471/1000000)⟩⟩, .regular ⟨.polynomial 16,[38, 83, 47, 6, 50, 78, 19],⟨areaIndex (0,3,9),true,(291667/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 70, 52, 0, 56, 74, 32],⟨areaIndex (3,4,7),true,(6709/50000)⟩⟩, .regular ⟨.polynomial 18,[8, 63, 74, 68, 80, 64, 37],⟨areaIndex (3,5,8),true,(1849/15625)⟩⟩,
   .regular ⟨.polynomial 19,[82, 64, 73, 69, 81, 6, 38],⟨areaIndex (3,7,8),true,(13567/125000)⟩⟩, .regular ⟨.polynomial 20,[79, 57, 73, 17, 77, 59, 37],⟨areaIndex (4,7,9),true,(93019/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[63, 87, 74, 15, 21, 56, 25],⟨areaIndex (0,1,7),true,(159107/1000000)⟩⟩, .regular ⟨.polynomial 22,[72, 6, 50, 17, 67, 62, 27],⟨areaIndex (1,3,8),true,(43393/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(43393/250000)⟩, ⟨areaIndex (0,1,7),true,(159107/1000000)⟩, ⟨areaIndex (4,7,9),true,(93019/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(13567/125000)⟩, ⟨areaIndex (3,5,8),true,(1849/15625)⟩, ⟨areaIndex (3,4,7),true,(6709/50000)⟩,
   ⟨areaIndex (0,3,9),true,(291667/1000000)⟩, ⟨areaIndex (2,5,8),true,(155471/1000000)⟩, ⟨areaIndex (1,5,8),true,(67833/500000)⟩,
   ⟨areaIndex (4,8,9),true,(108447/1000000)⟩, ⟨areaIndex (1,4,7),true,(32363/250000)⟩, ⟨areaIndex (3,8,9),true,(3349/25000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[75, 48, 72, 58, 18, 5, 29],⟨areaIndex (1,4,7),true,(33739/200000)⟩⟩, .regular ⟨.polynomial 24,[95, 52, 76, 82, 91, 69, 44],⟨areaIndex (2,4,8),true,(120243/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[95, 47, 2, 80, 87, 23, 26],⟨areaIndex (0,1,8),true,(56877/500000)⟩⟩, .regular ⟨.polynomial 26,[78, 50, 75, 59, 21, 6, 32],⟨areaIndex (1,7,8),true,(55693/500000)⟩⟩,
   .regular ⟨.polynomial 27,[76, 80, 17, 69, 96, 53, 47],⟨areaIndex (5,7,9),true,(52807/500000)⟩⟩, .regular ⟨.polynomial 28,[95, 50, 18, 59, 93, 16, 34],⟨areaIndex (0,8,9),true,(11253/100000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 87, 74],⟨areaIndex (0,1,4),true,(149877/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 83, 72],⟨areaIndex (0,1,9),true,(345107/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 84, 63],⟨areaIndex (0,2,9),true,(75421/200000)⟩⟩, .regular ⟨.polynomial 32,[94, 86, 12],⟨areaIndex (0,3,7),true,(36817/125000)⟩⟩,
   .regular ⟨.polynomial 33,[91, 4, 19],⟨areaIndex (0,4,9),true,(313977/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 76, 13],⟨areaIndex (1,4,9),true,(177357/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(177357/500000)⟩, ⟨areaIndex (0,4,9),true,(313977/1000000)⟩, ⟨areaIndex (0,3,7),true,(36817/125000)⟩,
   ⟨areaIndex (0,2,9),true,(75421/200000)⟩, ⟨areaIndex (0,1,9),true,(345107/1000000)⟩, ⟨areaIndex (0,1,4),true,(149877/500000)⟩,
   ⟨areaIndex (0,8,9),true,(11253/100000)⟩, ⟨areaIndex (5,7,9),true,(52807/500000)⟩, ⟨areaIndex (1,7,8),true,(55693/500000)⟩,
   ⟨areaIndex (0,1,8),true,(56877/500000)⟩, ⟨areaIndex (2,4,8),true,(120243/1000000)⟩, ⟨areaIndex (1,4,7),true,(33739/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[8, 77, 56],⟨areaIndex (1,8,9),true,(148693/500000)⟩⟩, .regular ⟨.polynomial 36,[75, 71, 18],⟨areaIndex (2,3,4),true,(16009/50000)⟩⟩,
   .regular ⟨.polynomial 37,[72, 69, 16],⟨areaIndex (2,4,9),true,(279019/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 70, 10],⟨areaIndex (2,5,9),true,(24711/62500)⟩⟩,
   .regular ⟨.polynomial 39,[20, 27, 61],⟨areaIndex (3,5,9),true,(21581/62500)⟩⟩, .regular ⟨.polynomial 40,[1],⟨areaIndex (4,5,9),false,(37789/62500)⟩⟩,
   .support 41 ⟨areaIndex (0,1,9), areaIndex (1,8,9), areaIndex (0,1,8), (1023/1000)⟩ [10, 49] ⟨areaIndex (0,1,8),true,(135847/1000000)⟩, .support 42 ⟨areaIndex (0,2,9), areaIndex (2,8,9), areaIndex (0,2,8), (1023/1000)⟩ [10, 44] ⟨areaIndex (0,2,8),true,(195389/1000000)⟩,
   .regular ⟨.polynomial 43,[95],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 44,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 45,[8],⟨areaIndex (2,4,5),false,(33991/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[65, 91, 104, 4, 113, 98, 9],⟨areaIndex (2,3,8),true,(349031/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(349031/1000000)⟩, ⟨areaIndex (2,4,5),false,(33991/50000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(195389/1000000)⟩, ⟨areaIndex (0,1,8),true,(135847/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(37789/62500)⟩, ⟨areaIndex (3,5,9),true,(21581/62500)⟩, ⟨areaIndex (2,5,9),true,(24711/62500)⟩,
   ⟨areaIndex (2,4,9),true,(279019/1000000)⟩, ⟨areaIndex (2,3,4),true,(16009/50000)⟩, ⟨areaIndex (1,8,9),true,(148693/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[66, 92, 105, 5, 40, 98, 82],⟨areaIndex (2,7,8),true,(107459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[67, 93, 106, 6, 15, 96, 30],⟨areaIndex (3,7,8),true,(131569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,3, true⟩,[66, 2, 111, 6, 66],⟨areaIndex (2,3,8),false,(37633/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[67, 3, 112, 7, 40, 90],⟨areaIndex (3,5,8),true,(119651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[68, 4, 113, 8, 111, 87, 81],⟨areaIndex (4,5,8),true,(129457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[67, 84, 105, 45, 108, 36, 74],⟨areaIndex (5,7,8),true,(102279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[66, 92, 101, 104, 98, 28, 81],⟨areaIndex (4,7,8),true,(2421/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[64, 2, 39, 99, 64],⟨areaIndex (1,5,8),false,(119309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[65, 3, 40, 100, 102, 82, 15],⟨areaIndex (3,8,9),true,(160947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[63, 38, 91, 95, 127, 126, 26],⟨areaIndex (0,1,7),true,(186551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[64, 39, 92, 96, 74, 121],⟨areaIndex (0,3,7),false,(284951/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[65, 40, 93, 97, 14, 107, 104],⟨areaIndex (1,5,7),true,(92369/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(92369/250000)⟩, ⟨areaIndex (0,3,7),false,(284951/500000)⟩, ⟨areaIndex (0,1,7),true,(186551/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(160947/1000000)⟩, ⟨areaIndex (1,5,8),false,(119309/250000)⟩, ⟨areaIndex (4,7,8),true,(2421/25000)⟩,
   ⟨areaIndex (5,7,8),true,(102279/1000000)⟩, ⟨areaIndex (4,5,8),true,(129457/1000000)⟩, ⟨areaIndex (3,5,8),true,(119651/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(37633/62500)⟩, ⟨areaIndex (3,7,8),true,(131569/1000000)⟩, ⟨areaIndex (2,7,8),true,(107459/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[66, 41, 94, 98, 14, 89],⟨areaIndex (3,5,7),false,(587809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[15, 9, 44, 13, 112, 16],⟨areaIndex (1,2,8),true,(38797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[11, 12, 13, 100, 126, 51, 117],⟨areaIndex (0,5,7),true,(48003/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[66, 41, 94, 97, 1, 107, 26],⟨areaIndex (1,7,8),true,(138511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[65, 84, 95, 15, 26, 91, 90],⟨areaIndex (3,4,7),true,(135859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 11, 15, 13, 131, 129, 57],⟨areaIndex (0,2,8),true,(217543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 12, 16, 14, 117, 21, 116],⟨areaIndex (1,2,8),true,(41749/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 13, 17, 15, 115, 7],⟨areaIndex (1,5,8),true,(202829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[26, 89, 53, 15, 37, 136, 36],⟨areaIndex (0,1,8),true,(8939/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 90, 54, 16, 127, 6, 121],⟨areaIndex (0,7,8),true,(30537/250000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 21],⟨areaIndex (0,2,3),true,(736457/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 123, 112],⟨areaIndex (0,1,9),true,(372551/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(372551/1000000)⟩, ⟨areaIndex (0,2,3),true,(736457/1000000)⟩, ⟨areaIndex (0,7,8),true,(30537/250000)⟩,
   ⟨areaIndex (0,1,8),true,(8939/50000)⟩, ⟨areaIndex (1,5,8),true,(202829/1000000)⟩, ⟨areaIndex (1,2,8),true,(41749/250000)⟩,
   ⟨areaIndex (0,2,8),true,(217543/1000000)⟩, ⟨areaIndex (3,4,7),true,(135859/1000000)⟩, ⟨areaIndex (1,7,8),true,(138511/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(48003/500000)⟩, ⟨areaIndex (1,2,8),true,(38797/250000)⟩, ⟨areaIndex (3,5,7),false,(587809/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[133, 2, 22],⟨areaIndex (0,3,7),true,(346717/1000000)⟩⟩, .regular ⟨.polynomial 48,[134, 43, 16],⟨areaIndex (0,3,9),true,(366477/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[118, 6, 21],⟨areaIndex (1,4,5),true,(212643/500000)⟩⟩, .regular ⟨.polynomial 2,[15, 116, 46],⟨areaIndex (1,5,9),true,(56809/100000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 117, 96],⟨areaIndex (1,8,9),true,(324511/1000000)⟩⟩, .regular ⟨.polynomial 3,[115, 111, 12],⟨areaIndex (2,3,4),true,(321859/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[26, 21, 99],⟨areaIndex (3,5,9),true,(186799/500000)⟩⟩, .regular ⟨.polynomial 52,[26, 24, 25],⟨areaIndex (4,5,7),true,(5134/15625)⟩⟩,
   .regular ⟨.polynomial 53,[27, 65, 101],⟨areaIndex (4,5,9),true,(41363/125000)⟩⟩, .regular ⟨.polynomial 7,[10, 115, 146, 119, 87],⟨areaIndex (0,2,7),true,(198211/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[133, 117, 37, 4, 36],⟨areaIndex (1,2,4),true,(117499/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 3, 8, 117, 36],⟨areaIndex (1,4,7),true,(2147/12500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(2147/12500)⟩, ⟨areaIndex (1,2,4),true,(117499/500000)⟩, ⟨areaIndex (0,2,7),true,(198211/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(41363/125000)⟩, ⟨areaIndex (4,5,7),true,(5134/15625)⟩, ⟨areaIndex (3,5,9),true,(186799/500000)⟩,
   ⟨areaIndex (2,3,4),true,(321859/1000000)⟩, ⟨areaIndex (1,8,9),true,(324511/1000000)⟩, ⟨areaIndex (1,5,9),true,(56809/100000)⟩,
   ⟨areaIndex (1,4,5),true,(212643/500000)⟩, ⟨areaIndex (0,3,9),true,(366477/1000000)⟩, ⟨areaIndex (0,3,7),true,(346717/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[152, 123, 73, 39, 95],⟨areaIndex (0,2,5),true,(100287/1000000)⟩⟩, .regular ⟨.polynomial 57,[153, 106, 140, 9, 29],⟨areaIndex (0,5,9),true,(32207/250000)⟩⟩,
   .regular ⟨.polynomial 58,[1, 115, 145, 125, 39],⟨areaIndex (0,3,5),true,(14257/125000)⟩⟩, .regular ⟨.polynomial 59,[4, 148, 131, 16, 20, 150, 106],⟨areaIndex (2,4,8),true,(8551/62500)⟩⟩,
   .regular ⟨.polynomial 14,[132, 14, 11, 151, 52, 149, 107],⟨areaIndex (4,8,9),true,(134277/1000000)⟩⟩, .regular ⟨.polynomial 60,[80, 150, 35, 18, 40, 2, 30],⟨areaIndex (2,5,8),true,(37157/200000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 145, 119, 24, 125, 151, 44],⟨areaIndex (0,4,8),true,(50319/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 143, 125, 17, 129, 56, 105],⟨areaIndex (3,4,7),true,(37219/250000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 136, 147, 141, 153, 17, 110],⟨areaIndex (3,5,8),true,(127827/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 137, 23, 142, 154, 9, 111],⟨areaIndex (3,7,8),true,(139901/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[149, 130, 115, 23, 8, 46, 48],⟨areaIndex (0,8,9),true,(4207/31250)⟩⟩, .regular ⟨.polynomial 63,[15, 131, 66, 17, 14, 133, 49],⟨areaIndex (4,7,9),true,(52549/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(52549/500000)⟩, ⟨areaIndex (0,8,9),true,(4207/31250)⟩, ⟨areaIndex (3,7,8),true,(139901/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(127827/1000000)⟩, ⟨areaIndex (3,4,7),true,(37219/250000)⟩, ⟨areaIndex (0,4,8),true,(50319/500000)⟩,
   ⟨areaIndex (2,5,8),true,(37157/200000)⟩, ⟨areaIndex (4,8,9),true,(134277/1000000)⟩, ⟨areaIndex (2,4,8),true,(8551/62500)⟩,
   ⟨areaIndex (0,3,5),true,(14257/125000)⟩, ⟨areaIndex (0,5,9),true,(32207/250000)⟩, ⟨areaIndex (0,2,5),true,(100287/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[3, 57, 117, 18, 17, 8, 49],⟨areaIndex (3,8,9),true,(85841/500000)⟩⟩, .regular ⟨.polynomial 22,[146, 7, 124, 52, 141, 136, 50],⟨areaIndex (1,3,8),true,(228129/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[149, 18, 146, 132, 53, 6, 52],⟨areaIndex (1,4,7),true,(222073/1000000)⟩⟩, .regular ⟨.polynomial 26,[150, 45, 147, 50, 54, 5, 53],⟨areaIndex (1,7,8),true,(80697/500000)⟩⟩,
   .regular ⟨.polynomial 27,[148, 152, 13, 141, 168, 125, 119],⟨areaIndex (5,7,9),true,(13261/125000)⟩⟩, .regular ⟨.polynomial 65,[32, 162, 3],⟨areaIndex (0,1,3),true,(499909/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 11, 146],⟨areaIndex (0,1,4),true,(186209/500000)⟩⟩, .regular ⟨.polynomial 66,[37, 12, 15],⟨areaIndex (0,2,4),true,(454997/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[165, 34, 10],⟨areaIndex (0,3,7),true,(355049/1000000)⟩⟩, .regular ⟨.polynomial 67,[166, 10, 8],⟨areaIndex (0,3,9),true,(199653/500000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 36, 51],⟨areaIndex (0,4,7),true,(159813/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 12, 18],⟨areaIndex (0,4,9),true,(369539/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(369539/1000000)⟩, ⟨areaIndex (0,4,7),true,(159813/500000)⟩, ⟨areaIndex (0,3,9),true,(199653/500000)⟩,
   ⟨areaIndex (0,3,7),true,(355049/1000000)⟩, ⟨areaIndex (0,2,4),true,(454997/1000000)⟩, ⟨areaIndex (0,1,4),true,(186209/500000)⟩,
   ⟨areaIndex (0,1,3),true,(499909/1000000)⟩, ⟨areaIndex (5,7,9),true,(13261/125000)⟩, ⟨areaIndex (1,7,8),true,(80697/500000)⟩,
   ⟨areaIndex (1,4,7),true,(222073/1000000)⟩, ⟨areaIndex (1,3,8),true,(228129/1000000)⟩, ⟨areaIndex (3,8,9),true,(85841/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[9, 149, 12],⟨areaIndex (1,4,9),true,(420171/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 150, 129],⟨areaIndex (1,8,9),true,(173697/500000)⟩⟩,
   .regular ⟨.polynomial 36,[148, 144, 18],⟨areaIndex (2,3,4),true,(83719/250000)⟩⟩, .regular ⟨.polynomial 69,[23, 21, 58],⟨areaIndex (2,4,5),true,(226029/500000)⟩⟩,
   .regular ⟨.polynomial 38,[103, 143, 11],⟨areaIndex (2,5,9),true,(7917/20000)⟩⟩, .regular ⟨.polynomial 40,[0],⟨areaIndex (4,5,9),false,(12083/20000)⟩⟩,
   .regular ⟨.polynomial 45,[3],⟨areaIndex (2,4,5),false,(166281/250000)⟩⟩, .regular ⟨.polynomial 45,[3],⟨areaIndex (2,3,4),false,(273971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[134, 160, 25, 47, 184, 125],⟨areaIndex (1,5,8),false,(235633/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[135, 161, 26, 48, 46, 168, 6],⟨areaIndex (2,3,8),true,(181127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[136, 162, 27, 49, 36, 168, 152],⟨areaIndex (2,7,8),true,(54253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[137, 163, 28, 50, 14, 166, 27],⟨areaIndex (3,7,8),true,(147453/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(147453/1000000)⟩, ⟨areaIndex (2,7,8),true,(54253/500000)⟩, ⟨areaIndex (2,3,8),true,(181127/500000)⟩,
   ⟨areaIndex (1,5,8),false,(235633/500000)⟩, ⟨areaIndex (2,3,4),false,(273971/500000)⟩, ⟨areaIndex (2,4,5),false,(166281/250000)⟩,
   ⟨areaIndex (4,5,9),false,(12083/20000)⟩, ⟨areaIndex (2,5,9),true,(7917/20000)⟩, ⟨areaIndex (2,4,5),true,(226029/500000)⟩,
   ⟨areaIndex (2,3,4),true,(83719/250000)⟩, ⟨areaIndex (1,8,9),true,(173697/500000)⟩, ⟨areaIndex (1,4,9),true,(420171/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[137, 161, 172, 62, 175, 52, 141],⟨areaIndex (5,7,8),true,(53573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[137, 3, 182, 55, 15, 157],⟨areaIndex (3,8,9),true,(86073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[63, 2, 52, 183, 181, 151, 42],⟨areaIndex (4,5,8),true,(65721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[135, 161, 170, 173, 167, 35, 150],⟨areaIndex (4,7,8),true,(12397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[132, 28, 165, 25, 192, 183, 38],⟨areaIndex (0,5,7),true,(12853/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 33, 159, 163, 195, 23, 22],⟨areaIndex (0,1,7),true,(209487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 34, 160, 164, 55, 22],⟨areaIndex (0,2,7),true,(10111/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[11, 35, 161, 165, 143, 190],⟨areaIndex (0,3,7),false,(282703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 36, 162, 166, 83, 176, 53],⟨areaIndex (1,5,7),true,(380961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 37, 163, 167, 83, 158],⟨areaIndex (3,5,7),false,(583333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[0, 9, 10, 37, 59, 45, 3],⟨areaIndex (0,2,8),true,(119737/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 10, 11, 38, 182, 86, 181],⟨areaIndex (1,2,8),true,(8709/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(8709/50000)⟩, ⟨areaIndex (0,2,8),true,(119737/500000)⟩, ⟨areaIndex (3,5,7),false,(583333/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(380961/1000000)⟩, ⟨areaIndex (0,3,7),false,(282703/500000)⟩, ⟨areaIndex (0,2,7),true,(10111/50000)⟩,
   ⟨areaIndex (0,1,7),true,(209487/1000000)⟩, ⟨areaIndex (0,5,7),true,(12853/125000)⟩, ⟨areaIndex (4,7,8),true,(12397/125000)⟩,
   ⟨areaIndex (4,5,8),true,(65721/500000)⟩, ⟨areaIndex (3,8,9),true,(86073/500000)⟩, ⟨areaIndex (5,7,8),true,(53573/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 11, 12, 39, 180, 3],⟨areaIndex (1,5,8),true,(1091/5000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[19, 154, 44, 10, 30, 201, 61],⟨areaIndex (0,1,8),true,(6151/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 155, 45, 11, 27, 9, 186],⟨areaIndex (0,7,8),true,(130069/1000000)⟩⟩, .regular ⟨.polynomial 46,[0, 16],⟨areaIndex (0,2,3),true,(29817/40000)⟩⟩,
   .regular ⟨.polynomial 70,[2, 197, 38],⟨areaIndex (0,1,3),true,(517961/1000000)⟩⟩, .regular ⟨.polynomial 0,[11, 189, 178],⟨areaIndex (0,1,9),true,(395487/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[7, 47, 50],⟨areaIndex (0,2,4),true,(7452/15625)⟩⟩, .regular ⟨.polynomial 47,[200, 4, 19],⟨areaIndex (0,3,7),true,(185261/500000)⟩⟩,
   .regular ⟨.polynomial 48,[201, 45, 18],⟨areaIndex (0,3,9),true,(39977/100000)⟩⟩, .regular ⟨.polynomial 49,[185, 8, 18],⟨areaIndex (1,4,5),true,(221321/500000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 183, 41],⟨areaIndex (1,5,9),true,(580049/1000000)⟩⟩, .regular ⟨.polynomial 72,[55, 53, 20],⟨areaIndex (2,4,5),true,(454043/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(454043/1000000)⟩, ⟨areaIndex (1,5,9),true,(580049/1000000)⟩, ⟨areaIndex (1,4,5),true,(221321/500000)⟩,
   ⟨areaIndex (0,3,9),true,(39977/100000)⟩, ⟨areaIndex (0,3,7),true,(185261/500000)⟩, ⟨areaIndex (0,2,4),true,(7452/15625)⟩,
   ⟨areaIndex (0,1,9),true,(395487/1000000)⟩, ⟨areaIndex (0,1,3),true,(517961/1000000)⟩, ⟨areaIndex (0,2,3),true,(29817/40000)⟩,
   ⟨areaIndex (0,7,8),true,(130069/1000000)⟩, ⟨areaIndex (0,1,8),true,(6151/31250)⟩, ⟨areaIndex (1,5,8),true,(1091/5000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[21, 20, 23],⟨areaIndex (4,5,7),true,(84441/250000)⟩⟩, .regular ⟨.polynomial 53,[22, 56, 166],⟨areaIndex (4,5,9),true,(358719/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 180, 7, 184, 30],⟨areaIndex (0,2,7),true,(41493/200000)⟩⟩, .regular ⟨.polynomial 54,[198, 3, 102, 36, 101],⟨areaIndex (1,2,4),true,(242677/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[187, 182, 186, 4, 32],⟨areaIndex (2,5,7),true,(201549/1000000)⟩⟩, .regular ⟨.polynomial 56,[217, 188, 62, 104, 160],⟨areaIndex (0,2,5),true,(50739/500000)⟩⟩,
   .regular ⟨.polynomial 57,[218, 171, 205, 7, 33],⟨areaIndex (0,5,9),true,(6641/50000)⟩⟩, .regular ⟨.polynomial 58,[1, 180, 210, 190, 36],⟨areaIndex (0,3,5),true,(116743/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 213, 196, 16, 20, 215, 171],⟨areaIndex (2,4,8),true,(27973/200000)⟩⟩, .regular ⟨.polynomial 14,[197, 12, 43, 216, 44, 214, 172],⟨areaIndex (4,8,9),true,(37287/250000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 215, 33, 18, 35, 2, 26],⟨areaIndex (2,5,8),true,(39363/200000)⟩⟩, .regular ⟨.polynomial 61,[44, 210, 184, 24, 11, 216, 109],⟨areaIndex (0,4,8),true,(105447/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(105447/1000000)⟩, ⟨areaIndex (2,5,8),true,(39363/200000)⟩, ⟨areaIndex (4,8,9),true,(37287/250000)⟩,
   ⟨areaIndex (2,4,8),true,(27973/200000)⟩, ⟨areaIndex (0,3,5),true,(116743/1000000)⟩, ⟨areaIndex (0,5,9),true,(6641/50000)⟩,
   ⟨areaIndex (0,2,5),true,(50739/500000)⟩, ⟨areaIndex (2,5,7),true,(201549/1000000)⟩, ⟨areaIndex (1,2,4),true,(242677/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(41493/200000)⟩, ⟨areaIndex (4,5,9),true,(358719/1000000)⟩, ⟨areaIndex (4,5,7),true,(84441/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[45, 208, 190, 15, 194, 48, 170],⟨areaIndex (3,4,7),true,(164007/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 201, 212, 206, 218, 15, 175],⟨areaIndex (3,5,8),true,(130781/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 202, 23, 207, 219, 59, 176],⟨areaIndex (3,7,8),true,(77471/500000)⟩⟩, .regular ⟨.polynomial 73,[220, 50, 64, 208, 18, 203, 177],⟨areaIndex (3,8,9),true,(190817/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[215, 196, 181, 24, 9, 42, 114],⟨areaIndex (0,8,9),true,(17377/125000)⟩⟩, .regular ⟨.polynomial 63,[16, 197, 60, 50, 15, 199, 115],⟨areaIndex (4,7,9),true,(110583/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[211, 7, 189, 117, 206, 201, 47],⟨areaIndex (1,3,8),true,(14913/62500)⟩⟩, .regular ⟨.polynomial 23,[214, 18, 211, 197, 118, 6, 117],⟨areaIndex (1,4,7),true,(229553/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[27, 43, 1, 39, 225, 35, 34],⟨areaIndex (0,1,8),true,(98967/500000)⟩⟩, .regular ⟨.polynomial 26,[216, 44, 213, 46, 120, 6, 119],⟨areaIndex (1,7,8),true,(42091/250000)⟩⟩,
   .regular ⟨.polynomial 27,[214, 218, 14, 207, 234, 191, 185],⟨areaIndex (5,7,9),true,(106391/1000000)⟩⟩, .regular ⟨.polynomial 65,[2, 228, 4],⟨areaIndex (0,1,3),true,(264771/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(264771/500000)⟩, ⟨areaIndex (5,7,9),true,(106391/1000000)⟩, ⟨areaIndex (1,7,8),true,(42091/250000)⟩,
   ⟨areaIndex (0,1,8),true,(98967/500000)⟩, ⟨areaIndex (1,4,7),true,(229553/1000000)⟩, ⟨areaIndex (1,3,8),true,(14913/62500)⟩,
   ⟨areaIndex (4,7,9),true,(110583/1000000)⟩, ⟨areaIndex (0,8,9),true,(17377/125000)⟩, ⟨areaIndex (3,8,9),true,(190817/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(77471/500000)⟩, ⟨areaIndex (3,5,8),true,(130781/1000000)⟩, ⟨areaIndex (3,4,7),true,(164007/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[3, 12, 212],⟨areaIndex (0,1,4),true,(396381/1000000)⟩⟩, .regular ⟨.polynomial 66,[38, 13, 16],⟨areaIndex (0,2,4),true,(242393/500000)⟩⟩,
   .regular ⟨.polynomial 32,[231, 35, 11],⟨areaIndex (0,3,7),true,(378011/1000000)⟩⟩, .regular ⟨.polynomial 67,[232, 10, 11],⟨areaIndex (0,3,9),true,(422833/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 37, 48],⟨areaIndex (0,4,7),true,(83673/250000)⟩⟩, .regular ⟨.polynomial 33,[17, 12, 19],⟨areaIndex (0,4,9),true,(393611/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 215, 12],⟨areaIndex (1,4,9),true,(27071/62500)⟩⟩, .regular ⟨.polynomial 35,[9, 216, 195],⟨areaIndex (1,8,9),true,(88591/250000)⟩⟩,
   .regular ⟨.polynomial 36,[214, 210, 19],⟨areaIndex (2,3,4),true,(350007/1000000)⟩⟩, .regular ⟨.polynomial 69,[24, 22, 54],⟨areaIndex (2,4,5),true,(234061/500000)⟩⟩,
   .regular ⟨.polynomial 37,[212, 209, 16],⟨areaIndex (2,4,9),true,(296583/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 210, 12],⟨areaIndex (2,5,9),true,(20047/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(20047/50000)⟩, ⟨areaIndex (2,4,9),true,(296583/1000000)⟩, ⟨areaIndex (2,4,5),true,(234061/500000)⟩,
   ⟨areaIndex (2,3,4),true,(350007/1000000)⟩, ⟨areaIndex (1,8,9),true,(88591/250000)⟩, ⟨areaIndex (1,4,9),true,(27071/62500)⟩,
   ⟨areaIndex (0,4,9),true,(393611/1000000)⟩, ⟨areaIndex (0,4,7),true,(83673/250000)⟩, ⟨areaIndex (0,3,9),true,(422833/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(378011/1000000)⟩, ⟨areaIndex (0,2,4),true,(242393/500000)⟩, ⟨areaIndex (0,1,4),true,(396381/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 75,[22, 21, 59],⟨areaIndex (3,5,7),true,(392869/1000000)⟩⟩, .regular ⟨.polynomial 39,[23, 21, 202],⟨areaIndex (3,5,9),true,(207299/500000)⟩⟩,
   .regular ⟨.polynomial 76,[59, 28, 203],⟨areaIndex (4,5,9),true,(37359/100000)⟩⟩, .regular ⟨.polynomial 40,[0],⟨areaIndex (2,5,9),false,(62641/100000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (4,5,9),false,(29953/50000)⟩⟩, .regular ⟨.polynomial 45,[8],⟨areaIndex (2,4,5),false,(649993/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8],⟨areaIndex (2,3,4),false,(265939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[205, 231, 31, 22, 255, 196],⟨areaIndex (1,5,8),false,(232967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[206, 232, 32, 23, 41, 238, 222],⟨areaIndex (2,7,8),true,(10987/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[207, 233, 33, 24, 18, 236, 32],⟨areaIndex (3,7,8),true,(983/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[207, 231, 242, 64, 245, 57, 211],⟨areaIndex (5,7,8),true,(54563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[63, 1, 56, 252, 250, 220, 46],⟨areaIndex (4,5,8),true,(133259/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(133259/1000000)⟩, ⟨areaIndex (5,7,8),true,(54563/500000)⟩, ⟨areaIndex (3,7,8),true,(983/6250)⟩,
   ⟨areaIndex (2,7,8),true,(10987/100000)⟩, ⟨areaIndex (1,5,8),false,(232967/500000)⟩, ⟨areaIndex (2,3,4),false,(265939/500000)⟩,
   ⟨areaIndex (2,4,5),false,(649993/1000000)⟩, ⟨areaIndex (4,5,9),false,(29953/50000)⟩, ⟨areaIndex (2,5,9),false,(62641/100000)⟩,
   ⟨areaIndex (4,5,9),true,(37359/100000)⟩, ⟨areaIndex (3,5,9),true,(207299/500000)⟩, ⟨areaIndex (3,5,7),true,(392869/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[202, 217, 233, 239, 236, 219, 38],⟨areaIndex (4,7,8),true,(50457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[201, 31, 234, 29, 261, 252, 42],⟨areaIndex (0,5,7),true,(52143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 37, 228, 232, 264, 26, 25],⟨areaIndex (0,1,7),true,(222377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 38, 229, 233, 59, 25],⟨areaIndex (0,2,7),true,(43021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 39, 230, 234, 212, 259],⟨areaIndex (0,3,7),false,(555587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 40, 231, 235, 152, 245, 55],⟨areaIndex (1,5,7),true,(15483/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 41, 232, 236, 237, 20],⟨areaIndex (2,5,7),true,(105049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 42, 233, 237, 153, 228],⟨areaIndex (3,5,7),false,(573557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[154, 19, 1, 238, 251, 155],⟨areaIndex (1,2,7),true,(18647/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 10, 11, 43, 65, 51, 5],⟨areaIndex (0,2,8),true,(49981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 11, 12, 44, 253, 157, 1],⟨areaIndex (1,2,8),true,(179519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 12, 13, 45, 251, 5],⟨areaIndex (1,5,8),true,(7119/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(7119/31250)⟩, ⟨areaIndex (1,2,8),true,(179519/1000000)⟩, ⟨areaIndex (0,2,8),true,(49981/200000)⟩,
   ⟨areaIndex (1,2,7),true,(18647/200000)⟩, ⟨areaIndex (3,5,7),false,(573557/1000000)⟩, ⟨areaIndex (2,5,7),true,(105049/500000)⟩,
   ⟨areaIndex (1,5,7),true,(15483/40000)⟩, ⟨areaIndex (0,3,7),false,(555587/1000000)⟩, ⟨areaIndex (0,2,7),true,(43021/200000)⟩,
   ⟨areaIndex (0,1,7),true,(222377/1000000)⟩, ⟨areaIndex (0,5,7),true,(52143/500000)⟩, ⟨areaIndex (4,7,8),true,(50457/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[19, 225, 50, 12, 35, 272, 66],⟨areaIndex (0,1,8),true,(41477/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 226, 51, 13, 32, 11, 257],⟨areaIndex (0,7,8),true,(13333/100000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 17],⟨areaIndex (0,2,3),true,(15001/20000)⟩⟩, .regular ⟨.polynomial 70,[2, 268, 44],⟨areaIndex (0,1,3),true,(538993/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[6, 52, 55],⟨areaIndex (0,2,4),true,(495217/1000000)⟩⟩, .regular ⟨.polynomial 77,[8, 256, 247],⟨areaIndex (1,2,3),true,(55847/200000)⟩⟩,
   .regular ⟨.polynomial 49,[254, 6, 18],⟨areaIndex (1,4,5),true,(454067/1000000)⟩⟩, .regular ⟨.polynomial 2,[13, 252, 44],⟨areaIndex (1,5,9),true,(293233/500000)⟩⟩,
   .regular ⟨.polynomial 72,[59, 57, 20],⟨areaIndex (2,4,5),true,(469939/1000000)⟩⟩, .regular ⟨.polynomial 78,[55, 23, 22],⟨areaIndex (3,5,7),true,(397187/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[22, 21, 23],⟨areaIndex (4,5,7),true,(343299/1000000)⟩⟩, .regular ⟨.polynomial 53,[23, 61, 236],⟨areaIndex (4,5,9),true,(375407/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(375407/1000000)⟩, ⟨areaIndex (4,5,7),true,(343299/1000000)⟩, ⟨areaIndex (3,5,7),true,(397187/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(469939/1000000)⟩, ⟨areaIndex (1,5,9),true,(293233/500000)⟩, ⟨areaIndex (1,4,5),true,(454067/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(55847/200000)⟩, ⟨areaIndex (0,2,4),true,(495217/1000000)⟩, ⟨areaIndex (0,1,3),true,(538993/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(15001/20000)⟩, ⟨areaIndex (0,7,8),true,(13333/100000)⟩, ⟨areaIndex (0,1,8),true,(41477/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 7,[9, 250, 7, 254, 29],⟨areaIndex (0,2,7),true,(217737/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 4, 172, 40, 171],⟨areaIndex (1,2,4),true,(252343/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[257, 252, 256, 5, 31],⟨areaIndex (2,5,7),true,(42083/200000)⟩⟩, .regular ⟨.polynomial 56,[287, 258, 67, 174, 230],⟨areaIndex (0,2,5),true,(102239/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[288, 241, 275, 8, 32],⟨areaIndex (0,5,9),true,(6781/50000)⟩⟩, .regular ⟨.polynomial 58,[1, 250, 280, 260, 35],⟨areaIndex (0,3,5),true,(119569/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[269, 3, 24, 260, 22],⟨areaIndex (1,2,7),true,(1211/12500)⟩⟩, .regular ⟨.polynomial 59,[5, 284, 267, 16, 20, 286, 242],⟨areaIndex (2,4,8),true,(35587/250000)⟩⟩,
   .regular ⟨.polynomial 14,[268, 52, 48, 287, 49, 285, 243],⟨areaIndex (4,8,9),true,(154349/1000000)⟩⟩, .regular ⟨.polynomial 60,[6, 286, 34, 18, 36, 3, 28],⟨areaIndex (2,5,8),true,(51547/250000)⟩⟩,
   .regular ⟨.polynomial 61,[49, 281, 255, 24, 13, 287, 180],⟨areaIndex (0,4,8),true,(54849/500000)⟩⟩, .regular ⟨.polynomial 17,[50, 279, 261, 55, 265, 53, 241],⟨areaIndex (3,4,7),true,(21657/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(21657/125000)⟩, ⟨areaIndex (0,4,8),true,(54849/500000)⟩, ⟨areaIndex (2,5,8),true,(51547/250000)⟩,
   ⟨areaIndex (4,8,9),true,(154349/1000000)⟩, ⟨areaIndex (2,4,8),true,(35587/250000)⟩, ⟨areaIndex (1,2,7),true,(1211/12500)⟩,
   ⟨areaIndex (0,3,5),true,(119569/1000000)⟩, ⟨areaIndex (0,5,9),true,(6781/50000)⟩, ⟨areaIndex (0,2,5),true,(102239/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(42083/200000)⟩, ⟨areaIndex (1,2,4),true,(252343/1000000)⟩, ⟨areaIndex (0,2,7),true,(217737/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 18,[6, 272, 283, 277, 289, 17, 246],⟨areaIndex (3,5,8),true,(66441/500000)⟩⟩, .regular ⟨.polynomial 80,[52, 25, 258, 26, 268, 273, 43],⟨areaIndex (1,3,8),true,(15831/62500)⟩⟩,
   .regular ⟨.polynomial 63,[15, 266, 63, 53, 14, 268, 184],⟨areaIndex (4,7,9),true,(28687/250000)⟩⟩, .regular ⟨.polynomial 81,[286, 52, 252, 22, 10, 7, 45],⟨areaIndex (0,8,9),true,(14299/100000)⟩⟩,
   .regular ⟨.polynomial 82,[18, 8, 41, 55, 3, 266, 46],⟨areaIndex (3,7,8),true,(82379/500000)⟩⟩, .regular ⟨.polynomial 64,[4, 54, 254, 56, 51, 9, 47],⟨areaIndex (3,8,9),true,(201507/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 19, 282, 268, 189, 6, 188],⟨areaIndex (1,4,7),true,(23419/100000)⟩⟩, .regular ⟨.polynomial 74,[27, 44, 5, 41, 296, 37, 35],⟨areaIndex (0,1,8),true,(211367/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[59, 69, 270, 54, 274, 20, 52],⟨areaIndex (3,4,7),true,(88367/500000)⟩⟩, .regular ⟨.polynomial 26,[27, 46, 285, 48, 192, 4, 191],⟨areaIndex (1,7,8),true,(43281/250000)⟩⟩,
   .regular ⟨.polynomial 27,[286, 290, 16, 279, 306, 263, 257],⟨areaIndex (5,7,9),true,(10671/100000)⟩⟩, .regular ⟨.polynomial 65,[3, 300, 9],⟨areaIndex (0,1,3),true,(557663/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(557663/1000000)⟩, ⟨areaIndex (5,7,9),true,(10671/100000)⟩, ⟨areaIndex (1,7,8),true,(43281/250000)⟩,
   ⟨areaIndex (3,4,7),true,(88367/500000)⟩, ⟨areaIndex (0,1,8),true,(211367/1000000)⟩, ⟨areaIndex (1,4,7),true,(23419/100000)⟩,
   ⟨areaIndex (3,8,9),true,(201507/1000000)⟩, ⟨areaIndex (3,7,8),true,(82379/500000)⟩, ⟨areaIndex (0,8,9),true,(14299/100000)⟩,
   ⟨areaIndex (4,7,9),true,(28687/250000)⟩, ⟨areaIndex (1,3,8),true,(15831/62500)⟩, ⟨areaIndex (3,5,8),true,(66441/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[4, 13, 284],⟨areaIndex (0,1,4),true,(82813/200000)⟩⟩, .regular ⟨.polynomial 66,[39, 14, 17],⟨areaIndex (0,2,4),true,(501951/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[303, 36, 9],⟨areaIndex (0,3,7),true,(24443/62500)⟩⟩, .regular ⟨.polynomial 67,[304, 11, 9],⟨areaIndex (0,3,9),true,(437497/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[17, 38, 51],⟨areaIndex (0,4,7),true,(171971/500000)⟩⟩, .regular ⟨.polynomial 33,[18, 13, 20],⟨areaIndex (0,4,9),true,(407037/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[23, 293, 284],⟨areaIndex (1,2,3),true,(884/3125)⟩⟩, .regular ⟨.polynomial 34,[12, 288, 16],⟨areaIndex (1,4,9),true,(220969/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 289, 268],⟨areaIndex (1,8,9),true,(89781/250000)⟩⟩, .regular ⟨.polynomial 36,[287, 283, 12],⟨areaIndex (2,3,4),true,(181367/500000)⟩⟩,
   .regular ⟨.polynomial 69,[26, 24, 58],⟨areaIndex (2,4,5),true,(96359/200000)⟩⟩, .regular ⟨.polynomial 37,[285, 282, 20],⟨areaIndex (2,4,9),true,(75187/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(75187/250000)⟩, ⟨areaIndex (2,4,5),true,(96359/200000)⟩, ⟨areaIndex (2,3,4),true,(181367/500000)⟩,
   ⟨areaIndex (1,8,9),true,(89781/250000)⟩, ⟨areaIndex (1,4,9),true,(220969/500000)⟩, ⟨areaIndex (1,2,3),true,(884/3125)⟩,
   ⟨areaIndex (0,4,9),true,(407037/1000000)⟩, ⟨areaIndex (0,4,7),true,(171971/500000)⟩, ⟨areaIndex (0,3,9),true,(437497/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(24443/62500)⟩, ⟨areaIndex (0,2,4),true,(501951/1000000)⟩, ⟨areaIndex (0,1,4),true,(82813/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[33, 283, 13],⟨areaIndex (2,5,9),true,(3281/8000)⟩⟩, .regular ⟨.polynomial 75,[24, 20, 62],⟨areaIndex (3,5,7),true,(203383/500000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 20, 275],⟨areaIndex (3,5,9),true,(427389/1000000)⟩⟩, .regular ⟨.polynomial 76,[63, 30, 276],⟨areaIndex (4,5,9),true,(5947/15625)⟩⟩,
   .regular ⟨.polynomial 85,[5],⟨areaIndex (2,4,9),false,(103641/200000)⟩⟩, .regular ⟨.polynomial 40,[1],⟨areaIndex (2,5,9),false,(9678/15625)⟩⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (4,5,9),false,(4719/8000)⟩⟩, .regular ⟨.polynomial 43,[12],⟨areaIndex (1,2,5),true,(884/3125)⟩⟩,
   .regular ⟨.polynomial 45,[10],⟨areaIndex (2,4,5),false,(318633/500000)⟩⟩, .regular ⟨.polynomial 45,[10],⟨areaIndex (2,3,4),false,(103641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[280, 306, 35, 26, 330, 271],⟨areaIndex (1,5,8),false,(23061/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[281, 307, 36, 27, 56, 16, 13],⟨areaIndex (2,3,8),true,(378483/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(378483/1000000)⟩, ⟨areaIndex (1,5,8),false,(23061/50000)⟩, ⟨areaIndex (2,3,4),false,(103641/200000)⟩,
   ⟨areaIndex (2,4,5),false,(318633/500000)⟩, ⟨areaIndex (1,2,5),true,(884/3125)⟩, ⟨areaIndex (4,5,9),false,(4719/8000)⟩,
   ⟨areaIndex (2,5,9),false,(9678/15625)⟩, ⟨areaIndex (2,4,9),false,(103641/200000)⟩, ⟨areaIndex (4,5,9),true,(5947/15625)⟩,
   ⟨areaIndex (3,5,9),true,(427389/1000000)⟩, ⟨areaIndex (3,5,7),true,(203383/500000)⟩, ⟨areaIndex (2,5,9),true,(3281/8000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[282, 308, 37, 28, 47, 41, 298],⟨areaIndex (2,7,8),true,(112059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[283, 309, 38, 29, 22, 312, 28],⟨areaIndex (3,7,8),true,(82491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[283, 307, 318, 71, 321, 62, 287],⟨areaIndex (5,7,8),true,(27591/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[283, 3, 328, 65, 330, 17],⟨areaIndex (3,4,8),true,(47517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[71, 2, 62, 329, 327, 297, 53],⟨areaIndex (4,5,8),true,(134897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[279, 294, 310, 316, 313, 1, 44],⟨areaIndex (4,7,8),true,(50967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 33, 304, 308, 340, 30, 29],⟨areaIndex (0,1,7),true,(234011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 34, 305, 309, 64, 29],⟨areaIndex (0,2,7),true,(224691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 35, 306, 310, 288, 335],⟨areaIndex (0,3,7),false,(546749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 36, 307, 311, 13, 321, 62],⟨areaIndex (1,5,7),true,(12327/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 37, 308, 312, 313, 23],⟨areaIndex (2,5,7),true,(43619/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 38, 309, 313, 229, 304],⟨areaIndex (3,5,7),false,(564759/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(564759/1000000)⟩, ⟨areaIndex (2,5,7),true,(43619/200000)⟩, ⟨areaIndex (1,5,7),true,(12327/31250)⟩,
   ⟨areaIndex (0,3,7),false,(546749/1000000)⟩, ⟨areaIndex (0,2,7),true,(224691/1000000)⟩, ⟨areaIndex (0,1,7),true,(234011/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(50967/500000)⟩, ⟨areaIndex (4,5,8),true,(134897/1000000)⟩, ⟨areaIndex (3,4,8),true,(47517/500000)⟩,
   ⟨areaIndex (5,7,8),true,(27591/250000)⟩, ⟨areaIndex (3,7,8),true,(82491/500000)⟩, ⟨areaIndex (2,7,8),true,(112059/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[230, 22, 1, 314, 29, 16],⟨areaIndex (1,2,7),true,(3881/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 8, 51, 53, 20, 19],⟨areaIndex (2,8,9),false,(22777/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 9, 52, 54, 28, 307],⟨areaIndex (3,4,8),true,(97557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 299, 310, 14, 59, 334, 58],⟨areaIndex (0,5,7),true,(10537/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 13, 14, 51, 40, 348, 9],⟨areaIndex (0,1,8),true,(216981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 14, 15, 52, 74, 61, 9],⟨areaIndex (0,2,8),true,(64411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 15, 16, 53, 35, 22, 5],⟨areaIndex (1,2,8),true,(187637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 16, 17, 54, 331, 9],⟨areaIndex (1,5,8),true,(236143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 305, 59, 15, 39, 4, 336],⟨areaIndex (0,7,8),true,(679/5000)⟩⟩, .regular ⟨.polynomial 46,[0, 20],⟨areaIndex (0,2,3),true,(754709/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[5, 347, 56],⟨areaIndex (0,1,3),true,(563277/1000000)⟩⟩, .regular ⟨.polynomial 71,[5, 60, 63],⟨areaIndex (0,2,4),true,(50969/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(50969/100000)⟩, ⟨areaIndex (0,1,3),true,(563277/1000000)⟩, ⟨areaIndex (0,2,3),true,(754709/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(679/5000)⟩, ⟨areaIndex (1,5,8),true,(236143/1000000)⟩, ⟨areaIndex (1,2,8),true,(187637/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(64411/250000)⟩, ⟨areaIndex (0,1,8),true,(216981/1000000)⟩, ⟨areaIndex (0,5,7),true,(10537/100000)⟩,
   ⟨areaIndex (3,4,8),true,(97557/1000000)⟩, ⟨areaIndex (2,8,9),false,(22777/50000)⟩, ⟨areaIndex (1,2,7),true,(3881/40000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 77,[11, 335, 326],⟨areaIndex (1,2,3),true,(11321/40000)⟩⟩, .regular ⟨.polynomial 49,[333, 5, 20],⟨areaIndex (1,4,5),true,(11601/25000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 331, 51],⟨areaIndex (1,5,9),true,(297087/500000)⟩⟩, .regular ⟨.polynomial 72,[67, 65, 22],⟨areaIndex (2,4,5),true,(483433/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[63, 26, 25],⟨areaIndex (3,5,7),true,(102057/250000)⟩⟩, .regular ⟨.polynomial 52,[24, 23, 26],⟨areaIndex (4,5,7),true,(69439/200000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 69, 315],⟨areaIndex (4,5,9),true,(191123/500000)⟩⟩, .regular ⟨.polynomial 7,[9, 329, 7, 333, 33],⟨areaIndex (0,2,7),true,(56729/250000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 4, 36, 46, 250],⟨areaIndex (1,2,4),true,(16499/62500)⟩⟩, .regular ⟨.polynomial 8,[336, 331, 335, 5, 35],⟨areaIndex (2,5,7),true,(218389/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[366, 337, 76, 38, 309],⟨areaIndex (0,2,5),true,(103509/1000000)⟩⟩, .regular ⟨.polynomial 57,[367, 320, 354, 8, 36],⟨areaIndex (0,5,9),true,(138561/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(138561/1000000)⟩, ⟨areaIndex (0,2,5),true,(103509/1000000)⟩, ⟨areaIndex (2,5,7),true,(218389/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16499/62500)⟩, ⟨areaIndex (0,2,7),true,(56729/250000)⟩, ⟨areaIndex (4,5,9),true,(191123/500000)⟩,
   ⟨areaIndex (4,5,7),true,(69439/200000)⟩, ⟨areaIndex (3,5,7),true,(102057/250000)⟩, ⟨areaIndex (2,4,5),true,(483433/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(297087/500000)⟩, ⟨areaIndex (1,4,5),true,(11601/25000)⟩, ⟨areaIndex (1,2,3),true,(11321/40000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 58,[1, 329, 359, 339, 39],⟨areaIndex (0,3,5),true,(61071/500000)⟩⟩, .regular ⟨.polynomial 79,[348, 3, 27, 339, 25],⟨areaIndex (1,2,7),true,(100919/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 363, 346, 16, 19, 365, 321],⟨areaIndex (2,4,8),true,(145511/1000000)⟩⟩, .regular ⟨.polynomial 14,[347, 59, 54, 366, 55, 364, 322],⟨areaIndex (4,8,9),true,(39443/250000)⟩⟩,
   .regular ⟨.polynomial 60,[6, 365, 37, 18, 39, 3, 31],⟨areaIndex (2,5,8),true,(107261/500000)⟩⟩, .regular ⟨.polynomial 61,[55, 360, 334, 23, 13, 366, 259],⟨areaIndex (0,4,8),true,(5659/50000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 358, 340, 62, 344, 60, 320],⟨areaIndex (3,4,7),true,(179319/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 351, 362, 356, 368, 17, 325],⟨areaIndex (3,5,8),true,(134731/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[58, 24, 337, 25, 347, 352, 47],⟨areaIndex (1,3,8),true,(268833/1000000)⟩⟩, .regular ⟨.polynomial 63,[15, 345, 70, 59, 14, 347, 263],⟨areaIndex (4,7,9),true,(11747/100000)⟩⟩,
   .regular ⟨.polynomial 81,[365, 58, 331, 22, 10, 7, 49],⟨areaIndex (0,8,9),true,(14991/100000)⟩⟩, .regular ⟨.polynomial 82,[18, 8, 44, 61, 3, 345, 50],⟨areaIndex (3,7,8),true,(87847/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(87847/500000)⟩, ⟨areaIndex (0,8,9),true,(14991/100000)⟩, ⟨areaIndex (4,7,9),true,(11747/100000)⟩,
   ⟨areaIndex (1,3,8),true,(268833/1000000)⟩, ⟨areaIndex (3,5,8),true,(134731/1000000)⟩, ⟨areaIndex (3,4,7),true,(179319/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(5659/50000)⟩, ⟨areaIndex (2,5,8),true,(107261/500000)⟩, ⟨areaIndex (4,8,9),true,(39443/250000)⟩,
   ⟨areaIndex (2,4,8),true,(145511/1000000)⟩, ⟨areaIndex (1,2,7),true,(100919/1000000)⟩, ⟨areaIndex (0,3,5),true,(61071/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 64,[4, 60, 333, 62, 57, 9, 51],⟨areaIndex (3,8,9),true,(53527/250000)⟩⟩, .regular ⟨.polynomial 23,[24, 19, 361, 347, 53, 6, 267],⟨areaIndex (1,4,7),true,(14967/62500)⟩⟩,
   .regular ⟨.polynomial 74,[27, 47, 5, 34, 375, 40, 38],⟨areaIndex (0,1,8),true,(225189/1000000)⟩⟩, .regular ⟨.polynomial 83,[65, 76, 349, 60, 353, 20, 57],⟨areaIndex (3,4,7),true,(23007/125000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 49, 364, 51, 56, 4, 270],⟨areaIndex (1,7,8),true,(44963/250000)⟩⟩, .regular ⟨.polynomial 27,[365, 369, 16, 358, 385, 342, 336],⟨areaIndex (5,7,9),true,(107/1000)⟩⟩,
   .regular ⟨.polynomial 65,[3, 379, 9],⟨areaIndex (0,1,3),true,(293511/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 13, 363],⟨areaIndex (0,1,4),true,(431369/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[38, 14, 17],⟨areaIndex (0,2,4),true,(103267/200000)⟩⟩, .regular ⟨.polynomial 67,[382, 10, 8],⟨areaIndex (0,3,9),true,(228509/500000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 37, 52],⟨areaIndex (0,4,7),true,(175457/500000)⟩⟩, .regular ⟨.polynomial 33,[17, 12, 19],⟨areaIndex (0,4,9),true,(210431/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(210431/500000)⟩, ⟨areaIndex (0,4,7),true,(175457/500000)⟩, ⟨areaIndex (0,3,9),true,(228509/500000)⟩,
   ⟨areaIndex (0,2,4),true,(103267/200000)⟩, ⟨areaIndex (0,1,4),true,(431369/1000000)⟩, ⟨areaIndex (0,1,3),true,(293511/500000)⟩,
   ⟨areaIndex (5,7,9),true,(107/1000)⟩, ⟨areaIndex (1,7,8),true,(44963/250000)⟩, ⟨areaIndex (3,4,7),true,(23007/125000)⟩,
   ⟨areaIndex (0,1,8),true,(225189/1000000)⟩, ⟨areaIndex (1,4,7),true,(14967/62500)⟩, ⟨areaIndex (3,8,9),true,(53527/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 84,[22, 371, 362],⟨areaIndex (1,2,3),true,(286919/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 366, 15],⟨areaIndex (1,4,9),true,(224971/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 367, 346],⟨areaIndex (1,8,9),true,(91463/250000)⟩⟩, .regular ⟨.polynomial 36,[365, 361, 11],⟨areaIndex (2,3,4),true,(46257/125000)⟩⟩,
   .regular ⟨.polynomial 69,[25, 23, 59],⟨areaIndex (2,4,5),true,(49493/100000)⟩⟩, .regular ⟨.polynomial 37,[363, 360, 19],⟨areaIndex (2,4,9),true,(30347/100000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 361, 12],⟨areaIndex (2,5,9),true,(418389/1000000)⟩⟩, .regular ⟨.polynomial 75,[23, 19, 64],⟨areaIndex (3,5,7),true,(420789/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 19, 353],⟨areaIndex (3,5,9),true,(441839/1000000)⟩⟩, .regular ⟨.polynomial 76,[64, 29, 354],⟨areaIndex (4,5,9),true,(385669/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[5],⟨areaIndex (2,4,9),false,(50507/100000)⟩⟩, .regular ⟨.polynomial 40,[1],⟨areaIndex (2,5,9),false,(614331/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(614331/1000000)⟩, ⟨areaIndex (2,4,9),false,(50507/100000)⟩, ⟨areaIndex (4,5,9),true,(385669/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(441839/1000000)⟩, ⟨areaIndex (3,5,7),true,(420789/1000000)⟩, ⟨areaIndex (2,5,9),true,(418389/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(30347/100000)⟩, ⟨areaIndex (2,4,5),true,(49493/100000)⟩, ⟨areaIndex (2,3,4),true,(46257/125000)⟩,
   ⟨areaIndex (1,8,9),true,(91463/250000)⟩, ⟨areaIndex (1,4,9),true,(224971/500000)⟩, ⟨areaIndex (1,2,3),true,(286919/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[5],⟨areaIndex (4,5,9),false,(581611/1000000)⟩⟩, .regular ⟨.polynomial 43,[12],⟨areaIndex (1,2,5),true,(286919/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10],⟨areaIndex (2,4,5),false,(78743/125000)⟩⟩, .regular ⟨.polynomial 45,[10],⟨areaIndex (2,3,4),false,(50507/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[358, 384, 34, 25, 54, 15, 12],⟨areaIndex (2,3,8),true,(192767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[359, 385, 35, 26, 45, 39, 375],⟨areaIndex (2,7,8),true,(114157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[359, 383, 394, 71, 20, 388],⟨areaIndex (3,7,9),true,(94803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[360, 384, 395, 72, 398, 59, 364],⟨areaIndex (5,7,8),true,(111437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[71, 32, 59, 405, 403, 373, 50],⟨areaIndex (4,5,8),true,(136237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[355, 2, 386, 392, 389, 66, 41],⟨areaIndex (4,7,8),true,(25693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 30, 380, 384, 416, 27, 26],⟨areaIndex (0,1,7),true,(24627/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 31, 381, 385, 61, 26],⟨areaIndex (0,2,7),true,(234041/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(234041/1000000)⟩, ⟨areaIndex (0,1,7),true,(24627/100000)⟩, ⟨areaIndex (4,7,8),true,(25693/250000)⟩,
   ⟨areaIndex (4,5,8),true,(136237/1000000)⟩, ⟨areaIndex (5,7,8),true,(111437/1000000)⟩, ⟨areaIndex (3,7,9),true,(94803/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(114157/1000000)⟩, ⟨areaIndex (2,3,8),true,(192767/500000)⟩, ⟨areaIndex (2,3,4),false,(50507/100000)⟩,
   ⟨areaIndex (2,4,5),false,(78743/125000)⟩, ⟨areaIndex (1,2,5),true,(286919/1000000)⟩, ⟨areaIndex (4,5,9),false,(581611/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 32, 382, 386, 364, 411],⟨areaIndex (0,3,7),false,(537809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 33, 383, 387, 24, 52],⟨areaIndex (1,2,7),true,(101439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 34, 384, 388, 12, 398, 60],⟨areaIndex (1,5,7),true,(200877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 35, 385, 389, 390, 22],⟨areaIndex (2,5,7),true,(45237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 36, 386, 390, 306, 381],⟨areaIndex (3,5,7),false,(555859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 8, 48, 50, 14],⟨areaIndex (2,5,8),false,(87049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[15, 9, 49, 51, 19, 18],⟨areaIndex (2,8,9),false,(444263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 375, 386, 13, 56, 410, 55],⟨areaIndex (0,5,7),true,(106907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 12, 44, 48, 37, 424, 9],⟨areaIndex (0,1,8),true,(22919/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 13, 45, 49, 71, 58, 9],⟨areaIndex (0,2,8),true,(132849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 14, 46, 50, 33, 20, 8],⟨areaIndex (1,2,8),true,(197249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 15, 47, 51, 407, 8],⟨areaIndex (1,5,8),true,(244419/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(244419/1000000)⟩, ⟨areaIndex (1,2,8),true,(197249/1000000)⟩, ⟨areaIndex (0,2,8),true,(132849/500000)⟩,
   ⟨areaIndex (0,1,8),true,(22919/100000)⟩, ⟨areaIndex (0,5,7),true,(106907/1000000)⟩, ⟨areaIndex (2,8,9),false,(444263/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(87049/250000)⟩, ⟨areaIndex (3,5,7),false,(555859/1000000)⟩, ⟨areaIndex (2,5,7),true,(45237/200000)⟩,
   ⟨areaIndex (1,5,7),true,(200877/500000)⟩, ⟨areaIndex (1,2,7),true,(101439/1000000)⟩, ⟨areaIndex (0,3,7),false,(537809/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 381, 56, 15, 37, 4, 412],⟨areaIndex (0,7,8),true,(138013/1000000)⟩⟩, .regular ⟨.polynomial 46,[0, 19],⟨areaIndex (0,2,3),true,(37951/50000)⟩⟩,
   .regular ⟨.polynomial 70,[5, 423, 53],⟨areaIndex (0,1,3),true,(591023/1000000)⟩⟩, .regular ⟨.polynomial 71,[5, 57, 60],⟨areaIndex (0,2,4),true,(524389/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[58, 3, 18],⟨areaIndex (0,4,7),true,(70793/200000)⟩⟩, .regular ⟨.polynomial 77,[15, 412, 403],⟨areaIndex (1,2,3),true,(287439/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[413, 407, 23],⟨areaIndex (1,3,9),true,(280803/1000000)⟩⟩, .regular ⟨.polynomial 49,[411, 7, 22],⟨areaIndex (1,4,5),true,(59207/125000)⟩⟩,
   .regular ⟨.polynomial 88,[406, 16, 36],⟨areaIndex (2,3,5),true,(369987/500000)⟩⟩, .regular ⟨.polynomial 72,[66, 64, 24],⟨areaIndex (2,4,5),true,(49627/100000)⟩⟩,
   .regular ⟨.polynomial 89,[18, 401, 52],⟨areaIndex (2,5,9),true,(85237/200000)⟩⟩, .regular ⟨.polynomial 78,[63, 59, 27],⟨areaIndex (3,5,7),true,(210931/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(210931/500000)⟩, ⟨areaIndex (2,5,9),true,(85237/200000)⟩, ⟨areaIndex (2,4,5),true,(49627/100000)⟩,
   ⟨areaIndex (2,3,5),true,(369987/500000)⟩, ⟨areaIndex (1,4,5),true,(59207/125000)⟩, ⟨areaIndex (1,3,9),true,(280803/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(287439/1000000)⟩, ⟨areaIndex (0,4,7),true,(70793/200000)⟩, ⟨areaIndex (0,2,4),true,(524389/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(591023/1000000)⟩, ⟨areaIndex (0,2,3),true,(37951/50000)⟩, ⟨areaIndex (0,7,8),true,(138013/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 52,[27, 26, 28],⟨areaIndex (4,5,7),true,(175223/500000)⟩⟩, .regular ⟨.polynomial 7,[11, 407, 9, 411, 33],⟨areaIndex (0,2,7),true,(236317/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 4, 36, 46, 328],⟨areaIndex (1,2,4),true,(8573/31250)⟩⟩, .regular ⟨.polynomial 8,[6, 409, 413, 5, 35],⟨areaIndex (2,5,7),true,(227633/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[10, 405, 424, 48, 330],⟨areaIndex (1,3,4),true,(164361/500000)⟩⟩, .regular ⟨.polynomial 56,[445, 8, 76, 39, 388],⟨areaIndex (0,2,5),true,(105363/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 407, 437, 9, 39],⟨areaIndex (0,3,5),true,(62399/500000)⟩⟩, .regular ⟨.polynomial 91,[1, 400, 434, 8, 25],⟨areaIndex (0,5,9),true,(141971/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[427, 4, 29, 418, 27],⟨areaIndex (1,2,7),true,(105301/1000000)⟩⟩, .regular ⟨.polynomial 92,[59, 422, 433, 14, 398],⟨areaIndex (3,7,9),true,(19007/200000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 443, 426, 20, 23, 445, 401],⟨areaIndex (2,4,8),true,(148733/1000000)⟩⟩, .regular ⟨.polynomial 14,[427, 61, 56, 446, 57, 444, 402],⟨areaIndex (4,8,9),true,(6479/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(6479/40000)⟩, ⟨areaIndex (2,4,8),true,(148733/1000000)⟩, ⟨areaIndex (3,7,9),true,(19007/200000)⟩,
   ⟨areaIndex (1,2,7),true,(105301/1000000)⟩, ⟨areaIndex (0,5,9),true,(141971/1000000)⟩, ⟨areaIndex (0,3,5),true,(62399/500000)⟩,
   ⟨areaIndex (0,2,5),true,(105363/1000000)⟩, ⟨areaIndex (1,3,4),true,(164361/500000)⟩, ⟨areaIndex (2,5,7),true,(227633/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(8573/31250)⟩, ⟨areaIndex (0,2,7),true,(236317/1000000)⟩, ⟨areaIndex (4,5,7),true,(175223/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 60,[8, 445, 40, 22, 42, 5, 35],⟨areaIndex (2,5,8),true,(111563/500000)⟩⟩, .regular ⟨.polynomial 61,[57, 440, 414, 27, 15, 446, 339],⟨areaIndex (0,4,8),true,(116073/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[58, 438, 420, 64, 424, 62, 400],⟨areaIndex (3,4,7),true,(185359/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 431, 442, 10, 448, 19, 405],⟨areaIndex (3,5,8),true,(136653/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[60, 28, 417, 29, 19, 432, 49],⟨areaIndex (1,3,8),true,(140973/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 425, 441, 61, 65, 427, 405],⟨areaIndex (4,7,9),true,(29891/250000)⟩⟩,
   .regular ⟨.polynomial 81,[445, 60, 411, 26, 10, 7, 51],⟨areaIndex (0,8,9),true,(77869/500000)⟩⟩, .regular ⟨.polynomial 82,[19, 8, 47, 63, 3, 425, 52],⟨areaIndex (3,7,8),true,(185241/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[4, 62, 413, 64, 59, 9, 53],⟨areaIndex (3,8,9),true,(14049/62500)⟩⟩, .regular ⟨.polynomial 23,[27, 20, 441, 427, 55, 6, 347],⟨areaIndex (1,4,7),true,(244901/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[31, 50, 5, 38, 455, 43, 41],⟨areaIndex (0,1,8),true,(239929/1000000)⟩⟩, .regular ⟨.polynomial 93,[67, 51, 429, 7, 433, 50, 41],⟨areaIndex (3,4,7),true,(191319/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(191319/1000000)⟩, ⟨areaIndex (0,1,8),true,(239929/1000000)⟩, ⟨areaIndex (1,4,7),true,(244901/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(14049/62500)⟩, ⟨areaIndex (3,7,8),true,(185241/1000000)⟩, ⟨areaIndex (0,8,9),true,(77869/500000)⟩,
   ⟨areaIndex (4,7,9),true,(29891/250000)⟩, ⟨areaIndex (1,3,8),true,(140973/500000)⟩, ⟨areaIndex (3,5,8),true,(136653/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(185359/1000000)⟩, ⟨areaIndex (0,4,8),true,(116073/1000000)⟩, ⟨areaIndex (2,5,8),true,(111563/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 26,[30, 52, 444, 54, 58, 4, 350],⟨areaIndex (1,7,8),true,(46557/250000)⟩⟩, .regular ⟨.polynomial 27,[445, 449, 18, 438, 465, 15, 416],⟨areaIndex (5,7,9),true,(107529/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[3, 459, 9],⟨areaIndex (0,1,3),true,(4919/8000)⟩⟩, .regular ⟨.polynomial 29,[4, 13, 443],⟨areaIndex (0,1,4),true,(224501/500000)⟩⟩,
   .regular ⟨.polynomial 66,[42, 14, 17],⟨areaIndex (0,2,4),true,(66313/125000)⟩⟩, .regular ⟨.polynomial 67,[462, 10, 8],⟨areaIndex (0,3,9),true,(236761/500000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 41, 56],⟨areaIndex (0,4,7),true,(178429/500000)⟩⟩, .regular ⟨.polynomial 33,[17, 12, 19],⟨areaIndex (0,4,9),true,(216893/500000)⟩⟩,
   .regular ⟨.polynomial 84,[23, 451, 442],⟨areaIndex (1,2,3),true,(291301/1000000)⟩⟩, .regular ⟨.polynomial 94,[452, 446, 23],⟨areaIndex (1,3,9),true,(56207/200000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 447, 16],⟨areaIndex (1,4,9),true,(91493/200000)⟩⟩, .regular ⟨.polynomial 35,[10, 448, 427],⟨areaIndex (1,8,9),true,(93057/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(93057/250000)⟩, ⟨areaIndex (1,4,9),true,(91493/200000)⟩, ⟨areaIndex (1,3,9),true,(56207/200000)⟩,
   ⟨areaIndex (1,2,3),true,(291301/1000000)⟩, ⟨areaIndex (0,4,9),true,(216893/500000)⟩, ⟨areaIndex (0,4,7),true,(178429/500000)⟩,
   ⟨areaIndex (0,3,9),true,(236761/500000)⟩, ⟨areaIndex (0,2,4),true,(66313/125000)⟩, ⟨areaIndex (0,1,4),true,(224501/500000)⟩,
   ⟨areaIndex (0,1,3),true,(4919/8000)⟩, ⟨areaIndex (5,7,9),true,(107529/1000000)⟩, ⟨areaIndex (1,7,8),true,(46557/250000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 36,[446, 442, 12],⟨areaIndex (2,3,4),true,(377319/1000000)⟩⟩, .regular ⟨.polynomial 95,[68, 24, 21],⟨areaIndex (2,3,5),true,(745313/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[27, 25, 65],⟨areaIndex (2,4,5),true,(7939/15625)⟩⟩, .regular ⟨.polynomial 38,[35, 442, 13],⟨areaIndex (2,5,9),true,(214081/500000)⟩⟩,
   .regular ⟨.polynomial 75,[24, 20, 68],⟨areaIndex (3,5,7),true,(433331/1000000)⟩⟩, .regular ⟨.polynomial 76,[68, 29, 434],⟨areaIndex (4,5,9),true,(97803/250000)⟩⟩,
   .regular ⟨.polynomial 85,[3],⟨areaIndex (2,4,9),false,(7686/15625)⟩⟩, .regular ⟨.polynomial 40,[1],⟨areaIndex (2,5,9),false,(152197/250000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (4,5,9),false,(285919/500000)⟩⟩, .regular ⟨.polynomial 43,[12],⟨areaIndex (1,2,5),true,(291301/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8],⟨areaIndex (3,4,5),false,(254687/1000000)⟩⟩, .regular ⟨.polynomial 45,[10],⟨areaIndex (2,4,5),false,(622681/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(622681/1000000)⟩, ⟨areaIndex (3,4,5),false,(254687/1000000)⟩, ⟨areaIndex (1,2,5),true,(291301/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(285919/500000)⟩, ⟨areaIndex (2,5,9),false,(152197/250000)⟩, ⟨areaIndex (2,4,9),false,(7686/15625)⟩,
   ⟨areaIndex (4,5,9),true,(97803/250000)⟩, ⟨areaIndex (3,5,7),true,(433331/1000000)⟩, ⟨areaIndex (2,5,9),true,(214081/500000)⟩,
   ⟨areaIndex (2,4,5),true,(7939/15625)⟩, ⟨areaIndex (2,3,5),true,(745313/1000000)⟩, ⟨areaIndex (2,3,4),true,(377319/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 45,[9],⟨areaIndex (2,3,4),false,(7686/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[439, 465, 35, 26, 59, 16, 12],⟨areaIndex (2,3,8),true,(392943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[440, 466, 36, 27, 48, 41, 456],⟨areaIndex (2,7,8),true,(23277/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[440, 464, 475, 76, 21, 17],⟨areaIndex (3,7,9),true,(97191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[441, 465, 476, 77, 479, 64, 445],⟨areaIndex (5,7,8),true,(112503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[441, 3, 486, 67, 441],⟨areaIndex (0,2,8),false,(202287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[77, 34, 65, 487, 485, 455, 53],⟨areaIndex (4,5,8),true,(68759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 31, 461, 465, 497, 28, 27],⟨areaIndex (0,1,7),true,(64743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 32, 462, 466, 66, 27],⟨areaIndex (0,2,7),true,(243799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 33, 463, 467, 445, 492],⟨areaIndex (0,3,7),false,(528369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 34, 464, 468, 25, 55],⟨areaIndex (1,2,7),true,(5347/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 35, 465, 469, 13, 479, 63],⟨areaIndex (1,5,7),true,(409371/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(409371/1000000)⟩, ⟨areaIndex (1,2,7),true,(5347/50000)⟩, ⟨areaIndex (0,3,7),false,(528369/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(243799/1000000)⟩, ⟨areaIndex (0,1,7),true,(64743/250000)⟩, ⟨areaIndex (4,5,8),true,(68759/500000)⟩,
   ⟨areaIndex (0,2,8),false,(202287/500000)⟩, ⟨areaIndex (5,7,8),true,(112503/1000000)⟩, ⟨areaIndex (3,7,9),true,(97191/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(23277/200000)⟩, ⟨areaIndex (2,3,8),true,(392943/1000000)⟩, ⟨areaIndex (2,3,4),false,(7686/15625)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 36, 466, 470, 22, 21],⟨areaIndex (2,5,7),true,(236971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 37, 467, 471, 387, 462],⟨areaIndex (3,5,7),false,(546461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 38, 468, 472, 14, 15],⟨areaIndex (4,5,7),false,(435383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 8, 50, 52, 15],⟨areaIndex (2,5,8),false,(33643/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 9, 51, 53, 21, 20],⟨areaIndex (2,8,9),false,(54057/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,7, true⟩,[17, 10, 52, 54, 471, 64],⟨areaIndex (4,7,8),true,(52123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 458, 469, 15, 60, 493, 58],⟨areaIndex (0,5,7),true,(54419/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 14, 47, 51, 40, 507, 11],⟨areaIndex (0,1,8),true,(48389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[6, 15, 48, 52, 78, 62, 11],⟨areaIndex (0,2,8),true,(274553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[7, 16, 49, 53, 36, 23, 10],⟨areaIndex (1,2,8),true,(20739/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[8, 17, 50, 54, 490, 10],⟨areaIndex (1,5,8),true,(253371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 464, 59, 16, 40, 4, 495],⟨areaIndex (0,7,8),true,(70199/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(70199/500000)⟩, ⟨areaIndex (1,5,8),true,(253371/1000000)⟩, ⟨areaIndex (1,2,8),true,(20739/100000)⟩,
   ⟨areaIndex (0,2,8),true,(274553/1000000)⟩, ⟨areaIndex (0,1,8),true,(48389/200000)⟩, ⟨areaIndex (0,5,7),true,(54419/500000)⟩,
   ⟨areaIndex (4,7,8),true,(52123/500000)⟩, ⟨areaIndex (2,8,9),false,(54057/125000)⟩, ⟨areaIndex (2,5,8),false,(33643/100000)⟩,
   ⟨areaIndex (4,5,7),false,(435383/1000000)⟩, ⟨areaIndex (3,5,7),false,(546461/1000000)⟩, ⟨areaIndex (2,5,7),true,(236971/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 46,[0, 21],⟨areaIndex (0,2,3),true,(763633/1000000)⟩⟩, .regular ⟨.polynomial 70,[5, 506, 56],⟨areaIndex (0,1,3),true,(616891/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[5, 60, 63],⟨areaIndex (0,2,4),true,(539359/1000000)⟩⟩, .regular ⟨.polynomial 47,[508, 3, 55],⟨areaIndex (0,3,7),true,(418639/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[62, 4, 10],⟨areaIndex (0,4,7),true,(360717/1000000)⟩⟩, .regular ⟨.polynomial 77,[18, 496, 487],⟨areaIndex (1,2,3),true,(14647/50000)⟩⟩,
   .regular ⟨.polynomial 87,[497, 491, 26],⟨areaIndex (1,3,9),true,(283191/1000000)⟩⟩, .regular ⟨.polynomial 49,[495, 8, 24],⟨areaIndex (1,4,5),true,(483889/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[490, 19, 39],⟨areaIndex (2,3,5),true,(381651/500000)⟩⟩, .regular ⟨.polynomial 96,[491, 30, 61],⟨areaIndex (2,3,8),true,(197313/500000)⟩⟩,
   .regular ⟨.polynomial 72,[71, 69, 27],⟨areaIndex (2,4,5),true,(509377/1000000)⟩⟩, .regular ⟨.polynomial 89,[22, 486, 57],⟨areaIndex (2,5,9),true,(7/16)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(7/16)⟩, ⟨areaIndex (2,4,5),true,(509377/1000000)⟩, ⟨areaIndex (2,3,8),true,(197313/500000)⟩,
   ⟨areaIndex (2,3,5),true,(381651/500000)⟩, ⟨areaIndex (1,4,5),true,(483889/1000000)⟩, ⟨areaIndex (1,3,9),true,(283191/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(14647/50000)⟩, ⟨areaIndex (0,4,7),true,(360717/1000000)⟩, ⟨areaIndex (0,3,7),true,(418639/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(539359/1000000)⟩, ⟨areaIndex (0,1,3),true,(616891/1000000)⟩, ⟨areaIndex (0,2,3),true,(763633/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 78,[68, 64, 31],⟨areaIndex (3,5,7),true,(434397/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 491, 10, 495, 36],⟨areaIndex (0,2,7),true,(49269/200000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 3, 40, 49, 412],⟨areaIndex (1,2,4),true,(2857/10000)⟩⟩, .regular ⟨.polynomial 8,[6, 493, 497, 4, 38],⟨areaIndex (2,5,7),true,(120307/500000)⟩⟩,
   .regular ⟨.polynomial 97,[13, 489, 519, 51, 40],⟨areaIndex (0,3,4),true,(136909/1000000)⟩⟩, .regular ⟨.polynomial 56,[529, 8, 82, 43, 472],⟨areaIndex (0,2,5),true,(27223/250000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 491, 521, 9, 42],⟨areaIndex (0,3,5),true,(26053/200000)⟩⟩, .regular ⟨.polynomial 91,[1, 484, 518, 7, 27],⟨areaIndex (0,5,9),true,(472/3125)⟩⟩,
   .regular ⟨.polynomial 98,[12, 39, 32, 37, 29],⟨areaIndex (1,5,8),true,(127169/500000)⟩⟩, .regular ⟨.polynomial 79,[512, 5, 33, 503, 31],⟨areaIndex (1,2,7),true,(55309/500000)⟩⟩,
   .regular ⟨.polynomial 99,[527, 81, 521, 12, 40],⟨areaIndex (3,5,8),true,(142003/1000000)⟩⟩, .regular ⟨.polynomial 92,[65, 508, 519, 16, 484],⟨areaIndex (3,7,9),true,(97469/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(97469/1000000)⟩, ⟨areaIndex (3,5,8),true,(142003/1000000)⟩, ⟨areaIndex (1,2,7),true,(55309/500000)⟩,
   ⟨areaIndex (1,5,8),true,(127169/500000)⟩, ⟨areaIndex (0,5,9),true,(472/3125)⟩, ⟨areaIndex (0,3,5),true,(26053/200000)⟩,
   ⟨areaIndex (0,2,5),true,(27223/250000)⟩, ⟨areaIndex (0,3,4),true,(136909/1000000)⟩, ⟨areaIndex (2,5,7),true,(120307/500000)⟩,
   ⟨areaIndex (1,2,4),true,(2857/10000)⟩, ⟨areaIndex (0,2,7),true,(49269/200000)⟩, ⟨areaIndex (3,5,7),true,(434397/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 59,[9, 529, 512, 23, 26, 7, 487],⟨areaIndex (2,4,8),true,(76401/500000)⟩⟩, .regular ⟨.polynomial 100,[75, 530, 72, 8, 513, 21, 488],⟨areaIndex (4,7,8),true,(105771/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[514, 68, 62, 9, 63, 531, 489],⟨areaIndex (4,8,9),true,(6673/40000)⟩⟩, .regular ⟨.polynomial 60,[11, 532, 46, 26, 48, 8, 41],⟨areaIndex (2,5,8),true,(233641/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[63, 527, 501, 31, 17, 533, 426],⟨areaIndex (0,4,8),true,(119069/1000000)⟩⟩, .regular ⟨.polynomial 80,[64, 8, 502, 31, 20, 517, 53],⟨areaIndex (1,3,8),true,(59819/200000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 510, 526, 65, 70, 512, 490],⟨areaIndex (4,7,9),true,(122377/1000000)⟩⟩, .regular ⟨.polynomial 82,[18, 6, 50, 66, 8, 509, 55],⟨areaIndex (3,7,8),true,(195979/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[30, 51, 2, 37, 537, 44, 42],⟨areaIndex (0,1,8),true,(128121/500000)⟩⟩, .regular ⟨.polynomial 101,[32, 52, 23, 38, 538, 17, 43],⟨areaIndex (0,2,8),true,(276759/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[69, 53, 512, 11, 516, 51, 42],⟨areaIndex (3,4,7),true,(50861/250000)⟩⟩, .regular ⟨.polynomial 27,[527, 531, 16, 520, 547, 11, 498],⟨areaIndex (5,7,9),true,(108421/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(108421/1000000)⟩, ⟨areaIndex (3,4,7),true,(50861/250000)⟩, ⟨areaIndex (0,2,8),true,(276759/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(128121/500000)⟩, ⟨areaIndex (3,7,8),true,(195979/1000000)⟩, ⟨areaIndex (4,7,9),true,(122377/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(59819/200000)⟩, ⟨areaIndex (0,4,8),true,(119069/1000000)⟩, ⟨areaIndex (2,5,8),true,(233641/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(6673/40000)⟩, ⟨areaIndex (4,7,8),true,(105771/1000000)⟩, ⟨areaIndex (2,4,8),true,(76401/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 65,[3, 541, 6],⟨areaIndex (0,1,3),true,(648337/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 8, 525],⟨areaIndex (0,1,4),true,(468311/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[4, 543, 28],⟨areaIndex (0,2,3),true,(152877/200000)⟩⟩, .regular ⟨.polynomial 66,[5, 10, 14],⟨areaIndex (0,2,4),true,(54863/100000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 40, 14],⟨areaIndex (0,4,7),true,(182619/500000)⟩⟩, .regular ⟨.polynomial 84,[19, 532, 523],⟨areaIndex (1,2,3),true,(148309/500000)⟩⟩,
   .regular ⟨.polynomial 103,[530, 21, 59],⟨areaIndex (1,4,5),true,(60607/125000)⟩⟩, .regular ⟨.polynomial 36,[525, 521, 8],⟨areaIndex (2,3,4),true,(97361/250000)⟩⟩,
   .regular ⟨.polynomial 95,[34, 16, 21],⟨areaIndex (2,3,5),true,(77027/100000)⟩⟩, .regular ⟨.polynomial 104,[527, 66, 13],⟨areaIndex (2,3,8),true,(101341/250000)⟩⟩,
   .regular ⟨.polynomial 69,[21, 18, 63],⟨areaIndex (2,4,5),true,(523961/1000000)⟩⟩, .regular ⟨.polynomial 37,[525, 522, 16],⟨areaIndex (2,4,9),true,(308377/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(308377/1000000)⟩, ⟨areaIndex (2,4,5),true,(523961/1000000)⟩, ⟨areaIndex (2,3,8),true,(101341/250000)⟩,
   ⟨areaIndex (2,3,5),true,(77027/100000)⟩, ⟨areaIndex (2,3,4),true,(97361/250000)⟩, ⟨areaIndex (1,4,5),true,(60607/125000)⟩,
   ⟨areaIndex (1,2,3),true,(148309/500000)⟩, ⟨areaIndex (0,4,7),true,(182619/500000)⟩, ⟨areaIndex (0,2,4),true,(54863/100000)⟩,
   ⟨areaIndex (0,2,3),true,(152877/200000)⟩, ⟨areaIndex (0,1,4),true,(468311/1000000)⟩, ⟨areaIndex (0,1,3),true,(648337/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 38,[32, 523, 12],⟨areaIndex (2,5,9),true,(88407/200000)⟩⟩, .regular ⟨.polynomial 75,[26, 17, 68],⟨areaIndex (3,5,7),true,(90097/200000)⟩⟩,
   .regular ⟨.polynomial 105,[67, 24, 69],⟨areaIndex (4,5,7),true,(22237/62500)⟩⟩, .regular ⟨.polynomial 76,[68, 24, 516],⟨areaIndex (4,5,9),true,(397343/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[5],⟨areaIndex (2,4,9),false,(476039/1000000)⟩⟩, .regular ⟨.polynomial 40,[1],⟨areaIndex (2,5,9),false,(602657/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (4,5,9),false,(111593/200000)⟩⟩, .regular ⟨.polynomial 43,[13],⟨areaIndex (1,2,5),true,(148309/500000)⟩⟩,
   .regular ⟨.polynomial 44,[11],⟨areaIndex (3,4,5),false,(22973/100000)⟩⟩, .regular ⟨.polynomial 45,[13],⟨areaIndex (2,4,5),false,(152639/250000)⟩⟩,
   .regular ⟨.polynomial 45,[11],⟨areaIndex (2,3,4),false,(476039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[521, 547, 30, 26, 45, 37, 537],⟨areaIndex (2,7,8),true,(4757/40000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(4757/40000)⟩, ⟨areaIndex (2,3,4),false,(476039/1000000)⟩, ⟨areaIndex (2,4,5),false,(152639/250000)⟩,
   ⟨areaIndex (3,4,5),false,(22973/100000)⟩, ⟨areaIndex (1,2,5),true,(148309/500000)⟩, ⟨areaIndex (4,5,9),false,(111593/200000)⟩,
   ⟨areaIndex (2,5,9),false,(602657/1000000)⟩, ⟨areaIndex (2,4,9),false,(476039/1000000)⟩, ⟨areaIndex (4,5,9),true,(397343/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(22237/62500)⟩, ⟨areaIndex (3,5,7),true,(90097/200000)⟩, ⟨areaIndex (2,5,9),true,(88407/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[520, 14, 565, 26, 520],⟨areaIndex (0,2,8),false,(392153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[519, 536, 557, 47, 560, 33, 526],⟨areaIndex (5,7,8),true,(113889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[76, 30, 62, 567, 565, 535, 11],⟨areaIndex (4,5,8),true,(69627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 28, 541, 545, 577, 26, 25],⟨areaIndex (0,1,7),true,(274813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 29, 542, 546, 25, 24],⟨areaIndex (0,2,7),true,(256513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[6, 30, 543, 547, 525, 48],⟨areaIndex (0,3,7),false,(32239/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, false⟩,[7, 31, 544, 548, 5, 571, 37],⟨areaIndex (0,7,8),false,(79/400)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 32, 545, 549, 25, 52],⟨areaIndex (1,2,7),true,(56881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 33, 546, 550, 12, 560, 25],⟨areaIndex (1,5,7),true,(418733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 34, 547, 551, 24, 22],⟨areaIndex (2,5,7),true,(252843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[11, 35, 548, 552, 11],⟨areaIndex (3,4,7),false,(290039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 36, 549, 553, 469, 544],⟨areaIndex (3,5,7),false,(106889/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(106889/200000)⟩, ⟨areaIndex (3,4,7),false,(290039/1000000)⟩, ⟨areaIndex (2,5,7),true,(252843/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(418733/1000000)⟩, ⟨areaIndex (1,2,7),true,(56881/500000)⟩, ⟨areaIndex (0,7,8),false,(79/400)⟩,
   ⟨areaIndex (0,3,7),false,(32239/62500)⟩, ⟨areaIndex (0,2,7),true,(256513/1000000)⟩, ⟨areaIndex (0,1,7),true,(274813/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(69627/500000)⟩, ⟨areaIndex (5,7,8),true,(113889/1000000)⟩, ⟨areaIndex (0,2,8),false,(392153/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 37, 550, 554, 14, 15],⟨areaIndex (4,5,7),false,(208439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[471, 23, 3, 555, 471],⟨areaIndex (2,5,7),false,(72703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[16, 11, 46, 49, 16],⟨areaIndex (2,5,8),false,(637/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[17, 12, 47, 50, 22, 21],⟨areaIndex (2,8,9),false,(26047/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,7, true⟩,[18, 13, 48, 51, 554, 25],⟨areaIndex (4,7,8),true,(55127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[19, 14, 49, 52, 29, 25],⟨areaIndex (4,8,9),true,(6791/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 542, 553, 18, 60, 577, 58],⟨areaIndex (0,5,7),true,(28277/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[7, 17, 47, 56, 42, 591, 15],⟨areaIndex (0,1,8),true,(259649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[8, 18, 48, 57, 41, 62, 15],⟨areaIndex (0,2,8),true,(287799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[9, 19, 49, 58, 39, 25, 13],⟨areaIndex (1,2,8),true,(10989/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[9, 20, 5, 19, 39, 13],⟨areaIndex (1,5,8),true,(272333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[28, 548, 5, 20, 42, 4, 579],⟨areaIndex (0,7,8),true,(72247/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(72247/500000)⟩, ⟨areaIndex (1,5,8),true,(272333/1000000)⟩, ⟨areaIndex (1,2,8),true,(10989/50000)⟩,
   ⟨areaIndex (0,2,8),true,(287799/1000000)⟩, ⟨areaIndex (0,1,8),true,(259649/1000000)⟩, ⟨areaIndex (0,5,7),true,(28277/250000)⟩,
   ⟨areaIndex (4,8,9),true,(6791/40000)⟩, ⟨areaIndex (4,7,8),true,(55127/500000)⟩, ⟨areaIndex (2,8,9),false,(26047/62500)⟩,
   ⟨areaIndex (2,5,8),false,(637/2000)⟩, ⟨areaIndex (2,5,7),false,(72703/200000)⟩, ⟨areaIndex (4,5,7),false,(208439/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 70,[4, 589, 54],⟨areaIndex (0,1,3),true,(20367/31250)⟩⟩, .regular ⟨.polynomial 106,[4, 590, 39],⟨areaIndex (0,2,3),true,(786163/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[5, 57, 61],⟨areaIndex (0,2,4),true,(55967/100000)⟩⟩, .regular ⟨.polynomial 77,[19, 578, 569],⟨areaIndex (1,2,3),true,(149881/500000)⟩⟩,
   .regular ⟨.polynomial 49,[576, 5, 25],⟨areaIndex (1,4,5),true,(504587/1000000)⟩⟩, .regular ⟨.polynomial 88,[571, 19, 39],⟨areaIndex (2,3,5),true,(99541/125000)⟩⟩,
   .regular ⟨.polynomial 96,[572, 30, 58],⟨areaIndex (2,3,8),true,(12747/31250)⟩⟩, .regular ⟨.polynomial 72,[66, 63, 28],⟨areaIndex (2,4,5),true,(525697/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[69, 60, 30],⟨areaIndex (3,5,7),true,(451871/1000000)⟩⟩, .regular ⟨.polynomial 52,[30, 16, 31],⟨areaIndex (4,5,7),true,(363397/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 572, 7, 576, 35],⟨areaIndex (0,2,7),true,(65731/250000)⟩⟩, .regular ⟨.polynomial 54,[7, 3, 39, 51, 493],⟨areaIndex (1,2,4),true,(150551/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(150551/500000)⟩, ⟨areaIndex (0,2,7),true,(65731/250000)⟩, ⟨areaIndex (4,5,7),true,(363397/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(451871/1000000)⟩, ⟨areaIndex (2,4,5),true,(525697/1000000)⟩, ⟨areaIndex (2,3,8),true,(12747/31250)⟩,
   ⟨areaIndex (2,3,5),true,(99541/125000)⟩, ⟨areaIndex (1,4,5),true,(504587/1000000)⟩, ⟨areaIndex (1,2,3),true,(149881/500000)⟩,
   ⟨areaIndex (0,2,4),true,(55967/100000)⟩, ⟨areaIndex (0,2,3),true,(786163/1000000)⟩, ⟨areaIndex (0,1,3),true,(20367/31250)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 8,[6, 574, 578, 4, 37],⟨areaIndex (2,5,7),true,(258273/1000000)⟩⟩, .regular ⟨.polynomial 9,[78, 6, 602, 7, 557],⟨areaIndex (3,5,8),true,(142831/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[11, 571, 601, 54, 40],⟨areaIndex (0,3,4),true,(144569/1000000)⟩⟩, .regular ⟨.polynomial 56,[611, 9, 80, 43, 554],⟨areaIndex (0,2,5),true,(57163/500000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 573, 603, 10, 42],⟨areaIndex (0,3,5),true,(13871/100000)⟩⟩, .regular ⟨.polynomial 107,[1, 39, 600, 4, 26],⟨areaIndex (0,5,7),true,(58147/500000)⟩⟩,
   .regular ⟨.polynomial 98,[13, 40, 33, 39, 29],⟨areaIndex (1,5,8),true,(69431/250000)⟩⟩, .regular ⟨.polynomial 108,[13, 41, 6, 5, 31],⟨areaIndex (2,5,8),true,(238719/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[586, 10, 582, 11, 33],⟨areaIndex (2,5,7),true,(65353/250000)⟩⟩, .regular ⟨.polynomial 109,[587, 11, 583, 12, 31],⟨areaIndex (3,4,7),true,(104287/500000)⟩⟩,
   .regular ⟨.polynomial 99,[611, 2, 605, 15, 45],⟨areaIndex (3,5,8),true,(38337/250000)⟩⟩, .regular ⟨.polynomial 59,[11, 612, 595, 21, 25, 8, 570],⟨areaIndex (2,4,8),true,(8059/50000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(8059/50000)⟩, ⟨areaIndex (3,5,8),true,(38337/250000)⟩, ⟨areaIndex (3,4,7),true,(104287/500000)⟩,
   ⟨areaIndex (2,5,7),true,(65353/250000)⟩, ⟨areaIndex (2,5,8),true,(238719/1000000)⟩, ⟨areaIndex (1,5,8),true,(69431/250000)⟩,
   ⟨areaIndex (0,5,7),true,(58147/500000)⟩, ⟨areaIndex (0,3,5),true,(13871/100000)⟩, ⟨areaIndex (0,2,5),true,(57163/500000)⟩,
   ⟨areaIndex (0,3,4),true,(144569/1000000)⟩, ⟨areaIndex (3,5,8),true,(142831/1000000)⟩, ⟨areaIndex (2,5,7),true,(258273/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 60,[3, 613, 46, 22, 48, 7, 42],⟨areaIndex (2,5,8),true,(15793/62500)⟩⟩, .regular ⟨.polynomial 110,[582, 25, 15, 614, 3, 608, 37],⟨areaIndex (0,4,8),true,(124673/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[66, 7, 583, 28, 20, 598, 52],⟨areaIndex (1,3,8),true,(4149/12500)⟩⟩, .regular ⟨.polynomial 111,[17, 29, 6, 599, 589, 8, 53],⟨areaIndex (1,7,8),true,(53233/250000)⟩⟩,
   .regular ⟨.polynomial 112,[10, 4, 50, 25, 611, 590, 54],⟨areaIndex (0,7,8),true,(149263/1000000)⟩⟩, .regular ⟨.polynomial 82,[20, 5, 51, 69, 6, 591, 55],⟨areaIndex (3,7,8),true,(215291/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[29, 52, 3, 12, 619, 45, 42],⟨areaIndex (0,1,8),true,(141987/500000)⟩⟩, .regular ⟨.polynomial 101,[29, 53, 24, 13, 620, 10, 43],⟨areaIndex (0,2,8),true,(301777/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[72, 54, 594, 9, 598, 53, 41],⟨areaIndex (3,4,7),true,(44939/200000)⟩⟩, .regular ⟨.polynomial 113,[2, 50, 5],⟨areaIndex (0,1,7),true,(149703/500000)⟩⟩,
   .regular ⟨.polynomial 32,[623, 5, 4],⟨areaIndex (0,3,7),true,(228777/500000)⟩⟩, .regular ⟨.polynomial 36,[601, 597, 2],⟨areaIndex (2,3,4),true,(82139/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(82139/200000)⟩, ⟨areaIndex (0,3,7),true,(228777/500000)⟩, ⟨areaIndex (0,1,7),true,(149703/500000)⟩,
   ⟨areaIndex (3,4,7),true,(44939/200000)⟩, ⟨areaIndex (0,2,8),true,(301777/1000000)⟩, ⟨areaIndex (0,1,8),true,(141987/500000)⟩,
   ⟨areaIndex (3,7,8),true,(215291/1000000)⟩, ⟨areaIndex (0,7,8),true,(149263/1000000)⟩, ⟨areaIndex (1,7,8),true,(53233/250000)⟩,
   ⟨areaIndex (1,3,8),true,(4149/12500)⟩, ⟨areaIndex (0,4,8),true,(124673/1000000)⟩, ⟨areaIndex (2,5,8),true,(15793/62500)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 104,[602, 60, 6],⟨areaIndex (2,3,8),true,(26701/62500)⟩⟩, .regular ⟨.polynomial 69,[13, 12, 58],⟨areaIndex (2,4,5),true,(276561/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0],⟨areaIndex (2,3,4),false,(223439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[584, 608, 619, 5, 622, 20, 588],⟨areaIndex (5,7,8),true,(116793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[584, 606, 5, 29, 25, 4],⟨areaIndex (3,4,7),true,(56529/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[585, 4, 630, 9, 585],⟨areaIndex (0,2,8),false,(370301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, false⟩,[3, 1, 604, 608, 0, 631, 16],⟨areaIndex (0,7,8),false,(85437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 2, 605, 609, 525, 600],⟨areaIndex (3,5,7),false,(255067/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(255067/500000)⟩, ⟨areaIndex (0,7,8),false,(85437/500000)⟩, ⟨areaIndex (0,2,8),false,(370301/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(56529/250000)⟩, ⟨areaIndex (5,7,8),true,(116793/1000000)⟩, ⟨areaIndex (2,3,4),false,(223439/500000)⟩,
   ⟨areaIndex (2,4,5),true,(276561/500000)⟩, ⟨areaIndex (2,3,8),true,(26701/62500)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def zeroTest : BaryTest := ⟨(3,5,7), 8,0,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (3,5,7),false,(255067/500000)⟩, ⟨areaIndex (5,7,8),true,(116793/1000000)⟩, ⟨areaIndex (3,7,8),true,(215291/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(38337/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(85437/500000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hsub : zeroInputs.all (state47.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-4596963/5101340000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmmStage1
