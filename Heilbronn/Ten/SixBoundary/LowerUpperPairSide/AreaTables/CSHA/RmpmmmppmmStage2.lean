module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmppmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((4694/15625),(112719/200000)), ((16617/125000),(174003/500000)), ((498073/1000000),(712093/1000000)), ((363401/500000),(907/1000)), ((92973/500000),(3149/6250)), ((411571/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((279973/500000),(777409/1000000)), ((274939/1000000),(487411/1000000)), ((50491/200000),(257139/500000)), ((31267/62500),(715291/1000000)), ((91123/100000),(1)), ((203499/500000),(23409/40000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(95249937/200000000)⟩, ⟨areaIndex (2,5,9),false,(31736470857/40000000000)⟩, ⟨areaIndex (2,5,7),false,(522102259003/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(953679211/1000000000)⟩, ⟨areaIndex (1,5,9),false,(4724307353/5000000000)⟩, ⟨areaIndex (1,4,9),false,(42274451801/50000000000)⟩,
   ⟨areaIndex (1,4,7),false,(62989848361/100000000000)⟩, ⟨areaIndex (1,3,5),false,(123454619/125000000)⟩, ⟨areaIndex (1,3,4),false,(41426811299/50000000000)⟩,
   ⟨areaIndex (1,2,4),false,(579157/1000000)⟩, ⟨areaIndex (1,2,3),false,(525295399/1000000000)⟩, ⟨areaIndex (0,5,9),false,(10931/15625)⟩,
   ⟨areaIndex (0,4,9),false,(169941375857/250000000000)⟩, ⟨areaIndex (0,3,5),false,(10931/15625)⟩, ⟨areaIndex (0,3,4),false,(155074807211/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(57899757159/100000000000)⟩, ⟨areaIndex (0,2,4),false,(10148913543/15625000000)⟩, ⟨areaIndex (0,1,9),false,(28556118489/50000000000)⟩,
   ⟨areaIndex (0,1,5),false,(1902026793/7812500000)⟩, ⟨areaIndex (0,1,3),false,(68310200043/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(141577/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(37726948019/50000000000)⟩, ⟨areaIndex (2,3,4),true,(219632848453/500000000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(8828537871/50000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(19740377549/25000000000)⟩, ⟨areaIndex (1,3,4),true,(255326281/500000000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(7735345379/20000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(129273352931/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(256393677089/500000000000)⟩, ⟨areaIndex (0,1,8),true,(50004677/488281250)⟩, ⟨areaIndex (0,1,7),true,(79675294337/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(116297697/781250000)⟩, ⟨areaIndex (0,1,3),true,(22318628081/62500000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (95249937/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (31736470857/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (522102259003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953679211/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (4724307353/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (42274451801/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (62989848361/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123454619/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (41426811299/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (579157/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (525295399/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (10931/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (169941375857/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (10931/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (155074807211/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (57899757159/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (10148913543/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (28556118489/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (1902026793/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (68310200043/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (141577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (37726948019/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (219632848453/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (8828537871/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (19740377549/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (255326281/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (7735345379/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (129273352931/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (256393677089/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (50004677/488281250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (79675294337/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (116297697/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (22318628081/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,4,5,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 1 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 7 1 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 8 1 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 1 2 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 2 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 5 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 8 0 2 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 8 1 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 1 3 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 1 4 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,5,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 0 1 7 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 7 0 1 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 8 0 1 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 5 7 1 4 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,1,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,4,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,4,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 8 1 2 3 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 9 2 3 5 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 3 8 0 1 4 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,3,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,3,4,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,5,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 3 8 0 1 5 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation64 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[62, 50, 39],⟨areaIndex (0,1,9),true,(6907/20000)⟩⟩, .regular ⟨.polynomial 1,[16, 51, 28],⟨areaIndex (0,2,7),false,(196499/500000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 48, 65, 51, 21],⟨areaIndex (1,2,5),true,(29097/200000)⟩⟩, .regular ⟨.polynomial 3,[46, 41, 45, 43, 8],⟨areaIndex (1,5,8),true,(67301/500000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 34, 63, 39, 7],⟨areaIndex (0,2,7),true,(81311/500000)⟩⟩, .regular ⟨.polynomial 5,[54, 35, 2, 40, 8],⟨areaIndex (1,2,7),true,(95809/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 34, 39, 36, 9],⟨areaIndex (2,7,9),true,(23721/250000)⟩⟩, .regular ⟨.polynomial 7,[72, 42, 67, 52, 17],⟨areaIndex (0,3,7),true,(154007/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 39, 50, 45, 17],⟨areaIndex (3,4,8),true,(19067/125000)⟩⟩, .regular ⟨.polynomial 9,[41, 33, 37, 35, 12],⟨areaIndex (4,5,9),true,(21819/200000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 35, 65, 54, 15],⟨areaIndex (0,3,9),true,(82807/500000)⟩⟩, .regular ⟨.polynomial 11,[66, 50, 61, 52, 28],⟨areaIndex (4,7,9),true,(175989/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(175989/1000000)⟩, ⟨areaIndex (0,3,9),true,(82807/500000)⟩, ⟨areaIndex (4,5,9),true,(21819/200000)⟩,
   ⟨areaIndex (3,4,8),true,(19067/125000)⟩, ⟨areaIndex (0,3,7),true,(154007/1000000)⟩, ⟨areaIndex (2,7,9),true,(23721/250000)⟩,
   ⟨areaIndex (1,2,7),true,(95809/1000000)⟩, ⟨areaIndex (0,2,7),true,(81311/500000)⟩, ⟨areaIndex (1,5,8),true,(67301/500000)⟩,
   ⟨areaIndex (1,2,5),true,(29097/200000)⟩, ⟨areaIndex (0,2,7),false,(196499/500000)⟩, ⟨areaIndex (0,1,9),true,(6907/20000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 51, 62, 52, 29],⟨areaIndex (5,7,9),true,(3961/25000)⟩⟩, .regular ⟨.polynomial 13,[61, 71, 44, 78, 55, 73, 27],⟨areaIndex (1,2,8),true,(172249/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 72, 35, 74, 43, 6, 27],⟨areaIndex (2,7,8),true,(12573/100000)⟩⟩, .regular ⟨.polynomial 15,[61, 65, 39, 77, 59, 69, 19],⟨areaIndex (0,3,7),true,(183979/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 77, 57, 74, 60, 72, 24],⟨areaIndex (0,8,9),true,(12071/100000)⟩⟩, .regular ⟨.polynomial 17,[11, 0, 2, 16, 3, 67, 32],⟨areaIndex (1,7,8),true,(61317/500000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 60, 52, 82, 76, 66, 26],⟨areaIndex (0,2,8),true,(69501/500000)⟩⟩, .regular ⟨.polynomial 19,[40, 60, 39, 62, 6, 61, 25],⟨areaIndex (5,8,9),true,(75963/500000)⟩⟩,
   .regular ⟨.polynomial 20,[80, 41, 55, 73, 4, 49, 18],⟨areaIndex (3,5,8),true,(46723/250000)⟩⟩, .regular ⟨.polynomial 21,[70, 42, 56, 17, 66, 50, 21],⟨areaIndex (1,2,7),true,(98927/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 42, 46, 4, 66, 43, 26],⟨areaIndex (3,7,8),true,(30889/250000)⟩⟩, .regular ⟨.polynomial 23,[66, 43, 13, 5, 64, 44, 27],⟨areaIndex (4,7,8),true,(99847/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99847/1000000)⟩, ⟨areaIndex (3,7,8),true,(30889/250000)⟩, ⟨areaIndex (1,2,7),true,(98927/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(46723/250000)⟩, ⟨areaIndex (5,8,9),true,(75963/500000)⟩, ⟨areaIndex (0,2,8),true,(69501/500000)⟩,
   ⟨areaIndex (1,7,8),true,(61317/500000)⟩, ⟨areaIndex (0,8,9),true,(12071/100000)⟩, ⟨areaIndex (0,3,7),true,(183979/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(12573/100000)⟩, ⟨areaIndex (1,2,8),true,(172249/1000000)⟩, ⟨areaIndex (5,7,9),true,(3961/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[82, 80, 15],⟨areaIndex (0,3,4),true,(42317/125000)⟩⟩, .regular ⟨.polynomial 25,[83, 78, 4],⟨areaIndex (0,3,5),true,(93223/250000)⟩⟩,
   .regular ⟨.polynomial 26,[79, 9, 6],⟨areaIndex (0,5,9),true,(91409/250000)⟩⟩, .regular ⟨.polynomial 27,[5, 72, 62],⟨areaIndex (1,2,3),true,(284927/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 70, 59],⟨areaIndex (1,2,4),true,(358249/1000000)⟩⟩, .regular ⟨.polynomial 29,[25, 11, 50],⟨areaIndex (1,5,7),true,(87559/250000)⟩⟩,
   .regular ⟨.polynomial 30,[65, 15, 7],⟨areaIndex (2,3,8),true,(171143/500000)⟩⟩, .regular ⟨.polynomial 31,[60, 16, 52],⟨areaIndex (2,5,7),true,(31173/100000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 25, 52],⟨areaIndex (2,8,9),true,(156807/500000)⟩⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [87, 35] ⟨areaIndex (0,2,5),true,(4269/31250)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(284927/1000000)⟩⟩, .regular ⟨.polynomial 35,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(284927/1000000)⟩, ⟨areaIndex (0,2,5),true,(4269/31250)⟩,
   ⟨areaIndex (2,8,9),true,(156807/500000)⟩, ⟨areaIndex (2,5,7),true,(31173/100000)⟩, ⟨areaIndex (2,3,8),true,(171143/500000)⟩,
   ⟨areaIndex (1,5,7),true,(87559/250000)⟩, ⟨areaIndex (1,2,4),true,(358249/1000000)⟩, ⟨areaIndex (1,2,3),true,(284927/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(91409/250000)⟩, ⟨areaIndex (0,3,5),true,(93223/250000)⟩, ⟨areaIndex (0,3,4),true,(42317/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[68],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[54, 76, 87, 99, 103, 52],⟨areaIndex (0,2,7),false,(375289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[55, 77, 88, 100, 56, 49],⟨areaIndex (0,5,7),false,(15981/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[56, 78, 89, 101, 103, 44],⟨areaIndex (1,4,7),false,(109179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[57, 79, 90, 102, 103, 44],⟨areaIndex (1,5,7),false,(622001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[58, 80, 91, 103, 7, 6, 42],⟨areaIndex (2,5,7),false,(466377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[59, 81, 92, 104, 17, 89, 67],⟨areaIndex (3,4,7),true,(200991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[60, 82, 93, 105, 17, 89, 67],⟨areaIndex (3,5,7),true,(8899/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[61, 83, 94, 106, 17, 84],⟨areaIndex (5,7,9),true,(43137/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[61, 76, 101, 26, 34, 78, 70],⟨areaIndex (3,8,9),true,(25849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[61, 39, 96, 41, 104, 15, 0],⟨areaIndex (3,7,8),true,(3399/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[61, 38, 103, 105, 46, 91, 88],⟨areaIndex (1,8,9),true,(71507/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(71507/200000)⟩, ⟨areaIndex (3,7,8),true,(3399/25000)⟩, ⟨areaIndex (3,8,9),true,(25849/250000)⟩,
   ⟨areaIndex (5,7,9),true,(43137/250000)⟩, ⟨areaIndex (3,5,7),true,(8899/31250)⟩, ⟨areaIndex (3,4,7),true,(200991/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(466377/1000000)⟩, ⟨areaIndex (1,5,7),false,(622001/1000000)⟩, ⟨areaIndex (1,4,7),false,(109179/200000)⟩,
   ⟨areaIndex (0,5,7),false,(15981/31250)⟩, ⟨areaIndex (0,2,7),false,(375289/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[62, 39, 104, 106, 98, 71, 36],⟨areaIndex (7,8,9),true,(52721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[62, 28, 102, 107, 111, 94, 19],⟨areaIndex (1,7,8),true,(144921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[11, 71, 101, 103, 105, 40, 38],⟨areaIndex (4,8,9),true,(42939/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[61, 86, 96, 29, 112, 32, 109],⟨areaIndex (0,7,8),true,(10281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[62, 87, 97, 30, 95, 84, 78],⟨areaIndex (4,5,7),true,(5629/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[62, 84, 95, 39, 63, 16],⟨areaIndex (2,3,8),false,(286899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[14, 30, 4, 96, 117, 111, 108],⟨areaIndex (0,5,8),true,(124687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[60, 4, 7, 97, 98, 95],⟨areaIndex (1,5,8),true,(151003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[15, 77, 6, 0, 100, 80, 79],⟨areaIndex (3,8,9),true,(4129/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[16, 78, 7, 1, 98, 47, 45],⟨areaIndex (4,8,9),true,(53197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[22, 14, 26, 93, 30, 23],⟨areaIndex (1,2,7),true,(63571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[23, 15, 27, 94, 92, 87],⟨areaIndex (2,7,9),true,(103123/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(103123/1000000)⟩, ⟨areaIndex (1,2,7),true,(63571/500000)⟩, ⟨areaIndex (4,8,9),true,(53197/250000)⟩,
   ⟨areaIndex (3,8,9),true,(4129/31250)⟩, ⟨areaIndex (1,5,8),true,(151003/1000000)⟩, ⟨areaIndex (0,5,8),true,(124687/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(286899/500000)⟩, ⟨areaIndex (4,5,7),true,(5629/40000)⟩, ⟨areaIndex (0,7,8),true,(10281/100000)⟩,
   ⟨areaIndex (4,8,9),true,(42939/250000)⟩, ⟨areaIndex (1,7,8),true,(144921/1000000)⟩, ⟨areaIndex (7,8,9),true,(52721/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[18, 81, 45, 89, 97, 86, 17],⟨areaIndex (3,4,8),true,(183583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[19, 82, 46, 90, 89, 16],⟨areaIndex (5,8,9),true,(172797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[63, 17, 2, 30, 128, 125, 61],⟨areaIndex (0,1,7),true,(192147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[64, 1, 30, 92, 129, 126, 62],⟨areaIndex (0,1,8),true,(122579/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[40, 15],⟨areaIndex (1,4,9),true,(712139/1000000)⟩⟩, .regular ⟨.polynomial 38,[86, 16],⟨areaIndex (1,5,9),true,(176323/250000)⟩⟩,
   .regular ⟨.polynomial 39,[87, 17],⟨areaIndex (2,5,9),true,(176323/250000)⟩⟩, .regular ⟨.polynomial 0,[4, 117, 106],⟨areaIndex (0,1,9),true,(378147/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 16, 89],⟨areaIndex (0,5,7),true,(320497/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 52, 7],⟨areaIndex (0,5,9),true,(209097/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 115, 105],⟨areaIndex (1,2,3),true,(156571/500000)⟩⟩, .regular ⟨.polynomial 43,[106, 56, 24],⟨areaIndex (2,3,8),true,(35469/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(35469/100000)⟩, ⟨areaIndex (1,2,3),true,(156571/500000)⟩, ⟨areaIndex (0,5,9),true,(209097/500000)⟩,
   ⟨areaIndex (0,5,7),true,(320497/1000000)⟩, ⟨areaIndex (0,1,9),true,(378147/1000000)⟩, ⟨areaIndex (2,5,9),true,(176323/250000)⟩,
   ⟨areaIndex (1,5,9),true,(176323/250000)⟩, ⟨areaIndex (1,4,9),true,(712139/1000000)⟩, ⟨areaIndex (0,1,8),true,(122579/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(192147/1000000)⟩, ⟨areaIndex (5,8,9),true,(172797/1000000)⟩, ⟨areaIndex (3,4,8),true,(183583/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[115, 24, 114, 6, 77],⟨areaIndex (1,5,8),true,(76123/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 41, 38, 108, 37],⟨areaIndex (1,2,7),true,(3421/25000)⟩⟩,
   .regular ⟨.polynomial 6,[109, 7, 107, 42, 38],⟨areaIndex (2,7,9),true,(104281/1000000)⟩⟩, .regular ⟨.polynomial 44,[138, 8, 5, 40, 79],⟨areaIndex (0,2,5),true,(24441/125000)⟩⟩,
   .regular ⟨.polynomial 9,[108, 100, 9, 102, 40],⟨areaIndex (4,5,9),true,(115867/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 2, 127, 10, 92],⟨areaIndex (5,7,9),true,(37721/200000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 136, 109, 143, 120, 138, 92],⟨areaIndex (1,2,8),true,(184131/1000000)⟩⟩, .regular ⟨.polynomial 14,[47, 137, 100, 139, 108, 63, 92],⟨areaIndex (2,7,8),true,(26813/200000)⟩⟩,
   .regular ⟨.polynomial 15,[126, 130, 104, 17, 124, 11, 84],⟨areaIndex (0,3,7),true,(201147/1000000)⟩⟩, .regular ⟨.polynomial 16,[106, 17, 16, 139, 125, 137, 89],⟨areaIndex (0,8,9),true,(12501/100000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 0, 2, 14, 3, 132, 97],⟨areaIndex (1,7,8),true,(146679/1000000)⟩⟩, .regular ⟨.polynomial 18,[143, 125, 11, 147, 141, 54, 91],⟨areaIndex (0,2,8),true,(20187/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(20187/125000)⟩, ⟨areaIndex (1,7,8),true,(146679/1000000)⟩, ⟨areaIndex (0,8,9),true,(12501/100000)⟩,
   ⟨areaIndex (0,3,7),true,(201147/1000000)⟩, ⟨areaIndex (2,7,8),true,(26813/200000)⟩, ⟨areaIndex (1,2,8),true,(184131/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(37721/200000)⟩, ⟨areaIndex (4,5,9),true,(115867/1000000)⟩, ⟨areaIndex (0,2,5),true,(24441/125000)⟩,
   ⟨areaIndex (2,7,9),true,(104281/1000000)⟩, ⟨areaIndex (1,2,7),true,(3421/25000)⟩, ⟨areaIndex (1,5,8),true,(76123/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[105, 19, 35, 127, 6, 126, 44],⟨areaIndex (5,8,9),true,(93779/500000)⟩⟩, .regular ⟨.polynomial 46,[124, 9, 135, 50, 17, 53, 86],⟨areaIndex (0,1,7),true,(204889/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[149, 11, 16, 12, 18, 54, 90],⟨areaIndex (0,2,7),true,(195587/1000000)⟩⟩, .regular ⟨.polynomial 48,[150, 29, 17, 129, 19, 109, 91],⟨areaIndex (0,4,8),true,(3973/40000)⟩⟩,
   .regular ⟨.polynomial 49,[130, 10, 40, 35, 23, 109, 47],⟨areaIndex (4,8,9),true,(215567/1000000)⟩⟩, .regular ⟨.polynomial 20,[149, 110, 124, 34, 8, 118, 51],⟨areaIndex (3,5,8),true,(207817/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[136, 41, 114, 7, 134, 111, 94],⟨areaIndex (3,7,8),true,(34389/250000)⟩⟩, .regular ⟨.polynomial 23,[134, 42, 14, 8, 26, 112, 95],⟨areaIndex (4,7,8),true,(21557/200000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 142, 131],⟨areaIndex (0,1,9),true,(390889/1000000)⟩⟩, .regular ⟨.polynomial 24,[151, 5, 32],⟨areaIndex (0,3,4),true,(93977/250000)⟩⟩,
   .regular ⟨.polynomial 25,[152, 39, 4],⟨areaIndex (0,3,5),true,(13297/31250)⟩⟩, .regular ⟨.polynomial 51,[7, 13, 6],⟨areaIndex (0,4,9),true,(219951/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(219951/500000)⟩, ⟨areaIndex (0,3,5),true,(13297/31250)⟩, ⟨areaIndex (0,3,4),true,(93977/250000)⟩,
   ⟨areaIndex (0,1,9),true,(390889/1000000)⟩, ⟨areaIndex (4,7,8),true,(21557/200000)⟩, ⟨areaIndex (3,7,8),true,(34389/250000)⟩,
   ⟨areaIndex (3,5,8),true,(207817/1000000)⟩, ⟨areaIndex (4,8,9),true,(215567/1000000)⟩, ⟨areaIndex (0,4,8),true,(3973/40000)⟩,
   ⟨areaIndex (0,2,7),true,(195587/1000000)⟩, ⟨areaIndex (0,1,7),true,(204889/1000000)⟩, ⟨areaIndex (5,8,9),true,(93779/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[41, 14, 11],⟨areaIndex (0,5,9),true,(87451/200000)⟩⟩, .regular ⟨.polynomial 27,[23, 142, 132],⟨areaIndex (1,2,3),true,(8071/25000)⟩⟩,
   .regular ⟨.polynomial 29,[25, 15, 119],⟨areaIndex (1,5,7),true,(15677/40000)⟩⟩, .regular ⟨.polynomial 30,[134, 19, 8],⟨areaIndex (2,3,8),true,(364621/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[129, 20, 121],⟨areaIndex (2,5,7),true,(64013/200000)⟩⟩, .regular ⟨.polynomial 32,[21, 26, 52],⟨areaIndex (2,8,9),true,(85947/250000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(8071/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[120, 142, 153, 17, 27, 0, 104],⟨areaIndex (2,5,7),false,(450609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[121, 143, 154, 18, 10, 151, 129],⟨areaIndex (3,4,7),true,(207077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[122, 144, 155, 19, 10, 151, 129],⟨areaIndex (3,5,7),true,(58667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[123, 145, 156, 20, 10, 41],⟨areaIndex (4,7,9),true,(37519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[122, 32, 157, 20, 165, 7, 50],⟨areaIndex (3,7,8),true,(29969/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(29969/200000)⟩, ⟨areaIndex (4,7,9),true,(37519/200000)⟩, ⟨areaIndex (3,5,7),true,(58667/200000)⟩,
   ⟨areaIndex (3,4,7),true,(207077/1000000)⟩, ⟨areaIndex (2,5,7),false,(450609/1000000)⟩, ⟨areaIndex (1,2,5),true,(8071/25000)⟩,
   ⟨areaIndex (2,8,9),true,(85947/250000)⟩, ⟨areaIndex (2,5,7),true,(64013/200000)⟩, ⟨areaIndex (2,3,8),true,(364621/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(15677/40000)⟩, ⟨areaIndex (1,2,3),true,(8071/25000)⟩, ⟨areaIndex (0,5,9),true,(87451/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[123, 33, 158, 21, 11, 41],⟨areaIndex (5,7,9),true,(96019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[123, 48, 21, 167, 16, 153, 44],⟨areaIndex (1,8,9),true,(188527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[124, 49, 22, 168, 160, 133, 3],⟨areaIndex (7,8,9),true,(53591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[124, 21, 56, 169, 25, 156, 12],⟨areaIndex (1,7,8),true,(6639/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[122, 147, 157, 38, 48, 28, 170],⟨areaIndex (0,7,8),true,(110363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[73, 21, 1, 155, 176, 170, 44],⟨areaIndex (0,5,8),true,(32939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[119, 25, 4, 156, 157, 48],⟨areaIndex (1,5,8),true,(78161/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[74, 136, 3, 0, 159, 139, 138],⟨areaIndex (3,8,9),true,(33443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[75, 137, 4, 1, 51, 39, 9],⟨areaIndex (4,8,9),true,(111523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[81, 11, 16, 152, 19, 14],⟨areaIndex (1,2,7),true,(147027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[82, 12, 17, 153, 151, 51],⟨areaIndex (2,7,9),true,(21027/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 140, 39, 148, 156, 145, 14],⟨areaIndex (3,4,8),true,(23501/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(23501/125000)⟩, ⟨areaIndex (2,7,9),true,(21027/200000)⟩, ⟨areaIndex (1,2,7),true,(147027/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(111523/500000)⟩, ⟨areaIndex (3,8,9),true,(33443/250000)⟩, ⟨areaIndex (1,5,8),true,(78161/500000)⟩,
   ⟨areaIndex (0,5,8),true,(32939/250000)⟩, ⟨areaIndex (0,7,8),true,(110363/1000000)⟩, ⟨areaIndex (1,7,8),true,(6639/40000)⟩,
   ⟨areaIndex (7,8,9),true,(53591/500000)⟩, ⟨areaIndex (1,8,9),true,(188527/500000)⟩, ⟨areaIndex (5,7,9),true,(96019/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 141, 40, 149, 156, 14],⟨areaIndex (3,5,8),true,(216267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[122, 12, 2, 20, 187, 184, 28],⟨areaIndex (0,1,7),true,(213169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[123, 37, 20, 151, 188, 185, 29],⟨areaIndex (0,1,8),true,(127917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[124, 38, 21, 152, 20, 57],⟨areaIndex (1,5,8),true,(39747/250000)⟩⟩,
   .regular ⟨.polynomial 37,[32, 13],⟨areaIndex (1,4,9),true,(721817/1000000)⟩⟩, .regular ⟨.polynomial 39,[146, 14],⟨areaIndex (2,5,9),true,(88379/125000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 176, 165],⟨areaIndex (0,1,9),true,(399169/1000000)⟩⟩, .regular ⟨.polynomial 52,[39, 45, 10],⟨areaIndex (0,4,9),true,(447381/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 15, 149],⟨areaIndex (0,5,7),true,(335119/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 47, 44],⟨areaIndex (0,5,9),true,(111081/250000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 175, 165],⟨areaIndex (1,2,3),true,(333027/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 21, 46],⟨areaIndex (1,5,9),true,(1809/2500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(1809/2500)⟩, ⟨areaIndex (1,2,3),true,(333027/1000000)⟩, ⟨areaIndex (0,5,9),true,(111081/250000)⟩,
   ⟨areaIndex (0,5,7),true,(335119/1000000)⟩, ⟨areaIndex (0,4,9),true,(447381/1000000)⟩, ⟨areaIndex (0,1,9),true,(399169/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(88379/125000)⟩, ⟨areaIndex (1,4,9),true,(721817/1000000)⟩, ⟨areaIndex (1,5,8),true,(39747/250000)⟩,
   ⟨areaIndex (0,1,8),true,(127917/1000000)⟩, ⟨areaIndex (0,1,7),true,(213169/1000000)⟩, ⟨areaIndex (3,5,8),true,(216267/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[1, 31, 29, 167, 96],⟨areaIndex (1,2,7),true,(75311/500000)⟩⟩, .regular ⟨.polynomial 6,[168, 7, 166, 32, 97],⟨areaIndex (2,7,9),true,(52657/500000)⟩⟩,
   .regular ⟨.polynomial 54,[197, 33, 5, 31, 93],⟨areaIndex (0,2,5),true,(221793/1000000)⟩⟩, .regular ⟨.polynomial 55,[32, 50, 3, 164, 136],⟨areaIndex (1,5,8),true,(80567/500000)⟩⟩,
   .regular ⟨.polynomial 9,[168, 160, 10, 162, 100],⟨areaIndex (4,5,9),true,(58023/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 162, 9, 181, 142],⟨areaIndex (0,3,9),true,(11971/62500)⟩⟩,
   .regular ⟨.polynomial 45,[8, 4, 188, 12, 153],⟨areaIndex (5,7,9),true,(194383/1000000)⟩⟩, .regular ⟨.polynomial 14,[38, 197, 160, 199, 168, 58, 152],⟨areaIndex (2,7,8),true,(27491/200000)⟩⟩,
   .regular ⟨.polynomial 15,[186, 190, 164, 18, 184, 11, 144],⟨areaIndex (0,3,7),true,(104307/500000)⟩⟩, .regular ⟨.polynomial 56,[10, 27, 177, 18, 38, 199, 148],⟨areaIndex (0,2,8),true,(86277/500000)⟩⟩,
   .regular ⟨.polynomial 16,[167, 19, 17, 200, 186, 54, 150],⟨areaIndex (0,8,9),true,(5153/40000)⟩⟩, .regular ⟨.polynomial 57,[179, 193, 42, 5, 178, 13, 158],⟨areaIndex (3,5,7),true,(298443/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(298443/1000000)⟩, ⟨areaIndex (0,8,9),true,(5153/40000)⟩, ⟨areaIndex (0,2,8),true,(86277/500000)⟩,
   ⟨areaIndex (0,3,7),true,(104307/500000)⟩, ⟨areaIndex (2,7,8),true,(27491/200000)⟩, ⟨areaIndex (5,7,9),true,(194383/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(11971/62500)⟩, ⟨areaIndex (4,5,9),true,(58023/500000)⟩, ⟨areaIndex (1,5,8),true,(80567/500000)⟩,
   ⟨areaIndex (0,2,5),true,(221793/1000000)⟩, ⟨areaIndex (2,7,9),true,(52657/500000)⟩, ⟨areaIndex (1,2,7),true,(75311/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[165, 19, 33, 187, 5, 186, 104],⟨areaIndex (5,8,9),true,(95377/500000)⟩⟩, .regular ⟨.polynomial 46,[184, 10, 195, 42, 18, 44, 146],⟨areaIndex (0,1,7),true,(44973/200000)⟩⟩,
   .regular ⟨.polynomial 47,[209, 12, 16, 13, 19, 45, 150],⟨areaIndex (0,2,7),true,(216411/1000000)⟩⟩, .regular ⟨.polynomial 58,[211, 31, 22, 205, 20, 27, 159],⟨areaIndex (1,3,8),true,(14903/62500)⟩⟩,
   .regular ⟨.polynomial 48,[211, 31, 18, 190, 21, 170, 152],⟨areaIndex (0,4,8),true,(6561/62500)⟩⟩, .regular ⟨.polynomial 23,[192, 38, 12, 37, 24, 170, 153],⟨areaIndex (4,7,8),true,(5573/50000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 200, 189],⟨areaIndex (0,1,9),true,(82173/200000)⟩⟩, .regular ⟨.polynomial 59,[4, 10, 186],⟨areaIndex (0,2,3),true,(20721/40000)⟩⟩,
   .regular ⟨.polynomial 24,[210, 3, 32],⟨areaIndex (0,3,4),true,(6031/15625)⟩⟩, .regular ⟨.polynomial 51,[4, 10, 36],⟨areaIndex (0,4,9),true,(456847/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 199, 189],⟨areaIndex (1,2,3),true,(168311/500000)⟩⟩, .regular ⟨.polynomial 60,[7, 197, 35],⟨areaIndex (1,3,4),true,(16233/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(16233/31250)⟩, ⟨areaIndex (1,2,3),true,(168311/500000)⟩, ⟨areaIndex (0,4,9),true,(456847/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(6031/15625)⟩, ⟨areaIndex (0,2,3),true,(20721/40000)⟩, ⟨areaIndex (0,1,9),true,(82173/200000)⟩,
   ⟨areaIndex (4,7,8),true,(5573/50000)⟩, ⟨areaIndex (0,4,8),true,(6561/62500)⟩, ⟨areaIndex (1,3,8),true,(14903/62500)⟩,
   ⟨areaIndex (0,2,7),true,(216411/1000000)⟩, ⟨areaIndex (0,1,7),true,(44973/200000)⟩, ⟨areaIndex (5,8,9),true,(95377/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[20, 44, 177],⟨areaIndex (1,5,7),true,(420109/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 47, 12],⟨areaIndex (1,5,9),true,(364471/500000)⟩⟩,
   .regular ⟨.polynomial 30,[193, 18, 50],⟨areaIndex (2,3,8),true,(3803/10000)⟩⟩, .regular ⟨.polynomial 31,[188, 19, 180],⟨areaIndex (2,5,7),true,(64691/200000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 26, 49],⟨areaIndex (2,8,9),true,(349951/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(168311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[179, 201, 212, 16, 27, 0, 163],⟨areaIndex (2,5,7),false,(55511/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[180, 202, 213, 17, 10, 7, 188],⟨areaIndex (3,4,7),true,(210151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[181, 203, 214, 18, 10, 39],⟨areaIndex (4,7,9),true,(19193/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[180, 31, 215, 18, 223, 6, 49],⟨areaIndex (3,7,8),true,(77193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[180, 46, 17, 224, 15, 210, 41],⟨areaIndex (1,8,9),true,(385357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[181, 47, 18, 225, 217, 190, 2],⟨areaIndex (7,8,9),true,(13479/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(13479/125000)⟩, ⟨areaIndex (1,8,9),true,(385357/1000000)⟩, ⟨areaIndex (3,7,8),true,(77193/500000)⟩,
   ⟨areaIndex (4,7,9),true,(19193/100000)⟩, ⟨areaIndex (3,4,7),true,(210151/1000000)⟩, ⟨areaIndex (2,5,7),false,(55511/125000)⟩,
   ⟨areaIndex (1,2,5),true,(168311/500000)⟩, ⟨areaIndex (2,8,9),true,(349951/1000000)⟩, ⟨areaIndex (2,5,7),true,(64691/200000)⟩,
   ⟨areaIndex (2,3,8),true,(3803/10000)⟩, ⟨areaIndex (1,5,9),true,(364471/500000)⟩, ⟨areaIndex (1,5,7),true,(420109/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[181, 47, 54, 226, 22, 213, 11],⟨areaIndex (1,7,8),true,(5539/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[179, 204, 214, 36, 46, 27, 227],⟨areaIndex (0,7,8),true,(56633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[130, 20, 1, 212, 233, 227, 41],⟨areaIndex (0,5,8),true,(134247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[130, 192, 2, 35, 215, 195, 194],⟨areaIndex (3,8,9),true,(33663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[131, 193, 3, 36, 47, 35, 7],⟨areaIndex (4,8,9),true,(226277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[137, 29, 13, 208, 18, 11],⟨areaIndex (1,2,7),true,(77281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[120, 8, 34, 209, 206, 200, 196],⟨areaIndex (4,5,7),true,(28609/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 196, 35, 204, 212, 201, 11],⟨areaIndex (3,4,8),true,(190047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 197, 36, 205, 212, 32],⟨areaIndex (3,5,8),true,(220513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[178, 32, 16, 206, 243, 240, 26],⟨areaIndex (0,1,8),true,(65129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[179, 33, 17, 207, 16, 20],⟨areaIndex (1,5,8),true,(83187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[180, 34, 18, 208, 143, 212],⟨areaIndex (2,3,8),false,(285861/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(285861/500000)⟩, ⟨areaIndex (1,5,8),true,(83187/500000)⟩, ⟨areaIndex (0,1,8),true,(65129/500000)⟩,
   ⟨areaIndex (3,5,8),true,(220513/1000000)⟩, ⟨areaIndex (3,4,8),true,(190047/1000000)⟩, ⟨areaIndex (4,5,7),true,(28609/200000)⟩,
   ⟨areaIndex (1,2,7),true,(77281/500000)⟩, ⟨areaIndex (4,8,9),true,(226277/1000000)⟩, ⟨areaIndex (3,8,9),true,(33663/250000)⟩,
   ⟨areaIndex (0,5,8),true,(134247/1000000)⟩, ⟨areaIndex (0,7,8),true,(56633/500000)⟩, ⟨areaIndex (1,7,8),true,(5539/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[30, 12],⟨areaIndex (1,4,9),true,(363071/500000)⟩⟩, .regular ⟨.polynomial 39,[202, 13],⟨areaIndex (2,5,9),true,(353841/500000)⟩⟩,
   .regular ⟨.polynomial 52,[33, 39, 9],⟨areaIndex (0,4,9),true,(230039/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 13, 204],⟨areaIndex (0,5,7),true,(340513/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 41, 39],⟨areaIndex (0,5,9),true,(226913/500000)⟩⟩, .regular ⟨.polynomial 42,[11, 230, 220],⟨areaIndex (1,2,3),true,(170281/500000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 19, 41],⟨areaIndex (1,5,9),true,(148497/200000)⟩⟩, .regular ⟨.polynomial 5,[1, 27, 25, 222, 151],⟨areaIndex (1,2,7),true,(155967/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[223, 6, 221, 28, 152],⟨areaIndex (2,7,9),true,(1652/15625)⟩⟩, .regular ⟨.polynomial 54,[252, 29, 5, 27, 148],⟨areaIndex (0,2,5),true,(46529/200000)⟩⟩,
   .regular ⟨.polynomial 55,[28, 45, 3, 219, 191],⟨areaIndex (1,5,8),true,(83981/500000)⟩⟩, .regular ⟨.polynomial 9,[223, 215, 9, 217, 155],⟨areaIndex (4,5,9),true,(7257/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(7257/62500)⟩, ⟨areaIndex (1,5,8),true,(83981/500000)⟩, ⟨areaIndex (0,2,5),true,(46529/200000)⟩,
   ⟨areaIndex (2,7,9),true,(1652/15625)⟩, ⟨areaIndex (1,2,7),true,(155967/1000000)⟩, ⟨areaIndex (1,5,9),true,(148497/200000)⟩,
   ⟨areaIndex (1,2,3),true,(170281/500000)⟩, ⟨areaIndex (0,5,9),true,(226913/500000)⟩, ⟨areaIndex (0,5,7),true,(340513/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(230039/500000)⟩, ⟨areaIndex (2,5,9),true,(353841/500000)⟩, ⟨areaIndex (1,4,9),true,(363071/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[41, 217, 9, 236, 197],⟨areaIndex (0,3,9),true,(49253/250000)⟩⟩, .regular ⟨.polynomial 45,[8, 4, 243, 11, 208],⟨areaIndex (5,7,9),true,(9827/50000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 252, 215, 42, 223, 53, 207],⟨areaIndex (2,7,8),true,(27919/200000)⟩⟩, .regular ⟨.polynomial 15,[241, 245, 219, 49, 239, 11, 199],⟨areaIndex (0,3,7),true,(5299/25000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 25, 232, 18, 34, 254, 203],⟨areaIndex (0,2,8),true,(5547/31250)⟩⟩, .regular ⟨.polynomial 16,[222, 19, 16, 255, 241, 48, 205],⟨areaIndex (0,8,9),true,(131477/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[234, 248, 38, 5, 233, 13, 213],⟨areaIndex (3,5,7),true,(6083/20000)⟩⟩, .regular ⟨.polynomial 19,[220, 18, 31, 242, 5, 241, 159],⟨areaIndex (5,8,9),true,(48017/250000)⟩⟩,
   .regular ⟨.polynomial 46,[239, 10, 250, 38, 49, 40, 201],⟨areaIndex (0,1,7),true,(117113/500000)⟩⟩, .regular ⟨.polynomial 47,[264, 12, 16, 13, 50, 41, 205],⟨areaIndex (0,2,7),true,(22597/100000)⟩⟩,
   .regular ⟨.polynomial 62,[265, 30, 15, 260, 51, 25, 213],⟨areaIndex (1,3,8),true,(24611/100000)⟩⟩, .regular ⟨.polynomial 48,[266, 30, 18, 245, 52, 225, 207],⟨areaIndex (0,4,8),true,(5369/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(5369/50000)⟩, ⟨areaIndex (1,3,8),true,(24611/100000)⟩, ⟨areaIndex (0,2,7),true,(22597/100000)⟩,
   ⟨areaIndex (0,1,7),true,(117113/500000)⟩, ⟨areaIndex (5,8,9),true,(48017/250000)⟩, ⟨areaIndex (3,5,7),true,(6083/20000)⟩,
   ⟨areaIndex (0,8,9),true,(131477/1000000)⟩, ⟨areaIndex (0,2,8),true,(5547/31250)⟩, ⟨areaIndex (0,3,7),true,(5299/25000)⟩,
   ⟨areaIndex (2,7,8),true,(27919/200000)⟩, ⟨areaIndex (5,7,9),true,(9827/50000)⟩, ⟨areaIndex (0,3,9),true,(49253/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[246, 10, 37, 29, 23, 225, 163],⟨areaIndex (4,8,9),true,(226579/1000000)⟩⟩, .regular ⟨.polynomial 23,[248, 37, 13, 36, 24, 226, 209],⟨areaIndex (4,7,8),true,(28351/250000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 256, 245],⟨areaIndex (0,1,9),true,(210113/500000)⟩⟩, .regular ⟨.polynomial 59,[5, 11, 242],⟨areaIndex (0,2,3),true,(53093/100000)⟩⟩,
   .regular ⟨.polynomial 24,[266, 4, 32],⟨areaIndex (0,3,4),true,(390427/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 11, 4],⟨areaIndex (0,4,9),true,(116359/250000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 255, 245],⟨areaIndex (1,2,3),true,(341967/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 253, 35],⟨areaIndex (1,3,4),true,(529157/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 43, 233],⟨areaIndex (1,5,7),true,(43821/100000)⟩⟩, .regular ⟨.polynomial 61,[22, 46, 13],⟨areaIndex (1,5,9),true,(745387/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[249, 19, 48],⟨areaIndex (2,3,8),true,(386981/1000000)⟩⟩, .regular ⟨.polynomial 31,[244, 20, 236],⟨areaIndex (2,5,7),true,(65119/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(65119/200000)⟩, ⟨areaIndex (2,3,8),true,(386981/1000000)⟩, ⟨areaIndex (1,5,9),true,(745387/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(43821/100000)⟩, ⟨areaIndex (1,3,4),true,(529157/1000000)⟩, ⟨areaIndex (1,2,3),true,(341967/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(116359/250000)⟩, ⟨areaIndex (0,3,4),true,(390427/1000000)⟩, ⟨areaIndex (0,2,3),true,(53093/100000)⟩,
   ⟨areaIndex (0,1,9),true,(210113/500000)⟩, ⟨areaIndex (4,7,8),true,(28351/250000)⟩, ⟨areaIndex (4,8,9),true,(226579/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[21, 27, 48],⟨areaIndex (2,8,9),true,(70631/200000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(341967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[235, 257, 268, 17, 28, 0, 219],⟨areaIndex (2,5,7),false,(8829/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[236, 258, 269, 18, 10, 7, 244],⟨areaIndex (3,4,7),true,(106227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[237, 259, 270, 19, 10, 39],⟨areaIndex (4,7,9),true,(194033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[236, 32, 271, 19, 279, 6, 49],⟨areaIndex (3,7,8),true,(6259/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[236, 46, 18, 280, 15, 266, 41],⟨areaIndex (1,8,9),true,(389307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[237, 47, 19, 281, 273, 246, 2],⟨areaIndex (7,8,9),true,(108147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[237, 47, 53, 282, 23, 269, 11],⟨areaIndex (1,7,8),true,(91703/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[235, 260, 270, 37, 47, 28, 283],⟨areaIndex (0,7,8),true,(114557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[186, 20, 1, 268, 289, 283, 42],⟨areaIndex (0,5,8),true,(67583/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[186, 248, 2, 36, 271, 251, 250],⟨areaIndex (3,8,9),true,(135133/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(135133/1000000)⟩, ⟨areaIndex (0,5,8),true,(67583/500000)⟩, ⟨areaIndex (0,7,8),true,(114557/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(91703/500000)⟩, ⟨areaIndex (7,8,9),true,(108147/1000000)⟩, ⟨areaIndex (1,8,9),true,(389307/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(6259/40000)⟩, ⟨areaIndex (4,7,9),true,(194033/1000000)⟩, ⟨areaIndex (3,4,7),true,(106227/500000)⟩,
   ⟨areaIndex (2,5,7),false,(8829/20000)⟩, ⟨areaIndex (1,2,5),true,(341967/1000000)⟩, ⟨areaIndex (2,8,9),true,(70631/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[187, 249, 3, 37, 47, 36, 7],⟨areaIndex (4,8,9),true,(228363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[193, 30, 13, 264, 18, 11],⟨areaIndex (1,2,7),true,(157823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[50, 8, 35, 265, 262, 256, 252],⟨areaIndex (4,5,7),true,(71953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 252, 36, 260, 268, 257, 11],⟨areaIndex (3,4,8),true,(23889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[233, 32, 15, 261, 298, 295, 25],⟨areaIndex (0,1,8),true,(26271/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[234, 33, 16, 262, 15, 19],⟨areaIndex (1,5,8),true,(170153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[235, 34, 17, 263, 198, 267],⟨areaIndex (2,3,8),false,(28511/50000)⟩⟩, .regular ⟨.polynomial 37,[29, 11],⟨areaIndex (1,4,9),true,(728401/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 257],⟨areaIndex (2,3,5),true,(30253/40000)⟩⟩, .regular ⟨.polynomial 39,[258, 13],⟨areaIndex (2,5,9),true,(707997/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[34, 40, 9],⟨areaIndex (0,4,9),true,(23361/50000)⟩⟩, .regular ⟨.polynomial 40,[12, 13, 260],⟨areaIndex (0,5,7),true,(342723/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(342723/1000000)⟩, ⟨areaIndex (0,4,9),true,(23361/50000)⟩, ⟨areaIndex (2,5,9),true,(707997/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(30253/40000)⟩, ⟨areaIndex (1,4,9),true,(728401/1000000)⟩, ⟨areaIndex (2,3,8),false,(28511/50000)⟩,
   ⟨areaIndex (1,5,8),true,(170153/1000000)⟩, ⟨areaIndex (0,1,8),true,(26271/200000)⟩, ⟨areaIndex (3,4,8),true,(23889/125000)⟩,
   ⟨areaIndex (4,5,7),true,(71953/500000)⟩, ⟨areaIndex (1,2,7),true,(157823/1000000)⟩, ⟨areaIndex (4,8,9),true,(228363/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[13, 42, 40],⟨areaIndex (0,5,9),true,(458711/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 286, 276],⟨areaIndex (1,2,3),true,(343823/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 19, 42],⟨areaIndex (1,5,9),true,(93941/125000)⟩⟩, .regular ⟨.polynomial 64,[306, 7, 36, 286, 247],⟨areaIndex (0,1,4),true,(9389/62500)⟩⟩,
   .regular ⟨.polynomial 5,[2, 28, 26, 279, 208],⟨areaIndex (1,2,7),true,(158489/1000000)⟩⟩, .regular ⟨.polynomial 6,[280, 7, 278, 29, 209],⟨areaIndex (2,7,9),true,(5299/50000)⟩⟩,
   .regular ⟨.polynomial 54,[309, 30, 6, 28, 205],⟨areaIndex (0,2,5),true,(118553/500000)⟩⟩, .regular ⟨.polynomial 55,[29, 47, 4, 276, 248],⟨areaIndex (1,5,8),true,(170873/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[280, 272, 10, 274, 212],⟨areaIndex (4,5,9),true,(23229/200000)⟩⟩, .regular ⟨.polynomial 65,[12, 270, 278, 50, 30],⟨areaIndex (3,5,8),true,(223409/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 275, 11, 294, 255],⟨areaIndex (0,3,9),true,(200399/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 5, 301, 13, 266],⟨areaIndex (5,7,9),true,(98841/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(98841/500000)⟩, ⟨areaIndex (0,3,9),true,(200399/1000000)⟩, ⟨areaIndex (3,5,8),true,(223409/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(23229/200000)⟩, ⟨areaIndex (1,5,8),true,(170873/1000000)⟩, ⟨areaIndex (0,2,5),true,(118553/500000)⟩,
   ⟨areaIndex (2,7,9),true,(5299/50000)⟩, ⟨areaIndex (1,2,7),true,(158489/1000000)⟩, ⟨areaIndex (0,1,4),true,(9389/62500)⟩,
   ⟨areaIndex (1,5,9),true,(93941/125000)⟩, ⟨areaIndex (1,2,3),true,(343823/1000000)⟩, ⟨areaIndex (0,5,9),true,(458711/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 14,[36, 310, 273, 44, 281, 56, 265],⟨areaIndex (2,7,8),true,(3551/25000)⟩⟩, .regular ⟨.polynomial 15,[299, 303, 277, 52, 297, 13, 257],⟨areaIndex (0,3,7),true,(42803/200000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 27, 17, 21, 36, 312, 261],⟨areaIndex (0,2,8),true,(89923/500000)⟩⟩, .regular ⟨.polynomial 16,[280, 22, 19, 313, 299, 51, 263],⟨areaIndex (0,8,9),true,(132663/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 306, 40, 5, 291, 15, 271],⟨areaIndex (3,5,7),true,(153927/500000)⟩⟩, .regular ⟨.polynomial 19,[278, 21, 33, 300, 5, 299, 217],⟨areaIndex (5,8,9),true,(771/4000)⟩⟩,
   .regular ⟨.polynomial 46,[297, 11, 308, 40, 51, 42, 259],⟨areaIndex (0,1,7),true,(9613/40000)⟩⟩, .regular ⟨.polynomial 47,[322, 13, 18, 14, 52, 43, 263],⟨areaIndex (0,2,7),true,(116091/500000)⟩⟩,
   .regular ⟨.polynomial 62,[323, 32, 17, 318, 53, 10, 271],⟨areaIndex (1,3,8),true,(126033/500000)⟩⟩, .regular ⟨.polynomial 48,[324, 32, 20, 303, 54, 283, 265],⟨areaIndex (0,4,8),true,(27247/250000)⟩⟩,
   .regular ⟨.polynomial 49,[304, 10, 39, 31, 26, 283, 221],⟨areaIndex (4,8,9),true,(45707/200000)⟩⟩, .regular ⟨.polynomial 23,[306, 39, 14, 38, 27, 284, 267],⟨areaIndex (4,7,8),true,(114449/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(114449/1000000)⟩, ⟨areaIndex (4,8,9),true,(45707/200000)⟩, ⟨areaIndex (0,4,8),true,(27247/250000)⟩,
   ⟨areaIndex (1,3,8),true,(126033/500000)⟩, ⟨areaIndex (0,2,7),true,(116091/500000)⟩, ⟨areaIndex (0,1,7),true,(9613/40000)⟩,
   ⟨areaIndex (5,8,9),true,(771/4000)⟩, ⟨areaIndex (3,5,7),true,(153927/500000)⟩, ⟨areaIndex (0,8,9),true,(132663/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(89923/500000)⟩, ⟨areaIndex (0,3,7),true,(42803/200000)⟩, ⟨areaIndex (2,7,8),true,(3551/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 50,[5, 314, 303],⟨areaIndex (0,1,9),true,(17053/40000)⟩⟩, .regular ⟨.polynomial 59,[5, 11, 300],⟨areaIndex (0,2,3),true,(539197/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[324, 4, 34],⟨areaIndex (0,3,4),true,(3931/10000)⟩⟩, .regular ⟨.polynomial 51,[5, 11, 4],⟨areaIndex (0,4,9),true,(235093/500000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 313, 303],⟨areaIndex (1,2,3),true,(344489/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 311, 37],⟨areaIndex (1,3,4),true,(268089/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 45, 291],⟨areaIndex (1,5,7),true,(447279/1000000)⟩⟩, .regular ⟨.polynomial 61,[23, 48, 13],⟨areaIndex (1,5,9),true,(75293/100000)⟩⟩,
   .regular ⟨.polynomial 30,[307, 19, 50],⟨areaIndex (2,3,8),true,(78303/200000)⟩⟩, .regular ⟨.polynomial 31,[302, 20, 294],⟨areaIndex (2,5,7),true,(8201/25000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 28, 50],⟨areaIndex (2,8,9),true,(356167/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(344489/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(344489/1000000)⟩, ⟨areaIndex (2,8,9),true,(356167/1000000)⟩, ⟨areaIndex (2,5,7),true,(8201/25000)⟩,
   ⟨areaIndex (2,3,8),true,(78303/200000)⟩, ⟨areaIndex (1,5,9),true,(75293/100000)⟩, ⟨areaIndex (1,5,7),true,(447279/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(268089/500000)⟩, ⟨areaIndex (1,2,3),true,(344489/1000000)⟩, ⟨areaIndex (0,4,9),true,(235093/500000)⟩,
   ⟨areaIndex (0,3,4),true,(3931/10000)⟩, ⟨areaIndex (0,2,3),true,(539197/1000000)⟩, ⟨areaIndex (0,1,9),true,(17053/40000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[293, 315, 326, 17, 32, 281],⟨areaIndex (1,4,7),false,(545673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[294, 316, 327, 18, 30, 1, 278],⟨areaIndex (2,5,7),false,(440313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[295, 317, 328, 19, 11, 8, 303],⟨areaIndex (3,4,7),true,(214033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[296, 318, 329, 20, 11, 43],⟨areaIndex (4,7,9),true,(97587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[295, 34, 330, 20, 338, 7, 52],⟨areaIndex (3,7,8),true,(157843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[295, 49, 19, 339, 16, 325, 45],⟨areaIndex (1,8,9),true,(391767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[296, 50, 20, 340, 332, 305, 2],⟨areaIndex (7,8,9),true,(54159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[296, 33, 56, 341, 24, 328, 12],⟨areaIndex (1,7,8),true,(23393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[294, 319, 329, 39, 51, 29, 342],⟨areaIndex (0,7,8),true,(23033/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 327, 348, 342, 45],⟨areaIndex (0,5,8),true,(3389/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[245, 307, 2, 38, 16, 312, 7],⟨areaIndex (3,4,8),true,(3008/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[246, 308, 3, 39, 331, 311, 310],⟨areaIndex (3,8,9),true,(5417/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(5417/40000)⟩, ⟨areaIndex (3,4,8),true,(3008/15625)⟩, ⟨areaIndex (0,5,8),true,(3389/25000)⟩,
   ⟨areaIndex (0,7,8),true,(23033/200000)⟩, ⟨areaIndex (1,7,8),true,(23393/125000)⟩, ⟨areaIndex (7,8,9),true,(54159/500000)⟩,
   ⟨areaIndex (1,8,9),true,(391767/1000000)⟩, ⟨areaIndex (3,7,8),true,(157843/1000000)⟩, ⟨areaIndex (4,7,9),true,(97587/500000)⟩,
   ⟨areaIndex (3,4,7),true,(214033/1000000)⟩, ⟨areaIndex (2,5,7),false,(440313/1000000)⟩, ⟨areaIndex (1,4,7),false,(545673/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[247, 309, 4, 40, 52, 39, 8],⟨areaIndex (4,8,9),true,(114699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[253, 32, 15, 324, 20, 13],⟨areaIndex (1,2,7),true,(31983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[55, 9, 37, 325, 322, 316, 312],⟨areaIndex (4,5,7),true,(72243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[292, 33, 16, 320, 357, 354, 26],⟨areaIndex (0,1,8),true,(13207/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[293, 34, 17, 321, 16, 20],⟨areaIndex (1,5,8),true,(21493/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[294, 35, 18, 322, 257, 326],⟨areaIndex (2,3,8),false,(3559/6250)⟩⟩,
   .regular ⟨.polynomial 37,[30, 11],⟨areaIndex (1,4,9),true,(729617/1000000)⟩⟩, .regular ⟨.polynomial 63,[14, 316],⟨areaIndex (2,3,5),true,(757693/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[317, 13],⟨areaIndex (2,5,9),true,(88521/125000)⟩⟩, .regular ⟨.polynomial 52,[35, 41, 8],⟨areaIndex (0,4,9),true,(471049/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 13, 319],⟨areaIndex (0,5,7),true,(13749/40000)⟩⟩, .regular ⟨.polynomial 41,[13, 43, 41],⟨areaIndex (0,5,9),true,(460973/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(460973/1000000)⟩, ⟨areaIndex (0,5,7),true,(13749/40000)⟩, ⟨areaIndex (0,4,9),true,(471049/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(88521/125000)⟩, ⟨areaIndex (2,3,5),true,(757693/1000000)⟩, ⟨areaIndex (1,4,9),true,(729617/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(3559/6250)⟩, ⟨areaIndex (1,5,8),true,(21493/125000)⟩, ⟨areaIndex (0,1,8),true,(13207/100000)⟩,
   ⟨areaIndex (4,5,7),true,(72243/500000)⟩, ⟨areaIndex (1,2,7),true,(31983/200000)⟩, ⟨areaIndex (4,8,9),true,(114699/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 42,[10, 345, 335],⟨areaIndex (1,2,3),true,(69183/200000)⟩⟩, .regular ⟨.polynomial 53,[8, 19, 43],⟨areaIndex (1,5,9),true,(756461/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[365, 7, 37, 345, 306],⟨areaIndex (0,1,4),true,(151483/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 29, 27, 338, 267],⟨areaIndex (1,2,7),true,(160431/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[339, 7, 337, 30, 268],⟨areaIndex (2,7,9),true,(13281/125000)⟩⟩, .regular ⟨.polynomial 54,[368, 31, 6, 29, 264],⟨areaIndex (0,2,5),true,(29927/125000)⟩⟩,
   .regular ⟨.polynomial 55,[30, 48, 4, 335, 307],⟨areaIndex (1,5,8),true,(86179/500000)⟩⟩, .regular ⟨.polynomial 9,[339, 331, 10, 333, 271],⟨areaIndex (4,5,9),true,(58081/500000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 329, 337, 51, 30],⟨areaIndex (3,5,8),true,(225057/1000000)⟩⟩, .regular ⟨.polynomial 10,[44, 334, 11, 353, 314],⟨areaIndex (0,3,9),true,(202333/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 5, 360, 13, 325],⟨areaIndex (5,7,9),true,(198337/1000000)⟩⟩, .regular ⟨.polynomial 14,[37, 369, 332, 45, 340, 57, 324],⟨areaIndex (2,7,8),true,(143737/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(143737/1000000)⟩, ⟨areaIndex (5,7,9),true,(198337/1000000)⟩, ⟨areaIndex (0,3,9),true,(202333/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(225057/1000000)⟩, ⟨areaIndex (4,5,9),true,(58081/500000)⟩, ⟨areaIndex (1,5,8),true,(86179/500000)⟩,
   ⟨areaIndex (0,2,5),true,(29927/125000)⟩, ⟨areaIndex (2,7,9),true,(13281/125000)⟩, ⟨areaIndex (1,2,7),true,(160431/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(151483/1000000)⟩, ⟨areaIndex (1,5,9),true,(756461/1000000)⟩, ⟨areaIndex (1,2,3),true,(69183/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 15,[358, 362, 336, 53, 356, 13, 316],⟨areaIndex (0,3,7),true,(8609/40000)⟩⟩, .regular ⟨.polynomial 56,[12, 27, 17, 21, 37, 371, 320],⟨areaIndex (0,2,8),true,(90619/500000)⟩⟩,
   .regular ⟨.polynomial 16,[339, 22, 19, 372, 358, 52, 322],⟨areaIndex (0,8,9),true,(133421/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 365, 41, 5, 350, 15, 330],⟨areaIndex (3,5,7),true,(310379/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[337, 21, 33, 359, 5, 358, 39],⟨areaIndex (5,8,9),true,(96601/500000)⟩⟩, .regular ⟨.polynomial 46,[356, 11, 367, 41, 52, 43, 318],⟨areaIndex (0,1,7),true,(61177/250000)⟩⟩,
   .regular ⟨.polynomial 47,[381, 13, 18, 14, 53, 44, 322],⟨areaIndex (0,2,7),true,(11837/50000)⟩⟩, .regular ⟨.polynomial 62,[382, 31, 17, 377, 54, 10, 330],⟨areaIndex (1,3,8),true,(255713/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[383, 31, 20, 362, 55, 342, 324],⟨areaIndex (0,4,8),true,(109913/1000000)⟩⟩, .regular ⟨.polynomial 49,[363, 10, 39, 30, 26, 342, 280],⟨areaIndex (4,8,9),true,(229749/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[365, 39, 14, 38, 27, 343, 326],⟨areaIndex (4,7,8),true,(115063/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 373, 362],⟨areaIndex (0,1,9),true,(107677/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(107677/250000)⟩, ⟨areaIndex (4,7,8),true,(115063/1000000)⟩, ⟨areaIndex (4,8,9),true,(229749/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(109913/1000000)⟩, ⟨areaIndex (1,3,8),true,(255713/1000000)⟩, ⟨areaIndex (0,2,7),true,(11837/50000)⟩,
   ⟨areaIndex (0,1,7),true,(61177/250000)⟩, ⟨areaIndex (5,8,9),true,(96601/500000)⟩, ⟨areaIndex (3,5,7),true,(310379/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(133421/1000000)⟩, ⟨areaIndex (0,2,8),true,(90619/500000)⟩, ⟨areaIndex (0,3,7),true,(8609/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 59,[5, 11, 359],⟨areaIndex (0,2,3),true,(108993/200000)⟩⟩, .regular ⟨.polynomial 24,[383, 4, 38],⟨areaIndex (0,3,4),true,(15817/40000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 11, 4],⟨areaIndex (0,4,9),true,(473083/1000000)⟩⟩, .regular ⟨.polynomial 27,[23, 372, 362],⟨areaIndex (1,2,3),true,(346431/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 370, 41],⟨areaIndex (1,3,4),true,(21649/40000)⟩⟩, .regular ⟨.polynomial 29,[22, 45, 350],⟨areaIndex (1,5,7),true,(226251/500000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 48, 13],⟨areaIndex (1,5,9),true,(757327/1000000)⟩⟩, .regular ⟨.polynomial 30,[366, 19, 50],⟨areaIndex (2,3,8),true,(19729/50000)⟩⟩,
   .regular ⟨.polynomial 31,[361, 20, 353],⟨areaIndex (2,5,7),true,(329737/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 28, 50],⟨areaIndex (2,8,9),true,(358303/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(346431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[352, 374, 385, 17, 32, 340],⟨areaIndex (1,4,7),false,(136367/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(136367/250000)⟩, ⟨areaIndex (1,2,5),true,(346431/1000000)⟩, ⟨areaIndex (2,8,9),true,(358303/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(329737/1000000)⟩, ⟨areaIndex (2,3,8),true,(19729/50000)⟩, ⟨areaIndex (1,5,9),true,(757327/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(226251/500000)⟩, ⟨areaIndex (1,3,4),true,(21649/40000)⟩, ⟨areaIndex (1,2,3),true,(346431/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(473083/1000000)⟩, ⟨areaIndex (0,3,4),true,(15817/40000)⟩, ⟨areaIndex (0,2,3),true,(108993/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[353, 375, 386, 18, 30, 1, 337],⟨areaIndex (2,5,7),false,(439621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[354, 376, 387, 19, 11, 8, 362],⟨areaIndex (3,4,7),true,(215233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[355, 377, 388, 20, 11, 43],⟨areaIndex (4,7,9),true,(48961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[354, 34, 389, 20, 397, 7, 51],⟨areaIndex (3,7,8),true,(158787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[354, 53, 19, 398, 16, 384, 45],⟨areaIndex (1,8,9),true,(393643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[355, 54, 20, 399, 391, 364, 2],⟨areaIndex (7,8,9),true,(108419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[355, 33, 56, 400, 24, 387, 12],⟨areaIndex (1,7,8),true,(37919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[353, 378, 388, 39, 51, 29, 401],⟨areaIndex (0,7,8),true,(115539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 386, 407, 401, 45],⟨areaIndex (0,5,8),true,(135747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[304, 366, 2, 38, 16, 371, 7],⟨areaIndex (3,4,8),true,(6059/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[305, 367, 3, 39, 390, 370, 369],⟨areaIndex (3,8,9),true,(135617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[306, 368, 4, 40, 52, 39, 8],⟨areaIndex (4,8,9),true,(57491/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(57491/250000)⟩, ⟨areaIndex (3,8,9),true,(135617/1000000)⟩, ⟨areaIndex (3,4,8),true,(6059/31250)⟩,
   ⟨areaIndex (0,5,8),true,(135747/1000000)⟩, ⟨areaIndex (0,7,8),true,(115539/1000000)⟩, ⟨areaIndex (1,7,8),true,(37919/200000)⟩,
   ⟨areaIndex (7,8,9),true,(108419/1000000)⟩, ⟨areaIndex (1,8,9),true,(393643/1000000)⟩, ⟨areaIndex (3,7,8),true,(158787/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(48961/250000)⟩, ⟨areaIndex (3,4,7),true,(215233/1000000)⟩, ⟨areaIndex (2,5,7),false,(439621/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[312, 32, 15, 383, 20, 13],⟨areaIndex (1,2,7),true,(32293/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[55, 9, 37, 384, 381, 375, 371],⟨areaIndex (4,5,7),true,(28973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[351, 33, 16, 379, 416, 413, 26],⟨areaIndex (0,1,8),true,(16573/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[352, 34, 17, 380, 16, 20],⟨areaIndex (1,5,8),true,(21641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[353, 35, 18, 381, 316, 385],⟨areaIndex (2,3,8),false,(142231/250000)⟩⟩, .regular ⟨.polynomial 37,[30, 11],⟨areaIndex (1,4,9),true,(182583/250000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 375],⟨areaIndex (2,3,5),true,(758637/1000000)⟩⟩, .regular ⟨.polynomial 39,[376, 13],⟨areaIndex (2,5,9),true,(708269/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 41, 8],⟨areaIndex (0,4,9),true,(236649/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 13, 378],⟨areaIndex (0,5,7),true,(172143/500000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 43, 41],⟨areaIndex (0,5,9),true,(46237/100000)⟩⟩, .regular ⟨.polynomial 42,[10, 404, 394],⟨areaIndex (1,2,3),true,(69493/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(69493/200000)⟩, ⟨areaIndex (0,5,9),true,(46237/100000)⟩, ⟨areaIndex (0,5,7),true,(172143/500000)⟩,
   ⟨areaIndex (0,4,9),true,(236649/500000)⟩, ⟨areaIndex (2,5,9),true,(708269/1000000)⟩, ⟨areaIndex (2,3,5),true,(758637/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(182583/250000)⟩, ⟨areaIndex (2,3,8),false,(142231/250000)⟩, ⟨areaIndex (1,5,8),true,(21641/125000)⟩,
   ⟨areaIndex (0,1,8),true,(16573/125000)⟩, ⟨areaIndex (4,5,7),true,(28973/200000)⟩, ⟨areaIndex (1,2,7),true,(32293/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 53,[8, 19, 43],⟨areaIndex (1,5,9),true,(759973/1000000)⟩⟩, .regular ⟨.polynomial 64,[424, 7, 37, 404, 365],⟨areaIndex (0,1,4),true,(38093/250000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 29, 27, 397, 326],⟨areaIndex (1,2,7),true,(161841/1000000)⟩⟩, .regular ⟨.polynomial 6,[398, 7, 396, 30, 327],⟨areaIndex (2,7,9),true,(1663/15625)⟩⟩,
   .regular ⟨.polynomial 54,[427, 31, 6, 29, 323],⟨areaIndex (0,2,5),true,(48211/200000)⟩⟩, .regular ⟨.polynomial 55,[30, 48, 4, 394, 366],⟨areaIndex (1,5,8),true,(173439/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[398, 390, 10, 392, 330],⟨areaIndex (4,5,9),true,(116173/1000000)⟩⟩, .regular ⟨.polynomial 65,[12, 388, 396, 51, 30],⟨areaIndex (3,5,8),true,(45229/200000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 393, 11, 412, 373],⟨areaIndex (0,3,9),true,(203557/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 408, 419, 8, 386],⟨areaIndex (5,7,9),true,(99521/500000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 428, 391, 45, 399, 57, 383],⟨areaIndex (2,7,8),true,(14489/100000)⟩⟩, .regular ⟨.polynomial 15,[417, 421, 395, 53, 415, 13, 375],⟨areaIndex (0,3,7),true,(216047/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(216047/1000000)⟩, ⟨areaIndex (2,7,8),true,(14489/100000)⟩, ⟨areaIndex (5,7,9),true,(99521/500000)⟩,
   ⟨areaIndex (0,3,9),true,(203557/1000000)⟩, ⟨areaIndex (3,5,8),true,(45229/200000)⟩, ⟨areaIndex (4,5,9),true,(116173/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(173439/1000000)⟩, ⟨areaIndex (0,2,5),true,(48211/200000)⟩, ⟨areaIndex (2,7,9),true,(1663/15625)⟩,
   ⟨areaIndex (1,2,7),true,(161841/1000000)⟩, ⟨areaIndex (0,1,4),true,(38093/250000)⟩, ⟨areaIndex (1,5,9),true,(759973/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 56,[12, 27, 17, 21, 37, 430, 379],⟨areaIndex (0,2,8),true,(182221/1000000)⟩⟩, .regular ⟨.polynomial 16,[398, 22, 19, 431, 417, 52, 381],⟨areaIndex (0,8,9),true,(13387/100000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 424, 41, 5, 409, 15, 389],⟨areaIndex (3,5,7),true,(156023/500000)⟩⟩, .regular ⟨.polynomial 19,[396, 21, 33, 418, 5, 417, 39],⟨areaIndex (5,8,9),true,(3871/20000)⟩⟩,
   .regular ⟨.polynomial 46,[415, 11, 426, 41, 52, 43, 377],⟨areaIndex (0,1,7),true,(247861/1000000)⟩⟩, .regular ⟨.polynomial 47,[440, 13, 18, 14, 53, 44, 381],⟨areaIndex (0,2,7),true,(239981/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[441, 31, 17, 436, 54, 10, 389],⟨areaIndex (1,3,8),true,(51657/200000)⟩⟩, .regular ⟨.polynomial 48,[442, 31, 20, 421, 55, 401, 383],⟨areaIndex (0,4,8),true,(110537/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[422, 10, 39, 30, 26, 401, 339],⟨areaIndex (4,8,9),true,(230637/1000000)⟩⟩, .regular ⟨.polynomial 23,[424, 39, 14, 38, 27, 402, 385],⟨areaIndex (4,7,8),true,(1804/15625)⟩⟩,
   .regular ⟨.polynomial 50,[5, 432, 421],⟨areaIndex (0,1,9),true,(433861/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 11, 418],⟨areaIndex (0,2,3),true,(137257/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(137257/250000)⟩, ⟨areaIndex (0,1,9),true,(433861/1000000)⟩, ⟨areaIndex (4,7,8),true,(1804/15625)⟩,
   ⟨areaIndex (4,8,9),true,(230637/1000000)⟩, ⟨areaIndex (0,4,8),true,(110537/1000000)⟩, ⟨areaIndex (1,3,8),true,(51657/200000)⟩,
   ⟨areaIndex (0,2,7),true,(239981/1000000)⟩, ⟨areaIndex (0,1,7),true,(247861/1000000)⟩, ⟨areaIndex (5,8,9),true,(3871/20000)⟩,
   ⟨areaIndex (3,5,7),true,(156023/500000)⟩, ⟨areaIndex (0,8,9),true,(13387/100000)⟩, ⟨areaIndex (0,2,8),true,(182221/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 24,[442, 4, 38],⟨areaIndex (0,3,4),true,(15897/40000)⟩⟩, .regular ⟨.polynomial 51,[5, 11, 4],⟨areaIndex (0,4,9),true,(118761/250000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 431, 421],⟨areaIndex (1,2,3),true,(347841/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 429, 41],⟨areaIndex (1,3,4),true,(545173/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 45, 409],⟨areaIndex (1,5,7),true,(228017/500000)⟩⟩, .regular ⟨.polynomial 61,[23, 48, 13],⟨areaIndex (1,5,9),true,(95079/125000)⟩⟩,
   .regular ⟨.polynomial 30,[425, 19, 50],⟨areaIndex (2,3,8),true,(396677/1000000)⟩⟩, .regular ⟨.polynomial 31,[420, 20, 412],⟨areaIndex (2,5,7),true,(33089/100000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 28, 50],⟨areaIndex (2,8,9),true,(359741/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(347841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[411, 433, 444, 17, 32, 399],⟨areaIndex (1,4,7),false,(545323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[412, 434, 445, 18, 30, 1, 396],⟨areaIndex (2,5,7),false,(109781/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(109781/250000)⟩, ⟨areaIndex (1,4,7),false,(545323/1000000)⟩, ⟨areaIndex (1,2,5),true,(347841/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(359741/1000000)⟩, ⟨areaIndex (2,5,7),true,(33089/100000)⟩, ⟨areaIndex (2,3,8),true,(396677/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(95079/125000)⟩, ⟨areaIndex (1,5,7),true,(228017/500000)⟩, ⟨areaIndex (1,3,4),true,(545173/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(347841/1000000)⟩, ⟨areaIndex (0,4,9),true,(118761/250000)⟩, ⟨areaIndex (0,3,4),true,(15897/40000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[413, 435, 446, 19, 11, 8, 421],⟨areaIndex (3,4,7),true,(108101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[414, 436, 447, 20, 11, 43],⟨areaIndex (4,7,9),true,(4907/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[413, 34, 448, 20, 456, 7, 51],⟨areaIndex (3,7,8),true,(159441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[413, 53, 19, 457, 16, 443, 45],⟨areaIndex (1,8,9),true,(6173/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[414, 54, 20, 458, 450, 423, 2],⟨areaIndex (7,8,9),true,(27121/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[414, 33, 56, 459, 24, 446, 12],⟨areaIndex (1,7,8),true,(4783/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[412, 437, 447, 39, 51, 29, 460],⟨areaIndex (0,7,8),true,(28951/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 445, 466, 460, 45],⟨areaIndex (0,5,8),true,(67927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[363, 425, 2, 38, 16, 430, 7],⟨areaIndex (3,4,8),true,(194961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[364, 426, 3, 39, 449, 429, 428],⟨areaIndex (3,8,9),true,(135751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[370, 31, 14, 441, 19, 12],⟨areaIndex (1,2,7),true,(40641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[54, 8, 36, 442, 439, 433, 429],⟨areaIndex (4,5,7),true,(72563/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(72563/500000)⟩, ⟨areaIndex (1,2,7),true,(40641/250000)⟩, ⟨areaIndex (3,8,9),true,(135751/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(194961/1000000)⟩, ⟨areaIndex (0,5,8),true,(67927/500000)⟩, ⟨areaIndex (0,7,8),true,(28951/250000)⟩,
   ⟨areaIndex (1,7,8),true,(4783/25000)⟩, ⟨areaIndex (7,8,9),true,(27121/250000)⟩, ⟨areaIndex (1,8,9),true,(6173/15625)⟩,
   ⟨areaIndex (3,7,8),true,(159441/1000000)⟩, ⟨areaIndex (4,7,9),true,(4907/25000)⟩, ⟨areaIndex (3,4,7),true,(108101/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[409, 32, 15, 437, 474, 471, 25],⟨areaIndex (0,1,8),true,(66477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[410, 33, 16, 438, 15, 19],⟨areaIndex (1,5,8),true,(43503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[411, 34, 17, 439, 374, 443],⟨areaIndex (2,3,8),false,(284263/500000)⟩⟩, .regular ⟨.polynomial 37,[29, 10],⟨areaIndex (1,4,9),true,(73079/100000)⟩⟩,
   .regular ⟨.polynomial 63,[13, 433],⟨areaIndex (2,3,5),true,(759291/1000000)⟩⟩, .regular ⟨.polynomial 39,[434, 12],⟨areaIndex (2,5,9),true,(354167/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 11, 435],⟨areaIndex (0,5,7),true,(172329/500000)⟩⟩, .regular ⟨.polynomial 41,[11, 41, 39],⟨areaIndex (0,5,9),true,(231637/500000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 461, 451],⟨areaIndex (1,2,3),true,(87141/250000)⟩⟩, .regular ⟨.polynomial 53,[7, 17, 41],⟨areaIndex (1,5,9),true,(381317/500000)⟩⟩,
   .regular ⟨.polynomial 64,[481, 6, 35, 461, 422],⟨areaIndex (0,1,4),true,(153007/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 27, 25, 454, 383],⟨areaIndex (1,2,7),true,(40707/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(40707/250000)⟩, ⟨areaIndex (0,1,4),true,(153007/1000000)⟩, ⟨areaIndex (1,5,9),true,(381317/500000)⟩,
   ⟨areaIndex (1,2,3),true,(87141/250000)⟩, ⟨areaIndex (0,5,9),true,(231637/500000)⟩, ⟨areaIndex (0,5,7),true,(172329/500000)⟩,
   ⟨areaIndex (2,5,9),true,(354167/500000)⟩, ⟨areaIndex (2,3,5),true,(759291/1000000)⟩, ⟨areaIndex (1,4,9),true,(73079/100000)⟩,
   ⟨areaIndex (2,3,8),false,(284263/500000)⟩, ⟨areaIndex (1,5,8),true,(43503/250000)⟩, ⟨areaIndex (0,1,8),true,(66477/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 6,[455, 6, 453, 28, 384],⟨areaIndex (2,7,9),true,(106557/1000000)⟩⟩, .regular ⟨.polynomial 54,[484, 29, 6, 27, 380],⟨areaIndex (0,2,5),true,(30277/125000)⟩⟩,
   .regular ⟨.polynomial 55,[28, 46, 4, 451, 423],⟨areaIndex (1,5,8),true,(87123/500000)⟩⟩, .regular ⟨.polynomial 9,[455, 447, 9, 449, 387],⟨areaIndex (4,5,9),true,(116179/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 445, 453, 49, 28],⟨areaIndex (3,5,8),true,(226893/1000000)⟩⟩, .regular ⟨.polynomial 10,[42, 450, 39, 469, 430],⟨areaIndex (0,3,9),true,(639/3125)⟩⟩,
   .regular ⟨.polynomial 12,[10, 465, 476, 8, 443],⟨areaIndex (5,7,9),true,(199623/1000000)⟩⟩, .regular ⟨.polynomial 14,[35, 485, 448, 43, 456, 55, 440],⟨areaIndex (2,7,8),true,(145693/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[474, 478, 452, 51, 472, 13, 432],⟨areaIndex (0,3,7),true,(216629/1000000)⟩⟩, .regular ⟨.polynomial 56,[12, 25, 16, 20, 35, 487, 436],⟨areaIndex (0,2,8),true,(36583/200000)⟩⟩,
   .regular ⟨.polynomial 16,[455, 21, 18, 488, 474, 50, 438],⟨areaIndex (0,8,9),true,(134173/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 481, 39, 5, 466, 15, 446],⟨areaIndex (3,5,7),true,(313229/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(313229/1000000)⟩, ⟨areaIndex (0,8,9),true,(134173/1000000)⟩, ⟨areaIndex (0,2,8),true,(36583/200000)⟩,
   ⟨areaIndex (0,3,7),true,(216629/1000000)⟩, ⟨areaIndex (2,7,8),true,(145693/1000000)⟩, ⟨areaIndex (5,7,9),true,(199623/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(639/3125)⟩, ⟨areaIndex (3,5,8),true,(226893/1000000)⟩, ⟨areaIndex (4,5,9),true,(116179/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(87123/500000)⟩, ⟨areaIndex (0,2,5),true,(30277/125000)⟩, ⟨areaIndex (2,7,9),true,(106557/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 19,[453, 20, 31, 475, 5, 474, 37],⟨areaIndex (5,8,9),true,(193799/1000000)⟩⟩, .regular ⟨.polynomial 46,[472, 11, 483, 39, 50, 41, 434],⟨areaIndex (0,1,7),true,(31263/125000)⟩⟩,
   .regular ⟨.polynomial 47,[497, 13, 18, 14, 51, 42, 438],⟨areaIndex (0,2,7),true,(121131/500000)⟩⟩, .regular ⟨.polynomial 62,[498, 29, 17, 493, 52, 10, 446],⟨areaIndex (1,3,8),true,(13007/50000)⟩⟩,
   .regular ⟨.polynomial 48,[499, 55, 20, 478, 53, 458, 440],⟨areaIndex (0,4,8),true,(111003/1000000)⟩⟩, .regular ⟨.polynomial 49,[479, 10, 37, 29, 25, 458, 396],⟨areaIndex (4,8,9),true,(231291/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[481, 37, 14, 36, 26, 459, 442],⟨areaIndex (4,7,8),true,(57863/500000)⟩⟩, .regular ⟨.polynomial 50,[5, 489, 478],⟨areaIndex (0,1,9),true,(54513/125000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 11, 475],⟨areaIndex (0,2,3),true,(551891/1000000)⟩⟩, .regular ⟨.polynomial 24,[499, 4, 36],⟨areaIndex (0,3,4),true,(99741/250000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 11, 4],⟨areaIndex (0,4,9),true,(476467/1000000)⟩⟩, .regular ⟨.polynomial 27,[23, 488, 478],⟨areaIndex (1,2,3),true,(87207/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(87207/250000)⟩, ⟨areaIndex (0,4,9),true,(476467/1000000)⟩, ⟨areaIndex (0,3,4),true,(99741/250000)⟩,
   ⟨areaIndex (0,2,3),true,(551891/1000000)⟩, ⟨areaIndex (0,1,9),true,(54513/125000)⟩, ⟨areaIndex (4,7,8),true,(57863/500000)⟩,
   ⟨areaIndex (4,8,9),true,(231291/1000000)⟩, ⟨areaIndex (0,4,8),true,(111003/1000000)⟩, ⟨areaIndex (1,3,8),true,(13007/50000)⟩,
   ⟨areaIndex (0,2,7),true,(121131/500000)⟩, ⟨areaIndex (0,1,7),true,(31263/125000)⟩, ⟨areaIndex (5,8,9),true,(193799/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 60,[8, 486, 39],⟨areaIndex (1,3,4),true,(548101/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 43, 466],⟨areaIndex (1,5,7),true,(229283/500000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 46, 13],⟨areaIndex (1,5,9),true,(763117/1000000)⟩⟩, .regular ⟨.polynomial 30,[482, 19, 48],⟨areaIndex (2,3,8),true,(199067/500000)⟩⟩,
   .regular ⟨.polynomial 31,[477, 20, 469],⟨areaIndex (2,5,7),true,(331693/1000000)⟩⟩, .regular ⟨.polynomial 32,[21, 28, 48],⟨areaIndex (2,8,9),true,(180367/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(87207/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[468, 490, 501, 17, 32, 456],⟨areaIndex (1,4,7),false,(27261/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[469, 491, 502, 18, 30, 1, 453],⟨areaIndex (2,5,7),false,(219387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[470, 492, 503, 19, 11, 8, 478],⟨areaIndex (3,4,7),true,(216929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[471, 493, 504, 20, 11, 42],⟨areaIndex (4,7,9),true,(98293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[470, 34, 505, 20, 513, 7, 49],⟨areaIndex (3,7,8),true,(159899/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(159899/1000000)⟩, ⟨areaIndex (4,7,9),true,(98293/500000)⟩, ⟨areaIndex (3,4,7),true,(216929/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(219387/500000)⟩, ⟨areaIndex (1,4,7),false,(27261/50000)⟩, ⟨areaIndex (1,2,5),true,(87207/250000)⟩,
   ⟨areaIndex (2,8,9),true,(180367/500000)⟩, ⟨areaIndex (2,5,7),true,(331693/1000000)⟩, ⟨areaIndex (2,3,8),true,(199067/500000)⟩,
   ⟨areaIndex (1,5,9),true,(763117/1000000)⟩, ⟨areaIndex (1,5,7),true,(229283/500000)⟩, ⟨areaIndex (1,3,4),true,(548101/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[470, 51, 19, 514, 16, 500, 44],⟨areaIndex (1,8,9),true,(396113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[471, 52, 20, 515, 507, 480, 2],⟨areaIndex (7,8,9),true,(10853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[471, 33, 54, 516, 24, 503, 12],⟨areaIndex (1,7,8),true,(192549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[469, 494, 504, 39, 50, 29, 517],⟨areaIndex (0,7,8),true,(14499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 21, 1, 502, 523, 517, 45],⟨areaIndex (0,5,8),true,(67963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[420, 482, 2, 38, 16, 487, 7],⟨areaIndex (3,4,8),true,(97881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[421, 483, 3, 39, 506, 486, 485],⟨areaIndex (3,8,9),true,(135847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[427, 31, 14, 498, 19, 12],⟨areaIndex (1,2,7),true,(81667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[53, 8, 36, 499, 496, 490, 486],⟨areaIndex (4,5,7),true,(4541/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[466, 32, 15, 494, 531, 528, 25],⟨areaIndex (0,1,8),true,(133217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[467, 33, 16, 495, 15, 19],⟨areaIndex (1,5,8),true,(174653/1000000)⟩⟩, .regular ⟨.polynomial 37,[28, 9],⟨areaIndex (1,4,9),true,(365553/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(365553/500000)⟩, ⟨areaIndex (1,5,8),true,(174653/1000000)⟩, ⟨areaIndex (0,1,8),true,(133217/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(4541/31250)⟩, ⟨areaIndex (1,2,7),true,(81667/500000)⟩, ⟨areaIndex (3,8,9),true,(135847/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(97881/500000)⟩, ⟨areaIndex (0,5,8),true,(67963/500000)⟩, ⟨areaIndex (0,7,8),true,(14499/125000)⟩,
   ⟨areaIndex (1,7,8),true,(192549/1000000)⟩, ⟨areaIndex (7,8,9),true,(10853/100000)⟩, ⟨areaIndex (1,8,9),true,(396113/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 63,[12, 489],⟨areaIndex (2,3,5),true,(759749/1000000)⟩⟩, .regular ⟨.polynomial 39,[490, 11],⟨areaIndex (2,5,9),true,(35419/50000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 10, 491],⟨areaIndex (0,5,7),true,(172459/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 40, 38],⟨areaIndex (0,5,9),true,(231949/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 517, 507],⟨areaIndex (1,2,3),true,(174667/500000)⟩⟩, .regular ⟨.polynomial 53,[6, 16, 40],⟨areaIndex (1,5,9),true,(152913/200000)⟩⟩,
   .regular ⟨.polynomial 64,[537, 6, 34, 517, 478],⟨areaIndex (0,1,4),true,(153457/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 26, 24, 510, 439],⟨areaIndex (1,2,7),true,(511/3125)⟩⟩,
   .regular ⟨.polynomial 6,[511, 6, 509, 27, 440],⟨areaIndex (2,7,9),true,(26661/250000)⟩⟩, .regular ⟨.polynomial 54,[540, 28, 6, 26, 436],⟨areaIndex (0,2,5),true,(243029/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 45, 4, 507, 479],⟨areaIndex (1,5,8),true,(174823/1000000)⟩⟩, .regular ⟨.polynomial 9,[511, 503, 9, 505, 443],⟨areaIndex (4,5,9),true,(14523/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(14523/125000)⟩, ⟨areaIndex (1,5,8),true,(174823/1000000)⟩, ⟨areaIndex (0,2,5),true,(243029/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(26661/250000)⟩, ⟨areaIndex (1,2,7),true,(511/3125)⟩, ⟨areaIndex (0,1,4),true,(153457/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(152913/200000)⟩, ⟨areaIndex (1,2,3),true,(174667/500000)⟩, ⟨areaIndex (0,5,9),true,(231949/500000)⟩,
   ⟨areaIndex (0,5,7),true,(172459/500000)⟩, ⟨areaIndex (2,5,9),true,(35419/50000)⟩, ⟨areaIndex (2,3,5),true,(759749/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 65,[11, 501, 509, 48, 27],⟨areaIndex (3,5,8),true,(113711/500000)⟩⟩, .regular ⟨.polynomial 10,[41, 506, 38, 525, 486],⟨areaIndex (0,3,9),true,(205197/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 521, 532, 8, 499],⟨areaIndex (5,7,9),true,(200039/1000000)⟩⟩, .regular ⟨.polynomial 14,[34, 541, 504, 42, 512, 54, 496],⟨areaIndex (2,7,8),true,(73129/500000)⟩⟩,
   .regular ⟨.polynomial 16,[509, 18, 16, 542, 528, 47, 492],⟨areaIndex (0,8,9),true,(26879/200000)⟩⟩, .regular ⟨.polynomial 57,[16, 535, 36, 3, 520, 13, 500],⟨areaIndex (3,5,7),true,(314097/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[507, 18, 28, 529, 3, 528, 34],⟨areaIndex (5,8,9),true,(24247/125000)⟩⟩, .regular ⟨.polynomial 46,[526, 9, 537, 36, 47, 38, 488],⟨areaIndex (0,1,7),true,(251691/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[551, 11, 16, 12, 48, 39, 492],⟨areaIndex (0,2,7),true,(243873/1000000)⟩⟩, .regular ⟨.polynomial 48,[552, 51, 17, 531, 49, 511, 493],⟨areaIndex (0,4,8),true,(111349/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[532, 7, 33, 25, 22, 511, 449],⟨areaIndex (4,8,9),true,(115881/500000)⟩⟩, .regular ⟨.polynomial 23,[534, 33, 11, 32, 23, 512, 495],⟨areaIndex (4,7,8),true,(57959/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(57959/500000)⟩, ⟨areaIndex (4,8,9),true,(115881/500000)⟩, ⟨areaIndex (0,4,8),true,(111349/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(243873/1000000)⟩, ⟨areaIndex (0,1,7),true,(251691/1000000)⟩, ⟨areaIndex (5,8,9),true,(24247/125000)⟩,
   ⟨areaIndex (3,5,7),true,(314097/1000000)⟩, ⟨areaIndex (0,8,9),true,(26879/200000)⟩, ⟨areaIndex (2,7,8),true,(73129/500000)⟩,
   ⟨areaIndex (5,7,9),true,(200039/1000000)⟩, ⟨areaIndex (0,3,9),true,(205197/1000000)⟩, ⟨areaIndex (3,5,8),true,(113711/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 50,[4, 542, 531],⟨areaIndex (0,1,9),true,(437691/1000000)⟩⟩, .regular ⟨.polynomial 51,[3, 8, 2],⟨areaIndex (0,4,9),true,(238753/500000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 539, 529],⟨areaIndex (1,2,3),true,(4369/12500)⟩⟩, .regular ⟨.polynomial 29,[16, 36, 516],⟨areaIndex (1,5,7),true,(115093/250000)⟩⟩,
   .regular ⟨.polynomial 30,[531, 12, 40],⟨areaIndex (2,3,8),true,(399157/1000000)⟩⟩, .regular ⟨.polynomial 31,[526, 13, 518],⟨areaIndex (2,5,7),true,(166129/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 21, 40],⟨areaIndex (2,8,9),true,(45179/125000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (1,2,5),true,(4369/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[517, 539, 550, 12, 25, 505],⟨areaIndex (1,4,7),false,(545147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[518, 540, 551, 13, 7, 33],⟨areaIndex (4,7,9),true,(196807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[517, 25, 552, 13, 560, 5, 39],⟨areaIndex (3,7,8),true,(80111/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[517, 41, 13, 561, 553, 526, 1],⟨areaIndex (7,8,9),true,(108563/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(108563/1000000)⟩, ⟨areaIndex (3,7,8),true,(80111/500000)⟩, ⟨areaIndex (4,7,9),true,(196807/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(545147/1000000)⟩, ⟨areaIndex (1,2,5),true,(4369/12500)⟩, ⟨areaIndex (2,8,9),true,(45179/125000)⟩,
   ⟨areaIndex (2,5,7),true,(166129/500000)⟩, ⟨areaIndex (2,3,8),true,(399157/1000000)⟩, ⟨areaIndex (1,5,7),true,(115093/250000)⟩,
   ⟨areaIndex (1,2,3),true,(4369/12500)⟩, ⟨areaIndex (0,4,9),true,(238753/500000)⟩, ⟨areaIndex (0,1,9),true,(437691/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[517, 23, 43, 562, 16, 549, 8],⟨areaIndex (1,7,8),true,(12089/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 13, 0, 547, 568, 562, 34],⟨areaIndex (0,5,8),true,(16997/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[470, 20, 8, 541, 11, 6],⟨areaIndex (1,2,7),true,(40969/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[508, 20, 8, 536, 573, 570, 14],⟨areaIndex (0,1,8),true,(133403/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 529],⟨areaIndex (2,3,5),true,(95009/125000)⟩⟩, .regular ⟨.polynomial 39,[530, 5],⟨areaIndex (2,5,9),true,(708413/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 555, 545],⟨areaIndex (1,2,3),true,(87469/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 13, 11, 546, 475],⟨areaIndex (1,2,7),true,(164007/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 6, 3, 4, 12, 570, 519],⟨areaIndex (0,2,8),true,(183747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[523, 548, 558, 1, 5, 0, 571],⟨areaIndex (0,7,8),true,(116219/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(116219/1000000)⟩, ⟨areaIndex (0,2,8),true,(183747/1000000)⟩, ⟨areaIndex (1,2,7),true,(164007/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(87469/250000)⟩, ⟨areaIndex (2,5,9),true,(708413/1000000)⟩, ⟨areaIndex (2,3,5),true,(95009/125000)⟩,
   ⟨areaIndex (0,1,8),true,(133403/1000000)⟩, ⟨areaIndex (1,2,7),true,(40969/250000)⟩, ⟨areaIndex (0,5,8),true,(16997/125000)⟩,
   ⟨areaIndex (1,7,8),true,(12089/62500)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(10931/15625)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(116219/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(708413/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmmStage2
