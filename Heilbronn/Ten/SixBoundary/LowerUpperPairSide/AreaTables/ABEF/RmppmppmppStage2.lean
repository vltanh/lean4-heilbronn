module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmpp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmppStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((3587/10000),(135031/250000)), ((145017/1000000),(264317/1000000)), ((10623/25000),(417653/500000)), ((534851/1000000),(907/1000)), ((136349/500000),(418171/1000000)), ((82559/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((150901/500000),(454663/1000000)), ((346941/1000000),(458073/1000000)), ((132423/250000),(39199/50000)), ((553191/1000000),(757717/1000000)), ((460769/500000),(1)), ((383093/1000000),(719227/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(233399749713/500000000000)⟩, ⟨areaIndex (4,5,7),false,(279454904809/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(295988618369/1000000000000)⟩,
   ⟨areaIndex (2,8,9),false,(98902618141/250000000000)⟩, ⟨areaIndex (2,5,9),false,(22017348421/25000000000)⟩, ⟨areaIndex (2,5,8),false,(17025727691/25000000000)⟩,
   ⟨areaIndex (2,4,9),false,(342281086197/500000000000)⟩, ⟨areaIndex (2,4,5),false,(9818470307/20000000000)⟩, ⟨areaIndex (2,3,8),false,(200991670799/500000000000)⟩,
   ⟨areaIndex (1,7,9),false,(165790695877/500000000000)⟩, ⟨areaIndex (1,5,9),false,(959283141859/1000000000000)⟩, ⟨areaIndex (1,5,7),false,(376074372241/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(806069302667/1000000000000)⟩, ⟨areaIndex (1,3,7),false,(79236907281/250000000000)⟩, ⟨areaIndex (1,3,5),false,(986513419/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(786692689469/1000000000000)⟩, ⟨areaIndex (1,2,7),false,(316202753097/1000000000000)⟩, ⟨areaIndex (0,5,9),false,(6413/10000)⟩,
   ⟨areaIndex (0,4,9),false,(317324038843/500000000000)⟩, ⟨areaIndex (0,3,5),false,(6413/10000)⟩, ⟨areaIndex (0,3,4),false,(296631987301/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(587463967651/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(480959942501/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(43427154737/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(73891204523/500000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(77559814377/200000000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(365308731797/1000000000000)⟩,
   ⟨areaIndex (1,5,7),true,(122649645447/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(25042915679/100000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(748742739737/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(18901132059/125000000000)⟩, ⟨areaIndex (0,4,9),true,(13955901147/40000000000)⟩,
   ⟨areaIndex (0,4,8),true,(152601555789/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(1516252659/12500000000)⟩, ⟨areaIndex (0,2,3),true,(10838752073/25000000000)⟩,
   ⟨areaIndex (0,1,7),true,(105148273797/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1908161747/10000000000)⟩,
   ⟨areaIndex (0,1,3),true,(384244889567/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (233399749713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (279454904809/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (295988618369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (98902618141/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (22017348421/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (17025727691/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (342281086197/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (9818470307/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (200991670799/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,7,9) false false
      [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9])] (165790695877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (959283141859/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (376074372241/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (806069302667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (79236907281/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986513419/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (786692689469/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (316202753097/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (6413/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (317324038843/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (6413/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (296631987301/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (587463967651/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (480959942501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (43427154737/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (73891204523/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (77559814377/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (365308731797/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (122649645447/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (25042915679/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (748742739737/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (18901132059/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (13955901147/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (152601555789/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1516252659/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (10838752073/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (105148273797/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1908161747/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (384244889567/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,8) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 4 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 1 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 1 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 1 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 4 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 0 3 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 4 0 3 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 3 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 0 3 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 0 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 4 1 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 0 1 3 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 0 2 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 1 2 3 4

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 1 3 4 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 8 9 1 3 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,1,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,5,7)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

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

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,5,8) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,4,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 1 4 0 5 8 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 7 1 4 8 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 8 2 4 5 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 4 9 1 3 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 8 9 3 4 5 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,3,4,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,5,7,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,5,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,3,5,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,4,5,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (3,4,7,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[66, 57, 42],⟨areaIndex (0,1,8),true,(72787/250000)⟩⟩, .regular ⟨.polynomial 1,[59, 56, 26],⟨areaIndex (0,5,9),true,(337209/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 39, 30],⟨areaIndex (2,4,5),true,(166891/500000)⟩⟩, .regular ⟨.polynomial 3,[73, 52, 70, 57, 26],⟨areaIndex (1,2,5),true,(70861/500000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 54, 57, 56, 16],⟨areaIndex (1,2,3),true,(112259/1000000)⟩⟩, .regular ⟨.polynomial 5,[74, 38, 67, 57, 25],⟨areaIndex (1,3,8),true,(6761/40000)⟩⟩,
   .regular ⟨.polynomial 6,[71, 35, 68, 45, 14],⟨areaIndex (0,3,9),true,(60909/500000)⟩⟩, .regular ⟨.polynomial 7,[56, 39, 53, 41, 22],⟨areaIndex (4,5,9),true,(111647/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 40, 54, 47, 14],⟨areaIndex (1,3,9),true,(26729/250000)⟩⟩, .regular ⟨.polynomial 9,[48, 1, 44, 41, 15],⟨areaIndex (3,5,9),true,(109449/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 3, 36, 79, 56, 72, 30],⟨areaIndex (1,8,9),true,(113157/500000)⟩⟩, .regular ⟨.polynomial 11,[47, 4, 36, 76, 46, 73, 14],⟨areaIndex (0,3,5),true,(175487/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(175487/500000)⟩, ⟨areaIndex (1,8,9),true,(113157/500000)⟩, ⟨areaIndex (3,5,9),true,(109449/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(26729/250000)⟩, ⟨areaIndex (4,5,9),true,(111647/1000000)⟩, ⟨areaIndex (0,3,9),true,(60909/500000)⟩,
   ⟨areaIndex (1,3,8),true,(6761/40000)⟩, ⟨areaIndex (1,2,3),true,(112259/1000000)⟩, ⟨areaIndex (1,2,5),true,(70861/500000)⟩,
   ⟨areaIndex (2,4,5),true,(166891/500000)⟩, ⟨areaIndex (0,5,9),true,(337209/1000000)⟩, ⟨areaIndex (0,1,8),true,(72787/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 11, 58, 74, 3, 72, 27],⟨areaIndex (0,8,9),true,(343/2500)⟩⟩, .regular ⟨.polynomial 13,[61, 0, 55, 72, 60, 69, 34],⟨areaIndex (4,7,8),true,(757/6250)⟩⟩,
   .regular ⟨.polynomial 14,[59, 1, 56, 12, 58, 70, 35],⟨areaIndex (5,7,8),true,(69929/500000)⟩⟩, .regular ⟨.polynomial 15,[42, 6, 40, 67, 7, 9, 29],⟨areaIndex (4,8,9),true,(11829/125000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 84, 72, 68, 9, 64, 28],⟨areaIndex (0,3,7),true,(5807/50000)⟩⟩, .regular ⟨.polynomial 17,[79, 63, 46, 85, 10, 64, 32],⟨areaIndex (0,8,9),true,(73901/500000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 70, 47, 67, 8, 65, 30],⟨areaIndex (3,5,8),true,(73423/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 61, 0, 85, 81, 64, 32],⟨areaIndex (0,5,8),true,(187689/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 86, 2, 68, 79, 62, 29],⟨areaIndex (0,4,8),true,(4233/25000)⟩⟩, .regular ⟨.polynomial 21,[63, 56, 45, 17, 10, 58, 26],⟨areaIndex (1,7,9),true,(145029/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[66, 54, 47, 74, 11, 56, 32],⟨areaIndex (3,4,8),true,(124637/1000000)⟩⟩, .regular ⟨.polynomial 23,[92, 48, 85, 66, 22, 13, 40],⟨areaIndex (1,3,8),true,(103027/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(103027/500000)⟩, ⟨areaIndex (3,4,8),true,(124637/1000000)⟩, ⟨areaIndex (1,7,9),true,(145029/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(4233/25000)⟩, ⟨areaIndex (0,5,8),true,(187689/1000000)⟩, ⟨areaIndex (3,5,8),true,(73423/500000)⟩,
   ⟨areaIndex (0,8,9),true,(73901/500000)⟩, ⟨areaIndex (0,3,7),true,(5807/50000)⟩, ⟨areaIndex (4,8,9),true,(11829/125000)⟩,
   ⟨areaIndex (5,7,8),true,(69929/500000)⟩, ⟨areaIndex (4,7,8),true,(757/6250)⟩, ⟨areaIndex (0,8,9),true,(343/2500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[89, 49, 86, 59, 87, 14, 41],⟨areaIndex (2,3,8),true,(211131/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 11, 66, 67, 79, 56, 40],⟨areaIndex (2,7,8),true,(9611/100000)⟩⟩,
   .regular ⟨.polynomial 26,[58, 68, 72, 57, 17, 12, 41],⟨areaIndex (7,8,9),true,(109497/1000000)⟩⟩, .regular ⟨.polynomial 27,[79, 52, 61, 16, 76, 56, 41],⟨areaIndex (4,8,9),true,(110367/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[94, 84, 6],⟨areaIndex (0,1,9),true,(343177/1000000)⟩⟩, .regular ⟨.polynomial 29,[91, 8, 6],⟨areaIndex (0,3,4),true,(386957/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[92, 10, 11],⟨areaIndex (0,3,5),true,(85507/200000)⟩⟩, .regular ⟨.polynomial 31,[47, 42, 68],⟨areaIndex (1,2,5),false,(299639/500000)⟩⟩,
   .regular ⟨.polynomial 32,[80, 74, 18],⟨areaIndex (1,4,8),true,(3839/12500)⟩⟩, .regular ⟨.polynomial 33,[14, 64, 18],⟨areaIndex (3,5,7),true,(47463/125000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 6, 7],⟨areaIndex (4,7,9),true,(42623/125000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (1,2,3),false,(299639/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(299639/500000)⟩, ⟨areaIndex (4,7,9),true,(42623/125000)⟩, ⟨areaIndex (3,5,7),true,(47463/125000)⟩,
   ⟨areaIndex (1,4,8),true,(3839/12500)⟩, ⟨areaIndex (1,2,5),false,(299639/500000)⟩, ⟨areaIndex (0,3,5),true,(85507/200000)⟩,
   ⟨areaIndex (0,3,4),true,(386957/1000000)⟩, ⟨areaIndex (0,1,9),true,(343177/1000000)⟩, ⟨areaIndex (4,8,9),true,(110367/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(109497/1000000)⟩, ⟨areaIndex (2,7,8),true,(9611/100000)⟩, ⟨areaIndex (2,3,8),true,(211131/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[34],⟨areaIndex (2,3,4),false,(333109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[60, 80, 95, 104, 31, 29, 67],⟨areaIndex (3,7,9),true,(101263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[60, 17, 95, 105, 101, 15, 68],⟨areaIndex (3,7,8),true,(110897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[60, 17, 19, 102, 11, 31, 86],⟨areaIndex (1,8,9),true,(124291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[61, 18, 20, 103, 97, 2, 6],⟨areaIndex (7,8,9),true,(16779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[61, 23, 22, 104, 110, 57, 91],⟨areaIndex (1,4,8),false,(20623/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[61, 15, 25, 22, 113, 97, 96],⟨areaIndex (1,2,8),true,(136317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[61, 69, 26, 24, 111, 54],⟨areaIndex (1,5,8),false,(117119/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[62, 70, 27, 25, 109, 49],⟨areaIndex (2,5,8),false,(133103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[63, 71, 28, 26, 16, 80, 78],⟨areaIndex (3,4,8),true,(135629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[62, 0, 14, 23, 114, 16, 108],⟨areaIndex (0,5,8),true,(559/2500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(559/2500)⟩, ⟨areaIndex (3,4,8),true,(135629/1000000)⟩, ⟨areaIndex (2,5,8),false,(133103/250000)⟩,
   ⟨areaIndex (1,5,8),false,(117119/200000)⟩, ⟨areaIndex (1,2,8),true,(136317/1000000)⟩, ⟨areaIndex (1,4,8),false,(20623/50000)⟩,
   ⟨areaIndex (7,8,9),true,(16779/125000)⟩, ⟨areaIndex (1,8,9),true,(124291/500000)⟩, ⟨areaIndex (3,7,8),true,(110897/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(101263/1000000)⟩, ⟨areaIndex (2,3,4),false,(333109/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,2, false⟩,[5, 34, 90, 96, 102, 4],⟨areaIndex (1,2,7),true,(23411/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[6, 35, 91, 97, 101, 25],⟨areaIndex (1,3,7),true,(10147/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[7, 36, 92, 98, 96, 9],⟨areaIndex (1,7,9),true,(21253/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,5, true⟩,[63, 16, 0, 99, 100, 94],⟨areaIndex (1,5,7),true,(73049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[64, 24, 11, 19, 16, 14, 91],⟨areaIndex (2,3,8),false,(45973/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 38, 95, 1, 48, 93, 28],⟨areaIndex (2,3,7),true,(114657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[64, 79, 13, 98, 106, 88, 86],⟨areaIndex (3,4,8),true,(30253/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[18, 21, 92, 1, 52, 89],⟨areaIndex (4,5,7),true,(149269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[63, 0, 93, 94, 18, 58],⟨areaIndex (3,4,7),false,(3759/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[64, 1, 94, 95, 20, 91],⟨areaIndex (3,5,7),false,(545741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[12, 43, 32, 95, 128, 125, 57],⟨areaIndex (0,1,7),true,(127611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 45, 19, 4, 111, 9],⟨areaIndex (1,3,8),true,(1833/8000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(1833/8000)⟩, ⟨areaIndex (0,1,7),true,(127611/1000000)⟩, ⟨areaIndex (3,5,7),false,(545741/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(3759/8000)⟩, ⟨areaIndex (4,5,7),true,(149269/1000000)⟩, ⟨areaIndex (3,4,8),true,(30253/200000)⟩,
   ⟨areaIndex (2,3,7),true,(114657/500000)⟩, ⟨areaIndex (2,3,8),false,(45973/125000)⟩, ⟨areaIndex (1,5,7),true,(73049/500000)⟩,
   ⟨areaIndex (1,7,9),true,(21253/100000)⟩, ⟨areaIndex (1,3,7),true,(10147/50000)⟩, ⟨areaIndex (1,2,7),true,(23411/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 46, 20, 5, 51, 106, 9],⟨areaIndex (1,8,9),true,(11179/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 47, 21, 6, 4],⟨areaIndex (4,7,8),false,(207713/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[104, 22],⟨areaIndex (1,3,4),true,(710747/1000000)⟩⟩, .regular ⟨.polynomial 39,[105, 21],⟨areaIndex (1,4,9),true,(367041/500000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 24],⟨areaIndex (2,3,5),true,(713857/1000000)⟩⟩, .regular ⟨.polynomial 41,[39, 23],⟨areaIndex (2,5,9),true,(92149/125000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 49, 16],⟨areaIndex (0,1,3),true,(446691/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 124, 109],⟨areaIndex (0,1,8),true,(313611/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 50, 93],⟨areaIndex (0,5,9),true,(232201/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 117, 107],⟨areaIndex (1,2,4),true,(69911/250000)⟩⟩,
   .regular ⟨.polynomial 44,[85, 37, 15],⟨areaIndex (1,3,8),false,(82077/250000)⟩⟩, .regular ⟨.polynomial 44,[86, 11, 16],⟨areaIndex (1,4,8),false,(406303/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(406303/1000000)⟩, ⟨areaIndex (1,3,8),false,(82077/250000)⟩, ⟨areaIndex (1,2,4),true,(69911/250000)⟩,
   ⟨areaIndex (0,5,9),true,(232201/500000)⟩, ⟨areaIndex (0,1,8),true,(313611/1000000)⟩, ⟨areaIndex (0,1,3),true,(446691/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(92149/125000)⟩, ⟨areaIndex (2,3,5),true,(713857/1000000)⟩, ⟨areaIndex (1,4,9),true,(367041/500000)⟩,
   ⟨areaIndex (1,3,4),true,(710747/1000000)⟩, ⟨areaIndex (4,7,8),false,(207713/1000000)⟩, ⟨areaIndex (1,8,9),true,(11179/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[20, 114, 57],⟨areaIndex (1,5,8),true,(94739/250000)⟩⟩, .regular ⟨.polynomial 2,[111, 110, 17],⟨areaIndex (2,4,5),true,(335269/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 34, 60],⟨areaIndex (3,4,7),true,(191641/500000)⟩⟩, .regular ⟨.polynomial 47,[56, 35, 60],⟨areaIndex (3,5,7),true,(397601/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 67, 129, 13, 88],⟨areaIndex (1,2,3),true,(119093/1000000)⟩⟩, .regular ⟨.polynomial 48,[128, 125, 27, 126, 92],⟨areaIndex (1,5,7),true,(30623/200000)⟩⟩,
   .regular ⟨.polynomial 49,[126, 17, 14, 120, 6],⟨areaIndex (1,7,9),true,(57999/250000)⟩⟩, .regular ⟨.polynomial 50,[12, 108, 141, 70, 8],⟨areaIndex (0,3,9),true,(7841/50000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 112, 17, 119, 42],⟨areaIndex (1,3,9),true,(362/3125)⟩⟩, .regular ⟨.polynomial 52,[16, 113, 120, 115, 43],⟨areaIndex (3,5,9),true,(14079/125000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 0, 16, 116, 45],⟨areaIndex (4,5,9),true,(58611/500000)⟩⟩, .regular ⟨.polynomial 54,[131, 43, 125, 8, 21],⟨areaIndex (1,3,7),true,(11063/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(11063/50000)⟩, ⟨areaIndex (4,5,9),true,(58611/500000)⟩, ⟨areaIndex (3,5,9),true,(14079/125000)⟩,
   ⟨areaIndex (1,3,9),true,(362/3125)⟩, ⟨areaIndex (0,3,9),true,(7841/50000)⟩, ⟨areaIndex (1,7,9),true,(57999/250000)⟩,
   ⟨areaIndex (1,5,7),true,(30623/200000)⟩, ⟨areaIndex (1,2,3),true,(119093/1000000)⟩, ⟨areaIndex (3,5,7),true,(397601/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(191641/500000)⟩, ⟨areaIndex (2,4,5),true,(335269/1000000)⟩, ⟨areaIndex (1,5,8),true,(94739/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[122, 8, 121, 9, 85],⟨areaIndex (2,3,7),true,(25987/100000)⟩⟩, .regular ⟨.polynomial 56,[17, 30, 147, 52, 14],⟨areaIndex (0,4,8),true,(231491/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 115, 148, 25, 15],⟨areaIndex (0,8,9),true,(168003/1000000)⟩⟩, .regular ⟨.polynomial 58,[54, 47, 129, 32, 16],⟨areaIndex (4,7,8),true,(36647/250000)⟩⟩,
   .regular ⟨.polynomial 9,[127, 5, 22, 120, 94],⟨areaIndex (3,5,9),true,(58037/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 2, 131, 20, 16, 145, 110],⟨areaIndex (5,7,8),true,(177297/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[152, 26, 119, 158, 10, 57, 105],⟨areaIndex (0,8,9),true,(170559/1000000)⟩⟩, .regular ⟨.polynomial 59,[116, 159, 0, 140, 22, 58, 103],⟨areaIndex (0,5,8),true,(125973/500000)⟩⟩,
   .regular ⟨.polynomial 18,[117, 29, 121, 141, 3, 59, 104],⟨areaIndex (3,5,8),true,(1939/12500)⟩⟩, .regular ⟨.polynomial 60,[60, 54, 65, 9, 29, 53, 36],⟨areaIndex (1,8,9),true,(291411/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 54, 131, 39, 132, 1, 41],⟨areaIndex (4,5,7),true,(178567/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 55, 132, 40, 133, 2, 96],⟨areaIndex (2,3,8),true,(235007/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(235007/1000000)⟩, ⟨areaIndex (4,5,7),true,(178567/1000000)⟩, ⟨areaIndex (1,8,9),true,(291411/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1939/12500)⟩, ⟨areaIndex (0,5,8),true,(125973/500000)⟩, ⟨areaIndex (0,8,9),true,(170559/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(177297/1000000)⟩, ⟨areaIndex (3,5,9),true,(58037/500000)⟩, ⟨areaIndex (4,7,8),true,(36647/250000)⟩,
   ⟨areaIndex (0,8,9),true,(168003/1000000)⟩, ⟨areaIndex (0,4,8),true,(231491/1000000)⟩, ⟨areaIndex (2,3,7),true,(25987/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[12, 68, 56, 32, 138, 128, 96],⟨areaIndex (1,3,8),true,(61309/250000)⟩⟩, .regular ⟨.polynomial 26,[129, 139, 33, 57, 16, 9, 112],⟨areaIndex (7,8,9),true,(136059/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[132, 0, 3, 127, 23, 123, 40],⟨areaIndex (4,8,9),true,(11893/100000)⟩⟩, .regular ⟨.polynomial 28,[40, 155, 20],⟨areaIndex (0,1,9),true,(452607/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[115, 3, 45],⟨areaIndex (1,4,8),false,(24387/62500)⟩⟩, .regular ⟨.polynomial 32,[149, 143, 13],⟨areaIndex (1,4,8),true,(83147/250000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 8, 3],⟨areaIndex (1,4,9),true,(742929/1000000)⟩⟩, .regular ⟨.polynomial 66,[25, 145, 13],⟨areaIndex (1,5,8),true,(105853/250000)⟩⟩,
   .regular ⟨.polynomial 67,[0, 10, 129],⟨areaIndex (1,5,9),true,(807823/1000000)⟩⟩, .regular ⟨.polynomial 68,[20, 142, 29],⟨areaIndex (2,3,5),true,(750471/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[144, 143, 11],⟨areaIndex (2,4,5),true,(364567/1000000)⟩⟩, .regular ⟨.polynomial 70,[52, 67, 19],⟨areaIndex (3,4,7),true,(327/800)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(327/800)⟩, ⟨areaIndex (2,4,5),true,(364567/1000000)⟩, ⟨areaIndex (2,3,5),true,(750471/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(807823/1000000)⟩, ⟨areaIndex (1,5,8),true,(105853/250000)⟩, ⟨areaIndex (1,4,9),true,(742929/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(83147/250000)⟩, ⟨areaIndex (1,4,8),false,(24387/62500)⟩, ⟨areaIndex (0,1,9),true,(452607/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(11893/100000)⟩, ⟨areaIndex (7,8,9),true,(136059/1000000)⟩, ⟨areaIndex (1,3,8),true,(61309/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[15, 68, 18],⟨areaIndex (3,5,7),true,(221657/500000)⟩⟩, .regular ⟨.polynomial 34,[21, 10, 11],⟨areaIndex (4,7,9),true,(401577/1000000)⟩⟩,
   .support 71 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [42, 9] ⟨areaIndex (0,1,4),true,(193993/1000000)⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (3,4,5),false,(249529/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,4),false,(635433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[134, 34, 169, 54, 175, 16, 142],⟨areaIndex (3,7,8),true,(1171/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[134, 59, 28, 176, 14, 33, 11],⟨areaIndex (1,8,9),true,(37501/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,4, false⟩,[132, 140, 24, 23, 4, 164, 127],⟨areaIndex (1,4,8),false,(190029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[133, 141, 25, 24, 183, 126],⟨areaIndex (1,5,8),false,(275777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[132, 9, 165, 33, 132],⟨areaIndex (1,3,7),false,(284943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[2, 30, 160, 166, 15, 3],⟨areaIndex (1,7,9),true,(127603/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,5, true⟩,[131, 9, 0, 167, 168, 14],⟨areaIndex (1,5,7),true,(172489/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(172489/1000000)⟩, ⟨areaIndex (1,7,9),true,(127603/500000)⟩, ⟨areaIndex (1,3,7),false,(284943/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(275777/500000)⟩, ⟨areaIndex (1,4,8),false,(190029/500000)⟩, ⟨areaIndex (1,8,9),true,(37501/125000)⟩,
   ⟨areaIndex (3,7,8),true,(1171/10000)⟩, ⟨areaIndex (2,3,4),false,(635433/1000000)⟩, ⟨areaIndex (3,4,5),false,(249529/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(193993/1000000)⟩, ⟨areaIndex (4,7,9),true,(401577/1000000)⟩, ⟨areaIndex (3,5,7),true,(221657/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[132, 21, 5, 18, 169, 15],⟨areaIndex (1,5,8),true,(426517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[4, 31, 163, 1, 44, 15, 25],⟨areaIndex (2,3,7),true,(130901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[132, 147, 7, 1, 59, 156, 154],⟨areaIndex (3,4,8),true,(19111/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[86, 14, 160, 1, 16, 157],⟨areaIndex (4,5,7),true,(7509/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[131, 0, 161, 162, 11, 12],⟨areaIndex (3,4,7),false,(441953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,7, false⟩,[0, 37, 11, 2, 7, 173],⟨areaIndex (1,7,8),false,(86231/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(86231/1000000)⟩, ⟨areaIndex (3,4,7),false,(441953/1000000)⟩, ⟨areaIndex (4,5,7),true,(7509/40000)⟩,
   ⟨areaIndex (3,4,8),true,(19111/125000)⟩, ⟨areaIndex (2,3,7),true,(130901/500000)⟩, ⟨areaIndex (1,5,8),true,(426517/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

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
  exact false_of_endpoints (l := 168) (u := 0)
    (index := areaIndex (1,7,8)) (low := (93/1000))
    (high := (86231/1000000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmppStage2
