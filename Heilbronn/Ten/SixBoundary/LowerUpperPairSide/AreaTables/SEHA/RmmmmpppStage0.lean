module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((156363/1000000),(642867/1000000)), ((27559/250000),(201211/500000)), ((109371/200000),(881577/1000000)), ((814569/1000000),(907/1000)), ((78603/200000),(710671/1000000)), ((814569/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((114997/200000),(106293/125000)), ((15937/50000),(545683/1000000)), ((41233/200000),(65177/125000)), ((193041/500000),(137547/200000)), ((361681/500000),(1)), ((120569/1000000),(213/1000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(371181135243/500000000000)⟩, ⟨areaIndex (2,3,5),false,(189828497/200000000)⟩, ⟨areaIndex (1,5,9),false,(228311067/250000000)⟩,
   ⟨areaIndex (1,4,9),false,(855669618749/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(710671/1000000)⟩, ⟨areaIndex (1,3,9),false,(174934498071/250000000000)⟩,
   ⟨areaIndex (0,4,9),false,(434537378887/500000000000)⟩, ⟨areaIndex (0,3,9),false,(786431/1000000)⟩, ⟨areaIndex (0,3,7),false,(68591363969/125000000000)⟩,
   ⟨areaIndex (0,2,7),false,(61689067491/125000000000)⟩, ⟨areaIndex (0,2,4),false,(427426812561/500000000000)⟩, ⟨areaIndex (0,2,3),false,(875720577741/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(600585109883/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(374579965063/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(174051357201/1000000000000)⟩, ⟨areaIndex (3,4,8),true,(21589607037/200000000000)⟩, ⟨areaIndex (3,4,7),true,(10554737923/100000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78603/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(814569/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(814569/1000000)⟩, ⟨areaIndex (1,3,4),true,(317996157/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(85851/500000)⟩,
   ⟨areaIndex (0,3,4),true,(169421336757/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (371181135243/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (189828497/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (228311067/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (855669618749/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (710671/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (174934498071/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (434537378887/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (786431/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (68591363969/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (61689067491/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (427426812561/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (875720577741/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (600585109883/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (374579965063/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (174051357201/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true true
      [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1),[]), ((-1),[3, 10])] (21589607037/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (10554737923/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78603/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (814569/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (814569/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (317996157/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (85851/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (169421336757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 8 2 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 9 1 3 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 4 7 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 4 0 3 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 1 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 8 0 2 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 2 3 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,1,3,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,3,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (4,7,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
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

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,3,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (4,8,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 3 0 7 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 1 2 3 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,3,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,5,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,4,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,1,3) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,4,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (3,8,9) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 48, 40],⟨areaIndex (3,8,9),false,(600431/1000000)⟩⟩, .regular ⟨.polynomial 1,[31, 27, 21],⟨areaIndex (2,3,4),true,(291547/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 32, 26],⟨areaIndex (3,5,7),false,(577143/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 53, 58, 56, 16],⟨areaIndex (0,2,5),true,(107467/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 49, 60, 56, 14],⟨areaIndex (0,1,9),true,(105853/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 45, 53, 50, 12],⟨areaIndex (0,4,8),true,(12763/125000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 47, 53, 48, 14],⟨areaIndex (0,8,9),true,(66691/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 43, 62, 46, 20],⟨areaIndex (1,2,5),true,(67877/500000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 41, 44, 42, 12],⟨areaIndex (1,3,8),true,(14821/100000)⟩⟩, .regular ⟨.polynomial 9,[62, 33, 5, 39, 10],⟨areaIndex (0,2,7),true,(21453/100000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 34, 2, 40, 11],⟨areaIndex (1,2,7),true,(95313/1000000)⟩⟩, .regular ⟨.polynomial 11,[62, 41, 60, 9, 22],⟨areaIndex (3,4,7),true,(110877/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(110877/1000000)⟩, ⟨areaIndex (1,2,7),true,(95313/1000000)⟩, ⟨areaIndex (0,2,7),true,(21453/100000)⟩,
   ⟨areaIndex (1,3,8),true,(14821/100000)⟩, ⟨areaIndex (1,2,5),true,(67877/500000)⟩, ⟨areaIndex (0,8,9),true,(66691/500000)⟩,
   ⟨areaIndex (0,4,8),true,(12763/125000)⟩, ⟨areaIndex (0,1,9),true,(105853/1000000)⟩, ⟨areaIndex (0,2,5),true,(107467/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(577143/1000000)⟩, ⟨areaIndex (2,3,4),true,(291547/1000000)⟩, ⟨areaIndex (3,8,9),false,(600431/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 42, 61, 43, 23],⟨areaIndex (3,5,7),true,(277751/1000000)⟩⟩, .regular ⟨.polynomial 13,[63, 42, 61, 44, 24],⟨areaIndex (3,5,8),true,(141209/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 42, 61, 44, 25],⟨areaIndex (3,7,9),true,(10333/100000)⟩⟩, .regular ⟨.polynomial 15,[7, 1, 51, 38, 16],⟨areaIndex (1,5,8),true,(10001/100000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 41, 61, 54, 19],⟨areaIndex (0,2,9),true,(109943/1000000)⟩⟩, .regular ⟨.polynomial 17,[64, 31, 10, 2, 16],⟨areaIndex (0,7,9),true,(65223/500000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 60, 42, 66, 48, 61, 15],⟨areaIndex (0,2,8),true,(95601/500000)⟩⟩, .regular ⟨.polynomial 19,[56, 1, 7, 14, 54, 64, 26],⟨areaIndex (1,4,7),true,(149739/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 57, 36, 55, 37, 11, 25],⟨areaIndex (4,7,8),true,(99043/1000000)⟩⟩, .regular ⟨.polynomial 21,[70, 55, 63, 58, 69, 1, 33],⟨areaIndex (3,7,8),true,(115631/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 45, 41, 14, 56, 53, 22],⟨areaIndex (1,3,8),true,(161623/1000000)⟩⟩, .regular ⟨.polynomial 23,[76, 38, 53, 66, 72, 46, 32],⟨areaIndex (3,5,8),true,(100441/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(100441/500000)⟩, ⟨areaIndex (1,3,8),true,(161623/1000000)⟩, ⟨areaIndex (3,7,8),true,(115631/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99043/1000000)⟩, ⟨areaIndex (1,4,7),true,(149739/1000000)⟩, ⟨areaIndex (0,2,8),true,(95601/500000)⟩,
   ⟨areaIndex (0,7,9),true,(65223/500000)⟩, ⟨areaIndex (0,2,9),true,(109943/1000000)⟩, ⟨areaIndex (1,5,8),true,(10001/100000)⟩,
   ⟨areaIndex (3,7,9),true,(10333/100000)⟩, ⟨areaIndex (3,5,8),true,(141209/1000000)⟩, ⟨areaIndex (3,5,7),true,(277751/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[77, 38, 52, 66, 7, 2, 31],⟨areaIndex (2,7,8),true,(6827/62500)⟩⟩, .regular ⟨.polynomial 25,[79, 73, 2],⟨areaIndex (0,1,3),true,(347623/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 7, 74],⟨areaIndex (2,3,8),false,(591519/1000000)⟩⟩, .regular ⟨.polynomial 27,[75, 69, 5],⟨areaIndex (0,3,7),true,(301631/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 63, 58],⟨areaIndex (1,2,3),true,(281313/1000000)⟩⟩, .regular ⟨.polynomial 29,[59, 55, 17],⟨areaIndex (2,3,4),true,(296877/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 60, 17],⟨areaIndex (2,5,7),false,(72299/125000)⟩⟩, .regular ⟨.polynomial 31,[54, 6, 46],⟨areaIndex (2,5,7),true,(4613/15625)⟩⟩,
   .regular ⟨.polynomial 32,[10, 17, 46],⟨areaIndex (3,8,9),true,(311961/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 50, 47],⟨areaIndex (4,8,9),true,(285043/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [78, 3] ⟨areaIndex (0,2,5),true,(15157/125000)⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (1,2,5),true,(281313/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(281313/1000000)⟩, ⟨areaIndex (0,2,5),true,(15157/125000)⟩, ⟨areaIndex (4,8,9),true,(285043/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(311961/1000000)⟩, ⟨areaIndex (2,5,7),true,(4613/15625)⟩, ⟨areaIndex (2,5,7),false,(72299/125000)⟩,
   ⟨areaIndex (2,3,4),true,(296877/1000000)⟩, ⟨areaIndex (1,2,3),true,(281313/1000000)⟩, ⟨areaIndex (0,3,7),true,(301631/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(591519/1000000)⟩, ⟨areaIndex (0,1,3),true,(347623/1000000)⟩, ⟨areaIndex (2,7,8),true,(6827/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(703123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[50, 72, 32, 92, 91, 9, 8],⟨areaIndex (2,3,8),true,(347627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[51, 73, 33, 93, 11, 74, 27],⟨areaIndex (3,7,8),true,(64037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[51, 70, 12, 30, 51],⟨areaIndex (0,2,7),false,(48109/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[52, 71, 13, 31, 6, 4],⟨areaIndex (2,5,7),false,(485397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[53, 72, 14, 32, 93, 12],⟨areaIndex (3,4,7),true,(120247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[54, 73, 15, 33, 93, 74],⟨areaIndex (3,5,7),true,(149401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[55, 74, 16, 34, 91, 72],⟨areaIndex (3,7,9),true,(52867/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[56, 6, 93, 26, 91, 72, 66],⟨areaIndex (4,5,8),true,(124861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[54, 6, 88, 94, 93, 28],⟨areaIndex (0,8,9),true,(8733/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[54, 2, 29, 19, 104, 18, 85],⟨areaIndex (1,2,7),true,(24847/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24847/200000)⟩, ⟨areaIndex (0,8,9),true,(8733/62500)⟩, ⟨areaIndex (4,5,8),true,(124861/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(52867/500000)⟩, ⟨areaIndex (3,5,7),true,(149401/500000)⟩, ⟨areaIndex (3,4,7),true,(120247/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(485397/1000000)⟩, ⟨areaIndex (0,2,7),false,(48109/100000)⟩, ⟨areaIndex (3,7,8),true,(64037/500000)⟩,
   ⟨areaIndex (2,3,8),true,(347627/1000000)⟩, ⟨areaIndex (2,4,5),false,(703123/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[55, 15, 1, 96, 99, 93],⟨areaIndex (0,4,8),true,(112171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[56, 16, 2, 97, 56],⟨areaIndex (3,8,9),false,(553703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[55, 5, 82, 85, 84, 69, 16],⟨areaIndex (4,7,8),true,(12051/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[55, 5, 35, 85, 22, 21, 82],⟨areaIndex (2,3,8),true,(176643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[56, 6, 36, 86, 4, 78, 20],⟨areaIndex (2,7,8),true,(15619/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[16, 9, 21, 83, 64, 103],⟨areaIndex (0,3,7),false,(60409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 10, 22, 84, 17],⟨areaIndex (3,5,7),false,(32423/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 31, 78, 3, 112, 29, 110],⟨areaIndex (0,1,8),true,(119107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[19, 32, 79, 4, 27, 20],⟨areaIndex (1,2,8),true,(138419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 72, 4, 80, 27, 78, 14],⟨areaIndex (3,4,8),true,(68641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 73, 5, 81, 89, 14],⟨areaIndex (3,5,8),true,(213317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[9, 73, 14, 19, 106, 12],⟨areaIndex (0,7,9),true,(71623/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(71623/500000)⟩, ⟨areaIndex (3,5,8),true,(213317/1000000)⟩, ⟨areaIndex (3,4,8),true,(68641/500000)⟩,
   ⟨areaIndex (1,2,8),true,(138419/1000000)⟩, ⟨areaIndex (0,1,8),true,(119107/1000000)⟩, ⟨areaIndex (3,5,7),false,(32423/62500)⟩,
   ⟨areaIndex (0,3,7),false,(60409/125000)⟩, ⟨areaIndex (2,7,8),true,(15619/125000)⟩, ⟨areaIndex (2,3,8),true,(176643/500000)⟩,
   ⟨areaIndex (4,7,8),true,(12051/100000)⟩, ⟨areaIndex (3,8,9),false,(553703/1000000)⟩, ⟨areaIndex (0,4,8),true,(112171/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[10, 74, 15, 20, 31, 3, 98],⟨areaIndex (1,2,7),true,(66651/500000)⟩⟩, .regular ⟨.polynomial 38,[103, 8],⟨areaIndex (0,2,3),true,(362401/500000)⟩⟩,
   .regular ⟨.polynomial 39,[110, 104, 22],⟨areaIndex (0,3,7),true,(157037/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 111, 105],⟨areaIndex (3,7,8),false,(37159/125000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 99, 94],⟨areaIndex (1,2,3),true,(159651/500000)⟩⟩, .regular ⟨.polynomial 1,[95, 91, 22],⟨areaIndex (2,3,4),true,(306247/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[89, 13, 81],⟨areaIndex (2,5,7),true,(38869/125000)⟩⟩, .regular ⟨.polynomial 42,[16, 84, 81],⟨areaIndex (4,8,9),true,(30651/100000)⟩⟩,
   .regular ⟨.polynomial 6,[116, 8, 115, 110, 14],⟨areaIndex (0,8,9),true,(80559/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 2, 34, 99, 32],⟨areaIndex (0,2,7),true,(260921/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 3, 34, 100, 33],⟨areaIndex (1,2,7),true,(17289/125000)⟩⟩, .regular ⟨.polynomial 43,[6, 94, 35, 19, 34],⟨areaIndex (1,2,8),true,(71157/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(71157/500000)⟩, ⟨areaIndex (1,2,7),true,(17289/125000)⟩, ⟨areaIndex (0,2,7),true,(260921/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(80559/500000)⟩, ⟨areaIndex (4,8,9),true,(30651/100000)⟩, ⟨areaIndex (2,5,7),true,(38869/125000)⟩,
   ⟨areaIndex (2,3,4),true,(306247/1000000)⟩, ⟨areaIndex (1,2,3),true,(159651/500000)⟩, ⟨areaIndex (3,7,8),false,(37159/125000)⟩,
   ⟨areaIndex (0,3,7),true,(157037/500000)⟩, ⟨areaIndex (0,2,3),true,(362401/500000)⟩, ⟨areaIndex (1,2,7),true,(66651/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[123, 102, 9, 6, 83],⟨areaIndex (3,4,7),true,(63913/500000)⟩⟩, .regular ⟨.polynomial 12,[123, 103, 10, 104, 84],⟨areaIndex (3,5,7),true,(38797/125000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 102, 121, 104, 85],⟨areaIndex (3,7,9),true,(21411/200000)⟩⟩, .regular ⟨.polynomial 15,[39, 16, 111, 98, 38],⟨areaIndex (1,5,8),true,(37421/250000)⟩⟩,
   .regular ⟨.polynomial 44,[107, 91, 99, 2, 34],⟨areaIndex (3,5,8),true,(107767/500000)⟩⟩, .regular ⟨.polynomial 45,[125, 92, 119, 0, 13],⟨areaIndex (0,5,8),true,(96523/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 120, 11, 126, 108, 0, 23],⟨areaIndex (0,2,8),true,(54769/250000)⟩⟩, .regular ⟨.polynomial 46,[121, 107, 93, 17, 10, 109, 52],⟨areaIndex (0,7,9),true,(38477/250000)⟩⟩,
   .regular ⟨.polynomial 22,[117, 103, 22, 44, 114, 111, 42],⟨areaIndex (1,3,8),true,(102363/500000)⟩⟩, .regular ⟨.polynomial 23,[19, 96, 111, 3, 18, 104, 40],⟨areaIndex (3,5,8),true,(43897/200000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 96, 1, 104, 10, 7, 55],⟨areaIndex (1,7,9),true,(21629/200000)⟩⟩, .regular ⟨.polynomial 25,[27, 131, 2],⟨areaIndex (0,1,3),true,(416833/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(416833/1000000)⟩, ⟨areaIndex (1,7,9),true,(21629/200000)⟩, ⟨areaIndex (3,5,8),true,(43897/200000)⟩,
   ⟨areaIndex (1,3,8),true,(102363/500000)⟩, ⟨areaIndex (0,7,9),true,(38477/250000)⟩, ⟨areaIndex (0,2,8),true,(54769/250000)⟩,
   ⟨areaIndex (0,5,8),true,(96523/1000000)⟩, ⟨areaIndex (3,5,8),true,(107767/500000)⟩, ⟨areaIndex (1,5,8),true,(37421/250000)⟩,
   ⟨areaIndex (3,7,9),true,(21411/200000)⟩, ⟨areaIndex (3,5,7),true,(38797/125000)⟩, ⟨areaIndex (3,4,7),true,(63913/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[95, 21, 114],⟨areaIndex (0,2,7),false,(468647/1000000)⟩⟩, .regular ⟨.polynomial 26,[96, 6, 133],⟨areaIndex (2,3,8),false,(112729/200000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 128, 101],⟨areaIndex (0,5,7),true,(282523/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 122, 117],⟨areaIndex (1,2,3),true,(40539/125000)⟩⟩,
   .regular ⟨.polynomial 50,[122, 12, 42],⟨areaIndex (1,4,5),true,(73509/200000)⟩⟩, .regular ⟨.polynomial 29,[119, 115, 16],⟨areaIndex (2,3,4),true,(156913/500000)⟩⟩,
   .regular ⟨.polynomial 30,[53, 120, 23],⟨areaIndex (3,5,7),false,(62881/125000)⟩⟩, .regular ⟨.polynomial 32,[51, 16, 105],⟨areaIndex (3,8,9),true,(328129/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [5, 50] ⟨areaIndex (0,2,5),true,(14847/100000)⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (1,2,5),true,(40539/125000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (2,4,5),false,(343087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[108, 14, 143, 39, 141, 6, 116],⟨areaIndex (4,5,8),true,(127081/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(127081/1000000)⟩, ⟨areaIndex (2,4,5),false,(343087/500000)⟩, ⟨areaIndex (1,2,5),true,(40539/125000)⟩,
   ⟨areaIndex (0,2,5),true,(14847/100000)⟩, ⟨areaIndex (3,8,9),true,(328129/1000000)⟩, ⟨areaIndex (3,5,7),false,(62881/125000)⟩,
   ⟨areaIndex (2,3,4),true,(156913/500000)⟩, ⟨areaIndex (1,4,5),true,(73509/200000)⟩, ⟨areaIndex (1,2,3),true,(40539/125000)⟩,
   ⟨areaIndex (0,5,7),true,(282523/1000000)⟩, ⟨areaIndex (2,3,8),false,(112729/200000)⟩, ⟨areaIndex (0,2,7),false,(468647/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[108, 130, 47, 40, 33, 131, 23],⟨areaIndex (3,7,8),true,(134139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[108, 127, 34, 27, 4, 60],⟨areaIndex (2,5,7),false,(469619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[109, 128, 35, 28, 149, 8],⟨areaIndex (3,4,7),true,(8159/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[45, 2, 141, 147, 146, 19],⟨areaIndex (0,8,9),true,(163169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[46, 3, 142, 148, 15, 130],⟨areaIndex (2,7,8),false,(13519/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[108, 9, 1, 149, 152, 146],⟨areaIndex (0,4,8),true,(117221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[109, 10, 2, 150, 109],⟨areaIndex (3,8,9),false,(265131/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[108, 28, 20, 138, 137, 45, 35],⟨areaIndex (4,7,8),true,(6411/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[108, 8, 28, 138, 16, 14, 135],⟨areaIndex (2,3,8),true,(381229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[109, 9, 29, 139, 34, 131, 38],⟨areaIndex (2,7,8),true,(16203/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[69, 32, 39, 136, 117, 156],⟨areaIndex (0,3,7),false,(234047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[70, 25, 130, 2, 164, 23, 162],⟨areaIndex (0,1,8),true,(31551/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(31551/250000)⟩, ⟨areaIndex (0,3,7),false,(234047/500000)⟩, ⟨areaIndex (2,7,8),true,(16203/125000)⟩,
   ⟨areaIndex (2,3,8),true,(381229/1000000)⟩, ⟨areaIndex (4,7,8),true,(6411/50000)⟩, ⟨areaIndex (3,8,9),false,(265131/500000)⟩,
   ⟨areaIndex (0,4,8),true,(117221/1000000)⟩, ⟨areaIndex (2,7,8),false,(13519/50000)⟩, ⟨areaIndex (0,8,9),true,(163169/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(8159/62500)⟩, ⟨areaIndex (2,5,7),false,(469619/1000000)⟩, ⟨areaIndex (3,7,8),true,(134139/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[71, 26, 131, 3, 20, 14],⟨areaIndex (1,2,8),true,(169567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 124, 3, 132, 19, 130, 10],⟨areaIndex (3,4,8),true,(28833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 125, 4, 133, 141, 36],⟨areaIndex (3,5,8),true,(27847/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[8, 125, 36, 14, 158, 11],⟨areaIndex (0,7,9),true,(154659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 126, 37, 15, 24, 3, 150],⟨areaIndex (1,2,7),true,(74513/500000)⟩⟩, .regular ⟨.polynomial 38,[155, 7],⟨areaIndex (0,2,3),true,(364737/500000)⟩⟩,
   .regular ⟨.polynomial 39,[162, 156, 17],⟨areaIndex (0,3,7),true,(320139/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 157, 11],⟨areaIndex (0,4,7),true,(338441/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 151, 146],⟨areaIndex (1,2,3),true,(167513/500000)⟩⟩, .regular ⟨.polynomial 1,[147, 143, 18],⟨areaIndex (2,3,4),true,(4946/15625)⟩⟩,
   .regular ⟨.polynomial 41,[141, 12, 133],⟨areaIndex (2,5,7),true,(39453/125000)⟩⟩, .regular ⟨.polynomial 42,[15, 136, 133],⟨areaIndex (4,8,9),true,(15711/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(15711/50000)⟩, ⟨areaIndex (2,5,7),true,(39453/125000)⟩, ⟨areaIndex (2,3,4),true,(4946/15625)⟩,
   ⟨areaIndex (1,2,3),true,(167513/500000)⟩, ⟨areaIndex (0,4,7),true,(338441/1000000)⟩, ⟨areaIndex (0,3,7),true,(320139/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(364737/500000)⟩, ⟨areaIndex (1,2,7),true,(74513/500000)⟩, ⟨areaIndex (0,7,9),true,(154659/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(27847/125000)⟩, ⟨areaIndex (3,4,8),true,(28833/200000)⟩, ⟨areaIndex (1,2,8),true,(169567/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[168, 8, 167, 162, 13],⟨areaIndex (0,8,9),true,(168609/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 2, 28, 151, 84],⟨areaIndex (0,2,7),true,(26907/100000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 3, 28, 152, 85],⟨areaIndex (1,2,7),true,(74919/500000)⟩⟩, .regular ⟨.polynomial 43,[6, 146, 29, 18, 86],⟨areaIndex (1,2,8),true,(85333/500000)⟩⟩,
   .regular ⟨.polynomial 11,[175, 154, 9, 6, 135],⟨areaIndex (3,4,7),true,(133711/1000000)⟩⟩, .regular ⟨.polynomial 12,[175, 155, 10, 156, 136],⟨areaIndex (3,5,7),true,(158009/500000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 154, 173, 156, 137],⟨areaIndex (3,7,9),true,(107699/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 148, 163, 9, 90],⟨areaIndex (1,3,4),true,(318637/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[34, 17, 164, 151, 91],⟨areaIndex (1,5,8),true,(163179/1000000)⟩⟩, .regular ⟨.polynomial 53,[50, 144, 171, 152, 28],⟨areaIndex (0,5,8),true,(107341/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[161, 172, 11, 178, 160, 0, 39],⟨areaIndex (0,2,8),true,(114393/500000)⟩⟩, .regular ⟨.polynomial 46,[173, 159, 145, 17, 10, 161, 45],⟨areaIndex (0,7,9),true,(81763/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(81763/500000)⟩, ⟨areaIndex (0,2,8),true,(114393/500000)⟩, ⟨areaIndex (0,5,8),true,(107341/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(163179/1000000)⟩, ⟨areaIndex (1,3,4),true,(318637/1000000)⟩, ⟨areaIndex (3,7,9),true,(107699/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(158009/500000)⟩, ⟨areaIndex (3,4,7),true,(133711/1000000)⟩, ⟨areaIndex (1,2,8),true,(85333/500000)⟩,
   ⟨areaIndex (1,2,7),true,(74919/500000)⟩, ⟨areaIndex (0,2,7),true,(26907/100000)⟩, ⟨areaIndex (0,8,9),true,(168609/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[4, 155, 22, 38, 166, 163, 37],⟨areaIndex (1,3,8),true,(8869/40000)⟩⟩, .regular ⟨.polynomial 23,[19, 148, 163, 3, 18, 156, 48],⟨areaIndex (3,5,8),true,(22959/100000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 148, 1, 156, 10, 7, 48],⟨areaIndex (1,7,9),true,(15559/125000)⟩⟩, .regular ⟨.polynomial 25,[27, 183, 2],⟨areaIndex (0,1,3),true,(440929/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[147, 21, 166],⟨areaIndex (0,2,7),false,(231291/500000)⟩⟩, .regular ⟨.polynomial 26,[148, 6, 185],⟨areaIndex (2,3,8),false,(110787/200000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 180, 153],⟨areaIndex (0,5,7),true,(293341/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 174, 169],⟨areaIndex (1,2,3),true,(167919/500000)⟩⟩,
   .regular ⟨.polynomial 50,[174, 11, 44],⟨areaIndex (1,4,5),true,(19163/50000)⟩⟩, .regular ⟨.polynomial 29,[171, 167, 16],⟨areaIndex (2,3,4),true,(319711/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[105, 172, 23],⟨areaIndex (3,5,7),false,(62297/125000)⟩⟩, .regular ⟨.polynomial 32,[46, 16, 157],⟨areaIndex (3,8,9),true,(167419/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(167419/500000)⟩, ⟨areaIndex (3,5,7),false,(62297/125000)⟩, ⟨areaIndex (2,3,4),true,(319711/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(19163/50000)⟩, ⟨areaIndex (1,2,3),true,(167919/500000)⟩, ⟨areaIndex (0,5,7),true,(293341/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(110787/200000)⟩, ⟨areaIndex (0,2,7),false,(231291/500000)⟩, ⟨areaIndex (0,1,3),true,(440929/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(15559/125000)⟩, ⟨areaIndex (3,5,8),true,(22959/100000)⟩, ⟨areaIndex (1,3,8),true,(8869/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 34 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [5, 46] ⟨areaIndex (0,2,5),true,(158679/1000000)⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (1,2,5),true,(167919/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (2,4,5),false,(680289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[160, 14, 195, 39, 193, 6, 168],⟨areaIndex (4,5,8),true,(16129/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[160, 182, 46, 40, 33, 183, 23],⟨areaIndex (3,7,8),true,(136727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[160, 179, 34, 27, 4, 112],⟨areaIndex (2,5,7),false,(462253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[161, 180, 35, 28, 201, 8],⟨areaIndex (3,4,7),true,(134869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[44, 2, 193, 199, 198, 19],⟨areaIndex (0,8,9),true,(170371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[45, 3, 194, 200, 15, 182],⟨areaIndex (2,7,8),false,(32537/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[160, 9, 1, 201, 204, 198],⟨areaIndex (0,4,8),true,(29693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[161, 10, 2, 202, 161],⟨areaIndex (3,8,9),false,(26153/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,5, false⟩,[161, 172, 23, 39, 210, 159, 157],⟨areaIndex (1,5,7),false,(15349/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(15349/20000)⟩, ⟨areaIndex (3,8,9),false,(26153/50000)⟩, ⟨areaIndex (0,4,8),true,(29693/250000)⟩,
   ⟨areaIndex (2,7,8),false,(32537/125000)⟩, ⟨areaIndex (0,8,9),true,(170371/1000000)⟩, ⟨areaIndex (3,4,7),true,(134869/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(462253/1000000)⟩, ⟨areaIndex (3,7,8),true,(136727/1000000)⟩, ⟨areaIndex (4,5,8),true,(16129/125000)⟩,
   ⟨areaIndex (2,4,5),false,(680289/1000000)⟩, ⟨areaIndex (1,2,5),true,(167919/500000)⟩, ⟨areaIndex (0,2,5),true,(158679/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[161, 29, 21, 191, 190, 46, 36],⟨areaIndex (4,7,8),true,(131503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[161, 9, 28, 191, 17, 15, 188],⟨areaIndex (2,3,8),true,(387397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[162, 10, 29, 192, 35, 184, 39],⟨areaIndex (2,7,8),true,(33113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[122, 33, 40, 189, 216, 23, 214],⟨areaIndex (0,1,7),true,(107037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[123, 34, 41, 190, 171, 210],⟨areaIndex (0,3,7),false,(14487/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[124, 27, 184, 3, 218, 25, 216],⟨areaIndex (0,1,8),true,(5147/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[125, 28, 185, 4, 22, 16],⟨areaIndex (1,2,8),true,(88939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[126, 29, 186, 5, 17, 199],⟨areaIndex (1,5,8),true,(168533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 179, 5, 187, 22, 185, 13],⟨areaIndex (3,4,8),true,(29407/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[10, 179, 38, 16, 25, 2, 203],⟨areaIndex (1,2,7),true,(153653/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[208, 7],⟨areaIndex (0,2,3),true,(366151/500000)⟩⟩, .regular ⟨.polynomial 54,[5, 215, 34],⟨areaIndex (0,1,3),true,(2217/5000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(2217/5000)⟩, ⟨areaIndex (0,2,3),true,(366151/500000)⟩, ⟨areaIndex (1,2,7),true,(153653/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(29407/200000)⟩, ⟨areaIndex (1,5,8),true,(168533/1000000)⟩, ⟨areaIndex (1,2,8),true,(88939/500000)⟩,
   ⟨areaIndex (0,1,8),true,(5147/40000)⟩, ⟨areaIndex (0,3,7),false,(14487/31250)⟩, ⟨areaIndex (0,1,7),true,(107037/500000)⟩,
   ⟨areaIndex (2,7,8),true,(33113/250000)⟩, ⟨areaIndex (2,3,8),true,(387397/1000000)⟩, ⟨areaIndex (4,7,8),true,(131503/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[216, 210, 19],⟨areaIndex (0,3,7),true,(322727/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 211, 12],⟨areaIndex (0,4,7),true,(13731/40000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 205, 200],⟨areaIndex (1,2,3),true,(339653/1000000)⟩⟩, .regular ⟨.polynomial 55,[205, 7, 23],⟨areaIndex (1,4,5),true,(78113/200000)⟩⟩,
   .regular ⟨.polynomial 1,[202, 198, 21],⟨areaIndex (2,3,4),true,(320869/1000000)⟩⟩, .regular ⟨.polynomial 41,[196, 14, 188],⟨areaIndex (2,5,7),true,(79613/250000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 191, 188],⟨areaIndex (4,8,9),true,(317503/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 217, 15, 223, 14],⟨areaIndex (0,1,8),true,(16487/125000)⟩⟩,
   .regular ⟨.polynomial 6,[224, 44, 223, 218, 15],⟨areaIndex (0,8,9),true,(172029/1000000)⟩⟩, .regular ⟨.polynomial 9,[10, 3, 32, 207, 140],⟨areaIndex (0,2,7),true,(34173/125000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 4, 32, 208, 141],⟨areaIndex (1,2,7),true,(153689/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 202, 33, 21, 142],⟨areaIndex (1,2,8),true,(178269/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(178269/1000000)⟩, ⟨areaIndex (1,2,7),true,(153689/1000000)⟩, ⟨areaIndex (0,2,7),true,(34173/125000)⟩,
   ⟨areaIndex (0,8,9),true,(172029/1000000)⟩, ⟨areaIndex (0,1,8),true,(16487/125000)⟩, ⟨areaIndex (4,8,9),true,(317503/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(79613/250000)⟩, ⟨areaIndex (2,3,4),true,(320869/1000000)⟩, ⟨areaIndex (1,4,5),true,(78113/200000)⟩,
   ⟨areaIndex (1,2,3),true,(339653/1000000)⟩, ⟨areaIndex (0,4,7),true,(13731/40000)⟩, ⟨areaIndex (0,3,7),true,(322727/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[231, 210, 11, 7, 191],⟨areaIndex (3,4,7),true,(136241/1000000)⟩⟩, .regular ⟨.polynomial 12,[231, 211, 12, 212, 192],⟨areaIndex (3,5,7),true,(12737/40000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 210, 229, 212, 193],⟨areaIndex (3,7,9),true,(53987/500000)⟩⟩, .regular ⟨.polynomial 52,[12, 204, 219, 10, 146],⟨areaIndex (1,3,4),true,(80749/250000)⟩⟩,
   .regular ⟨.polynomial 57,[239, 10, 45, 38, 28],⟨areaIndex (0,2,5),true,(41739/250000)⟩⟩, .regular ⟨.polynomial 53,[54, 200, 227, 208, 32],⟨areaIndex (0,5,8),true,(114969/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[217, 228, 12, 234, 216, 0, 43],⟨areaIndex (0,2,8),true,(116441/500000)⟩⟩, .regular ⟨.polynomial 46,[229, 215, 201, 20, 10, 217, 49],⟨areaIndex (0,7,9),true,(167441/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 211, 23, 42, 222, 219, 41],⟨areaIndex (1,3,8),true,(228099/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 204, 219, 3, 20, 212, 52],⟨areaIndex (3,5,8),true,(117611/500000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 204, 1, 212, 10, 7, 52],⟨areaIndex (1,7,9),true,(32517/250000)⟩⟩, .regular ⟨.polynomial 25,[15, 239, 2],⟨areaIndex (0,1,3),true,(90599/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(90599/200000)⟩, ⟨areaIndex (1,7,9),true,(32517/250000)⟩, ⟨areaIndex (3,5,8),true,(117611/500000)⟩,
   ⟨areaIndex (1,3,8),true,(228099/1000000)⟩, ⟨areaIndex (0,7,9),true,(167441/1000000)⟩, ⟨areaIndex (0,2,8),true,(116441/500000)⟩,
   ⟨areaIndex (0,5,8),true,(114969/1000000)⟩, ⟨areaIndex (0,2,5),true,(41739/250000)⟩, ⟨areaIndex (1,3,4),true,(80749/250000)⟩,
   ⟨areaIndex (3,7,9),true,(53987/500000)⟩, ⟨areaIndex (3,5,7),true,(12737/40000)⟩, ⟨areaIndex (3,4,7),true,(136241/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[203, 23, 222],⟨areaIndex (0,2,7),false,(229997/500000)⟩⟩, .regular ⟨.polynomial 26,[204, 6, 241],⟨areaIndex (2,3,8),false,(549839/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 236, 209],⟨areaIndex (0,5,7),true,(300969/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 230, 225],⟨areaIndex (1,2,3),true,(339689/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[226, 222, 15],⟨areaIndex (2,3,4),true,(322241/1000000)⟩⟩, .regular ⟨.polynomial 30,[160, 227, 23],⟨areaIndex (3,5,7),false,(123887/250000)⟩⟩,
   .regular ⟨.polynomial 32,[49, 15, 212],⟨areaIndex (3,8,9),true,(337701/1000000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (1,2,5),true,(339689/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,5),false,(677759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[214, 12, 249, 25, 247, 29, 222],⟨areaIndex (4,5,8),true,(129939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[214, 236, 48, 26, 33, 237, 21],⟨areaIndex (3,7,8),true,(138069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[214, 233, 34, 25, 18, 166],⟨areaIndex (2,5,7),false,(229347/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(229347/500000)⟩, ⟨areaIndex (3,7,8),true,(138069/1000000)⟩, ⟨areaIndex (4,5,8),true,(129939/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(677759/1000000)⟩, ⟨areaIndex (1,2,5),true,(339689/1000000)⟩, ⟨areaIndex (3,8,9),true,(337701/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(123887/250000)⟩, ⟨areaIndex (2,3,4),true,(322241/1000000)⟩, ⟨areaIndex (1,2,3),true,(339689/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(300969/1000000)⟩, ⟨areaIndex (2,3,8),false,(549839/1000000)⟩, ⟨areaIndex (0,2,7),false,(229997/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[215, 234, 35, 26, 255, 7],⟨areaIndex (3,4,7),true,(68373/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[44, 2, 247, 253, 13, 45],⟨areaIndex (0,1,8),true,(133821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[45, 3, 248, 254, 253, 18],⟨areaIndex (0,8,9),true,(86407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[46, 4, 249, 255, 14, 237],⟨areaIndex (2,7,8),false,(128389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[215, 9, 1, 256, 259, 253],⟨areaIndex (0,4,8),true,(59649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[216, 10, 2, 257, 216],⟨areaIndex (3,8,9),false,(520617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,5, false⟩,[216, 227, 22, 40, 265, 214, 212],⟨areaIndex (1,5,7),false,(766537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[216, 28, 20, 246, 245, 46, 36],⟨areaIndex (4,7,8),true,(66441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[216, 10, 48, 246, 16, 15, 243],⟨areaIndex (2,3,8),true,(194929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[217, 11, 49, 247, 34, 239, 39],⟨areaIndex (2,7,8),true,(133599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[177, 32, 40, 244, 271, 22, 269],⟨areaIndex (0,1,7),true,(43879/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[178, 33, 41, 245, 226, 265],⟨areaIndex (0,3,7),false,(460853/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(460853/1000000)⟩, ⟨areaIndex (0,1,7),true,(43879/200000)⟩, ⟨areaIndex (2,7,8),true,(133599/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(194929/500000)⟩, ⟨areaIndex (4,7,8),true,(66441/500000)⟩, ⟨areaIndex (1,5,7),false,(766537/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(520617/1000000)⟩, ⟨areaIndex (0,4,8),true,(59649/500000)⟩, ⟨areaIndex (2,7,8),false,(128389/500000)⟩,
   ⟨areaIndex (0,8,9),true,(86407/500000)⟩, ⟨areaIndex (0,1,8),true,(133821/1000000)⟩, ⟨areaIndex (3,4,7),true,(68373/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[179, 26, 239, 3, 20, 16],⟨areaIndex (1,2,8),true,(180839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[180, 27, 240, 4, 17, 253],⟨areaIndex (1,5,8),true,(171617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 233, 4, 241, 21, 239, 13],⟨areaIndex (3,4,8),true,(148347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 233, 36, 16, 23, 2, 257],⟨areaIndex (1,2,7),true,(38821/250000)⟩⟩,
   .regular ⟨.polynomial 38,[262, 6],⟨areaIndex (0,2,3),true,(733449/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 269, 32],⟨areaIndex (0,1,3),true,(11373/25000)⟩⟩,
   .regular ⟨.polynomial 39,[270, 264, 19],⟨areaIndex (0,3,7),true,(324069/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 265, 11],⟨areaIndex (0,4,7),true,(17259/50000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 259, 254],⟨areaIndex (1,2,3),true,(85321/250000)⟩⟩, .regular ⟨.polynomial 55,[259, 7, 23],⟨areaIndex (1,4,5),true,(98639/250000)⟩⟩,
   .regular ⟨.polynomial 1,[256, 252, 21],⟨areaIndex (2,3,4),true,(161373/500000)⟩⟩, .regular ⟨.polynomial 41,[250, 13, 242],⟨areaIndex (2,5,7),true,(319599/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(319599/1000000)⟩, ⟨areaIndex (2,3,4),true,(161373/500000)⟩, ⟨areaIndex (1,4,5),true,(98639/250000)⟩,
   ⟨areaIndex (1,2,3),true,(85321/250000)⟩, ⟨areaIndex (0,4,7),true,(17259/50000)⟩, ⟨areaIndex (0,3,7),true,(324069/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(11373/25000)⟩, ⟨areaIndex (0,2,3),true,(733449/1000000)⟩, ⟨areaIndex (1,2,7),true,(38821/250000)⟩,
   ⟨areaIndex (3,4,8),true,(148347/1000000)⟩, ⟨areaIndex (1,5,8),true,(171617/1000000)⟩, ⟨areaIndex (1,2,8),true,(180839/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[16, 245, 242],⟨areaIndex (4,8,9),true,(159441/500000)⟩⟩, .regular ⟨.polynomial 56,[7, 271, 14, 277, 13],⟨areaIndex (0,1,8),true,(34019/250000)⟩⟩,
   .regular ⟨.polynomial 6,[278, 42, 277, 272, 14],⟨areaIndex (0,8,9),true,(86919/500000)⟩⟩, .regular ⟨.polynomial 9,[10, 3, 46, 261, 194],⟨areaIndex (0,2,7),true,(275563/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 255, 32, 19, 195],⟨areaIndex (1,2,8),true,(181003/1000000)⟩⟩, .regular ⟨.polynomial 11,[284, 263, 10, 6, 244],⟨areaIndex (3,4,7),true,(137427/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[284, 264, 11, 265, 245],⟨areaIndex (3,5,7),true,(319673/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 263, 282, 265, 246],⟨areaIndex (3,7,9),true,(108117/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 257, 272, 9, 199],⟨areaIndex (1,3,4),true,(324849/1000000)⟩⟩, .regular ⟨.polynomial 57,[292, 9, 42, 37, 26],⟨areaIndex (0,2,5),true,(43037/250000)⟩⟩,
   .regular ⟨.polynomial 53,[51, 253, 280, 261, 30],⟨areaIndex (0,5,8),true,(29507/250000)⟩⟩, .regular ⟨.polynomial 18,[270, 281, 11, 287, 269, 0, 41],⟨areaIndex (0,2,8),true,(47/200)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(47/200)⟩, ⟨areaIndex (0,5,8),true,(29507/250000)⟩, ⟨areaIndex (0,2,5),true,(43037/250000)⟩,
   ⟨areaIndex (1,3,4),true,(324849/1000000)⟩, ⟨areaIndex (3,7,9),true,(108117/1000000)⟩, ⟨areaIndex (3,5,7),true,(319673/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(137427/1000000)⟩, ⟨areaIndex (1,2,8),true,(181003/1000000)⟩, ⟨areaIndex (0,2,7),true,(275563/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(86919/500000)⟩, ⟨areaIndex (0,1,8),true,(34019/250000)⟩, ⟨areaIndex (4,8,9),true,(159441/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[282, 268, 254, 19, 9, 270, 46],⟨areaIndex (0,7,9),true,(42297/250000)⟩⟩, .regular ⟨.polynomial 22,[4, 264, 22, 41, 275, 272, 40],⟨areaIndex (1,3,8),true,(115349/500000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 257, 272, 3, 19, 265, 49],⟨areaIndex (3,5,8),true,(237667/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 257, 1, 265, 10, 7, 49],⟨areaIndex (1,7,9),true,(8271/62500)⟩⟩,
   .regular ⟨.polynomial 25,[14, 292, 2],⟨areaIndex (0,1,3),true,(229887/500000)⟩⟩, .regular ⟨.polynomial 48,[256, 22, 275],⟨areaIndex (0,2,7),false,(114663/250000)⟩⟩,
   .regular ⟨.polynomial 26,[257, 6, 294],⟨areaIndex (2,3,8),false,(547721/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 289, 262],⟨areaIndex (0,5,7),true,(76007/250000)⟩⟩,
   .regular ⟨.polynomial 29,[278, 274, 14],⟨areaIndex (2,3,4),true,(323427/1000000)⟩⟩, .regular ⟨.polynomial 30,[212, 279, 21],⟨areaIndex (3,5,7),false,(494401/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[47, 14, 264],⟨areaIndex (3,8,9),true,(169593/500000)⟩⟩, .regular ⟨.polynomial 35,[26],⟨areaIndex (1,2,5),true,(85321/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(85321/250000)⟩, ⟨areaIndex (3,8,9),true,(169593/500000)⟩, ⟨areaIndex (3,5,7),false,(494401/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(323427/1000000)⟩, ⟨areaIndex (0,5,7),true,(76007/250000)⟩, ⟨areaIndex (2,3,8),false,(547721/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(114663/250000)⟩, ⟨areaIndex (0,1,3),true,(229887/500000)⟩, ⟨areaIndex (1,7,9),true,(8271/62500)⟩,
   ⟨areaIndex (3,5,8),true,(237667/1000000)⟩, ⟨areaIndex (1,3,8),true,(115349/500000)⟩, ⟨areaIndex (0,7,9),true,(42297/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,5),false,(676573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[266, 11, 301, 23, 299, 27, 274],⟨areaIndex (4,5,8),true,(65217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[266, 288, 45, 24, 31, 289, 20],⟨areaIndex (3,7,8),true,(69423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[266, 285, 32, 23, 17, 218],⟨areaIndex (2,5,7),false,(456753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[267, 286, 33, 24, 307, 7],⟨areaIndex (3,4,7),true,(137679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[41, 2, 299, 305, 12, 42],⟨areaIndex (0,1,8),true,(4283/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[42, 3, 300, 306, 305, 17],⟨areaIndex (0,8,9),true,(174191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[43, 4, 301, 307, 13, 289],⟨areaIndex (2,7,8),false,(254773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[267, 9, 1, 308, 311, 305],⟨areaIndex (0,4,8),true,(23919/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[268, 10, 2, 309, 268],⟨areaIndex (3,8,9),false,(12981/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,5, false⟩,[268, 279, 21, 38, 317, 266, 264],⟨areaIndex (1,5,7),false,(76613/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[269, 280, 22, 39, 310, 281],⟨areaIndex (3,7,9),true,(27037/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(27037/250000)⟩, ⟨areaIndex (1,5,7),false,(76613/100000)⟩, ⟨areaIndex (3,8,9),false,(12981/25000)⟩,
   ⟨areaIndex (0,4,8),true,(23919/200000)⟩, ⟨areaIndex (2,7,8),false,(254773/1000000)⟩, ⟨areaIndex (0,8,9),true,(174191/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4283/31250)⟩, ⟨areaIndex (3,4,7),true,(137679/1000000)⟩, ⟨areaIndex (2,5,7),false,(456753/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(69423/500000)⟩, ⟨areaIndex (4,5,8),true,(65217/500000)⟩, ⟨areaIndex (2,4,5),false,(676573/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[269, 0, 20, 299, 298, 45, 35],⟨areaIndex (4,7,8),true,(8343/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[269, 11, 47, 299, 40, 16, 296],⟨areaIndex (2,3,8),true,(6109/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[270, 12, 48, 300, 46, 292, 38],⟨areaIndex (2,7,8),true,(33521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[230, 32, 39, 297, 324, 22, 322],⟨areaIndex (0,1,7),true,(222239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[231, 33, 40, 298, 279, 318],⟨areaIndex (0,3,7),false,(229873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[232, 26, 292, 3, 44, 17],⟨areaIndex (1,2,8),true,(182109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[233, 27, 293, 4, 18, 306],⟨areaIndex (1,5,8),true,(172951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 286, 4, 294, 22, 292, 14],⟨areaIndex (3,4,8),true,(74507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[10, 286, 8, 17, 47, 2, 310],⟨areaIndex (1,2,7),true,(156029/1000000)⟩⟩, .regular ⟨.polynomial 38,[315, 6],⟨areaIndex (0,2,3),true,(366967/500000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 322, 32],⟨areaIndex (0,1,3),true,(230377/500000)⟩⟩, .regular ⟨.polynomial 39,[323, 317, 20],⟨areaIndex (0,3,7),true,(162423/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(162423/500000)⟩, ⟨areaIndex (0,1,3),true,(230377/500000)⟩, ⟨areaIndex (0,2,3),true,(366967/500000)⟩,
   ⟨areaIndex (1,2,7),true,(156029/1000000)⟩, ⟨areaIndex (3,4,8),true,(74507/500000)⟩, ⟨areaIndex (1,5,8),true,(172951/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(182109/1000000)⟩, ⟨areaIndex (0,3,7),false,(229873/500000)⟩, ⟨areaIndex (0,1,7),true,(222239/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(33521/250000)⟩, ⟨areaIndex (2,3,8),true,(6109/15625)⟩, ⟨areaIndex (4,7,8),true,(8343/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[15, 318, 11],⟨areaIndex (0,4,7),true,(346083/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 312, 307],⟨areaIndex (1,2,3),true,(342029/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[312, 7, 24],⟨areaIndex (1,4,5),true,(79277/200000)⟩⟩, .regular ⟨.polynomial 1,[309, 305, 22],⟨areaIndex (2,3,4),true,(323679/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[303, 13, 295],⟨areaIndex (2,5,7),true,(80021/250000)⟩⟩, .regular ⟨.polynomial 42,[16, 298, 295],⟨areaIndex (4,8,9),true,(4992/15625)⟩⟩,
   .regular ⟨.polynomial 56,[7, 324, 14, 330, 13],⟨areaIndex (0,1,8),true,(138159/1000000)⟩⟩, .regular ⟨.polynomial 6,[331, 42, 330, 325, 14],⟨areaIndex (0,8,9),true,(17461/100000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 3, 46, 314, 247],⟨areaIndex (0,2,7),true,(276659/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 308, 33, 19, 248],⟨areaIndex (1,2,8),true,(36437/200000)⟩⟩,
   .regular ⟨.polynomial 11,[337, 316, 10, 6, 297],⟨areaIndex (3,4,7),true,(6903/50000)⟩⟩, .regular ⟨.polynomial 12,[337, 317, 11, 318, 298],⟨areaIndex (3,5,7),true,(80099/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(80099/250000)⟩, ⟨areaIndex (3,4,7),true,(6903/50000)⟩, ⟨areaIndex (1,2,8),true,(36437/200000)⟩,
   ⟨areaIndex (0,2,7),true,(276659/1000000)⟩, ⟨areaIndex (0,8,9),true,(17461/100000)⟩, ⟨areaIndex (0,1,8),true,(138159/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(4992/15625)⟩, ⟨areaIndex (2,5,7),true,(80021/250000)⟩, ⟨areaIndex (2,3,4),true,(323679/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(79277/200000)⟩, ⟨areaIndex (1,2,3),true,(342029/1000000)⟩, ⟨areaIndex (0,4,7),true,(346083/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 14,[12, 316, 335, 318, 299],⟨areaIndex (3,7,9),true,(108199/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 310, 325, 9, 252],⟨areaIndex (1,3,4),true,(325763/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[345, 9, 42, 38, 27],⟨areaIndex (0,2,5),true,(10893/62500)⟩⟩, .regular ⟨.polynomial 53,[51, 306, 333, 314, 31],⟨areaIndex (0,5,8),true,(11973/100000)⟩⟩,
   .regular ⟨.polynomial 18,[323, 334, 11, 340, 322, 0, 42],⟨areaIndex (0,2,8),true,(235957/1000000)⟩⟩, .regular ⟨.polynomial 46,[335, 321, 307, 19, 9, 323, 46],⟨areaIndex (0,7,9),true,(21257/125000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 317, 22, 42, 328, 325, 41],⟨areaIndex (1,3,8),true,(115957/500000)⟩⟩, .regular ⟨.polynomial 23,[21, 310, 325, 3, 19, 318, 49],⟨areaIndex (3,5,8),true,(59741/250000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 310, 1, 318, 10, 7, 49],⟨areaIndex (1,7,9),true,(133441/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 345, 2],⟨areaIndex (0,1,3),true,(463073/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[309, 22, 328],⟨areaIndex (0,2,7),false,(3663/8000)⟩⟩, .regular ⟨.polynomial 26,[310, 6, 347],⟨areaIndex (2,3,8),false,(136691/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(136691/250000)⟩, ⟨areaIndex (0,2,7),false,(3663/8000)⟩, ⟨areaIndex (0,1,3),true,(463073/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(133441/1000000)⟩, ⟨areaIndex (3,5,8),true,(59741/250000)⟩, ⟨areaIndex (1,3,8),true,(115957/500000)⟩,
   ⟨areaIndex (0,7,9),true,(21257/125000)⟩, ⟨areaIndex (0,2,8),true,(235957/1000000)⟩, ⟨areaIndex (0,5,8),true,(11973/100000)⟩,
   ⟨areaIndex (0,2,5),true,(10893/62500)⟩, ⟨areaIndex (1,3,4),true,(325763/1000000)⟩, ⟨areaIndex (3,7,9),true,(108199/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[8, 342, 315],⟨areaIndex (0,5,7),true,(30573/100000)⟩⟩, .regular ⟨.polynomial 29,[331, 327, 14],⟨areaIndex (2,3,4),true,(16203/50000)⟩⟩,
   .regular ⟨.polynomial 30,[265, 332, 21],⟨areaIndex (3,5,7),false,(123479/250000)⟩⟩, .regular ⟨.polynomial 32,[48, 14, 317],⟨areaIndex (3,8,9),true,(68009/200000)⟩⟩,
   .regular ⟨.polynomial 35,[26],⟨areaIndex (1,2,5),true,(342029/1000000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,5),false,(33797/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[319, 11, 354, 23, 352, 27, 327],⟨areaIndex (4,5,8),true,(130661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[319, 341, 46, 24, 31, 342, 20],⟨areaIndex (3,7,8),true,(69633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[319, 338, 32, 23, 17, 271],⟨areaIndex (2,5,7),false,(455721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[320, 339, 33, 24, 360, 7],⟨areaIndex (3,4,7),true,(138201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[41, 2, 352, 358, 12, 42],⟨areaIndex (0,1,8),true,(34657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[42, 3, 353, 359, 358, 17],⟨areaIndex (0,8,9),true,(87393/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(87393/500000)⟩, ⟨areaIndex (0,1,8),true,(34657/250000)⟩, ⟨areaIndex (3,4,7),true,(138201/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(455721/1000000)⟩, ⟨areaIndex (3,7,8),true,(69633/500000)⟩, ⟨areaIndex (4,5,8),true,(130661/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(33797/50000)⟩, ⟨areaIndex (1,2,5),true,(342029/1000000)⟩, ⟨areaIndex (3,8,9),true,(68009/200000)⟩,
   ⟨areaIndex (3,5,7),false,(123479/250000)⟩, ⟨areaIndex (2,3,4),true,(16203/50000)⟩, ⟨areaIndex (0,5,7),true,(30573/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[43, 4, 354, 360, 13, 342],⟨areaIndex (2,7,8),false,(12691/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[320, 9, 1, 361, 364, 358],⟨areaIndex (0,4,8),true,(119723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[321, 10, 2, 362, 321],⟨areaIndex (3,8,9),false,(103729/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,5, false⟩,[321, 332, 21, 38, 370, 319, 317],⟨areaIndex (1,5,7),false,(95741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[322, 333, 22, 39, 363, 334],⟨areaIndex (3,7,9),true,(54161/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[322, 0, 20, 352, 351, 45, 35],⟨areaIndex (4,7,8),true,(133783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[322, 11, 47, 352, 40, 16, 349],⟨areaIndex (2,3,8),true,(6118/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[323, 12, 48, 353, 46, 345, 38],⟨areaIndex (2,7,8),true,(4197/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[283, 32, 39, 350, 377, 22, 375],⟨areaIndex (0,1,7),true,(559/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[284, 33, 40, 351, 332, 371],⟨areaIndex (0,3,7),false,(459277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[285, 26, 345, 3, 44, 17],⟨areaIndex (1,2,8),true,(45681/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[286, 27, 346, 4, 18, 359],⟨areaIndex (1,5,8),true,(34727/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(34727/200000)⟩, ⟨areaIndex (1,2,8),true,(45681/250000)⟩, ⟨areaIndex (0,3,7),false,(459277/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(559/2500)⟩, ⟨areaIndex (2,7,8),true,(4197/31250)⟩, ⟨areaIndex (2,3,8),true,(6118/15625)⟩,
   ⟨areaIndex (4,7,8),true,(133783/1000000)⟩, ⟨areaIndex (3,7,9),true,(54161/500000)⟩, ⟨areaIndex (1,5,7),false,(95741/125000)⟩,
   ⟨areaIndex (3,8,9),false,(103729/200000)⟩, ⟨areaIndex (0,4,8),true,(119723/1000000)⟩, ⟨areaIndex (2,7,8),false,(12691/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 339, 4, 347, 22, 345, 14],⟨areaIndex (3,4,8),true,(149377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[10, 339, 8, 17, 47, 2, 363],⟨areaIndex (1,2,7),true,(156393/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[368, 6],⟨areaIndex (0,2,3),true,(367077/500000)⟩⟩, .regular ⟨.polynomial 54,[16, 375, 32],⟨areaIndex (0,1,3),true,(231771/500000)⟩⟩,
   .regular ⟨.polynomial 39,[376, 370, 20],⟨areaIndex (0,3,7),true,(162633/500000)⟩⟩, .regular ⟨.polynomial 51,[15, 371, 11],⟨areaIndex (0,4,7),true,(173253/500000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 365, 360],⟨areaIndex (1,2,3),true,(342393/1000000)⟩⟩, .regular ⟨.polynomial 55,[365, 7, 24],⟨areaIndex (1,4,5),true,(24831/62500)⟩⟩,
   .regular ⟨.polynomial 1,[362, 358, 22],⟨areaIndex (2,3,4),true,(324201/1000000)⟩⟩, .regular ⟨.polynomial 41,[356, 13, 348],⟨areaIndex (2,5,7),true,(20019/62500)⟩⟩,
   .regular ⟨.polynomial 58,[26, 17, 348],⟨areaIndex (3,8,9),true,(85147/250000)⟩⟩, .regular ⟨.polynomial 42,[17, 352, 349],⟨areaIndex (4,8,9),true,(319783/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(319783/1000000)⟩, ⟨areaIndex (3,8,9),true,(85147/250000)⟩, ⟨areaIndex (2,5,7),true,(20019/62500)⟩,
   ⟨areaIndex (2,3,4),true,(324201/1000000)⟩, ⟨areaIndex (1,4,5),true,(24831/62500)⟩, ⟨areaIndex (1,2,3),true,(342393/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(173253/500000)⟩, ⟨areaIndex (0,3,7),true,(162633/500000)⟩, ⟨areaIndex (0,1,3),true,(231771/500000)⟩,
   ⟨areaIndex (0,2,3),true,(367077/500000)⟩, ⟨areaIndex (1,2,7),true,(156393/1000000)⟩, ⟨areaIndex (3,4,8),true,(149377/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 56,[8, 378, 15, 384, 14],⟨areaIndex (0,1,8),true,(6957/50000)⟩⟩, .regular ⟨.polynomial 6,[385, 43, 384, 379, 15],⟨areaIndex (0,8,9),true,(43741/250000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 4, 47, 368, 301],⟨areaIndex (0,2,7),true,(138567/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 362, 34, 20, 302],⟨areaIndex (1,2,8),true,(182761/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[391, 370, 11, 7, 351],⟨areaIndex (3,4,7),true,(138409/1000000)⟩⟩, .regular ⟨.polynomial 12,[391, 371, 12, 372, 352],⟨areaIndex (3,5,7),true,(320787/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 363, 378, 9, 305],⟨areaIndex (1,3,4),true,(326269/1000000)⟩⟩, .regular ⟨.polynomial 57,[398, 9, 42, 38, 27],⟨areaIndex (0,2,5),true,(175417/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[51, 359, 386, 367, 31],⟨areaIndex (0,5,8),true,(12053/100000)⟩⟩, .regular ⟨.polynomial 18,[376, 387, 11, 393, 375, 0, 42],⟨areaIndex (0,2,8),true,(236381/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[388, 374, 360, 19, 8, 376, 46],⟨areaIndex (0,7,9),true,(170451/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 370, 22, 42, 381, 378, 41],⟨areaIndex (1,3,8),true,(232549/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(232549/1000000)⟩, ⟨areaIndex (0,7,9),true,(170451/1000000)⟩, ⟨areaIndex (0,2,8),true,(236381/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(12053/100000)⟩, ⟨areaIndex (0,2,5),true,(175417/1000000)⟩, ⟨areaIndex (1,3,4),true,(326269/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(320787/1000000)⟩, ⟨areaIndex (3,4,7),true,(138409/1000000)⟩, ⟨areaIndex (1,2,8),true,(182761/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(138567/500000)⟩, ⟨areaIndex (0,8,9),true,(43741/250000)⟩, ⟨areaIndex (0,1,8),true,(6957/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 23,[21, 363, 378, 3, 19, 371, 49],⟨areaIndex (3,5,8),true,(119831/500000)⟩⟩, .regular ⟨.polynomial 47,[18, 363, 1, 371, 9, 32, 49],⟨areaIndex (1,7,9),true,(67/500)⟩⟩,
   .regular ⟨.polynomial 25,[13, 398, 2],⟨areaIndex (0,1,3),true,(464689/1000000)⟩⟩, .regular ⟨.polynomial 48,[362, 22, 381],⟨areaIndex (0,2,7),false,(91491/200000)⟩⟩,
   .regular ⟨.polynomial 26,[363, 6, 400],⟨areaIndex (2,3,8),false,(27317/50000)⟩⟩, .regular ⟨.polynomial 49,[8, 395, 368],⟨areaIndex (0,5,7),true,(30653/100000)⟩⟩,
   .regular ⟨.polynomial 29,[384, 380, 13],⟨areaIndex (2,3,4),true,(324409/1000000)⟩⟩, .regular ⟨.polynomial 30,[318, 385, 21],⟨areaIndex (3,5,7),false,(7714/15625)⟩⟩,
   .regular ⟨.polynomial 35,[25],⟨areaIndex (1,2,5),true,(342393/1000000)⟩⟩, .regular ⟨.polynomial 37,[2],⟨areaIndex (2,4,5),false,(675591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[371, 10, 406, 21, 404, 26, 379],⟨areaIndex (4,5,8),true,(5231/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[371, 393, 45, 22, 30, 394, 18],⟨areaIndex (3,7,8),true,(69743/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(69743/500000)⟩, ⟨areaIndex (4,5,8),true,(5231/40000)⟩, ⟨areaIndex (2,4,5),false,(675591/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(342393/1000000)⟩, ⟨areaIndex (3,5,7),false,(7714/15625)⟩, ⟨areaIndex (2,3,4),true,(324409/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(30653/100000)⟩, ⟨areaIndex (2,3,8),false,(27317/50000)⟩, ⟨areaIndex (0,2,7),false,(91491/200000)⟩,
   ⟨areaIndex (0,1,3),true,(464689/1000000)⟩, ⟨areaIndex (1,7,9),true,(67/500)⟩, ⟨areaIndex (3,5,8),true,(119831/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[371, 390, 31, 21, 16, 323],⟨areaIndex (2,5,7),false,(227583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[372, 391, 32, 22, 412, 6],⟨areaIndex (3,4,7),true,(69243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[40, 2, 404, 410, 11, 41],⟨areaIndex (0,1,8),true,(139373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[41, 3, 405, 411, 410, 16],⟨areaIndex (0,8,9),true,(43761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[42, 4, 406, 412, 12, 394],⟨areaIndex (2,7,8),false,(126681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[372, 30, 1, 413, 416, 410],⟨areaIndex (0,4,8),true,(119779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[373, 31, 2, 414, 373],⟨areaIndex (3,8,9),false,(518387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,5, false⟩,[373, 384, 20, 37, 422, 371, 369],⟨areaIndex (1,5,7),false,(191459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[374, 385, 21, 38, 415, 386],⟨areaIndex (3,7,9),true,(108401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[374, 0, 19, 404, 403, 44, 33],⟨areaIndex (4,7,8),true,(133937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[374, 11, 46, 404, 39, 15, 401],⟨areaIndex (2,3,8),true,(391861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[375, 12, 47, 405, 45, 397, 37],⟨areaIndex (2,7,8),true,(13441/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(13441/100000)⟩, ⟨areaIndex (2,3,8),true,(391861/1000000)⟩, ⟨areaIndex (4,7,8),true,(133937/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(108401/1000000)⟩, ⟨areaIndex (1,5,7),false,(191459/250000)⟩, ⟨areaIndex (3,8,9),false,(518387/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(119779/1000000)⟩, ⟨areaIndex (2,7,8),false,(126681/500000)⟩, ⟨areaIndex (0,8,9),true,(43761/250000)⟩,
   ⟨areaIndex (0,1,8),true,(139373/1000000)⟩, ⟨areaIndex (3,4,7),true,(69243/500000)⟩, ⟨areaIndex (2,5,7),false,(227583/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[335, 30, 38, 402, 429, 21, 427],⟨areaIndex (0,1,7),true,(11213/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[336, 31, 39, 403, 384, 423],⟨areaIndex (0,3,7),false,(91813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[337, 25, 397, 3, 43, 17],⟨areaIndex (1,2,8),true,(36607/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[338, 26, 398, 4, 18, 411],⟨areaIndex (1,5,8),true,(34799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 391, 4, 399, 21, 397, 14],⟨areaIndex (3,4,8),true,(5983/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[10, 391, 8, 17, 46, 2, 415],⟨areaIndex (1,2,7),true,(156569/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[420, 6],⟨areaIndex (0,2,3),true,(36713/50000)⟩⟩, .regular ⟨.polynomial 54,[16, 427, 31],⟨areaIndex (0,1,3),true,(232461/500000)⟩⟩,
   .regular ⟨.polynomial 39,[428, 422, 20],⟨areaIndex (0,3,7),true,(162743/500000)⟩⟩, .regular ⟨.polynomial 51,[15, 423, 11],⟨areaIndex (0,4,7),true,(86679/250000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 417, 412],⟨areaIndex (1,2,3),true,(342569/1000000)⟩⟩, .regular ⟨.polynomial 55,[417, 7, 24],⟨areaIndex (1,4,5),true,(39777/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(39777/100000)⟩, ⟨areaIndex (1,2,3),true,(342569/1000000)⟩, ⟨areaIndex (0,4,7),true,(86679/250000)⟩,
   ⟨areaIndex (0,3,7),true,(162743/500000)⟩, ⟨areaIndex (0,1,3),true,(232461/500000)⟩, ⟨areaIndex (0,2,3),true,(36713/50000)⟩,
   ⟨areaIndex (1,2,7),true,(156569/1000000)⟩, ⟨areaIndex (3,4,8),true,(5983/40000)⟩, ⟨areaIndex (1,5,8),true,(34799/200000)⟩,
   ⟨areaIndex (1,2,8),true,(36607/200000)⟩, ⟨areaIndex (0,3,7),false,(91813/200000)⟩, ⟨areaIndex (0,1,7),true,(11213/50000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 1,[414, 410, 22],⟨areaIndex (2,3,4),true,(162243/500000)⟩⟩, .regular ⟨.polynomial 41,[408, 13, 400],⟨areaIndex (2,5,7),true,(32041/100000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 17, 400],⟨areaIndex (3,8,9),true,(340887/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 404, 401],⟨areaIndex (4,8,9),true,(319937/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 430, 15, 436, 14],⟨areaIndex (0,1,8),true,(69809/500000)⟩⟩, .regular ⟨.polynomial 6,[437, 42, 436, 431, 15],⟨areaIndex (0,8,9),true,(1401/8000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 4, 46, 420, 353],⟨areaIndex (0,2,7),true,(277373/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 414, 34, 20, 354],⟨areaIndex (1,2,8),true,(183053/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[443, 422, 11, 7, 403],⟨areaIndex (3,4,7),true,(34649/250000)⟩⟩, .regular ⟨.polynomial 12,[443, 423, 12, 424, 404],⟨areaIndex (3,5,7),true,(320991/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 415, 430, 9, 357],⟨areaIndex (1,3,4),true,(326543/1000000)⟩⟩, .regular ⟨.polynomial 57,[450, 9, 41, 38, 27],⟨areaIndex (0,2,5),true,(175953/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(175953/1000000)⟩, ⟨areaIndex (1,3,4),true,(326543/1000000)⟩, ⟨areaIndex (3,5,7),true,(320991/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(34649/250000)⟩, ⟨areaIndex (1,2,8),true,(183053/1000000)⟩, ⟨areaIndex (0,2,7),true,(277373/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(1401/8000)⟩, ⟨areaIndex (0,1,8),true,(69809/500000)⟩, ⟨areaIndex (4,8,9),true,(319937/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(340887/1000000)⟩, ⟨areaIndex (2,5,7),true,(32041/100000)⟩, ⟨areaIndex (2,3,4),true,(162243/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 53,[50, 411, 438, 419, 31],⟨areaIndex (0,5,8),true,(120903/1000000)⟩⟩, .regular ⟨.polynomial 18,[428, 439, 11, 445, 427, 0, 41],⟨areaIndex (0,2,8),true,(7393/31250)⟩⟩,
   .regular ⟨.polynomial 46,[440, 426, 412, 19, 8, 428, 45],⟨areaIndex (0,7,9),true,(170629/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 422, 22, 42, 433, 430, 41],⟨areaIndex (1,3,8),true,(232887/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 415, 430, 3, 19, 423, 48],⟨areaIndex (3,5,8),true,(30003/125000)⟩⟩, .regular ⟨.polynomial 47,[18, 415, 1, 423, 9, 32, 48],⟨areaIndex (1,7,9),true,(33569/250000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 450, 2],⟨areaIndex (0,1,3),true,(93101/200000)⟩⟩, .regular ⟨.polynomial 48,[414, 22, 433],⟨areaIndex (0,2,7),false,(91447/200000)⟩⟩,
   .regular ⟨.polynomial 26,[415, 6, 452],⟨areaIndex (2,3,8),false,(109229/200000)⟩⟩, .regular ⟨.polynomial 49,[8, 447, 420],⟨areaIndex (0,5,7),true,(306903/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[436, 432, 13],⟨areaIndex (2,3,4),true,(81149/250000)⟩⟩, .regular ⟨.polynomial 30,[370, 437, 21],⟨areaIndex (3,5,7),false,(49359/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(49359/100000)⟩, ⟨areaIndex (2,3,4),true,(81149/250000)⟩, ⟨areaIndex (0,5,7),true,(306903/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(109229/200000)⟩, ⟨areaIndex (0,2,7),false,(91447/200000)⟩, ⟨areaIndex (0,1,3),true,(93101/200000)⟩,
   ⟨areaIndex (1,7,9),true,(33569/250000)⟩, ⟨areaIndex (3,5,8),true,(30003/125000)⟩, ⟨areaIndex (1,3,8),true,(232887/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(170629/1000000)⟩, ⟨areaIndex (0,2,8),true,(7393/31250)⟩, ⟨areaIndex (0,5,8),true,(120903/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 35,[25],⟨areaIndex (1,2,5),true,(342569/1000000)⟩⟩, .regular ⟨.polynomial 37,[2],⟨areaIndex (2,4,5),false,(168851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[423, 10, 458, 21, 456, 26, 431],⟨areaIndex (4,5,8),true,(130833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[423, 445, 45, 22, 30, 446, 18],⟨areaIndex (3,7,8),true,(139599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[423, 442, 31, 21, 16, 375],⟨areaIndex (2,5,7),false,(454881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[424, 443, 32, 22, 464, 6],⟨areaIndex (3,4,7),true,(138637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[40, 2, 456, 462, 11, 41],⟨areaIndex (0,1,8),true,(17467/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[41, 3, 457, 463, 462, 16],⟨areaIndex (0,8,9),true,(175161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[42, 4, 458, 464, 12, 446],⟨areaIndex (2,7,8),false,(15821/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[424, 30, 1, 465, 468, 462],⟨areaIndex (0,4,8),true,(29951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[425, 31, 2, 466, 425],⟨areaIndex (3,8,9),false,(51827/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,5, false⟩,[425, 436, 20, 37, 474, 423, 421],⟨areaIndex (1,5,7),false,(382897/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(382897/500000)⟩, ⟨areaIndex (3,8,9),false,(51827/100000)⟩, ⟨areaIndex (0,4,8),true,(29951/250000)⟩,
   ⟨areaIndex (2,7,8),false,(15821/62500)⟩, ⟨areaIndex (0,8,9),true,(175161/1000000)⟩, ⟨areaIndex (0,1,8),true,(17467/125000)⟩,
   ⟨areaIndex (3,4,7),true,(138637/1000000)⟩, ⟨areaIndex (2,5,7),false,(454881/1000000)⟩, ⟨areaIndex (3,7,8),true,(139599/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(130833/1000000)⟩, ⟨areaIndex (2,4,5),false,(168851/250000)⟩, ⟨areaIndex (1,2,5),true,(342569/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[426, 437, 21, 38, 467, 438],⟨areaIndex (3,7,9),true,(108437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[426, 0, 19, 456, 455, 44, 33],⟨areaIndex (4,7,8),true,(134017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[426, 11, 46, 456, 39, 15, 453],⟨areaIndex (2,3,8),true,(392023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[427, 12, 47, 457, 45, 449, 37],⟨areaIndex (2,7,8),true,(67231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[387, 30, 38, 454, 481, 21, 479],⟨areaIndex (0,1,7),true,(14037/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[388, 31, 39, 455, 436, 475],⟨areaIndex (0,3,7),false,(458963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[389, 25, 449, 3, 43, 17],⟨areaIndex (1,2,8),true,(18319/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[390, 26, 450, 4, 18, 463],⟨areaIndex (1,5,8),true,(87089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 443, 4, 451, 21, 449, 14],⟨areaIndex (3,4,8),true,(1871/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[10, 443, 8, 17, 46, 2, 467],⟨areaIndex (1,2,7),true,(156653/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[472, 6],⟨areaIndex (0,2,3),true,(91789/125000)⟩⟩, .regular ⟨.polynomial 54,[16, 479, 31],⟨areaIndex (0,1,3),true,(465623/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(465623/1000000)⟩, ⟨areaIndex (0,2,3),true,(91789/125000)⟩, ⟨areaIndex (1,2,7),true,(156653/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1871/12500)⟩, ⟨areaIndex (1,5,8),true,(87089/500000)⟩, ⟨areaIndex (1,2,8),true,(18319/100000)⟩,
   ⟨areaIndex (0,3,7),false,(458963/1000000)⟩, ⟨areaIndex (0,1,7),true,(14037/62500)⟩, ⟨areaIndex (2,7,8),true,(67231/500000)⟩,
   ⟨areaIndex (2,3,8),true,(392023/1000000)⟩, ⟨areaIndex (4,7,8),true,(134017/1000000)⟩, ⟨areaIndex (3,7,9),true,(108437/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 39,[480, 474, 20],⟨areaIndex (0,3,7),true,(325599/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 475, 11],⟨areaIndex (0,4,7),true,(346821/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 469, 464],⟨areaIndex (1,2,3),true,(342653/1000000)⟩⟩, .regular ⟨.polynomial 55,[469, 7, 24],⟨areaIndex (1,4,5),true,(398011/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[466, 462, 22],⟨areaIndex (2,3,4),true,(324637/1000000)⟩⟩, .regular ⟨.polynomial 41,[460, 13, 452],⟨areaIndex (2,5,7),true,(160231/500000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 17, 452],⟨areaIndex (3,8,9),true,(85259/250000)⟩⟩, .regular ⟨.polynomial 56,[7, 481, 14, 487, 13],⟨areaIndex (0,1,8),true,(69929/500000)⟩⟩,
   .regular ⟨.polynomial 6,[488, 41, 487, 482, 14],⟨areaIndex (0,8,9),true,(219/1250)⟩⟩, .regular ⟨.polynomial 9,[10, 3, 45, 471, 404],⟨areaIndex (0,2,7),true,(277489/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[493, 472, 9, 5, 453],⟨areaIndex (3,4,7),true,(69347/500000)⟩⟩, .regular ⟨.polynomial 12,[493, 473, 10, 474, 454],⟨areaIndex (3,5,7),true,(40137/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(40137/125000)⟩, ⟨areaIndex (3,4,7),true,(69347/500000)⟩, ⟨areaIndex (0,2,7),true,(277489/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(219/1250)⟩, ⟨areaIndex (0,1,8),true,(69929/500000)⟩, ⟨areaIndex (3,8,9),true,(85259/250000)⟩,
   ⟨areaIndex (2,5,7),true,(160231/500000)⟩, ⟨areaIndex (2,3,4),true,(324637/1000000)⟩, ⟨areaIndex (1,4,5),true,(398011/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(342653/1000000)⟩, ⟨areaIndex (0,4,7),true,(346821/1000000)⟩, ⟨areaIndex (0,3,7),true,(325599/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 52,[9, 465, 480, 7, 407],⟨areaIndex (1,3,4),true,(326687/1000000)⟩⟩, .regular ⟨.polynomial 57,[500, 7, 39, 36, 25],⟨areaIndex (0,2,5),true,(176207/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[48, 461, 488, 469, 29],⟨areaIndex (0,5,8),true,(121083/1000000)⟩⟩, .regular ⟨.polynomial 18,[478, 489, 9, 495, 477, 0, 39],⟨areaIndex (0,2,8),true,(236671/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[490, 476, 462, 17, 7, 478, 43],⟨areaIndex (0,7,9),true,(21339/125000)⟩⟩, .regular ⟨.polynomial 22,[4, 472, 20, 40, 483, 480, 39],⟨areaIndex (1,3,8),true,(29133/125000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 465, 480, 3, 17, 473, 46],⟨areaIndex (3,5,8),true,(24021/100000)⟩⟩, .regular ⟨.polynomial 25,[11, 499, 1],⟨areaIndex (0,1,3),true,(232961/500000)⟩⟩,
   .regular ⟨.polynomial 48,[463, 19, 482],⟨areaIndex (0,2,7),false,(228561/500000)⟩⟩, .regular ⟨.polynomial 29,[483, 479, 10],⟨areaIndex (2,3,4),true,(162347/500000)⟩⟩,
   .regular ⟨.polynomial 35,[19],⟨areaIndex (1,2,5),true,(342653/1000000)⟩⟩, .regular ⟨.polynomial 37,[1],⟨areaIndex (2,4,5),false,(337653/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(337653/500000)⟩, ⟨areaIndex (1,2,5),true,(342653/1000000)⟩, ⟨areaIndex (2,3,4),true,(162347/500000)⟩,
   ⟨areaIndex (0,2,7),false,(228561/500000)⟩, ⟨areaIndex (0,1,3),true,(232961/500000)⟩, ⟨areaIndex (3,5,8),true,(24021/100000)⟩,
   ⟨areaIndex (1,3,8),true,(29133/125000)⟩, ⟨areaIndex (0,7,9),true,(21339/125000)⟩, ⟨areaIndex (0,2,8),true,(236671/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(121083/1000000)⟩, ⟨areaIndex (0,2,5),true,(176207/1000000)⟩, ⟨areaIndex (1,3,4),true,(326687/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[469, 6, 504, 16, 502, 20, 477],⟨areaIndex (4,5,8),true,(130863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[469, 491, 39, 17, 24, 492, 14],⟨areaIndex (3,7,8),true,(69829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[469, 488, 25, 16, 12, 421],⟨areaIndex (2,5,7),false,(454737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[470, 489, 26, 17, 510, 5],⟨areaIndex (3,4,7),true,(27743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,1, false⟩,[34, 2, 502, 508, 8, 35],⟨areaIndex (0,1,8),true,(139919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[35, 3, 503, 509, 508, 12],⟨areaIndex (0,8,9),true,(175217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[36, 4, 504, 510, 9, 492],⟨areaIndex (2,7,8),false,(7907/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[470, 24, 1, 511, 470],⟨areaIndex (3,8,9),false,(259107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[470, 481, 15, 30, 511, 482],⟨areaIndex (3,7,9),true,(54227/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[469, 8, 37, 499, 30, 11, 496],⟨areaIndex (2,3,8),true,(392107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[470, 9, 38, 500, 36, 492, 28],⟨areaIndex (2,7,8),true,(134487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[430, 23, 29, 497, 524, 15, 522],⟨areaIndex (0,1,7),true,(224761/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(224761/1000000)⟩, ⟨areaIndex (2,7,8),true,(134487/1000000)⟩, ⟨areaIndex (2,3,8),true,(392107/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(54227/500000)⟩, ⟨areaIndex (3,8,9),false,(259107/500000)⟩, ⟨areaIndex (2,7,8),false,(7907/31250)⟩,
   ⟨areaIndex (0,8,9),true,(175217/1000000)⟩, ⟨areaIndex (0,1,8),true,(139919/1000000)⟩, ⟨areaIndex (3,4,7),true,(27743/200000)⟩,
   ⟨areaIndex (2,5,7),false,(454737/1000000)⟩, ⟨areaIndex (3,7,8),true,(69829/500000)⟩, ⟨areaIndex (4,5,8),true,(130863/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[431, 24, 30, 498, 479, 518],⟨areaIndex (0,3,7),false,(14341/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[432, 18, 492, 3, 34, 14],⟨areaIndex (1,2,8),true,(183267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[433, 19, 493, 4, 15, 506],⟨areaIndex (1,5,8),true,(17427/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 486, 4, 494, 17, 492, 11],⟨areaIndex (3,4,8),true,(149733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[8, 486, 7, 14, 37, 2, 510],⟨areaIndex (1,2,7),true,(78347/500000)⟩⟩, .regular ⟨.polynomial 38,[515, 6],⟨areaIndex (0,2,3),true,(734337/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 522, 24],⟨areaIndex (0,1,3),true,(465983/1000000)⟩⟩, .regular ⟨.polynomial 39,[523, 517, 17],⟨areaIndex (0,3,7),true,(162829/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 511, 506],⟨areaIndex (1,2,3),true,(171347/500000)⟩⟩, .regular ⟨.polynomial 55,[511, 6, 20],⟨areaIndex (1,4,5),true,(398133/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[508, 504, 18],⟨areaIndex (2,3,4),true,(64943/200000)⟩⟩, .regular ⟨.polynomial 41,[502, 12, 494],⟨areaIndex (2,5,7),true,(320487/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(320487/1000000)⟩, ⟨areaIndex (2,3,4),true,(64943/200000)⟩, ⟨areaIndex (1,4,5),true,(398133/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(171347/500000)⟩, ⟨areaIndex (0,3,7),true,(162829/500000)⟩, ⟨areaIndex (0,1,3),true,(465983/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(734337/1000000)⟩, ⟨areaIndex (1,2,7),true,(78347/500000)⟩, ⟨areaIndex (3,4,8),true,(149733/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(17427/100000)⟩, ⟨areaIndex (1,2,8),true,(183267/1000000)⟩, ⟨areaIndex (0,3,7),false,(14341/31250)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 56,[5, 522, 12, 528, 11],⟨areaIndex (0,1,8),true,(139981/1000000)⟩⟩, .regular ⟨.polynomial 11,[532, 511, 5, 2, 492],⟨areaIndex (3,4,7),true,(27749/200000)⟩⟩,
   .regular ⟨.polynomial 12,[532, 512, 6, 513, 493],⟨areaIndex (3,5,7),true,(321151/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 504, 519, 4, 446],⟨areaIndex (1,3,4),true,(163381/500000)⟩⟩,
   .regular ⟨.polynomial 53,[36, 499, 526, 507, 21],⟨areaIndex (0,5,8),true,(121171/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 508, 13, 30, 519, 516, 29],⟨areaIndex (1,3,8),true,(233153/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 501, 516, 1, 10, 509, 33],⟨areaIndex (3,5,8),true,(15019/62500)⟩⟩, .regular ⟨.polynomial 25,[6, 535, 1],⟨areaIndex (0,1,3),true,(233067/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 530, 503],⟨areaIndex (0,5,7),true,(307171/1000000)⟩⟩, .regular ⟨.polynomial 29,[519, 515, 7],⟨areaIndex (2,3,4),true,(64949/200000)⟩⟩,
   .regular ⟨.polynomial 30,[453, 520, 10],⟨areaIndex (3,5,7),false,(493513/1000000)⟩⟩, .regular ⟨.polynomial 35,[14],⟨areaIndex (1,2,5),true,(171347/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(171347/500000)⟩, ⟨areaIndex (3,5,7),false,(493513/1000000)⟩, ⟨areaIndex (2,3,4),true,(64949/200000)⟩,
   ⟨areaIndex (0,5,7),true,(307171/1000000)⟩, ⟨areaIndex (0,1,3),true,(233067/500000)⟩, ⟨areaIndex (3,5,8),true,(15019/62500)⟩,
   ⟨areaIndex (1,3,8),true,(233153/1000000)⟩, ⟨areaIndex (0,5,8),true,(121171/1000000)⟩, ⟨areaIndex (1,3,4),true,(163381/500000)⟩,
   ⟨areaIndex (3,5,7),true,(321151/1000000)⟩, ⟨areaIndex (3,4,7),true,(27749/200000)⟩, ⟨areaIndex (0,1,8),true,(139981/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[505, 6, 540, 11, 538, 14, 513],⟨areaIndex (4,5,8),true,(65439/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[497, 0, 22, 527, 16, 3, 524],⟨areaIndex (2,3,8),true,(392149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[457, 11, 14, 524, 551, 6, 549],⟨areaIndex (0,1,7),true,(112423/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[458, 8, 518, 1, 3, 531],⟨areaIndex (1,5,8),true,(174317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[459, 9, 519, 2, 459],⟨areaIndex (3,5,8),false,(421851/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(421851/1000000)⟩, ⟨areaIndex (1,5,8),true,(174317/1000000)⟩, ⟨areaIndex (0,1,7),true,(112423/500000)⟩,
   ⟨areaIndex (2,3,8),true,(392149/1000000)⟩, ⟨areaIndex (4,5,8),true,(65439/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(233067/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(112423/500000)⟩,
   ⟨areaIndex (0,3,7),true,(162829/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(307171/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(398133/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(174317/1000000)⟩, ⟨areaIndex (2,3,4),true,(64949/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(392149/1000000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(320487/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(493513/1000000)⟩, ⟨areaIndex (3,5,8),false,(421851/1000000)⟩]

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
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpppStage0
